import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 1482921) (lf 16643981408) (lf 1482921) (lf 1482921)) (lf 12953518256) (lf 1117020816129196200)) (node (node (lf 43433863553039) (lf 105562780467216) (lf 43433863553039) (lf 43433863553039)) (lf 11611234445) (lf 7315497035) (lf 64329148555347)) (node (node (lf 30238247673875) (lf 126454441230366) (lf 30238247673875) (lf 30238247673875)) (lf 32439284441139) (lf 7852433491) (lf 8255266875)) (node (node (lf 8043618172539944263826) (lf 14362820666) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 106115288604825) (lf 121510733389981) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3441003) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (lf 12027736542807803314182) (lf 68727060930667)) (node (node (lf 113810124955787) (lf 10939990040) (lf 113810124955787) (lf 113810124955787)) (lf 91277957943850287122169894) (lf 100949364644900102929465358) (lf 68727329415253)) (node (node (lf 118209782210711) (lf 1753123) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 972895731106496662) (lf 1056863)) (node (node (lf 120956816359564) (lf 126456722931776) (lf 120956816359564) (lf 120956816359564)) (lf 67623924883483) (lf 6510338141) (lf 3277113))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 14564270279) (lf 139104396091597)) (node (node (lf 114908697043081) (lf 138548666662936) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622121) (lf 62128917192783) (lf 2040051)) (node (node (lf 972878684850667656) (lf 100067235512366) (lf 972878684850667656) (lf 972878684850667656)) (lf 31339772698647) (lf 1794139) (lf 8657969249)) (node (node (lf 4362330141) (lf 16912449603) (lf 4362330141) (lf 4362330141)) (lf 33539064504349) (lf 827491) (lf 3227973))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 99740291179273090748661770) (lf 62129722695761)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 63228026200147) (lf 13872528070710125068344)) (node (node (lf 87421711769739) (lf 105565330604086) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023607) (lf 120410617757850) (lf 3547567)) (node (node (lf 6510092313) (lf 16107880560) (lf 6510092313) (lf 6510092313)) (lf 4228341807) (lf 1044962122311188646) (lf 3277139)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 16107044965) (lf 30239724216359) (lf 30239724216359)) (lf 811075) (lf 109412288176133265261609002)) (node (node (lf 43433863536647) (lf 119856431841296) (lf 43433863536647) (lf 43433863536647)) (lf 15906218125) (lf 15906480331) (lf 13651140117479000129618)) (node (node (lf 10256524826167014998022) (lf 136350046027806) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 63225878470707) (lf 16443416787) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 9150449853405433594008) (lf 1135028616763703500) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 68726792478765)) (node (node (lf 113811198697607) (lf 105563317338136) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510351) (lf 114912858300559) (lf 112434676543674628493180980)) (node (node (lf 7896026205551489900678) (lf 1335392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7852204085) (lf 66526963769417) (lf 1007679)) (node (node (lf 2080563215) (lf 136352327729216) (lf 2080563215) (lf 2080563215)) (lf 94905178124558541550600218) (lf 6510321745) (lf 3440955))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 15638077641) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 95667980976156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 62128917192777) (lf 1990887)) (node (node (lf 32437539397651) (lf 113261375242286) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 104576584825608357357961290) (lf 3187075)) (node (node (lf 6509813785) (lf 13825253454) (lf 6509813785) (lf 6509813785)) (lf 68723570860061) (lf 1892455) (lf 3211591))) (node (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6862972516324592599178) (lf 113813212455051) (lf 111225898279995991730552880)) (node (node (lf 14161240211) (lf 10603487262) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 12470512450370236071954) (lf 16712016089)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 68725987057755) (lf 3277079)) (node (node (lf 417827) (lf 14630518874) (lf 417827) (lf 417827)) (lf 4228243487) (lf 62129454243881) (lf 3342681)))) (node (node (node (node (lf 1335435) (lf 3506535) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 133056342933606) (lf 56628540203047) (lf 56628540203047)) (lf 1679561) (lf 130307900137643)) (node (node (lf 113809185431691) (lf 128652524994576) (lf 113809185431691) (lf 113809185431691)) (lf 61026184060971) (lf 15906611405) (lf 16443662515)) (node (node (lf 100615985504407) (lf 12214255651) (lf 100615985504407) (lf 100615985504407)) (lf 133603213615283) (lf 16443482325) (lf 139104664527069)) (node (node (lf 6241624093) (lf 136351925076026) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 1135028616360984732) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 127007486173319) (lf 110016824868412175078228012)) (node (node (lf 7600842271574581174410) (lf 119856968712216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96768768688294) (lf 114363102478478) (lf 139104664576181)) (node (node (lf 5972893719) (lf 15704342563) (lf 5972893719) (lf 5972893719)) (lf 12416622771) (lf 119311441764505) (lf 14093889000143992897598)) (node (node (lf 87421510402190) (lf 14630469699) (lf 87421510402190) (lf 87421510402190)) (lf 12550815914) (lf 63229100089443) (lf 3309885))) (node (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (lf 58827026554891) (lf 8560262142083443769480) (lf 7584210991)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 132505178595529) (lf 1892535)) (node (node (lf 32437673615379) (lf 11677769774) (lf 32437673615379) (lf 32437673615379)) (lf 12416639127) (lf 121510733439179) (lf 3285391)) (node (node (lf 1946361873) (lf 133054732320846) (lf 1946361873) (lf 1946361873)) (lf 68723839311901) (lf 13208364209916567371814) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 129207314800843) (lf 132506789224625)) (node (node (lf 117108257235091) (lf 102265185058846) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 120410819158163) (lf 8389615731)) (node (node (lf 102815008776339) (lf 128655075131446) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 68725718605853) (lf 3522847)) (node (node (lf 1466531) (lf 133055537627226) (lf 1466531) (lf 1466531)) (lf 4362575921) (lf 66528037642281) (lf 3490139)))) (node (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 133056611369066) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 129758144315562)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 61026049810471) (lf 1695823) (lf 2007157)) (node (node (lf 100615985488019) (lf 12885426211) (lf 100615985488019) (lf 100615985488019)) (lf 133603213598867) (lf 14564384919) (lf 16980476124)) (node (node (lf 86321998758028) (lf 14362869824) (lf 86321998758028) (lf 86321998758028)) (lf 67624059232299) (lf 6376087631) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 5973286983) (lf 132507057873069)) (node (node (lf 97316511015053) (lf 128653061865496) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 53331750412365) (lf 1135043461982863572)) (node (node (lf 828746454143238280) (lf 16241279011) (lf 828746454143238280) (lf 828746454143238280)) (lf 16443187381) (lf 136903762026649) (lf 8658067521)) (node (node (lf 10671538318) (lf 15704342595) (lf 10671538318) (lf 10671538318)) (lf 35738222026805) (lf 133606435250403) (lf 3522881))) (node (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 58829040082955) (lf 7449927759)) (node (node (lf 5570453523) (lf 10469769244) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 132505178546321) (lf 66528306077785)) (node (node (lf 50031738740763) (lf 133052584837166) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 120960977617098) (lf 3416479)) (node (node (lf 6509797393) (lf 1753184) (lf 6509797393) (lf 6509797393)) (lf 4362592311) (lf 15638257831) (lf 3440975))) (node (node (node (lf 918828892453707914) (lf 10939924496) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 981897982156300426) (lf 132506722107568)) (node (node (lf 117108525703317) (lf 14362591262) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 1089988771796639890) (lf 8255332459)) (node (node (lf 120409073901723) (lf 138550679928886) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3260709)) (node (node (lf 1384611) (lf 15435874400) (lf 1384611) (lf 1384611)) (lf 12953518256) (lf 132506789404873) (lf 3440993))))) (node (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 1482925) (lf 16912449632) (lf 1482925) (lf 1482925)) (lf 581699) (lf 1117024664621220008)) (node (node (lf 25840603750411) (lf 9664225296) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 7315628109) (lf 64329148555315)) (node (node (lf 30238650343447) (lf 128653464518686) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 7852466261) (lf 8255135803)) (node (node (lf 8043618172539944263818) (lf 119859250413626) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 136902151184553) (lf 139103053766813) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3457387) (lf 9597689991) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 118211393167559) (lf 62129722712141)) (node (node (lf 113811198697611) (lf 95667712540696) (lf 113811198697611) (lf 113811198697611)) (lf 91277957943850287122169870) (lf 100949364644900102929432590) (lf 68727329415221)) (node (node (lf 6715326495144419672198) (lf 1753251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074931) (lf 1777753) (lf 1056831)) (node (node (lf 1302559) (lf 128655746220096) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 6510338129) (lf 3309881))) (node (node (node (lf 110511187435657) (lf 3506547) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 15638012103) (lf 139104396091565)) (node (node (lf 114910844559501) (lf 86871887822876) (lf 114910844559501) (lf 114910844559501)) (lf 26941189333009) (lf 53331750412305) (lf 2040039)) (node (node (lf 972878684850651272) (lf 102266258800686) (lf 972878684850651272) (lf 972878684850651272)) (lf 11437260579666835947558) (lf 52233044189259) (lf 8657969217)) (node (node (lf 6509813789) (lf 14362984526) (lf 6509813789) (lf 6509813789)) (lf 68723570860085) (lf 860261) (lf 3293509))) (node (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 99740291233316286277107722) (lf 111225898279995991999184976)) (node (node (lf 12013723795) (lf 133051376877596) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 63228026183699) (lf 13872528070709319761976)) (node (node (lf 102815008792731) (lf 12214362166) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 1810525) (lf 3383707)) (node (node (lf 6510092305) (lf 16242098290) (lf 6510092305) (lf 6510092305)) (lf 4228341791) (lf 1908841) (lf 3293523)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 16643981413) (lf 56628003282983) (lf 56628003282983)) (lf 696393) (lf 109412288176133265261412394)) (node (node (lf 43433863667727) (lf 9664462864) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 14832771277) (lf 13651140117479000129586)) (node (node (lf 87421443301523) (lf 138549069316126) (lf 87421443301523) (lf 87421443301523)) (lf 63225610002451) (lf 14295916693) (lf 114852675792889672658419772)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 9150418326558640242840) (lf 995415378645057692) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 113811198828687) (lf 10201096216) (lf 113811198828687) (lf 113811198828687)) (lf 97318524477583) (lf 114912858267791) (lf 139104933028083)) (node (node (lf 7896026205551422750854) (lf 1335397) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852236853) (lf 66526963769369) (lf 909407)) (node (node (lf 17044242358287) (lf 138551351017536) (lf 17044242358287) (lf 17044242358287)) (lf 94905178124557991190806554) (lf 6510288977) (lf 3473723))) (node (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 14027399305) (lf 7584211051)) (node (node (lf 936845489248256140) (lf 100066027552796) (lf 936845489248256140) (lf 936845489248256140)) (lf 62125695688721) (lf 62128917192721) (lf 1990871)) (node (node (lf 50029725442067) (lf 14362722350) (lf 50029725442067) (lf 50029725442067)) (lf 101717107957911) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 4362330129) (lf 126457662455886) (lf 4362330129) (lf 4362330129)) (lf 35738221977629) (lf 57731273482311) (lf 3260743))) (node (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 129207314784459) (lf 132507057856721)) (node (node (lf 14161436819) (lf 10940039198) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 120410953392339) (lf 16712016057)) (node (node (lf 102814874558603) (lf 12214599734) (lf 102814874558603) (lf 102814874558603)) (lf 94300641436780481642561560) (lf 53332555816989) (lf 3293463)) (node (node (lf 811043) (lf 126458467762266) (lf 811043) (lf 811043)) (lf 1581121) (lf 66527500755017) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 56628003266567) (lf 136354877866086) (lf 56628003266567) (lf 56628003266567)) (lf 1745097) (lf 129207851638955)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 61026184060967) (lf 14832738445) (lf 16309313747)) (node (node (lf 118208171548823) (lf 12215148598) (lf 118208171548823) (lf 118208171548823)) (lf 133602810945683) (lf 14832803989) (lf 139104597410012)) (node (node (lf 121506572230805) (lf 138550948364346) (lf 121506572230805) (lf 121506572230805)) (lf 33539064487963) (lf 6510338139) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 1035941177416278150) (lf 110016824881924623227781164)) (node (node (lf 7600842271574581174406) (lf 10201333784) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96768768688270) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 84122774184073) (lf 15704809578) (lf 84122774184073) (lf 84122774184073)) (lf 12148170901) (lf 136903762043081) (lf 8658067577)) (node (node (lf 87421510402190) (lf 786499) (lf 87421510402190) (lf 87421510402190)) (lf 12550815898) (lf 106993846205060452603936802) (lf 3350935))) (node (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (lf 90067113590792198824411146) (lf 1663051) (lf 7449960551)) (node (node (lf 1812127763) (lf 113260167282716) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645356941328) (lf 114912858284177) (lf 1761463)) (node (node (lf 50029859659795) (lf 126455514972206) (lf 50029859659795) (lf 50029859659795)) (lf 12282290327) (lf 121510733439131) (lf 3293443)) (node (node (lf 4362313753) (lf 136353267253326) (lf 4362313753) (lf 4362313753)) (lf 95507501207548606221221916) (lf 13208364209916567142438) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 3288703019) (lf 120410416439435) (lf 132506990739664)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 133605361377491) (lf 8389615723)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 68725987057749) (lf 3178789)) (node (node (lf 1859747) (lf 136354072559706) (lf 1859747) (lf 1859747)) (lf 4362543153) (lf 108807456308923179341512744) (lf 3244381)))) (node (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 136355146301546) (lf 100617059360903) (lf 100617059360903)) (lf 56630151028807) (lf 1062978719843958954)) (node (node (lf 113810124972175) (lf 85772107743256) (lf 113810124972175) (lf 113810124972175)) (lf 61026049810447) (lf 44535523106831) (lf 68727597867123)) (node (node (lf 118208171532435) (lf 12886237248) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 14430134471) (lf 139104597410012)) (node (node (lf 990878240020267148) (lf 119859653066816) (lf 990878240020267148) (lf 990878240020267148)) (lf 67624059232283) (lf 6376087583) (lf 3473719))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (lf 12416589993) (lf 7047028807) (lf 139104127639757)) (node (node (lf 97316511015049) (lf 131951596797976) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622125) (lf 62127843434573) (lf 1135043461982863540)) (node (node (lf 972861642219094152) (lf 16241680498) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443154581) (lf 136903761928345) (lf 8658034801)) (node (node (lf 87421510402190) (lf 16107044931) (lf 87421510402190) (lf 87421510402190)) (lf 35738222026797) (lf 128658297348258) (lf 3547567))) (node (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 58829979639883) (lf 7449927727)) (node (node (lf 82814444134824463330082835) (lf 10469810204) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 1080978823360118984) (lf 66528306077753)) (node (node (lf 50031738707987) (lf 136351119769646) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 990912328639266970) (lf 3449251)) (node (node (lf 6510092317) (lf 1753189) (lf 6510092317) (lf 6510092317)) (lf 4362592303) (lf 15504007367) (lf 3457359))) (node (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 1053955576194228362) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 119857371365406) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497287824) (lf 1089990970819895442) (lf 8255332443)) (node (node (lf 120409073868947) (lf 105565599039546) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 139103053766869) (lf 3309861)) (node (node (lf 1417379) (lf 15704342624) (lf 1417379) (lf 1417379)) (lf 1581240) (lf 132506789404841) (lf 3473761))))) (node (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 98967590600866) (lf 15435874405) (lf 98967590600866) (lf 98967590600866)) (lf 614467) (lf 1925227)) (node (node (lf 43433863536651) (lf 113259361976336) (lf 43433863536651) (lf 43433863536651)) (lf 11879686285) (lf 14027432139) (lf 64329148424243)) (node (node (lf 30238650327059) (lf 131951999451166) (lf 30238650327059) (lf 30238650327059)) (lf 63225878454323) (lf 14564368595) (lf 2072701)) (node (node (lf 8043618171440365453450) (lf 12483035194) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 136902151184537) (lf 139103053717661) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3539307) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 136355683172466) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 127007486189767) (lf 62129722712109)) (node (node (lf 96217938911367) (lf 100065759117336) (lf 96217938911367) (lf 96217938911367)) (lf 91277957943850287122137102) (lf 100949364644899552838074382) (lf 68727597867093)) (node (node (lf 7896026205551489900690) (lf 14631067738) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 7852171315) (lf 66526963769429) (lf 1007727)) (node (node (lf 2080595991) (lf 131954281152576) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 53332555800657) (lf 3359035))) (node (node (node (lf 900812294115631238) (lf 3539315) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 13490512009) (lf 1080994218401956012)) (node (node (lf 792713258540826760) (lf 10469269532) (lf 792713258540826760) (lf 792713258540826760)) (lf 62125695688745) (lf 62127843434513) (lf 2040023)) (node (node (lf 1269787) (lf 105564793733166) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 52233044189211) (lf 8657838145)) (node (node (lf 2080579601) (lf 119860592590926) (lf 2080579601) (lf 2080579601)) (lf 33539064438813) (lf 893029) (lf 3342661))) (node (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 120410416455883) (lf 111225898279995991999184944)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 12470512453668838203458) (lf 16712114409)) (node (node (lf 120407194837147) (lf 113261912113206) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 53332555817045) (lf 3391763)) (node (node (lf 319523) (lf 16644751480) (lf 319523) (lf 319523)) (lf 4228309039) (lf 66528037642343) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 696397) (lf 109412288176132714901618730)) (node (node (lf 87420906365067) (lf 9664503824) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349415) (lf 15906513101) (lf 13651140117478999998514)) (node (node (lf 118207768879251) (lf 11677319203) (lf 118207768879251) (lf 118207768879251)) (lf 102816619602099) (lf 14832836821) (lf 114852675792889672658288700)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 9150449853405433495704) (lf 1135028616763703452) (lf 3506479))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 6420178585566483398790) (lf 113259898847256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218744414351) (lf 113813078204559) (lf 136905641320629)) (node (node (lf 1253401) (lf 15435874339) (lf 1253401) (lf 1253401)) (lf 7852171285) (lf 12691792317210304249880) (lf 909375)) (node (node (lf 86441664369572064459407374) (lf 13825065027) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 102816351084699) (lf 106390194929471084095537232) (lf 3522875))) (node (node (node (lf 2885804043) (lf 3408249) (lf 2885804043) (lf 2885804043)) (lf 32438747488267) (lf 15638143177) (lf 7584211047)) (node (node (lf 936845489248256136) (lf 102265050841116) (lf 936845489248256136) (lf 936845489248256136)) (lf 62126769446957) (lf 132505178595533) (lf 1990839)) (node (node (lf 32437539397643) (lf 119858445107246) (lf 32437539397643) (lf 32437539397643)) (lf 12416639155) (lf 104576584825608357357895706) (lf 3219847)) (node (node (lf 6509813777) (lf 128656685744206) (lf 6509813777) (lf 6509813777)) (lf 68723839311925) (lf 57731273482279) (lf 3342663))) (node (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (lf 8633913990596238000266) (lf 120410282221707) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 118211795902611) (lf 136905641238745)) (node (node (lf 120407060603019) (lf 12214640694) (lf 120407060603019) (lf 120407060603019)) (lf 106115288719541) (lf 51133398294557) (lf 3408159)) (node (node (lf 1368227) (lf 128657491050586) (lf 1368227) (lf 1368227)) (lf 35738222010417) (lf 66527500754985) (lf 3391835)))) (node (node (node (node (lf 89070240874630) (lf 3178857) (lf 89070240874630) (lf 89070240874630)) (node (lf 88859811120682653817520134) (lf 138553901154406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1745101) (lf 129758144512202)) (node (node (lf 96216999387271) (lf 133050571571216) (lf 96216999387271) (lf 96216999387271)) (lf 34637770743847) (lf 15906480269) (lf 16309313715)) (node (node (lf 118207768879239) (lf 12482723875) (lf 118207768879239) (lf 118207768879239)) (lf 102816619585683) (lf 14564384979) (lf 16980541676)) (node (node (lf 121506572230797) (lf 12885450816) (lf 121506572230797) (lf 121506572230797)) (lf 67624059232307) (lf 6510338127) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 1035945575462789254) (lf 139104396091627)) (node (node (lf 7600842271574514024582) (lf 10201374744) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96768768655502) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 101715094462613) (lf 16107044899) (lf 101715094462613) (lf 101715094462613)) (lf 16443154611) (lf 119311441666201) (lf 8658067569)) (node (node (lf 10671571094) (lf 827459) (lf 10671571094) (lf 10671571094)) (lf 12550750362) (lf 106994141352965631956762658) (lf 3375425))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (lf 90068884532266470469812234) (lf 50033081294923) (lf 7449960527)) (node (node (lf 5570224147) (lf 14362574876) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 132505178595473) (lf 1117025763931635894)) (node (node (lf 32437673615371) (lf 128654538260526) (lf 32437673615371) (lf 32437673615371)) (lf 828762948696850582) (lf 121510733373595) (lf 3326211)) (node (node (lf 6509797401) (lf 138552290541646) (lf 6509797401) (lf 6509797401)) (lf 95509714830349899516968988) (lf 13208364209366475784230) (lf 3359055))) (node (node (node (lf 112711552966797) (lf 86871082516496) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 120410953375891) (lf 8389615707)) (node (node (lf 102815008776331) (lf 133053121708086) (lf 102815008776331) (lf 102815008776331)) (lf 136902151184567) (lf 68725987057741) (lf 3195173)) (node (node (lf 368681) (lf 138553095848026) (lf 368681) (lf 368681)) (lf 96718788228421268288241712) (lf 108807751488355205353373736) (lf 3318163)))) (node (node (node (node (lf 4764852231) (lf 3359083) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 138554169589866) (lf 127005875364007) (lf 127005875364007)) (lf 56630151012359) (lf 129207784521898)) (node (node (lf 113811198713999) (lf 86871619387416) (lf 113811198713999) (lf 113811198713999)) (lf 61026049777679) (lf 43435743043599) (lf 66528306159701)) (node (node (lf 100615985488007) (lf 1335363) (lf 100615985488007) (lf 100615985488007)) (lf 8929061901273753084066) (lf 14430134423) (lf 1056891)) (node (node (lf 120956816408724) (lf 12885688384) (lf 120956816408724) (lf 120956816408724)) (lf 32439015923739) (lf 6375989279) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 7047159881) (lf 139104127639725)) (node (node (lf 114908697059465) (lf 133051108442136) (lf 114908697059465) (lf 114908697059465)) (lf 26941189365777) (lf 53331750412361) (lf 1117027414004367540)) (node (node (lf 972878684850667668) (lf 16644333688) (lf 972878684850667668) (lf 972878684850667668)) (lf 1499191) (lf 1117012018962530504) (lf 8658034785)) (node (node (lf 2080612377) (lf 16241279043) (lf 2080612377) (lf 2080612377)) (lf 35738222026781) (lf 133056343859362) (lf 3178821))) (node (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 50033081278475) (lf 7449731119)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 1080978823225868432) (lf 13872528070710125199448)) (node (node (lf 50031738707979) (lf 138550143057966) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558569) (lf 120960977617050) (lf 3482023)) (node (node (lf 4362280977) (lf 15436791910) (lf 4362280977) (lf 4362280977)) (lf 4362592287) (lf 127008828350631) (lf 3490127))) (node (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 1053962173263995018) (lf 1990771)) (node (node (lf 954862087519248530) (lf 10603986974) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827363070096) (lf 1744981) (lf 8255332411)) (node (node (lf 120409073868939) (lf 12482797626) (lf 120409073868939) (lf 120409073868939)) (lf 136902151184565) (lf 121510733455517) (lf 3326245)) (node (node (lf 1482915) (lf 16107044960) (lf 1482915) (lf 1482915)) (lf 1581232) (lf 136905372803273) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3342691) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1368103) (lf 15704342629) (lf 1368103) (lf 1368103)) (lf 680003) (lf 109412288176133265261609034)) (node (node (lf 25840603750407) (lf 14362476560) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 14832738507) (lf 63228563054643)) (node (node (lf 30238650327047) (lf 133051511095326) (lf 30238650327047) (lf 30238650327047)) (lf 32439284424723) (lf 14832804051) (lf 68727329366109)) (node (node (lf 8043618172539877081226) (lf 12483076154) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9150449853405433594024) (lf 139103053652125) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 138554706460786) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 113812943986823) (lf 68726792478797)) (node (node (lf 113810124955783) (lf 102264782405656) (lf 113810124955783) (lf 113810124955783)) (lf 91277957943849737030778894) (lf 114912858300615) (lf 68727597867061)) (node (node (lf 7896026202252887867526) (lf 786467) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094107701) (lf 53332287332377) (lf 1007711)) (node (node (lf 2080595983) (lf 133053792796736) (lf 2080595983) (lf 2080595983)) (lf 94905178124558541550665754) (lf 6510321753) (lf 3391803))) (node (node (node (lf 900812294652502150) (lf 3277173) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 14564335817) (lf 1135037413930401964)) (node (node (lf 936828446616682632) (lf 10940022812) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416622097) (lf 62128917192781) (lf 2039991)) (node (node (lf 32437673631771) (lf 11677491246) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 51133398278219) (lf 3162371)) (node (node (lf 4362330137) (lf 13825212494) (lf 4362330137) (lf 4362330137)) (lf 68723570860077) (lf 958565) (lf 3162439))) (node (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 129206509478091) (lf 111225898279995991998988336)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 12470404363979179180050) (lf 16712114361)) (node (node (lf 102814874558611) (lf 14362787894) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 53332555817037) (lf 3162391)) (node (node (lf 352291) (lf 16913186940) (lf 352291) (lf 352291)) (lf 4228309023) (lf 62129454243913) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 131956831289446) (lf 30239724199943) (lf 30239724199943)) (lf 11953940565911115726914) (lf 130307900334283)) (node (node (lf 96216999387275) (lf 126453501706256) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349391) (lf 14027432077) (lf 13651140116928103333938)) (node (node (lf 87421443301511) (lf 11678277678) (lf 87421443301511) (lf 87421443301511)) (lf 102816485367955) (lf 16443449557) (lf 114852675792889672121417788)) (node (node (lf 6241361941) (lf 133053390143546) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 1135028616763637916) (lf 3522863))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 118211393151111) (lf 110016382146554406048989228)) (node (node (lf 7600842263877932630150) (lf 14362542104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 792729753094504590) (lf 114363102478534) (lf 139104664576213)) (node (node (lf 3825410071) (lf 15436374118) (lf 3825410071) (lf 3825410071)) (lf 93091568025198314593337364) (lf 136903762043093) (lf 778303)) (node (node (lf 87421577519247) (lf 1753155) (lf 87421577519247) (lf 87421577519247)) (lf 102816283967642) (lf 1859683) (lf 3178813))) (node (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 14564270217) (lf 7584211023)) (node (node (lf 936845489248239752) (lf 105563585773596) (lf 936845489248239752) (lf 936845489248239752)) (lf 62126769446953) (lf 114912858316945) (lf 1892567)) (node (node (lf 50031738724379) (lf 11677728814) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 104576584825607806998102042) (lf 3260675)) (node (node (lf 6510092319) (lf 131955220676686) (lf 6510092319) (lf 6510092319)) (lf 68723839311917) (lf 13208364209916567371846) (lf 3162443))) (node (node (node (lf 95118293049483) (lf 3539327) (lf 95118293049483) (lf 95118293049483)) (lf 8633913991695749628042) (lf 129206375243915) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 100066161770526) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 51133398229021) (lf 3490079)) (node (node (lf 1400995) (lf 131956025983066) (lf 1400995) (lf 1400995)) (lf 4362575929) (lf 66528037642313) (lf 3473755)))) (node (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 131957099724906) (lf 96218610196615) (lf 96218610196615)) (lf 14228750536) (lf 129758144512170)) (node (node (lf 113809185431687) (lf 136349106503696) (lf 113809185431687) (lf 113809185431687)) (lf 25841409253391) (lf 8707854109071898132620) (lf 1099011914909499570)) (node (node (lf 118209782161559) (lf 12483584058) (lf 118209782161559) (lf 118209782161559)) (lf 133603213631667) (lf 14564384967) (lf 16980541660)) (node (node (lf 121506572181645) (lf 113262583201856) (lf 121506572181645) (lf 121506572181645)) (lf 33539064422427) (lf 6510338079) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 1646665) (lf 132507057873101)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 1712209) (lf 139104664330421)) (node (node (lf 101715094462601) (lf 16107462768) (lf 101715094462601) (lf 101715094462601)) (lf 12416622741) (lf 136903762043033) (lf 8658067553)) (node (node (lf 10671571086) (lf 15435874371) (lf 10671571086) (lf 10671571086)) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 58829174317131) (lf 7449960495)) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 132505178579089) (lf 2039929)) (node (node (lf 50029859659787) (lf 131953073193006) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 120410684874907) (lf 3350935)) (node (node (lf 4362313745) (lf 14631485530) (lf 4362313745) (lf 4362313745)) (lf 4362592315) (lf 15638257891) (lf 3408207))) (node (node (node (lf 918828891648401546) (lf 9663963152) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 129207314768011) (lf 132506990543024)) (node (node (lf 99516339658901) (lf 113260301500446) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 133605361344659) (lf 8389615675)) (node (node (lf 120407194820747) (lf 136351656640566) (lf 120407194820747) (lf 120407194820747)) (lf 101717107875993) (lf 68725987057693) (lf 3227941)) (node (node (lf 10773348927599370633250) (lf 827488) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 12953518256) (lf 136905372803303) (lf 3375457)))) (node (node (node (node (lf 4764917767) (lf 3391851) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 133057014022256) (lf 127005338427527) (lf 127005338427527)) (lf 12027628456416746422278) (lf 1941613)) (node (node (lf 96217938911371) (lf 10200834072) (lf 96217938911371) (lf 96217938911371)) (lf 91276186993368266130636814) (lf 100949364644900102929465414) (lf 66528306159669)) (node (node (lf 118208171532423) (lf 13825761358) (lf 118208171532423) (lf 118208171532423)) (lf 8929043885775664726162) (lf 14430036119) (lf 1056879)) (node (node (lf 120956816408716) (lf 12885729344) (lf 120956816408716) (lf 120956816408716)) (lf 67623924949035) (lf 53332690051161) (lf 3522871))) (node (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 14027399367) (lf 130307900154029)) (node (node (lf 97316510998665) (lf 136349643374616) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688749) (lf 62127843434569) (lf 1135041812513849524)) (node (node (lf 7969822186296669536392) (lf 16912769148) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772796967) (lf 1117012018962432152) (lf 8658034753)) (node (node (lf 2080612369) (lf 16643981379) (lf 2080612369) (lf 2080612369)) (lf 68723839311931) (lf 133056612294818) (lf 3195205))) (node (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 99739700883462732043010058) (lf 1974385)) (node (node (lf 12013707411) (lf 128653330300956) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1728595) (lf 13872528070710125199416)) (node (node (lf 87421711769747) (lf 102266795671606) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 120960977551514) (lf 3514795)) (node (node (lf 6509764625) (lf 15705227370) (lf 6509764625) (lf 6509764625)) (lf 4228341815) (lf 15503777959) (lf 3162451))) (node (node (node (lf 43432789811215) (lf 102264245534736) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 6241755211) (lf 67627817787491)) (node (node (lf 1237015) (lf 10604027934) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 5973385299) (lf 8255266907)) (node (node (lf 6862900449933387776138) (lf 113262180548666) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136901614280857) (lf 139103053766861) (lf 3162407)) (node (node (lf 1417385) (lf 16241279072) (lf 1417385) (lf 1417385)) (lf 12953518256) (lf 136905372803241) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ae44582cb129d 0x2512516c5c50c61 0x2202168c2cb05a2 0xb46168887b0592) (w 0x13043278595093d 0x193432789ca945f 0x7940f585d09463 0x28d622384169467)) (q (w 0x28de25a843f0961 0x28e6507865112a5 0x28e4326865b12ad 0x28ee43288089473) (w 0x27f451ec1cf1209 0x29060e78900947f 0x2802521c8510f11 0x22da522c9f90bca))) (q (q (w 0x29262f28a478a56 0x2422525c8650f69 0x14ac45d4a4d839e 0x12c2527ca2113fa) (w 0x294e04e8a51899e 0x27e23dcc7610f71 0x213a523ca13148e 0x21444194a5590a2)) (q (w 0x14d420b4a57909e 0x296e432878494b3 0x29761ed83d91281 0x1fe642788510ff1) (w 0x1cc252fc5e50db9 0x212a530c76310c6 0x21943fb4a6390ca 0x299e432886294cb)))) (q (q (q (w 0x6e2534c8650f49 0x132c43a4a6b8226 0x223a537c90514db 0x1d744074a7183c6) (w 0x212a53ac5d514e7 0x19343988a6794ce 0x292c3c24a7794be 0x298e53187949497)) (q (w 0x156253cc1cf11f1 0x78445c4a7b88e2 0xac030801494fb 0x2a062428a3494ff) (w 0x21944184a838966 0x2242543c863150b 0x134c20b4a8983c6 0x112c01b4a8b899e))) (q (q (w 0x1d843b84a8d8952 0x1f0442488288ee3 0xada318c40f0c62 0x8441504a8f84c6) (w 0x2a4e12383b49523 0x238254aca5b1061 0x1cc254bc9ef0ad6 0x98c478486d90da)) (q (w 0x43c0dc4a9991da 0x2a761f089449537 0x2a7e4b083e711e5 0x2a861eb83d912bd) (w 0x2a8e3258653141d 0x2a964ec859313ad 0x23ea541ca830969 0x23f2553c5930b2e))))) (q (q (q (q (w 0x2a9e55389e90b36 0x222a554c24f0545 0x250a555c1cf0396 0x6ea556c3db07ae) (w 0xd841a14aaf8242 0x2ace1df83f49563 0xf8416482a11496 0x1a9c1e1870a9497)) (q (w 0x9c0234ab58e66 0x2ae61418714956f 0x2aee1d28a690f69 0x185255ec6350ce5) (w 0xdec1024abf8c6a 0x2b0e08981b49583 0x259a562c8ed1296 0x2b1e0da81110226))) (q (q (w 0x52564c0ab036d 0x2b3604f8acb9246 0x2b3e4a080ab12c9 0x2504489809f0029) (w 0x2b4e3b1885895a3 0x2b5608985350275 0x1f6a56bc7ff0ff9 0xbbc1ff47db906e)) (q (w 0x1f763ff87dc95b3 0x1d6c3cc4adb8f1a 0x2b7e1ef88f095bb 0x2b860b4816d0029) (w 0x1e9a3f5c8650fd5 0x1db63b68ae390ba 0x2a92572c9250029 0x24fc00a4ae79586)))) (q (q (q (w 0x246e48d801495d3 0x52575c9290029 0x57c0b08aed922e 0x103c3ab87c495df) (w 0x13d400a4af18efa 0x21a6434873095e7 0x2bd638c828707f9 0x2962560c3811581)) (q (w 0x2ac4e24a598a62 0x2844e24af7929a 0x1d743c54af995ca 0x2bac05089c695f7) (w 0x270c050801495fb 0x16544ec4aff9246 0x44c57fcaff1603 0x2c0e0db81b50216))) (q (q (w 0x2c164e380ab129d 0x252a579caf30ac1 0x602583c9c30156 0x520c0c183001e) (w 0x164c4fa418382ee 0x21943ca4b099406 0x1b8453183469617 0x1efa586ca0112d6)) (q (w 0x14b420787e710ae 0x19a43b0883a961f 0xf5c1f188f29077 0x2c4e070812a9623) (w 0x21aa58ac9130029 0x1e2e398878b106e 0x1d843c74b17854a 0x2c6e16a83fc9633)))))) (q (q (q (q (q (w 0x26644b3836113c9 0x2c7e2bf8416963b 0x1dba590c85d10b5 0xd84500475f8ebe) (w 0x6ea3b7c96b133a 0x2840db4b238156 0x2c9e16a8204964b 0x250a594c0ab0565)) (q (w 0x257c56083e505aa 0x1bc43864b2b922e 0x2cbe4918204965b 0xec2598c7bd081d) (w 0x2cce56081ef03e2 0x17ca59ac93f0409 0x1df259bc6510cb6 0x23ba3abc1f70eae))) (q (q (w 0x3942ae477d87b2 0x2cee04f81b69673 0x246c1f28175128a 0x6d259ec97b12c2) (w 0x2d060b88b3f8216 0x2c9a59ec97b167a 0x9fc1d84b2785b6 0x6ea5a2c3f91687)) (q (w 0x28448d4b4782f2 0x28404f89489693 0x5d40b88ae49697 0x98c1584b4d82f2) (w 0x2d265a48996969f 0x2ac5a8c3e51289 0x2b3a5a9c99712c2 0x2d4e5a983db07b2)))) (q (q (q (w 0x5c448d83d91629 0x5c400a4b5582ea 0xb8c1fc4b5782ea 0x2d6e571879696b3) (w 0x185a5aec4730029 0x2ac4564b5f8b72 0x5cc0da4b619146 0x2d9643287d496c7)) (q (w 0x27723f6c85d0fd9 0x28025b3c9e10bee 0x28025b4c7370e66 0x26a25b5c73b0e82) (w 0x28025b6c99d0e7a 0x1cfe5b687450e7e 0x2db64b5873d12ed 0x24a44a78b2707f9))) (q (q (w 0x290e5218798964f 0x2b25b7c2e907f9 0x2dc625984af00c2 0x275a5b9c37307f5) (w 0x15622cdc8f90b36 0x87415b4b7588e6 0x251432e899696ef 0x23cc1ed88ec96f3)) (q (w 0xf741f4894496f7 0x17942e94b7b96f6 0x2dfe487801496fb 0x374289819301f9) (w 0x2e0648f801481fb 0x2e0e4ec859711f1 0x2e164fc85971201 0x241c5c3c5b11205))))) (q (q (q (q (w 0x27fc2d889fa9713 0x23aa5c5cb890b2e 0x284a5c6c9290b2e 0x18025c7c9f90e7a) (w 0x2e4633b86750892 0x2e4e329864d142d 0x2dac4fe873d1441 0x2e5618683b096d7)) (q (w 0x2e5e223844d0cf1 0x255a41ac75d1069 0x25525ccca170cae 0x2e665cc86510c96) (w 0x2e6e4a7865713f5 0x2364501857113d1 0x2e7e2468648973b 0x2e86209841509b9))) (q (q (w 0xe241c5823b07f9 0x20725d1c3390dce 0x2e9e4258ba590ca 0x60a5d4ca570dc5) (w 0x6e40db810f0216 0x2eb621884b29757 0xe261c682010711 0xe360ff82030715)) (q (w 0x2ebe22984df0ac1 0xc7a5d8c4df0a41 0x2ece1d883b501ce 0x21025daca950cc9) (w 0x2ee63d48bb790a2 0xf2418483a70d16 0x123414186469777 0x19e433a82b1177b)))) (q (q (q (w 0x81c10889fd129e 0x1b7c1a185e3148a 0x1d8c3ac884b0f2e 0x1c84345883d107e) (w 0x27e42d8872f0e4e 0x2804501869b13f6 0x2f06242847c977f 0x2f162598bc3896a)) (q (w 0x2f1e02c805f0189 0x8444fe82e3129d 0x1e5c36f8343148a 0x20fc3b187591096) (w 0x1c843458bbf107a 0x27e42d8872f0e4e 0x2804501869b13f6 0x2f2e542881c9793))) (q (q (w 0x188452286090cca 0x18c13582e313fa 0xae41d983b1048e 0x24a439587270e42) (w 0x19d44fe4bcd93f6 0xff25e7c61f0c42 0x27e42d8838d179a 0x261417f8a0313f6)) (q (w 0xd5c3678bc90612 0x1b4c4b586cb13fe 0x2d0c1fe4bcd93b2 0xc244c28bcd1582) (w 0x24a41ab8bc905fe 0x27fc369896b0d9e 0x1b7a5a1c9d90d96 0x18845228609174e))))))) (q (q (q (q (q (q (w 0x280439587270e42 0x23640b188fc974f 0x1c841fa83d10396 0x10f458743d18e5e) (w 0x1b8436f862709fe 0x20f442786090d12 0x1edc3b1875b103a 0xb9444583d10f6a)) (q (w 0x18c1358ba713fa 0x1c841d983b1048e 0x27dc4d9872b0e4e 0x1b3c4fc85b11252) (w 0x1b2c4ff869b13f6 0xf4615c8a0113b2 0x1ed421ec8651079 0x26141848ab30d16))) (q (q (w 0xe1c101833107a2 0x1c9c39082b90476 0x16c44b583570e5e 0x1a6c4fd86cf13f2) (w 0x267450086cb13fe 0x27643698389025a 0x2f3c1218b9087a3 0x2e9c30489fd0c3e)) (q (w 0x1ede1ab872b0e4e 0x178c33c8bbd0ce9 0x20743b1884b0dbe 0x91c5d387b713fa) (w 0xbfc18489850762 0x1a6c5a183d1177e 0x25ac4fc89ff0b62 0x27ec36986cf0d96)))) (q (q (q (w 0x1c844ec8a011406 0x187c33a43d186ae 0x167c2f187090f6f 0x1c9c39086e10dbe) (w 0x6d22cfc8591096 0x2196089884f82f2 0x1b4c1c4890913e6 0x19d42468646961f)) (q (w 0x19e25a1c2430cf2 0x191c208848d0c02 0x2d0e3678b431722 0x2bdc4e2842f0965) (w 0x12ca5d3c17916ae 0x5ec00a842f0152 0x165c2ca8aa711ee 0xa2c2ca8593174e))) (q (q (w 0x27142178bc2974f 0x2ef60bc8b4d15ee 0x17943318bcb0c11 0x2e145c489050c42) (w 0x12dc5de8bc39206 0x18c135828b174e 0x164c39587270e42 0x91c0f785970b2a)) (q (w 0x2f0a5e6c6cb0d9e 0x2f0e39587270e42 0x165c5e68ac30b46 0x168e36586cf048e) (w 0x45421784eb0a41 0x133400a841714b2 0x2a9c47b817b09a2 0x9ac1458ba7177a))))) (q (q (q (q (w 0x16542c983b300c6 0xe240f783d10b2e 0x21944854ba78da6 0x2c3c5d385a31612) (w 0xe241e885970b26 0x80c1c345a38da6 0x121c23d4b0f83fe 0x2ef62ae8561174f)) (q (w 0xa2c57b8bcd8156 0x2f0c04e8a6c979f 0x242448588f7120a 0x9ac5a182b5179e) (w 0xe1c007823b046a 0xcc418f80eb075a 0x165c2ca85930b46 0x1b3c12381ef07a2))) (q (q (w 0x168e3698b0f0d96 0x23dc2b0851b0969 0x29b62cb8595154e 0x17c53681130375) (w 0x168c136806300ce 0xf443698389161e 0x17c0db45a383de 0x2c3c18a83b29787)) (q (w 0x2ac565826b04de 0x7bc5e181b7014e 0x2ac1a782b497a3 0x9b4137827f161e) (w 0x270c5e8806302f2 0x7bc2d18aa51706 0x23522d1c3d10b2a 0x2a944cc816503b6)))) (q (q (q (w 0x8ec17a4bd187a2 0x8441278a4a97a7 0x25fc4ea89cd139e 0x265c4b289cb1292) (w 0xe1a525c72b0e42 0xc7a5eac1f903fa 0x1b2c1d881710662 0xe225ebc6d317aa)) (q (w 0x2f465e886d314d6 0x2f545ecc0a70029 0x2d0c5254bd58da6 0x2e04052809317a6) (w 0xf442ca835717aa 0x2f5c3678bd100ba 0x292e3698b0f0b46 0x266c04d81e31111))) (q (q (w 0x164c5258173138a 0x292e5e883d10b2a 0x248c4e1817317b1 0x2f4402e8a4b154a) (w 0x221a525c3d10b2a 0x26c1e8899903c6 0x6d2587ca4b036e 0x2c3c5ea8b438236)) (q (w 0x2c3e52581b70142 0x270c3698ac30711 0x78c4cd4bd18b2a 0x2c3c5e84bd39112) (w 0x1482525c3d11496 0x2f462568b0f94b2 0x13d4086856108ca 0x18842f2866297ab)))))) (q (q (q (q (q (w 0x1d8c482883117af 0x1a2420b883d09a2 0x148425b84df09d6 0x1c8421781150966) (w 0x241c34d872b0e4e 0xc725edca590d96 0x3c407683311766 0x4342908423082e)) (q (w 0x29645ed801509ea 0x2a9c536847308ca 0x165447b890b171a 0x2e1436586d30b2e) (w 0x525eecb830d9e 0x78c43a80970122 0x2e345538bdd17aa 0x165c479859511ee))) (q (q (w 0x78c43a4bdd9706 0x165c2ca88f7012e 0x12d42328bda97bf 0x230c570842f17be) (w 0x2e145c48bdd03b6 0x1b4c36786cb0712 0x242c48188f711e6 0x24245c18aa7171a)) (q (w 0x165c2ca85a31496 0x5bc1db438987a2 0x91c17f830911e2 0x207441e860d0d16) (w 0x14ac370884b0ec6 0x114c2328bdb113a 0x1c9c390842f096a 0x23bc2ca88f70e56)))) (q (q (q (w 0x1b2c483869b0da6 0x2e9442c45a38b2e 0x241431087090c0e 0x105c21184b309a2) (w 0x13d42ae85630afa 0x114c2398465002a 0x1c842d18ae114da 0x2e34553872b0e4e)) (q (w 0x1b3c5c2859511ee 0x2e0c36589070d36 0xedc47845a38b2e 0x1a2c12382ff0612) (w 0x1d8c40e883d0c1a 0x227429586e11096 0x114c239801517aa 0x23dc39587270e42))) (q (q (w 0x241c36988ef0b2a 0x2412525c5970d96 0x12dc20b84d117ae 0x2f5e39587210916) (w 0x20c45eb851b16e1 0x20f404880a30ec6 0x13d42758689002a 0x292c2b0855f09be)) (q (w 0x165447b872715c2 0x165c36589070d36 0x2f7621e883096e3 0x137c2758bd70d12) (w 0x1c9c2b0855f095e 0x2f5e36589070d36 0xb2c30f86771209 0x207415286070572))))) (q (q (q (q (w 0x1cbc39587270f0a 0x1144275841697c3 0x1b7c29185e30a42 0x2f843b1884b0dc2) (w 0x1c8422984650952 0x21743cb4be180f6 0x1a2c1a18be3907e 0x5bc4788be58612)) (q (w 0x21d41088be117ae 0x25c011802b11da 0x168c5b8842f0152 0x2e34553872f0e4e) (w 0x1b4c477859511ee 0x241c34d86cf170a 0x168e2cb8b830d96 0x2dc612382ff0761))) (q (q (w 0x1e1c3cb82a70686 0x1cbc395883f0eb2 0x1434245859097cf 0x1a2426f85210ab2) (w 0xac0bf84af17ce 0x174056800b085e 0x84403d8aa70e4e 0x2f9e5c186cf170a)) (q (w 0x2f5e5eb851b0ac1 0x1c34569cad31079 0x1c8418483c90d16 0x2f9c4764be98e4e) (w 0x17400a80a9012e 0x2fa4478817b171a 0x23bc36589071186 0x2a9c4858b830da6)))) (q (q (q (w 0x2fae21784b497cf 0x5ec5f3817d002a 0x2e145c68aa717ae 0x230c5f488f10d9e) (w 0x23bc36589070d36 0x2f9e4858b830da6 0x23dc5ed81d51139 0xeca5edc5970b2a)) (q (w 0x14345f6c52101c6 0x5ec27a855d0b22 0x11cc2328bdb002a 0x2e342ca88f717ce) (w 0x230c2bb8be911e2 0x1a6c1ab89030b46 0x1b2c5c489071212 0x1b4c47786cf170a))) (q (q (w 0xf442cb890b1706 0x19cc4824bef954e 0x1c242f185e50c3e 0x1d8c42588590dbe) (w 0x3b417f868b107a 0x144c5f7851f094e 0x13d40bd855d0b22 0x1c9c3908bdb002a)) (q (w 0x1a6c5f488f1171a 0x11cc36988ef120e 0x230c2bb8be708ca 0x1b2c5c4890b0b46) (w 0x240c5c186cf170a 0x165447b83571212 0x2fbe55383d10b2e 0x292e005817b1495)))))))) (q (q (q (q (q (q (q (w 0x23b443a821117c1 0x29fc05480970046 0x2fbc2568a4b002a 0x2fa44788be708e6) (w 0x1a6c2d188c30aee 0x23bc5c28b89120e 0x23dc36986cf0d96 0x2a9c5c6890b1206)) (q (w 0x16541ab89091706 0x2fa25f0c3d10b2e 0x245c4638bef8aee 0x16c4581817902ca) (w 0x24cc49d838b0d36 0x7e40fe8913125e 0x16542c98af9002a 0x2f8405380a107a2))) (q (q (w 0x2fc636586cf0da6 0x16445f9c50d0a41 0x15842ae8465095a 0x164608d817309ea) (w 0x260c5fac1710369 0x1a6c2d8857717d2 0x25a44f589f111ae 0xf442c9859113da)) (q (w 0x46c36586cf0da6 0x6d22c8cbe117e2 0x2fc408d859102be 0x90c228459197c2) (w 0x2fde42586e297e3 0x19cc3c285e30ec6 0xae411d82f70546 0x191c4c0824f07fa)))) (q (q (q (w 0x9ac23284a9076e 0x394071838d0ac2 0x1cbc395872106a2 0x26c055807b06ae) (w 0x165458389df1246 0x2c0c1e888af0a56 0x2840538acb02e6 0x2fe61c48be1154a)) (q (w 0x2f2e3338bcb0c15 0x2b2c0b98bf90369 0x2840538591154a 0x17c5d3459197c2) (w 0x5e41db85610aba 0xbfc18484df12fe 0x167a5d3c68b0d12 0x22b44e78ac105d2))) (q (q (w 0x1b8436f852b0bca 0x2e9c41e87631096 0x272c4e8869b0b62 0x1b4c36786cb12ca) (w 0x247c4e189c5139a 0xd5c39387210b22 0xe241e885950b26 0x46c00a438997c2)) (q (w 0x11cc2cfc11f0b23 0x2842560c5610376 0x278a5fcc6cf0d96 0x2fe65fc89dd0d92) (w 0x47c5fdc1d511a9 0x3840bb8165002a 0x2f841c481b9036e 0x1b4c1c54bfd87a2))))) (q (q (q (q (w 0x2ffe0fc81fd1246 0x6dc070811f0305 0xcc41d941838372 0x2ff40c188ae9803) (w 0x2ff65f0838917fe 0x2eac0dc81131245 0x2ff61c48be117fa 0x6e40db811f1699)) (q (w 0x1a2c184898317ff 0x1b844258763107a 0x29ac4588c038a56 0x27ac4f885b10d36) (w 0x1b4c36786cb12d2 0xe245fe8aa513da 0x164c1ab87270e42 0x60a1c4cbe107a2))) (q (q (w 0x46c5b14bfd927e 0x2840538ae916c7 0x27544f38bfd180b 0xf442ca83891612) (w 0x2d8c00a438997c2 0x301e05080a717fb 0x2b060dd851d1581 0x27944f98c070305)) (q (w 0x2f841c4893d13a6 0xe261e885930b2a 0x27844a582e30ce9 0xd0c30f86210422) (w 0x1d6442c87970e1e 0xe9c3d287a70ec6 0x23541e483090aee 0x5140bc81651302)))) (q (q (q (w 0x2a9439787270e42 0x259c0db89d91706 0x27744f189e713be 0x1b0436186c706ae) (w 0xe243628b830dd6 0x7845d588ae87a3 0x26644ec8be19246 0x1b145c18aa507a2)) (q (w 0xedc4c043d18712 0xd0c123824f05fe 0x1cac3c28795054e 0x290c1a14c098e5e) (w 0xbfc606c2a71817 0x1cac5d983b3048e 0x93c6064c0f8e5e 0x303c4c08c0d8612))) (q (q (w 0x5cc0f1899906fa 0x29c04d8015110e 0x270c4b382110142 0x278c4ec892313be) (w 0xd5c397872b13ba 0x2a9436086c30d8e 0x2e0c5808b0700f6 0x1cac6064c0f8d8a)) (q (w 0x303c1e84c0d8e5e 0x2d5c1d943898712 0x16644f443d1814e 0xf440bc8c0f938e) (w 0x1d1a608c9290766 0x1c3b98c1390aa 0x92c1288c1583ee 0x6fe0df888a8497)))))) (q (q (q (q (q (w 0x271c46c8aeb012e 0x2a9c2ce816f02f6 0xecc02e8c1111fa 0x1ec4ff8c0d130a) (w 0x1a743704c1785fe 0x7dc31285f49833 0x7541e94c1b8b86 0x15cc350870d03c2)) (q (w 0x306c0fa85e90c66 0x116420785271832 0x42412886090c1a 0x209c3a58769000e) (w 0x1dcc3d787bd102a 0x1f2c3a4874d0ea2 0x7c20f87c70f92 0x17542e184030876))) (q (q (w 0x1e6440683470ba2 0x1d6c4258859103e 0x1e1c3c487630eb2 0x1cac39387210f0a) (w 0x16c42cb85950e5e 0x23c404d887e83eb 0x24c444425192fe 0x521e9c179169a)) (q (w 0x23dc43a817b012e 0x1741e98aa7171a 0x16542c98251076e 0x5c12542518b2e) (w 0x116614588f5015a 0x11640bc83ff1335 0xbfc0f483b700ba 0x301c4c04459848e)))) (q (q (q (w 0x25fc4c188f1122e 0x149e2cb85950b26 0x24ac47f83d11391 0x78c161852708b2) (w 0x91c15c8251016e 0xc0c0fa82a7054a 0x1cbc3958c0d0616 0xbfc0f4807b0712)) (q (w 0x7d62cb85950b26 0x27444f88c0713c5 0x165c0fa893b120e 0x7d660b85930b2a) (w 0x273448183d11315 0x28642ca85970612 0xbfc0fa89fb1266 0x94629586e083eb))) (q (q (w 0x1d8c45786991096 0x13dc6048b030d2e 0x284053801502e6 0x279449189c30b76) (w 0x1b0403d872113be 0x1b2c5c18aa51602 0x7d436589d90587 0x27620fac5c905fe)) (q (w 0x17245df84598d8a 0xc640538afc8d43 0x1b2c58089c71822 0x1a844ff86cb1706) (w 0xa9c4fd824f130a 0x1d6c3c482a50572 0x1ec0fa83430f32 0x2602350c72b0e5e))))) (q (q (q (q (w 0xb0c05080150632 0x248c4e180a7049e 0x16543658b8313be 0x1d3625486788587) (w 0xb2c2f1856113c2 0x1a3c44385d109be 0x278c0bc809b0b62 0x1cac3938aa51386)) (q (w 0x38c0da47518572 0x29c5a683b48f5f 0x1a6c2d88ba68f97 0x274c4ea89d1138a) (w 0x1c9c3a886c50f96 0x203c3cb8759107e 0xa94123879b0eba 0x1a8416185950b26))) (q (q (w 0x1e643ad8789054e 0x1cac39781f50686 0x27b23a8c5c900f6 0x277c3e5c9cd180e) (w 0x24ae2ca85931266 0x24ac12787510a4d 0x1e643ad8789054e 0x1cac39781f50686)) (q (w 0x24223a8c6a100f6 0x1b14345892b8d36 0x2e0c4858b89120e 0x1a842cb82c30ea2) (w 0x1d6c41f8789054e 0xd0c3cb87990eb2 0x1cbc395872703ea 0x149a0fac5c900f6)))) (q (q (q (w 0x15dc5f48be71496 0x168c34d80151186 0x242448380a90146 0x23dc485890311da) (w 0x2e3455385950b2e 0xb0e5c186cb0d8a 0x40c586852317d9 0x2f542b088b3095a)) (q (w 0xcf4397872102f6 0x27fc3628a010d36 0x13d42ce89c70d96 0x1d4642e883e8d43) (w 0x2bac3508be51309 0x1a6c4e380a90146 0x23f450089ff0b3a 0x2e2c1618a03129e))) (q (q (w 0x2e0c55386c50d96 0x1a860fa872f0e4e 0x2bac0b984f51779 0x2c0404f80a513d2) (w 0x2c144a784990b32 0x5cc27a8bce9393 0x2bdc4a480a51702 0x243c5fe4a4b9696)) (q (w 0x292c582c0ab014e 0x16545838af71696 0x1a84586c9c90b26 0x2f8c1a241f583ea) (w 0x1a8639787270d16 0xbfc18483b31309 0x2f5445981030d42 0x280c3628a010d36))))))) (q (q (q (q (q (q (w 0x28c0548aeb13fe 0x253c47e859d138e 0x2a9c3658b8b0586 0x7d41088b0d1706) (w 0x23645dd89849713 0x2e240a28ae102f6 0x271c05480a315d6 0x28044ff859d0d36)) (q (w 0xb0c501894f11fa 0x2e3436286cb1716 0x8445868b83154e 0x7d6397872703ea) (w 0x27e4161c6cf13b1 0x26025c4c1f5161b 0x2e0c49189c307a2 0xf444c44ba78b2a))) (q (q (w 0x1b3c4e5892f170a 0x165417f8309174e 0x301c4f543d197f2 0x1b3c4e5892f170a) (w 0x6d25ddc5950b26 0x1e545dfc34501fe 0x1c84370884b0ec6 0x29c56581730e5e)) (q (w 0x2f3e2ca89c30142 0x2f3c2958b3f115d 0x2840538acb02e6 0x2a945c185951386) (w 0x2eec4ee86c313ca 0xf460fa8b8907a2 0x277434d86c313c9 0x28525c4cbf913ce)))) (q (q (q (w 0x1b143678a130d36 0x7d45fc83d11712 0xf460f1896083eb 0x301c4774bbb90fa) (w 0x1b4c489896912ca 0x16542c981f5179f 0x93c1534be58b2e 0x2fb608c81b497cf)) (q (w 0x2840538acb02e6 0x2a945c189c312ce 0x7d42ca8be517fb 0x25ac36989d897cb) (w 0x7d60fa8be51813 0x2c0c5f2c3651165 0x1a2c5f183489823 0x28025f1c72f0e4e))) (q (q (w 0x1e1c1534c119822 0xa9415c83f8982f 0x30761fd876e9837 0x276460fc6d30d8a) (w 0x52610c1f50712 0x28c5c6889d17aa 0x292c47b4c238156 0x15dc5f488f09497)) (q (w 0x2b8400a88c302f6 0x28c5538b8d1846 0xa2c52580ab0152 0x308e2cb85950b26) (w 0x3741ff80bb0271 0x22740568015021a 0x2ee02e8b8d11e6 0x2ec0b983fb1235))))) (q (q (q (q (w 0x2fbc46940bb80ba 0x5e40b280a70a4e 0xfec47945278b2a 0x165c1c480bb0a4e) (w 0x172436a8c2306c2 0xd9433e833d0dae 0x11205dcc2103ea 0x4e409e823d089e)) (q (w 0x26c00a83ff01ba 0x266c45881af014e 0x2ec47d89c5124a 0x16542c9838900ba) (w 0xd941b08c210b2e 0x2c0c45040bb83ea 0x22b2293cb81180e 0x2be429380a11606))) (q (q (w 0x2f545ae45279686 0x2e3447b889d17ae 0x5025aec527154e 0x2f5c2328c2394b2) (w 0x165455388f7113a 0x1b5c2e486d50b2e 0x6d42d8867d067a 0x2ec5ae80230056)) (q (w 0x165c2ca85930712 0x16c40fa83651842 0xcf436b85c90daa 0x30144ea40bb8cfa) (w 0x1b5405d8b091216 0x30842cb85950b92 0x2ee36b867d067a 0x275449f8c0713cd)))) (q (q (q (w 0x301c4e5493f9612 0x2d76367892f13d6 0x28458181731595 0x2f5e4e188af014e) (w 0x2e125aecb5d154a 0x2ec5ae8b830d9e 0x16542c981f506ca 0x1b3c4f240bb9842)) (q (w 0x1b144ee4b5d9426 0x2e9a5aecb5d0d86 0x3fc0718be30612 0x270c05080a71596) (w 0x5cc0da8b830b2a 0x29c05082111596 0x2a945c189c3160e 0x2ec5ae85b10b2a))) (q (q (w 0x24f46034ba79842 0x27cc4848be393a6 0x16542c98ba70d8a 0x2ee05d8c210b2e) (w 0x2e9e50d83611345 0x27344f68c071205 0x24fa602c93313be 0x2f8c4f9493f8d36)) (q (w 0x24ac4854be3927e 0x24fc5f189e49257 0x77c457493f9256 0x5cc04d88871606) (w 0x270c05080a71596 0x2e0c5528c210b2a 0x301405d893f0d8a 0x30842c985950b2e)))))) (q (q (q (q (q (w 0x1b0436289e28177 0x289436589e497c7 0x301c4f84c0597c6 0x1b2c483893b13a2) (w 0x2a945eb8b82980f 0x2ec6028365180e 0x165c2ca859303ea 0x1b344f140bb9842)) (q (w 0x1b2c4ba41f592ce 0x2ff20fac1f50da6 0x16542cb80bb179e 0x1a05dcc210b26) (w 0x10d23a3c7490e8e 0x5940db4749887e 0x2eac5fd88ae979f 0x2e0c5e789d91246))) (q (q (w 0x12ca5ebc0bb154a 0x2ce40dd4bfd8066 0x1a6c3464b3982e6 0x301e0b98aea980b) (w 0x1d2625a87490961 0x1e1a610c27f04d9 0x308415a4c2590ba 0x7bc15b4c27856e)) (q (w 0x309e6138c2983da 0x30ae1af8361117d 0x2fba112c1ed0449 0x231c48b85b10d36) (w 0x24cc489892f1276 0x2ba45758015127a 0x7bc0f883b717df 0x2b0408f811b0022)))) (q (q (q (w 0x1b1436980bb0376 0x2b065eb86cb0d9e 0x2fbc616c00d0305 0x2b040bb817902e6) (w 0x1b1436980bb179e 0x2b065eb86cb0d9e 0x2fbe4c8824f12b5 0x30be4a083611289)) (q (w 0x30c64cb81db11a5 0x16544e84c338b2a 0x16544b24c3593fe 0x16544e94c3792d6) (w 0x16545014c399402 0x24a40c14c3b93aa 0x2522619cbcf1866 0x81c1088067056e))) (q (q (w 0x14741a38b810ac2 0x1e5407f811f0236 0x212c0bc87630376 0x14ac5f486e112fe) (w 0x22b42d8857706ca 0x16544e689cb11a6 0x1a6c367872f0e42 0x30f6033856097d3)) (q (w 0x47c08d851d15d6 0x26140bc83b70376 0xd945e482ff0612 0x2f3c5358be91166) (w 0x30dc61c8c3b1866 0x1b4c05d8ac1186a 0x2f5c36586cf0d8a 0x164c2ca89c49583))))) (q (q (q (q (w 0xd9460149c5981e 0x1c9c3908a6b1162 0x27cc34d86d312d2 0x1b2c2c989f10d8a) (w 0x27b44f589f10b62 0x2f2636586cf0b26 0x2fa61df83fb1339 0x2fa43868545074d)) (q (w 0x1d8c3ad88590f52 0xc24345883d1082 0x151639787270e42 0x2e7430681631525) (w 0x261439587270a86 0x1b14500869b0a8a 0x1b3c4fc89fb0b62 0x25ac36589ff13d2))) (q (q (w 0x2c245e483890da6 0x150e05d8bd71582 0x3fc08f8c110d41 0x1b4c4b586c50376) (w 0x11f2350c6cb13fe 0x10bc25a84b3099a 0x27f43508b5702ea 0x20842a187090c42)) (q (w 0x21043b1875b10b2 0x1c9c390868b107a 0x1a6c2a289851252 0x27ec2d886c51402) (w 0x27fc4f486cf13f2 0xe24369896b0d96 0x2b0458489c51792 0x2f122a1c0bb17ae)))) (q (q (q (w 0x1a865ab8175085e 0x46c25a806715d5 0x6ec1db851f023e 0x26142a182ff0d42) (w 0x27a42d8869b0a8a 0x25ac50089f913fe 0x27145e4892913f6 0x2ec1c48ac11612)) (q (w 0x1b2c36786c50da6 0x2a4c306454397ae 0x1a2c420875b1042 0x158422983b305fe) (w 0x27f22a2c72b0e4e 0x208426886070c42 0x114c232875b082e 0x1a2425a84b31082))) (q (q (w 0x1c9c26f851b09d6 0x1b14500869b0e56 0x1b82350c6cb13fe 0x2b062918a5917ca) (w 0x6fa5e4c211068d 0x181c31089fd09aa 0x114c259872b0e4e 0x16744e3842f096a)) (q (w 0x2fa60de88b297cb 0x212c5608521022a 0x11945f2881d0ec6 0x2364575842f096a) (w 0x15140bd816f02fa 0x1a6c369896b0e42 0x1b2c4ff86c51402 0x20762ce89c70d42))))))))) (q (q (q (q (q (q (q (q (w 0x309c21780310a41 0x23644a78ae102da 0xe9c1d583c9049e 0x27ec3978727028a) (w 0x1b2c4ff89850612 0x253a5f2c6d312d6 0x93c4ce89fd16b2 0x1c2430683bf0c42)) (q (w 0x15842b184530e1a 0x1cac39387210aba 0x2b0423284b49807 0x20846018be50a2e) (w 0x1d6c42588590f52 0x1a2c41e88410ec6 0x1a8440e89850612 0x23f434d859d138e))) (q (q (w 0x27ec4b58a0113fe 0xe2439387211406 0x2a9c36286d30176 0x2e143658b8b171a) (w 0xe265eb86cf0a86 0x168c350c1d51185 0x119452c889d06ca 0x23dc5538517096a)) (q (w 0x242436988ef0b2a 0x23c22d1c5970d8a 0x165c17f83090762 0x84415b88ec903b) (w 0x10642904be5840e 0xd242ea80ff1807 0x1d645f287971016 0x1c9c40e868b107e)))) (q (q (q (w 0x1b4c477872f0e56 0x241c36289090d36 0x23c240ec6cb0b2e 0x1c34461817b0792) (w 0x18c2b18ae1002a 0x12d45368559085e 0x2074123860d08a6 0x1c9c390882110be)) (q (w 0x2e145c68aa70e56 0x1a6c2ca88f70d9e 0x165c48386c51212 0x2f6a2d1c5a30d96) (w 0x230c21784b508ca 0x5ec0b7817d002a 0x1a2c18488f10a8a 0x1c9c2d1875b1082))) (q (q (w 0x1b3c5c28b8d154e 0x1b4c477859511ee 0x241c36289090d36 0x24122a2c6cb0b2e) (w 0x208426886070c42 0x114c232875b082e 0x1a2425a84b31082 0x151426f851b09d6)) (q (w 0x240c48489070d36 0x16542cb88f71216 0x2a9c5c28b8b0712 0x1b1436786cb0a86) (w 0x1cac39380bb17ae 0x21642d087088177 0x242434d87270e42 0x187c483890b0d8a))))) (q (q (q (q (w 0x23dc55384710c2a 0x2e342cb85bd0b2a 0x2ec5c186cf0d96 0x150e26884168713) (w 0x13ac24884af0c92 0x15162b0855f0a36 0x168601580e10029 0x1cbc39383090755)) (q (w 0x207610882a68b47 0x1e143d285a31532 0x1cac03d83890ec6 0x2e1436988ef0e5e) (w 0x15140a28247120e 0x16f430a861d0506 0x11c436786cb171a 0x165c2ca88f70176))) (q (q (w 0x1eb21c4cb83154e 0x21842d187618ec2 0x5ec38488f10f5b 0x10bc2ac80150ac6) (w 0xe2403184b50a36 0xa0c1238545028a 0x185430e869b0c3e 0x16f44778909120e)) (q (w 0x1b1436786cb08e2 0x2e3447b890b0da6 0x1c9c3908b83154e 0xe262cb85950176) (w 0xf2430a861f0e1d 0x279c46a85bd0aee 0x1c8425a842f0862 0x1a6c38648618e4e)))) (q (q (q (w 0x1b142bb83c91872 0x21844e18c3b11a6 0x1c840b98165002a 0xe242ca80bb0e4e) (w 0xf2446b48618cfa 0x187c572870b02be 0x27cc30a842f0d36 0x1b1436785bd096a)) (q (w 0x21845528b09138a 0x164c05d87270e42 0x1c32430c67d0712 0x1c9c39085770792) (w 0x2a6608f81b894db 0x29b446b815f15ca 0x2c2436289f30d36 0x21641c48593154a))) (q (q (w 0x30e25ebc7a50ec6 0x234c3628a6d0d36 0x11c40b289c31876 0x2ec031886117ae) (w 0x21640f783890b2a 0x274a430c7a50ec6 0x22ba5ebc9c30d8a 0xe225edc99906be)) (q (w 0x27aa430c861036e 0x1cbc3958af7103a 0x2942934be580f6 0x11c44e9894906ca) (w 0x24fc34684df0ac2 0x16542c980bb0e4e 0x149e36283890b2e 0x24fe23880a715e5)))))) (q (q (q (q (q (w 0xc243978527177d 0x1ea43ad88410f2e 0x1e1c43086cf17ca 0x165412387a70eb2) (w 0x2522293c3890b26 0x5cc00a80a5014e 0x2f9402f81ef0a4e 0x1d643c388610d9e)) (q (w 0x164c2ca82470f4e 0x11c430a45278712 0x9a44e582830b7a 0x149c14582a70422) (w 0x1cbc39586cf17ca 0xe242ca85930176 0xe3c33e824703de 0x1ec3d387590f0e))) (q (q (w 0x1852293c86100be 0x2e24141868b0b5e 0xa9c108847104d2 0x2a9458389c30516) (w 0x2ec397872b0e4e 0x91c0f783890b2a 0x1d643c38309071e 0x1ea43ad88410f4e)) (q (w 0x2186430805f00f6 0x22b4128c36504a1 0x149c4304af39586 0xac08d8b808a4f) (w 0x2ec02f893f036a 0x21861c481ef0b2a 0x24fe28e8c3d0029 0x21840dd811f0236)))) (q (q (q (w 0x1642430c1ef0712 0x6dc0da805f014e 0x7bc1c48861138a 0x6d407284f88b23) (w 0x21862b0855f0a0e 0x164455289c308e2 0x2ec29385a3028a 0x19f412383890b2a)) (q (w 0x164607281b48a4f 0x2604238817910c1 0x165405d8aa51386 0x149c5a188618712) (w 0xe22583c3890cfa 0x47c49f4bbf836a 0x149c4308b07177e 0x24fe1c481ef0cfa))) (q (q (w 0x5423880a717d5 0x5e4031817312fe 0xe242ca80bb127e 0x7bc33e852710c2) (w 0x2d340538bfe927f 0x3fc0dd4b078b26 0x1e545f28347177f 0x94442587630f0a)) (q (w 0x2c1c57388b106ca 0x1a6c131894d0422 0x27144f989eb1306 0x1b14367893f1612) (w 0x1cbc390852710c2 0xe242ca85930176 0x25a2293c67d048e 0x2faa3c2caa50da6))))) (q (q (q (q (w 0x5cc13480150156 0xa0c2a2817900c6 0x24fe2de84710c2a 0x7bc36986cf12ca) (w 0x26641718b9e95cf 0x86c5f084b1056a 0x5cc1348acb0156 0xa0c430838f00c6)) (q (w 0x259c36885bd0c2a 0x2b9c4e1847103de 0x1e142ca83890cfa 0x86e05d85930a4e) (w 0x3c08c8b2304d1 0x15842af850709f2 0x16f430a82830436 0x259c238838f0da2))) (q (q (w 0x1e1457389c310c2 0x164c05d867d0a4e 0x86e0f783890b2a 0x12c4293c0a715fd) (w 0x1244324841709a2 0x13bc34986150506 0x11c42b0855f09ee 0xcc0dc44f78176)) (q (w 0x5cc56580a7096a 0x278c23884f700c6 0xe242ca80bb1386 0x24fc4e84ae78436) (w 0x165405d8ae70d96 0x2fe42e481ef0712 0x1b2c4f8493f8436 0x86c49f8ae7954a)))) (q (q (q (w 0x16f430e421b8b26 0x24fe4e8893b08e2 0x252c5f0c2110ba9 0xd43b182b71012) (w 0x1c3c25a88590832 0x235456583c9014e 0x5940bb85631302 0x15842ac817902e6)) (q (w 0x18642d786930c3e 0x279c4e184710c3a 0x1724573893f0d96 0x1c9c3908bf903ea) (w 0x16542c980bb0e56 0x1c22404c21b0712 0x1d8c2af88590ac6 0x1a2c57f883d02e6))) (q (q (w 0x259c25a8309014e 0x172436885db1712 0x18642d785bd0c3e 0x270c43084710c3a) (w 0x1c9c390892313ce 0x19f410d85950176 0x16f22edc3891012 0x2134579486183e6)) (q (w 0x158c384885b0eb2 0x1c9c39084f50aba 0x1b4c61b86170c3e 0x165436289d30d36) (w 0x218430e84711876 0x19f41c485db0d9e 0x24fe40480bb0436 0x247c49f8a7f0369))))))) (q (q (q (q (q (q (w 0x218430e84710b2a 0x19f41c485db0d9e 0x6ec40480bb0436 0x1654238891f0b3e) (w 0x1b3c430861d08ee 0x2ec10d88090cfa 0x216249fc3890bb6 0x29b453fc3a714d2)) (q (w 0x25fc46983090792 0x24fc0a2817902ca 0x30dc61d89d30d36 0x1b3c430861d08e2) (w 0x1c9c2ed86d30d8a 0xe242ca80bb0e5e 0x176e404867d0436 0x137c4588bd114d5))) (q (q (w 0x20f4426868d04a2 0x216442d87630eb2 0x27cc34d87270e42 0x2c1c4c183090d8a) (w 0x29c0dc483d8b26 0x235c0af8ae5127f 0x2c1c4c1883d14da 0x167c36289f30d36)) (q (w 0x167c0da8593124a 0x185c30e848908ea 0x24943c286cf0b7a 0x176c5528b09138a) (w 0xe2410d88090cfa 0x2a9a10dc0bb0b26 0x11d425a4389836a 0x47c08d859f15fa)))) (q (q (q (w 0x176e24c89290a3e 0x202603180650c39 0x23641e48a7f1659 0xc24575815f173a) (w 0x1c9c3908b57130a 0x2a9c50189290e5e 0x187c30b483d828a 0x176c0dc4a6d848e)) (q (w 0x271410d80bb154e 0x202441e80a7154a 0x27fc34d85db0712 0x1b2c4b58a0110c2) (w 0x271436986c50d9e 0x280c05d8aa5154e 0xbc0c143898436 0x1b145008ac10a42))) (q (q (w 0x11c423589c71602 0x1a342b184df0ab2 0x212c42c8841165a 0x1e943d487630eb6) (w 0x1c9c3908309074e 0x280c49480bb0e5e 0x27623d2c3890436 0x29fe4ff883d8d96)) (q (w 0xad23d2c21b0f4a 0xa0c1348b9f0cde 0x12c430e8615006a 0x271c23880a7096a) (w 0x1b4436988611602 0x86c49480bb0d9a 0x11c425a4ac18712 0xcc58089c715e7))))) (q (q (q (q (w 0x2bac05d81af023e 0x86c1c4817302ee 0x280434d89fe960f 0x271a584c6c50d96) (w 0x1e945848b01127e 0xf24560896b160e 0x5dc4c288d915d6 0x280c0bc817302ca)) (q (w 0x1e960a283890436 0x158c4c287ad0e11 0x146c575855902f6 0x5143938721085e) (w 0x1b4c4b58a031612 0x1874123880913fe 0x271c23886150c3e 0x21841c488fd0b3a))) (q (q (w 0x2e0c367821b0d96 0x15623d6c0bb0f4a 0x134420b84eb17e6 0x12bc2d0848d173e) (w 0x185414187ad096a 0x271c40484710c3a 0x1b3c365859d10c2 0x2ec3d28b8311fa)) (q (w 0x16861c4821b1252 0x187430a82830a89 0x1b3c365886108e2 0x1e962cf81b48a8b) (w 0x167447e87ad9252 0xe242d08545138e 0x1872560c21b0176 0x2b04583c05f00c2)))) (q (q (q (w 0x2ec36786cb10c2 0x16462c885609583 0x271c053847115fe 0x2ec5608b011706) (w 0x2b062d083890436 0x2c0427c84f7138d 0x86c0dd851d01ca 0x15842af85071582)) (q (w 0x271a27bc3890b42 0x2e0c47e85450b3a 0x16841c4821b0176 0x187434984f89613) (w 0x141c27b851d01ca 0xe2405d85610abe 0x16845608b090376 0x167c58089c689ef))) (q (q (w 0x6ec27b847708e2 0xe242d08ac11612 0x2ee05d821b1252 0x2c0455284711385) (w 0x165448f87a48437 0xe2610d847108ee 0x27f427bc6350c2d 0xa941538a2b048e)) (q (w 0xd0c3cc875b0f12 0x1cbc395894f0422 0x2a143ea45a18176 0x11dc1c487ac8d27) (w 0x176c0da43898436 0x1eb61c489c50436 0x179415c867913dd 0x1e2437182a50bc6)))))) (q (q (q (q (q (w 0x1e643b1875b1096 0x24943d2475b8f2a 0x271423a87ad0b26 0x23da1c4c21b0712) (w 0x23f23ccc5950b2e 0x16763cc89c70b3a 0x22ca3cccaa708e2 0x1684290836514b2)) (q (w 0x1ec04980a5005e 0x27e43628a0110c2 0x11ac494859f0d9e 0x1940b98aeb0aae) (w 0xe240bc89850612 0x27fc369896b0f32 0x24a40c1821b0d96 0x26123d2c7990436))) (q (q (w 0x29c2d08b570612 0x6e403d80ab0136 0x27e4369896b10c2 0x167c36589ff0d9e) (w 0x86c1c480651252 0x1e963d289c50f32 0x30723d6c23d0281 0x1b1436987a506ae)) (q (w 0x2c3c45847a58436 0x27cc572836501d2 0x119c05384ad0f0a 0x19410d86c508e2) (w 0x1e942c987990712 0x22b40118c228fab 0x11ac0b98365002a 0x1f544e28c371872)))) (q (q (q (w 0x1b14369859f0372 0x1e641c480650436 0x1f561ab87a50b2a 0x247e48f84711249) (w 0x14841a185230eb5 0x8444c180e90612 0x27ac57b8b4d15ca 0x12b43c28ae713e6)) (q (w 0x1c8423880a70952 0x1b3c362872f0e56 0x167c0dc807b0faa 0x1e942c98595123e) (w 0x1e6410d838900ca 0x24c0ec88848eb7 0x5cc0b2801511a6 0x167c0dc875b138a))) (q (q (w 0x1e942c98595123e 0x1e6410d838900ca 0xe265d486688437 0x22ca3adc6350e25) (w 0x23ca3ccc89d0b2e 0x165c48487a586c2 0xcf45c186c50ede 0x25ac3638a008fab)) (q (w 0x1b1c3628966923f 0x27943698976950b 0x1ec1514ac1950a 0x25ac2cb88ee9613) (w 0x23bc1fd87d4961f 0x525cfc59706ae 0x5e40b98269014a 0x60c02f859f036a))))) (q (q (q (q (w 0x187430a81ef0c7a 0x2ea636586cf10c2 0x18f45e8cb4104d1 0x2ac30e86151596) (w 0x2eac2de80a1014e 0x2c745ed86c30d82 0x86c5d489671246 0xc243474bdb8176)) (q (w 0x2f0e0318bc297cb 0x2ea44e183fb17b5 0xd5c10d80bb173e 0x5cc2934b9f8b2a) (w 0xda44578ac71756 0x248c4e183fb1332 0xcf43698ac11706 0x149e1ab8595173e))) (q (q (w 0x284055817904d1 0x22cc0888bab036a 0x24a4560896b06d2 0x2b0658089c71706) (w 0x29c0558bd115f9 0xd7c4598bab0142 0x187430a863d1582 0x2e0c494821b0176)) (q (w 0x2b062938b01138e 0x2e7e36186c10b79 0x2eae36686d10b79 0x26645608b9f0ede) (w 0xd5c1fd85271252 0x149e1ab8527183e 0x266a560c35707f5 0x164c3c289f306c2)))) (q (q (q (w 0x1b4c3628ac10ede 0x9a2293c527154a 0x6e405380ab169a 0x2f460f780630b3e) (w 0x6dc0da80a10b3d 0x2a9c2c981ef17a2 0x185431e861d138a 0x2a9436786cb10c2)) (q (w 0x9a25e8c0bb0436 0x18c05380ab16ae 0x2f442ed81b50372 0x18740f789c5154e) (w 0x1b2c43086150c7a 0x2ec10d8aa50d9e 0x2c7e2bd8b1e8bb7 0x2c044e14bd18ab2))) (q (q (w 0x2ed65da82a29603 0x1cac390894f1456 0x13d42b04a2b8e5e 0x9a400a8bdb82f6) (w 0x2fce02f809d012e 0x2076397872b1039 0x18ec2ac857b082d 0x12d430a851b0846)) (q (w 0x167436786cb10c2 0x176c10d80bb1706 0x147c0198aca97ff 0x30465d48b00981f) (w 0x5dc0b98c0f096a 0x2ec5ff81b70372 0x2ea5ffc5db0436 0x30462ed821b1822)))))))) (q (q (q (q (q (w 0x2ea457f81730b21 0x86c05d8c11014e 0x23ca2c8cbff0bb6 0x25aa57fc59717be) (w 0xcc41fd8aff0b42 0x9a41d982ff063e 0x13d45f980150152 0x1ec2ed85270ac2)) (q (w 0x2e14369859d171a 0x18f45ff861d00be 0x1b3c36588610c2a 0x2ec10d85911706) (w 0x27f45228a2a8a4f 0x1af419c83fb15fe 0x111c29085530e2e 0xac25784dd1742))) (q (q (w 0x176c21780970152 0x91c362859d00f6 0x18d430f8bff0c3a 0x1b2c43086150c76) (w 0x86c2c88b830d9e 0x522d0c5270176 0x111c2904a2b971a 0x2bfe20b8423095e)) (q (w 0x13d407085590af6 0x18ec29385a11456 0x218430e861500be 0x2e0c2ce86cf0d96) (w 0x86c2ed8bff0b22 0x1af455c421b8176 0x15ec13685278406 0x16462b0855902f6)))) (q (q (q (w 0x2ae42d0c50f0d79 0x38413685210406 0x13d436586c502f6 0x2e5c32287148bb7) (w 0x38c18786bd0a42 0x9b413582a90766 0x15742bd84170a4e 0x164423284ad0bb6)) (q (w 0x16745c6821b0176 0x2a9c27a86cb0d8a 0x6f446c45919706 0xed25d4c8fd172f) (w 0x2a9c515817b0b22 0x160c570855c8b23 0x2964086852095c3 0x230c0ec887497bf))) (q (q (w 0x1e645d4859717e7 0x2e0c55384f517be 0x30361088c0c97ff 0x3034476809d17fd) (w 0x242448388f106ca 0x2ea42cb890311de 0x12b42c88bdf0f32 0x1b4c2ce821b08ca)) (q (w 0x1b3c5c286cb0d8a 0x2e0c27a8ae100f6 0x2ec5538b8d1456 0x15ec2bf8afe8b23) (w 0x16442b0855901c2 0x2e0c05d8a2b09ea 0x28d22c8c59d154e 0x1564257857b0afe))))) (q (q (q (w 0x23b41b28c0c95c3 0x23bc484890711e2 0x2bfe5d485971206 0xc7c101826b0769) (w 0x15542c18aff0766 0x2e34553821b0176 0x2e1436586c50da6 0x1c5a57fcb830d9e)) (q (w 0xec45d98ba9866a 0x2ecc141826a9767 0x2e3410d8bff8e32 0x1e6457f86cb0da6) (w 0x10bc570846514b2 0x2c2ce80a90176 0x2e0c28a807b0b22 0x1dc0d04c11954e))) (q (w 0x1c5c2d082030676 0x5fc04b86cb0d8a 0x1e6457f855d1822 0x10bc570846514b2) (w 0x2c2ce80a90176 0x2e0c28a807b0b22 0xae1954e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(93,2064479),(126,121508115734677),(192,981886983952629915),(193,986406526767063182),(223,79171279904797),(250,933942),(269,1925215),(274,1035927981531660455),(293,17780452848007417922643620327522975750),(296,113643749955257345163845657),(353,1892448),(360,864786795631353905),(452,2596448044913134032524009166798896),(454,1116994424628682904),(488,864791190523265041),(489,6899798441129872670736),(542,3383667),(556,2039904),(635,1139543212648317098),(659,9335169527059756458155),(673,1085484072456282316),(674,9298217479472999424154),(712,711647365468045407),(717,119861130018911),(718,13825720415),(719,968362990998053002),(720,1117027414004408500),(721,94904920018759747295854618),(749,42041581992827943246943806458231414922),(792,2515288693821595292415957181939756),(841,3023183),(848,711654509541310489),(927,16644571265),(931,14351864145614343323654),(932,8486466158039661658246),(934,8892375592454631850127),(936,3416435),(939,15089887040847405711394),(941,1139544862318485724),(943,3514655),(944,3547451),(950,2580767),(951,1116998272918749241),(952,3547423),(958,819741997962616862),(962,119853143506998),(965,11179303436497883742270),(972,86871619919896),(978,7084261359569871495198),(982,7969822199492084179094),(983,98416962257043),(987,132506721845357),(988,3547457),(997,579420924125823485815772889166),(1002,864777996249538615),(1005,3481935),(1006,3514703),(1013,3383643),(1014,3416411),(1020,3088737),(1028,129207784136843),(1038,91277699838055891182370830),(1050,3481969),(1053,130266479938926401232175152),(1054,1990752),(1063,120409073901718),(1072,16242229475),(1074,986406528444784793),(1076,15495841549745918820414),(1078,15790989454925271646270),(1165,864771402066083904),(1167,8053850166),(1173,9298275992726473170974),(1183,113810125013127),(1250,14631419999),(1252,8633792377458346680366),(1301,711649014735487071),(1302,13429788191944845393964),(1303,12322934001327489499206),(1304,126457662546031),(1305,1612349146718330915),(1306,119311240405196),(1307,113813011112078),(1308,131956831797359),(1309,3383655),(1310,1080950779504500801),(1311,131951999451201),(1312,1035914782559707201),(1313,2548015),(1314,1117019159009239136),(1315,1117019161626460249),(1316,69518842983037269615321177),(1317,579420925749064877569237958686),(1318,1116979577060335681),(1319,1117024659184681049),(1320,932357836364718222),(1321,932357836364963985),(1322,3449209),(1323,3088753),(1324,119311441690777),(1325,3383599),(1326,100067235602495),(1327,113643749955257346237980760),(1328,15237587132713985097790),(1329,3088695),(1330,3367265),(1331,3137913),(1332,3383611),(1333,118208171548814),(1334,129207783759915),(1335,8855148803293056737310),(1336,1035907085978312769),(1337,3481959),(1338,15680227915243555700774),(1339,2596450523211285643983345752408126),(1340,117658348167233),(1341,1058466873409683663),(1342,1053925882802741313),(1343,933984),(1344,119311240405195),(1345,977397681265098894),(1346,2039862),(1347,3137905),(1348,1053921484756230209),(1349,116562259992721),(1350,517521505822737438281596846215),(1351,1058448728514674830),(1352,747749032988717620942231429162),(1353,12550619179),(1354,3023151),(1355,8855419025868775497821),(1356,118208171458695),(1357,87421443227783),(1358,864786790262235195),(1359,864791194616987711),(1360,102266795728959),(1361,131956831281259),(1362,14631485535),(1363,14631026783),(1364,747749033136291575730931097614),(1365,9664208927),(1366,102266258858047),(1367,968374535870169230),(1368,93696215424967663082160166),(1369,792320315380849830561017430064),(1370,114852565098913881225912373),(1371,900812295659257993),(1372,139104596893867),(1373,97020798308884142606401578),(1374,1139543212648366288),(1375,1139543212648317130),(1376,1581113),(1377,118208171557017),(1378,783711007825838110),(1379,87421510426678),(1380,113811198828698),(1381,117657543196806),(1382,7895994680903451402374),(1383,6715330993791345016878),(1384,55011991514685236757053486),(1385,3121523),(1386,7933005262641651941512),(1387,3514721),(1388,132504104665257),(1389,2744623),(1390,3449143),(1391,837756396337815582),(1392,977367990155690079),(1393,3416379),(1394,981864992377716826),(1395,119854418616410),(1396,1134987379708313724),(1397,80273610948704),(1398,837749804301860922),(1399,6862904954082770862138),(1400,10810242433341123526722),(1401,1058466322848465038),(1402,139102986444973),(1403,8043496567099238236206),(1404,65892323891216899329704014),(1405,3481903),(1406,5866722219609308266574),(1408,14362984543),(1409,716157013416001631),(1410,66196621656185186060156974),(1411,129207784038539),(1412,91279175645139630714904618),(1413,3383607),(1414,835680),(1415,100066162106422),(1416,105563719983163),(1417,7896026205551691227270),(1418,819735405792378934),(1419,2596450519885927753590051581509646),(1420,3547439),(1421,12953444525),(1422,1117010368218447929),(1423,139103053766856),(1424,3416445),(1425,932341340804694166),(1426,113810125045899),(1427,106114952462382),(1428,932341891634380959),(1429,477901077040883926089448546362),(1430,114852675792886374056296508),(1431,117659825176744),(1432,14315123807345938333762),(1433,869297544836251801),(1434,1135006073687965820),(1435,108807419415433930531528744),(1436,990912325216264334),(1437,96217939001483),(1438,475423987077132231042912477242),(1439,87421510426771),(1440,102815008759955),(1441,118208171557011),(1442,869297544769192109),(1443,986391133402873998),(1444,58034306063721809694015552),(1445,716150965162065966),(1446,842260551895662682),(1447,1058448728581857446),(1448,864786790262235191),(1449,7084369466857420865599),(1450,58035339243528321517011007),(1451,842262201431711878),(1452,132504104665263),(1453,2580791),(1454,983142),(1455,1094504467595583658),(1456,5866749241203313983512),(1457,120410952949907),(1458,3383631),(1459,1121524414682103910),(1460,16644055165),(1461,16644964481),(1462,136351656714294),(1463,16174817453),(1464,12549775403),(1465,12953510041),(1466,990912328639307915),(1467,1040432130981970062),(1468,927847088032440384),(1469,105564794503231),(1470,108203325476542386792874022),(1471,783706608773414958),(1472,927821796849270862),(1473,14362591327),(1474,126454441230431),(1475,8633787858466026315806),(1476,138552827355238),(1477,8929278060856559296607),(1478,10940039263),(1479,136354877939814),(1480,9150670557827942449320),(1481,131957099716711),(1482,102816619602090),(1483,85768349671449),(1484,131957100232815),(1485,128654538301536),(1486,1135026963334561885),(1487,16711966882),(1488,131955691233424),(1489,134702591033496),(1490,3383659),(1491,9150639008432972570679),(1492,139102986346675),(1493,15235211426),(1494,1040445877024571527),(1495,120406858686539),(1496,972895730300797011),(1497,76473487305651705297060002),(1498,21269940117223320082334091369322463246),(1499,3449203),(1500,3039547),(1501,864791193677733942),(1502,8634062630277010899082),(1503,87421510336535),(1504,1053962173599539338),(1505,11476918411),(1506,8634058125027579117706),(1507,792727552393306248),(1508,93695551328666912121282582),(1509,21270122666337997793766628025472253994),(1510,579422134822602597914417160330),(1511,120407194837134),(1512,1139531116342493384),(1513,981890281547505754),(1514,66196621656182437952249999),(1515,13825409102),(1516,7637681717076361863306),(1517,986406529451647123),(1518,3039601),(1519,7933045819780329840787),(1520,108202919603130169624551471),(1521,2039922),(1522,111830139837875022511693879),(1523,747749033136291575730863915022),(1524,83569326415901),(1525,968387732895285383),(1526,100615985512595),(1527,9150422825756194070571),(1528,65289669010057027776749704),(1529,711654512695975966),(1530,102815008735379),(1531,15200693644016407478328),(1532,933990),(1533,117658213949465),(1534,936862532081139847),(1535,5132048863433164598433142229188746),(1536,102816753819802),(1537,972895731106103367),(1538,111830250549877308759097394),(1539,8080390061846948790368),(1540,786486),(1541,11179006162634902224934),(1542,2332742054721694172326636405776398),(1543,109411541598346),(1545,3186947),(1546,2028404384168011861222355525255174),(1547,125732343802866668509904910),(1548,113643749955256794804297784),(1549,747774121188063341068891242510),(1552,8633913993345017069706),(1554,3399983),(1555,8633913992245169733770),(1556,11745386638),(1557,1116976274834137143),(1558,986406526565597319),(1559,7084369475102281506862),(1560,927847086824366158),(1562,133054732320863),(1563,113261912252470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa57fc1c51115 0x1a3c40e883f984a 0x23b4608c309049e 0x240c477890711e2) (w 0x30444a74c1d8e4e 0x27ec4b589ff130a 0x2e2c3938c1d0b2e 0x3076293826a9823)) (q (w 0x30745d985530769 0x148426f84eb1822 0x10bc054802b15c2 0x2a9c10d80bb0b22) (w 0x1b14369859d171a 0x2e0c3678b850d96 0xed4608459180f6 0x28c030856109be))) (q (q (w 0x1ec2c8805d00be 0x1b4c2ce8aa70436 0x2e0c3678b850d96 0x154460e8bb28b23) (w 0x146c27584b508e6 0x2b8636586c50da6 0x105c38984d10c89 0x2bfc47e4bb38d7a)) (q (w 0x253c2cb88ec95ff 0x307e0bd855c9823 0x10bc20b8a2b0af6 0x12c425984650846) (w 0x16745538b830176 0x4545154c238b22 0x129c52c8bdf0a42 0x16745538b8308ca)))) (q (q (q (w 0x5ec2178a2a9867 0x2a9c5c18561096a 0x307261cc5910b3a 0x30762ae83b50af6) (w 0x30e460e855517fd 0x2b8436586c50da6 0x2a9c5c6859d0b22 0x2ffe05d821b1706)) (q (w 0x2ffc0be84730ac1 0x2e0c10d80bb15c2 0x16442ce8b8d154e 0x108c58f8b7495c3) (w 0x2ffe23984b50a36 0x12d42ac8423163d 0x286c2f28a16983b 0x207c40786070ba2))) (q (q (w 0x1e5c3cd87590eba 0x1c543ea861f068e 0x80c1c686bd07f6 0x2ec397872b0e4e) (w 0x1b3c5c28b8b0d8a 0x1b4c58786cb0436 0x165c481475d9706 0x9444c2480f93f6)) (q (w 0x207c306824f17de 0x1e5c3b187591096 0xfec3ea83470f2a 0x191438a86991746) (w 0x1cac39387210eba 0x2e2c36280bb0e5e 0x84410d880f0d96 0x2e1460886d3161e))))) (q (q (q (q (w 0x13442298ae10d9e 0x16445c184230966 0x16745538465082e 0x2d6c1d247218f32) (w 0x148407f87208ebb 0x108c2598c331502 0x11945ff857b082e 0x2ec5c18591183a)) (q (w 0x208a390c59d154e 0x18343d58763906e 0x26143cac24f0b46 0x1e66395872713fe) (w 0x165c483879511e1 0x1c842ae81450f32 0x1cac3938c1d08a6 0x2e2c2ce8aa70176))) (q (q (w 0x164436586cf170a 0x203c5c186d3161e 0x165e5708c110436 0x8940ff82011765) (w 0x11942a88417151a 0x13ac25a84b31456 0x165c28e851b09ea 0x1b3c36286d30436)) (q (w 0x16742c88bff0d96 0x165e05d8b83154e 0x105c26886450e31 0xacc14387128e43) (w 0x1c8410185270d7a 0x13ac2a887218966 0x119436586c50a36 0x105c21187208f33)))) (q (q (q (w 0xaca390c6cb0d8a 0x1f5638c8283050e 0x1482407c7190175 0x28ac01887170a1e) (w 0x19bc15982b50bb6 0x2e34253880f0c8a 0x1c843cc855d17fe 0x2e0c2ce8aa708ca)) (q (w 0x16442cb87d50436 0x8cc15944a78176 0x309c13682270bb7 0x129c2598c23085e) (w 0x1b3c3698b8d0faa 0x16442cb879917fe 0x86c5c18aa70b3a 0xc411344a78176))) (q (q (w 0x1c8615982b70466 0x1c543eac3350d79 0x149c322826d0766 0x2a0426885210e42) (w 0x155420b84230966 0x11943cc84a70af6 0x1b143698b8d0436 0x16445ff86cb0d9e)) (q (w 0x2ec5c18aa70b3a 0x146c60e44a78b2e 0x129c3ccc4b50b2f 0x2e0c553859d0b22) (w 0x164c49244a78176 0x18c15b45919252 0x6e2407cc270b3b 0x1c62411c4a70a3e)))))) (q (q (q (q (q (w 0x11ec2aa88378912 0x19410d80bb138a 0x11f42438836924b 0xe9a41bc21b0176) (w 0x143c38b49298612 0x47c515c5211502 0x249425980bb094e 0x19441b85550aae)) (q (w 0x30a45bf4a8d9046 0x20dc0b98a8d002a 0x1e52546c4a700ca 0x60a393c72b0e4e) (w 0x5145468727122e 0x19441b84a702f2 0x167c515418388a6 0x60c395c9330e4f))) (q (q (w 0x12cc05d84a70436 0x20dc2aa8557124a 0x1c9a0c1c82300ca 0x129c36785b1125e) (w 0x155c49284b30176 0x208c03288370aaa 0x129c10d872b0306 0x155c49284b30176)) (q (w 0x208c03288370aaa 0x1b2c49d87268307 0x249425980bb094e 0x19441b85550aae) (w 0x244c393472b9046 0x2494259872b0306 0x19441b85550aae 0x208c36984a70176)))) (q (q (q (w 0x1c9e2c987848307 0x60e2538183036d 0x1e5c395c85d103d 0x6ec28e85608f0b) (w 0x2bac2ca8b808f2b 0x1e540bb8173185a 0x129c0c184b5138a 0x303c0dc41839046)) (q (w 0x129c59c855f02ee 0x60c5528b01096a 0x10fc55280bb163e 0x60c58084b50962) (w 0x208e1b883f88f2b 0x5241bc4d10965 0x129a492c10f0216 0x5945fd4a2b836e))) (q (q (w 0x129c49288af1456 0x2a94580879508e6 0x60e0c1892313b2 0x6e23cac61f0e31) (w 0x20820c1c4a70306 0xe92410c84110a2 0x77c44348418ec2 0x60c580809b124b)) (q (w 0x207a515c9d9094e 0x2c0c457481f984a 0x29c00a81731456 0x2a9458089230142) (w 0x2d0c491c183094e 0x2d344c14a2b894e 0x129c2c98a2b02e6 0x2d5c0da4a8d8016))))) (q (q (q (q (w 0x4c0058a8d130a 0x2a3649184a70236 0x244c61b80a117b1 0x25fc2ca89849227) (w 0x5402e80a1076a 0xeda552c183094e 0x7c42c8891702f2 0x164c57c4591894e)) (q (w 0x271424c80a715fa 0x1654053897e922f 0x60c2538985154a 0x5e41da45918b22) (w 0x129c48b8591138b 0x248c5a185918306 0x187c3034aa5894e 0x2a365468590954f))) (q (q (w 0x5c44c185931309 0x93c5464ae182e6 0x16543e54a8d848e 0x2a344fd89330b26) (w 0x248c0c184a70436 0x2a3630f86728f97 0x2be64fc859313d5 0x2b9a393c72712d5)) (q (w 0x1e9c2d189ff0b26 0x1c9c40e87870eb2 0x28ac0a2817315f2 0x1b4c0c1807b094e) (w 0x1f2c49186cb0d9e 0x1c9c5708aa48e4f 0x144438c4727894e 0x2ae414185271457)))) (q (q (q (w 0x3c009872704d6 0x1b2c362821b0176 0xc7a05dc28b1246 0x9ac0bc83b30406) (w 0x1b4c0f7805f04de 0x16544e5426f8d96 0x1d643c3881d13f2 0x149e61a85a30f4e)) (q (w 0x29c29381450369 0x1b3c03d8015023e 0x164436989130d96 0x129c0c1891704de) (w 0x6d2293c28b0436 0x17403085610a3a 0x168a393c183094e 0x22843d38b03028a))) (q (q (w 0x30343c383650eb2 0x24cc497893b103a 0x1c9c293800d127a 0x244c48b826f0b22) (w 0x86c14587cb0176 0x1b4c0c1807b094e 0x248c36586cf0d8a 0x9be42a87de8177)) (q (w 0x292c57b8b4b1609 0x2ec4e485930b2a 0x129c0d1821b1246 0x21543e740bb8306) (w 0x60e207845f0f7a 0x86e05380ab16fd 0x269222fc0a71535 0xb1c44944a78cf2))))))) (q (q (q (q (q (q (w 0x149e14582c912ae 0x26622c8c3651351 0x13cc2b045a38da6 0x1d6631086668e4f) (w 0x12d23d3c8511019 0x143420b442d885a 0x1f3e05584b08f97 0x2d223efc423095d)) (q (w 0x2662406c997014e 0x5cc0dd481d8d9e 0x19dc11f86009227 0x113c20b49178ce6) (w 0x110420b49238a1e 0xbec0ff82f89393 0xbee0bb81b685f3 0x12c2525cb0b1061))) (q (q (w 0x6da552c1b700ca 0x99415b4ae180ca 0x2bde23b856095cf 0x12d257cc7630c15) (w 0x20ec3c74b018156 0x20ee45080148f1f 0x80410182f707f9 0x1c60987bc9143)) (q (w 0xc1c60a47bd881e 0x1bc0cc4b038602 0x7e60fc801480df 0xff41fd823b0715) (w 0x2c1604681b68717 0x6dc587c0e10371 0x2bc657881f69693 0x163a5a5c50f0e25)))) (q (q (q (w 0x20e22c6c58d082a 0x11ac2af458f8ffe 0x2bdc4a64b578afe 0x2bde37c86fb12aa) (w 0x15725adc471095d 0x21825c1c561090e 0x299c3704b858bba 0x2e2e34d8a678e62)) (q (w 0x15245c6c7ed10cd 0x1b3c2de4ba38e62 0x11743de45bd8d96 0x19423d445588aa) (w 0x19d222ec55d0ab2 0x188430347bd85de 0x19e25d9c6f30c96 0xcd41d845f78bee))) (q (q (w 0x105c275847897b3 0x1bd42b4854c97f7 0x176e2ed82b697ff 0x3036032805d0961) (w 0x11843aa87b30fa5 0x18ec30a4461800e 0x303e04d84b28fa7 0x1ff2608c09b0371)) (q (w 0x1324331458f8b1e 0x58c0db47fd8bce 0x307604681b09827 0x2322611c4c10cc5) (w 0x7240ea88ed02c2 0x30b60358068984b 0x2322619c2ed07fd 0x219c3984c358386))))) (q (q (q (q (w 0x216c42e8866986f 0x219e384885b8e62 0x30d23e2c7c5081d 0x21643854c3982de) (w 0x30f61f389409877 0x30fe45181c911d9 0x218e4318a650b59 0xeac532c76110dd)) (q (w 0x295c3314c418e62 0x255c51c85e514be 0x1eec3cf4a5792a6 0x1cc41a2886f0f3f) (w 0x310e365894a8f77 0x3116258802f095d 0x295a623c3c9074d 0x16b252bc9570982))) (q (q (w 0x12d22c7c6630b1e 0xffa624c1bb0066 0x90c1ff4c4b86ae 0x28bc3498662989b) (w 0x44c4764c4f8982 0x314e3cf834898a3 0x31562578c450869 0x173a543ca870e61)) (q (w 0x1f042074c578bca 0x167c0868c3e8f83 0x228a62cc90f002a 0x1f0c2074c5b83aa) (w 0x18c613d86308f87 0x1a642d687f90db9 0x1fe638c87150ac6 0x52431c8630e61)))) (q (q (q (w 0x167c0dc815f0126 0x23b4464887b02c2 0x73c0ed81e3158a 0xbcc43d459f921e) (w 0x243e0e781cd128a 0x15823f8c7ff0fe1 0x299439847ff82fa 0x31761ef894294cb)) (q (w 0x11e262fc57b0e25 0x318630b861500ce 0x23b2532ca65074d 0x2e342a54c3d987a) (w 0x178c36e4b8d8e62 0x8de11b8ab698c7 0x88a2ddc1f30b75 0x7cc2df422383da))) (q (q (w 0xc7e0f8831e8b7f 0x9b2134c1ef04d1 0x7bc135426d83de 0x89e0f6822684d7) (w 0xc6a18ec1f10639 0x28410d431b83e2 0x2ade0f98b9e8437 0x2eaa5cfc1ef1841)) (q (w 0x7cc2de4bab83e6 0x297e39d8a5e8b7b 0x1aa22f9c5c30be5 0x1bdc55a46a98b8e) (w 0x10862018420956b 0x952231c40508c5 0x170c2fa425583ce 0x18ce2e286328beb)))))) (q (q (q (q (q (w 0x1392317c5c50c5d 0x101c27344e5880e 0x13a620384e889cf 0x852129c1e704a5) (w 0x100c20f421583ca 0x16d60f585b4883f 0x16da2d9c1eb0b65 0x170c59b45b783d6)) (q (w 0x94639e8250966f 0x2ffa610c09f15cd 0xf5c5594bff8b26 0x2ac61ec8ab09567) (w 0x1c82595c3731655 0x1d0462747219852 0x118620284609853 0x92a59ecb3d153d))) (q (q (w 0x101422a424b83ce 0x163e3a0858e88ab 0x1a3fcc73d0ff1 0x1d5400347538ea6) (w 0x1d2e3a580068eab 0x36a003c74f000d 0x1dcc0fb40db8eca 0x1d963ba81f68e9f)) (q (w 0x7da3b9c77703ed 0x1dec0fb47758ef2 0xcbe3c9832e83ef 0x1cc2207c7bf081d) (w 0x21ac398477790de 0x36e42e80da8e63 0x2002197c851065d 0x21543e3477990aa)))) (q (q (q (w 0x1d9e42a87668ef7 0x1e023bfc8550efd 0x215c3a5478190aa 0x1d9642b87648e97) (w 0x1dca207c857081d 0x21243e047739092 0x1efe41788028f27 0x1dd2003c82f000d)) (q (w 0x1fd43b54775905e 0x1f063fa87e28ed7 0x1f0a3a9c7f50ea5 0x1ecc3aa47c38fea) (w 0x7b60f680148eab 0x520fec1fd0029 0x7bc00a41f383e6 0x7c60f8801483df))) (q (q (w 0x520fdc1fb0029 0x23ac00a47b3923a 0x1f8e49780148f8f 0x523fac93b0029) (w 0x231c00a4801926e 0x20be49e80149007 0x52424c9330029 0x34102401590f2)) (q (w 0x460088204801b 0x16d2009c0130409 0x10242d942058812 0x16d620485b68b67) (w 0x16ca102c5c10409 0x17042da45b38b82 0x16de39c8ab28b6b 0x12ba428c64f1851))))) (q (q (q (q (w 0x1fb43eb48558832 0x215e0a78c468faf 0x199438583ed0dbd 0x298441a8b211096) (w 0x7c21f6c731186e 0x2bc242ec011001a 0x9aa435c5eb0bda 0x29843da486f80c6)) (q (w 0x231e543866690f3 0x6da475c46518a9 0x11f248ec07b028a 0x24be25984af00c2) (w 0x19cc33c82870c8d 0x2ecc3b187308c8f 0x24ce4aa89571732 0x201a1e7c3cf0ead))) (q (q (w 0x17c13549378eaa 0x4c0068b7e9277 0xdec174893d8022 0x2ace1fd83fd0702) (w 0x231a5d9c00b0309 0xae41fe48c78c42 0x311e20e84a29853 0x153422ac4e308a9)) (q (w 0x313e2cc86fb0a96 0x1c32632c6d31295 0x1b3c4a54c6790b2 0x31ae362894a98d3) (w 0x24f241cc7f11071 0x12ca636c37d0706 0x11f40308009086a 0x1a142a5443598aa)))) (q (q (q (w 0xfea342c70d10ae 0x4645bf48579666 0x187c30a4c55823a 0x31c6284871698df) (w 0x1874639c2830c91 0xb40f64c758c2a 0x20663e1881898ef 0x31e631787c31055)) (q (w 0x17ca63dc6cf12a5 0x16ca3b2c765102e 0x24c0dc4c7d926e 0x30346228b7e98ff) (w 0x4545bf4c818aae 0x3fc0dc4c8397be 0x18b43158af0990b 0x1c4e359871295e3))) (q (q (w 0x1a1263ac47118e9 0x18ca342c571029e 0x18ce306860704ee 0x2e8a643cc4312b1) (w 0x10825d1c65508b6 0x193c2508a2f003a 0x1a6438b44218982 0x1a22645c5631913)) (q (w 0x116c2d98c8b0a8e 0x1f0c3e488050842 0x198c2f285ef081e 0x15942b3894712a2) (w 0x1f744348bb70982 0x193c530883110da 0x256c645c7950df6 0x158c38c4c8d8ac6)))))))) (q (q (q (q (q (q (q (w 0x193c2608862991f 0x1b7411885f290c7 0x29542d8868114ce 0x205c414863310d2) (w 0x2e8c270840f0f26 0x1bec61b872b08b6 0x116c2d886068463 0x17ce30f863512aa)) (q (w 0x252c3678c8f12a6 0x30dc3958c8d12ae 0x205e37d8949129e 0x20a632c8c6912a5) (w 0x1b8a40bc949102e 0x1b4417985e3185e 0x18d448b86770ce6 0x130c118887b12aa))) (q (q (w 0x16b425b84bd0972 0x21a44368a5515ae 0x255c4ae894712a2 0x20a44ad86fb10c6) (w 0x25244a78c87102e 0x1f32118c95d129a 0x138c025801d0eaa 0x153451784a10842)) (q (w 0x12e26086fb0a92 0x10862c28587082d 0x12e60e188c90e32 0x167c15c83fd1289) (w 0x13042f288178cd2 0x17ce37d85f2991b 0x51403d8c47189d 0x16ac4768ac514d6)))) (q (q (q (w 0x32344ab85f30972 0x1f7441886cf12a6 0x21b453087ed0e56 0x25244868951186e) (w 0x14ac45185250a52 0x196463d44b98df6 0x25242d384b90be7 0x321c4ad894b129a)) (q (w 0x8c64a7823112ba 0x1c5225cc6fb10d9 0x2d2a623c6dd0d32 0x8b436f4b4b8a1a) (w 0x16ca116c5f10cd2 0xc9c34586df0bca 0x201411681f70646 0x2cb4316862b0f86))) (q (q (w 0x20d429485250e12 0x218c5db8a551642 0x1a6c4348c370e62 0x1c22116c4c10c9e) (w 0x15a434d822d0c42 0x8b63278c371642 0x8c2191c59f1145 0x256c11685410932)) (q (w 0x8c64a88947121a 0x193c33185e518f5 0x16f4630462d8982 0x10442a0849912aa) (w 0x12a627c61f1296 0x1f74627845b191a 0x10dc4a3890d0fe2 0x14ac45184b90462))))) (q (q (q (q (w 0x20d4431894b0c5a 0x12e4ad864f0e62 0x257402585631915 0x251c486895b045a) (w 0x2acc4a2404b92a2 0x252c118c59f045b 0x245a2cfc52b1146 0x178c546462d8d9e)) (q (w 0x313e17983fc921b 0x7840ef894510f6 0xc8a645c8a318f7 0x16cc345432383c2) (w 0x252c1188c8a991f 0x254a025c04b12ae 0x12c6434c8b991a 0xe041bd893c8097))) (q (q (w 0x110c21f86729923 0x19dc22486749927 0x325e1798678992b 0x8b264cc6cb12b1) (w 0x8b663d88a303b6 0x2dfa23dc48908f5 0x6d4030809301ca 0x3960db855d0abe)) (q (w 0x326e0ed83fb1289 0x15e63c987f30af1 0x1a2c34480d909cd 0x18dc23586148fe7) (w 0x127c0278462993b 0x1fcc2e585b10946 0x2cc43e8826f0b52 0x1a6c36e85eb0f26)))) (q (q (q (w 0x29545db894712a2 0x15d443687dd10d2 0x256c63489530ae6 0x252c41486cb12b2) (w 0x8b42bc44638096 0x1a24303869d08ae 0x10dc36789530b62 0x117426f84eb082e)) (q (w 0x187c31a864112aa 0x12644a389510e32 0x2edc4a5856312b6 0x20a461b872b10d2) (w 0x12c4a6846312ba 0xfcc200894488af 0x120c3c9c6670572 0xd5c2f78c9b0af2))) (q (q (w 0x251c4a88a670dba 0x1cc441a886914aa 0x13044ae85631912 0xd5c30f87928af3) (w 0x13042bc8c190e32 0x158c4ad845712ae 0x1cc441a886914aa 0x12c231895d1052)) (q (w 0x47c08a8c3e88af 0x115c64c446398b2 0x120c31844579296 0x15e62f286630cd2) (w 0x11fe241847f0c0d 0x100222bc5a708ad 0xfbc4a2840185e6 0x2c84533870d06ae)))))) (q (q (q (q (q (w 0x1a6c64c4483986e 0x190422e44838906 0x70c62846318e32 0x10c29a88c90282) (w 0x137c3188b1f0b06 0x2af44aa85b10d12 0x299c36e83570bc6 0x21a452a8bb712b6)) (q (w 0x1b3c4a98c7b1146 0x1e4e32187148c63 0x8b62c1822d1191 0x326431886990e2e) (w 0x130c43d848312ba 0x21b456b85ad096e 0x126443189570be6 0x25344a5845712b6))) (q (q (w 0x8c4451404b8096 0x12a22bc52b0463 0x1482241c95b0b3e 0x154438c459f9906) (w 0x18c661a88ec8be7 0x228c4a58c691915 0x20d44ad804b0a56 0x120c4ab864f0e62)) (q (w 0x250c0be8af68097 0x11dc2af44838dfa 0x12823f9c17d0fa3 0x6ec2af807b08a6) (w 0x18d438c482982f2 0x30660b783b295ef 0x15740b781790c61 0x187c6448a568c63)))) (q (q (q (w 0x2bdc367895b0e32 0x1bc44ae86f912aa 0x295e025894b12b2 0xed2414c7251051) (w 0x23b461c855f0c22 0x198c4188b651052 0x250c26087250c3e 0x256437c89550dfa)) (q (w 0x1b3c4a985e50e32 0x18c427a8b7f022a 0x255c52b852b1146 0x250c4aa87f315ee) (w 0x1bc437e86f912ba 0x252c025895b12b2 0x3262318c94b0d96 0x113455e48298dfa))) (q (q (w 0x8b43184a57888e 0x12c4ac86f112ba 0x198c30f87f8845b 0x1c9436789530bca) (w 0x255c26086f112ba 0x1fe62d687fb106a 0x32323fdc9570982 0x114c5178b651062)) (q (w 0x10ac5bf817b0ac2 0x1b3c4a9859f0832 0x1fec291852b1146 0x120e4ab87250906) (w 0x13044ac85630ff1 0x70c562459f92ae 0x154c2cf852b1146 0x160c464822d0906))))) (q (q (q (q (w 0x1bc44ae8b1f0afe 0x20a44a1856312b2 0x256c025894b0c62 0x321a116c94b0d96) (w 0x12c116894d0df6 0x99c0b583b48097 0x157c07484f8845b 0xd9c16783f48907)) (q (w 0x1c3435386a515e2 0x97c1da43678e1e 0x157426f868c8b3f 0x1fe6229855e8c63) (w 0x2982025c04b129d 0xae43db47fb8dfa 0x16042be84168f6f 0x18742488c729053))) (q (q (w 0x77c43d4c358c2a 0x6dc23188a3011a 0x252c47681b5158a 0x12e635804a958b) (w 0x181a61cc1650369 0x5940724c3f8e0e 0x114c61f868881cb 0x5942ae855f09be)) (q (w 0x185261fc5771192 0x14bc20b4c518c6e 0x14ce4a5852f8a66 0x187431f806304d1) (w 0x14e420b463f8c2a 0x122c51a45398a76 0x120c2ac453b8a1a 0x1f4e23587d28907)))) (q (q (q (w 0x1c5a51ac63d0e31 0x39c18f4c598d6a 0x94a634c3b1076a 0x1a22129c74f0f02) (w 0x31ba639c869176e 0x502637c66308a6 0x1ad449e4c7b8082 0x115627084549907)) (q (w 0x6822c7c61f0b1d 0x122c20b4c87850a 0x1c2425b8a8c9917 0x1bd43fb88590b5a) (w 0x34c3a94a8d8ad2 0x16d43bc874e991b 0x215622988549933 0x6da342c3c90d09))) (q (q (w 0x10542414c9b8136 0x6e261acc75186a 0x21ec612809b08c6 0x7240ef88ed158a) (w 0x21ec0b28c9a88c7 0x7540ef88ed1192 0x14c0c14ac58392 0x60e141826880a7)) (q (w 0x309604b809116fd 0x29ea64fc6b3082d 0x105a650c5110a12 0x30d2389cb1f0e26) (w 0x42c10d4c3588e2 0x18ee31d87189947 0x12c2546cc631519 0x11d430e8c6380be))))))) (q (q (q (q (q (q (w 0x2a364258a8c994b 0x2dfa628c46718a1 0x3294622826917b6 0x11c430a861d0506) (w 0x157c0748c80994b 0x3b2640c47114f6 0x1a6c5964ca781e2 0x32a620787c8965b)) (q (w 0xc8c3718ac11289 0x179451c8a611096 0x163a655c95312ae 0x11c46528615096e) (w 0x179465586fb129a 0x12c4a489571472 0x104c2c5458f92a6 0x8c62318230994b))) (q (q (w 0x18d438a4cad929e 0x1b3c656858e995f 0x253c4ac8c6b12b6 0x163e02589490b7a) (w 0xb3616682cf0ead 0x20c4167c5ab102d 0x28e429588a314c2 0x1b3c4a989570bca)) (q (w 0xc8c42b8944902f 0x250c23886150c7a 0x1bec37e895d129a 0x12c4a488170de2) (w 0x115c29588a30b7a 0x2564635895b0b1e 0x8c4655458f929e 0x8c6367804b1292)))) (q (q (q (w 0x20c44ab85e5059d 0x8c429588a314c2 0x1be436789530ca6 0x17b410685d0859f) (w 0x8c422b82ce902f 0x253c2c789550df2 0x8c64ac8c6b12b6 0x252a167cc9107f5)) (q (w 0x121c3e542318462 0xff41738b3288af 0x1fc42a6458f87f6 0x32461ab834298d7) (w 0x2942655c4750961 0x119c2574a5188ce 0x150e2668542995b 0x105a3efc4d10fbd))) (q (q (w 0x295e31a8a571696 0x1ef25a5cae10969 0x310c1184cb18bf6 0x18243fe80528463) (w 0x1cc4499872b106a 0x251c4a885b1186e 0x18845cc86f10096 0x191a029c95512ae)) (q (w 0x106423285cf0bc6 0x31d2232c4b30962 0x5bc36788610c7e 0x12d231fc4710abe) (w 0x2e845bf8c250862 0x120c43080e902da 0x29ec2388c350abe 0x13c42ae46479902))))) (q (q (q (q (w 0x1cac3a88c3e89e3 0x1bc42d88653186e 0x5942af847112aa 0x25342b185771192) (w 0x25244a782310ad2 0x151c31947fd8096 0x18ce32087188a8f 0x1912111c2330445)) (q (w 0xcac36f4933882a 0xd5c1fc8c2e92a3 0x1b0c368895b1716 0x298441886670572) (w 0x169c4ab8b990c42 0x32044aa86f10b52 0x8c42b4894d0ac6 0x2e860258949129e))) (q (q (w 0x73c43d80e511d9 0x2e84559894503c6 0x228c2bb88c90ac6 0x25742b4894d158a) (w 0x12c4a4894f0462 0x18fc32340e592b2 0xd5c1fd8c2e8c7f 0x191c4ad8b991716)) (q (w 0x252436786c30da2 0x25342d385630096 0x8c42bb88c90ad2 0x25744ac86f1129e) (w 0x2f3c65181b48c8f 0x228c0e688ed02ca 0x5a43fc4ab3958a 0x119430f8c250c0e)))) (q (q (q (w 0x243c3d3872b0cee 0x194c4768869186e 0x254c02987fd0b62 0x158c64080e512aa) (w 0x256437885750ae6 0x15dc4648ab310f6 0x8c44ae8569129a 0x3960258949129e)) (q (w 0x191c4a9863f00a5 0x2acc43d80e509aa 0x15cc2b1804b1292 0x23242b4894d0aea) (w 0x253c118895d0aee 0x6ca029cc4312b2 0x2bd416740e582be 0xc8c23189451146))) (q (q (w 0x1ac0cf42cf9296 0x8c42b182ce8647 0x12c4a4894f00a6 0x14e2f286688097) (w 0x1c5a118c38107f5 0x316449e42cf8dda 0x19cc33c864305de 0x124438a42cf859e)) (q (w 0x143422686ed082e 0x19cc3208532889b 0x1d144a282cf089a 0x1d044ab873d12b6) (w 0x327a167c73712ba 0x17f438c87170c82 0x24f435a86ee889b 0x19e432182ef18da)))))) (q (q (q (q (q (w 0xba464144638ce6 0x14ce33b84658e2a 0x19b42b9cc6d07f1 0x118c2ff85330c86) (w 0x256c3a28945059e 0x25743a089570e7a 0x144420b42cf8e6e 0x19ac226848b0e2a)) (q (w 0x1ef4232444d8892 0x190c2b944638cea 0xb3c22684630cde 0x1cf44ad8745128a) (w 0x1cdc4ae874112ae 0x1ac438b42cf929e 0x118e3588714889b 0xea2025c2cf0095))) (q (q (w 0xce41fd42cf8ec2 0x14ce143871488cb 0x6e22b9c3390e29 0x57c58a463f8222) (w 0x25a2376c05d0c8f 0x1bdc37a895f02f2 0x1fe61b489768f7b 0x18723fec02b0369)) (q (w 0x21e42db45b98b72 0x17bc2f88af090f3 0x1d6632587588bdf 0xeda323c1610c8d) (w 0x5543aa490f84ce 0xb043a7494d82a2 0x55c3a949538576 0xb040fb415382a6)))) (q (q (q (w 0x119c52949558576 0xb941718bba92b7 0x4c0088b1492bb 0xacc4ae896a94a7) (w 0x1964367896e92bb 0x1b3c4b34ab392ce 0x21f25d0c96f158b 0x2744778bbb839a)) (q (w 0xaac1114c25959e 0x30945414223805a 0x2acc4b284410826 0x25ac5d0865b1282) (w 0x30960e6896a9507 0x21f45678c2f91de 0x195c4a084b3013a 0x30d64b8865512ca))) (q (q (w 0x19ca61fc00d14a5 0x14bc4b34c6d8dd2 0x14be61a8c6d0c6e 0x78443e8c9712c1) (w 0x259c52c88a503be 0x217c52a86dd0bc6 0x1c7c29185690e12 0x25e44b5869b0e4a)) (q (w 0x30d430f86370c6a 0x18b44b3485f92ea 0x2a0c297897710be 0x15740a283a88a5f) (w 0x257c2868505077e 0x32741238263082e 0xb8c4b085d70c2e 0x2a0c392872d0cee))))) (q (q (q (q (w 0x19744a0865912de 0x18442ec82b08baf 0x105c2b185050ab2 0x187c31b866d0e12) (w 0x21343b08b210bae 0x148c34d86dd10a6 0x25bc54187250e3e 0x178c32e89410cb2)) (q (w 0x295c58f86328baf 0x1784111895c909b 0x14142ac860f0c22 0x19cc31b84170a1a) (w 0x25bc4a085d70cf2 0x25e44ba86590cba 0x30d42978969109a 0x25bc36189771506))) (q (q (w 0x25a45ad89650cb2 0xac2297cc350a5e 0x294c16f86790472 0x183c30886970626) (w 0x141436089170c72 0x2a420b8b150a1e 0x12bc259846708ea 0x259461a852f1506)) (q (w 0x25bc32d89410cb2 0x2e82189c52f0d92 0xc4c287c9730c9a 0x14be0e688ee8627) (w 0x23ba2ebc0950569 0xb94159460f839e 0x213613183b48c73 0x18021e8c2e307a1)))) (q (q (q (w 0x19d437485d90472 0xf4415a82b30c22 0x21f44b580ab1602 0x2594541831309aa) (w 0x196c5d043d19566 0xf4628783d11282 0x19344b984d51775 0x25941898ac512de)) (q (w 0x25ac1e888ef1566 0x1354612887c87a3 0x2594189864b12e6 0x143e1e889710caa) (w 0x2b3c5808ae108f9 0x25042a0850f11de 0x192c4b984cd0cae 0xf444b8865512ca))) (q (q (w 0x42c0dd450f8626 0x2a6c58a45d982e6 0x1b0c29f45d98bb2 0x2c0423986cf0bb2) (w 0x25bc32b8941159e 0x143c4b48a830ca6 0xf444b8865512ca 0x25ac26a887d0a5e)) (q (w 0x192c4b9865512ca 0xc4e18983d112e2 0xf462ed8227056d 0x2292287c1df1149) (w 0x145c189452f8392 0x3a42ac431392ce 0x1a5c36a453f8abe 0xc441d845bb8b76))))))))) (q (q (q (q (q (q (q (q (w 0x5d40b88b148623 0x185c24484788bb3 0x7244b545db8c3a 0xcdc0ce864711de) (w 0xb9c61f837b114a 0x1b561fd83fd0476 0x1b540dc80c317f9 0x23bc465809b0342)) (q (w 0xcdc45281c903aa 0x8ec1738c3f06f6 0x30e4b583fb07fa 0x229464d845f0c8d) (w 0x73c0f088cb11de 0x191c64d46d583b6 0x217e1c083fe8dd3 0xb9c529495d85da))) (q (q (w 0x25741fd83fd06f6 0x258437488ef0a5e 0x29ac4b3452f8daa 0x70c45288ef0136) (w 0x14be29788cb03aa 0xff2374c37b07f5 0x1ba4006896f85ce 0x14bc36a896112ba)) (q (w 0x21b42b18c6a94a7 0x1d0432883e10186 0x114c17089731282 0x12cc25a83fd09aa) (w 0x25a4019895f0e06 0x5940dc814502c6 0x75447788cb1936 0x25c52988a50392)))) (q (q (q (w 0x1b5405d89610a5e 0xc6618c83b28187 0x12c425984871391 0x30e061896a8a5f) (w 0x89a36ac1670339 0x3740d045df8bbe 0x8e411349c9833e 0x1b6636c870894a7)) (q (w 0xec2384c1d110f9 0x30fa541c3b501ce 0x23f2559c37b0702 0x12ca562c8d90382) (w 0x1572567c42f012e 0xc243454b5b963e 0x309619a831e9777 0x30d6071802b03e1))) (q (q (w 0x244a3c7c78f0549 0x47c57549138236 0x31b607181f098d7 0x15842af85071915) (w 0x2c045e084b298eb 0x320613a8c149783 0x320e0f781ed056d 0x27ea5a5c0a11695)) (q (w 0x75c46c4c8b849e 0x3bc09e4c979116 0x328e0ee888a993f 0xb1c4fe84d51115) (w 0x5dc6034cb38592 0x322e6458984980f 0x60e30e81830c29 0x20ea65ac1df0029))))) (q (q (q (q (w 0x200a65bc8af0236 0x10fc63a4cb983b6 0x200a65dc4b50962 0x8443f14cbd83aa) (w 0x3306238861c997f 0x3052661c4df0d1d 0x21fa105c2130416 0x187c30c42138596)) (q (w 0x107a663c453198b 0x1372654c4031952 0x2c6415044dd8916 0x332e18483429993) (w 0x170620485c11829 0x33363da8b0b0685 0x202a667c2110b65 0x2ebc3474cd18e56))) (q (q (w 0x2ebe39587510c1a 0x2bf2669c69b0dbd 0x157a57ec4cb098a 0x141c2af4cd58b06) (w 0x49a66bc7ff09f2 0x13e266cc009001e 0x8444fc44f98a0e 0x109e213883699b7)) (q (w 0x13be20b84ef16b5 0x104c2bd8c7116b5 0xc041e183a4906f 0x43c5724c7187be) (w 0x29c5d64cdd8216 0x33862d8868a99bf 0x1872671c5fd0ce5 0x2ed2672c6170912)))) (q (q (q (w 0x21d25dac7430592 0x2212673c0810116 0x339e67388f700fa 0x265a674c1d5119d) (w 0x23de4e388f7039e 0x2d4652e8b5112c1 0x33ae1f483e511dd 0x2202676ccdb12d5)) (q (w 0x33be4ce88f3039a 0x2382678c1630369 0x33ce4c68905028e 0x33d60678aab19dd) (w 0x308a67bc4c10941 0x21043bb4c238e82 0x33e637b83bf1083 0x33ee4cb808b11e5))) (q (q (w 0x33f644a82e1134d 0x33fe008800d0fe9 0x340616d82d50019 0x340e16d82d510b9) (w 0x4400681ef0561 0x3416008800d03da 0x341e008800d15d9 0x6e2684c3df15d9)) (q (w 0x34360878d0b814a 0x23ba684cd091629 0xf9462e4adf95be 0x15343eb84a098bb) (w 0x1f5e397872d0e52 0x200a682c0131a09 0x31da687c01503b2 0x31de15982b100ba)))))) (q (q (q (q (q (w 0x34461f383e312bd 0x2502683c0131a0d 0xf7c1f08ab305aa 0x7c41d74d1386e6) (w 0x345e154809f1a2b 0x34665a08d0d036e 0x7bc68dc1f10761 0x2d0468c8d0d02ea)) (q (w 0x4400987c69a33 0x30fc1f38d191a02 0xe041bd837305aa 0x34661fe8d131656) (w 0xc7a61ecceb1879 0x9fc5a083b11886 0x186a621cc3d127a 0x114c22d89710d2a))) (q (q (w 0x15c438c89788c37 0x186c3eb46958ac6 0x259426283e50102 0xec418f8695127e) (w 0x17644b488cb021e 0xed40a2817902c6 0xb9c4b9887d1682 0x2acc13f828716de)) (q (w 0x346461e8c4307ca 0xdcc1fe8d131656 0xed230dc38106f6 0x764466469582ea) (w 0x344456f47d790fe 0xed45418c7695bf 0x2a7c1ee877c9657 0x154c28384fa8efb)))) (q (q (q (w 0x3400887c6953f 0x78c47e4c438026 0x1c5428886bc99d7 0xd361a683b09a27) (w 0x346662188f104fe 0x95c68c834f0561 0x2dec58888f11886 0x186c3be837706de)) (q (w 0x3476009891a9a33 0x347e12b8261001a 0x1df41b78377069a 0x34641ee897b16f6) (w 0x347268cc61b1622 0x246a68ec00d0022 0x2a0c48d4d21814a 0x347c15b809f014a))) (q (q (w 0x25841ef897b16a2 0x2945a081ee9a3f 0x346415882b504c2 0x25841ef897b16a2) (w 0x6ea691c61b0476 0x3462692c10b02e2 0xadc13081fd1536 0x25ec68c8d231a3e)) (q (w 0x186c5a8896107be 0x27c05281fc9537 0x348c68f8b511536 0x25ec5a0861b1a32) (w 0x186c68c896107be 0x347e08881b49537 0x2a6e30d85a31535 0x89a690c09f1a41))))) (q (q (q (q (w 0x186c68c8b511a1a 0x2a6c1a78a9b046a 0x5c40ba891a9537 0x233c0ec88809a47) (w 0x87c1ef8b3c9a4f 0x25ea694cb5112c2 0x8844a28d2307c2 0x348c4bd421d843a)) (q (w 0x2d444b0821f07be 0x3ac2b0421d843a 0x186c6948a9a8443 0x346430d821d1a3e) (w 0x2a744bd421d9536 0x2a763688a9a928b 0x2a745a880a51679 0x258254ec61b1a32))) (q (q (w 0x2a6c54e83df0da2 0x9844bd4a9b8c36 0x258448d82b707be 0x444087810b16a2) (w 0x186c10e8a9b0372 0x97c1a6421d9a32 0x186e0da8d18869b 0x176a54dc6cb1331)) (q (w 0x8d41584a9d9756 0x344c51a4b3d8476 0x28ac35e4d138c7a 0xfe01f813a9457) (w 0xab61db82ad0361 0x6da694c63d0c2d 0x444087810b15a2 0xf641ed8d190c36)))) (q (q (q (w 0xcc41d8461b843a 0x257c68685d89a57 0xf641eb8d1914ba 0x1aea52ec61b043a) (w 0x132c4e746bb9456 0x15ac4734a2b8986 0x5c45754d2d8ad2 0x2972697c98502ea)) (q (w 0x260231fcd190c7e 0x186c52e81710da6 0x7ec68c821d07ae 0x346431f80a5013e) (w 0x24c0eb887a8c7f 0x23240b8817516fe 0x186c68c8aad02c6 0x6e431f821d07b6))) (q (q (w 0x87668c8a5d0222 0xdbc10e86d3165d 0x232210eca5d06ee 0x754466461b98b6) (w 0x14ac44d463f914e 0x2ab44a2487b91ca 0x25160ef89849193 0x6ea556c8a710fe)) (q (w 0x258262dc09f0b3a 0x34c6550897b07be 0x1bb4699c1d11195 0x6e2376c87d036a) (w 0x1c244654d358062 0x342403182b305c2 0x6dc08d811f0c8e 0x8744528d310372))))))) (q (q (q (q (q (q (w 0xf7c36983e11282 0x342631a86748e13 0x2b4404c811b0dd9 0x8744528709014a) (w 0xf7c36983e11282 0x1c2640781b68ddb 0x68269bc15f1685 0x25144534d39891e)) (q (w 0xaca4a2c6ed043a 0x46c08f8aed00c6 0xb8404c81b9036e 0x257c62e894510fe) (w 0x1bb63698d310dda 0x348c4a2c2e107f9 0x5d42ec801507b2 0x6e40db811b023e))) (q (q (w 0x5c45a14c5d8dda 0x26404f80149687 0x48462e4d3b814a 0x1bb45a18d3b0372) (w 0x47c05281ba98bb 0x13d45e689129a7b 0x9840bc8d3d03de 0xf645684bcd84c6)) (q (w 0x2b4614580a51a42 0x6e40db811f16a9 0x7ba5aacb4315a2 0x34f61308b43014a) (w 0x58c69fc1d11005 0x6dc08f8cb71a83 0x9845a18d3d0372 0x34f662e86ed043a)))) (q (q (q (w 0x5d40b18d3f1075 0x8740dc81b7023e 0x350e3768b4318ba 0x87441d8d4118b9) (w 0x2d0c6a1809f014a 0x1b2c18f4c5d8dda 0x1b4c62e8c01076e 0xede3768b431a7a)) (q (w 0x3176600831f0765 0x34f65bf83e51629 0x35064a783e512d5 0x34b446b857713e9) (w 0x226434d88949a5b 0x34f63698d3c9a87 0x5d40db805f0769 0x351e1f2861a9a8b))) (q (q (w 0x87443e8d331149 0x1b4c6a0821d1a8e 0x58c0dc8093076e 0x34ce376811f036a) (w 0x34cc5a18d451a79 0x252a1dbc6ed076e 0xeca699c96707ca 0x1e261ac1b7186a)) (q (w 0x34f606280cd091e 0x34ce61e83b71a65 0xfea61acd451869 0x22ba699cb511a66) (w 0x351e68681b9023e 0x351a6a4c1d910e1 0x19126a3cd33014a 0x1c5413184918922))))) (q (q (q (q (w 0x191619c8d2b0e2e 0x229468ccd1907f5 0x35366a3877d1a97 0xf9c68ccd191139) (w 0x351e6a3877d1a9a 0x352a68ccd190ef9 0x34663be8d1907ce 0x320c6a5c175036d)) (q (w 0x2b42692cd251a66 0x2d046998a5d07f6 0x2d0c4574a5d9a4a 0x2974699809f1076) (w 0x6da692cd471a32 0x352c41d4d4d82e2 0x34946a38d1914ba 0x297668c8d251a9a))) (q (q (w 0x2b466998ad11825 0x345e0528d1707ed 0x34661fe82a90769 0x345c1db81270369) (w 0x58c56881b7014a 0x49e52e812d1a66 0x34ea568c2630bb5 0x34cc052809f1a7e)) (q (w 0x345e0db812714ba 0x34966998b5512cd 0x2d5469283d91331 0x98c30e4b559a66) (w 0x6e40188a8e9a4b 0x86c6414d3f814a 0x98c69f81f30bb6 0x29415b4d3f8516)))) (q (q (q (w 0x6e408f89de9a8f 0x34cc69f8849014a 0x34fe68b817902ea 0x13143ac88390a99) (w 0x222c5018b9d08b6 0x1ca439189c713fa 0x13145e5472f8e5e 0x1cb4394872308b6)) (q (w 0x23840ea89fc9073 0x352e0ef8a5c9797 0x271c38a861f1071 0x29745e58d4b0e5e) (w 0x34cc17182e10572 0x21cc0ea888a8e5f 0x351c12389d70e5e 0x6e401980311782))) (q (q (w 0x5d40a2812714ba 0x34fc3028d1702f2 0xce41db82e1014a 0x34cc5aa8d0107f6) (w 0x52397cb5507fa 0x297469982e103a2 0x1cbc093880316aa 0x2d541fe8d1702ea)) (q (w 0x3462397cd4d024f 0x34b45ce483982e2 0x49c41c872e973b 0xffa093cb551a66) (w 0x1b3c480472f8706 0x1c5424887169073 0x21f25aac3390923 0x297469982e1038a)))))) (q (q (q (q (q (w 0xff4093877d07ce 0xfea0e2c1270efa 0x77c47e46458c8a 0x1df4170887514ba) (w 0x297609381c51a66 0x175a5e0c21f0569 0x23c3e34217842e 0x29741fe4bcb812a)) (q (w 0xfd2093c1270efa 0xc415a4a5d999a 0x2c7c2c54ccd8056 0x162e28884210916) (w 0x19a268bc16d0abd 0x25c3e34d198ca2 0x17c1364d2d8122 0x8d40ff8b3d056a))) (q (q (w 0x17943324b3d8476 0x34fe32d82c91a67 0x351e17582f11885 0x23ea6a5c0430275) (w 0x1c626a6c9070df6 0x12822c5c7150b16 0x166422d84b90fba 0x354636288f89a9f)) (q (w 0x354e44e81e111e5 0x22726aac1e11139 0x1a8444e4d5783be 0x356622d854c8d43) (w 0x105a6adc2e307f9 0x5bc2ae44d989b2 0x357e12786089abb 0x61a6b0c6f70e61)))) (q (q (q (w 0x11c42584d6380ca 0x280c39e8a289acb 0x29d43984b6996d2 0x22ba53ac6f90b62) (w 0x27626b3c8a50da6 0x35a636989e50a56 0x259c56f86ed07f5 0xe3c6b38d6912c2)) (q (w 0xf7c54283df07ae 0x112622486028ddb 0x180e4ec852b115d 0x2792542c52b1139) (w 0x1b4c56546038c06 0x35ae41886629ad3 0xfe2569cad30e15 0x168c6984d6d85aa))) (q (q (w 0x8741eb838f07f6 0x8741fd46ed8dda 0x35c636988f89adf 0x310a6b9c2e707ed) (w 0xad26bac2ef05d2 0x6ea11cc23f0472 0xc54156423f8236 0x111402242ad8232)) (q (w 0x2aac67588749aef 0xbbc1748c3e9557 0xb9c1768c3e99d7 0x35ee07b81429af3) (w 0x2c52554c6571551 0x34426bec10b021e 0x3a454f41c5838a 0x2d4e5a9877c953f))))) (q (q (q (q (w 0x33ba559c3731565 0xd42ef4aab9556 0x33be04d8d2c8bbf 0x317a688c1111af9) (w 0x1cd43ac4c5f8d5e 0x308e3278c228eb3 0x31c242ec01310b9 0x13446714c718dee)) (q (w 0x2cb63998b2c99c7 0x33da696c10f18fd 0x7ac2e04cf78c9e 0x344e1018d128b83) (w 0x34fa6afc7011abd 0x1b143164d3f8e76 0x33d60d18cf48c5b 0x2ed2297c50d0a5d))) (q (q (w 0x80c3224bb587b6 0x29de39d8a768c8b 0x23aa5c5c7331715 0x1d0443148eb8822) (w 0x2e8e37f8ba290c7 0x17ba578c5c515e1 0xf5c67c45ef8b86 0x82e0f2820a99f3)) (q (w 0x353a435c5c310d5 0x194c53a4d4f8caa 0x1a1637d868494eb 0x15e21f6c73307d9) (w 0x2405945798c9a 0x2c09440b18162 0x165467b40b3824a 0x4a632b8d5e824b)))) (q (q (q (w 0x2e2a5dac6511769 0x16544314b8b8de2 0x2e8e2cc8ba290c7 0x15e267bc73919f1) (w 0x1a443ea45798e76 0x1942aa847c8fab 0x280c0e188e699f3 0x24005817e9abf)) (q (w 0xe3c6b78d3082ff 0x34c4170887d0a1e 0xf7c1c783e11282 0x25ac1c78d3107fa) (w 0x1ec5df43df87be 0x2efe2d885d08a1f 0x32ea5d9c0091765 0xa0c1364d3188e2))) (q (q (w 0x16d2136c61100ce 0x168c1ef4d6f900e 0xdb449e4d7d87ae 0x57c5f64d7f86e2) (w 0x360e03387489b03 0x35f263bc06318ed 0x17945144d8587fa 0x5840db4d87942a)) (q (w 0x35226c5c09f1b13 0x19c1344d4983aa 0x109a6c6c6170c2a 0x31941ef4d8f814e) (w 0x47464143e187c2 0x2ac0dc8c658232 0x2d2408e80149b23 0x4745c04d938372)))))))) (q (q (q (q (q (q (q (w 0x36566c881b91692 0x365e44584c5138d 0x6e40db83530b39 0x16761f083df013e) (w 0x364e6c984c51b29 0xd526cac4c5110d 0x2fb400980e706da 0xaac6ca8b810232)) (q (w 0x1b4c6c88d93014a 0xb54170859d07be 0x16766c283e105b6 0x26626c8c0990371) (w 0xf7c1eb86d30b3a 0x2a405187c68b3b 0x16746b883de9b27 0x2a45fe459d87c6))) (q (q (w 0x36561b683fa97fb 0x2c4416a82db1886 0xf846c283df07c6 0x185c672864887c7) (w 0x6e41a987088c93 0x28442f28a2486a7 0x474404891a8e13 0x6e40db83530232)) (q (w 0xbf404c83539756 0xe3c100820307f6 0x197c1f08d8507ae 0x320a17ec3df07c6) (w 0xb6c68080110026 0xb6c5974b1185aa 0x1b4c1f08d8505aa 0xd5217ec2fd07be)))) (q (q (q (w 0xaac08c8bed01ce 0xe3c17e83531a42 0xf846c283df07ae 0x4c3f142ab87c6) (w 0xb6c16a8d010022 0x20bc2f2838885fb 0x1bb439687230fc6 0x1b442ce8d850572)) (q (w 0xd4462d83570d8e 0xf7c155834f07c2 0xf841a88d0b07c6 0xd3e1f183df0556) (w 0x1bb439687230711 0xd462ce8d850572 0xbf64d0836d05f9 0xbf41ab85e506a1))) (q (q (w 0x36141f086d10556 0x4a17ec3d707be 0xbf44d482d506da 0x1b1c155823b069e) (w 0xf846c283df07ae 0x44009882e8557 0x11d43a442fd801a 0x1a6c4f3434f8012)) (q (w 0x18321a9c9e306a3 0x1b4c4f0438988b6 0xf8415582e307af 0xaae6be83df1b0a) (w 0x24f21efc49500f1 0xeca1f0cd7507d2 0x21bc1d943e381c2 0x30f224ac203172a))))) (q (q (q (q (w 0x208a2cecd5b1b2a 0xbbc1f046ed85de 0xf862ce8d5b05d2 0xdc46bf83e91885) (w 0x356c61e83ff16de 0x1c621f0c3e10b3a 0x1aec3c943e98c86 0x4c0f9459d8c86)) (q (w 0x217249ec00d0022 0x1a6c50f4b95861a 0xb6c1ff4c3d9446 0x1a2c5ee866498b7) (w 0x1ca439185b10bca 0x24ac4834bdd8e5a 0x34062f286de9257 0x8860bd82210765))) (q (q (w 0x157a685c2631655 0x49c56f4d7d82de 0x1b34363892a9aff 0x1ffe23b87fe9257) (w 0xfea6c2c3170761 0x80c5aa4d9986ea 0xaac09388f096ab 0x1aec38a4d9b9ae2)) (q (w 0x97c6c28d129b3b 0x367449986bc9b0b 0xa1c6ce49338922 0xa1c30b4d9f9266) (w 0xb2c43a4da18c92 0x1bc442d8b2c9b47 0x2984633485b8e66 0xc241a24c678dea)))) (q (q (q (w 0x1bc4569868a9b4b 0xaac09388a695a7 0x32de08f8cb69b4f 0x36a608c811d1075) (w 0x2d86328864f16c1 0x3400880131075 0x4400688489b57 0x340f74dad8026)) (q (w 0x345c04daf8026 0x25926d8c0130022 0x28326d9c9cb0422 0x250a6dac65b0cae) (w 0x1a2a6dbc04b0556 0x1bf42d881291042 0x20fc15048218612 0x16c44f5483f8d16))) (q (q (w 0x36ee38083a89b73 0x36f615583e512bd 0x1cba6dfc4d7082d 0x190c5974dc185de) (w 0x1b141fd838306fa 0x370e1fd86e70e2a 0x84409487850685 0x1e1618483e50b62)) (q (w 0x17d424085011031 0x1a3c345843b045e 0xa842e885d50c1a 0x1be42d8824f0f0a) (w 0x1d8c5398afb0cb6 0xd0c3cb87510f36 0x12061f282110612 0x17d637e86f91315)))))) (q (q (q (q (q (w 0x44009800d15d5 0x4c0068d0e9033 0x15c03b4dc58022 0x332a6e3c1a1033a) (w 0x40c45b4ccb8556 0x4400a4dc98422 0x4c00687e29b97 0x290c6654dcd8022)) (q (w 0x27e412782110542 0x27fc4b5898513f6 0x33fa6decdb51b7a 0x2b6c2504cff8026) (w 0x33243bb4adb8546 0x22440ec88de9993 0x374626a86789b9f 0x358615587351ac1))) (q (q (w 0xa94150804d1901 0x2b746258342809b 0x2992640c39910d2 0x19fc2e84a658556) (w 0x20626e9c6df0cff 0x71c4594dd58476 0x34a26ecc8fd1baf 0x91c1504d2984be)) (q (w 0x34c18383489bb7 0xca40fb4ddd8556 0x7ba2e3c5c70456 0x271a6efc10d022a) (w 0x8241524de18116 0x37961ee8d9a9bc7 0x1e7c36f85cd1995 0xaac53087771096)))) (q (q (q (w 0x1ae42a18abc8b9b 0x379e2c187168d73 0x37a64f389d711aa 0x2f622580bd0089) (w 0xb4629382d11349 0x2aa44b882111419 0x1ce443c4527854a 0x37ae310812890f3)) (q (w 0x37b6155812712fd 0x131639a84c5118d 0x37be31a82f30ced 0x9ec34d86a71931) (w 0x2c842d3870d0e1e 0xf341e746a7986e 0xf3e0b08aca879b 0x30d40da4c99836e))) (q (q (w 0x21aa6f8c163186b 0x11dc30e4df38aea 0x37de40282049beb 0xa84151801b0429) (w 0x85618783b28037 0x199426382771459 0x16b2263c6511a32 0xd6c3ab46d98db2)) (q (w 0x58c64d4a2d86c6 0x37ee0af8b3e9bf3 0x6e3a7877f0035 0x158c2b48a7b13ad) (w 0x278c1a98bba8eff 0x2eb253dc9e70dee 0x5642734bbb812e 0x37fe04c81b69bfb))))) (q (q (q (q (w 0x1822700c2650565 0x192c4634e038ec6 0x58458248c78de6 0x1a2c5dc83a49c0b) (w 0x31162388c449773 0x244703c4730961 0x382e0aa87469c13 0x192c3108e031ac1)) (q (w 0xb3c3bb4d618dee 0x275c0ac8bfe859f 0x1862701c45308e2 0x1582706c63708ce) (w 0x18744eb85af1986 0xe9c701814502b2 0xaac53487eb087a 0x73c4ec47eb8dee))) (q (q (w 0x2664707c8f91987 0x166c0ac8a649c23 0x27622cdc8f913ae 0x2c8a709c8af03c2) (w 0x42c0724e15828a 0x371e19b8dc681cb 0x6b270bc6c913b9 0x1db615583a90eda)) (q (w 0x221c45781df13b1 0xb8416a8b2f0dd2 0x41c3a34e1985b6 0x277c38087769c37) (w 0x387615587190c6a 0x294a70fc2850331 0xe6c3dd4e21805a 0x1b7a1c9c2ab0726)))) (q (q (q (w 0x18c21cdc84b045e 0x30dc5328751028a 0x166e37e82ab0b36 0x6d40db810b1599) (w 0x3946868c988c63 0x27c0af8aca959b 0x18c66868acd0c62 0x2b3605d860314cd)) (q (w 0x384a711c15d1881 0x18c670889990c62 0x24a615586fd1251 0x23544cc81db13b1) (w 0xf143a746318c62 0x28dc26e84b09c27 0x28de70c863089bb 0x278a680c73b1a01))) (q (q (w 0x28dc1fe4e198dfa 0xdf41fd46318c62 0x34b40af83ce946f 0x235445788871936) (w 0xf3e0ed81e103c6 0x60c0bb8b071975 0x3945654c9b88e2 0x2eec04d84b108ea)) (q (w 0x2354457888709aa 0x270c0ed81e103c6 0x19744f089df13ba 0x252c32886570cb6) (w 0x16d2712c9d91777 0x7c15385d5049e 0x1de43b381090032 0x332c180830712a6))))))) (q (q (q (q (q (q (w 0xaac1088343068e 0x29ec3538b8a9c4f 0x276c30286c913c6 0x2edc4ec83bf1242) (w 0x1bdc43c873910d2 0x277405d89e70556 0x38a61848bf88d4f 0x1a9c4ef824f19ee)) (q (w 0x27640f08e270582 0x2c643cf88690f4e 0x24840d187390eee 0xaac37b887913b6) (w 0x2c7471280bb13ce 0x252c4cc8e1113ca 0x1a9e4c089670c62 0x275c183815b14c9))) (q (q (w 0x2243a78bcf0e8e 0xd64126824900f6 0x21e415082a506ba 0xefc49089db135e) (w 0x1bdc3bb8b190422 0x389a0adc2ab0e72 0x78446a815b07e6 0x68c49089db03b6)) (q (w 0x1e9c3bb879f1632 0xaac39c86f710d2 0x56e4ee83cf1386 0x1e7c1838ddd14c9) (w 0x37421e7c2ab0eee 0x1b0c0ad48798bc6 0x27643538bbb13ce 0x252c4b389810176)))) (q (q (q (w 0x56e70889990c62 0x1d3c40285b5102d 0x1a2a353c7470ea6 0x201c0fb85b30d46) (w 0x82406987550ea6 0xaac6658da5041e 0xd0a351c3090dee 0x38a43aec2ab0eba)) (q (w 0x196c4f386f712ce 0x2cde2948b369777 0x1de437086df102a 0x2ee43d485b314aa) (w 0x2e245fc8309074a 0x259c1558bbb0412 0x276439b89810dee 0x252c32d865713ce))) (q (q (w 0x31e240ac9e50c62 0x1c2c29485250aea 0x212c42c86e1165a 0x2e245fc83090fd6) (w 0x26bc40a82470492 0x260437b896713b6 0x19444f389d90e6e 0x270c32d865713be)) (q (w 0x2794318894b0cba 0x205632d8e168fd7 0x4143a94b899296 0xa7c1a48083010e) (w 0x1ea44028afb15ba 0x2ee41d285b30f56 0x2e244f183530612 0x259c1558921135e))))) (q (q (q (q (w 0x195c4c089e70dee 0x2794318894b0cb6 0x16cc3648a7a8f57 0x1ea44a68bb7100e) (w 0xcfc1a083a50eda 0x26bc3d5820f053a 0x279c37b82ab1242 0x277432b80bb1302)) (q (w 0x1fac318894b0cb6 0xa764b389e511f2 0x18bc42c85750e19 0x29ec1848ad3087a) (w 0x16cc36489e306a6 0x9245168807105a 0x24844ed87eb053a 0x23e44c086f712ce))) (q (q (w 0x19444f389d90e6e 0x252c32d89dd0cae 0xa7a14ec9e50c62 0x18c45c4429f9816) (w 0x1b8459b86de867f 0x16cc53d843d1096 0x276c3ab88071036 0x196c32b87371242)) (q (w 0xd4c4f383c3078e 0x1b7c17988788683 0x2c2c03e884b110e 0xd041048343053e) (w 0xcfc4f183530612 0x56c4b389810556 0x279c4ec873711f2 0x19744e1865113c2)))) (q (q (q (w 0xa744f286311296 0x10f60e68886853f 0xa7c1ab83f705e6 0x23e432889e113b2) (w 0xa7e318894b02b6 0x29ec082810718f9 0x1e5c3af8751035a 0xaac49089af0f3a)) (q (w 0x18be1b18c148aeb 0x332c370c105020e 0x1b244f185750692 0xa6412683970722) (w 0xf1c1e1829f0536 0x24844ed89af053a 0x279c4b389810556 0x277432b80bb11f2))) (q (q (w 0x2794318894b0cb6 0x2c2c1cd83408537 0x1cdc37b8ccb0eba 0xd4c149829113ce) (w 0xcfc62589e30612 0x259c4f2829b0572 0x252c4ec815b1302 0xbcc6e8429b8c62)) (q (w 0x270c14d8b67087a 0x194432d865d13c2 0x23e40ad86311296 0x9ec60a429b93b2) (w 0xa9c387820f0412 0x157c03d85630546 0x5640aa89d71976 0x31c41d48307028a)))))) (q (q (q (w 0x24844ed89af074a 0x37ca13dc6f70556 0x1c3c55a85d10d4a 0x187c2d782110e16) (w 0x16e430c861d13ba 0x380c13d82470492 0x1cdc37b8921135e 0xa761088bf884f7)) (q (w 0xa7e33e82ab054e 0xe740d681070d4d 0x18ba19fc2ab0602 0xd241a1810706b6) (w 0x1d7c10883cf067e 0x1e9c3bb879f10da 0x92412682ab10d2 0x12842d4870e867f))) (q (q (w 0x16e45af84530c3e 0xa7c123833f13ba 0x26bc13d89c30116 0x252c4b3892113b6) (w 0x21b43f887dd13ca 0x21643bb87611632 0x1bdc43487a714c2 0x279c4ec87370176)) (w 0x9ee302867d0556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,27587070084458534076700648891946116545352124661794),(31,7969898747490334834823),(37,95663820357678),(38,225993278109537287556041821817481411195216556070158342),(41,911162559004888583535002779696),(55,779209057533853835),(88,927837191354318991),(89,963870386419859607),(93,95),(94,941344690694856838),(97,113811668475958),(109,126033542186047456325828627),(114,716158662683549838),(126,121508115734677),(146,12322934001327489499150),(147,12550848575),(148,13355929156955920621615),(169,122407096840658888262115334),(173,1135024766727962806),(191,837756402579759239),(192,981886983952629915),(193,8670987639222433071242),(223,79171279904797),(226,12214329375),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,933942),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(258,194621209362531),(261,2089335797133173826439968242941962),(265,6862837375892594237487),(266,102816485163155),(267,792729753027223687),(269,932332543839166510),(270,12416393279),(272,120410080764051),(273,100067437764751),(274,1035927981531660455),(275,1035927981128999046),(278,129205166907531),(280,12953395353),(283,109962371203209),(284,128104850071694),(287,968361341395034254),(293,2170465435547780508135207559380998),(296,13872496542762679066649),(297,2028384577127457100133599765872650),(298,10994736881380184383498),(308,837765199746654346),(309,1053937981860438154),(310,130305752514731),(311,3187027),(317,343045836853382733753208411970779151294495),(333,9298122885736667791471),(334,62675854155815),(341,516155),(342,56524034363536646295732371),(353,1892448),(358,123616834470152191827386402),(359,2596450519885927753596649456615450),(360,8855301942176215605295),(380,1080969475564880016),(381,120407194714251),(382,1116991675178483832),(392,133603213615274),(393,119309226336310),(396,133603213394067),(397,837769598330101906),(398,1089973376620331187),(399,1089971177462849682),(401,990878240020242571),(407,127243722429311588778786836),(416,2810223323905341317926681924520419926976356392),(422,1058448729185902765),(423,8671005660219421343883),(424,1135024761962668147),(425,1135040161366614133),(435,2329632686237818421138839405581404890183520599456237453346),(452,896305464738879200475201789994),(453,1116998822675251352),(454,1116994424628682904),(457,2596420804488064127389672174477334),(475,118209916428351),(486,123617277192009961460531234),(487,2596450519885927744588900177592339),(488,8486322025257252274310),(489,6899798441129872670736),(491,16107626608),(495,1067447680156934282),(496,132504104452159),(497,102816283811987),(500,139104395952301),(502,170161456641863749985928590550378339639358),(512,132504104665233),(519,14499591248083033849922),(527,1468216364308684806),(528,139103053611165),(531,1085481323139809415),(534,1040449725315760270),(538,579425459663930110651060027592),(548,1117024664621293736),(550,139104530170037),(554,2332724719933924086383570313297926),(555,121510599155912),(556,2039904),(558,8634067138824709456076),(559,113810125037703),(560,262466865186225991416331452422),(561,139104530301109),(562,16443252917),(573,1067481768373346442),(575,109412288176132714901774413),(576,163354646046384696539016463816118745096239),(577,8929215044004330766538),(584,1139544862251368620),(586,8633918500243850543278),(595,8560226104488653357120),(604,129359785583222627934887998),(610,20771662167918654304475664884731084817),(611,500956126577885104443526716218820102840363),(620,1085484072456257681),(622,8855432564711244300430),(626,1522279352254496851),(627,1522266157712302098),(628,1522279351851835410),(631,9335146996416699236506),(632,990912328840200339),(635,1139543212648317098),(636,1089992620221554834),(647,87421509361679),(659,50183103494235256947628264095243165710),(663,995414828620832910),(665,139104596926637),(668,136903761952921),(669,14832836817),(671,120960977551507),(673,132505379938511),(674,9298217479472999424154),(675,4059228375605383596624255433863513543893737548),(697,139104060121269),(700,4103505916690493054526937070523963172245274690),(709,139104060317896),(710,138553297944732),(711,106115422691473),(712,9150449786876590481433),(715,76472638732917312979525774),(717,299484042944250759437482831121697751916594),(718,9335169527061702672557),(719,129205167038618),(720,1117027414004408500),(721,12886401088),(729,194620672491619),(730,194621209395299),(731,11806479192865622130736),(732,1094503917571096746),(733,614092012594657280801826586802),(734,1859799),(735,16242262243),(736,29922832695026112912244742),(739,14905496164052754554914),(742,1427413770607943779548790563849234264546017335),(747,792729752825897095),(748,6899902026121131114550),(749,8670987648019868237962),(751,109413622153383),(759,2535600816102142132265419658395682),(761,1139540462795382987),(762,128655343706227),(763,1121528813870252208),(769,136353804386393),(775,819742000110116918),(781,783712107270774830),(790,1085497266998477000),(792,1753263),(793,139104395952333),(796,1085463728873414798),(797,139103993299149),(799,837755302799220794),(802,9335133471323024957615),(803,6715331001493094449206),(804,9298240006267967209642),(831,886402246914341514360197537830),(834,517286693199637728055689100903967705489437),(841,3023183),(842,102815747006603),(848,711654513232846878),(849,18582121524761859277412751017284279087255094233091331544277002),(852,13724936101522781667380),(860,614092315121309640780722897103),(861,1117027414004564148),(874,990894732896010387),(876,4237620726563626614101396905160139809355432016),(880,164713282278461703394822068178980731805706),(884,12953493657),(886,132504104657065),(900,9150675058121249792105),(905,9335174027361318961352),(912,8486322025257252348046),(915,1094495120404332698),(917,3416427),(919,136902151110825),(920,15643415502335595233342),(927,16644571265),(931,14351864145614343323654),(932,8486466158039661658246),(933,14499438098204019736582),(934,8892375592454631850127),(935,14315123789751604543522),(936,3416435),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,13577366650333239574576),(941,1139544862318485724),(942,302075505649895039029792292902),(943,3514655),(944,3547451),(945,3481963),(946,2271889873848535090615370251567138),(947,3186967),(949,3318039),(951,1116998272918749241),(952,3547423),(953,14647165183078376472610),(954,14794739135668052885538),(955,15938563407514948059198),(956,3187043),(957,3187015),(958,105565331374143),(959,71032288054692741292761181),(960,3186987),(962,284758853980834193189330411567),(965,11179303436497883742270),(967,21269940117222110271070761202089246734),(969,139104597450925),(970,16980344941),(972,9335038907826820432014),(975,3547447),(978,7084261359569871495198),(979,3449191),(982,7969822199492084179094),(983,98416962257043),(985,80273610948675),(987,132506721296433),(988,3547457),(989,2596450519885927753594450164989974),(990,6715331000391569465398),(991,3285347),(992,3318099),(993,14942313105852063088706),(994,15052993570294320398402),(995,711649014735487006),(997,121510599164104),(999,936862535503962271),(1000,1058466873409224843),(1001,1139539913509396685),(1002,136355885252787),(1003,837755302262349882),(1005,3481935),(1006,3514703),(1007,1085485721589465289),(1009,1035908187906162790),(1014,3416411),(1016,3514715),(1017,1058466873409495179),(1018,1089951383434608754),(1020,9150404751430072582169),(1021,124826313759667768529502267),(1022,87421510344839),(1023,1058466323049701515),(1024,1080944184179867760),(1025,702641815480746012),(1028,129207784136843),(1030,7084265876919165763648),(1031,8633913992245169840270),(1034,133605024981039),(1035,108203325463027739284398121),(1036,98967590600800),(1038,15503720512),(1039,2973999),(1040,287236849716500806075570118703),(1041,106115154444457),(1044,121510733349021),(1047,1116972981198831736),(1050,3481969),(1051,139102919499930),(1052,118208104022046),(1053,684627416971264024),(1054,1990752),(1055,166077071196106332299838998073416224161830),(1056,2596450519885927753596649456681002),(1060,1053922586415644778),(1062,129205167055002),(1063,120409073901718),(1064,34156139369260888311283782),(1066,114363101438023),(1067,106115422847129),(1069,309521584070634995852744572988),(1070,98968060395688),(1071,106114684625049),(1072,16242229475),(1073,36876406899306595483246654),(1074,986406528444784793),(1075,2596457951153752797660602337820734),(1076,15495841549745918820414),(1077,2454431560583041301546289728946210),(1078,15790989454925271646270),(1079,1053937981860438171),(1085,9150287705671201398812),(1104,1080970025589129360),(1123,316950433158366405036788400176),(1124,105565599940671),(1141,8486488679886492393677),(1147,113262583857230),(1158,132505110683753),(1159,1058448728715903115),(1161,986406526565638286),(1163,9150670557827942711496),(1165,864771402066083904),(1166,10670530575),(1167,8053850166),(1169,134704738697353),(1170,117657408643097),(1172,11585073225236054728730),(1173,1135007722015465502),(1175,8634058125577939419334),(1177,76473708765688922161709228),(1179,13097485548602093813766),(1181,1053937981860438159),(1182,124806650757288),(1183,113810125013127),(1186,12953444497),(1190,123615100291544634567647238),(1192,113643749955250745678168117),(1193,117269494144196338226946082),(1194,122105197422654854925770786),(1197,1058459725644292241),(1198,106114214731921),(1207,12953428113),(1250,120409073991839),(1252,120956816351372),(1301,1080977166776803345),(1302,123617129618052973334986786),(1303,12322934001327489499206),(1304,126457662546031),(1305,1612349146718330915),(1306,139103993299117),(1307,16711688373),(1308,131956831797359),(1309,3383655),(1310,1080950779504500801),(1311,131951999451201),(1312,1035914782559707201),(1313,2548015),(1314,1117019159009239136),(1315,1117019161626460249),(1316,69518842983037269615321177),(1317,3023159),(1318,1116979577060335681),(1319,1117024659184681049),(1320,1058459725644046478),(1321,1049465169229701254),(1322,3449209),(1323,1139543212648243404),(1324,119311441690777),(1325,3383599),(1326,2596309380213084979248401463246886),(1327,13872496542763753201752),(1328,15237587132713985097790),(1329,3088695),(1330,316949526353262664134387187738),(1331,2596450523211285630467598665105464),(1332,3383611),(1333,118208171548814),(1334,129207783759915),(1335,8855148803293056737310),(1336,1035907085978312769),(1337,3481959),(1338,316947410622438425180156444710),(1339,302093943871829718097587798078),(1340,117658348167233),(1341,916151800327005093586069315639),(1342,1053925882802741313),(1343,933984),(1344,119311240405195),(1345,12550750355),(1346,5829855740962542395422),(1347,13614273654227544555582),(1348,1053921484756230209),(1349,116562259992721),(1350,68460130160588080960673079154992439384),(1351,1058448728514674830),(1352,747749032988717620942231429162),(1353,12550619179),(1354,3023151),(1355,8855419025868775497821),(1356,118208171458695),(1357,16309026880),(1358,8670951612624236003466),(1359,133055739748507),(1360,102266795728959),(1361,131956831281259),(1362,936862532618010763),(1363,109416530981314513498554442),(1364,91277847263391892245962766),(1365,12886196368),(1366,102264783110202),(1367,968374535870169230),(1368,11437526296992653131814),(1369,869296444452053046),(1371,2040035),(1372,139104596893867),(1373,97020798308884142606401578),(1374,1139543212648366288),(1375,1139543212648317130),(1376,1581113),(1377,118208171557017),(1378,86871888363585),(1379,87421510426678),(1380,113811198828698),(1381,117657543196806),(1382,41210408681360035588022568602489569336),(1383,968388282986668167),(1384,71032730812578761746538634),(1386,7933005262641651941512),(1387,3514721),(1388,132504104665257),(1389,18278791686639621810442803507880083470),(1390,3449143),(1391,102266796490815),(1392,111611101692043),(1393,3416379),(1394,981864992377716826),(1395,1058442130840731787),(1396,1134987379708313724),(1397,80273610948704),(1398,837749804301860922),(1399,6862904954082770862138),(1400,2535581007851665260734022372622370),(1401,1058466322848465038),(1402,139102986444973),(1403,139104396075228),(1404,128452869835063674763034666),(1405,3481903),(1406,48060188423039454460649489),(1407,86871083057177),(1408,932356186829086879),(1409,16616688732438838669006218255830958086),(1410,87421510361227),(1411,129207784038539),(1412,91279175645139630714904618),(1413,3383607),(1414,835680),(1415,87421577486478),(1416,869293696008708238),(1417,7896026205551691227270),(1418,819735405792378934),(1419,2596450519885927753590051581509646),(1420,3547439),(1421,12953444525),(1422,1117010368218447929),(1423,139103053766856),(1424,3416445),(1425,932341340804694166),(1426,113810125045899),(1427,106114952462382),(1428,932341891634380959),(1429,102816149790890),(1430,14020088512500852293692),(1431,117659825176744),(1432,14315123807345938333762),(1433,869297544836251801),(1434,1135006073687965820),(1436,990912325216264334),(1437,96217939001483),(1438,1053944579802652841),(1439,87421510426771),(1440,102815008759955),(1441,118210050646163),(1442,869297544769192109),(1443,986391133402873998),(1444,10671513742),(1445,113812742332555),(1446,842260551895662682),(1447,1058448728581857446),(1448,105565331505215),(1449,864791193610469439),(1450,1139542662825058485),(1451,1139539913039519898),(1452,132504104665263),(1453,1139531116342476954),(1454,983142),(1456,5866749241205663326232),(1457,120410952949907),(1458,3383631),(1460,16913465473),(1461,16644964481),(1462,136351656714294),(1463,16174817453),(1464,12549775403),(1465,12953510041),(1466,990912328639307915),(1467,1040432130981970062),(1468,927847088032440384),(1469,105564794503231),(1470,108203325476542386792874022),(1471,783706608773414958),(1472,927821796849270862),(1473,120410617782426),(1474,133056142303399),(1475,8633787858466026315806),(1477,309521584070634995852476137528),(1478,2596450519885927888721682251628570),(1479,136354877939814),(1480,9150670557827942449320),(1481,131957099716711),(1482,842273747646120104),(1483,85768349671449),(1484,131957100232815),(1485,128654538301536),(1486,138553096110173),(1487,1053944579265749130),(1488,12214648886),(1489,38689574245281106435366974),(1490,3383659),(1491,9150639008432972570679),(1492,139102986346675),(1493,1859767),(1494,1040445877024571527),(1495,69290451509314348171575750066560188458),(1496,972895730300797011),(1497,981886983818403975),(1498,34156139369243293977493518),(1499,3449203),(1502,8634062630277010899082),(1503,108203104102101054196080678),(1504,1040428282691043463),(1505,11476918411),(1506,8634058125027579117706),(1507,792727552393306248),(1508,93695551328666912121282582),(1509,6457072074813548388382),(1510,8080642281020750913695),(1511,120407194837134),(1512,1139531116342493384),(1513,981890281547505754),(1514,66196621656182437952249999),(1515,13825409102),(1516,134702725243050),(1517,986406529451647123),(1518,20106926480521241346459497879342301232),(1519,7933045819780329840787),(1520,108202919603130169624551471),(1521,2039922),(1522,111830139837875022511693879),(1523,747749033136291575730863915022),(1524,83569326415901),(1525,968387732895285383),(1526,100615985512595),(1527,9150422825756194070571),(1528,65289669010057027776749704),(1529,711654512695975966),(1530,102815008735379),(1531,15200693644016407478328),(1532,933990),(1533,64987548258139110620332170),(1534,936862533691826311),(1535,12765709902292852490266),(1536,102816753819802),(1537,972895731106103367),(1538,111830250549877308759097394),(1539,986375739971518560),(1540,786486),(1542,114363102093451),(1543,936862535235395729),(1544,113810125013137),(1545,102815008792718),(1546,2028404384168011861222355525255174),(1547,125732343802866668509904910),(1548,120409074057373),(1549,747774121188063341068891242510),(1550,716157013214765195),(1551,990912328639144083),(1552,1058442130840871051),(1553,13577312604388730871887),(1554,1103514961828012178),(1555,8633913992245169733770),(1556,1581105),(1557,1116976274834137143),(1558,61057026490673648194666635),(1559,100066161770513),(1560,927847086824366158),(1561,106115221495953),(1562,12550660250),(1563,15348267597156242407486),(1564,120407194837142),(1565,124524082349806706056069180),(1566,9298249016208954138736),(1567,819754099772031030),(1568,2596450519885927753596099096821786),(1569,810742502202261534),(1570,1058466322915647623),(1571,113648362159196328380137560),(1572,7637861861061993545863),(1573,12953452601),(1574,128106058088617),(1575,16174817425),(1576,1085496717980852429),(1577,15975159621249294188566),(1578,6752292044734167334958),(1579,108203325476542386793103430),(1580,139104932823221),(1581,106115221545129),(1582,8929066406522781909138),(1583,1139544312226996437),(1584,8707921672962785788108),(1585,936862535503929483),(1586,6752296548333794738314),(1587,2596457949340142635243383728619580),(1588,1089973926376145066),(1589,7932816107058786025568),(1590,98416425255046),(1591,7464508634271310528418447090122827),(1592,11585118260682304167978),(1593,2596450521700091462463364203692094),(1594,986403230916870298),(1595,792729752087707787),(1597,7969822195092963901585),(1599,87421241925767),(1600,2152261491714396704202998665865784056023965734),(1601,788210208669253766),(1602,10671472663),(1603,990889236411687060),(1604,16980344949),(1605,1053944573828915243),(1606,122406174359336165880971270),(1607,916182623507745332878251966514),(1608,11437814525719537401894),(1609,132506990485703),(1610,132506990485680),(1611,85771571429441),(1612,7895922622209901838470),(1613,71032730817082911062605983),(1614,1085496717980950733),(1615,7969822188495894134931),(1616,1103511116020621519),(1617,79171280183321),(1618,995415378108162204),(1619,64383048328715367900954771),(1620,30226244894692669781499910),(1621,1058460275534053515),(1622,1058460275534569670),(1623,139104597450987),(1624,1085497268072095913),(1625,7711671320714378879023),(1626,5387097863744826122265),(1627,7932816107608877383704),(1628,5756041752418271895617),(1629,986402131404865678),(1630,5756041752418271895577),(1631,69518621698681120282239015),(1632,1058470171944542378),(1633,14361829407),(1634,129206173646957),(1635,129204025663563),(1636,2596450519885927753590051581542438),(1637,11437499272096421175334),(1638,96768768532615),(1639,13060772240176380764199),(1640,2974055),(1641,113643749973274493660758072),(1642,1139531115805253786),(1643,599229175598864247485581377675),(1644,963870386017198219),(1645,1035880694544719911),(1646,8043496572600890507354),(1647,1040445877024710791),(1648,111830139842387969665982514),(1649,1121528814205788361),(1650,129207784546474),(1651,927828394320977935),(1652,864776896872185881),(1653,8892199938323725557814),(1654,1035927976296177703),(1655,932325396946477086),(1656,102815008792726),(1657,8855274911783164182555),(1658,7674710322558048206879),(1659,37782990570027480871485482),(1660,1053963822531436699),(1661,7600923336362504347663),(1662,8929021365024385925136),(1663,1089970077414260850),(1664,13872496542763753201720),(1665,7121253958802984001682),(1666,810744701695393960),(1667,837768498281513018),(1668,1139543212648366256),(1669,129205167063215),(1670,96217938993287),(1671,5756041755717075517537),(1672,716156463526002742),(1673,1139547061408850093),(1674,6899847980176219652230),(1675,990912328102027403),(1676,111225898279992691584794671),(1677,842266598605668486),(1678,864790096045736000),(1679,100615985512601),(1680,7084337941660231131200),(1681,7084391984856363483200),(1682,1058470170803527855),(1683,864776900026572864),(1684,1139539913509134509),(1685,102816753819818),(1686,87421443252359),(1687,716157561896435770),(1688,1058466322848104590),(1689,911162559004888583535338512432),(1690,91819892392071),(1691,118208171581587),(1692,990906830745215124),(1693,788217355763310608),(1694,53199082445646305766228104),(1695,111225640025577860217970735),(1696,100067235856447),(1697,9298248963432396005392),(1698,12550660235),(1699,8892141388778314014750),(1700,83572548182045),(1701,7969898747490334834833),(1702,1089990967195295774),(1703,316947410622384374288650584078),(1704,16711401502),(1705,864778000075071518),(1706,711652310518341662),(1707,711652310518054929),(1708,856691383371008017142481805338),(1709,16174817455),(1710,990912328639144093),(1711,138548935098399),(1712,37783101309056862575353898),(1713,8043694749126906568850),(1714,1058466322915647630),(1715,10200989720),(1716,100615112966278),(1717,124524082295756912920952912),(1718,106115221545133),(1719,224308023345251),(1720,12282216478),(1721,106115221528721),(1722,8892199937224012447774),(1723,896308694488260742),(1724,7121262966551994310710),(1725,7969822201690302128264),(1726,990912328102273181),(1727,12215107647),(1728,100615985537171),(1729,69521130766643865874161798),(1730,9335169523209788121261),(1731,9298276032309361516649),(1732,87421711663243),(1733,96217939026059),(1734,8707921672960638042284),(1735,1085481323139948679),(1736,96217938968721),(1737,7637740263321761865758),(1738,12953510069),(1739,927820695659610193),(1740,16711688375),(1741,10603716638),(1742,1139547061408858292),(1743,76473708765688922161709233),(1744,9298240006267967250602),(1745,5829819707764255350814),(1746,93695994050526330485137430),(1747,100065759191064),(1748,6752224486891466080280),(1749,810742502202212376),(1750,1053941280395296874),(1751,810742502403670154),(1752,927840490828922958),(1753,8486430115490425069607),(1754,128658296397871),(1755,102266259095598),(1756,8486484121854260568154),(1757,94904624722236330264051738),(1758,4908922549542187436908397598212143),(1759,1085484072456224913),(1760,136905372475561),(1761,139104932995265),(1762,6641602578040793202785),(1763,66498447183652126515765392),(1764,69518842685763405895426071),(1765,54408008319304680359378960),(1766,1035926881885814886),(1767,1053928084376207457),(1769,511844165398355823125555162688826544422950),(1770,833264898989719648),(1771,83569326694431),(1772,86871619928129),(1773,91280208662807758449795110),(1774,11437247068317056983059),(1775,968367938397724810),(1776,927794302950825999),(1777,747749031476053077852298747918),(1778,10603733055),(1779,139104597270685),(1780,1098995965144809500),(1781,109412398870107956040917039),(1782,113261912113215),(1783,9335137998013805895825),(1784,12550660253),(1786,1058470171944239243),(1787,222109000056931),(1788,932347937874485393),(1789,87421711753363),(1790,102157331184271755212709906),(1791,96217939001489),(1792,1058442681200525451),(1793,7018295619367111311143578477486111),(1794,87421711687819),(1795,986402681496125579),(1796,986402681496150155),(1797,963137300016918435382201303046),(1798,1085496716705767594),(1799,14362591297),(1800,14362869918),(1801,960671695881713977011655163933),(1802,932341340804661275),(1803,16309207142),(1804,133055269265467),(1805,963137299869344482792256454666),(1806,8762627419283298188578847875383355),(1807,797232252337733780),(1808,1049465169229701263),(1809,21270122658905521227383915823539503115),(1811,2194765611646900091899993836979903645714477302759175733272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84414fcc290541 0x2604155833f93ba 0xe6e318894b12ce 0xe441a486e10685) (w 0x27741cd8211049a 0x24844ed89af0d92 0x18c44a589670556 0x279c1e183c702b6)) (q (w 0x8241a1439b9302 0xe6c13d443d86c6 0x1e7c58c89e50c62 0x1cdc05d86f70eee) (w 0x260415589e713b2 0xe6e625834684f7 0xa8415382b90356 0x36ec36489dd0422))) (q (q (w 0x15d64ef824f0556 0x8146f581cd05a5 0x1d5c3b988070f22 0x276c55482a70412) (w 0x1cac58c83eb1242 0x1d841278c71186e 0xaac39b86f70eee 0xaac14f42d3878e)) (q (w 0x3102317c24f0b53 0x1a961558151060e 0x1d1c3a782090c5d 0x1a941698083010e) (w 0x15d41e3833f0b92 0x9ec4ef824f18e2 0x24844ed89af0cfa 0x56c318894b12ce)))) (q (q (q (w 0x1ddc3b0879f1632 0x279c4ec87370dee 0x9ee4c082ab0176 0xb4e15381ab0691) (w 0xb4c10782090b81 0x31041d28155078e 0x1e7c58c8c710d4a 0xaac37b87770ec2)) (q (w 0x216c2b1859a867f 0x41c2e045758556 0x17341a48363020a 0xaac3bb879f0422) (w 0x824665459b8612 0x16cc4038a2d0eae 0x18142ba83c30b36 0x1ddc3cf892113b6))) (q (q (w 0x92412682ab0dee 0x15d647c8309067e 0xcfc2ba824f13bd 0x278c1a98a7b0612) (w 0x27944348bb704f6 0x18c44a589670556 0x2ec47c89810dee 0xa6c4f389d90e6e)) (q (w 0x270c7018cba84f7 0x275c0a2807b0116 0x544705433f82b2 0x1d3c15c8de28aeb) (w 0x41c1c2874707ee 0x7240d688af020a 0x166e49089db135e 0x83c10485750e9d))))) (q (q (q (q (w 0xe9463882d3078e 0x1d843cf8b191882 0xb4e15586f70eee 0x2c642e0cc290549) (w 0x18be15586f70eee 0x1d4c40385c7191d 0x84410786a3129a 0x24a40a8833f0c5e)) (q (w 0x1d843cf886d0fe2 0x1bdc4348bb70eee 0x277c124824d0556 0x1cdc18482d3049e) (w 0x26bc4ed892111f2 0x18be5608cca867f 0xf0c1cb859b052e 0xb4c1268249067e))) (q (q (w 0x1ddc3af8b190f3e 0x1b044f1830910da 0x276439b829b04f6 0x24844ed89af0176) (w 0x18c44a589670556 0x56c4c089e70dee 0x41470d427b91f2 0xcfe2da85d08537)) (q (w 0x93410782091605 0x84470b459b8492 0x1a8e40a82ab054e 0x2c0a352c5290b59) (w 0x83c1048bff009e 0xae45e782a113ae 0xf241e383fd11aa 0x1ec48e83ab0752)))) (q (q (q (w 0x24844ed89af0d46 0x30dc571886d0fe2 0x1bdc40a87771632 0xaac4ec87370176) (w 0x3fc10883488d47 0xe7436481b513ba 0x20543bb879f028a 0x276439b80bb0dee)) (q (w 0x331c387439d8556 0x21b43f8856917fe 0x1a9e39b8c371642 0xff415c829d0549) (w 0x1ddc58c867d12ce 0x2ec37b815b102a 0xaac4f389d90e6e 0xa76318894b1302))) (q (q (w 0x2b2c1b2810f115d 0x3fc0708177068e 0x1a9a370c1b9036e 0xfea353c6f70556) (w 0x275c35383911922 0xa7403d82970dc2 0x91c12789df073a 0x20543bb879f0d46)) (q (w 0x18c44a589670556 0x56c13d89810dee 0x279c4ec87370176 0x298c6d2429d93ca) (w 0x42c457836504a2 0x3fc01580a11596 0xe7615581b5036e 0x2cb41e38a2d0681)))))) (q (q (q (q (q (w 0x16cc26f88070efe 0x216421e8a7b0d1a 0x1ea45348add176e 0x1bdc155892113b6) (w 0x278c184835313ce 0x270c32b89df0cb6 0x180c54643418cba 0x332c4eb837b1616)) (q (w 0xba41ab8165165e 0xff41fd88d505de 0x24a41d583c90532 0x270c1ce81450682) (w 0xaac328865d13c2 0x276439b80bb0dee 0x27941a989e30612 0x83c084434193ce))) (q (q (w 0xd5c3b382a10f76 0xff41fd874f0572 0x2b8c63883a5078e 0x1bdc3bb8b19186e) (w 0x15744eb439d8556 0xe5c42d85630ad2 0x276c0a280d7073a 0x1e7c21e81a31242)) (q (w 0x1cdc05d86f70eee 0x137c155830913b2 0x1de42e685b281af 0xf0c1fd874f06ae) (w 0x3104494824f0492 0x1a3421e825101ae 0x1d443cf884b14f6 0x30dc3bb8a6115c6)))) (q (q (q (w 0x278c1a983090682 0x24844ed89e5053a 0x18c44a589670556 0x56c13d89810dee) (w 0x279c4ec87370176 0x2cbc173892481af 0xdf41c28383115e 0x210213dc3fd07f6)) (q (w 0xa761558657049e 0xd221a0c6c313b9 0x9ec06b43538a1e 0x186206bc15b13b2) (w 0x1ec152415b88a6 0x1d546b7881684f7 0x9ea1bec3071606 0x389c1fa427b8572))) (q (q (w 0x1e7c3d3838383c2 0x1ddc43487b91632 0xe7632d87450556 0xa84287c1e11c4d) (w 0x1ed452d8b0b1476 0x73c108865b0556 0x17364ed892113b2 0x59464a8b5709dd)) (q (w 0x76c4f088d50c6a 0x1d141fa82b90592 0x2c2c1cf8ab089df 0x278c27787b50b9a) (w 0x1c0c37e89df13ae 0x73c47c839d0e02 0x24844ed89e5163a 0x26644ec80bb0556))))) (q (q (q (q (w 0xe0a1cec9670422 0xe0e32d87450556 0x178c277cd0913c1 0xa942e982b90592) (w 0x7dc3a98019003e 0xd244ef824d0492 0x278c184829d074a 0xe0c1ae83590d82)) (q (w 0x1ee458c879f0f4e 0x1ddc43483cf15c6 0x276c4d78c37039e 0x1d1405d82ab1242) (w 0x259c108865b13b2 0x1bf436089e28707 0x26641ce83830b9b 0x2604318894b01ae))) (q (q (w 0x1e7c14887768707 0xc246658a5d0eba 0x260415586c913c6 0x2ec318894b12ce) (w 0xfd2148c9d90e8a 0xaac14982991576 0xe9414683f48527 0x30dc3bb8ae30f72)) (q (w 0x385c4f183090526 0x259c4c082ab0522 0x1d1405d86311296 0x2fe2146c9dd13b2) (w 0x2c7414682918dfa 0xa361c189991302 0xa32149c6b30a85 0x143a146c3830682)))) (q (q (q (w 0x641608b030106 0xd1c1c882a70542 0x2c643cf87a71562 0x196c108877710d2) (w 0xa661dd87450556 0xa344f28b1d1c2e 0x252c05d89d91332 0x24844c089670c62)) (q (w 0x1ae2160c9af13b6 0x1c542c284210bf2 0x277c4e186350e32 0x194432b865d13c2) (w 0x1d4c1268e228707 0x1a3c34e80d509ce 0xaac61b87510d16 0x784084439d8f82))) (q (q (w 0x93c620857501a6 0x1dac3bc839d0b66 0x10f410781f70e9e 0x1ddc3dd879f1996) (w 0xb044f183090706 0x276c4d7829913ba 0x252c4b382ab1242 0x1d1405d80d70c62)) (q (w 0x23541dc83bb13b2 0x26644c0828d077a 0x2ac214ccb1d13ca 0x2fe41088d3f1496) (w 0x1c6430f863513c2 0xe544ef89d70b06 0xa6438087030dfa 0x18c44a5896713ca))))))) (q (q (q (q (q (q (w 0xa341de88d501ae 0x332a14cc9991302 0x1e7c36089e307de 0xaac32d82110eee) (w 0xb064ec87450176 0x275c30585830f29 0xd02028c15d00a2 0x1aac4f1415d8582)) (q (w 0x57438186fd1bd2 0x266414683bd0532 0x18c44a589671302 0x23e20aec0d70e0a) (w 0x51407f81ab0362 0xae41cd81ab80f6 0xea40d8c2a1054e 0xa36108865b0556))) (q (q (w 0xae42f185e509dd 0x6400f82a50ba6 0xae468442998cb6 0x179400e89e1054a) (w 0x16d42e885d50bc6 0xa641a38a2d100e 0xa34126824906fa 0x24844ed89af13be)) (q (w 0xa36108865b0556 0xaac12781b11b75 0xd6c14c8c148363 0xd0c1a4824d0492) (w 0x276c4d783a5087a 0xa6610882ab1242 0x277c14c83090519 0x2c643cf87a70362)))) (q (q (q (w 0x1ddc43483cf15c6 0xaac32d8211186e 0x1c5423286ba8363 0x1b244f089df0c6a) (w 0x18c44a586510cae 0x306a146c15d01ae 0xa661a483570356 0x385a160c66513c1)) (q (w 0x332a1a0c73d0362 0xa6615583090532 0x7dc2d9869f0d15 0x2b043dd437d900a) (w 0xdf43a980d30707 0x9341248299041e 0x24a414e83a5087a 0x1e7c1a089e30612))) (q (q (w 0x1ddc57187511632 0x6c44ee828d186e 0xaac49089db135e 0x18c44a589671302) (w 0x1cf40ae80bb01ae 0x36fa0d8c9d913ca 0x18d433b8c9518be 0xafc15e89e1110e)) (q (w 0x1b8447c42998572 0x2e4215ec07b0106 0x8a416289e10c6a 0xae414c82bd1606) (w 0x26bc15382a10032 0x2794155892113b6 0x3422114c2110b92 0x178c2f289e105de))))) (q (q (q (q (w 0x16d400f89368683 0x118a1cdc5d10ba6 0xd044f08b2f0c6a 0x211c35443418bca) (w 0x1b8c2da85250f7e 0xea639e85d10dbe 0xd044f082e91a11 0xea21a0c5e30bca)) (q (w 0xd1a1dcca550f4e 0x8a610882ab0452 0x2c2c539884b0751 0xee43c482290f36) (w 0x278c4ef89e50e0a 0x23e2114c3010422 0x10740d689c31936 0x1c044ef82ab003a))) (q (q (w 0x764c0870313ae 0xd041cf8ac10451 0x1c0c4eb89df13c6 0x57439287010dfa) (w 0x18c44a580d713b2 0x8a64b389e51302 0x1a5c0da85570c39 0x344082831b11f2)) (q (w 0x24844d780ff0736 0x17442d789e313be 0x18c44a589670422 0x7406d875281a3) (w 0x91c12683a101a2 0x20143e084e50b52 0x1a642928321065a 0x1b8c1d485af0b6a)))) (q (q (q (w 0x212c2e885d30dbe 0x2c2c57d8a730ebe 0xd0c3cd879d0f2e 0x1c141558921135e) (w 0x1c944ec873d0176 0x259c108870313ae 0x278c1a086311296 0x260438089df0dfa)) (q (w 0x8a406b815d13ca 0x6ac1d1401d8362 0x204c3cf87610692 0x28b440385b50ba2) (w 0x276c15382a10532 0x278c4ef82ab1242 0x1dac08440d18422 0x16d41cd880502aa))) (q (q (w 0x17442e98ddd003e 0x2b743d383a30692 0x3443c3878915c6 0x8441558921135e) (w 0x9ec1ff40d186ca 0xd2414d88f90dc2 0x17444098b190f3e 0x28b43a788070b6a)) (q (w 0xd8c068824d0492 0x8a400e835706b6 0x276c4d782110682 0x252c4b382ab1242) (w 0x27940ae80d70c62 0x275c38089df0e4a 0x6c437e89e30e06 0xa444c0401d9302)))))) (q (q (q (q (q (w 0xa6c1ad874e81a3 0x6c400e80d081b7 0xd240d585c0803b 0x1b044f183091252) (w 0x1ddc5718b190f3e 0x259c1558211186e 0x370c4f087410ca2 0x1b5c05d898116ba)) (q (w 0x35c00e86311296 0x1d4a068c9d902ba 0x3420d8c0870106 0x764c0801d0b9a) (w 0xaac13c82490541 0xaac1c8829e81a3 0xcfa114c65b0422 0x9ee33e86050682))) (q (q (w 0xa4662081ab054d 0x201c13d89df049e 0x8a41a18349145a 0x2c643cf87a701a2) (w 0x279439e877710d2 0x2ec155892113b6 0x1b04108865b13b2 0x740ae80d71302)) (q (w 0x8a6318894b12ce 0xaac3bb8b190521 0x1ddc3cf862e8523 0xa6615589e50e7a) (w 0x1324413877b083d 0x174c68c84c70982 0xdaa14fc7410cb6 0x1dd402687a10202)))) (q (q (q (w 0xa9400c829f0bd2 0x40619382110cb6 0x93c08082b91901 0x34466583490522) (w 0x2c643cf87a71062 0x1d043bb886914c2 0xa6436b8dc313c2 0x84411489e30612)) (q (w 0x24844ed89af0cb6 0x252c4b389810556 0x2ec06b87050c62 0x740ae83eb13b2) (w 0xa3414c8bf88203 0x27640ae810113ba 0x8a64c089670176 0x1460a6805111a9))) (q (q (w 0x4243ab832b04a1 0x1d4c2d98155100e 0x9e41be876b073a 0x26bc0d580d30546) (w 0x30dc3a8892113b6 0x21a452a87771632 0x1cf415583091882 0xa4456083928523)) (q (w 0xaac1848c410c0a 0x37f408442918e7a 0x299c34682510a4a 0x1f943b4874f0656) (w 0x1d54003874704f2 0x36940d580d31552 0x1d4449089db135e 0x1ddc3cf8b19186e))))) (q (q (q (q (w 0xaac39e886914aa 0x277c0288ac10612 0x30dc3958c410522 0x278c18482ab0e7a) (w 0x201c34f875680a3 0xe7406a85b30d1a 0xaac61b875106fa 0x9241be87530706)) (q (w 0xc24028824f049a 0x83c1048e1713c6 0xa3461b87510452 0x276c4d789e50e7a) (w 0x259c4c082ab1242 0x2ec06b86311296 0x277400e815d13b2 0x4044ee86c30202))) (q (q (w 0x4140dc88f880a3 0x387416040d381fe 0x296c58c85831062 0x9f41e280d111aa) (w 0x25441d440d184f2 0x1e6c5858a731096 0x643a940d58686 0xd2403d82bd01a6)) (q (w 0x204c58c879f054e 0x28b40fb880704f6 0x34406a835b06c6 0x276c4d782110682) (w 0x1c144b382ab1242 0x252c5fc89e313be 0x276405d80d70c62 0xe54392871d02ba)))) (q (q (q (w 0x275c380801d0732 0x260402886fd0e06 0x6436089e48033 0x260402886fd13c6) (w 0x7631a86768033 0x32ea028c29b0e9d 0x34630e8b0700c6 0x1362069c24f0035)) (q (w 0x16c46b040d589ae 0x40603d81b881af 0x6e4696805d1595 0x44419e8d81158e) (w 0x23e446a88af110e 0x73c0ed81e103c6 0x5764cc89d90032 0x2cba0d5c36f1af5))) (q (q (w 0x5741b6837112de 0x8a60ae83fb0032 0x946471869b11cd 0x9ee5518b931419) (w 0xa3637986f513d9 0x322148c6f113e1 0x2f02064c2b9096e 0x1bd438642998152)) (q (w 0x1bd4148429f8ad2 0x1bcc3788a188523 0xb0605482b6857b 0xc6e32a864b139d) (w 0x28ac44284c11125 0x27d437d8a26865b 0x1bc43fa42918522 0x197432d89ca867f)))))))) (q (q (q (q (q (q (q (w 0xdbe39a89fc8683 0x19e21bec56918cd 0xe0e26a85ff05e2 0xe4e61587f91149) (w 0xe5661585911151 0xe6645483db1145 0x28621cdc0111b5d 0x34621cec6fb0dfe)) (q (w 0x84458b43a1950e 0x18d44d143a38cb6 0xea63288657134a 0x195c48286351205) (w 0x18d44fe43b98ca2 0x1dda1ddcb9b0ca2 0x19444e743cf8df6 0x184423d43ef8cba))) (q (q (w 0x20444043f580ce 0xf6c4a7447b932e 0xf6c48d44c7933a 0xb2467d44c996fe) (w 0x22642b4888889af 0x27643a2899889b3 0x27b437c89f089cb 0x12dc063439d873a)) (q (w 0x143e038819e89df 0x372a2c8cb950765 0x21722d4c00d0026 0x2c0c345b5866a) (w 0x27246b145c18012 0x10c0674497892e 0x15f407c819a8b9b 0x18c65f78a1a8bd3)))) (q (q (q (w 0x2baa346c37718f5 0x31a34bc16b02ce 0x125c0cf46a380d6 0x1a9e1848a64892f) (w 0x2e02354c1db11ad 0x1be448346b9821e 0x76c0f188728dc3 0x12f625e86a48dc7)) (q (w 0x11562a684550a95 0x152e51186f3142d 0xa344fa86ff1439 0x1434289813a851b) (w 0x3400988028d4b 0x58460e470f8022 0x1d7607c813c8e8b 0x4400680131001))) (q (q (w 0x1d9610487648ecf 0x1da615c807b0195 0x233a3b6c1c3119d 0x1bf44bd47738ad6) (w 0x1dee0b5891a8eeb 0x2efa3bfc27f0735 0x1c0450c47918422 0x21723cbc5f5131e)) (q (w 0x28723cdc93305de 0x370c50d479d8df2 0x23c23d0ca1d142e 0x21ca3d4c9030e02) (w 0x24123d5c1c3039a 0x73443f47bf9b46 0x1d0439b8a228f83 0x26341278a168fcb))))) (q (q (q (q (w 0x80410182f68fd7 0x1eae3d58bf28ff3 0x201e4bf808b11e1 0x26323acc7591215) (w 0x1bf435342138426 0x205637e89068d4f 0x206e37e86f7144d 0x206c4c986f1131d)) (q (w 0x23f40df88d89037 0x16c409441bf8f56 0x20b63288800904f 0x210645d81e11349) (w 0x211e37d8703131d 0x73c43cc1c91151 0x260c37e89f0923b 0x73c6aa4847908e))) (q (q (w 0x22c438188a69243 0x22c437d88bc9253 0x25a4381895e926f 0x440068ae4929b) (w 0xb9c6d549518026 0x275e0e681c910e2 0x276e0e481c31135 0x18d465846a18d42)) (q (w 0x1b86370890293db 0xec24fac6ff1ab1 0x24944574a2b8736 0x226c0ef8872924b) (w 0x75438748739a92 0x14ac5144a2d9b56 0xbcc3b34a4b9182 0xbb43974a5d85ce)))) (q (q (q (w 0x29a60e68d5694c7 0x29a443a81c910e1 0x22b40ea88d294f7 0x22c42b488c0950f) (w 0x33fa26cc4d903be 0x7544704a8d9716 0x58c1da4aa39176 0x67c28980fa956b)) (q (w 0x11c40c140fb8332 0x219c33086dc8307 0x167255dc86914aa 0x18d46c6459d8406) (w 0xaf43ce8a2695a7 0x2cd454682fc857b 0x274426188948f3b 0x288c5c58a1e944f))) (q (q (w 0x94452f88dc951b 0x264c1278a1c84a3 0x18c406b8a209327 0x28a45128a131436) (w 0x1b1c4f240d79322 0xc3424a4a1d8da6 0x2b8e5468a20892b 0x2fda585c6f114ed)) (q (w 0x14cc2484b1794c2 0x2c762f28b168a67 0x218c53087071ad5 0x2c8626085e514ee) (w 0xdc4596c96f1885 0x21d40e483fb06da 0x29a60e4812d14d2 0x21b456b8abb0b59)))))) (q (q (q (q (q (w 0x73437485a89577 0x2d5e14382f6966f 0x194434d85691575 0x22fc45d88bd1162) (w 0x7344384abb9182 0xe862f283a096bf 0x287c50b8c3d19c1 0x2dfe077813896cf)) (q (w 0xdc46d5896f16bd 0x2dcc44e83fb06da 0x38644c04a6994d2 0x2d7e31088669303) (w 0xaf43f984f90ffd 0x58459244f98522 0x2e265e182688fff 0xbea31fc2ab0c7d))) (q (q (w 0x23457042fb811a 0x2e4e08e8c7e95c3 0x216a5dcc69b14ed 0x20bc15586510aee) (w 0x2bb44008ae91006 0x2ba440183c90fea 0x218c543457795da 0x321c1fe4bbb9546)) (q (w 0x32c22580469783 0xaac58b444b818a 0x20bc57688010bca 0xaac5c54bc38fc6) (w 0x1fd44178aed15d2 0x2fce0b081b497df 0x3ea416c82d17dd 0x5845f7c1b700aa)))) (q (q (q (w 0x2492416cd81105a 0x2fde1fd83730da6 0x1b4c3014c0b989e 0x2eea416cb93105a) (w 0x5cc0dc8b9d0136 0x18fc40d811917da 0xdb45fb8c0b105a 0xdcc301835714d2)) (q (w 0x2e7636683fb06ea 0xb9c52e86510f39 0x2340db80570896 0x2e4c3018b9d0aee) (w 0x2fdc605882d0c7e 0x1b34534836d06e2 0xfec1ab837306ea 0x121c67c43758da6))) (q (q (w 0xf7e14483de8aef 0x364a05ec0230179 0xa2c168463f8156 0x1e760898cb685a3) (w 0x171a416c1111b51 0xaac1d341e583ca 0xeae15583aa874f 0x2aa21d2c2ab0749)) (q (w 0xeec4a745c78556 0x29766e1859c8777 0xf8a3fdc2ab0ff5 0x1cec69943e381c6) (w 0x12f639e84bc9553 0x13e24ebc9d71239 0x79c12944f9801e 0xab60b882ac84a7))))) (q (q (q (q (w 0x166a14ec7010539 0xf941d1459b83d2 0x2e761558c408747 0x149a56dc65d15b5) (w 0x7a458145278556 0xdf639b837c83d3 0x1a12167c2ab059d 0x195426246858556)) (q (w 0x1b6639e86d8898b 0xd9a22ac6fb08a9 0x193462b43678e86 0x2c0e1558da48e87) (w 0x2aa221ec3e50879 0x165425e4aa98c9a 0xa7e39b829e897b 0x206a2cac59913e9))) (q (q (w 0x36d429344f989f2 0x231e39a88c68a4f 0x13121bec59306f9 0x152c5b344c58de6) (w 0x11562cc84548a97 0x12822c9c36d165d 0x18466b44c38986 0x1540f783ae8b33)) (q (w 0x6d407d802b0696 0x28b40b18d81036e 0xfec1b8836d1566 0xdd45b78a69067a) (w 0x47408c81ee875f 0x28842a58a0e93eb 0x23465e882c8a97 0x2e4c0db81b517da)))) (q (q (q (w 0x16644fa8d1496cf 0x6dc0da8bed0056 0xa1417b459982f2 0x58c6c080fb07fa) (w 0x21cc1b9836d06e2 0xfec1b983af0516 0x20ea1d7ca6906ea 0x5d40b8880303aa)) (q (w 0xff24facb9316ce 0x36040db80fb0172 0x29a41d789f502c6 0xfec1b9836d06ea) (w 0x9ac3cd83b081f7 0xdd624a8d9d050e 0x28aa1d7c2830735 0xdb46c2849590ba))) (q (q (w 0xff46cc837506e2 0x29a41458d4507f6 0x1fe46cf437581f6 0x1fe62d887e28f37) (w 0xa2c114879b07f9 0x2f0a3cdc37501f6 0xbdc5c98e050da2 0x1bf45168d8107fa)) (q (w 0x341c67f86030ca2 0xdc41b683730ece 0x1e6c68983fb06ae 0xdd407d8a690516) (w 0xdb45b78b2e81f7 0x3ec1bac3fb06e2 0x9fc13540fb8d8e 0x208e17688228f37))))))) (q (q (q (q (q (q (w 0x27d65b786ed165d 0x3ee36986cd01f5 0x229a515c62113f5 0x2d9e45e8a2d8dfa) (w 0x2f0e43f87031111 0x16c430482950ba1 0x1fac1658890852b 0xa545304bf7849e)) (q (w 0x2aa44188a3b174a 0xa5632886f10c42 0xa525d2ce0515d5 0xd345974c0b8bca) (w 0x277c1fd837106da 0x278416585e5052a 0x27944f1888713ba 0x277a14ac6d113ce))) (q (q (w 0x279c4ee89e11816 0xa5414580d71852 0xbdc13f8da081af 0x218406b837107fa) (w 0x1b444f183fb0516 0xa562c983fa81af 0xdd406b896f1046 0x2c5c5c58d8681af)) (q (w 0x35e36380d6869b 0x18f41d78b950761 0x34a1b6cd9d1b3e 0x1a7c57d85f10bca) (w 0x2b343988b1713f6 0xaac37e82711a26 0x261440c86030ca2 0x249c4fb89ff13fa)))) (q (q (q (w 0xcf407d82b91402 0x36541b883fd06da 0xfec1ab837301ae 0x34e3638d9513ea) (w 0x35e46e814f13d5 0x273a069c6cd01a5 0x3ee5188a0f0cb2 0xd3658b834d0e11)) (q (w 0xdb64fc8659138d 0xa52069c0d31295 0xff406982d505b6 0xa56051834e81a7) (w 0x2c721a6c34d15c5 0x8465443718c9a 0x1bc451140218ba2 0xebe0e488be86eb))) (q (q (w 0x12c22c9c7cd083d 0x13cc2ac47cd8552 0x277632a89ca9047 0x29da069c6d301a5) (w 0x241448489011b36 0x205640a88f093bf 0x279668386fd19fd 0x27d64c286fd13fd)) (q (w 0x22da518c6fd1319 0x3802566c88f03be 0x17946694ae3811e 0x292c527884b117a) (w 0xd34530852b148e 0x229c0e488f0948f 0xacc140844a9497 0x348c1b4834c8503))))) (q (q (q (q (w 0x16640db82911576 0x20ea527c60301a6 0xa441a6891b06d2 0x2c760698599011a) (w 0x220248ec91d1aa5 0x77c0f081b7011a 0x13241cc8b7b02ea 0xcfe27c833e8733)) (q (w 0x2e564d58bb9134d 0xda4605c1df1101 0xa4455d8b1d069a 0x12c48e8599149e) (w 0x28e430180d30732 0xa8426b82a68733 0x16660b88bec89af 0xe660698399123a))) (q (q (w 0x293e4d08b951349 0x230445b8bb91179 0xd3452783691176 0xe6451c88c91036) (w 0xd521ccc60301a6 0xab618a8119055a 0xd5669081e31a75 0x5d469181e11075)) (q (w 0x166448e8355036e 0x1a6c52f4599923a 0x22ec46088b7117a 0x34c2cc48c99096) (w 0xda446443998732 0xda63018a4714c2 0x16664bd81e1114d 0x7841b4864d116d)))) (q (q (q (w 0x21042cc82ab149e 0x180c06983991036 0x19343f143698d9a 0x1b4c1b443999002) (w 0x6d402e84c886d3 0x2dec0888b410372 0x4441aa81b88c07 0x168a156c2ad1193)) (q (w 0x180c1568d9b07ba 0xf761b4821d01a6 0x26ac4d386f1149d 0x291e3788bb88c07) (w 0x293e3fa87e315d2 0x24044838a471215 0x347c49589de948f 0x2984425825102d6))) (q (q (w 0x2c2a128c6d309f2 0x2404483890b1256 0x73c1288a4f1682 0xf74301836903b6) (w 0x347a128ca3901a6 0x73c470890502c6 0x180c1b4825103b6 0xed2128c0d307ba)) (q (w 0x2d0446444f99012 0xda40e78a471193 0x94406983dd0c06 0x13e613084f89257) (w 0x13e41318a831001 0xd5c156890489f3 0x13e413d8a8d039e 0x34c30182511256)))))) (q (q (q (q (q (w 0x9461ee886106d2 0x1b4c0fa86f113cd 0xf343e241f5867a 0x18ac42d892d136e) (w 0x1c242f28d870be2 0xb2433486670b86 0x14a429285a70b56 0x168c53088310096)) (q (w 0x28e40fa83d701a6 0x2bc20fac25107ba 0x330c6b84251864e 0x34c46486d30b46) (w 0x7d6366836903ea 0x572156ca3d1349 0x7d406983698da6 0x24746918c3483eb))) (q (q (w 0xed412e8590879b 0x8b412e893287bb 0xc54186831703e2 0x233c0f8c3b50766) (w 0xc5e68f88f30386 0x70c46781670ef5 0xc5c27ccd2311e6 0xc5e0fa80d3079a)) (q (w 0x78448e8df11135 0xf3618b80d303b6 0x7d468f81f11185 0xc5c0e781db079a) (w 0x5d40b588c283e3 0x5c40b1880283eb 0x230c0b387c6879b 0x73c0f881f5079a)))) (q (q (q (w 0x32aa0f8c31703b6 0x302c45441f58122 0x164668f8b05062f 0x168e576870315c9) (w 0x3bc02184210339 0x180e3b688f28be3 0x7c606981f106d1 0x269a315c2651be9)) (q (w 0x266a384c9a30df2 0x25fa3b6c97b0e06 0x1dcc4cd477b8dfa 0x76c0e788c28ee7) (w 0x160c2ae46038c06 0x232652089a09187 0x59c495c1cf0f8d 0x246a496c60309f2))) (q (q (w 0x1c0c4f7492b9256 0x10c0634933931a 0x46608c8b2293bf 0x3604417ce05105d) (w 0x73c47288971212 0x7c44d481db03c6 0x194c4d141f181a6 0x19c63149e79342)) (q (w 0x1f8c3298848947b 0x269c53a89a29483 0x16745694a479342 0x10442448916949f) (w 0x4fa244c92f095e 0x2832220c441088a 0x150c25749dd93ba 0x194c32c89cc951b))))) (q (q (q (q (w 0x1743a449dd93ba 0x209c4d34abb80ca 0x2b4e4d189a112f6 0x21c60f181e110e1) (w 0x38442c88111160a 0x164653c89988223 0x34c6b48111036a 0x4445f685908223)) (q (w 0xf32088c6d301a6 0x13e627c817503b6 0xda608880d306d2 0x1646301816b1259) (w 0x4441b486d302ba 0x13540fa411181a6 0x24b63718d2686d3 0x309a53cc4d51c11))) (q (q (w 0x2ac6414af18152 0x2c7655d81b69617 0x13c25bdc0610965 0x110c21944f182e6) (w 0x11cc606855e972b 0x2fb627a8c1e9773 0x117622e84770ab1 0x30d22acc2111561)) (q (w 0x47c63f4c1582f2 0x307608f81b49837 0x15664b98559141d 0x12b46068cd90375) (w 0x1f42615c92f08fa 0x15644ab47d182ee 0x255e27685208ab3 0x30d60b881751001)))) (q (q (q (w 0x2c1261ec26107a1 0x18d46304c4182ea 0x298605d8a6098af 0x288a631c39512c1) (w 0x285a633c73b0e66 0x268a638c31b0c9e 0x265a53ec9fb14fa 0x31e64e3888503c6)) (q (w 0x29ee53d8aff1165 0x2bfe4fd81cf1345 0x267263dc1cf1335 0x73c4d54c7d9bae) (w 0x23ea63fca031216 0x2bfc4814c7b98f6 0x321e0e788f09903 0x237a647c1d311ad))) (q (q (w 0x326e4818c918382 0x32ae20884130b11 0x22ca544ca8913f5 0xa9a438c8711946) (w 0x1e2e05d82110f16 0x268263dcc7b13d1 0x2732651c9970cb2 0x2cd218dc31b18e2)) (q (w 0x27364b7895d0dd2 0x2802638c1d311c1 0x32c64d48a4d949a 0x2672515ca2b13f9) (w 0x1cba65bc91d1bb2 0xe0462d472f85b6 0x30c661889c698b7 0x2b163018ac51339))))))))) (q (q (q (q (q (q (q (q (w 0x32f64e3865513f5 0x4ea661c2e50569 0x3252663c0ef021a 0x10446524cd38c6a) (w 0x1aa6354899a994b 0x267266bc08f1255 0x29aa18bc871062e 0x1cf44e94cd980f6)) (q (w 0x1cf417e49d3938e 0x70c40c42fd9032 0x18c439e89fa99c3 0x2ec1c78db7049e) (w 0x27cc39e89e899f3 0x23645f488fc9a2b 0x25743874be98d42 0x29ea693c6e91636))) (q (q (w 0x313c53d4d33928a 0x210626088409a8b 0x352646c81d31339 0x2b0a2ebc21f0bad) (w 0x1cdc4ea4d5382c6 0x28ac5014d55938e 0x16662cc89849457 0x27e26abca3f1349)) (q (w 0x183c4b54d599192 0x358e15c8dda8c1f 0x35a6507821112e5 0xdbe3f2836f1405) (w 0x1f964bd8c871309 0x2332643c2ef07f9 0x35ae4bd898503b6 0x27ea6b7c1350331)))) (q (q (q (w 0x76c4fe4d7183b6 0x22841c54d8591c2 0x2e3605d8b8c9143 0x64e56a81931585) (w 0x15320d6c0bb0359 0x2ec2a4454d8176 0x16b605d85ac8a93 0x12822a7c0bb0a9d)) (q (w 0x2ec25144a18176 0x127e05d849e8947 0x2e2a252c0bb0949 0x2ec3dd4ad58176) (w 0x299e05d8a668f77 0x1dda1f6c0bb07d9 0x2ec43447778176 0x2e2e05d8c3690d3))) (q (q (w 0x1cc2436c0bb10d9 0x2ec5ce47318176 0x1a1605d8684973b 0x1fea25cc0bb0971) (w 0x2ec02547fb8176 0x30de05d8cf68097 0x31ca53ac0bb14e9 0x2ec53b4c738176)) (q (w 0x2b6e05d8ada94ef 0x36da433c0bb10cd 0x2ec42d4cf78176 0x299605d8a6490b7) (w 0x3582262c0bb0989 0x2ec14e4d618176 0x231e05d88c6853b 0x1b62169c0bb05a5))))) (q (q (q (q (w 0x2ec66446d98176 0xf3e05d83ce9993 0xb3a1d1c0bb0745 0x2ec35342cf8176) (w 0xd3605d834c8d4f 0x2d7a1b8c0bb06e1 0x2ec5904b5f8176 0x130e05d84c29643)) (q (w 0x34a58bc0bb162d 0x2ec08840d38176 0x291e05d8a468223 0xe820f8c0bb03e1) (w 0x1fc443640bb8176 0xbc01184508743 0xacc01682269b27 0xac471082b29b33))) (q (q (w 0x1c7c38e8bae9b47 0x369620c84a2975f 0x6e408f811b0fe9 0x22c2514da99b12) (w 0x6c11582a08947 0x6d40af87f48037 0x1fd2115c7451a5a 0x22526d7c093011a)) (q (w 0x76c47181e30456 0x73c48381e1117a 0x108406a89de9b6f 0x44c4f149df8b0a) (w 0x241c45e8db71b77 0x22f26dbc1cf03c2 0x22540ef8dbb9b76 0x42c3fa4dbf9c0a)))) (q (q (q (w 0x36a44f14dcb821e 0x22f40ef88951b5e 0x278a6d4cdbf1b96 0x36ea6d4cda90236) (w 0x36a66d488e303aa 0x174c1b5822f1991 0x118420f8a5f049e 0x103420584ff0a02)) (q (w 0x1e8c3e487e109d2 0xc040d8874b000e 0x8441a48347060e 0x21c4e8842d1422) (w 0x29cc0d6854d0116 0x1d7c3f8879f1096 0x21b43bb8a610e62 0x19444ba8b13171a))) (q (q (w 0x269c49c89bd14d2 0xaac0a2890701fe 0x4dc1ff40078e82 0x269c67e822f818a) (w 0xbb467f436b912a 0x4d407b80c51ae6 0x158c0d041338266 0x4cc1798a1f000e)) (q (w 0x256411789a7117a 0x263c42389f106d6 0x1740b5816d00ca 0x269c004804900d6) (w 0x33fa003c895117a 0xbb40a1822f86f6 0x3140d0853b05ce 0x33fa1b5c133018e)))))) (q (q (q (q (q (w 0x1c4176840b8dd2 0xe04117440d91c6 0x103420fc3f7045f 0xac012836b00e2) (w 0x269c07080070fea 0x1e4718895117a 0x278a012c071083d 0x2fc67f8d7b14b2)) (q (w 0x1cc117802505da 0x662012c8e300e2 0x9647180250266 0x4ce0cd853b0285) (w 0x33fc1b5c0f70331 0x2e620f80b905da 0x2e40388d6f1ae5 0x22544718007004a))) (q (q (w 0x7240e681c3117a 0x36dc4d38da9120e 0x3dc6198cfe800f 0x25bc05cc22f004b) (w 0x2fc1fb440d8332 0x8bc20680b90272 0x70c44a88e312de 0x269c0da8907039a)) (q (w 0x102a05cc0071b6e 0x9411781390082 0x14ec0674025845e 0x25bc01240bf8276) (w 0x7340e1889511c6 0x960038db7134e 0x114c1238cc51431 0x130c15185c70cce)))) (q (q (q (w 0xb2c3ee8b191062 0x287c436877714c2 0x8bc5128b6f0e7a 0x289c32e83fb070a) (w 0x29c155895913a2 0x263c4238895014a 0x58c0b2822b0fea 0x6e402e807b02be)) (q (w 0x287c29188628457 0x25bc1178401027a 0x27c442382ab0ad6 0x5c406e8173131e) (w 0x225404d8daf13a2 0x6e411588e303b2 0x269c05c8025120e 0x6e2012c0071b6e))) (q (q (w 0x238c0da815f1b5e 0x77c0ea8907112a 0x1c01288bd0392 0x6b43b88776800f) (w 0x2e62e48bf8804b 0xd9a0d6c175121d 0x1ddc53087b910b2 0x8ae39c82ab077e)) (q (w 0x31da117c0910d45 0x1c4ff42cb801e 0xd9e1278b9c800f 0x10ca205cda50a41) (w 0x107e290840d8d9e 0x1282230c69b17b9 0x1b4c09344c38d26 0x47c08d891a89d3))))) (q (q (q (q (w 0x25ec274899889ff 0x316459744e98556 0x11e624384788a03 0x9aa243c6c50e7d) (w 0x9fc51e847d0f9a 0x8ec2b9839a8d27 0x19bc2a186b30dde 0x360a351c27f0ce2)) (q (w 0x9ae135893b0012 0x162a39ccd2b18d1 0xac2335c6ef0cd6 0x121c272473f9b32) (w 0x17fc11d8678890f 0x19042fe843489cb 0x7433b85f70cf2 0x17fc27286ee886b))) (q (q (w 0x1d2e2d889fe8bef 0x16523afcd93084d 0x138c2a747718fe2 0x844184883e8f47) (w 0x1ee6391871f0e3a 0xd221c9c39318c5 0x15bc59847c98612 0x1f362c18ac48adf)) (q (w 0xe3c2408b3d0095 0x5d41ee47e186ae 0x26241d1895e87bb 0x2c7c38b45278a4e) (w 0x1b943368714907f 0x31f2372c6c5086a 0x34ac0ae4895923a 0x2af433986410d26)))) (q (q (q (w 0x1b9437786c5086a 0x2bec29348e38d6a 0x36d40fc87311506 0x29c04d804b05ea) (w 0x1ec5a980ab0142 0x12c20fcc2b9090e 0xbd634981f91856 0x1b1c17a88951aa1)) (q (w 0x10d432186c1073a 0x2af433986410d8a 0x290217ac6c30dca 0x12c16f80a30026) (w 0x31a429349079b6a 0x2bec59782df0096 0x1ec01789070e62 0x1b041ce82b90d8e))) (q (q (w 0x1b1421a86930c86 0x1eb2483c641125e 0x3c008812b09ca 0x241c258847d0012) (w 0x190c36384870efa 0x139636284350c82 0x7e42588aa508f9 0x1a4c47182f509ca)) (q (w 0x19cc1ce86430c82 0x1b0421a86e5157a 0xbd636186c50d8e 0x1f8c424882715d9) (w 0x1c442fb44358fea 0x29d2272c0131672 0x1f8c4248b150422 0x1acc2fb46938fea))))))) (q (q (q (q (q (q (w 0x1b96213800d082e 0x320c26486930095 0x106423984e50dca 0x1b0424384b30962) (w 0x18d436288eb0d8e 0x1be416383a28993 0x246c4248b15002a 0x139624387f50fc6)) (q (w 0x19e40fc8c690f2d 0x9ac27280130bfe 0x284053809b0096 0x132403d8b530156) (w 0x1b0c36286c70d82 0x13c20fcc63505ea 0x572264c417163e 0x13242fe86ef1802))) (q (q (w 0xbd447581fd02e6 0x7e435a86c30d8a 0x13260508e0683fb 0x1ad40fe8d8f107d) (w 0x7e617a84c903f2 0x14020fecce30e25 0x105c58f86b30bee 0x1b1447581fd0c86)) (q (w 0x4c1c18aaa8993 0x190c3628bb91596 0xdfc44a43838f9a 0x1d7c1c186b50dde) (w 0x7e46a884c90bfa 0xbd447581fd0c86 0x2aaa0fcc6c30d8a 0x379427441fd89aa)))) (q (q (q (w 0x7f60fe81f885eb 0xdfe4968c971339 0x2b4c29386e31965 0x28405384e51506) (w 0x1cac3bb8b1900f6 0x31221c1c4871716 0x10d623e8435030a 0x1d22264c0091639)) (q (w 0x132423e84350016 0x1b1439583830e72 0x19ac1ce861f1716 0xa4c58f84210b16) (w 0x13442438b510096 0x13dc36384d5099a 0x162a1c1c6c110c2 0x10d62688b290cde))) (q (q (w 0x2d440258db50705 0x218436384f7086a 0x18d42c543838d82 0x8d42ef8bc4886b) (w 0x1a8c33582b50992 0x2ac3628293163e 0x8d626884350d8e 0xa4c3c986c504d5)) (q (w 0x13441c18435046a 0x9ae1498716846b 0x9aa149cb510095 0x1b0c0fc81fd046a) (w 0x1a2c5db886883f3 0x7e436b8bd683fb 0x8d641a873083f3 0x19da135c41118c1))))) (q (q (q (q (w 0xb8c595438389aa 0x11c42b044c984c6 0x25401c80cc89cb 0x34b46208aca89e3) (w 0x3002280c8f91682 0x72446a88f902c6 0xdec45789d903aa 0xff2114c22907f6)) (q (w 0x8a459785df85da 0x1404457422992de 0x26640ae81d30382 0xf8c56545018452) (w 0x304c5828cf10126 0x140446a822902ba 0x17de57c873087c7 0x8a44cc83e31c1d))) (q (q (w 0xf8c0b18e0e87c7 0x2354114899902ba 0x39464c415d8a02 0x76446a81cd11f2) (w 0x5744ec8925110e 0x347c1da80188453 0x8a4565805d00be 0x23540e688f91bf6)) (q (w 0x2764492888703b2 0x2dcc00c422982ba 0x8a408781b502c6 0x7344cc88d511f2) (w 0x27640f181d9124a 0x4ea00cc15d110e 0x1ec277415d8056 0xf8e2fd86788453)))) (q (q (q (w 0x1142277c0ef0335 0xb5459545018066 0x1d8c39845fb84ae 0x1cd45308c3a8bfb) (w 0x408445ff8c42 0x3ac18f40018006 0x1ce41418d9c8007 0x18862b5854c8213)) (q (w 0x1242335c21f0581 0x13da349c2030d6a 0x88c25946a384c6 0x358c27b42238bc2) (w 0x18d443746b3803a 0x1ad62b98d2b1802 0x195437f845b0bed 0xecc43783b08bef))) (q (q (w 0x1b9632d8a908dc7 0x1c4e155812712bd 0xa941538bf70425 0x269c37d899a8427) (w 0x1d7e36780188e93 0xff41fd823b0efd 0x19c411c84488efb 0x1882224c6c30bc2)) (q (w 0x47c00c4621829e 0x1e4e1fe84868ce3 0x22923d6c6470369 0x29454c47f583aa) (w 0x1bc434d8866904f 0x219e1fd8486907f 0x21be39180d305e9 0x221e24382f51715)))))) (q (q (q (q (q (w 0x622fec5fd0c19 0x314c3bb4895821a 0x2da452e8b6a91ab 0x16c458648e3890e) (w 0x192c16c89fc91d7 0x247a47cc9fb1736 0x1b5c36182a119b6 0x17f441288e31632)) (q (w 0x1a6c345460d8c1a 0x36745c58a030ea2 0x1b1c17f891f11c6 0x80c63483b1067a) (w 0x6c2db48258cfa 0xc24182899d0416 0x31cc34582e901b2 0x171c34d8a2b009e))) (q (q (w 0x1d4457d8a030252 0x332438a87b50e56 0x1aec3fd8b8b0e62 0x9c41018a0111c6) (w 0x18344fb89271366 0x9fc4128985049e 0xae447c867d050e 0x6e53f845913f6)) (q (w 0x1c8c6a080d3098d 0x1b343a589f8809f 0x23ac53f420b8da2 0x27ec4a7804f0036) (w 0xec434887148037 0x1bcc4c289ff1406 0x1182138c7010df2 0x367c4128a031456)))) (q (q (q (w 0x82c17f891f13f2 0xec419e86d10d8e 0x23e415c820318d2 0x9c400d82d913fa) (w 0x27fc4fd828704fe 0xefc2ff420b907a 0x1aec38a8a030d36 0x116415589ff1402)) (q (w 0x267441e820b130a 0x6c16c82d513fa 0xa1c13f88f904e2 0x267200dc9fb0406) (w 0x358461b84811896 0x194c18489f71366 0x2e2a105c24f0b62 0xfe43a88271890e))) (q (q (w 0x9fe34c86e70d16 0x267433a86eb07f1 0x91c6b08c3713fa 0x280c105804b0e7e) (w 0xc2436382ab0e2a 0x16c432986d7123e 0x9c2105c6c313f2 0x4a41ab872b07f2)) (q (w 0xa0c39f894f0f0a 0x16c413f820b0c3e 0x247c4fc83090ca6 0x7fc36b86c70d86) (w 0x4a44a7420b8556 0x2ae438a82b10c3e 0x1a2c34c869b1406 0x30da094c7510e56))))) (q (q (q (q (w 0x23ac0944271848e 0x28041848ab1040e 0x238c3bb879f1716 0x19f44fd801b0416) (w 0xff4604899d0556 0x194c58641298036 0x31a2094c9fb0252 0x82e33e8203067a)) (q (w 0x1a6c4fe859d1405 0xbfc30f868b1a7e 0x34c4ce83b1104a 0x1d4441a820b12d6) (w 0x253c0278b8b0e62 0x261422c88e31402 0x16c4329867d0252 0x261459589fb13f2))) (q (q (w 0x82e161801b0252 0x2e442d88a2b0c11 0x2e2c39582c313f2 0x95c6ce8b9b009e) (w 0x238c10582470506 0x19f4094898508b2 0x6c4fd81ff0406 0x1be453f401b94fe)) (q (w 0x2e7200dc9fb0036 0x295c0fc404f8612 0x2c7c650875a8253 0x366a0fcc4d10a86) (w 0x15403c420b87ce 0x34623880d084af 0x263213fc4c30ccd 0x1e5c4fa84c115ee)))) (q (q (q (w 0x120a141c8470b06 0x105423587d30b7a 0x116665087168587 0xb0c20b828312fe) (w 0xa0e42385830f2e 0x160c1618459082d 0x11860e7881488b3 0x120e0e783fd12f5)) (q (w 0x1ec04582b70095 0x120c15c823304fe 0x2054229861113ea 0x5945e889e5131a) (w 0x142435b861f0c6a 0x25fc38b8719106e 0xb0c20b828308b2 0x1c94394871d146a))) (q (q (w 0x1bf442385830f2e 0x5940ce427f800e 0xb0e42384610507 0x27d416186e912f5) (w 0x1c37e88470b06 0x9fc20986bd0676 0xa0c0e488148587 0x9fc20986bd0676)) (q (w 0xb0c5b388470b06 0x1b144c0427f93ea 0x211a13fc27f0507 0x1df213fc27f1bce) (w 0xb0e1da83fb1802 0x1bec4a8433b82c6 0x8cc547445999fe 0x235a230c2630566)))))))) (q (q (q (q (q (q (q (w 0x72c0eb88fb156a 0x34b45a68dfe8907 0xfac241888918f6 0xe7413180070df6) (w 0xdcc39c44c3908e 0x98c261874907f6 0x22221b9c847073a 0x2ad464741dd83ba)) (q (w 0x1c37d81c711f6 0x24dc423839d04c6 0x1914681437386e6 0xec46858a8305c6) (w 0x211c13183730e92 0x1ce21b9c39d0522 0x130e423871d01a6 0x131e1fd83310efa))) (q (q (w 0x1c37d81c913d1 0x97c2dbcb33126e 0x17fe1ce88470762 0x2dc11d86b505ed) (w 0x23ec1e983fd0efa 0xdcc00386fb0bfe 0xa441d8825f0766 0x131c1fd839d108e)) (q (w 0x1c37d8c7b016f 0x39c07181b505ef 0x39e198831f01c7 0x186405384790e31) (w 0xf7412f863d03f6 0xcc41ce829108b2 0x7ee42380e7062a 0x1c37d809303b9)))) (q (q (q (w 0x6d20eec0b70e92 0x1bec42381dd169a 0x7ec1bb8937000e 0x24da0eec0e70696) (w 0x353405b8749038e 0x344c22c41dd83ba 0x39c0ee837906ee 0x39e1ce82910662)) (q (w 0x97c31e8bab0c2d 0x211c1ce829108b2 0x1dc17c8cf483bb 0x339430e80970952) (w 0x8c5d58a9d09ee 0xed40ff805d15ca 0x1c37d839d0522 0xc540ee80b706e6))) (q (q (w 0x7766a68847061a 0x18d44f785e51769 0x27ac4f98d9d0c3e 0x1ec12386d10d8e) (w 0x1d240ee81fb861a 0x1ca41b9804b016e 0xa441ce80070df6 0x120c44441dd908e)) (q (w 0x1bec4238ae5011a 0xbe605b8749000e 0xbe400480a71539 0x211c18a81fb03ba) (w 0x1c37d839d0522 0x1d2439483730096 0x120c1e941dd816e 0x4e449b41fb876a))))) (q (q (q (q (w 0x113c3e541c7838e 0xbda148c139027a 0x2dc3a4884703f6 0x7ba0fdc0070df6) (w 0xeb41ce82670ffa 0xeb43d7884703f6 0x71a17cc84703f6 0x7bc199802b0046)) (q (w 0xbe46a680e3063e 0x39c0ee81fb04ce 0x2dc3a4839d108e 0x39e0b3819881c7) (w 0x6d40eb816311ad 0x2fd457280931112 0x1d2400386fb19ba 0xbdc07181ad016e))) (q (q (w 0x235a071c847073a 0x24dc0d6c1d31be2 0x2dc3a482f701c6 0x2de00386fb108e) (w 0x1a52071ccdd0371 0x1bec07141c784ce 0xe740e380b7000e 0x6b43a440b7908e)) (q (w 0x6b60ea89e881c7 0x1c37d80e3108d 0x24da071c0b7126e 0xcec46b80b7035a) (w 0x1c37d884701c6 0x2dc2db8d4c816f 0xfec1ce884704be 0x1292071c3fb0986)))) (q (q (q (w 0x2dc63d41ad8116 0x2de00386fb01c6 0x1c7440988531ba5 0x73c57540e38e4a) (w 0x7f20e3c91b0f8e 0x1bc445e41dd8b62 0xf6c27441fb9182 0xcb46cb89fc83fb)) (q (w 0xbe630d894e85ef 0x22ca186c2630c2d 0x1c0c4f4432d972e 0x33e439e89848697) (w 0x370c6aa43738c62 0x82c012437793a6 0x10b400c40258346 0x320c03183d106f3))) (q (q (w 0x2b240dc80e10066 0x366c58080ab067a 0xf4e19e8126875b 0xf6e5768031127d) (w 0x2bb21eec2ab08ea 0x2b240dc80650062 0xfea227c0ab0556 0x119c56481851b8e)) (q (w 0xadc0338b9f08e2 0x2ac58882d5089e 0x113e1ec84e905c2 0x11660558b0f1591) (w 0x113e0558b49089d 0x26242f28a371321 0x12dc33485e30bc2 0x184c41a803317fa)))))) (q (q (q (q (q (w 0x153415b87ef0372 0x15dc4c18aed07ba 0x2b240a2855500ca 0x2634227856308b2) (w 0x1c8c15c82e31622 0xf64274872d0e52 0xf7615584530156 0x19c15a82ab07b5)) (q (w 0x116405583dd0566 0x37b46cd83ad07a6 0x49c4a143ad867a 0xaac19e83e5075a) (w 0x315410d81b8875b 0x250c4a0817502e2 0x252a1e9cd9b0556 0xf4c0da89410242))) (q (q (w 0xf4e1d68d9b1292 0x1c4c0fe872301a5 0x1c4a1e9c3ad07a6 0x9945bb43ad875a) (w 0x2ac0908c65052a 0xb841658ac8852b 0x18c5bb8aba8597 0x4740908c651592)) (q (w 0x366c05581b90156 0x270a08ec3ad07a6 0x4761d6811d0da6 0x35fc08e81a310dd) (w 0x12ca08ec11d0346 0x14ca090c4b5090a 0x1cec50e43ad8d56 0xf4e06986d313c2)))) (q (q (q (w 0xf6e3638b6901a5 0xf76445873d112d 0x1bb45b78d9505f9 0xf4c1ed80d31b86) (w 0x77c416893e87a7 0xf6e00488811556 0x26844d3870903b9 0xc7a0eec4871346)) (q (w 0x13ac5ad444f9752 0x154429044798826 0x34e38e80d28907 0x34c60a8aff0dc1) (w 0x1c37c8797073a 0x5bc64886e081a7 0x1be43cb839d02f2 0x35c446f4485800e))) (q (q (w 0x1be41ce82bd0b06 0x3ac22744a9800e 0x1214254855d0766 0x34c3cb82bd073a) (w 0x12163be8c68889f 0x34c15e871708ca 0x1c37c844f1346 0x70c37044a98f2e)) (q (w 0x237c4fd879702f2 0xe7415e84a90b06 0xfea15ec0070df2 0x113c4d182bd1802) (w 0xaf600386f90f2e 0x12121cec5430cf1 0x34c22789a3057a 0x34e00386f90f2e))))) (q (q (q (q (w 0x6215ec8c31589 0x1216069844f8d96 0xf321f0c3e105e9 0xddc24343cd82ea) (w 0x12a62bf863286ef 0x1b92251c65d0945 0x1c0c31044c387ca 0x6b632e81ac898f)) (q (w 0xcfa2a8c64d16f9 0x2dd422e433f8e0a 0xe2637f838888bb 0x1e2a2bfc4e9148d) (w 0x121c08845b78cb6 0x17fe32987908223 0x2d7a094cdc30251 0x1cec05d460d8e6a))) (q (q (w 0x7f60fe84d68177 0x107a26bc6510f1d 0x104c26d46118226 0x77627481dc89b7) (w 0xa0230dc7411641 0x319c1a6428183fe 0x8ae37b822a869b 0xaca310c2ab0fc1)) (q (w 0x1bc4602463184c6 0xe2632a83888c7b 0x15fa1b8c73b06e1 0xf942db457f890e) (w 0x1a46399883e8b6f 0x2ea306c64b0c19 0x19440fe40bb8ca2 0x136e20a84da83fb)))) (q (q (q (w 0x186a0eec9e703b9 0xb5c140461b8c9e 0x42610181088503 0x32101c6d70699) (w 0x12a1a6c38106f6 0x1bfc42446958116 0x25f2355c171169a 0x23ba35ac9b90e02)) (q (w 0x2a2c56746bb8f4a 0x1b1e374877c8d87 0xa9a366c38d1689 0x2362368c60b103e) (w 0x1a1c1c446d7829e 0x1a8419646e18a9e 0x1b9635088fc865b 0x1b9e17a83d31afd))) (q (q (w 0xe1a375cba910b9 0x15c0d046ed8486 0x299a0c0c1870302 0x1c406746f386ca) (w 0x1c2602e81868dff 0x2b12306c5690c19 0x292436f4733833e 0x1cd64348a5514ce)) (q (w 0x288235dc6bb1211 0x1cee4b989a506c2 0xbd617a83d315bd 0x1d2625081251b2d) (w 0x331a3a5c10d16fd 0x378447e478b94b2 0x241404589ce8f1f 0x1e5e38b8a288f23))))))) (q (q (q (q (w 0x1ab635686b11451 0x3b21d7c3af1211 0x87c61346b1821a 0x6060c0819c8f4b) (w 0x29ea3d7c6cb016d 0x94414f47b58dd2 0x2f22128c5250a52 0x6ec4b0839301fe)) (q (w 0x266214fc4e9155e 0x11645a5891b023e 0x18723e5c0ab0372 0x18c61083d10bba) (w 0x1f2c019891b00ca 0x6e40db8459052a 0x195c1b342958156 0x196c40e89a086cf))) (q (q (w 0x25ec3b68487009e 0x26aa2eec4e90096 0x1d6e2b185690eb6 0x1f2e4d2864d1341) (w 0x206a3f0c6c50031 0x1bf44d3427f84fe 0x21042d647ef92f6 0x26942608996902b)) (q (w 0x20b662d8aaa904b 0x1f7a141c6c10505 0x1b06211854316f6 0x39a416c82d14f5) (w 0x14c4d440e781de 0x14e24389a51342 0x20de36586bd0e29 0x12821d0c3a10b29)))) (q (q (q (w 0xcdc09d483d88b6 0x95c066483f8282 0xf8e17783e284af 0x173a420c3d30715) (w 0x15a42a340218042 0x9bc41585e509ce 0x2cc43e1802101b2 0x1d443d3847f0d16)) (q (w 0x31cc5c588690e56 0x194c08e86f90b62 0xce438b40218e7a 0x28040f1889684df) (w 0x139e26f854888ff 0x22a22a3c1e119d1 0x1be644d88b303b6 0x151e37c85471a91))) (q (q (w 0x26723e1c24f0985 0x1b4c1c9482b8982 0x305448e484786e2 0x26a427488470fde) (w 0x2af44d248479342 0x135414a8aaa90a7 0x196c02580a90966 0x10bc36789a109d2)) (q (w 0x137c3ad854890df 0x12e429085090fe2 0x296420b8453134e 0x12d4365899b016e) (w 0x121c2138af30242 0x109e437842f09d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252017190694215691),(1,1089987120515678387),(3,1982578),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(12,214),(13,15704891488),(14,1139543212648169648),(16,1349352994639176927791589180406596667288649794),(18,316949526353087007803786313742),(31,7969898747490334834823),(37,11677450286),(38,225993278109537287556041821817481411195216556070158342),(39,316949526537802161915496316954),(40,16616688722534411402086030355577626634),(41,7464540824947335808532202278879280),(55,779209057533853835),(88,927837191354318991),(89,963870386419859607),(91,16242131067),(92,1892466),(93,302093943761104205012525252655),(94,114910240563337),(95,547222695745580433061920735368),(97,113811668475958),(100,5350195369497797992497),(104,1058470171944542347),(105,16242262139),(106,132505379938449),(107,8486484144393913065499),(109,164713282278461703394526902259402869497866),(113,1069617372876151744336341958694),(114,716158662683549838),(115,842259452249923724),(125,131956832059503),(126,121508115734677),(128,10671538191),(132,76473708765659781815255213),(136,105565398286433),(140,7637776301465502171283),(142,639039),(144,113813212414094),(146,12322934001327489499150),(147,12550848575),(148,9335174030111171772494),(153,517514552801962505459857457288),(169,122407096840658888262115334),(173,129758144053323),(174,7969682571958972121223),(191,837756402579759239),(192,66498963696977144620155026),(193,71032730817082911062605962),(201,66801084538970903822934152),(213,7969817698090674757768),(214,12322780866295170981919),(216,122406174417886809864421391),(223,10604478608),(226,12214329375),(227,864777999672754310),(238,73148646198845036336513074),(242,1819518574713471015),(244,2028404386284037923462673126735878),(246,91819019944070),(247,94018043199622),(248,74962256289190918019350625),(249,124804368777350),(250,1058460275534078091),(251,14905419600110310195234),(252,9335137998014544224463),(253,1135040157205880856),(254,747778050492341194612722188326),(257,41875590804629670293873440781855342648),(258,194621209362531),(261,10603716663),(265,50183225198597609352348236050682134542),(266,102816485163155),(267,792729753027223687),(269,932332543839166510),(270,12416393279),(272,120410080764051),(273,574474002033364376239985836209),(274,1035927981531660455),(275,1035927981128999046),(276,653098920910135311),(277,170161290326090140832086530934941390692386),(278,129205166907531),(279,7674777866107433869448),(280,12953395353),(282,1661898639432073278),(283,109962371203209),(284,128104850071694),(287,968361341395034254),(293,2170465435547780508135207559380998),(296,34712057847899794159139143816845982177566975655970),(297,247605539200129040543652315146),(298,10994736881380184383498),(299,515044718053547159299254493320),(308,837765199746654346),(309,8707921672962785788105),(310,130305752514731),(311,139102986379445),(312,6309349483639590051890),(317,131957100691567),(319,133053390495867),(320,6457139632106493821062),(321,16711630971),(326,138554170359931),(328,8154379716068944035988),(329,105565331505198),(330,8670902065331216572480),(332,1040445325188653191),(333,117570471175457090184601610),(334,4722848401019082522671),(335,421991345411026508907322869889909398175791),(341,516155),(342,1080969474289303649),(350,9335038905077034369178),(352,932341341542989959),(353,12953542810),(357,7637821337461775802507),(358,123616834470152191827386402),(359,38690127728651067040546842),(360,1080969473349263407),(361,1427417852168333696718894947099518822244433951),(378,12483543103),(379,131955220938833),(380,95667981844526),(381,120407194738827),(382,1116991675178483841),(390,1062978719843836079),(392,133603213615274),(393,119309226336310),(395,12886147216),(396,133603213394067),(397,131957100494959),(398,1089973376620331187),(399,1089971177462849682),(401,990878240020242571),(406,86871888822303),(407,127243722429311588778786836),(413,106115422740637),(415,8929187982269022707835),(416,126457662529583),(421,119855022604347),(422,869296444452053127),(423,8671005660219421343883),(424,1135024761962668147),(425,767570884840141880066515976207),(426,7084337941660231131233),(435,38690127715139717798682650),(436,1085496716705276043),(437,815237854552858764),(438,126457662529632),(439,16913399937),(440,36876702119275416187813944),(441,9150639005139001679915),(442,1135039055748030576),(443,132504976629838),(444,127007486197902),(446,37783212003031553757659196),(447,12886179984),(449,1085497266461343889),(452,13355924648408021327914),(453,1116998822675251352),(454,1116994424628682904),(457,1116998272919207993),(458,1116998270905163831),(460,8855473063568490938479),(461,98967590625448),(462,1085495067773886640),(464,2596450519886407504067598498643994),(465,38690127697123120131727374),(466,11585104750433446281258),(467,11585104750433446281242),(468,9335119959969285799983),(469,11585104749883086422042),(470,9335174031211019190449),(471,1116979579208007777),(475,118209916428351),(476,9335119941277587988510),(477,1139541009530478688),(486,842260551895662620),(487,15938563403666657337406),(488,8486322025257252274310),(489,1581239),(491,16107626608),(493,62568995539019269965357120),(494,136349106577424),(495,130302598029450),(496,16174530623),(497,1085494517749522601),(500,139104395952301),(502,20771662187727508543204173651168993342),(503,131955220668463),(506,130305953980587),(512,132504104665233),(517,6774859662704140318274837117788174),(518,968387183005720710),(519,14499591248083033849922),(527,65289927305010855409795206),(528,139103053611165),(531,328071252145391490677917680285861555216448),(534,1040449725315760270),(538,1139543212648177864),(542,11437526291494759424041),(544,7416487435122425118868),(548,571996610170284746407102693518),(549,53198934853679317580349574),(550,139104530170037),(551,243),(554,57491443542417847953778846112267059206),(555,121510599155912),(556,113811198828691),(558,990912328639283339),(559,113810125037703),(560,1058448728514699406),(561,139104530301109),(562,16443252917),(572,1139531116678127770),(573,7600923328665922953231),(575,136349106503745),(576,163354646046384696539016463816118745096239),(577,66801232180508277322858646),(578,1917051),(579,1572993),(580,614091105900292572028834799814),(584,1139544862251368620),(586,102816418201768),(587,4787193425973211725244648909938828),(591,12322920481182758551622),(592,12322920481182758551566),(593,12322785372643577421855),(594,12322920480632667160590),(595,8560226104488653357120),(596,139104395944141),(604,15790989451076980924478),(606,12987052816778924777545),(609,11142297321521979711530),(610,37783101309046415067316241),(611,12765583798203610259485),(612,1085496715766096047),(619,2596428235151315378489095767769102),(620,9298140881440928964701),(621,131955691233486),(622,8855432564711244300430),(626,1058466323049865370),(627,12766097225604768948298),(628,12885426239),(631,8117274542246364078220),(632,7674638264415126954119),(635,1139543212648317098),(636,7084391984856363483233),(639,7932964730244871307328),(640,70125667467947568205463687),(647,990887036314665105),(659,50183103494236468530076297548616032270),(663,995414828620832910),(665,1139544862251368625),(668,136903761952921),(669,14832836817),(671,120960977551507),(673,132505379938511),(674,9298217479472999424154),(675,12886179992),(676,12765696388745191374922),(677,7505115550093248009750285254524978),(678,12765696388745191309338),(679,12765696388194831515674),(680,13208413754460270542886),(684,6288141257870824840332470433357874),(695,960671697062449730511476113437),(697,139104060121269),(698,117570471193471488694116358),(699,128657693171867),(700,4103505916690493054526937070523963172245274690),(703,73148646198845033249505318),(709,139104060317896),(710,138553297944732),(711,106115422691473),(712,7084391984306607669345),(713,1837511533753065478),(714,12765628834750780792858),(715,76472638732917312979525774),(716,105565599760442),(717,247607957310063223079140941863),(718,1139547061408899245),(719,129205167038618),(720,1117027414004408500),(721,8043618165941666365563),(724,810742502202146832),(726,12987084341976316444752),(729,194620672491619),(730,134702188298408),(731,38690127697123120064577550),(732,1094503917571096746),(733,614092012594657280801826586802),(734,1859799),(735,16242262243),(736,981886983952621703),(739,11142315338119512449038),(742,7674750854955567030412),(747,1040428282691068039),(748,6899902026121131114550),(749,8670987648019868237962),(750,4422040718792620335413114802880538),(751,12953395345),(756,8080633257327412322444),(759,2535600816102142132265419658395682),(760,76470351061902905220145289),(761,1139540462795382987),(762,128655343706227),(763,38689611206323248063561770),(765,106115422871725),(766,316949526353321231821270663210),(767,108203104088588605979025455),(769,105563720745057),(774,309521886338996905603500826686),(775,100066161860662),(776,534855084482648927517646463110),(781,2535603294400219907207766529925182),(784,2609439025261979986891490857306985982417395767),(789,1058470171944280203),(790,1085497266998477000),(791,11437850583653882978342),(792,1058448728581857422),(793,139104395952333),(796,1085463728873414798),(797,139103993299149),(798,13651153631026661179442),(799,932341339932188702),(802,9335133471323024957615),(803,6715331001493094449206),(804,9298240006267967209642),(821,1040445325121503367),(824,10671546503),(831,886402246914341514360197537830),(834,7708172398800220013494626989596701),(838,7969817691493336531089),(840,37783396492997436956704830),(841,1139547611030438069),(842,783669770032766991),(843,842259452384034912),(848,86871888822369),(849,9335137998015013806255),(850,995412625906122888),(851,38689869474234035106930714),(852,981890282352812122),(853,70729060245896936257798267),(854,1103515511516266616),(856,64987511238522682488291475),(857,50183488887268429741056757662061289510),(858,128655343706179),(860,62265546463902608049389646),(861,9150449851754554531870),(864,8892299034010014261387),(865,968390482009923719),(867,12953411737),(870,74960522101592658541912216),(872,20272958268203758727243894502803685390),(874,990894732896010387),(875,702614324535320603),(876,63145469517485875874361892038716915792),(880,492786358887075322903132288339150427734042),(881,1053945129088696492),(882,86871888822302),(883,1294399),(884,12953493657),(885,1139531664017686696),(886,9150634504838647824564),(889,2596450523211285630464298385334297),(892,105563586494488),(895,7674638263315883761800),(900,8043618172539877081231),(903,810742502202245148),(905,12214329398),(912,8486322025257252348046),(915,1094495120404332698),(917,3416427),(919,136902151102633),(920,1909596618937450558),(921,990897481742237836),(922,313085035495633822999175455158566325305400),(924,1089973926577488042),(925,9150666030035837517881),(927,8486322025807343861928),(929,13208413754460270772294),(930,716158662482206859),(931,14351864145614343323654),(932,827006211235515437499797815310),(933,7932928700348475007112),(934,8892375592454631850127),(935,14315123789751604543522),(936,3416435),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,911200037070355696843114283038),(942,7969952807728763314326),(943,231),(944,3547451),(945,3481963),(946,152463948567078497995445275019153089290274),(947,1080962878159519856),(948,936828446481719311),(949,3318039),(950,981890284366291008),(951,1116998272918749241),(952,15827788350986566361114),(953,8043645193034236928064),(954,864793391291850816),(955,1945625415956414526),(956,3187043),(957,927843786075037774),(958,12953485483),(959,98967926169768),(960,3186987),(962,284758853980834193189330411567),(965,7933018772341022417032),(967,927828391099752463),(968,8855364983772758269967),(969,1441921),(970,16980344941),(971,1117026862771437688),(972,9335038907826820432014),(973,1053939631262097546),(974,968361341193633816),(975,3547447),(976,8633945489401927565418),(977,104576584920183398635618323),(978,70730683680983608022089863),(979,3449191),(980,1053944577990287390),(981,86871888756833),(982,6715331001492758904886),(983,14631493755),(985,80273610948675),(986,106115020079248),(987,132506721296433),(988,21436154476303134535663187721095340074),(989,316949526353118546747019640854),(990,6715331000391569465398),(991,8855148803289835233310),(992,837748702038147103),(993,91277847448039477437923375),(994,15052993570294320398402),(995,711649014735487006),(996,93695994050526330417889302),(997,1080990367291924544),(998,1139532216458018974),(999,936862535503962271),(1000,1058466873409265803),(1001,1139539913509396685),(1002,136355885252787),(1003,837755302262349882),(1005,3481935),(1006,3514703),(1007,1085485721589465289),(1008,249),(1009,1035908187906162790),(1010,105565599809594),(1013,8855491099955487432747),(1014,3416411),(1015,1089976675423182912),(1016,3514715),(1017,1058466873409495179),(1018,819738701575143453),(1020,69518621698681124309262435),(1021,1860057022566613051),(1022,87421510344839),(1023,113810125070475),(1024,1080944184179867760),(1025,702641815480746012),(1027,7600896314764337471503),(1028,129207784136843),(1030,7084265876919165763648),(1031,8633913992245169840270),(1034,7140002449738292699976076913999951),(1035,108203325463027739284398121),(1036,98967590600800),(1037,138554706968699),(1038,15503720512),(1039,2973999),(1040,287236849716500806075570118703),(1041,1094495670428688586),(1042,8855365002463449587776),(1043,118209245339783),(1044,121510733349021),(1045,864753256298569792),(1046,96218610122896),(1047,74959267587867864047075448),(1050,3481969),(1051,9335169523761423220916),(1052,118208104022046),(1053,684627416971264024),(1054,100949364703452945466384398),(1055,972877035583225992),(1056,136352395329688),(1059,337600321797939941024761183424056044224576),(1060,1053922586415644778),(1062,129205167055002),(1063,120409073901718),(1064,34156139369260888311283782),(1065,76473229105289414434488384),(1066,114363101438023),(1067,106115422847129),(1069,37783396492997435882717244),(1070,98968060395688),(1071,106114684625049),(1072,16242229475),(1073,36876406899306595483246654),(1074,986406528444784793),(1075,1507457),(1076,1891582220427968574),(1077,2454431560583041301546289728946210),(1078,1927611017446932542),(1080,10201727041),(1081,85772108693601),(1084,864774697848930335),(1085,9150287705671201398812),(1091,1873603008706592878),(1098,10268893331),(1104,74962256122557184735379600),(1121,1139531116342124698),(1123,4612194984014522073136),(1124,1035933478015516769),(1130,316949526353118546196928184342),(1147,113262583857230),(1158,132505110683753),(1161,986406526565638286),(1163,9150670557827942711496),(1165,864771402066083904),(1166,105563720712289),(1168,86871619936321),(1169,134704738697353),(1172,981886983549706264),(1173,7084261373319203307617),(1177,1080983769819603056),(1182,124806650757288),(1183,113810125013127),(1186,12953444497),(1190,981886985562972214),(1192,981883686357368922),(1193,117269494144196338226946082),(1194,122105197422654854925770786),(1195,7969961830873688096915),(1197,1058459725644292241),(1198,106114214731921),(1207,12953428113),(1225,9298212957725321977899),(1250,120409073991839),(1252,120956816351372),(1254,1135013219238289532),(1259,6641625096038661234719),(1261,85772108308511),(1262,128658297176175),(1263,626470505813202230350223360140),(1266,8929061900173704495227),(1267,1053968769527701568),(1270,9335137998015349399721),(1274,133053390217312),(1302,837753101829955608),(1303,12322934001327489499206),(1304,1080966173405634672),(1305,1612349146718330915),(1307,16711688373),(1308,131956831797359),(1309,3383655),(1310,114363102224523),(1311,131951999451201),(1313,2548015),(1314,1117019159009239136),(1317,837756402310848570),(1318,136350046027841),(1319,626472622208528154501192302766),(1320,1058459725644046478),(1321,1049465169229701254),(1322,3449209),(1323,1139543212648243404),(1324,119311441690777),(1325,3383599),(1328,1860057023036375102),(1329,136902151053457),(1330,38690127728651067040612378),(1331,316949526759190140437536423992),(1333,118208171548814),(1334,129207783759915),(1335,8855148803293056737310),(1336,1035907085978312769),(1337,3481959),(1338,38689869460746876463071270),(1339,36876702132791713634910270),(1340,1085487920612253835),(1341,10604445840),(1342,128655746596970),(1344,119311240405195),(1345,12550750355),(1346,5829855740962542395422),(1347,927827295346630734),(1348,128652524994625),(1349,116562259992721),(1350,1085484072322023622),(1351,1058448728514674830),(1353,12550619179),(1354,3023151),(1355,8855419025868775497821),(1356,118208171458695),(1357,16309026880),(1359,133055739748507),(1360,102266795728959),(1361,1080949682677350497),(1363,109416530981314513498554442),(1364,13577348635934797389872),(1365,12886196368),(1366,102264783110202),(1368,11437526296992653131814),(1369,869296444452053046),(1371,2040035),(1374,1139543212648366288),(1375,1139543212648317130),(1376,1581113),(1377,118208171557017),(1378,12886196380),(1379,87421510426678),(1380,113811198828698),(1382,1035911486843437153),(1383,968388282986668167),(1384,71032730812578761746538634),(1386,37783396492997435614281784),(1387,3514721),(1388,132504104665257),(1389,198094285300995605387404460046),(1390,3449143),(1392,111611101716619),(1393,1058442681200550027),(1394,981864992377716826),(1395,1058442130840731787),(1396,1134987379708313724),(1397,80273610948704),(1398,837749804301860922),(1399,6862904954082770862138),(1400,70729798237268071574225031),(1401,1058466322848465038),(1402,139102986444973),(1403,139104396075228),(1405,3481903),(1406,48060188423039454460649489),(1408,932356186829086879),(1409,11437499272096421175318),(1410,87421510361227),(1411,129207784038539),(1412,91279175645139630714904618),(1413,7637740263871517638790),(1416,869293696008708238),(1418,819735405792378934),(1419,316949526759163115541237317688),(1420,3547439),(1421,12953444525),(1423,139103053766856),(1425,932341340804694166),(1426,113810125045899),(1427,106114952462382),(1428,932341891634380959),(1430,7121253952754394734622),(1433,869297544836251801),(1434,1135006073687965820),(1435,58337017233056073467568159),(1437,96217939001483),(1439,87421510426771),(1441,118210050646163),(1443,986391133402873998),(1446,842260551895662682),(1447,1058448728581857446),(1450,1139542662825058485),(1451,8855504605810728960144),(1452,132504104665263),(1454,983142),(1456,5866749241205663326232),(1457,120410952949907),(1458,3383631),(1460,16913465473),(1461,16644964481),(1462,136351656714294),(1463,16174817453),(1464,12549775403),(1468,927847088032440384),(1472,927821796849270862),(1473,120410617782426),(1474,133056142303399),(1475,8633787858466026315806),(1476,837765199746654367),(1477,1873567821918486590),(1478,316949526353253673979106279450),(1479,136354877939814),(1481,100615985438855),(1482,1049465170840576134),(1484,131957100232815),(1487,1053944579265749130),(1488,12214648886),(1489,38689574245281106435366974),(1490,5866771760855215292512),(1491,9150639008432972570679),(1494,1040445877024571527),(1495,8458307069008357396453437489954858),(1496,972895730300797011),(1497,981886983818403975),(1499,3449203),(1501,4868288383326301803082031292940350),(1502,8634062630277010899082),(1503,108203104102101054196080678),(1504,990898032504709268),(1505,981886983012835344),(1507,792727552393306248),(1509,6457072074813548388382),(1510,8080642281020750913695),(1511,120407194837134),(1512,1139531116342493384),(1513,981890281547505754),(1514,66196621656182437952249999),(1515,13825409102),(1516,134702725243050),(1517,986406529451647123),(1519,7933045819780329840787),(1520,108202919603130169624551471),(1521,2039922),(1522,111830139837875022511693879),(1523,747749033136291575730863915022),(1524,10604478616),(1525,968387732895285383),(1526,990912328974688403),(1527,54407528654423566593441931),(1528,65289669010057027776749704),(1529,87421711728779),(1533,64987548258139110620332170),(1535,12765709902292852490266),(1536,102816753819802),(1537,972895731106103367),(1539,986375739971518560),(1541,864770299802419225),(1542,114363102093451),(1543,936862535235395729),(1544,113810125013137),(1547,125732343802866668509904910),(1548,120409074057373),(1549,118208171483271),(1550,118208171556999),(1551,990912328639144083),(1553,13577312604388730871887),(1554,1103514961828012178),(1556,1581105),(1558,61057026490673648194666635),(1559,100066161770513),(1560,113262583840846),(1562,8855279415932480438384),(1563,4612181450124486393898),(1564,120407194837142),(1566,69520134529876093897367686),(1567,819754099772031030),(1569,810742502202261534),(1570,1058466322915647623),(1571,113648362159196328380137560),(1574,128106058088617),(1575,16174817425),(1576,1085496717980852429),(1579,76473450479738995181469900),(1581,106114617516185),(1582,8929066406522781909138),(1583,1139544312226996437),(1584,8707921672962785788108),(1588,1089973926376145066),(1589,7932816107058786025568),(1590,98416425255046),(1591,7464508634271310528418447090122827),(1592,1080949679992610841),(1593,316949526574718196101484789822),(1594,986403230916870298),(1596,113262583742542),(1597,119859653623898),(1599,138551351296124),(1600,128655746646122),(1601,788210208669253766),(1602,10671472663),(1603,16174817449),(1604,16980344949),(1605,1053944573828915243),(1606,122406174359336165880971270),(1609,132506990485703),(1610,132506990485680),(1613,1053929184693141569),(1614,1085496717980950733),(1615,7969822188495894134931),(1617,1035941176878686272),(1618,121510666248348),(1619,64383048328715367900954771),(1620,30226244894692669781499910),(1621,138553297944777),(1622,1058460275534569670),(1623,139104597450987),(1624,136352328040568),(1626,5387097863744826122265),(1627,12886196376),(1628,5756041752418271895617),(1629,986402131404865678),(1630,128656685785184),(1631,69518621698681120282239015),(1632,1058470171944542378),(1633,1085463728604979342),(1635,7969961800084342595720),(1636,316949526353118542348436193318),(1637,11437499272096421175334),(1638,96768768532615),(1639,13060772240176380764199),(1640,2974055),(1641,1139543212648112304),(1642,1139531115805253786),(1643,475421871420022898149662179425),(1644,118208171548687),(1647,1040445877024710791),(1648,810742502201221149),(1650,129207784546474),(1651,927828394320977935),(1653,8892199938323725557814),(1654,1035927976296177703),(1655,932325396946477086),(1657,8855274911783164182555),(1658,7674710322558048206879),(1659,12483674158),(1661,7600923336362504347663),(1664,13872496542763753201720),(1666,810744701695393960),(1667,837768498281513018),(1668,1139543212648366256),(1669,129205167063215),(1670,96217938993287),(1671,5756041755717075517537),(1672,716156463526002742),(1673,1139547061408850093),(1674,136354072633434),(1675,990912328102027403),(1676,111225898279992691584794671),(1677,842266598605668486),(1678,864790096045736000),(1680,7084337941660231131200),(1681,7084391984856363483200),(1682,1058470170803527855),(1683,7121231428158852571164),(1684,1139539913509134509),(1685,102816753819818),(1686,87421443252359),(1687,716157561896435770),(1688,1058466322848104590),(1689,106114617426072),(1690,91819892392071),(1691,118208171581587),(1692,990906830745215124),(1693,788217355763310608),(1694,53199082445646305766228104),(1697,9298248963432396005392),(1698,132504104452248),(1699,8892141388778314014750),(1701,7969898747490334834833),(1703,316947410622384374288650584078),(1704,16711401502),(1705,968376734893449369),(1707,131954281529456),(1708,126456723390566),(1709,16174817455),(1710,990912328639144093),(1711,138548935098399),(1714,1058466322915647630),(1715,10200989720),(1716,8855473083357954695207),(1717,105565599793210),(1718,106115221545133),(1721,106115221528721),(1722,8892199937224012447774),(1723,896308694488260742),(1724,7121262966551994310710),(1725,7969822201690302128264),(1726,990912328102273181),(1728,100615985537171),(1730,131951865233473),(1731,9298276032309361516649),(1732,87421711663243),(1733,96217939026059),(1734,8707921672960638042284),(1736,96217938968721),(1744,9298240006267967250602),(1745,8597218666330316988586),(1747,100065759191064),(1749,810742502202212376),(1750,1053941280395296874),(1752,927840490828922958),(1753,8486430115490425069607),(1754,128658296397871),(1756,8486484121854260568154),(1758,4908922549542187436908397598212143),(1760,136905372475561),(1761,139104932995265),(1762,6641602578040793202785),(1764,69518842685763405895426071),(1766,1035926881885814886),(1767,1053928084376207457),(1770,833264898989719648),(1775,968367938397724810),(1781,109412398870107956040917039),(1783,9335137998013805895825),(1784,12550660253),(1787,222109000056931),(1788,932347937874485393),(1789,87421711753363),(1794,87421711687819),(1798,1085496716705767594),(1801,960671695881713977011655163933),(1802,932341340804661275),(1807,797232252337733780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c04b80a71555 0x18dc266862c884f 0x90c09f45098822 0xaa433c8601048a) (w 0x26ac37885b70096 0x12b425586150c6a 0x16f43658521134e 0x13b407889610d8a)) (q (w 0x377c21381ef0da6 0x13a4243824700be 0x142420b89a100f6 0x9162de861c827f) (w 0x18425689571235 0x142420b8427048a 0x2aaa09fc997027e 0x44c08a891b06d2))) (q (q (w 0x4fe4cb813f021a 0x109e08681151235 0x54c0ac878304a9 0xe8c012827302ae) (w 0x214a0a9c65b0b6e 0x6d2255c5e30bca 0x1240ab88f309fe 0x5bc5624157828a)) (q (w 0x266c4bd83b502f2 0x18744d1845b049e 0x2a6c2e4886108a6 0x265c24385b7048e) (w 0x178c2f284a68a13 0x18b6412899c894f 0x1a6c36e85a51339 0x18b427b89ab0d22)))) (q (q (q (w 0x17fc4d186170c3e 0x142425084b7094e 0x21844cc86c51352 0x2a6c12382b9134e) (w 0x1f6c4cb85b70746 0x2984425873114e6 0x121c274828b16f2 0x265c24d85098b92)) (q (w 0x44404b83da8937 0x91c03d85b712c2 0x2674243861d096a 0x1b6c1a341119342) (w 0x10ec6548021003e 0x25844d382110bfe 0x1b1436986cb1352 0x26544cf89a31332))) (q (q (w 0x1e7c3988a730932 0x16b42b385650eee 0x121c274886d15ae 0x864d0899d096e) (w 0x150c52780f50da9 0x15e400b89a51236 0x12644ca899f1952 0x18144d58563096e)) (q (w 0x29643ae40f59352 0x2c5c1ab8393084e 0x3d421b85eb082e 0x26a4088846708ea) (w 0x1b1436985bd0d96 0xa2c4d080211332 0x15942b48731106a 0x16b42a087730ace))))) (q (q (q (q (w 0x13a44368ad7133a 0x207420c84b7090e 0x2dc36789a10cb6 0x3232010c5410d96) (w 0x153c0fb801f02ae 0x1a0434f83630692 0x174436e8b170d06 0xe8c13982b9094e)) (q (w 0x12cc229807b0b6e 0x26544cf8021095e 0x1b144d484191232 0x1b4c4b08211134e) (w 0x21b43f8873114e6 0x1ddc3cf8a611096 0x121c36789a10cb6 0x150436580b709d2))) (q (q (w 0x865358392803f 0x121c15c84a7162e 0x196c36289a909d2 0x1ec36986cf1342) (w 0x14c35989aa81eb 0x17fc24d869b1346 0x26a42de85d30dba 0x84436589a70d8a)) (q (w 0x1cc45398afb106a 0x13a432d8a611096 0x142467d80f5090e 0x1b4c4b086cf1342) (w 0x1c2c06c804c80a7 0x26ac34d86890d16 0x172c30389a30d66 0x24644ca899f093a)))) (q (q (q (w 0x2164398876315f6 0x13a45c5875114c2 0x17b404484870cb6 0x2b5206cc5e5134a) (w 0x15fc35989ab0042 0x347430f832101b2 0x269417582f10ce6 0x14c2f185e5094e)) (q (w 0x1ec67d847b01ea 0x121c398850915f6 0x1b144d485bd09d2 0x84432d86cb134e) (w 0x1b4c4b086cf1342 0x29546234021932e 0x14e35986350f12 0x29543d3867f0db9))) (q (q (w 0x7f45368c2281b3 0x219406c87891066 0x12ac02989a5108e 0x1bc43f7899d1356) (w 0x121c01080d3016e 0x1b144d485bd09d2 0x84432d86cb134e 0x1b4c4b086cf1342)) (q (w 0x13fc5a34021932e 0xa9c0fe807b00a7 0x187c30b824704ce 0x16f427484870cc6) (w 0x1b3c4d082110cb6 0x2dc06986d312c2 0x33ea07ac6cb0fde 0xa9c029c07b00a6)))))) (q (q (q (q (q (w 0x269427b824704ce 0x3643c4883301ea 0x26a42de84e9090e 0x2684108865b0d8a) (w 0x12dc36989610d9e 0x1fbc05b80d30042 0x1b2c4d386f11356 0x114c0298ada81b3)) (q (w 0x91c13386150572 0x269427b86351a12 0x26ac06c85e30bca 0x34c05b86f10fde) (w 0x1b144d485bd09d2 0x1b2c4d386cf1342 0x8601084b7132e 0x1b145358179053d))) (q (q (w 0xd22029c6cf1342 0x15ba06cc309190a 0x115446787470ada 0xd0c0a281630616) (w 0x14c1ca829f1336 0x22406c897b14d6 0x142403d808519f6 0x24644ca899f132e)) (q (w 0x84436589a70d8a 0x21b43f886d312c2 0x268432d87770f3e 0x14e27484870d9e) (w 0x266c06981791a61 0x13a424383cf0eee 0x44c14f4085934e 0x1b3c4d086c50376)))) (q (q (q (w 0x15343b9899c8113 0x12e425a87f108a6 0x58c4cd80b7085e 0x2240a281791a46) (w 0x13a424380850f3e 0x268432d86cb134e 0x2d0c40640858d9e 0x16da042c499010a)) (q (w 0x268424380899526 0x1ec36989610d9e 0x15143e6855e81eb 0x1b2c07a80d308e2) (w 0x3d405b808881eb 0x1b3c4d086cb090e 0x3d603d86d312c2 0x332c21e80db0691))) (q (q (w 0xe8c3cf8273049a 0x1fbc18487770b6e 0x267c274848712f6 0x196c4d38919132a) (w 0x5041c940db8422 0x2692088c52306ae 0x38c2f284ab01aa 0x91c1538b190222)) (q (w 0x11e40158023076a 0x8458389ab016a 0x2c406980b70de2 0x16f427480f50a12) (w 0x84432d828b134e 0x2584479807b01b6 0x26a436789a10da6 0x198a058c6cb0d8a))))) (q (q (q (q (w 0x179441581fd152a 0x18744d2861f048e 0x154c2ab8af70e32 0xac4d585230a42) (w 0x2dc3788021005e 0x265c28480b501a6 0x1b144d485bd090e 0x196c14586cb134e)) (q (w 0x258436789a10422 0x2c402e807b0da6 0x3d604b8aaa81c7 0x3d4088c5911339) (w 0x1ec06d80b101c6 0x258436289a90d96 0x23cc36789a10da6 0x258408880da8163))) (q (q (w 0x26a436588f30da6 0x38e36789a10d8a 0xd241ad81050099 0x332c353828f087a) (w 0x4444bd85dd0612 0x267c0a280e3010e 0x8441458919132a 0x2c6447986d312c2)) (q (w 0x196c4cd83cf0f3e 0x121c27486cf1342 0x1b144d486cb134e 0xd6c13a8050809b) (w 0x1a9c027843d0692 0x1e7c18481591996 0xbfc1d94051879e 0x1444bd81a90692)))) (q (q (q (w 0x24644ca899f0106 0x2dc36989610422 0x196c4cd83cf0f3e 0x121c27486cf1342) (w 0x1b144d486cb134e 0x14404480da80a3 0x23cc3698961009a 0x121c36789a1016e)) (q (w 0x13636289a90d96 0x51452c8bb10a9d 0x3fc08183b51152 0x36c2db8153048e) (w 0x1b4c4b08919132a 0x269c24384b90fe2 0x196c36289a90d96 0x14627486cf1342))) (q (q (w 0x29642b384e70a41 0x7c21c8ca9022a 0x26944ce855110f2 0x220436184d509fa) (w 0x114c302805100fa 0x48425a84b308fa 0x1340048017085e 0x12e439887f114e6)) (q (w 0x13a4243899b016e 0x269c36289a9133e 0x2684108865b0d96 0x23cc36989610d9e) (w 0x17fa00fc4990162 0x13544d189a50bca 0x1362178acf15e6 0x179425984d51349))))))) (q (q (q (q (q (q (w 0x121c53a85ff0832 0x269c36289a909d2 0x1b3c4d082110d96 0x246a028c6d312c2) (w 0x34c4404818302f6 0x16f402680511346 0x1b3c4d086c51352 0x1b2c4d386d312c2)) (q (w 0x165c4d5404d8516 0x34c378847115e6 0x2a9a028c6cb134e 0x178c25a867508a6) (w 0x15fc2d885ff0832 0xae41688cc11346 0x1f42db83a3048e 0x29cc3b1804d1102))) (q (q (w 0x121c00f80510e62 0x1b2c4d385bd09d2 0x1b3c4d082110cb6 0x2c447986d312c2) (w 0x136611899c803f 0x20c45b281251339 0x187c4d285e5009a 0x26a42de861709ee)) (q (w 0x26ac36789a10d8a 0x377c2f9852080a3 0x129420c899d10f2 0xfd4153878d0fba) (w 0x114c23b8051048e 0x265c108865b09d2 0x26ac0108523016e 0x34c47989a70de2)))) (q (q (q (w 0x1b3c4d08cfb0a12 0x1b2c00f86d312c2 0x1794418804c80a3 0x18d415389a514b6) (w 0x187430a82470c3e 0x34c37889ab00a2 0x7c4cb8cfb0a12 0x1b144d485bd09d2)) (q (w 0x84432d86cb134e 0x1b4c4b086cf1342 0x29cc20d8550803f 0x13a4243873100a6) (w 0x84432d86c51352 0x1b4c4b086cf1342 0x14ac4ce404d932e 0x1fbc01088651152))) (q (q (w 0x1b144d489a5009a 0x120a010c01f0d96 0x13fc20b8af71926 0x5e430a826708f2) (w 0x293c52b84f70c6a 0x7c14586cb0d8a 0x174a026c5bd193a 0x14c539841b0bd6)) (q (w 0x26a427484870e62 0x2684108865b0d8a 0x265c36989610d9e 0x2dc026802080a3) (w 0x14406986f11356 0x362010c6cb134e 0x1b6c2ff404d8136 0x269c4d089a303ba))))) (q (q (q (q (w 0x108c09f81b880a3 0x18f426f899d0a42 0x293c62889ab14b2 0x1d4424c828b0b7a) (w 0xd2407f83931716 0x1ddc3cf8ccb00a2 0x1fbc3988a730422 0x268432d84e9090e)) (q (w 0x84042897b0612 0x1b4c4b089a7003e 0x1b3c36586c51352 0xb4466c83a280a3) (w 0x332c1c9804d00a2 0x25ec3f787770f3e 0x84400f8021010a 0x1b1427484870cb6))) (q (q (w 0x1b4c4b086cf1342 0x128200fc6cb134e 0x1ff45e7402198de 0x5642a7404d82ca) (w 0x194411a8d1880a3 0x20e282813a80a7 0x14c05d88c91489 0x28fc52684870592)) (q (w 0x216369801880a7 0x20a044c5430911 0xd2c4c240838a16 0x1c0466088488163) (w 0x3662d181f315da 0x121c39e87370f41 0x240518c3c81b7 0x1b451e806881c7)))) (q (q (q (w 0x1b60488c0d08d2 0x1a4207ac2fb1005 0x29843fb85ad0cc2 0x6c46fb41118de2) (w 0x48612785c70986 0x1de40d885b70409 0xafc162874f03ee 0x4861278deb0242)) (q (w 0x46c08f8cb50f39 0x4fe12383aa824b 0x49a0a9c1cd13f1 0x12dc4864127810a) (w 0x49c0428aa082af 0xedc00c412789d2 0x49e09383fb0dce 0x79c0f583891261))) (q (q (w 0x271c65e83a08363 0x368468541bb93f6 0x139405b41dd84c6 0xcdc0cc41e781a6) (w 0x166c56087ba83d7 0x1ddc58c82a3054a 0x3440c141f79852 0x7f62c18d7c8307)) (q (w 0x2eb425a86130891 0xa64218821f0cd6 0xac54740a98152 0x334c21a42058062) (w 0x21400184e484eb 0x72001c0b701a6 0x2e1430e427584ea 0x294c3a6428f9602)))))) (q (q (q (q (q (w 0x2d3c3188d25005a 0xa663368da2805b 0x1a14fc12714ed 0x1b34371434b8d96) (w 0xe4e229824486b7 0x1a1cac6cf116d 0xe863658d670612 0xf6e36f83f30cd1)) (q (w 0x109e0b0815f03dd 0x381460d8d371075 0x303a21ac8af0863 0x10de54584170846) (w 0x24841f584350df1 0x67a21ac8711166 0x93c169443b8b06 0xc1c09042d38cae))) (q (q (w 0x2c643b183090602 0x195c3bb873105a6 0x22fc6e188ba8243 0x275a180c73d0e82) (w 0x1c5c183c33905da 0x11262c183fb07fa 0xc1e1fd830707f9 0x1cd2233ca631b55)) (q (w 0x7ec51c83570d36 0x1b3c1fd8d33000e 0x230439b8da70d96 0x22a41e988bb1166) (w 0x17bc36c4469886a 0x1b7c2d585a70a4a 0x212c3fb869b15aa 0x11e639b8a6110b2)))) (q (q (q (w 0x22742248469117d 0x22a462788b30862 0x10d44548a37086a 0x298c4eb83fc8893) (w 0x22741e984490716 0x22cc21a88a90862 0xd2410883948893 0x229c3bb83090f3e)) (q (w 0x1c0fd83b50e6e 0x10ec393865d1182 0x18445680ff1146 0x17c0da8b3b00aa) (w 0x2f3c0b2883b0142 0x112453d804d16c6 0xf4c6d388a51166 0x20ea026c4351152))) (q (q (w 0x21cc17d8c1b16c6 0x136459804d0d42 0xd9a0fdc3011181 0x22fc45c88a30e7a) (w 0x16f436288090e42 0x22cc00383090d9e 0x5140dc83d3114a 0x6dc0ba88a700c6)) (q (w 0x1cdc0fd4301811a 0x24a4365830083f7 0x20ec04681b702ea 0x194445143019836) (w 0xe5662789451176 0x2eec3ee85230815 0x313c45d84c110da 0x3a445188ad0cba))))) (q (q (q (q (w 0x6d403d80990136 0x2d0c08d89290372 0x226c350856b0602 0x22a40fd83d31b4e) (w 0x13445888b3086a 0x3fc60184a28603 0x9426f87dd0a46 0x13045c6886d10c6)) (q (w 0x7ec1e988a50116 0xc9c3a7440b913a 0x7a414d8a650686 0x16dc1628273049a) (w 0x1b3c45b8dc90746 0x22ac44f8025020e 0x7a63bb879f116a 0x22dc10883a10691))) (q (q (w 0x7a403d81a9085a 0x1e7c3f8854d08a6 0x369c452877710da 0x10d445481fb07a6) (w 0x13445881591166 0x25bc51b8daa83d3 0x7a4456427394c6 0xf4c6d388b30816)) (q (w 0x22c40ac84351152 0x8a20f4c89d009a 0xa8c41d86670076 0x59c30f8421032a) (w 0x15cc38b822d048e 0x22ec69582b91802 0x210418388a30922 0x313c1fd83fd04e6)))) (q (q (q (w 0x276c53d8d3312de 0xf9c0d188b303f6 0x22ca0cac3d3114a 0x73450041fb83f6) (w 0x2282114c909112e 0x1d04645422d87a6 0x33dc1b98dc30fd6 0x27ec3a080da84e7)) (q (w 0x261439b899281b7 0x93c145848704e6 0x6f4466427381b6 0xc2c181824a837b) (w 0x206439b8b34860f 0x34ac11d849486e7 0x121c5b783fb07fa 0xff41d68c688743))) (q (q (w 0xe841b78b6b0d26 0x91c24383d304e6 0x7ee0fd848684e7 0xba41fd833110b9) (w 0xdbc1d0c48705de 0xf9e51b831c86df 0x31a4612800f0f35 0x121c1e985330d26)) (q (w 0x2dac1d683e7075a 0xe84145848707a6 0x182a1b7c79306de 0x26421d0c5d319a2) (w 0x2da21d6c9850e7a 0x2da21f3c4871b82 0xdca205c487146e 0x102c24383e716de)))))))) (q (q (q (q (q (q (q (w 0xf9e227800686e7 0xbf420b86b70e2d 0x121c6e186430c82 0x19e42df82228817) (w 0xbf42fc8425089a 0xf8c38c86430816 0x88e2438dc307a6 0x113430485b1000d)) (q (w 0xba438c82fd0c3e 0x370c38f871d05de 0x21543684425890e 0x19dc2f1861f0ba6) (w 0x1cac3d384250cf2 0x84415387870f12 0x1c7c38e8223171e 0x2db406d82730e46))) (q (q (w 0x121c1e983731b86 0x10641d0442586ee 0x1ec25884b308a6 0x187c5c78211084a) (w 0x19e433b83e30bc6 0x36c139871f0e3a 0xf4c1b98dc316da 0xe8624382ef06ee)) (q (w 0xf8e24382ef1899 0xeb43578785000d 0xa2c5c786e30e2e 0x7ec1b281ff06de) (w 0x187c1e98b6d10be 0x370c20b83e30cea 0x36c1d084d1099a 0x121c177837706e6)))) (q (q (q (w 0x17245ae43a18ebe 0x197c31083f887c7 0x36c1f3848705de 0x282c4df83d316da) (w 0xeb2212c4871b86 0xf8c5c784250dc6 0xdbc14581ff0742 0xe8624383731b86)) (q (w 0x1a1f1c3e90dc5 0x190c41082fd0d5a 0x1e5c38c86990c3e 0x370c1e98b6d0e0a) (w 0xeb406d8b8f090e 0xa2c1b783a107c6 0xfa624383731b86 0x88c38c84d10815))) (q (q (w 0xe841bb837307d2 0x20841118b8e87d3 0x102c003869909a2 0x1c6422687170c3e) (w 0x2db406d801b05fa 0x121c1b98dc307a6 0xfa439e83a106ee 0x104c22180888447)) (q (w 0xdec17e40898c02 0x121c6e183fb16de 0xf8c11183ac8743 0xdcc6e1836f0516) (w 0x2243db4223890e 0x1cf41b28dbd0f0a 0xddc1e98b6d01b6 0x19f41c783a103f6))))) (q (q (q (q (w 0x121c1b98dc3171e 0x12041ab88668113 0x2e3c04489bf1416 0x2db406d865f0d9e) (w 0x121c1e983731b86 0x2ebc03d8c168113 0x8442d885770966 0x105c5c787df0846)) (q (w 0x15ec25486cf0a86 0x9cc391871f0112 0xc241bb822301b6 0xf4c1b98dc316da) (w 0xeb2044c019090e 0x113c003808906b6 0xdbc14583d30742 0x2261b984871b86))) (q (q (w 0x16ec12185070739 0x370c1e9871107f2 0x16ea0fdc48705de 0x19dc2a185110a0e) (w 0xf4c36586c903f6 0x7ee24382ef1b86 0xbbc33b8c950b15 0x1d7c5c74243890e)) (q (w 0xd5c1d6878506b7 0x90c30f83f90dc6 0x370c1e98b6d01b6 0x1c24382ef03fe) (w 0xddc111808903f6 0x226145836f06e6 0x18220fdcc87090d 0x8442d882a7103e)))) (q (q (q (w 0xd6c391871f0e3a 0x36c13983d316da 0xf9c1b984871b86 0x1e4c17983dc8447) (w 0xeb2121c4870102 0x1c5434c86e30f72 0xa2c3af8b8f0b62 0xf4c5b680db06de)) (q (w 0x118c00382730572 0x88c30f82e905fa 0x370c0fd80890486 0x2263c98373090e) (w 0x22604487e116d5 0x36e1e08305074d 0x32ba0fdc2ef10bd 0x9d417482fd08ca))) (q (q (w 0x2245b4848713da 0x3452111c7e116d6 0x1fb40a285550a9a 0x16d46c687870766) (w 0xae417482ef0986 0x1c6413a8caf0ac6 0xf4c5b6828b0e3a 0x88c5c78635090e)) (q (w 0x2afc22984f7048e 0x2243f08b6916d6 0x22422788608113 0x356c5b540898446) (w 0x121c39180890096 0x1c1c63940898fc2 0x1cc43b186071746 0x88e044845b024e)))))) (q (q (q (q (q (w 0x310a121c4351151 0x8d43344273966e 0x30b211ac0890c9e 0x2c240db42fd811e) (w 0x621adc3fd0572 0x1b2c634436f94d6 0xc2414b88d486e7 0xa5e04483e5009e)) (q (w 0x1a1bbca851211 0x19f435e439d89e6 0xe9e33e86be8743 0xc7a1d6c67d0b7d) (w 0x19f427d431f8cfa 0xf8e04486dc87bb 0x198a1f4c0890dbd 0x224332440b8112))) (q (q (w 0x1096044870a8847 0xc72221c0890e19 0x224334431d8cfa 0x113639380068893) (w 0x1682227c67d10c1 0x2243dd44638cfa 0x11a60448a6088cb 0x1dda23dc08914cd)) (q (w 0x224434447d8112 0x120e0448b8a8903 0x1cc2243c08910d9 0x317c00344898112) (w 0x126e04486848923 0x2a7a24ec0890971 0x2246a744a18cfa 0x129e0448a748947)))) (q (q (q (w 0x317218cc319000d 0x22463944a98cfa 0x12be33e8d428957 0x299225cc67d0b39) (w 0x22414e44cd8112 0x137e2dc8006853b 0xf3a273c0891991 0x2241d143cf8112)) (q (w 0xb3e04482ce8747 0x80a279c0890d4d 0x19f468942038cfa 0x141633e881a89f7) (w 0x2c5a283c67d0a95 0x19f419f45098112 0x142e33e89f4867f 0x27920f8c08903e1))) (q (q (w 0x19f452745258cfa 0x150e04485b68a67 0x135a2a2c823000d 0x19f439c44d78112) (w 0x154e33e8c688a97 0x13a293c0890a4d 0x19f4084404f8112 0x155604485fc8213)) (q (w 0x1fea2b2c0890bed 0x22401245678112 0x2de33e80b6804b 0x2052069c67d01a5) (w 0x2241b3456b8112 0x15b604486f286cf 0x1a13fc67d04fd 0x2240dd40078622))))) (q (q (q (q (w 0x44604481108377 0x79a0fbc08903ed 0x22401041e78cfa 0xe33e80028043) (w 0xf6a147c67d051d 0x22416943118112 0x226044812085a7 0xa9c424824f15d9)) (q (w 0x6d40dc807b00ba 0xf6e0f08c0a8243 0xe221ecc3d909d1 0x116c37044e98b62) (w 0x5c40ba8d1a8adf 0x209c13183b504c6 0x2bac0ef879c8aef 0x1dc42434579802a))) (q (q (w 0x15c632a81270ae2 0x15ee1e9877d0aa5 0x2ba42bd8d5b0c89 0x2d341e681450ae2) (w 0x2e042bb88490d56 0x5c441381751616 0x34ea161c34b0586 0x1b3c1e8457183ae)) (q (w 0xf341618d230ae2 0xf36369882702e2 0x1b3c1a587f90aa9 0x1aac1e68571848e) (w 0x2d345c0845b0caa 0x5e45858ad11092 0x1b4c2ec83d903e6 0xb0c413817102ea)))) (q (q (q (w 0x116c2b883b482e3 0x2c2c5c0865502e2 0xb0e16183d9104e 0xb0c5728bcd0769) (w 0x2ef2161c171104e 0x2134424439d873a 0x2d0c0b888270586 0x2d0c3698b148587)) (q (w 0xe72161c8270586 0x2c2c42687af01a6 0x5c441382c31686 0x420b8c1711676) (w 0x1e92161c2dd05ae 0x18221cec91b1a42 0x12243b185651b72 0x1cb432b804a879b))) (q (q (w 0x27240c3819e8acb 0x15de2f28bbe8ae3 0x262c4c485ff12bd 0x10d60f084348aff) (w 0x11922c5cc1b1749 0xc241b345978612 0x381460d8b148b37 0x77c477887d1a6e)) (q (w 0x1eb22cec0190392 0x16867028d2d1a22 0x168e29084a10695 0x169661f8b1b070d) (w 0x10cc58a8b631949 0x6e4017805d0c8e 0x21f22d6c5210d9e 0x32940ef86471836))))))) (q (q (q (q (q (q (w 0x75446545b592d6 0x25ac45285b502ca 0x14dc3fa45b58a6a 0x25ac1e4885b12ee) (w 0x5e44bc88cb12be 0xc4c2b18b1f02ca 0x21f46f789708b6f 0x7644b9859512c2)) (q (w 0x127443187f103b6 0x25940a2896b0b1a 0x14ec18985230ac6 0x232c2db80b712d2) (w 0x2b5c25e84548b1b 0x25da22ac49d0fe2 0x191c00b84550d8a 0x16dc4b4896b0b1a))) (q (q (w 0x514389891112da 0x16b4189856312ca 0x12842d685b50942 0x91c2aa40178032) (w 0x44608883e28627 0xad222ac5350031 0x128610c82dd0132 0x12f61fd896f1565)) (q (w 0x2584452858d90fa 0x25ac30781c9039a 0x16344b045ad91de 0x23bc4b5860f039a) (w 0x10fc2d18ac68b1b 0x29aa2dac1130a76 0x1a9409e8241017a 0x44c2da84170a26)))) (q (q (q (w 0x2f6245853b0b1a 0x25dc29583711741 0x25346bc8973146e 0xcec1fe8c4f06ae) (w 0x21f446583fb0b06 0x77c0ea88ef12c2 0x25ac38981c903c2 0x2acc1fd4241914a)) (q (w 0x76e0ed896a8b1b 0x12f443e81d912d5 0x16d612081db12c2 0x132c2dbc0bb1741) (w 0x2dbc4a082b912e6 0x16941fe894d12ee 0x1ba41c283811566 0x23bc4b083fb0676))) (q (q (w 0x90438981cd03c6 0x16d4465896b0b06 0x6402181928997 0x2f44b341938842) (w 0x2acc6bc8071019e 0x183c4b083fb06f6 0x132c43e80430326 0x9042da88cb0842)) (q (w 0x64e2d085ac817b 0x232c0ed84bd12c1 0x9bc6bc41938326 0x25aa120c3fb07fa) (w 0x2f4120896103c2 0x2aca120c193114a 0x25aa25ec8a515ea 0x21f405e84bd03be))))) (q (q (q (q (w 0x25aa05ec3fb0482 0x2f425ec96103c6 0x229205ec24110fa 0x25bc4b581d50b1a) (w 0x232c4b581d910fa 0x9040ed89608483 0x4dc1fd41db9196 0xfec5e08ab2826f)) (q (w 0x64c43e84bd03b6 0x64c25e887c8483 0x191c5928b148997 0x23bc6fd858d88be) (w 0x64c43e896b039a 0x58456345a183b6 0x25ac0e688ef0b4b 0x16b60c9887d03b6))) (q (q (w 0xe1400b834b0a79 0x32ac09c813b0d4a 0x6d40dc8c390046 0x16842d68d11162a) (w 0x25ac0e688ef1bf6 0x76c05e82410996 0x16da00bc19310fa 0x33ac4bb897305ee)) (q (w 0xfec1fe83850572 0x250407b81930e26 0x5c0778b151a1a 0x2f44bc81b50f7a) (w 0x21f425e81db1a22 0x30bc0ed85a50326 0x23ba120c19310fa 0x9044b581cd0b1a)))) (q (q (q (w 0x64c43e801701de 0x16740ed401783b6 0x64e4b58017114a 0x2f0a0edc47f1351) (w 0x9063b680b103c6 0xbde00c84b90695 0xef4279447f8fc2 0x35e06b88dd1342)) (q (w 0x92a25cc6d713d1 0x129c181830b083a 0x8441c488170686 0x2e1c35d890911ea) (w 0x1e7c19e88ff1202 0x1d8c24087a708fa 0x12f61ec80d30912 0x178c15c867911c1))) (q (q (w 0x17fc10883a30aee 0x20f446e88e5096e 0x1e9c25e808b0382 0x34c24487db0902) (w 0x225ecc9b07b2 0x1dac3c0825503a6 0x150c15d895512a6 0xc0c07f81010746)) (q (w 0x84455883471996 0x2e9c5038a1b141a 0x34c6da847d0f3e 0xc1c558400187b2) (w 0x170c10885b1102e 0x138c12542558bfe 0xd0c347835906ba 0x107412a899116e2)))))) (q (q (q (q (q (w 0x17542e1824f0806 0x16c42ff82110712 0x2edc3d3847d0f3e 0x93e24487630902) (w 0x187c25b86770ab1 0xf3441e82b90592 0xcf412581010546 0x150424487db1632)) (q (w 0x1e7c1a1820f087a 0xd8423280ff08fa 0x52e0a587a284ab 0xcbc0c5818f0b29) (w 0x120412a869f0796 0x1fb422d814b06c2 0x6342a4414b8906 0x2dc42b783890d0e))) (q (q (w 0x284c06b814b1312 0x116c12789b7140a 0xfac0e084bd0002 0x120c3f681890a82) (w 0xf9424487630362 0x6069849913ba 0x6206bc7b51555 0x2aac21080430f16)) (q (w 0x1bfa0a5c587196e 0xe04009418b85d6 0x3840c6c29106f6 0x29ec03b80ef0332) (w 0x52c6e182f7189e 0x105a070c00f0b0e 0x52e17980d50b9a 0xbcc320848b0ced)))) (q (q (q (w 0x3c444a818c831f 0x1e419680f18296 0xbdc00781bf031e 0x9560708ac51b86) (w 0x95447e80f10d41 0x370c17b818f00f2 0x3c0708ac5037e 0xd3401c814281c3)) (q (w 0xdec1c0801081e3 0x1f1c15dc3f704ab 0x3c6286851301e2 0x105c0a5804304ad) (w 0x23f435080f101aa 0x6fc0c782f301c2 0x3c65628dc305ee 0x95e57581c31005))) (q (q (w 0x52c352802b1a79 0xaec03c82570072 0x63c17b80f1065a 0x2b140df8dc305e6) (w 0x73400a40f181c2 0x2b64006414b95d6 0x66407b814b069a 0x3840c38c4f00ee)) (q (w 0x3c442b85870b06 0xfea0c3cdc305ee 0xbdc0c3818f84aa 0x26620c3cd451b86) (w 0x24ac0158d4b0a6a 0x33d4066819700d6 0x32dc02180f101c2 0x32da12bc1cf1556))))) (q (q (q (q (w 0x844464430788aa 0x1e7c09583470852 0xcbe228847d0066 0x32bc242866d0752) (w 0xd5c19c857301fe 0x6ac0a1813b017a 0x12c68e80f7060e 0x73c12b82e505e2)) (q (w 0x10c0c580e107c2 0x95e0788aab196e 0x1ac09d811515d5 0x1a5c3844359832e) (w 0x3dc41f8199022a 0x33d44ef82f11032 0x10c0c5858306b2 0x2aac06a8257196e))) (q (q (w 0x16142c380e1082e 0x14021acc18701e2 0x35ec2b9812b0cda 0xbc440c81ab107e) (w 0x3c4021818b01c2 0x4ec0158aea8317 0x33d4066819700d6 0x32dc02183590316)) (q (w 0x105c55580d504ae 0x3c42c2858701c2 0x32dc20b8455030e 0x3c42c38585030e) (w 0x161c18384168057 0x2d20c3c0f10b0a 0x1ac6778bcb02ba 0x2d606780cd032e)))) (q (q (q (w 0x121433683b9065d 0x3fc19c8573195e 0x20fc6bd80bd0d76 0xb946a3804b0356) (w 0x10c6a88187016a 0xf845558cb701aa 0xac20b88fd01c2 0x2d607885850b0e)) (q (w 0x1f1a066c6e91ae9 0x33415d83f7069a 0x2d46e18d4505ee 0x310a015c0e10056) (w 0x2c6c69980b598b6 0x336476894501ae 0x11f43cf82110c5d 0x20e405b820b0c9a))) (q (q (w 0x35e4788019120a 0x152c12384c31071 0x641fe83fb0572 0x194423e8b1901ae) (w 0x24141f380b7019a 0xf4c05e820b0056 0xcdc00840cd8b06 0x35e1fe83fb0476)) (q (w 0x38632882970049 0x33b2078c1a30659 0x1e7c1a3815d8d9e 0x19441fd847d06ae) (w 0xac08181c913fa 0x12c05e8583016e 0x32dc1e981c51a66 0x229a0c3c1a301e2))))))))) (q (q (q (q (q (q (q (q (w 0x2c64418819503d2 0x22ec328847d08d2 0x2dc0158563030e 0x714699804b0b06) (w 0x68c0788cb707a6 0x306c48d40f18032 0xf6c0c3cd371c0a 0x6465b8243133a)) (q (w 0x84436787e28317 0x2bb423e879f1996 0x12c400833b0ca2 0x25147028c1b189e) (w 0xd5c2c18d37016e 0x28320cbc3fb076e 0x8b42cd83a30a66 0x176c5aa41a38096))) (q (q (w 0xb8c31f82a90357 0xae405b807b0346 0x6e20d1c3d30716 0x6620e2ca990af2) (w 0x68c19b8077028a 0x1b14367838b071a 0x2ab40e283d30b7a 0xff42c380f10676)) (q (w 0xfec1db85831a6e 0x641e980bd032e 0x1540f58bee80ef 0xfec03b81611b12) (w 0x3c406680191a6e 0x3fc32e846480ef 0xcf46c587450526 0x65e08d8c6a819b)))) (q (q (q (w 0x33469b8c1b15d5 0x78405b835f0612 0x1b4c0c940cd8556 0x16644e380cd0347) (w 0x21c40f08df1086e 0x1dc65b82430316 0x16142c185870032 0x1192066c54700ef)) (q (w 0x2a8c17c83570ca2 0x2f4627894507f6 0x2d8c401418b87a6 0x329417d80191836) (w 0x75407880770dca 0x4c46278bba83d3 0x26417c865d03ee 0x6e41558a8700f6))) (q (q (w 0x2d0c08d88cd1822 0x4c60ea88d111b6 0x233415583090315 0x6dc0dc817501fe) (w 0x306c0988803011a 0x640ea83d3017a 0x158c0f48b1f016e 0x33407880770dca)) (q (w 0xbec5b18aea8263 0x113c2ed41759836 0xaac5c481bb0d9e 0x2d0c0a28d2f0132) (w 0x2bac60881b50372 0x2dc60d896f032e 0x7da0c5c17513d2 0x27ec30c83bb052e))))) (q (q (q (q (w 0xf4c05e82f90b36 0x7a615589b313ee 0x3fc0f482e10565 0x6e40a280631a5e) (w 0x62c0468ae1036e 0x6460d8175016e 0x1dc37285630262 0x62066c0cd01e2)) (q (w 0x33603b80cd0602 0x222c45981d111b1 0x1de03b80cd10e6 0xfec36281091665) (w 0x27ea078c3d3130a 0x206459384fb0b36 0x1bf41c0838506f6 0x6d40a280f107f6))) (q (q (w 0x2f403b80190226 0xfec1bf40f187a6 0x824107824a8263 0xc0c18589871316) (w 0x2c0c1a389af0546 0x3fc089807b08ca 0x1e7c58c81b5036e 0x373a0c5c0d308fa)) (q (w 0x5143eb830906ce 0x2e6406982b90316 0x13ec08483fd19ee 0x8746e2847f1636) (w 0xd5c1c0838506f6 0xf4c05e80f10262 0x3c603b837f037e 0x1d3c10482c50549)))) (q (q (q (w 0x42632881a90536 0xf141e0824d01c2 0x11f4279804f1632 0x51c4a2894f0ca2) (w 0x26cc4fe850b130a 0x2f40e1892713ee 0xa8a098c58f07a6 0xe5c19383d504f2)) (q (w 0x16cc0f2868a828f 0x51c1d2829d0492 0x83c3a988050f62 0x5540d381510422) (w 0xc2407084650692 0x11f43b0879f1632 0x1bf43288481176e 0x332c667868a828f))) (q (q (w 0x42440283270656 0x13c124824d0ea6 0x4140d2836709e6 0x1e7c5db8147020e) (w 0x194423e84811632 0x33da0a3c3090dfa 0x233447081471a4e 0x4c446288db11a2)) (q (w 0xf4c05e83eb0e0a 0x1ba456241318b1e 0x4c44ae8b2d00ee 0x2b141e980bd0416) (w 0x2f607880770056 0xc7a098c7db0911 0xecc0ce833301be 0x2941aa8aea82a3)))))) (q (q (q (q (q (w 0x2edc2404155813e 0x79665c891a8317 0x5457581e31235 0xf601e813883ef) (w 0x16412c836b0021 0x1e4208823680b3 0xad4140844b1a7a 0x2b8c15984270bae)) (q (w 0xb8404c84a10bae 0x2aac04881c68417 0x36d423a87e2843b 0x1940cd422d8cb6) (w 0x52c3e3405b80b6 0x7bc0f9861c8297 0x92e28e8018846f 0x2b120a9c153111d))) (q (q (w 0x22444c405b80b6 0x220c44688771122 0x4d41fd408990fe 0x6212bc199026b) (w 0x1d7c3f14259824a 0x25bc374801084f3 0xa4e36383b48503 0xf440318c5b00b1)) (q (w 0x28c00483d30d9e 0x11cc0b6856080b3 0x17402a8256852f 0x1f044c24257896a) (w 0x64c10883490612 0x2dc2408add02a6 0x23c410887c882a7 0x2b740a9890111de)))) (q (q (q (w 0x95a0a9c0b70902 0x2409581230a3e 0x2574140425787a6 0x3fc1da834b02a6) (w 0x8b40338065052e 0x47409180590096 0x92c36782570932 0x1661e980090256)) (q (w 0xf4c00485190255 0x54e11e83fe80cf 0xf4c00481370245 0x50c0378254826f) (w 0xf4c0048123026e 0x24091813500ce 0xc24478406787a6 0xd2c05b802508ca))) (q (q (w 0xfec17a80ff06ae 0x19c0b6816b028a 0x1be1e980090256 0xacc095c6e91621) (w 0x64a09ac3ef0096 0x5ac17a813500de 0x164033805d00c6 0x1be00483d30246)) (q (w 0x4d615982d5031d 0xbd40258ce700dd 0x5ac0318059026a 0x24091806700ba) (w 0x48c118828107a6 0x95202cc3d30012 0x48c02c83fb16de 0x165a02cc3d30012))))) (q (q (q (q (w 0x2c6c682406784fe 0x1d1c1e08e1280df 0xc240a68149053a 0x48e104820f0b36) (w 0x2d658d86e90169 0x4d65ec8d2b0ddd 0x1ba09bc6cf135d 0x1be37482e318b6)) (q (w 0x101c20486fd17c9 0x101c20280508287 0xd2c4d740518e06 0x22ac0a28bd48293) (w 0x91c08183ab135e 0x1ecc3e7861d11ea 0x18ac2388d65188a 0x153c70a88f4829b))) (q (q (w 0x5344d8805180a2 0x2c0c32c80ff135a 0x1e7c3b087f10906 0x50c42288430ea2) (w 0x101c20286fd0612 0x4dc0a4844f136e 0x23d46f888d0829b 0x265444181cb03ae)) (q (w 0xa6433c82e305ca 0x5344be8263061a 0x4dc0a4844f067a 0x1964098849e829b) (w 0x270401686f1135a 0x100c18686a30cde 0x12dc22789b7080a 0x18740a2813e805b)))) (q (q (q (w 0x142098c47118ea 0x26c2028c407080a 0x26b426880510262 0x120c581865901fe) (w 0x1d443cf87610fe2 0xc240a188451086 0x534016897d0dfa 0x26dc19e8149089e)) (q (w 0xae413a4051826e 0xe7c4e081318542 0x23d209fc97d0dee 0x34c4441817900fa) (w 0x12dc24f89ad09aa 0x1f603d84050806 0x26b40d68b4711e9 0x100c03d807d1aca))) (q (q (w 0x113c0a4414d880a 0x26b412384710c3a 0x10140a684a5054e 0xd1c07f88110fba) (w 0x12243cf8343027e 0x17544098b1914e6 0x196c10884030812 0x4dc4db8051128e)) (q (w 0x12241d8813e829b 0xd0c17f8b1914e6 0x196c2ea88130f3e 0x251c10884030812) (w 0x4fe09b89b700a2 0x270409f82470261 0x12240a689b10dea 0x17544098a731632))))))) (q (q (q (q (q (q (w 0x1444a3865b0422 0x4dc4db84090806 0x2654163888280a3 0xae431a83f90706) (w 0x26c403e8d648263 0x1ec09889c10dea 0x1f7424482a70986 0x204c4088a731632)) (q (w 0x100c32d82110baa 0xd5c09b89b70812 0x274416407d80a2 0xcf4318873f1652) (w 0x26ba098c263026e 0x5364df813f8d8a 0xb8c4ca818f86c2 0x1f44a381318262))) (q (q (w 0xcfc255407d80a2 0x2f8c00680130d32 0x14e436281350dde 0xd841af89bf1156) (w 0xb8c16f8637132a 0x19e433989c105b2 0xd5c2038409157a 0x26fa09ac26300a2)) (q (w 0xc344ca8361156e 0xcf46d1829905c6 0xd2a0e5c263026e 0x72c09a89af005a) (w 0x26dc32c8051067a 0x2f8c4df402d826e 0x27044ca86f106c2 0xae425b801d07fe)))) (q (q (q (w 0x1f7424484c3093e 0x204c4088a731632 0xb44a382110baa 0x100c03e89ad0cb2) (w 0x4dc4db8409080a 0x265200ec05106ae 0x29ac4d7407d8802 0x22ac1af807c826b)) (q (w 0x20447a8883026a 0x101425281ad00f6 0x175440887dd06ae 0x10244a3865b0422) (w 0x1f609b89b70806 0x4a45f186f11381 0xd841fd89948253 0x38341ab8129137e))) (q (q (w 0x1f400e8247135a 0x8442ea8a730912 0x251c32d84030812 0x760288137136e) (w 0x7401681311359 0x2d644ca401d80a2 0xd5c09f89bf06c2 0x37bc441402d80a2)) (q (w 0x127c25284b70102 0x245a03ec4050806 0x7e42388a8d1926 0x18d4248807d135a) (w 0x1c0c4ca89c11362 0x63c0a182830dee 0x29cc3ee87510912 0x8442ea88111016))))) (q (q (q (q (w 0x25f401689470cb6 0x10242018051003a 0x251a00ec137136e 0xf941ec897d0992) (w 0x181a00ec01d0556 0x1d8c2e7849f02ae 0x120424487a70fb6 0x194c20484050806)) (q (w 0xb40698148805b 0x4dc4db8d5b07b2 0x1212016c01d1372 0xc840094051803a) (w 0x94c3d982d905be 0x83413b82c10562 0x91c2ea8607040e 0x12242aa87a70ec6))) (q (q (w 0xe3c07180510902 0x26d420484050806 0x26e4329833d000a 0xa2c09b89b7003a) (w 0x1601689ad023a 0x26cc26a81e31105 0x1e9c2e785e30ce6 0x181c30f84030902)) (q (w 0x102408e84890ec6 0x26e432980050d6a 0x101409b89b7003a 0x2652028c02d135a) (w 0x187c33a805105c6 0x1d8c2e786070bc6 0x1ad424084890f4e 0x100c016811d000a)))) (q (q (q (w 0x26e43298409080a 0x1609b89b7003a 0x175453984850911 0x144a383e50422) (w 0x26dc00e89b90ca6 0x162048403026e 0x1944204840317c1 0x26ca00ec0051376)) (q (w 0xb62028403145e 0x1ecc03d842f15e5 0x11c41238221054e 0x26e405b80d11982) (w 0x29cc2538b190912 0x26dc3a182111026 0xd2c3af89bf089e 0x102420180190d8a))) (q (q (w 0x144dd865107ca 0x1e9c00e4051928e 0x1d7c01689b70fb2 0x1444d680051376) (w 0x1bf40c5401d928e 0xf941a5802d8286 0x144dd89470ca2 0x764d7801d12fa)) (q (w 0x34c05b84711a49 0x1e9c3a1814c80a3 0x102420180510902 0x144dd864d003a) (w 0x25f200ec499023a 0x524227801d005a 0x26dc3268499023a 0x26fa00ec0051376)))))) (q (q (q (q (q (w 0x1f643d387430d8a 0x101420189b3145e 0x144dd89b70812 0x4dc4d7801d135a) (w 0x143698962800b 0x381448d4005935e 0x280a00ecd811726 0x146485802d8392)) (q (w 0x20c401084c11405 0xa9c3c68a5b0fba 0x1b141da8d87048e 0x12c10883750e4a) (w 0x1414069844f03ba 0x863788a150e52 0x26aa03ecd5f1215 0x1f2040c1cf10ae))) (q (q (w 0x2dc282816f138a 0x1f628283b50de2 0x280c0e480811181 0x34c282807d04be) (w 0x5e460e40818de2 0x2f6c0f780811216 0x141413386f1016e 0x280a040c07d01a6)) (q (w 0x3463788899039a 0x45401c883f063d 0x23040b783b314b2 0x1bc428281c91abe) (w 0x2dc040846b0da6 0x280c068800b01a6 0x19cc01040d18de2 0x1b3c5ca8433087e)))) (q (q (q (w 0x13d401688c117be 0x22c0688ae902f6 0x12c13386d312f2 0x11ac394850504c6) (w 0x11c44ea807d07ea 0x1bc406980b70102 0x84427890a8043 0xb605b86f10a0a)) (q (w 0xb408f811b15d1 0x1f413380211216 0x8637880d30a0a 0x1c62016c6fd1ad5) (w 0x404010827f017a 0x5fc05e855e80fb 0xacc15a826d044e 0x20613f8021016e))) (q (q (w 0x20417081c10ee9 0x1bf413f88cd11e2 0x34623887988103 0x2bb413680bd0a7d) (w 0x20416e82170566 0x3443bd807f10fe 0x2dc36986cf00fa 0x34c13f807b0042)) (q (w 0x1f637e810111e2 0x11c40c1842d089d 0x2dc394804b100e 0x1fe03d86fd01a6) (w 0x1a5203ec10100fa 0x1ec5c087c71906 0xfd42ab83b48103 0x8421587190a42))))) (q (q (q (q (w 0x34605b80d308e2 0x20c421180c90815 0x36cc2f285511476 0x3265eb89cb139e) (w 0x24242f2885111f9 0x3240458901120a 0x339c03d861f0c6a 0xa4547804b0e32)) (q (w 0x148403c8419006a 0x1c940688bfb1aba 0x1b4c235845300f6 0x1b3c2278d290d8a) (w 0x1f45f680810042 0x40406980b708e2 0x8cc06240298e52 0x1c5a045c037044a))) (q (q (w 0x12c673808b1246 0xec2064c07b0e52 0x1e406484610dd6 0x145438c8d5d07ea) (w 0x2fb404080290a2e 0x11ac080807b0e52 0x34a436980b708e2 0x34c03e86cf089e)) (q (w 0x160c05e40298042 0x404010802900f3 0x87c2274029816e 0x2065478c831a4a) (w 0xc7c60c83df0115 0x185436982250402 0x4045f58ce7089e 0x2dc5ed80810096)))) (q (q (q (w 0x34c03d807d0052 0x1b3c01380350e52 0x146c2158bd0804f 0x105c2758bd0806b) (w 0x1f4c01a80370076 0x8401386cf089e 0x12c0808beb19ce 0xa405b8bdb0102)) (q (w 0x1ca4069807b00fa 0x1f40148bdb046e 0x8da013c0d3016e 0x2a3c34a402997b6) (w 0x1ec3e381ed1702 0xd403c8bec806b 0x2dc394802908e2 0xed2014c02101a6))) (q (q (w 0xa408d8b4d03de 0x142a014c0270df6 0x4344788a2d0392 0xa437e8aed0236) (w 0x1a843c74029804e 0x12c03d803315e6 0x47c39480d3040a 0xa408a80b702de)) (q (w 0x14742ae4033804e 0x1e401380b70066 0xa408f8021016e 0x9fc0de4033804e) (w 0x28b437e811f11e2 0x9c0148033022a 0x1fc1328244804f 0x34c05b802708ee)))))))) (q (q (q (q (w 0x44c03b87d08053 0x34c05b80290202 0x2f2014c0270042 0x99c3f981fd138a) (w 0x2dc01384770052 0x13da013c02101a6 0x13b465340298b7a 0xd4436782028067)) (q (w 0x14ac05b856d06ca 0xf4c00e8316806b 0x760f080350326 0x11e41b182510221) (w 0x1a441e983c30326 0x22ec121869b10b6 0x229c45888c1113e 0x11a44258859003a))) (q (q (w 0x20ba00ec005016e 0x6401acd371836 0x7445f81df112e 0x91c1c9854c803b) (w 0x12740dd804f0fe2 0x12e44f4896b06da 0xde1a580b70d9e 0x26ac4d1869b0c19)) (q (w 0xee14689a91336 0xc6454185b10625 0x7244fe4079824e 0x1ba4363837280fb) (w 0x734482407f87a6 0x22e17089a48103 0x1ec3c88c35047d 0x326367827a817b)))) (q (q (q (w 0x238448281c313f9 0x38e0b9816901a3 0x2782080c8c31445 0x15ac4fe41118696) (w 0x241208ec52314b2 0x1ec45d89130206 0x106421984a50882 0x1cec1a2811d0a42)) (q (w 0x157422985630d8a 0xfac3678b830ac2 0x25cc07189cf0016 0x1b3c07d411d824e) (w 0x4741fd89a48253 0x12043fb87dd15ba 0xcc40948469090e 0xbfc4f086d3063a))) (q (q (w 0x2c0078c6d01be 0x49c0888a3101d6 0x187c38a850681bf 0x158422986070d8a) (w 0x120c2d887630ea2 0x1b3c0648a0f0912 0x285c0888a3105fe 0x3ac07180df09ca)) (q (w 0x278208ec9e1024e 0x2e6403c8a0f0d9e 0x4c607184e5142e 0xad42568c4d0bc1) (w 0x9ac2db0432 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,337598992569832711278480533934472249597981),(1,7637762792865307517043),(2,67),(3,102816485294194),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,12215066678),(12,214),(13,15704891488),(14,23021416407073636238885549094373715661944070570046),(15,118210385412143),(16,138552894513267),(18,36876296029657429610512398),(19,118205755318287),(20,1139543212648226986),(21,139104395960478),(22,864793393506508915),(25,64987621918987124745617555),(26,9150553421901533945976),(27,4422097670079351893549264780378171),(29,41875712484228387537529727650493890622),(30,6789163011584847675527),(31,7969898747490334834823),(37,11677450286),(38,120410952892440),(39,36876480744811541320515610),(40,138549069316121),(41,41210936217147720801256805294567571503),(44,7121154867514808877195),(45,8117481728720279601291),(51,3772916934212222185132928186900502),(54,936862535705043083),(55,132504104591513),(59,139103053217907),(60,463036123760679643340967043146),(62,131948911779865),(63,118210453528729),(64,1080950779504500753),(65,959382729375531144),(66,183),(68,343043509548067429847295670681360052510736),(69,8855234388731628486720),(84,1058472919918043271),(88,119859250684000),(89,963870386419859607),(90,869290945954390046),(91,14630740083),(92,1892466),(93,302093943761104205012525252655),(94,4868310681359873069805336820834319),(95,547222695745580433061920735368),(97,113811668475958),(100,131957100568687),(102,1139532211961340019),(104,131951999811696),(105,15704481907),(106,132505379938449),(107,106114416025739),(108,62568774119544690008178811),(109,94905178363248771642662938),(111,72543629778625825099374704),(112,2474738732008870796822583477223446),(113,1080984317495238768),(114,716158662683549838),(115,842259452249923724),(120,1139532212229767283),(122,66194555391158202903085084),(125,131956832059503),(126,121508115734677),(128,72543629796624279012343920),(132,27587103532848423718288243475398351234539247034378),(136,16107061360),(140,7637776301465502171283),(142,73753330420038345231065200),(144,411099982932292269204847700276640469082150),(145,166076904880322813883838599236429885489181),(146,7932816107058651807841),(147,63),(148,131955825426543),(149,869292046606868622),(152,39881282241248061213827819498692804682),(153,517514552801962505459857457288),(154,69823804943422887805968553),(163,11327920135987659663918201597774435037508725366812),(165,711649015138173062),(168,8117409665628616474739),(169,106115221495945),(170,864787346394071183),(173,129758144053323),(174,968373981885620263),(184,118210050777247),(186,986406526565621856),(192,66498963696977144620155026),(193,8670987648569691291822),(195,7932964730245274017856),(198,547231159702156343303824638099),(201,1490998),(202,7464674526399222461793075315597336),(203,968361341193633888),(209,1761334),(213,5132043909255082116276532102381706),(216,1630431714076123171),(223,10604478608),(226,7932816104309872771210),(227,864777999672754310),(237,136352327925880),(238,9298240006267967332527),(242,7084252366119948566625),(243,945869731537051763),(244,23112247278286855407301793095556297067140374282262),(245,833265447403208844),(247,94018043199622),(248,9150666050926625734753),(249,124804368777350),(250,1058460275534078091),(251,864771402468769926),(253,132504104542361),(257,41875550215019021170774882656469893176),(261,581901641051442903845681954961),(265,50183225198597609352348236050682134542),(266,102816485163155),(267,792729753027223687),(269,932332543839166510),(270,7637816824515427164294),(273,2535603292586720515336328977203279),(275,1035927981128999046),(276,136350046224504),(277,170161290326090140832086530934941390692386),(279,7674777866107433869448),(280,12953395353),(282,36876406930825195200954416),(284,128104850071694),(288,981890284366463099),(289,12886147096),(290,129207046324394),(295,2765458481522738456935468153945381272451211311),(298,869296444452053131),(300,716155363544612961),(308,837765199746654346),(309,8707921672962785788105),(310,130305752514731),(311,139102986379445),(312,6309349483639590051890),(313,477899263172476097389095157857),(316,80273610948710),(317,131957100691567),(319,102265118482547),(320,869287097328083083),(327,581894387828566615445524963443),(328,8154379716068944035988),(329,106115422699673),(330,8670902065331216572480),(333,117570471175457090184601610),(335,4501550553319300980824),(342,1080969474289303649),(350,9335038905077034369178),(353,810745251450986635),(357,7637821337461775802507),(358,123616834470152191827386402),(359,4501500982933449949210),(360,1080969473349263407),(361,20771357899574858552920570202153041951),(381,120407194738827),(382,61057211016662830317445259),(384,968359691993358360),(392,7627097171416228316221363402178625),(395,12886147216),(397,131957100494959),(398,837769598330101875),(399,819754100241612915),(401,990878240020242571),(416,126457662529583),(421,1761394),(422,869296444452053127),(423,8671005660219421343883),(425,767570884840141880066515976207),(429,747774120265924322156303736874),(436,1085496716705276043),(437,815237854552858764),(438,126457662529632),(439,10671562894),(440,36876702119275416187813944),(443,9150296712870456139806),(444,127007486197902),(446,37783212003031553757659196),(447,12886179984),(453,1116998822675251352),(454,1116994424628682904),(458,869278300697911320),(460,8855473063568490938479),(461,98967590625448),(462,4746655833587943043405636298686528),(464,1117027411990839411),(465,4501469454986541129742),(467,1135041810500321395),(470,15705333875),(471,1116979579208007777),(487,1945618268325371966),(488,8486322025257252274310),(489,1581239),(491,16107626608),(494,981901281160478835),(497,1693419988130267224),(499,114),(500,1693419988130267192),(502,20771662187727508543204173651168993342),(503,131955220668463),(506,130305953980587),(517,13577312605488510992464),(518,968387183005720710),(519,14499591248083033849922),(527,65289927305010855409795206),(528,139103053611165),(530,14020088513050675347516),(531,770202957992124550),(534,1040449725315760270),(536,7932816110357723619352),(538,10201342017),(541,1139531112785330316),(545,14020088513050675216444),(548,13577312605488242360368),(549,53198934853679317580349574),(550,986406529451376754),(551,15436898419),(555,121510599155912),(556,113811198828691),(558,990912328639283339),(559,113810125037703),(561,1117027412326383731),(563,75262753524965619140796440),(564,227057339318334),(572,1393962652810127557475122956118751410834014242),(573,36876702132790063360622648),(574,237502699782206),(575,16980517037),(576,230905630015550),(579,235303676526654),(580,233104653271102),(586,102816418201768),(587,4787193425973211725244648909938828),(589,940939013525403965817992208413),(593,34760565327023914474782734),(595,4243233078742872473638),(596,6899915549564329934963),(599,9297807598024261525520),(604,981870487116668955),(609,11142297321521979711530),(610,37783101309046415067316241),(611,12765583798203610259485),(614,4501500982933450014746),(619,279805883901564223847603159054),(620,9298140881440928964701),(621,131955691233486),(622,8855432564711244300430),(623,1058472919582457970),(626,1058466323049865370),(627,36876296061191974260391974),(628,109412029908202684592807978),(631,8117274542246364078220),(632,7674638264415126954119),(633,4243246565901516333082),(636,7084391984856363483233),(639,7932964730244871307328),(644,36876702105765167061516344),(647,990887036314665105),(658,6862999537922155176051),(659,6125867125761287662359525789655054),(663,995414828620832910),(669,14832836817),(673,4501469454986473979918),(674,990912328974811250),(675,12886179992),(680,13208413754460270542886),(681,842273197957398643),(682,36876296263881447094861866),(690,11677851755),(691,227056869556283),(694,302093943871816199050220724249),(696,66498963696977144620089482),(698,117570471193471488694116358),(701,106115422912627),(703,7261682063565781206096727329161263),(709,7932816110357320966240),(711,106115422691473),(712,7084391984306607669345),(713,1837511533753065478),(714,12765628834750780792858),(717,36876480731300742438445082),(719,129205167038618),(721,8154433776309922652310),(724,810742502202146832),(734,1859799),(736,981886983952621703),(747,1040428282691068039),(749,8670987648019868237962),(751,12953395345),(756,8080633257327412322444),(760,76470351061902905220145289),(762,128655343706227),(765,106115422871725),(769,105563720745057),(776,534855084482648927517646463110),(781,2535603294400219907207766529925182),(793,139104395952333),(796,1085463728873414798),(797,139103993299149),(804,9298240006267967209642),(824,10671546503),(838,7969817691493336531089),(840,37783396492997436956704830),(843,842259452384034912),(848,86871888822369),(852,981890282352812122),(856,64987511238522682488291475),(860,62265546463902608049389646),(861,9150449851754554531870),(864,8892299034010014261387),(867,12953411737),(884,12953493657),(886,9150634504838647824564),(903,810742502202245148),(912,8486322025257252348046),(917,3416427),(919,136902151102633),(921,990897481742237836),(929,13208413754460270772294),(930,716158662482206859),(932,827006211235515437499797815310),(933,7932928700348475007112),(935,14315123789751604543522),(936,3416435),(938,15089733908562725388294),(939,15089887040847405711394),(940,911200037070355696843114283038),(944,3547451),(946,152463948567078497995445275019153089290274),(947,1080962878159519856),(948,936828446481719311),(951,1116998272918749241),(958,12953485483),(959,98967926169768),(965,7933018772341022417032),(970,16980344941),(974,968361341193633816),(975,3547447),(979,3449191),(980,1053944577990287390),(981,86871888756833),(991,8855148803289835233310),(993,91277847448039477437923375),(994,15052993570294320398402),(997,1080990367291924544),(1002,136355885252787),(1006,3514703),(1009,1035908187906162790),(1010,105565599809594),(1013,8855491099955487432747),(1016,3514715),(1023,113810125070475),(1024,1080944184179867760),(1028,129207784136843),(1031,8633913992245169840270),(1035,108203325463027739284398121),(1036,98967590600800),(1044,121510733349021),(1051,9335169523761423220916),(1053,684627416971264024),(1055,972877035583225992),(1056,136352395329688),(1060,1053922586415644778),(1069,37783396492997435882717244),(1073,36876406899306595483246654),(1077,2454431560583041301546289728946210),(1081,85772108693601),(1085,9150287705671201398812),(1091,1873603008706592878),(1121,1139531116342124698),(1123,4612194984014522073136),(1147,113262583857230),(1163,9150670557827942711496),(1165,864771402066083904),(1166,105563720712289),(1173,7084261373319203307617),(1177,1080983769819603056),(1182,124806650757288),(1183,113810125013127),(1186,12953444497),(1192,981883686357368922),(1197,1058459725644292241),(1198,106114214731921),(1207,12953428113),(1254,1135013219238289532),(1267,1053968769527701568),(1305,1612349146718330915),(1307,16711688373),(1308,131956831797359),(1310,114363102224523),(1311,131951999451201),(1313,2548015),(1314,1117019159009239136),(1317,837756402310848570),(1320,1058459725644046478),(1324,119311441690777),(1333,118208171548814),(1335,8855148803293056737310),(1336,1035907085978312769),(1340,1085487920612253835),(1341,10604445840),(1342,128655746596970),(1344,119311240405195),(1347,927827295346630734),(1348,128652524994625),(1349,116562259992721),(1353,12550619179),(1355,8855419025868775497821),(1361,1080949682677350497),(1364,13577348635934797389872),(1365,12886196368),(1368,11437526296992653131814),(1376,1581113),(1377,118208171557017),(1378,12886196380),(1380,113811198828698),(1382,1035911486843437153),(1386,37783396492997435614281784),(1390,3449143),(1392,111611101716619),(1395,1058442130840731787),(1396,1134987379708313724),(1397,80273610948704),(1398,837749804301860922),(1399,6862904954082770862138),(1400,70729798237268071574225031),(1402,139102986444973),(1405,3481903),(1406,48060188423039454460649489),(1410,87421510361227),(1413,7637740263871517638790),(1420,3547439),(1421,12953444525),(1425,932341340804694166),(1427,106114952462382),(1435,58337017233056073467568159),(1439,87421510426771),(1441,118210050646163),(1451,8855504605810728960144),(1456,5866749241205663326232),(1457,120410952949907),(1463,16174817453),(1468,927847088032440384),(1472,927821796849270862),(1484,131957100232815),(1487,1053944579265749130),(1497,981886983818403975),(1502,8634062630277010899082),(1507,792727552393306248),(1513,981890281547505754),(1519,7933045819780329840787),(1523,747749033136291575730863915022),(1524,10604478616),(1526,990912328974688403),(1527,54407528654423566593441931),(1528,65289669010057027776749704),(1529,87421711728779),(1535,12765709902292852490266),(1539,986375739971518560),(1542,114363102093451),(1544,113810125013137),(1548,120409074057373),(1549,118208171483271),(1551,990912328639144083),(1553,13577312604388730871887),(1556,1581105),(1560,113262583840846),(1562,8855279415932480438384),(1563,4612181450124486393898),(1564,120407194837142),(1569,810742502202261534),(1575,16174817425),(1579,76473450479738995181469900),(1581,106114617516185),(1584,8707921672962785788108),(1590,98416425255046),(1592,1080949679992610841),(1596,113262583742542),(1597,119859653623898),(1599,138551351296124),(1600,128655746646122),(1604,16980344949),(1615,7969822188495894134931),(1617,1035941176878686272),(1621,138553297944777),(1622,1058460275534569670),(1624,136352328040568),(1627,12886196376),(1629,986402131404865678),(1631,69518621698681120282239015),(1633,1085463728604979342),(1635,7969961800084342595720),(1637,11437499272096421175334),(1638,96768768532615),(1642,1139531115805253786),(1643,475421871420022898149662179425),(1647,1040445877024710791),(1648,810742502201221149),(1650,129207784546474),(1654,1035927976296177703),(1657,8855274911783164182555),(1661,7600923336362504347663),(1664,13872496542763753201720),(1666,810744701695393960),(1667,837768498281513018),(1670,96217938993287),(1671,5756041755717075517537),(1675,990912328102027403),(1687,716157561896435770),(1689,106114617426072),(1690,91819892392071),(1691,118208171581587),(1692,990906830745215124),(1693,788217355763310608),(1698,132504104452248),(1701,7969898747490334834833),(1705,968376734893449369),(1707,131954281529456),(1708,126456723390566),(1709,16174817455),(1716,8855473083357954695207),(1717,105565599793210),(1718,106115221545133),(1721,106115221528721),(1723,896308694488260742),(1726,990912328102273181),(1730,131951865233473),(1732,87421711663243),(1734,8707921672960638042284),(1736,96217938968721),(1744,9298240006267967250602),(1749,810742502202212376),(1750,1053941280395296874),(1752,927840490828922958),(1754,128658296397871),(1762,6641602578040793202785),(1766,1035926881885814886),(1770,833264898989719648),(1775,968367938397724810),(1784,12550660253),(1788,932347937874485393),(1789,87421711753363),(1794,87421711687819),(1807,797232252337733780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4d4507827b00f1 0x17ec3b38a1708a6 0xc2b084530262 0x13941d6811d061e) (w 0xe08880eb01c6 0xc4d281b5147d 0x38c005800f18da 0xed41fa87148007)) (q (w 0x91c05e854280f3 0x840ee86490096 0x283c227859f00f2 0x158400581110d9e) (w 0xc5de831512e6 0x47407180eb001e 0x2692001c9e1024e 0x13d44f040799b0a))) (q (q (w 0x33cc1698100817b 0x26345048935120a 0xd6c4d240eb800a 0x2bec4618a23186e) (w 0x4440f38b990912 0x12c07180bd09ca 0xd4c5f34101824e 0x3ac08088e10246)) (q (w 0xf5c4b983090b36 0x12242408afb15ba 0x24d40258b990fd6 0x285c08881e71412) (w 0x263407180bd09ca 0x2b22075c005024e 0x355c080c0eb01c6 0x47419a831c8247)))) (q (q (q (w 0x3244f0411d8222 0x2634272811100ce 0x3b407788bb0206 0x38c05e833d023a) (w 0x3260938101120a 0x28846b6872f0ecd 0x22ec064835706ca 0x38c07680f301de)) (q (w 0x48c19e811d017a 0x1b1451040c981d6 0x2b0409140ed86ca 0x47608689e081e7) (w 0x9ec08e86cf0165 0x32407f80f300ce 0x44407180bd09ca 0x49c080833d131a))) (q (q (w 0x355a059c10101a2 0x2cc4b983d30232 0x3062059c0e301d6 0x15f410a83a70006) (w 0x38c22c80d11186 0x2cc05e8c1f0222 0x16c454985548193 0x2e644f086cf141e)) (q (w 0x2cc2b084530192 0x2f40f384e5142e 0x2ce093811101c6 0x2fb428886c50fa9) (w 0x38c1d9800313c2 0xc05980de8007 0xe041bd87668007 0x241403e88ba8167))))) (q (q (q (q (w 0x1ac407780d080fb 0x13d400180e300fa 0x2d8c4f0400393c2 0x46c4f040038006) (w 0xc54b89fc80fb 0x224a05ecb3f02be 0x27f447081d91822 0x32659f815f0216)) (q (w 0xff430c82870165 0x16542298a1707f6 0x13c3f88247098e 0x224a06fc127090e) (w 0xfbc0258d9103b2 0x27bc4f0834b01be 0x24cc4c681450216 0x2384001800b186a))) (q (q (w 0xf5c4b98b3f02be 0x3244e789fd017a 0x2cfc0af8079024e 0x2f609489e080f3) (w 0x2f422c86cf1471 0x3b466540bd93c2 0x22ec02586cf1ad2 0x25cc23e879f00f2)) (q (w 0xc4f78703017a 0x91c02740c9824e 0x2ac367814507a2 0x2c4b980c91646) (w 0xc4f78703017a 0x2692064c34b0da6 0x278206fc3d318e2 0x278203ec07d0192)))) (q (q (q (w 0x37c45d40c99a6e 0xe2a06fc0c900f2 0x91c51183fb0356 0x1b142de804f0936) (w 0x1fc40e989a50696 0x11f424388590ec2 0x1e445d800f08d2 0x53c03e8703017a)) (q (w 0xc4f780c911c2 0x278409380df12e6 0xc5a1898c8007 0x49c152400393c2) (w 0x1f609382a280f3 0xd2205ec127068d 0x49c56a40c9824e 0x38e093846881bf))) (q (q (w 0xfb2075c12708f5 0x49c43140ed824e 0x406093847c81e7 0x121a085c1270901) (w 0x49c2444111824e 0x46e00287548233 0x103a08ec0050f89 0x49c0254123800a)) (q (w 0x4a6002886a8097 0x129a098c1270945 0x49c42d4135824e 0x4fe09384c4826f) (w 0xa6a0a1c127118d 0x142ba4149800a 0x53e09384e6829b 0xf3a0abc12706f9)))))) (q (q (q (q (q (w 0x49c1014173824e 0x5fe093837082f7 0x14220c5c1270c35 0x49c05d418f824e) (w 0x6ae09384d68177 0x84a0d6c0050455 0x49c34841bb824e 0x706093856c837b)) (q (w 0x8d2029c12700a5 0x49c23c41c3824e 0x49c12741cb800a 0x19e093806683a7) (w 0x4220ebc12717cd 0x51a084c005024e 0x482002c005024e 0x49c0444121824e))) (q (q (w 0x76093801c8113 0xea01bc127006d 0x3c02c403b824e 0x49e27c859080b3) (w 0x1d220a3c6c5106d 0x195411141dd8932 0x7b60078bee83cf 0x6ee03d80910375)) (q (w 0x10b4042806307a1 0x32ec051800908e6 0x28e00c80a308e6 0x226449808910e9) (w 0x240c3df8a6f0eb1 0x32ea0fcc1cd120a 0x2c6429341fd88e6 0x6ec0fc8cec8407)))) (q (q (q (w 0x67c41486c10112 0x4040718b191062 0x1b3c22781831b6a 0x10ec1da85e904fe) (w 0x28c0258a7b037e 0x28402a805f0122 0x11cc00c844d03fa 0xd3a044c0850326)) (q (w 0x1740318473048a 0x29e40df40918112 0x286044817702da 0x46c2f385930269) (w 0x262448a857f0422 0x46e2fa859b131a 0x23c43d4859b07cd 0x32209ac8ef1206))) (q (q (w 0x21c108811b0616 0x38401289891316 0x42c3d381010f3e 0x422043cdb50bea) (w 0x262c46f82bf01b6 0x46c2938931140e 0x21c08281070352 0x42c58c87610f4e)) (q (w 0x3441f385f50202 0x36d405081350326 0x21402484990122 0x5b40a280a30096) (w 0xde4044817702fa 0x126239808900ba 0x23040e789cd1355 0x280c0e688990392))))) (q (q (q (q (w 0x2dc07140859216 0x2266d082b0810f 0x90a048c36b0585 0x2ac44240a187fa) (w 0x34d458540a38132 0x28c44284590ffe 0x193c6ad889281a3 0xc5c43980d101b7)) (q (w 0x6da068c1df025a 0xff465185d7084e 0x78404c82b30932 0xb94045410581a2) (w 0x237c10581b68117 0x22c08288cf11ba 0x4b432a86590c9e 0x34404c81e103aa))) (q (q (w 0x30440188b0a820b 0x233c54384590596 0x41e0f081d5025a 0x1ffc6fc839d13cd) (w 0x25144cb829508b2 0x7840688105020e 0x29f414a899681a3 0xb84045864b0c9e)) (q (w 0x2b32045c099056a 0x203c449864d0152 0x2b241718b0b02c6 0x221415a84590ffe) (w 0x21cc18b81df0146 0x4b40f080d10116 0x344045831701b6 0x22e0f081df025a)))) (q (q (q (w 0x4b40458d33196d 0x32dc6a289048117 0x3460258651025a 0x1ffc60886711001) (w 0x197462789cf0006 0x2a8a001c04b0ca2 0x19440968003189e 0x72404580d10096)) (q (w 0x246c0af81b68007 0x26c26a836919be 0x151c4d28a7d1342 0x784096800316f2) (w 0x12c32d86510aca 0xe0e4808b01a2 0x21cc3ff82590371 0x34dc00c40db825a))) (q (q (w 0x36c0538015020b 0xc43988850ffe 0x22c025865d01a2 0xe09681df0392) (w 0x1ffc00181051075 0x546fd8278802b 0x56025865b0ffe 0x5600a8671127d)) (q (w 0x22ec32680a9116d 0xc46668af105c6 0x6e45858163021e 0x5405584591592) (w 0x22ea00ac0030ffe 0x1974327804b1ab6 0x1ba46824031915a 0xad4159821904b6))))))) (q (q (q (q (q (q (w 0x22e03780fb0256 0x19746c486b90371 0xc6a054c0e50096 0xc4054806f0116) (w 0x2e0432788008063 0x1bc04f80a51bf6 0x1ba40fd8db08117 0x12c32e83ef16de)) (q (w 0x356c025408b8116 0x2d8445688bb0cba 0xc00a80310116 0x1ba40fd8272802b) (w 0x224a018ca7b16de 0x316c2d440818102 0x29ec0e686e91636 0xc404086510096))) (q (q (w 0x194402580b5002a 0x5453d80310102 0xdec5b78dc4802b 0xfec00a887303f6) (w 0x2b9c14784de813f 0x2b24687806500c6 0x2214051845f08b2 0x193c025888f1122)) (q (w 0x224c328864d0c96 0x27c00a87ab10e6 0x234c055836e80cb 0x2384328864f0096) (w 0x21cc04f806503b2 0x335a00ac0150f56 0x1ac4954065812a 0x180c48e80cb09e2)))) (q (q (q (w 0x2aac06a8aab00ca 0x266c0ac897a80cb 0x28e2b481bc813f 0x2a616b82d51555) (w 0xb840548b370169 0x20fa05acc5b07fa 0x192068c1150072 0x32240e0406585ca)) (q (w 0x5bc0a840db8006 0x1dc06d80b704fe 0x1a8400180df00a2 0xd2c1e9819306ca) (w 0x1460e483af06ee 0x36e60d8b6301e9 0x1dc1fd826f1081 0x12bc29581c081cb))) (q (q (w 0x1a6c0e040f5912e 0x381401a8ae90a56 0x39401080f51836 0xc1e981931a6e) (w 0xd61a5805103be 0x239c34c80770e2d 0xd9405b80df01d6 0x21cc43d88e501b6)) (q (w 0xc028834b006a 0xe1e9819303aa 0xd66658add0215 0xc24665812f0191) (w 0xe362800280a3 0x49203bc38f00cd 0x422064c1b91b12 0x13c58c83c3049a))))) (q (q (q (q (w 0x14070810109e6 0xf4c0c983eb0ca2 0x36c1e384f281b7 0x64c1f58651000a) (w 0x28dc23340db87a6 0x29ec4b7800314f6 0xf4c1c68d7281c3 0x3ac2ef8daa81d7)) (q (w 0x3ae53d800301c2 0x36c02582e10141 0x62453d889f116a 0x5641a580b70d42) (w 0xc44e804d1162 0x28462788ba8143 0x2302050c00314f6 0x72c4188b19032a))) (q (q (w 0x22ec1ca80e30202 0xd5c0508a4b189e 0x2dc075832107f6 0x227407088bf0696) (w 0xc026889f14f6 0x38618088728143 0x7632f8df10039 0x14a403c83a30ec9)) (q (w 0xc8406f83e90096 0x21041ab82b905c6 0x7445d83fb07fa 0x1a6c09b80a304fa) (w 0x22fc07288c109b2 0x212c458889f116a 0x540808b1901c6 0x1b1405b83d30326)))) (q (q (q (w 0x10c4064807b009a 0xd2c050800301c2 0x7669b858a8007 0x1ffc0cb893f15d5) (w 0x7ac0f6404d9a6e 0x6d40db819700aa 0x1b3c4fc405587f6 0xd2a064c3a30143)) (q (w 0x33b4080879f00a2 0x294025865d0d9e 0x26140588aeb038a 0x64c0b1816502c2) (w 0x7469b88b307a6 0x154001804d138e 0x2c14575404d8006 0x306c1c78b431a5e))) (q (q (w 0xf24279834a80a3 0x19444c284b911b2 0x280c0f4834a80ab 0x2c41e9819300aa) (w 0x313c4fe89850972 0x22cc46c81d11116 0x112c170804b0006 0x23640e8888b0402)) (q (w 0xfea02ac0031166 0x1544b783fd1baa 0x2b8402881751836 0x3fc0db805700c6) (w 0x744445808d0372 0xc459804d11b2 0x13cc0c8803680ab 0x271c025865d0696)))))) (q (q (q (q (q (w 0x65c0dc8c110132 0x1444c284b900aa 0x23640e8888b02ea 0x22cc1e98193009a) (w 0x1dc1a540378006 0x148c1a080de809b 0x6bc01785210d9e 0x34ca017c28b015e)) (q (w 0x196c0504055806e 0x35c0cc404d809a 0x854575406380d6 0xbb440c869700c6) (w 0x57405e406385ce 0x19444f481730f3e 0x12a41fd407793fa 0x40c1e9807702de))) (q (q (w 0x22cc500836511fa 0x290c05e40778016 0x2e44fc8ced0986 0x18c03b8007048e) (w 0xf4c51b8a0106ca 0x206447e81030572 0xbb4459804b05e6 0x134025400785ce)) (q (w 0x40c0038ac1130a 0xf4c0c983fd11fa 0x15401b80031166 0xdc53d803717d2) (w 0x1e0a480248007 0x9fc68382110069 0x154c025839906ae 0x4c4a28c4f07f6)))) (q (q (q (w 0xa046e6839b001a 0xd2c374896f12ba 0xc1e981930d9e 0x1c3c6708c42804b) (w 0x94001895d12de 0x1a012c0030dd2 0x824107874f029a 0x1f403c824d0492)) (q (w 0xa003c1011632 0xf400640358dd2 0x52a01bc115069a 0x6fc001810d00b2) (w 0xa141fe403d804a 0x54c09c404d806e 0x35dc5ef40558702 0x15400980750f16))) (q (q (w 0x13401e814b01d2 0xc0ce81a100ae 0x13601a8025037e 0x52a02bc38102a5) (w 0x1660df816d02d2 0xfe29a8115007d 0xff40a58e1f04a9 0x4ec222852109ea)) (q (w 0xfc01e80590522 0xc41485810a6a 0xfe0268025037e 0x51c1ee82890319) (w 0x168c29081990696 0x104c29a8cab088a 0x15c02240598822 0x940df800300b2))))) (q (q (q (q (w 0xf401f804d006a 0x137460680ac808b 0xba4018881880af 0x12c06d834a8063) (w 0x2c44fe80a9130a 0x27dc47e88190d2e 0x51401f8189124e 0x4ec52c84930332)) (q (w 0xff401881bf009a 0xf402281390702 0x16601280350006 0x2dc06f80f313a9) (w 0x2d404080570696 0xff40188059002a 0x8a421084930332 0x14d452c853b08ae))) (q (q (w 0xd5c1c083850a46 0xf402281390276 0xd401281bf0006 0xf601f804d0ac6) (w 0xa140cc807f0b81 0x6fc01a8037007e 0xff4001803d004a 0xc61778030806f)) (q (w 0xf600680110295 0x9401a803107f9 0x22640e6890a8063 0x50c506403f9406) (w 0xae46d085ab0176 0xff4363802101be 0x12c367834b0b7a 0xc400a80811636)))) (q (q (q (w 0xd5c38286c50452 0x3bc1fd8381007a 0xd40df8003006e 0x1b1c6d04015804a) (w 0x542de801b07fa 0xd40778381007a 0x940df80310e0a 0x56001803707f6)) (q (w 0x125414980fd15e9 0x141a5401b8462 0x27dc493818907d6 0xfc00d88fd130a) (w 0x6fc01a8037002a 0x941e981930006 0xd4593803113fa 0xff45ab8146800b))) (q (q (w 0xe0400280b50037 0xfec07c80350062 0x9400a803f037e 0xe8a002c003006e) (w 0xec43f180d91852 0xf4c0f7831f0d9e 0x15400940158096 0x117c00a402581ba)) (q (w 0x2b0c535805d00f6 0x2bc1a683fa802b 0x1740898025002a 0x2bd400acac314d6) (w 0x2dbc2c2801a8063 0xc400a80f103fe 0x1437483d30326 0x187200ac34b0006)))))))) (q (q (q (q (q (q (q (w 0x4c40ee884908a6 0x2cc0888afd0fba 0xfec037808b12a2 0xe6c49e807b1872) (w 0x1ba458d8c5b0b52 0x301a00dc0ab1702 0x9400d81851a1e 0x2c6c62d8d0d0a4a)) (q (w 0x44c1a5801502e2 0x1ba45618a6b00ba 0x1f8a00ac003000a 0xff436782b90746) (w 0x94576834b0dfa 0x306c2c7896f0096 0x64c37480151b22 0x17403d811307a6))) (q (q (w 0xc0028ac314d6 0x2cc09f8dac802b 0xb8c69d80891702 0xe8c025821b05aa) (w 0x2ba43f183fd0572 0x89c0c9807b03de 0x40200dc3d30702 0x368451c804b0406)) (q (w 0x1df415c82e905aa 0x4c012c3d307fa 0x1b3c2de801b1686 0x2b0c535805d00f6) (w 0xd41fd83810042 0xc00280150696 0x1b3c2de80248037 0x149a012c02100f6)))) (q (q (q (w 0x354c3be85db1852 0x2b0c02e807b07a6 0x2940258113127e 0xc62de86cf14d6) (w 0x2b0c018857b1765 0xfec012834c8063 0x965358ac302f2 0x1b3c57d83410231)) (q (w 0x24fc02580250062 0x8401a801b014a 0x29ac08980150696 0xf72001c003000a) (w 0x78c50140058106 0xd84002802f1132 0x1b4c362819303b6 0x2c0048003003e))) (q (q (w 0x24c686804b023e 0x6d41a580a70046 0x24c1bf811f1872 0x3240c940058006) (w 0x222c4ce82c70da6 0xc120804b00f6 0x1b3c538801e8017 0x1ec1d180158006)) (q (w 0x74c544401b8326 0xa41a5801f002a 0x6c168847f04d2 0x12c63c865d0012) (w 0x64c0018bd30482 0x354c002800b0da6 0x3434001837f1872 0x47c36280a70126))))) (q (q (q (q (w 0xc5a002c11f0372 0x6e400280030126 0x1b143764005823e 0x10ac068814108a2) (w 0x20a401c85350da6 0x32dc5628aab022a 0x149a005c0050006 0x1b3c36985bd19ca)) (q (w 0x40458c807d048e 0x1ec1f3816f04fe 0x12c32e80cf0572 0x31c04b88f7012a) (w 0xe45628a5900e6 0x140018aab196e 0x2c52c8073033e 0x1465b8aab158a))) (q (q (w 0x10ac5f8400b8006 0x1cc0388417001a 0x8ec3698386801b 0x3400ac0cf0d8a) (w 0x34409d814101f2 0x2aac08a80390016 0x140018cb7158a 0x34400a81408017)) (q (w 0x2aac08a80030072 0xc65b80050006 0xc65b4015800a 0x32010c0050037) (w 0x3440a0813b01f2 0x8408a8aab0072 0x2b140028003002a 0xe8a006c0050006)))) (q (q (q (w 0xd2c6ac8193016e 0xae402586cf0da6 0x31c067807b012a 0x2b14555803900e6) (w 0x2c002800314b2 0x140018cb7001a 0x360018aaa8017 0xe465b4015800a)) (q (w 0x560028003002a 0x14c16480270355 0x85c025801f0422 0x32c41c385e50476) (w 0x1b4c1a586c50326 0x35640a080d1096e 0x4ec07c80d50d9e 0x2b1465b8015022a))) (q (q (w 0x2c00180051556 0x4ec07c80d51aae 0x2b1465b8015022a 0x2c00180051556) (w 0x70c1f9899c802b 0x862f2818b02fe 0x84011c6cf1ab1 0x21463d86f50043)) (q (w 0x148c25b87191afa 0x123454085371962 0x2a2c47b80d51aae 0x296429d8aab0a62) (w 0x32dc00a8ac50016 0x212012c003000a 0x118c13f871b0042 0x3dc01285710a8a)))))) (q (q (q (q (q (w 0x123447b8d570342 0x3545458a81091e 0x14dc2988a591962 0x2aac00a85230a76) (w 0x2c25b8cb7158a 0x160018009000a 0x2627a81690ab5 0x140048d17038d)) (q (w 0x12a004c003158a 0xbf419483f3000e 0x694123844300ce 0x133461b8859034e) (w 0x1e1df83090ace 0x17e421480d508a1 0x1c327836d13fa 0x249c4fb88fd133a))) (q (q (w 0x32dc02187e5158a 0x1e00188f71556 0x197415680650095 0xe8c011400b8c9e) (w 0x12c03d82b9002b 0x35403280c7019e 0x2b1400281c700d6 0xc5558cb70086)) (q (w 0x5600180148043 0x1a2012c2c9003d 0x5403d8cfb04e2 0x2aac562806b004a) (w 0x2445e340158006 0xab400a804b05fa 0xc24003800b0042 0x140e3806b0fca)))) (q (q (q (w 0x2aac65b8043158a 0x158c0d1800311ee 0x20a42c08a590afa 0x24024834b196e) (w 0x2b1400281c702da 0x29646a540078006 0x2e08680ef1052 0x32dc0048581000e)) (q (w 0x1e0018aab158a 0x13d40b482bd0109 0x31fa004c003158a 0x240e3816d19aa) (w 0xc5628005000e 0x8ec28e8140800f 0x105c0088043018a 0x3dc07c850f14b2))) (q (q (w 0x5b4030846d08ba 0x71c2c1806b00b6 0x32dc002800918fe 0x1c0018aab158a) (w 0xae40a18d568013 0x31c06284b701aa 0x17a464084170086 0x1ac23b806108da)) (q (w 0xc5558ac5196e 0x6742c0800a802b 0x1400a81c701de 0xc5558ac5196e) (w 0x5b40b481c68017 0x2b1400380090016 0x30e2003c0050006 0x1e7461c40098226))))) (q (q (q (q (w 0xc575891b03c2 0x2e0038b63000a 0x2c00482fb062d 0x2baa004c0070006) (w 0x44c0d9808d03ca 0xc004854706fe 0x260038b63000a 0x5dc0b281e5180d)) (q (w 0xc0038b630012 0x446f4007800a 0x1b3c22785db003e 0x12c00186a90a6e) (w 0x4ec02186108003 0x2004c113000a 0x514027859b048e 0x68c025865d000e))) (q (q (w 0x30c40898d911ad6 0x374074809b0012 0x151c1bf8007030a 0x44c0dc834b0006) (w 0x68a000c0030a8e 0x30c432e834b09e6 0x23641de8a6b0136 0x35ac0a28001133a)) (q (w 0x44c1bf8d910096 0x44c0da80030a8e 0x6e2000c0030a8e 0xdfc0898001011a) (w 0x74000c0030a8e 0x12c2cd834a8013 0x51457781551092 0xc0da81b91a6e)))) (q (q (q (w 0x43698193000a 0x44c21a84fe8017 0x7bc2ed40158006 0x14c430884ed03e6) (w 0x61a010c413000a 0x540058021086a 0x2400080070006 0x52005c0011c0a)) (q (w 0x2400080219c0a 0x26005809b0372 0x11a005c0211821 0x8606380cb047a) (w 0x82012c1610645 0x3342c48cab0916 0x23403580250696 0x560028113002a))) (q (q (w 0x1b3c2ed8cbf0241 0x7cc00381011632 0x145c0865d03de 0x64c69b8d910096) (w 0x543a2800b0da6 0x7400080070012 0x34dc0fb40098002 0x44c5f98003000a)) (q (w 0x40048003062e 0x123c27783dc8003 0x17c2004c4150916 0x1032005ccc701d2) (w 0xf7200ac43f000a 0x355a004c00901d2 0xd840bd40218c9e 0x1b3c1a581930e32))))))) (q (q (q (q (q (q (w 0x14dc65885230da6 0x14c455580d50a76 0xc65b8a59091a 0x2aac06a80210002) (w 0x465b853111ee 0x196401140218006 0x96001800111ee 0x844025808f1985)) (q (w 0x35646588ab1040e 0x4043cf86cf0d8a 0x1b4c0c9834b0612 0x19a013c0031556) (w 0xf741b0852101fe 0xd2c36284db1962 0x1b4c0c98ac5000e 0x140e38025004e))) (q (q (w 0xc3f280150042 0x2420b40258002 0x1484021834b09da 0x84012810d198e) (w 0x2b1465b8007002a 0x2600180011556 0x122c0cd80e9083d 0x331c6a580c1082e)) (q (w 0x86077810d000a 0x8452c853b1a71 0x2aac5628cb701de 0xe82010c0010006) (w 0x31fc0c0871b01ee 0x31ec56280f30ad2 0x14dc2918007133a 0xd2c0018001196e)))) (q (q (q (w 0x23dc00480d5134a 0x123429d8aab0042 0xc0008cb714b2 0x12c0478720804b) (w 0x1b3c00f8521048e 0x64c1a583dd009e 0x71c01280150da6 0x3544d2864f0042)) (q (w 0x23dc3f28aab000a 0x244798007013e 0x320200ac0010006 0x6642b188090b2a) (w 0x2b14007806b0302 0x23dc0038c7b1556 0x2f7a007c0010006 0x1fc400781c709da))) (q (q (w 0x10cc2278ca30222 0x23cc003809f000a 0x32dc07c84150826 0x1b3c0008003158a) (w 0x2600480150696 0x31fc01d815b17fd 0x1e2a007c99d18f6 0x10840c081a10182)) (q (w 0x13c30f8247001e 0x7c42f281930816 0x20c43f886c51962 0x1f2c1a580870222) (w 0x23cc4ce809f134a 0x1f9425b8007000a 0x2a2c07c84d309aa 0x133c3678d59158a))))) (q (q (q (q (w 0x40048cb71556 0x108438d400f8006 0x6b430f869918fe 0x169c294840b1a02) (w 0x38c0c788311096 0x32c40f886bb0bca 0x73c47488ff158a 0x1b146ac82ad0c9a)) (q (w 0x5600186cf000a 0x81c29684390aa1 0x91c16682af0fd2 0x1334167818f064a) (w 0x27415c83f107e6 0x291402584490622 0x1e9c3628cb100a6 0x38c08588311096))) (q (q (w 0x23f44fe81590c9a 0x3c00a892713ee 0x2a2c27e86cf1ab2 0x31ec09684d509a6) (w 0xc65b8aab0fca 0x2425b8001000e 0x3e369876e8013 0x27433c82390c01)) (q (w 0x196c6ab804b05ca 0x9b431c40158c9a 0x13a00fc09d122e 0x30c19886b1028a) (w 0xd2c09e86d309da 0x71c4ad80f7082e 0x28f46ef8b9f0efe 0xad415b82dd048e)))) (q (q (q (w 0xc3f28ac5000a 0x24000800d013a 0x7c6ab8551040e 0x27425884b30832) (w 0x3400a810b0f4e 0x46ac8cb10012 0x332c1a5401f8006 0xd5c36981930422)) (q (w 0x8608680ef027a 0x1e7c5628005043a 0x356400680150202 0x12a012c04b0006) (w 0x1b4c00b40218042 0x32c64082b90f86 0x840e3806b03ea 0x1e7c00f804b004a))) (q (q (w 0x1400a81011632 0x1f945628009001a 0x5600180011ab2 0x10c117878b038d) (w 0xc56280150822 0x4004800d000a 0x91c2d78ce4802b 0x1ec20c85430baa)) (q (w 0x42c3d38a51195a 0x75a00bc2110cb6 0x5c64087c30ed2 0x2c6436981930422) (w 0x1f94025865b0202 0x14c420b80731ab2 0x2b14004800d0a6a 0x5e00080150006)))))) (q (q (q (q (q (w 0x5c04e852f0ae1 0x105c039800700da 0x2400685350a62 0x40018015158a) (w 0x360008003196e 0x267200ac0010035 0x5e34d80a301da 0x11bc0e38ddf193d)) (q (w 0x187c30a8c610c2e 0x17946808357002e 0x2b142278015000a 0x1c043884b18f6) (w 0x3447b8d590cb2 0x40018cb10d36 0x6e1358916802f 0x28c21283bf1339))) (q (q (w 0x6c6ab401f8d36 0x187c2278009002e 0x21c42c8c7f003e 0x3447b8d590cb2) (w 0x1f940038c7b1962 0xfa200bc0030002 0xe440948157001e 0x79c34584e1060a)) (q (w 0x16c4313862909d2 0x1d443958c810362 0x32c434d8659110e 0xbac6c6400f8006) (w 0x178c6ab867b05ca 0x5c29183e3053e 0x1a6c555844f0012 0x216400f800f0c3e)))) (q (q (q (w 0x21c4258c7f1962 0x3447b8d590cb2 0xc3f2800718f6 0x1d5c08e400f8002) (w 0x205c345869f0d3a 0x106c36981930612 0x16c431186250e86 0x42c3d385e51466)) (q (w 0x148200bc5c50cb2 0x71c6ef84330016 0x318430b846f0822 0x2aac56280050c2a) (w 0x5c303400b8006 0x5e32c85b108b6 0x140c29681230fcd 0x12ec25f817f07d2))) (q (q (w 0x102c4fb899d07e6 0x2c30f8c231552 0x4b42f280171902 0x20c46588c7b089e) (w 0x1d4439580871096 0x23dc6ac8659110e 0x5400187e5001e 0x355c0038001001a)) (q (w 0x181a005c0010006 0x32042d8845b0f2a 0x113c015863318ae 0x1964443872b18f6) (w 0x125a00bc8f71ab2 0x16c422d86070c3e 0x23dc32c8c7b1902 0x18ec5628aab00e6))))) (q (q (q (q (w 0x2c29a8a590842 0x221c395800f002e 0x2b1447b8d590cb2 0x2400080070006) (w 0x1b141f38015001a 0x9fc01640018d9e 0x600080030696 0x71c0b5825d0769)) (q (w 0x4002807101ce 0xc5558ac5196e 0x261da8000800f 0x22005c1170d19) (w 0x40018ac502d6 0x53c10880228013 0x32dc223800b0326 0x2e32b80031556))) (q (q (w 0x2c20b848b0e65 0xae411d813301f2 0x12c64080d3018e 0x984133805f178e) (w 0x440208009048e 0x32dc000816b06d6 0xd2c0018aab158a 0x8ec05f4009800e)) (q (w 0x66c00980410e96 0x59c08680ef06d6 0x40028009038e 0xc5558ac5196e) (w 0xc3c0194009800e 0x352c02084170026 0x1e2c0b3810d01de 0x1ac03981c714b2)))) (q (q (w 0x2b1455580070012 0x40028003196e 0x14409381b4800f 0xc2a3837f0226) (w 0x160008007000a 0xc5c00e81e1030d 0x1c0028d530486 0xc80030002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h16 h43 h94 h95 h97 h111 h112 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z907 82),(R Z4139 u112 112),(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z2697 u114 114)⟩,⟨⟨Z310,Z3903,Z310,Z310⟩,(R u82 Z1108 82),(R u34 Z1911 34),Z2920⟩,⟨⟨Z515,Z3975,Z515,Z515⟩,Z1236,(R u34 Z2125 34),(R u63 Z3139 63)⟩,⟨⟨Z667,(R Z4054 u43 43),Z667,Z667⟩,Z1437,Z2364,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3805,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z963,Z4163,Z963,Z963⟩,(R Z1770 u43 43),Z2755⟩,⟨⟨Z341,Z3921,Z341,Z341⟩,Z1151,Z1982,Z2971⟩,⟨⟨Z557,(R Z3995 u43 43),Z557,Z557⟩,Z1288,(R Z2218 u111 111),(R u63 Z3235 63)⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4073,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1467,(R u16 Z2439 16),Z3585⟩⟩,⟨⟨⟨Z184,Z3837,Z184,Z184⟩,(R u82 Z1010 82),(R u98 Z1827 98),Z2793⟩,⟨⟨Z392,Z3939,Z392,Z392⟩,Z1187,Z2019,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z616 u80 80),Z4017,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1349,Z2276,(R u63 Z3272 63)⟩,⟨⟨(R u16 Z780 16),Z4101,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1506,(R u34 (R u18 Z2551 18) 34),Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,Z1875,Z2871⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2070,(R Z3094 u59 59)⟩,⟨⟨Z646,Z4035,Z646,Z646⟩,Z1401,(R (R Z2328 u111 111) u125 125),Z3339⟩,⟨⟨(R u16 Z796 16),(R Z4120 u43 43),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u63 Z1568 63),(R Z2643 u119 119),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z4145,Z922,Z922⟩,(R u34 (R u1 Z1669 1) 34),Z2722⟩,⟨⟨Z319,Z3908,Z319,Z319⟩,(R u82 Z1121 82),(R u98 Z1937 98),(R Z2933 u59 59)⟩,⟨⟨(R Z534 u43 43),Z3979,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1248,(R u98 Z2151 98),Z3198⟩,⟨⟨Z671,Z4059,Z671,Z671⟩,Z1443,(R Z2376 u112 112),Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z4167,Z970,Z970⟩,Z1780,Z2762⟩,⟨⟨Z345,Z3925,Z345,Z345⟩,Z1158,Z1988,Z2990⟩,⟨⟨Z563,(R Z4000 u112 112),Z563,Z563⟩,(R u18 Z1303 18),Z2240,(R u63 Z3240 63)⟩,⟨⟨(R u16 Z729 16),Z4077,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1471,(R u16 Z2450 16),Z3593⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,Z1025,(R u98 Z1837 98),(R Z2805 u114 114)⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,Z1191,Z2028,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z624,Z4022,Z624,Z624⟩,(R Z1367 u59 59),Z2297,Z3318⟩,⟨⟨(R u16 Z784 16),Z4106,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1510,Z2594,Z3644⟩⟩,⟨⟨⟨Z244,Z3883,Z244,Z244⟩,Z1070,Z1882,Z2884⟩,⟨⟨(R u65 Z450 65),Z3961,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,(R Z2088 u43 43),(R u123 Z3105 123)⟩,⟨⟨Z651,Z4040,Z651,Z651⟩,Z1413,Z2332,Z3427⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4124 u112 112),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u63 Z1573 63),Z2654,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3791,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4155,Z935,Z935⟩,(R u98 Z1735 98),Z2736⟩,⟨⟨Z330,Z3913,Z330,Z330⟩,Z1133,(R u98 Z1948 98),(R u123 Z2942 123)⟩,⟨⟨Z544,Z3983,Z544,Z544⟩,Z1268,(R u98 Z2160 98),Z3220⟩,⟨⟨(R u16 Z687 16),Z4063,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1452,(R Z2381 u112 112),Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),Z1791,Z2778⟩,⟨⟨Z350,Z3930,Z350,Z350⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z2998⟩,⟨⟨(R u16 Z572 16),Z4007,(R u16 Z572 16),(R u16 Z572 16)⟩,(R u82 Z1316 82),Z2253,(R u63 (R Z3247 u59 59) 63)⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z4083,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2499,Z3603⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3861,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1039,Z1850,(R u63 Z2815 63)⟩,⟨⟨Z406,Z3947,Z406,Z406⟩,Z1202,Z2043,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z630,Z4026,Z630,Z630⟩,(R u123 Z1377 123),Z2307,Z3324⟩,⟨⟨(R u16 Z788 16),Z4111,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1516,(R Z2616 u59 59),Z3665⟩⟩,⟨⟨⟨Z287,Z3895,Z287,Z287⟩,Z1076,Z1892,Z2904⟩,⟨⟨Z489,Z3965,Z489,Z489⟩,Z1227,Z2097,(R u63 Z3125 63)⟩,⟨⟨Z656,Z4045,Z656,Z656⟩,Z1425,Z2339,Z3467⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4130,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u16 Z1620 16),Z2665,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z950,Z4159,Z950,Z950⟩,Z1746,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z334,Z3917,Z334,Z334⟩,Z1142,Z1958,Z2965⟩,⟨⟨Z550,Z3987,Z550,Z550⟩,Z1280,(R u123 Z2206 123),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4068 u43 43),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1456,(R u63 Z2396 63),Z3575⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,(R u82 Z1000 82),(R u34 Z1801 34),Z2783⟩,⟨⟨Z382,Z3935,Z382,Z382⟩,Z1182,Z2013,(R Z3012 u114 114)⟩,⟨⟨(R Z612 u80 80),Z4011,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u82 Z1329 82),Z2265,(R u63 Z3268 63)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z4093,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z1501,Z2525,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,Z1862,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z426 1),(R Z3952 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2056,Z3085⟩,⟨⟨Z634,Z4031,Z634,Z634⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3331⟩,⟨⟨(R u16 Z792 16),(R (R Z4115 u43 43) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,(R u63 Z1560 63),(R u123 Z2629 123),Z3683⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3899,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z498,(R Z3970 u43 43),Z498,Z498⟩,Z1232,(R Z2114 u97 97),(R u63 Z3135 63)⟩,⟨⟨Z660,Z4049,Z660,Z660⟩,Z1430,Z2354,Z3493⟩,⟨⟨(R u82 Z901 82),(R Z4135 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2679,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z910 82),(R Z4140 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114)⟩,⟨⟨Z314,Z3904,Z314,Z314⟩,(R u82 Z1109 82),(R u34 Z1922 34),Z2921⟩,⟨⟨Z518,Z3976,Z518,Z518⟩,Z1239,(R u34 Z2131 34),(R u63 Z3140 63)⟩,⟨⟨Z668,Z4055,Z668,Z668⟩,Z1438,Z2365,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3806,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z964,Z4164,Z964,Z964⟩,Z1777,Z2756⟩,⟨⟨Z342,Z3922,Z342,Z342⟩,Z1153,Z1983,Z2972⟩,⟨⟨Z559,(R Z3996 u43 43),Z559,Z559⟩,(R u18 Z1293 18),Z2223,(R u63 Z3236 63)⟩,⟨⟨Z724,Z4074,Z724,Z724⟩,Z1468,(R u16 Z2444 16),Z3586⟩⟩,⟨⟨⟨Z185,Z3840,Z185,Z185⟩,(R u82 Z1011 82),(R u98 Z1828 98),Z2794⟩,⟨⟨Z395,Z3940,Z395,Z395⟩,Z1188,Z2020,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z617 u80 80),Z4018,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1363 u59 59),Z2278,(R u63 Z3273 63)⟩,⟨⟨(R u16 Z781 16),(R Z4103 u43 43),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1507,(R u34 (R u18 Z2557 18) 34),Z3639⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z1877,Z2880⟩,⟨⟨(R u65 Z446 65),Z3958,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2083,(R Z3096 u59 59)⟩,⟨⟨Z647,Z4036,Z647,Z647⟩,Z1403,Z2329,Z3341⟩,⟨⟨(R u16 Z797 16),(R Z4121 u43 43),(R u16 Z797 16),(R u16 Z797 16)⟩,(R u63 Z1569 63),Z2647,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4149,Z924,Z924⟩,(R u34 Z1720 34),Z2724⟩,⟨⟨Z320,(R Z3909 u112 112),Z320,Z320⟩,Z1129,(R u98 Z1942 98),(R Z2934 u59 59)⟩,⟨⟨Z539,Z3980,Z539,Z539⟩,Z1251,(R u98 Z2152 98),Z3199⟩,⟨⟨(R u16 Z672 16),Z4060,(R u16 Z672 16),(R u16 Z672 16)⟩,Z1444,(R Z2377 u112 112),Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),Z1781,Z2767⟩,⟨⟨Z346,Z3926,Z346,Z346⟩,Z1161,Z1991,Z2992⟩,⟨⟨Z564,Z4003,Z564,Z564⟩,(R u18 Z1306 18),Z2242,(R u63 Z3244 63)⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,Z1473,(R u16 Z2453 16),Z3594⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3858,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,(R u98 Z1838 98),(R u63 Z2808 63)⟩,⟨⟨(R Z403 u80 80),Z3944,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1192,Z2031,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z625,(R Z4023 u43 43),Z625,Z625⟩,Z1370,Z2299,Z3319⟩,⟨⟨(R u16 Z785 16),Z4108,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1512,Z2597,Z3647⟩⟩,⟨⟨⟨Z275,Z3884,Z275,Z275⟩,Z1072,Z1886,Z2897⟩,⟨⟨(R u65 Z452 65),Z3962,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2091,(R u123 Z3106 123)⟩,⟨⟨Z652,(R Z4041 u112 112),Z652,Z652⟩,Z1420,Z2333,Z3428⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4127,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1606,Z2655,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4156,Z936,Z936⟩,(R u98 Z1736 98),Z2745⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,Z1136,(R u98 Z1949 98),(R u123 Z2952 123)⟩,⟨⟨Z545,Z3984,Z545,Z545⟩,Z1271,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z704,Z4064,Z704,Z704⟩,Z1453,(R u63 Z2385 63),Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),(R Z1795 u97 97),Z2779⟩,⟨⟨Z351,(R Z3931 u112 112),Z351,Z351⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z593,Z4008,Z593,Z593⟩,(R u82 Z1322 82),Z2257,(R u63 Z3265 63)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4085 u112 112),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2511,Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,Z1852,(R u63 Z2817 63)⟩,⟨⟨(R u1 Z417 1),Z3949,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1208,Z2044,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z631,Z4028,Z631,Z631⟩,(R u123 Z1387 123),Z2309,Z3325⟩,⟨⟨(R u16 Z789 16),Z4112,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1521,(R Z2619 u59 59),Z3670⟩⟩,⟨⟨⟨Z288,Z3896,Z288,Z288⟩,(R u18 Z1077 18),Z1893,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1228,Z2102,(R u63 Z3126 63)⟩,⟨⟨Z657,Z4046,Z657,Z657⟩,Z1426,Z2341,Z3488⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4131,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u16 Z1623 16),Z2670,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z4160,Z960,Z960⟩,Z1752,(R Z2751 u125 125)⟩,⟨⟨Z335,Z3918,Z335,Z335⟩,Z1145,Z1965,Z2966⟩,⟨⟨Z551,Z3988,Z551,Z551⟩,Z1282,(R u123 Z2210 123),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R Z719 u80 80),Z4069,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1457,(R u63 Z2398 63),Z3577⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,(R u82 Z1007 82),(R u34 Z1802 34),Z2787⟩,⟨⟨Z385,Z3936,Z385,Z385⟩,Z1184,Z2014,(R Z3013 u114 114)⟩,⟨⟨(R Z613 u80 80),Z4012,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u82 Z1334 82),Z2269,(R u63 Z3269 63)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4095,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1502,(R (R Z2537 u97 97) u114 114),Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,Z1866,(R u63 Z2824 63)⟩,⟨⟨Z429,Z3953,Z429,Z429⟩,Z1213,(R Z2058 u112 112),Z3086⟩,⟨⟨Z637,Z4032,Z637,Z637⟩,Z1398,(R Z2324 u111 111),Z3333⟩,⟨⟨(R u16 Z793 16),(R Z4116 u43 43),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u63 Z1562 63),(R u123 Z2634 123),Z3684⟩⟩,⟨⟨⟨Z300,Z3900,Z300,Z300⟩,(R u18 Z1089 18),(R Z1901 u97 97),(R Z2911 u128 128)⟩,⟨⟨(R Z509 u66 66),Z3971,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1233,(R Z2115 u97 97),(R u63 Z3136 63)⟩,⟨⟨Z663,Z4050,Z663,Z663⟩,Z1432,Z2361,Z3495⟩,⟨⟨(R u82 Z902 82),(R Z4136 u112 112),(R u82 Z902 82),(R u82 Z902 82)⟩,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2680,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z4141,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,(R u34 (R u1 Z1666 1) 34),Z2700⟩,⟨⟨Z316,Z3906,Z316,Z316⟩,(R u82 Z1114 82),(R u98 Z1932 98),Z2922⟩,⟨⟨Z524,Z3977,Z524,Z524⟩,Z1242,(R u98 Z2145 98),Z3177⟩,⟨⟨Z669,(R Z4056 u112 112),Z669,Z669⟩,Z1439,Z2374,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3809,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z965,Z4165,Z965,Z965⟩,Z1778,Z2757⟩,⟨⟨Z343,Z3923,Z343,Z343⟩,Z1154,Z1984,Z2977⟩,⟨⟨Z561,Z3998,Z561,Z561⟩,(R u18 Z1297 18),Z2235,(R u63 Z3238 63)⟩,⟨⟨(R u16 Z725 16),Z4075,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1469,Z2446,Z3589⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3841,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1829 98),(R Z2802 u114 114)⟩,⟨⟨(R Z400 u80 80),Z3941,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1189,Z2021,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z618,Z4019,Z618,Z618⟩,(R Z1364 u59 59),Z2280,(R u63 Z3274 63)⟩,⟨⟨(R u16 Z782 16),Z4104,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1508,(R u34 (R u18 Z2560 18) 34),Z3641⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,Z1880,Z2881⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R Z2085 u43 43),(R u123 Z3099 123)⟩,⟨⟨Z648,Z4038,Z648,Z648⟩,Z1404,Z2330,Z3403⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4122 u43 43),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u63 Z1571 63),Z2652,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4153,Z926,Z926⟩,(R u34 Z1723 34),Z2726⟩,⟨⟨Z328,Z3910,Z328,Z328⟩,Z1130,(R u98 Z1943 98),(R Z2935 u59 59)⟩,⟨⟨Z542,Z3981,Z542,Z542⟩,Z1262,(R u98 Z2154 98),Z3200⟩,⟨⟨(R u16 Z675 16),Z4061,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1445,(R Z2378 u112 112),Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z1789,Z2768⟩,⟨⟨Z347,Z3928,Z347,Z347⟩,Z1167,Z1997,Z2995⟩,⟨⟨Z565,Z4005,Z565,Z565⟩,(R u18 Z1308 18),(R Z2245 u43 43),(R u63 Z3245 63)⟩,⟨⟨Z750,Z4079,Z750,Z750⟩,Z1490,Z2456,Z3596⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3859,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1037,(R u98 Z1839 98),(R u63 Z2811 63)⟩,⟨⟨(R Z404 u80 80),Z3945,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1197,Z2040,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z626,Z4024,Z626,Z626⟩,(R u123 Z1371 123),Z2300,Z3320⟩,⟨⟨(R u16 Z786 16),Z4109,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1513,Z2598,Z3651⟩⟩,⟨⟨⟨Z277,Z3885,Z277,Z277⟩,Z1074,Z1887,Z2898⟩,⟨⟨Z455,Z3963,Z455,Z455⟩,Z1225,Z2094,Z3111⟩,⟨⟨Z653,Z4042,Z653,Z653⟩,Z1421,Z2336,Z3462⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4128,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1617,Z2656,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3793,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z941,Z4157,Z941,Z941⟩,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z332,Z3915,Z332,Z332⟩,Z1140,(R u98 Z1950 98),(R u123 Z2953 123)⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,Z1273,(R u123 Z2199 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z706,Z4065,Z706,Z706⟩,Z1454,(R u63 Z2390 63),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),(R Z1796 u97 97),Z2781⟩,⟨⟨Z352,Z3932,Z352,Z352⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u82 Z1323 82),Z2258,(R u63 Z3266 63)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z4087,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2512,Z3614⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1048,Z1854,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z421 1),(R Z3950 u43 43),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1210,Z2047,(R u123 Z3068 123)⟩,⟨⟨Z632,Z4029,Z632,Z632⟩,(R Z1388 u95 95),Z2311,Z3327⟩,⟨⟨(R u16 Z790 16),Z4113,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1526,(R Z2620 u59 59),Z3680⟩⟩,⟨⟨⟨Z293,Z3897,Z293,Z293⟩,(R u18 Z1081 18),Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,Z1229,Z2103,(R u63 Z3127 63)⟩,⟨⟨Z658,Z4047,Z658,Z658⟩,Z1427,Z2343,Z3489⟩,⟨⟨(R u18 Z890 18),Z4132,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1628,Z2673,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3801,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z961,Z4161,Z961,Z961⟩,Z1765,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z336,Z3919,Z336,Z336⟩,Z1148,Z1971,Z2968⟩,⟨⟨Z555,Z3991,Z555,Z555⟩,Z1283,(R u123 Z2212 123),(R u63 Z3232 63)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4070 u112 112),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1464,(R u63 Z2402 63),Z3578⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,(R u82 Z1008 82),(R u34 Z1813 34),Z2788⟩,⟨⟨Z386,Z3937,Z386,Z386⟩,Z1185,Z2016,(R Z3015 u114 114)⟩,⟨⟨(R Z614 u80 80),Z4014,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1341,(R Z2270 u112 112),(R u63 Z3270 63)⟩,⟨⟨(R u16 Z778 16),Z4097,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1503,(R (R Z2538 u97 97) u114 114),Z3632⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z1867,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z437 65),Z3955,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R Z2063 u112 112),(R Z3092 u59 59)⟩,⟨⟨Z638,Z4033,Z638,Z638⟩,Z1399,(R (R Z2325 u111 111) u125 125),Z3335⟩,⟨⟨(R u16 Z794 16),(R Z4118 u43 43),(R u16 Z794 16),(R u16 Z794 16)⟩,(R u63 Z1563 63),Z2636,Z3686⟩⟩,⟨⟨⟨Z308,Z3901,Z308,Z308⟩,(R u18 Z1094 18),(R Z1903 u97 97),Z2912⟩,⟨⟨(R Z510 u66 66),(R Z3972 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1234,Z2117,(R u63 Z3137 63)⟩,⟨⟨Z664,Z4051,Z664,Z664⟩,Z1433,Z2362,Z3496⟩,⟨⟨(R u82 Z903 82),(R Z4137 u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2690,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3774,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z917,Z4143,Z917,Z917⟩,(R u34 (R u1 Z1668 1) 34),Z2721⟩,⟨⟨Z317,(R Z3907 u43 43),Z317,Z317⟩,(R u82 Z1115 82),(R u98 Z1936 98),Z2932⟩,⟨⟨Z529,Z3978,Z529,Z529⟩,Z1247,(R u98 Z2148 98),Z3194⟩,⟨⟨Z670,Z4057,Z670,Z670⟩,Z1442,Z2375,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,Z4166,Z967,Z967⟩,Z1779,Z2761⟩,⟨⟨Z344,Z3924,Z344,Z344⟩,Z1155,Z1985,Z2978⟩,⟨⟨Z562,(R Z3999 u112 112),Z562,Z562⟩,(R u18 Z1299 18),Z2236,(R u63 Z3239 63)⟩,⟨⟨(R u16 Z726 16),Z4076,(R u16 Z726 16),(R u16 Z726 16)⟩,Z1470,(R u16 Z2448 16),Z3591⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3847,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,(R u98 Z1836 98),(R Z2804 u114 114)⟩,⟨⟨(R Z401 u80 80),Z3942,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1190,Z2025,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z621,Z4020,Z621,Z621⟩,(R Z1366 u59 59),Z2281,Z3317⟩,⟨⟨(R u16 Z783 16),(R Z4105 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1509,(R u34 (R u18 Z2561 18) 34),Z3642⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z1881,Z2883⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R Z2086 u43 43),(R u123 Z3101 123)⟩,⟨⟨Z650,(R Z4039 u43 43),Z650,Z650⟩,Z1412,Z2331,Z3422⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4123 u43 43),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u63 Z1572 63),Z2653,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4154,Z934,Z934⟩,(R u34 (R Z1729 u2 2) 34),Z2732⟩,⟨⟨Z329,Z3912,Z329,Z329⟩,Z1132,(R u98 Z1944 98),(R Z2938 u59 59)⟩,⟨⟨Z543,Z3982,Z543,Z543⟩,Z1267,(R u98 Z2157 98),Z3201⟩,⟨⟨(R u16 Z684 16),Z4062,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1447,(R Z2379 u112 112),Z3543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),Z1790,Z2776⟩,⟨⟨Z349,(R Z3929 u43 43),Z349,Z349⟩,(R Z1176 u95 95),(R (R Z2005 u111 111) u119 119),Z2997⟩,⟨⟨(R u16 Z571 16),Z4006,(R u16 Z571 16),(R u16 Z571 16)⟩,Z1311,Z2252,(R u63 Z3246 63)⟩,⟨⟨Z761,(R Z4081 u43 43),Z761,Z761⟩,(R (R Z1494 u94 94) u95 95),Z2488,Z3598⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R u98 Z1840 98),(R u63 Z2814 63)⟩,⟨⟨(R Z405 u80 80),Z3946,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1200,Z2041,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z628,(R Z4025 u112 112),Z628,Z628⟩,(R u123 Z1376 123),Z2302,Z3323⟩,⟨⟨(R u16 Z787 16),Z4110,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1515,(R Z2615 u59 59),Z3661⟩⟩,⟨⟨⟨Z281,Z3886,Z281,Z281⟩,Z1075,Z1888,Z2901⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,Z1226,Z2096,(R Z3123 u128 128)⟩,⟨⟨Z654,Z4044,Z654,Z654⟩,Z1423,Z2338,Z3465⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4129,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u16 Z1618 16),Z2664,Z3738⟩⟩⟩,⟨⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z949,Z4158,Z949,Z949⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z333,Z3916,Z333,Z333⟩,Z1141,Z1955,(R Z2963 u125 125)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,Z1274,(R u123 Z2204 123),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z715,Z4067,Z715,Z715⟩,Z1455,(R u63 Z2392 63),Z3574⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,(R u82 Z999 82),Z1799,Z2782⟩,⟨⟨Z353,Z3934,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),Z2011,Z3010⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,(R u82 Z1328 82),Z2259,(R u63 Z3267 63)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4091,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,(R (R Z1499 u95 95) u125 125),Z2513,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,Z1855,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z424 1),Z3951,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,Z2053,Z3071⟩,⟨⟨Z633,Z4030,Z633,Z633⟩,Z1394,Z2320,Z3328⟩,⟨⟨(R u16 Z791 16),(R Z4114 u43 43),(R u16 Z791 16),(R u16 Z791 16)⟩,(R u63 Z1557 63),(R u123 Z2622 123),Z3682⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3898,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),Z1898,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,Z1231,Z2109,(R u63 Z3128 63)⟩,⟨⟨Z659,Z4048,Z659,Z659⟩,Z1428,Z2345,Z3491⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R Z4133 u112 112),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R (R Z1653 u80 80) u94 94) u95 95),Z2678,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3803,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z962,Z4162,Z962,Z962⟩,(R Z1768 u43 43),Z2753⟩,⟨⟨Z340,Z3920,Z340,Z340⟩,Z1150,Z1979,Z2969⟩,⟨⟨Z556,Z3994,Z556,Z556⟩,Z1285,(R u123 Z2216 123),(R u63 Z3234 63)⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4071,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1465,Z2436,Z3579⟩⟩,⟨⟨⟨Z176,Z3835,Z176,Z176⟩,(R u82 Z1009 82),(R u98 Z1826 98),Z2789⟩,⟨⟨Z391,Z3938,Z391,Z391⟩,Z1186,Z2017,(R Z3016 u114 114)⟩,⟨⟨Z615,Z4016,Z615,Z615⟩,Z1343,(R Z2274 u112 112),(R u63 Z3271 63)⟩,⟨⟨(R u16 Z779 16),Z4099,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1504,(R (R Z2539 u97 97) u114 114),Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z1874,Z2859⟩,⟨⟨(R u65 Z440 65),Z3956,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2064,(R Z3093 u59 59)⟩,⟨⟨Z645,Z4034,Z645,Z645⟩,Z1400,(R (R Z2326 u111 111) u125 125),Z3337⟩,⟨⟨(R u16 Z795 16),(R Z4119 u43 43),(R u16 Z795 16),(R u16 Z795 16)⟩,(R u63 Z1566 63),(R u123 Z2640 123),Z3697⟩⟩,⟨⟨⟨Z309,Z3902,Z309,Z309⟩,(R u82 Z1103 82),(R u34 Z1910 34),Z2917⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1235,(R u34 Z2119 34),(R u63 Z3138 63)⟩,⟨⟨Z665,Z4053,Z665,Z665⟩,Z1436,Z2363,Z3498⟩,⟨⟨(R u82 Z906 82),(R Z4138 u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2691,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
