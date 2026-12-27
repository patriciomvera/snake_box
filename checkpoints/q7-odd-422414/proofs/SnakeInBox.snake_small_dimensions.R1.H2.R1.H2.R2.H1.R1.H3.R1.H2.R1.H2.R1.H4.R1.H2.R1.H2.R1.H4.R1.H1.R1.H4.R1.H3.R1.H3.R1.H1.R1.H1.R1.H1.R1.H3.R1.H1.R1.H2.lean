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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 10604027934) (lf 548875) (lf 548875)) (lf 11879653513) (lf 14832738507) (lf 112434676557187076642734132)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849709) (lf 14564368595) (lf 14093889000143992897598)) (node (lf 118209782161559) (lf 66524816023605) (lf 16980353237) (lf 3408207)) (node (lf 1302559) (lf 4362575929) (lf 129207851638955) (lf 86871082516496))) (node (node (node (lf 10134560903) (lf 1753123) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 100949364644900102929432590) (lf 1990839)) (node (node (lf 7600842271574581174406) (lf 15704342595) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 32439284441139) (lf 972895731106496662) (lf 3514795)) (node (lf 101715094462601) (lf 9150449853405433594024) (lf 14765719760) (lf 3408231)) (node (lf 2080579601) (lf 14228750536) (lf 139104127639725) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 14362722350) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 114912858316945) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 15705227370) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 14564270233) (lf 3457327)) (node (lf 32437673615379) (lf 102816351084699) (lf 57731273482279) (lf 3482023)) (node (lf 1384611) (lf 5436416071) (lf 7449731119) (lf 131951596797976))) (node (node (node (lf 112710479093899) (lf 128655075131446) (lf 112710479093899) (lf 112710479093899)) (lf 96768768688294) (lf 63228026183699) (lf 114852675792889672121417788)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835849238) (lf 990912328639266970) (lf 3309885)) (node (lf 120407194820747) (lf 68723570810909) (lf 66528037642313) (lf 3219847)) (node (lf 127005875364007) (lf 50033081278475) (lf 64329148424243) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 133051511095326) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 15906513101) (lf 139104933028021)) (node (node (lf 113811198713999) (lf 12885729344) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 14832836821) (lf 8658034801)) (node (lf 118208171532423) (lf 106115288719541) (lf 16980353181) (lf 3293523)) (node (lf 52228882915343) (lf 1581240) (lf 129758144315562) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 15704809578) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 114912858267791) (lf 1117025763931635894)) (node (node (lf 114908697059465) (lf 16912449603) (lf 114908697059465) (lf 114908697059465)) (lf 63225878470707) (lf 14564384981) (lf 3440927)) (node (lf 119309428007049) (lf 1531963) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 4362313753) (lf 12027628456416746422278) (lf 1080994218401956012) (lf 10939990040))) (node (node (node (lf 9597722763) (lf 128654538260526) (lf 9597722763) (lf 9597722763)) (lf 34637770743847) (lf 14027448465) (lf 8389615675)) (node (node (lf 10403094675) (lf 16913186940) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 1794139) (lf 3359031)) (node (lf 50031738707979) (lf 12550750362) (lf 13208364209366475784230) (lf 3424627)) (node (lf 1482921) (lf 14564270279) (lf 111225898279995991999184944) (lf 86871887822876))) (node (node (node (lf 25839664226315) (lf 138550679928886) (lf 25839664226315) (lf 25839664226315)) (lf 1450033) (lf 133605361361107) (lf 16980476124)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 12416639143) (lf 1810525) (lf 3408193)) (node (lf 8043492070650799079562) (lf 4362592315) (lf 132506789404873) (lf 3441021)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 13651140116928103333938) (lf 136349911810076)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 32438747488267) (lf 15906480269) (lf 1117027414004367540)) (node (node (lf 96217938911367) (lf 133053792796736) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 14832803989) (lf 3187075)) (node (lf 7896026205551489900690) (lf 136902151184567) (lf 6376087631) (lf 3473755)) (node (lf 87421510402190) (lf 581699) (lf 68727060930667) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 114363102478478) (lf 13872528070710125199448)) (node (node (lf 792713258540826760) (lf 128656685744206) (lf 792713258540826760) (lf 792713258540826760)) (lf 102816619602099) (lf 16711885015) (lf 3195173)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 133056343859362) (lf 3391851)) (node (lf 352291) (lf 113812943986823) (lf 7584211047) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 91276186993368266130636814) (lf 132505178579089) (lf 8255266907)) (node (node (lf 12013723795) (lf 133055537627226) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 104576584825608357357961242) (lf 3506487)) (node (lf 120407194837147) (lf 35738222026781) (lf 1044962122311188646) (lf 3342709)) (node (lf 30239724216359) (lf 15638077641) (lf 132507057660081) (lf 100066027552796))) (node (node (node (lf 43432789811215) (lf 14362820666) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622121) (lf 981902380739747986) (lf 1056863)) (node (node (lf 30238650327047) (lf 136355683172466) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 68725718605853) (lf 3547567)) (node (lf 121506572230805) (lf 4228341815) (lf 1925227) (lf 3383707)) (node (lf 3825541159) (lf 129206509461643) (lf 2007157) (lf 95668115193886)))) (node (node (node (node (lf 2617434119) (lf 12885426211) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 43435743043599) (lf 2040023)) (node (node (lf 6420178585566483398790) (lf 1753155) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607889) (lf 14564384919) (lf 3350935)) (node (lf 3825410071) (lf 136902151184565) (lf 14765719760) (lf 3162467)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 68727060930605) (lf 128652524994576))) (node (node (node (lf 110512261243017) (lf 102266258800686) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 62127843434573) (lf 16712114393)) (node (node (lf 936845489248239752) (lf 138552290541646) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213631667) (lf 16711885013) (lf 3162411)) (node (lf 32437673631771) (lf 94905178124558541550665770) (lf 893029) (lf 3375473)) (node (lf 1400995) (lf 127007486173319) (lf 7449960527) (lf 119856968712216))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 91277957943849737030778894) (lf 16174948497) (lf 68726792364093)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 121510733439131) (lf 3391803)) (node (lf 120409073885339) (lf 33539064438813) (lf 62129454243881) (lf 3449251)) (node (lf 56628540203047) (lf 15638012041) (lf 132506722107568) (lf 113260167282716))) (node (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 5973385299) (lf 1007679)) (node (lf 87421443301511) (lf 35737953558553) (lf 14832853149) (lf 3342661)) (node (lf 990878240020267148) (lf 4228309023) (lf 109412288176133265261609002) (lf 3506559)) (node (lf 11879653543) (lf 1053962173263995018) (lf 64329148440629) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454441230366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 15906480331) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 113262583201856) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 14832804051) (lf 8658067577)) (node (lf 100615985488019) (lf 66524816023593) (lf 14832803997) (lf 3440975)) (node (lf 2080595991) (lf 96718788228421268288241712) (lf 129758144512202) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 1753251) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 100949364644899552838074382) (lf 1892567)) (node (node (lf 7600842271574514024582) (lf 16107044931) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 63225610018867) (lf 1777753) (lf 3547567)) (node (lf 119307280507017) (lf 9150449853405433594008) (lf 1859683) (lf 3424615)) (node (lf 4362330137) (lf 1630279) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 14027448521) (lf 8389615731)) (node (node (lf 5570256915) (lf 16107880560) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 16711884953) (lf 3506479)) (node (lf 32437673615371) (lf 102816283967642) (lf 13208364209916567371846) (lf 3539313)) (node (lf 1417379) (lf 5973352521) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 131953610063926) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688270) (lf 12470404363979179180050) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579116744491030) (lf 120960977617050) (lf 3326269)) (node (lf 120409073901723) (lf 68723570745373) (lf 66528037642281) (lf 3375485)) (node (lf 127005338427527) (lf 58829174300683) (lf 13651140117479000129618) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 136350046027806) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 14027432077) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 126456722931776) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849681) (lf 16443449557) (lf 8658034753)) (node (lf 118209782210711) (lf 101717107974297) (lf 139103053717661) (lf 3342675)) (node (lf 52228882882575) (lf 1581232) (lf 1062978719843958954) (lf 102264245534736))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 113813078204559) (lf 2039929)) (node (node (lf 114910844559503) (lf 14362984526) (lf 114910844559503) (lf 114910844559503)) (lf 63225610002451) (lf 136903762043093) (lf 3490079)) (node (lf 828746454143238280) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 4362313745) (lf 12027736542807803314182) (lf 1135037413930401964) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 131953073193006) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 132505178595473) (lf 8255332459)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 52233044189267) (lf 3408183)) (node (lf 87421711769747) (lf 102816283967642) (lf 15504007335) (lf 3473779)) (node (lf 1482925) (lf 15638012103) (lf 111225898279995991998988336) (lf 10469269532))) (node (node (node (lf 25839664226311) (lf 105565599039546) (lf 25839664226311) (lf 25839664226311)) (lf 35737416622125) (lf 120410819158163) (lf 139104597410012)) (node (node (lf 30238247673875) (lf 133057014022256) (lf 30238247673875) (lf 30238247673875)) (lf 12416639127) (lf 68725718605909) (lf 3440961)) (node (lf 8043618171440365453450) (lf 4362592311) (lf 1117024664621465768) (lf 3473789)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 134706483716307) (lf 138548935098396)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 1695823) (lf 1135041812513849524)) (node (node (lf 113810124955783) (lf 136352327729216) (lf 113810124955783) (lf 113810124955783)) (lf 106114751733905) (lf 9003002018649834406036) (lf 3195139)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 6376087583) (lf 3490139)) (node (lf 10671571094) (lf 614467) (lf 62129722712141) (lf 14362476560))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 114363102445710) (lf 13872528070710125199416)) (node (node (lf 936828446616682632) (lf 131955220676686) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816485367955) (lf 14564384921) (lf 3309861)) (node (lf 972878684850667656) (lf 67624059232299) (lf 133056612294818) (lf 3441003)) (node (lf 417827) (lf 118210990497927) (lf 7584211023) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 91277957943850287122169894) (lf 16174948553) (lf 8255266875)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 104576584825608357357895706) (lf 3522871)) (node (lf 102814874558611) (lf 68723839311931) (lf 1908841) (lf 3375481)) (node (lf 56628003282983) (lf 14027399305) (lf 132506990739664) (lf 102265050841116))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 1089988771796639890) (lf 1056831)) (node (node (lf 10256524826167014998022) (lf 138554706460786) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737953558581) (lf 14832853205) (lf 3178821)) (node (lf 121506572230797) (lf 4228341807) (lf 59930565173291) (lf 3408255)) (node (lf 3825606697) (lf 129207314768011) (lf 68727597867123) (lf 100066161770526)))) (node (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 52232104501263) (lf 2039991)) (node (node (lf 7600770206283894702214) (lf 14630469699) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8855234388183685070992) (lf 14430134471) (lf 3416479)) (node (lf 5972893719) (lf 106115288604825) (lf 1802456) (lf 3309923)) (node (lf 2080612377) (lf 1679561) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 62127843434513) (lf 16712114361)) (node (node (lf 1204243) (lf 14631485530) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 14564368537) (lf 3359023)) (node (lf 50029859676187) (lf 94905178124558541550665754) (lf 958565) (lf 3408241)) (node (lf 1466531) (lf 1035941177416278150) (lf 7449960495) (lf 10201374744))) (node (node (node (lf 86321394720907) (lf 14362787894) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 8855378520966094717072) (lf 114852675792889672658419804)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 121510733373595) (lf 3440955)) (node (lf 102815008776339) (lf 68723570860077) (lf 66527500755017) (lf 3473785)) (node (lf 56628003266567) (lf 1663051) (lf 1085497268139327664) (lf 14362574876))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446953) (lf 6241820755) (lf 909407)) (node (lf 100615985504407) (lf 66524816023607) (lf 139103053766869) (lf 3211591)) (node (lf 120956816408724) (lf 4228243487) (lf 109412288176133265261412394) (lf 3539327)) (node (lf 12416524455) (lf 1679437) (lf 68727597867093) (lf 113260301500446))))) (node (node (node (node (node (lf 1138823) (lf 128653464518686) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 13758980237) (lf 139104664576213)) (node (node (lf 96217938927759) (lf 14362869824) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 16443416787) (lf 8658067569)) (node (lf 118208171532435) (lf 66524816023577) (lf 16980353229) (lf 3457359)) (node (lf 2080563215) (lf 12953518256) (lf 129758144512170) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 14631067738) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 114912858300615) (lf 1892535)) (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 66526426865689) (lf 3383707)) (node (lf 119309428007063) (lf 9150418326558640242840) (lf 63229100089443) (lf 3457383)) (node (lf 4362330129) (lf 56630151028807) (lf 139104396091565) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 132505178595529) (lf 8389615723)) (node (node (lf 5570453523) (lf 16242098290) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 136903761928345) (lf 3522863)) (node (lf 50031738740763) (lf 12550815914) (lf 13208364209916567371814) (lf 3359091)) (node (lf 1482915) (lf 7047159881) (lf 62129722695761) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 133053121708086) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768655502) (lf 120410953392339) (lf 16980541676)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957911) (lf 120960977551514) (lf 3350935)) (node (lf 120409073868947) (lf 95507501207548606221221916) (lf 108807456308923179341512744) (lf 3391869)) (node (lf 127005875298439) (lf 120410416455883) (lf 13651140117479000129586) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 15906611405) (lf 1135043461982863572)) (node (node (lf 113810124955787) (lf 128655746220096) (lf 113810124955787) (lf 113810124955787)) (lf 106114751766673) (lf 14564368533) (lf 8657969217)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 139103053652125) (lf 3359067)) (node (lf 86441664369572064459407374) (lf 12953518256) (lf 129207784521898) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 8633913990596238000266) (lf 114363102478534) (lf 66528306077753)) (node (node (lf 114910844559501) (lf 119860592590926) (lf 114910844559501) (lf 114910844559501)) (lf 63225878437907) (lf 119311441764505) (lf 3522847)) (node (lf 972861642219094152) (lf 33539064487963) (lf 133606435250403) (lf 3342697)) (node (lf 4362280977) (lf 118211393167559) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 61026049810471) (lf 16174948557) (lf 8255332443)) (node (node (lf 14161191059) (lf 128657491050586) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 52233044189211) (lf 3424567)) (node (lf 87421711769739) (lf 35738222026805) (lf 127008828350631) (lf 3506547)) (node (lf 98967590600866) (lf 13490512009) (lf 111225898279995991730552880) (lf 10940022812))) (node (node (node (lf 43431850270727) (lf 12482797626) (lf 43431850270727) (lf 43431850270727)) (lf 26941189365777) (lf 133605361377491) (lf 1056891)) (node (node (lf 30238650343447) (lf 136355548954736) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 51133398294557) (lf 3473729)) (node (lf 8043618172539877081226) (lf 4362592303) (lf 1117020816129196200) (lf 3539325)) (node (lf 1384489) (lf 129207314800843) (lf 16309313715) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 44535523106831) (lf 2040051)) (node (node (lf 113811198697607) (lf 138551351017536) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607913) (lf 14564384979) (lf 3293443)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 6375989279) (lf 3318163)) (node (lf 10671571086) (lf 680003) (lf 68726792478765) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 113813011087502) (lf 13872528070710125068344)) (node (node (lf 936845489248256140) (lf 133054732320846) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213615283) (lf 136903762043081) (lf 3326245)) (node (lf 972878684850651272) (lf 32439015923739) (lf 827491) (lf 3457387)) (node (lf 811043) (lf 127008023109831) (lf 7584210991) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 91277957943850287122169870) (lf 14027399313) (lf 8255135803)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 104576584825607806998102042) (lf 3211577)) (node (lf 102814874558603) (lf 33539064504349) (lf 66528037642343) (lf 3408249)) (node (lf 56628540153895) (lf 15638143177) (lf 132506990739632) (lf 105563585773596))) (node (node (node (lf 25840603750411) (lf 126456320278586) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622097) (lf 1089990970819895442) (lf 1007727)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136309) (lf 14832853197) (lf 3195205)) (node (lf 121506572181645) (lf 4228341791) (lf 61030076801067) (lf 3441023)) (node (lf 7046832169) (lf 981897982156300426) (lf 66528306159701) (lf 102265185058846)))) (node (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 100949364644900102929465414) (lf 1990887)) (node (node (lf 7600842263877932630150) (lf 827459) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8855301943827363070096) (lf 14430134423) (lf 3449251)) (node (lf 101715094462613) (lf 136902151184553) (lf 1802448) (lf 3342691)) (node (lf 2080612369) (lf 1745097) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 14027448525) (lf 16712016089)) (node (node (lf 1812127763) (lf 1753189) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3408175)) (node (lf 32437539397651) (lf 94905178124558541550600218) (lf 1892455) (lf 3441009)) (node (lf 1859747) (lf 1035945575462789254) (lf 7449927759) (lf 126454038577176))) (node (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510351) (lf 1728595) (lf 114852675792889672658419772)) (node (node (lf 99516071190675) (lf 133056342933606) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835947558) (lf 120410684874907) (lf 3473723)) (node (lf 120407194820755) (lf 68723570860061) (lf 66527500754985) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 7852433491) (lf 909375)) (node (lf 118208171548823) (lf 66524279136297) (lf 139103053766861) (lf 3342663)) (node (lf 120956816408716) (lf 1581121) (lf 109412288176132714901618730) (lf 83572547584016)) (node (lf 15637749927) (lf 6241787981) (lf 68727597867061) (lf 14362591262))))) (node (node (node (node (node (lf 1204359) (lf 131951999451166) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 14832771277) (lf 139104664576181)) (node (node (lf 113810124972175) (lf 119859653066816) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 14295916693) (lf 8658067521)) (node (lf 100615985488007) (lf 94298575369917379513745432) (lf 14832738461) (lf 3490127)) (node (lf 17044242358287) (lf 12953518256) (lf 1062978719843958954) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 114912858300559) (lf 1761463)) (node (node (lf 97316511015053) (lf 16643981379) (lf 97316511015053) (lf 97316511015053)) (lf 32439284424723) (lf 66526426767385) (lf 3293463)) (node (lf 119309428007061) (lf 9150449853405433495704) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 1946361873) (lf 56630151012359) (lf 139104127393965) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 61026184060967) (lf 16174948559) (lf 8389615707)) (node (node (lf 10134659219) (lf 16644751480) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 9150562459341049888920) (lf 3309875)) (node (lf 50031738707987) (lf 12550815898) (lf 13208364209916567142438) (lf 3391859)) (node (lf 1417385) (lf 14027399367) (lf 111225898279995991999184976) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 118211795902611) (lf 16980541660)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639155) (lf 120410617757850) (lf 3375425)) (node (lf 120409073868939) (lf 95509714830349899516968988) (lf 136905372803303) (lf 3416479)) (node (lf 8486322024707362447522) (lf 129206509478091) (lf 13651140117478999998514) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 14832738445) (lf 1135043461982863540)) (node (node (lf 113811198697611) (lf 131954281152576) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607917) (lf 16443482325) (lf 3162371)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 9298154428528259072156) (lf 3391835)) (node (lf 87421577519247) (lf 12953518256) (lf 1941613) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 936862535504150670) (lf 66527500640313)) (node (node (lf 114910844559497) (lf 126457662455886) (lf 114910844559497) (lf 114910844559497)) (lf 92484965266054652776169490) (lf 14564384969) (lf 3178789)) (node (lf 972878684850667668) (lf 67624059232307) (lf 128658297348258) (lf 3359083)) (node (lf 319523) (lf 127007486189767) (lf 7584211051) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 61026049810447) (lf 14027432081) (lf 8255332411)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 52232909905947) (lf 3473719)) (node (lf 102815008792731) (lf 35738222026797) (lf 15503777959) (lf 3539315)) (node (lf 1368103) (lf 14564335817) (lf 132507057856689) (lf 95667980976156))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688749) (lf 120410953375891) (lf 1056879)) (node (node (lf 30238650327059) (lf 138554572243056) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 51133398229021) (lf 3522881)) (node (lf 1286173) (lf 4362592287) (lf 1117024664621220008) (lf 3359103)) (node (lf 3288670247) (lf 120410416439435) (lf 1099011914909499570) (lf 10940039198)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 90067113590792198824411146) (lf 52232104534087) (lf 2040039)) (node (node (lf 113811198828687) (lf 13825065027) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 14564384967) (lf 3326211)) (node (lf 1253401) (lf 106115288703129) (lf 14832836817) (lf 3514795)) (node (lf 10671538318) (lf 811075) (lf 68727060930637) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 1712209) (lf 13872528070709319761976)) (node (node (lf 936845489248256136) (lf 136353267253326) (lf 936845489248256136) (lf 936845489248256136)) (lf 102816619585683) (lf 119311441666201) (lf 3162407)) (node (lf 1269787) (lf 67623924949035) (lf 860261) (lf 3539307)) (node (lf 1368227) (lf 118211393151111) (lf 7449960551) (lf 14362542104))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 91277957943850287122137102) (lf 132505178546321) (lf 2072701)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 121510733439179) (lf 3359035)) (node (lf 120407060603019) (lf 68723570860085) (lf 62129454243913) (lf 3424633)) (node (lf 30239724199943) (lf 14564270217) (lf 132506990543024) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446959) (lf 1744981) (lf 1007711)) (node (lf 118207768879251) (lf 35737953558569) (lf 16980353243) (lf 3293509)) (node (lf 86321998758028) (lf 4228309039) (lf 109412288176133265261609034) (lf 3473791)) (node (lf 7046897705) (lf 1053955576194228362) (lf 66528306159669) (lf 105563719991326)))) (node (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 100949364644900102929465358) (lf 1990871)) (node (node (lf 7600842271574581174410) (lf 15435874371) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1466419) (lf 14430036119) (lf 3482023)) (node (lf 119307280507029) (lf 136902151184537) (lf 1769680) (lf 3359079)) (node (lf 4362330141) (lf 1745101) (lf 139104127639757) (lf 136349106503696))) (node (node (node (lf 900812294652559497) (lf 113261375242286) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 132505178595533) (lf 136905641107641)) (node (node (lf 5570224147) (lf 15436791910) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 16711885001) (lf 3440943)) (node (lf 50031738724379) (lf 94905178124557991190806554) (lf 57731273482311) (lf 3457393)) (node (lf 10773348927599370633250) (lf 1646665) (lf 7449927727) (lf 128653061865496))) (node (node (node (lf 95118293049483) (lf 126456051843126) (lf 95118293049483) (lf 95118293049483)) (lf 97318524477583) (lf 63228026200147) (lf 114852675792889672658288700)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947542) (lf 120960977617098) (lf 3522875)) (node (lf 102815008776331) (lf 68723839311901) (lf 57731273269289) (lf 3187075)) (node (lf 100617059360903) (lf 58829979639883) (lf 67627817787491) (lf 10469810204))) (node (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 106114751783085) (lf 7852466261) (lf 778303)) (node (lf 118207768879239) (lf 66524279136281) (lf 139103053766813) (lf 3359055)) (node (lf 120956816359564) (lf 35738222010417) (lf 130307900334283) (lf 85771570872336)) (node (lf 12416589993) (lf 14027432139) (lf 112434676543674628493180980) (lf 119857371365406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de13c827d1075 0x23dc3c382770f19 0x16c42d988ae91ef 0x23ee1e783a091f3) (w 0x211a47ec8f70b99 0x212a47fc8db0b6a 0x23fe47f85b10b7e 0x1afa480c7710e3d)) (q (w 0x1dc437349038eb2 0x11062208430920b 0x1d5a377c6a30ddd 0x1d6439e49078eb2) (w 0x18cc2e689098eae 0x243625b83a09217 0x20da487c7710d75 0x18c2488c36d06d6))) (q (q (w 0x1dbc34049138aaa 0x1dc43a949158d4a 0x1a743ab8634922f 0x246e3b8876e9233) (w 0x65a48ec7710dad 0x1a7c392491f81fa 0x1d4a491c5491243 0x2496340891b9236)) (q (w 0x1aea493c9130b62 0x245c3644905920a 0x24a61f684de922f 0x10cc495c3ff11f5) (w 0x24be3b88738925b 0x1a8c356476f8ede 0x24c611182668d5b 0xd22499c1d904a5)))) (q (q (q (w 0x243c39c49358416 0x1a0249cc253126f 0x88c3fa47798ef2 0x3e40cb493b8fe2) (w 0x21541bc87f6927b 0xda41b58852927f 0x16bc2db88da9283 0x24b649684349287)) (q (w 0x95247ec55511f9 0xda441c49458426 0xed43cb494786da 0x42c0cc49498f26) (w 0x253617d82dc9297 0x24144a7c3530705 0x25461b9827704a6 0x172238fc92f0e3d))) (q (q (w 0x16442aa86371212 0xaf24a9c5b70d06 0x247437342bd8596 0x22524abc33912ab) (w 0x174a4acc88709ee 0x1204495495b8b36 0x1394271851b0a3a 0x257e18b81cc92bb)) (q (w 0x147a4b0c4c30269 0x111c28f49638982 0x259e07e819292cb 0x64c07d80fd10b5) (w 0x25ae04b819492d3 0x4b24b6c8230021 0x21624b7c4b301fa 0x424b8c837012e))))) (q (q (q (q (w 0x25ce41b88150116 0x4b24bac6a50ec5 0x1c1225bc0fd096e 0x114c28f47058e82) (w 0x1c1e38b870692ef 0x1a7436649798d86 0x25f61b887f492f7 0x5fa386c7710e19)) (q (w 0x191c43f497f8a12 0x1d9c36c498190e6 0x209641280109307 0x424c2c8350021) (w 0x205c00849879036 0xe6434c86f89313 0x110c1d0498b8d6a 0x147c2828501131b))) (q (q (w 0xed4216498f8a36 0x263627a898c9323 0x14723bac7750d01 0x12ec1d08505087a) (w 0xe824c9c98f0982 0xe2a4cac5050a02 0x26663348997847e 0x24324afc31b12bd)) (q (w 0x264c45644ad895a 0x266e28888ba921b 0x14444cec9931155 0x268634f86c0933f) (w 0x1d8a376c6ed04ae 0xbc417049a3921e 0x269e21e83a0934b 0x14543fe49a99106)))) (q (q (q (w 0x58400849ab9156 0x22ec4d7c15d135b 0x1b224d8c5111046 0x24ac26f49b38ee2) (w 0x198a4dac4f70a3a 0x26de1d086110812 0x26e62e686a30e85 0x26ee1b483750fed)) (q (w 0x1dda40ac8150021 0x1b0634086c10e82 0x1a8c36249bd84ae 0x86e10d8262937f) (w 0x231a4e0c27f0715 0x270e442885b05f6 0x1d9227ec4fd0741 0x1a8435549c58ece))) (q (q (w 0x1aae04b81988d43 0x6524e3c4f30741 0x272e0af89c9811a 0x273642c899310d1) (w 0x257c1bb827f1071 0x197a40bc81710a6 0x208c0e649cf8c86 0x274637983989047)) (q (w 0x257c0dc81bb0689 0x20d641a81cc92bf 0x274e40385b30ff5 0x27562da85bf0ac9) (w 0x1a660df86990d69 0x65235ac36b0fe5 0x57c41d89d78116 0x21ac42a898706ee)))))) (q (q (q (q (q (w 0x276e07a819293b3 0x21ac4ec89dd82b6 0xe1c11c834493b3 0x27860b1819893bf) (w 0x20fa4f1c08d130d 0x20924f2c08d0116 0x279e0b1815f02b6 0x220a4f4c22304c1)) (q (w 0xddc41d49e393c6 0x261c1b5881493d7 0x16224f6c15f02b6 0xa241c349ef8446) (w 0x27ce4c186ca93e3 0x27de17189f58676 0x27e63d580970f69 0x1bfa4fdc15d0325))) (q (q (w 0x1d9c38749fd8ee2 0x27fe34188c88e1f 0x1a0c4064a01918e 0x1a1c34188929407) (w 0x281e34588c6940b 0x224a4b0c31f12c1 0x1b32504c6890d1a 0x282e12b89039206)) (q (w 0x10f421884010a39 0x15a44ca4a0d812e 0x2846147838a941f 0x10cc21680510131) (w 0x10b420083a09427 0x285e21e8a158a3a 0x22ea50cc30f0711 0x137a50dc7fd0a26)))) (q (q (q (w 0x7841334a1d87de 0x200c2de87fa943f 0xd4c1a887ea9443 0x1f3c1af88509447) (w 0x20ec2e08882944b 0x1fdc1b687f0944f 0xdbc1bd883a9453 0x144c4694a299452)) (q (w 0x15542a34a2b9016 0x202c28a88b6945b 0x1c7e38f85cc945f 0x39a408c8110021) (w 0x28c6064849102e2 0x28ce45585bd117d 0x201240fc81f0021 0x7a251ac8090a4a))) (q (q (w 0xf442b641e9836e 0x238a51bc5d70baa 0x176251cc5b70b62 0x1cfa51dc3cf07aa) (w 0x10242d6473f8d3e 0xc940ff838a947b 0x28fe169863b0646 0x1d4c520c7710e5d)) (q (w 0x291648486369487 0x84c19e4a478b8e 0x7241914a4986ba 0x72c1924323864e) (w 0x24dc2e44327838e 0x29363ac87489497 0xffc1fc4a4f8db6 0x1cbe497872e94a3))))) (q (q (q (q (w 0x29562bc8a538b92 0x64a3b8c7710e89 0x10242d54a5782c6 0x176252cc5d90baa) (w 0x10041fb4a5b8ada 0x25c52ec4e309ce 0x298615b834694bf 0x1282531c1050325)) (q (w 0x139c1f2842b095a 0x1ce2532c46f01ee 0x1d9c3654a678ee2 0xa7c1a24a698e8e) (w 0x1d12536c20b14d7 0x179432f874592ea 0x19dc33882a906ba 0x29be0ad819292eb))) (q (q (w 0x1da2538c7530c6d 0x1d5e3ab865f0d3a 0x29ce08481050021 0x29d6311861f11b9) (w 0x29d445f861d1189 0x16442aa8a4694ef 0xc92523c67b0ce2 0x4244d64a798c4e)) (q (w 0x26b60cb8195019e 0x1d5253dc2cb068d 0x18cc32d8a7d938a 0x65408489e694ff) (w 0x4144fd4a81832e 0x2a0e48182dc93f7 0x1abc542c75f0d1d 0x854543c1bf0006)))) (q (q (q (w 0x2043ca420f841e 0x176210ac16313ce 0x3440c94a89884e 0x2a362f9880a9517) (w 0xb7a3a3c7670e8d 0x19fc33b85e514d2 0x2a460748192951f 0x22fc2f98617118d)) (q (w 0x64a549ca771192 0x2a5e0ae8a958206 0x19dc2f28a6905c5 0x9a41c34a698cfe) (w 0x2a6e0ae896c9533 0x2a7646f8623118d 0x2a7e30b8619117d 0x2a344064a9d953a))) (q (q (w 0x185430c88c4951b 0x23c430f88c69543 0x18844624aa39542 0x2192553c85b154b) (w 0x2a9e55386270c3e 0x1a3e348868f0005 0x1da2348c3c70779 0x5440ca49199232)) (q (w 0xbfc1548aa29553 0x1cea555c2e105c6 0xb42194aad938a 0x10d43488430955f) (w 0x2ac611c822c8d23 0x1b64559c7670d79 0x99c5588264956b 0x6dc0dc8266956f))))))) (q (q (q (q (q (q (w 0x1f1255bcab71573 0x79a55dc2f905f6 0x84c42741e7836e 0x24d42be4abd90fa) (w 0x17943a4869d0e66 0x139c1ed8347053e 0xb823a4c67b0cee 0x11141d04abf83b2)) (q (w 0x103421685ad1583 0x139c272849b08ca 0x19dc154833e9587 0x76412c4ac58cfe) (w 0x1a8e35186de958f 0x22da36fc109032d 0x1eda564c8ab0c32 0x7642a44acb85f2))) (q (q (w 0x2b3e0de8530959b 0x65a568c91d0ec5 0x1542c64ad38126 0x163c2c24ad580a6) (w 0x2b66105833c95af 0x2b0a56dc3ed0869 0xfb42c685830476 0x2b0e311861f159e)) (q (w 0x2b7602780510b19 0x161256fc5550c6d 0x17c42f24ae18b36 0x1bfe49786fe95c7) (w 0xfa497c5f10cc5 0x125c01883d70402 0x291652285cc95cb 0x198a573c9f305b9)))) (q (q (q (w 0xbfc3db4ae98b36 0x2bb617d87f695d7 0x14c2577c2a90bd1 0x14c2578c6170c2a) (w 0xe22579c6210c4a 0x13ec27e4af585e2 0x292e525825489fb 0x2bde33f867b158d)) (q (w 0x128257cc48b0c21 0x199a57dc4ad01ee 0x5942714afd859e 0x137c1d684fc95ff) (w 0x27cc19c4b01886a 0x1d063a087349607 0x7e41314b058dba 0x7e401581ea960f))) (q (q (w 0x2c02584c26304ce 0x14c1334b018936 0xcea586cab71617 0x122c3334b0f8552) (w 0x2c4e3b387309623 0x2c1619e8b050af1 0x10ca58ac30d070d 0x17442d44b17888a)) (q (w 0x2c6e2c786689633 0x95258ec6a30671 0x2acc3984b1f926e 0x19ec33b857d04aa) (w 0x76416e4ab38cfe 0x2c8e2c785769643 0x19a2592c58f0ba5 0x12740c94b27891e))))) (q (q (q (q (w 0x2cae2f988b89653 0x147c4c6c4f31319 0x111c28c4b2d8a36 0x24c04b8810965f) (w 0x2cce049893c9663 0x1e6a59ac5d9111d 0x9dc59bc84b04ea 0x23dc59b4b398486)) (q (w 0x2b7e3388ade966f 0x224a59dc5910cc1 0x26bc0c94b3d85fe 0x221c26e8198967f) (w 0x2d0628a85110fee 0x1fda5a1c6271109 0x105c2a44b45832e 0x1a7439887230afa))) (q (q (w 0x96435e86bf0d36 0x19ec33b85250426 0x11b427344178cfe 0x2d1e2c885ca8e63) (w 0x64a391c7590e45 0xed421a47598216 0x220c22189a89693 0x2d2e27a83a09353)) (q (w 0x1f525a6c4f50a39 0x12241d04b4f86ba 0x2d4e04b843096a3 0x278a5aac4f509bd) (w 0x6624f1c8830126 0x120c28d4b5782ba 0x15142b985c896b3 0x206c4d6457384a6)))) (q (q (q (w 0xeb44e38518935b 0x271e1f28497084a 0x128421984a91351 0x1fdc28a8883138e) (w 0x144c5a249ad935a 0x26a24d6c9ad110e 0x126c441843316b2 0x26b45a089ad092a)) (q (w 0x175c101856c8937 0x126c44249ad8ba6 0x271e24583a08937 0x2d064418511110d) (w 0x2d1625484af0741 0xb84481c90304a5 0x2d7622385d696b7 0xe825afc4bf0741))) (q (q (w 0xe7c50b4b618792 0x126c2158b638736 0x2d965a2851e8857 0x126c21388850856) (w 0x2d9e5a284a08857 0x2cfa5b4c3ff0a39 0x1fdc24d881b0052 0x220c28888870a2a)) (q (w 0x135c5b3449b8856 0x2da45b34b3f8802 0x125428d4b69967e 0x126c59f8b6916d7) (w 0x220c2888887110a 0x2dac26f442b8856 0x10b224dc8850856 0x10d44f184671352)))))) (q (q (q (q (q (w 0x1444441842b110a 0x126c44385130fee 0x2d9c21e842c967f 0x14444418885167e) (w 0x2cfe215849b110e 0x101c4d4848316cd 0x10ac441842d167e 0x2d9c26c81928857)) (q (w 0x14443fb888709ea 0x221459f842b0a2a 0x94c2a085788857 0x1ce435e87350b92) (w 0x1b74352869b0d3e 0x164419e86d70db2 0x19ec33b867106ba 0x2d2a34dc2130cfe))) (q (q (w 0x3540c946d789e6 0x221424b851e8db3 0x10a40cb47358856 0x144428988830fee) (w 0x10ac24d89a9910e 0x19dc582449b8e6a 0x26a2582c67f0cf6 0x126c20383a109e6)) (q (w 0x10ae2158735078e 0xd2a24dc1610329 0x27cc16f4735853e 0x139c02881949353) (w 0x2da64d98738967f 0x1ce435f87250ae5 0x1b3c352869d0d3e 0x155417086c90d9a)))) (q (q (q (w 0x19fc33d867105fe 0x1540ca457383b2 0x15ce13c85728d3b 0x29ca34fc22504cd) (w 0x1bc2c687f707e2 0x1aec12982570416 0x9e447e87390d4a 0x1124223878d111e)) (q (w 0x206c33f867b0ce2 0x224c30f8acf0856 0x222c0ec82430c32 0x10dc31388550c46) (w 0x26bc1f984e68d4b 0x1fdc4438a730212 0x127440d85150a22 0x1a9428f46bb8856))) (q (q (w 0x10ac24c86bb1106 0x1f544ba886a8d4b 0x13e426d85f30e92 0x10ac24e84e912b2) (w 0x1864449862710aa 0x2244311888b0a4a 0x221a35dc8870c3e 0x1b262158499165a)) (q (w 0x111c3c68573111d 0x2343d884330892 0x144c3fb8a7301fa 0x127c074881b0d92) (w 0x224c31388550856 0x2234311888b0c32 0x1aec27346c98d4a 0x221c08489af09c6))))) (q (q (q (q (w 0x220c28a85110fee 0x206c352888d0d92 0x2d02352c42b093a 0x15c029843509ce) (w 0x206c539808b1612 0x189c215849d093e 0x1a96352883b0c46 0x14544438b2d1105)) (q (w 0x126435287f70a26 0x269a215c8850856 0x111c14d46a58886 0x9544d186608d77) (w 0x19dc33882130b22 0x10ba364c67f0cf6 0x28f2217c449010e 0x25c21a46cd932e))) (q (q (w 0x1d26223842c8e4b 0x42362c9b90d89 0x69c3ca47a98f52 0x26a240dc7b90fba) (w 0x265e33f8ac50552 0x7240e5829b0715 0xa4c01e80b29347 0x1bca4d3c07f016a)) (q (w 0x1bce1cc8003150a 0x2a1a4d4c2bd0711 0x15124d7c2a1054e 0x1c7e2aa81d90e3e) (w 0x234a02fc05f02ed 0x1c7a4dcc8b70a22 0x4238fc67b0ce2 0x144440f41c18382)))) (q (q (q (w 0x7fc1924a73904a 0xe82542c38b0712 0x1fc0ca4b4188a6 0x2174288885896d7) (w 0x1ed428887b896db 0x147c203851a96df 0xe6c1cf84c716e3 0x2dd64cd88aa96e7)) (q (w 0x65a5bbcab51589 0x2dee0ca8b79819e 0x146a4c5c98b037d 0x198a5bec51d079e) (w 0xf4428f4b7f8916 0x22ec09f87da9703 0x2e1606981129707 0x199a5c3c3ed0859))) (q (q (w 0x113c28e4b8989ee 0x1a0448d86349717 0x1dca5c7c5f3171b 0x188c2984b918e1e) (w 0xf8437945318c3e 0x1541fb43dd87ba 0x16aa1f0c4e309be 0x16442bb43f7881a)) (q (w 0xf2379c6450b5e 0x17625c9c023079a 0xd4c4344b958ace 0x130425d83a0972f) (w 0x2d7e25c8b5e9733 0x134a5a0c44d1681 0x2e6e32883df0276 0x17642e9823f07ed)))))))) (q (q (q (q (q (q (q (w 0xe84204858687ef 0xd125cec3cf1256 0x6743d14b9f859e 0x7c01e4ba18efa) (w 0x99a5d1c0b9016a 0x9c5094b07960e 0x1342184a138866 0x167c2c14ba580aa)) (q (w 0x2ea60438432974f 0x2725d5c14f0329 0x1fc0c84bad95ba 0x7a60fc81e8975f) (w 0x1dca0fcc7730d01 0x1d9634087650ece 0x1be41cc47678cb6 0x1dce120817e8df3))) (q (q (w 0x20da5d8c7630cb9 0x42c0cb4bb386f2 0x2ede351877a976b 0x171a5dcc681067e) (w 0x23fc2aa89131212 0x1b4a484c8471096 0xb7c3bd86d38de2 0x10dc2e346f18d02)) (q (w 0x2ef609d87f09777 0x10b25dfc61f1081 0xcea5e0c4310052 0xbc41c64bc386ba) (w 0x2f1e2238bc0978b 0xb8a5e4c4370a39 0x2f041de4bcb8da6 0x12c428c4bcd885a)))) (q (q (q (w 0x2f462518518979f 0x1462492c9251225 0x1a025e9c40d0812 0x15542a1476f8ede) (w 0x171c556865a97ab 0x2f66301866297af 0x1a945edc3e71799 0xfa45aa4bdd8742)) (q (w 0x1bde37b839896ab 0x1a025efc3050f55 0x18da5f0c6470a26 0xde417f8be11236) (w 0x1c4e38b87129237 0x1a0238bc16709cd 0x23fc4924bb7976e 0x20e2492c8471096))) (q (q (w 0x13ec3314be186e2 0x160c02b83f489f7 0x2edc19d4be38b0a 0x2ece5d987f0976f) (w 0x2f9630285010cc5 0x13425f3c4370b99 0x147a5c8c6811722 0x2fae28e8be98912)) (q (w 0x18c25f6c9950cc5 0x159c2e94bef8aa6 0x10dc22488fc8acf 0x14be0de852e97e3) (w 0xb02299c1bd0a65 0x6e411442c18376 0x8b60dc822c8453 0x7aa115c1b90455))))) (q (q (q (q (w 0x6ec15f41eb836e 0xaf60dd82bc857f 0x2cc259bc37d166d 0x6f45784b31811a) (w 0x2ac60dc8ab095e3 0x14c2579c1bd15e5 0x1a244894531837a 0x159629b85649227)) (q (w 0xeaa2ffc53b0bfd 0x14ec30043ab8722 0xabe0d982ae8c03 0x85a231c39508c5) (w 0x6bc0ee42178362 0xea61c883a883bb 0x149a294c1b50a51 0x6d42954527836a))) (q (q (w 0x275629b89d48a57 0x253a34fc08b0d3d 0xdac4a6494f86d2 0x205e1878816929b) (w 0x26a255ccab91611 0xdc455549a98376 0x29263248a489557 0x23f2584c5030a35)) (q (w 0x1a344a848fd8b62 0x27664ec893e92a3 0x83a4fbc37113ed 0x1264572420f8362) (w 0xf761c983dc95cb 0xa50bc39b142d 0x1a5c00146958d2a 0xe34980028d2f)))) (q (q (q (w 0x6fa349c6af037d 0x1acc0df46af8d62 0xe6637a8398837f 0x1a02358c77b0d01) (w 0x1d7c38c46818eee 0x1ade3af86b68d67 0xa35cc75f0d71 0x1d8435740038ec2)) (q (w 0xe663b083988d5f 0x1c22353c7150d4d 0x1c5434a46f58e2a 0x1bde38a86f68d2b) (w 0x1a5a371c6e50dc5 0x6dc00846978dca 0x7160e28010836f 0x420dec1bd0021))) (q (q (w 0x6ec00841b98372 0x70e0e180108377 0x42372c81d0021 0x209c00847098fde) (w 0x1c6641780108e2b 0x423afc82b0021 0x20cc00847618f9a 0x1dee41480108eef)) (q (w 0x732008c7850021 0x340e640098012 0x3e00781cc801b 0x149a0e6c3970a51) (w 0xe5c2954527872e 0x73629a81cc8a53 0x14a2293c5350a4d 0x102458c45298a6a)))))) (q (q (q (q (q (w 0x1e16343894e8a57 0x23f23e6c3731491 0x16d44a847ef8d12 0x209e1d1842c903b) (w 0x1c02414c4b10a3d 0x71c52d47018e1e 0x26b4415c5ab047e 0x20ce09f8bc2905f)) (q (w 0x6ea47ec2e50579 0x262a4a7c00d0012 0x15744c549518786 0x1bd43634a498ab6) (w 0x296e029822a8d8f 0x172a58cc9150dcd 0xf945e64bc38ede 0x2fd60a7817a97e7))) (q (q (w 0x6525fbc5a31359 0x2fee0338bf9826e 0x134c0338bf90fe1 0x1c14389841f1736) (w 0x16e432886810ef2 0x1441fc4bfd87be 0x3006219842d17ff 0x16aa601c4a91081)) (q (w 0x16ae2e985d9047e 0x5e2602c4470a39 0x301e0a681950092 0x1c72604c0d308e1) (w 0x141c5c54c0b8d2e 0x3c0048810981b 0xbfc5c64c0f801a 0x304e003816a9823)))) (q (q (q (w 0x1fc260ac5911785 0x6a40d187cf02a2 0x30661ff84de982f 0x173460dc2690715) (w 0x134a60ec7110e7e 0x2f8c1ed842717f2 0x2ef42694bf98b06 0x160c1ed884317f2)) (q (w 0x42408281b8977b 0x21042898b670fe2 0x16141f88425177a 0x1b3460e858317c6) (w 0x2b3c28187cf0906 0x23fc5eb85911092 0x13cc421864d086e 0x212c2748bbf109a))) (q (q (w 0x2ef61d0850110a2 0x289439d89c50cbd 0x163c5f1883b17e2 0x2f5c2c88849177a) (w 0x13a447f884b0aaa 0x13cc421864d0a06 0x1404428884d0be6 0x2efc56788470742)) (q (w 0x29343814bbd886e 0x1b41d3842097e3 0x11841ee406d8b7a 0x193426884d307bb) (w 0x4245d64bf98a22 0x2fe409b8193032a 0x20dc1bc87f100da 0x18cc2ad88410c4e))))) (q (q (q (q (w 0x27f43868915120e 0xe343b1876905e2 0x2f8c2c785d10cb6 0x17cc326880f108a) (w 0x10dc567884d109e 0x211c2de84590f0e 0x210c223883f0a22 0x17945f8841e80db)) (q (w 0xd1c0ca829f00ce 0x2d9c1d1841c975b 0x204438881090e0a 0x4dc0ad815f09a6) (w 0xdc43f88839175a 0x2104313883706f2 0x21242928bfd07be 0x120c274847700da))) (q (q (w 0x17cc32685030f9e 0x14044288bbf109a 0x144442385bd086e 0x213c5de8447107e) (w 0x1b61d084f31086 0x24445d6c6271081 0x289432f8763122a 0x16f4288806d1076)) (q (w 0x13a45de8447107e 0x13cc421864d0a06 0x2efc426884f0be6 0x211c1d0850110a2) (w 0x1b45f483a080db 0x1b4311884080db 0x2ef630c884080db 0x9a45e2406d80da)))) (q (q (q (w 0x171c37f841c97d3 0x178432f46ff8b66 0x2f8c2c78bd68bc3 0x13244238acf0aaa) (w 0x16cc42685f30c9a 0x40c4084bf1907e 0x1b428d4bf9820e 0x307611d85ac80db)) (q (w 0x30862c18c1f8b1a 0x2422611c58f0b8d 0x6da484c5f30b22 0x1d5c31a4c25804e) (w 0x19342f984f106be 0xe84601806c8eaf 0x302e605852680db 0x65a484c9091095))) (q (q (w 0x290c3794c278102 0x290e2f985251226 0x20da614c5831091 0x17cc4928c110c4a) (w 0x3a40cb4c118c86 0x16642cb898a9857 0xe3413485cc985b 0x1d4c31b82f10c5a)) (q (w 0x30be3a986310e72 0x171a618c1371521 0xf6c26f4c338ede 0x308261bc45d186b) (w 0x2dc40364c2187da 0x64c08f81789873 0x5f406480e4823f 0xf7c5214c3b82fe))))))) (q (q (q (q (q (q (w 0x26b42c1884b1092 0x21043118531108e 0x21342068401080e 0x30f6427806d177e) (w 0x188c29889091851 0xffc204844d1082 0x213461e851d086e 0x128c427806d177e)) (q (w 0x30a620486689213 0x242442885050a3a 0x30e4421883f00da 0x30e62a985d29213) (w 0xe8261ecbbf1099 0x1de2286c50b0a1a 0x12245bf4c3f8c9a 0x17340f9863296ff))) (q (q (w 0x164432d4c418ac6 0x31162988be29887 0x2c92623c6231359 0xa641c54c498aa6) (w 0xf2c1e385d29897 0x175c1e885d4989b 0x31462968582989f 0x17942f180c508c5)) (q (w 0x16741f4858298a7 0xe3e14c838e98ab 0x310a62bc5a50cc9 0xfcc2724c438be6) (w 0x166c3344c5982ce 0xf3c1ea895a98b7 0x139406b847298bb 0x13d41f48b5518bf)))) (q (q (q (w 0x2d0428e4c61873e 0x31961ea85aa98c7 0xe0a5efcbdf171d 0x17ec616830304f6) (w 0x9ee330865f0bfa 0x16342c1821f0b59 0x31a610f834898cf 0x31ae63184a90a35)) (q (w 0x25742598c170f55 0x305e41d88410a36 0x190c25184b317bd 0x2d0428f4bdf8a36) (w 0x1d8c48a85b31096 0x13e45a28a25139e 0x305c27484f309ea 0x17cc321883b1082))) (q (q (w 0x305e4278851109a 0x2f7a636cc6b1081 0x2104636884b0b66 0x213c428884d1076) (w 0x31be257897697bf 0x21042098c719212 0x31d65678be298e7 0x28942c785070c46)) (q (w 0x310c4e7865b1092 0x212c2d981f9138a 0x305c5ef84e918e6 0x104c42686430be6) (w 0x20ec4208851109e 0x15a42d54a25977e 0x11742f34bdf8736 0x13d46384c1789c6))))) (q (q (q (q (w 0x2104209806d18da 0x1eaa636c84118de 0x146c25184b31822 0x213442785b31082) (w 0x3046636884b10a2 0x1b460884f51211 0x149c2f149098826 0x1a642aa84790e3a)) (q (w 0x31042e68b8f185a 0xe2421b826905e2 0x29342f9851f0716 0x1a0439f8775120e) (w 0x1f3c1b085990c86 0x203c41e884509f2 0x242425783bf144a 0x273c621865b1082))) (q (q (w 0x7e44e28c1109d2 0x190c636884b0b66 0x2144426884f0be6 0x147c21b8bf086c3) (w 0x21241b088430c46 0x12bc60884e91886 0x7e44e289090736 0x190c636884b0b66)) (q (w 0x21444278413109a 0x1b21b0cbbf1082 0x203e5be851d1852 0x2f8a422cc5d12ed) (w 0x2ff439f88491846 0x23fc21b85550d02 0x147c4258847159e 0x21042578c710c46)))) (q (q (q (w 0x13dc3e788430c9a 0x13a44ca85050a12 0x21341b08413101e 0x193c48a4361909e) (w 0xd865df8360901f 0x39a423c4af1081 0x21260998135018e 0x160c2c6840d1839)) (q (w 0xd865de83609213 0x64a512c31f0711 0x16742c14bf182a2 0x12d425583a097fb) (w 0x131425e83a08957 0x122420388fa896b 0x13162ce85d2897b 0x2e9a47dcc5f09bd))) (q (q (w 0x16843344ba787d2 0xd2406a82c09823 0x1ae410b4c1d868a 0x29342f142178d26) (w 0xd409946b98eea 0xe741cf806c98bf 0xf7622f83dc98db 0x137a22fcb410989)) (q (w 0x5fa262c40d0806 0x101c1d04c6f847a 0x308e39f8c2298e3 0x23ea639c0870329) (w 0x31de6108909073e 0x31e6494848111f5 0x2f3263dc59d0741 0x24a263ec42d0792)))))) (q (q (q (q (q (w 0xf9447d4c7f8902 0x320611d822887cb 0x320e24784851251 0x19a263bc3ed18ed) (w 0x10c2642c3a10b3e 0x321e1f8858d009e 0x2ff263fc48918fd 0x17cc4e74bfd87ce)) (q (w 0xe661cc86fa9913 0x322e2ae81d50a89 0x257a646c40116a1 0x323e1c4838b051a) (w 0x1102648c3f10861 0x100c2e9444187ce 0x32561f3842c9927 0x2f6a560c43f1581))) (q (q (w 0x2dfc1d04bdb8736 0x10ca64bc59b18ba 0x2ffe1da899117fe 0x300264cc69d0869) (w 0x100c4154c9b875a 0x324e64985aa9057 0xd2a415c82b1359 0xee421a4c9d8576)) (q (w 0x32862d18668993f 0x1732651c39f0b51 0xc6c1c44ca58aaa 0x24962f98924994f) (w 0x1472654cb451081 0x20fc6368cab8d4a 0x32a428f4cad86c2 0xd8441f8c6d0d4a)))) (q (q (q (w 0x2492656ccad0a0e 0x12c41da884f135a 0xd8441f8c6d0d4a 0x103442084a30c86) (w 0x1474287839b142e 0x20fc63686a50a3e 0x2496656885106c2 0x31b43528b4d1689)) (q (w 0x24944208361107e 0x20fc63686a50a3e 0x3212492cc3d06c2 0x265428e4a17932a) (w 0x31b43528925169b 0x3002492c361107e 0x211c4924c3d8792 0xf2462e8c00908f))) (q (q (w 0x211c28f49258736 0xd8441f8c6d0d4a 0x211e27b851c86c3 0x1a0c5decbbd109d) (w 0x265262ec36110a2 0x321628f851d097e 0x2ef2656c9950a35 0xd861b0884b0d12)) (q (w 0x32a2425c3d51699 0x168e42585d30b46 0x147a425c6070cc9 0x168e1b08c5d0b46) (w 0x140428d8c031681 0x31741b085a31682 0x168e351833c86c3 0x2d361d0840d0ba5))))) (q (q (q (q (w 0x30125dec43d16bd 0xb4c1c44c0389ee 0x32a611f866498bb 0x65a657c2d30cc9) (w 0x49c0bf4cb181f6 0x246648c89ce9967 0x32d61ea82030add 0x32de2fe85fb1859)) (q (w 0x13465cc14b1029 0x16cc2da89709977 0x32f6182886692e3 0x163265fc0250325) (w 0x2c643c24cc18a5a 0x29562c88a549633 0x1982661c10910b5 0x158c6164cc586ba))) (q (q (w 0x16bc5a34cc78ac2 0x32e60a68cb8968f 0x214a664c2270695 0x191459d4ccb8c92) (w 0x141c28183a09677 0x3c0068814999b 0x16f4311885e999f 0x188c42d4cd190b6)) (q (w 0x12bc42d4cd390be 0x33545f58a1499ab 0x335e43085b910b2 0x174a667c009199d) (w 0x12ac42d463d8c7a 0x12ae66b863d0b3a 0x16741d084890a39 0x216a31eccd719aa)))) (q (q (q (w 0x3354255863d188e 0x18f60d287f28957 0x12ac43185b119a5 0x33565a2885a8957) (w 0xd2266bc28b04c5 0x12a442d4cd98446 0x334442c84ab0d4a 0x2c1c0f582668957)) (q (w 0x216c24b84aa960f 0x33461f68c788957 0x137a5a5c4891695 0x215266dc4e501ae) (w 0x10ca31ec7890c7a 0x12046044cdd812e 0x14bc2f786289813 0x57c0ad881499bf))) (q (q (w 0x161420183f499c3 0x112428e4ce38b1a 0x339e18d838c99cb 0xc5c1c44ce98526) (w 0x33b6146838a99d7 0x2d8215dc2bb068d 0x2d8621884330802 0x2cc05a82011725)) (q (w 0x33be2a781ea9727 0x33c60be80c902fd 0x2e410483d91745 0xb424f81128413) (w 0x7f60fe81ea87b3 0x127e628852d183d 0xd12296c1a70f11 0x1f325d1c34901aa))))))))) (q (q (q (q (q (q (q (q (w 0x10ec3c44c1f827e 0xc6c6674cf390c6 0x81401f4cf5862e 0x20c219403f8252) (w 0x13f42714cf7876e 0x33ee15485e499f3 0xb02533ca670b8d 0x940dd4cfd859e)) (q (w 0x9142bc4cff81a2 0x24843a085c90a8a 0x19dc33d86710e7e 0x1b1636282569a03) (w 0x2c7e5a38213163d 0x2b125abc10516ad 0x3440dd4ac58416 0x13942418c709a07))) (q (q (w 0x71c1164c7189ce 0x14c55b8b0703d6 0x29442194d05960e 0x165432e4a518e4a) (w 0x34261198a869a0f 0x99a685c2210691 0x3262686c1b9036e 0x2ad419e4c99811a)) (q (w 0x19ec33f8b5a9a1f 0x3446108869496b7 0xce2573cae70675 0x952689c255156a) (w 0x2dde33d867f16ee 0x345614d81ff0711 0x32062c68c810b05 0x345e3db81050f51)))) (q (q (q (w 0x31c268cc3a30a91 0x346e21a8431078e 0x2a1a68ec3ed0b19 0x178a0e9c1db03a6) (w 0x293c2f341db8a4a 0x347e13c878a949f 0xf6c690c58f0b11 0xe441cc83a89a47)) (q (w 0x34963a385e68733 0xb7238fc2790e3d 0x24141294d278552 0xe5c29a8a86920b) (w 0x1b9c4d982dc8a6b 0x29f653e86329a53 0x19dc33d867f1a25 0x54427f84e49a27))) (q (q (w 0x41c081896c9a57 0x34be21b85ca9a5b 0x34c6239848309c9 0x2c0894d338e2e) (w 0x120c2394d35800a 0x2c5e1d88b169a6f 0x11142d583cb0865 0xa841ab83389a73)) (q (w 0x140c3524d3b86e2 0x34fe28d851f1a7b 0x3e44124d418986 0x3240c94d4381ea) (w 0x147c5f58b609a8b 0x21c5b0c44919ca 0x35266968a1a9a8f 0x352e46885f311a9))))) (q (q (q (q (w 0x353625e8c3d1329 0x31ee2eb8a3b18f5 0x2ef628d8bbd0a39 0xef20edc67703b5) (w 0xf241de43cb8796 0x19dc29285e49a9f 0x8ec28285a89aa3 0x354e3328667068a)) (q (w 0x35562c284030b19 0x292e34682771495 0x355e039807d0f01 0x355c3fd806f0f21) (w 0x356621d85cc9aaf 0x27ae48889eb10a9 0x356e1bd83770fe5 0x35761f484f509c9))) (q (q (w 0x1f926afc14f0325 0x358643c88070272 0xd4c58ecb1d0d61 0x1f43fb4d638c92) (w 0x2438c4d659106 0x9fc0044d67801a 0x9fc4a74d698506 0x244c44d6b8506)) (q (w 0xdc44c44d6d801a 0x35c604881969adf 0x35bc40a4d7381f2 0x25f64be87f29adf) (w 0x2f826bac15d13b5 0x1c0420f4be186ee 0x19fc33e867909a6 0x9840268c249aef)))) (q (q (q (w 0xdd44294c2584c6 0x3c6b64d7986f2 0x33d413f88369af7 0x35f6187837106e6) (w 0x22c6bfc1bb0685 0x35cc0ca8d8184ba 0x6ec1a24d8393ba 0x35cc0af81b90377)) (q (w 0x1c226c1c9dd1b06 0x360c6b4800d001e 0xc3c13f8ccf06f2 0x35f440b831b062e) (w 0x356c5d94d838716 0xd145df82c09767 0x2ecc607823913ba 0x21842f6858a977f))) (q (q (w 0x21a22c5c3db07be 0x17b627484f10cd2 0xddc039858b1aed 0x17b456988590876) (w 0x1f4407c83450582 0x58c0a78ce110ba 0x1e244ee8349026e 0x8fc508828d10c6)) (q (w 0x2efc1bb8cf50472 0x35f440b8d831766 0xc6c18b830f0716 0x17b60af83488b17) (w 0x309240bcd7912f9 0x1ad24bec3491746 0x11d235ac93f06de 0x1c2249fc4d90906)))))) (q (q (q (q (q (w 0x2efe0078009001a 0x3096332848f0c21 0x8e4173c2e70689 0x9826adcbbf0fea) (w 0x2efc10c8d5b05d2 0xc2c51489bb0fea 0x356e2c586b50626 0x246bcc00f130d)) (q (w 0xb9c6bec2190442 0x28a435a830b0626 0x26ec6ad836f10d6 0x346bc4a298b16) (w 0x2444c34d5b8012 0x2445d189869af3 0x27ac6be82670116 0x35f642a837110d6))) (q (q (w 0x88404889dd0371 0x27ac514826104ca 0x7fc42a837110d6 0x56c0cc4d838b16) (w 0x24f45144d8581ea 0x35f41338221038a 0xdc44358a291b06 0x24f62c589eb10aa)) (q (w 0x361e04580910389 0x360c6be89eb127a 0x21ac4ee858b1452 0x162c514885506e2) (w 0x35f607d8192927b 0x24f62c58b431279 0x7aa6bcc08b1af1 0x162c51489eb1ae6)))) (q (q (q (w 0x24f4174893d03f6 0x56c0af898683f7 0x78c1b889d8927b 0x21aa6c1c9eb10aa) (w 0x79441d893d06e6 0x24f443541e183c2 0x27ac42a81e306e2 0x36427341e183c2)) (q (w 0x162c6c181fa83cb 0x28a42c581e11afa 0x18940fd41e183f6 0x27ac04889d89077) (w 0x20ee2c58a291076 0x20ec1b8862510a9 0x21aa0fdc58b03f6 0x261c13383710442))) (q (q (w 0x3e407a89eb10aa 0x7840fd819701f6 0xb9a0f0ca290b16 0x64c51441fb843e) (w 0x162e30f888485cf 0x304241dcaf319c5 0x11c24ecc5a1184a 0x2c9c30844718906)) (q (w 0x3d44b98194964f 0x28a417380fb01f2 0xb9e0f0836b06da 0x3382608c2cb0689) (w 0x28a448888531ae6 0xb9c0f0836b06d2 0x183e593860e9223 0x2c9e5148cb11221))))) (q (q (q (q (w 0x24440ad862710e1 0x28a40f0836905ce 0x2c9c048808b0386 0x6ac3c34b279452) (w 0x56c0af88110102 0x28a44a3814f0f9e 0x2c9c0f0836d05ce 0x28a448880fb032e)) (q (w 0xb9e313882283c3 0x2444189830b03c2 0x22c585819883c3 0x21ac1b888548617) (w 0x22c6b747879282 0xdc466747cf8122 0x69c3e84b279ada 0x1e240c98cbb184b))) (q (q (w 0x32ee0d387d29963 0x14b6143852d0fa1 0x32e46b7805304c6 0x65c0ca81050212) (w 0x20dc0f087ad0f0e 0x35b61b8862706e6 0x32c26b7c59b0ba9 0x2444b98085020a)) (q (w 0x20dc0f087ad1ada 0x32c61b8862706e6 0x107a586cb0d0329 0x14c55c4d6d87be) (w 0x15bc65a8b809b07 0x81e103838b0512 0xe2a5c0c14b14c5 0x78430c83250506)))) (q (q (q (w 0x1e1c658885317c2 0x188c0f54cb58c4e 0x4244c4805304ce 0x36260cb8195020a) (w 0x141c28e840b02fd 0x18c0a581769b17 0x362c6c4808b0f9e 0x1f4c65a81c905a2)) (q (w 0x1ebc30c8327034e 0x32c44298be103c2 0x98a65ac0a50c4e 0x414084898900a6) (w 0xa1c0428197032a 0x214c5f08cb50f16 0x2f8631387871962 0x24f4658c2870715))) (q (q (w 0x57c670801106d6 0x65c0ca81050212 0x56c5314cb597c2 0x214045801094c7) (w 0x42c65a4d898122 0x2f845318d89032e 0x4240488198996b 0x11bc52f8b569b1b)) (q (w 0x8840b18d8d0372 0x1864191446f8446 0xc7400443238c4e 0xf5c01f4a5f8632) (w 0x35e41b58972807f 0x27b24b9c2430122 0x25cc0cb81950212 0x2440dc49ed94c6))))))) (q (q (q (q (q (q (w 0x1d825abc22114c6 0x363e0a78d8d834e 0x65c0ca81091a2e 0x7841108a6316ae) (w 0x1ea25abccb517c2 0x4240af814f1b1a 0x32d40f08197032a 0x32d26c8cbe114c6)) (q (w 0x2440f087a91b1e 0x2f845318d910116 0xd2c30f82c0996b 0x2d5c3138cb514f6) (w 0xc8a5abcbe114c6 0x15c0dc432383c2 0x20441bb8814996b 0x2cae59588b49023))) (q (q (w 0x363e3d085f30f39 0xd22408c6271021 0x36460af8195009e 0x30441c581ff14f1) (w 0x2f8430c832303c2 0x125449f851a94f3 0x15b422f4d938c3e 0x128425484af168a)) (q (w 0xe2c0ff86231b26 0x7fc11c829b0456 0xc8c5ab8a790716 0x2040028a630c32) (w 0x4240c981970052 0x2dc4287432397c2 0x36444084a798a36 0x2f845ab832314c6)))) (q (q (q (w 0x204616583428647 0x2d5e42d83771081 0x33fe0ca8cff068d 0x1caa6c9c6030cc9) (w 0xc8c5ab46b78d6e 0x364467f472b9766 0x2ece0d387ac96af 0x1cae4f5872b0711)) (q (w 0x35cc0cb81090f6d 0x16a24f5c72b0122 0x19941118cff881a 0x36561698c110cce) (w 0x1eb4514ca290711 0x36664f586b51b2f 0xde4514ca290f49 0x27ae4f586b51b32))) (q (q (w 0x365a514ca290d69 0x28a635a8a2906f2 0x6526cbcce10329 0x1cac6868d9982be) (w 0xe244b94d859b0a 0x36144ee872b1222 0x1ea453187b69223 0x28a4488872b0116)) (q (w 0x56c0ca4d8593d6 0x24446cc87a89b37 0x366c6c289eb1452 0x333a488ca291b0a) (w 0x18a4f5cbbf06f2 0x28a60bb817b081e 0x25ce39589731755 0x36060488d810709))))) (q (q (q (q (w 0x36161c5825d0691 0x360419181130325 0x53c4b981950122 0x25ce48881170e56) (w 0x36226c0c22319c5 0x1cac048808b1b1a 0x36360ca89731222 0x216a6ccc4a30a3d)) (q (w 0x22126cec72b13da 0x1cac4f68d9d06d6 0x3676111858c93db 0x2440cb802b1261) (w 0x338c5988d0c9b3f 0x90c1118d9f037a 0x337e30e8cde9b3f 0x2440cb81091181))) (q (q (w 0x57c3958d9f0ef6 0x18a26cfcd8d02c6 0x116a6d0c5330aa2 0x2dcc28f8a79073a) (w 0x302466f4d539aa6 0x45c1038d531b42 0x1cac14482871222 0xb40158a510712)) (q (w 0x58c0af8973032e 0x2446cf85711b1a 0xb2c13f8a5f0646 0x27b46b4838905a6) (w 0x81e4f6838b0e56 0x1cac14381a70021 0x25cc3b089ed1222 0xe2c6c6815f040e)))) (q (q (q (w 0x25ce6cd820793da 0x198c5bf8639098d 0x143a31cc51b16fa 0x27ba331c39b073a) (w 0x56c6c24a518b1e 0x30263318b7c96ff 0x1cac1038b7f12e5 0xde4403420793da)) (q (w 0xe2c35a497390c6 0xc741c649ed840e 0x200c31187fc96ff 0x354e30f87fc99bf) (w 0x88c6c2c61d0a5d 0xaec06b8ba30bde 0x2c0a98a288577 0xf6c52888049b1b))) (q (q (w 0x13c42698c430cb6 0x1c3409b81650ffe 0x29ec3aa89c50ea6 0x294631188028e1b) (w 0x1c34319855519bd 0x20245468d8d0f92 0xb4c168880b0576 0x9fc14382f10632)) (q (w 0x19cc1c4880d0566 0xa244b9867f0cf2 0x27b413f828313d6 0xace103872b0d6a) (w 0xaee3328cff0ccd 0x2e8c1c4822305a6 0x337e0d087888e1b 0x27ac38682b306f2)))))) (q (q (q (q (q (w 0xa1c13f82890506 0x1ad4488872b13da 0x128c28d42b3840e 0x1cac1438cde8e1b) (w 0x81c35a83791222 0x27b610386b50716 0x1fea67fcd950711 0xf6c21b843b1782)) (q (w 0x290439f857b0b96 0x11c26c6c7630ed6 0x36562f7861f09b2 0x13a462188091b0a) (w 0x361640286790ce6 0x200c01883b908b5 0x2b944a9811116e6 0x14745be84a3007e))) (q (q (w 0x45c53d8d850a36 0x202c16982cb05e2 0x96c12e89110632 0x88415981b91b1a) (w 0x33fc40685910416 0xa0c4f58389100a 0x1e04144897304fe 0x9a439586b5050e)) (q (w 0x19e433e820713da 0xe2416583450ce6 0x1cac13f828313d6 0xd1201fc2070d6a) (w 0xe24165803f1276 0x27ac4f682430652 0x1ad4395827f0506 0x81c35a838b040e)))) (q (q (q (w 0x4466948382807f 0x81e22784550741 0x96e012802b04c9 0x7cc16483fd12a1) (w 0x197432d85c7046e 0x17320f9c6850b92 0x1b5c3ff42b38b6a 0xff64ca880d0c8e)) (q (w 0x9dc2e4c5550b91 0x19343ff46b58b7e 0x2d045ef472b9012 0x26543344911873a) (w 0x1f240d587809277 0x25ce30c87fc92a3 0xe2a4f5c3df09a5 0x115c1d049ed8512))) (q (q (w 0x2b960ac84e288af 0x2f7e34285911865 0x247412a80430679 0x84c2dd8653121e) (w 0x34a610985789867 0x17fa6c2c6490d01 0xfb421845ff8ea2 0x149449186809b1b)) (q (w 0x78409749238c96 0x367e5d688369b37 0x36863d686270f6d 0x23042c6825d0715) (w 0xfd445d8d7707be 0x4dc4b688ab02ba 0x19c048808b012e 0x10dc31381970326))))) (q (q (q (q (w 0x22c5864d7789d2 0x35dc1768d2d0d3e 0x2b3c5b8851f0a36 0x189c31288850ffa) (w 0x2f841c44d778946 0x35dc42a885b102e 0xda41948aa70bba 0xdcc1b88d9f06ea)) (q (w 0xf461e8856e97c3 0x116a2b7c2831629 0x19726bbc39d073e 0xfac27047458e8a) (w 0x9fc1c343eb89ea 0x368e02782609b3f 0x35e26d2c3d30075 0x65c6cd81930192))) (q (q (w 0x7841c4878701f6 0x369e31387fc9b37 0x25da6d1cda304c9 0x2efa6d4c39b1732) (w 0x355a6d5c295051e 0x2efa6d6c44708b2 0x34e26d7c31d0632 0x3c3bd4d398736)) (q (w 0xc7418c8a5f001a 0xa541478cce94bf 0xa341498cce9b63 0x36d627c895c9b67) (w 0x1a926dbc4b310b5 0x146c28e8db98952 0x335627a8cd49b77 0x36f65a082070535)))) (q (q (q (w 0x2512305c60b0741 0x12bc5a549458b76 0x335666a8b6c9b7f 0x370607a80f91029) (w 0x24fa295c23f0a55 0x42c696493f81ae 0x33d61878cf49a5b 0x3702017c02f19dd)) (q (w 0x181427d4cef81f6 0x2d1e3428b4689f7 0x34ea4a7c00f129d 0x1a0c6444d3b8c92) (w 0x2cee3428b3a9913 0x205a6e0c0f9184d 0x3c59347cf8f9e 0x2e6e2888b9a964f))) (q (q (w 0x2492419c6471065 0x6d429a4925879e 0x14d60e589d8836b 0x34a24ecc5b31ab1) (w 0x1a2435a4d298ca6 0x1d5e34187568d6b 0x310a623c619188d 0xdb45254c438c96)) (q (w 0x33fe0e58cfe9497 0x269a493c689124d 0x1a0c5c749a7800a 0x2f5e3428bd6971f) (w 0x31025f9c39b17e5 0x14e46164c418d12 0x331e29b8cc6985b 0x358a29cc539196d)))))))) (q (q (q (q (q (q (q (w 0x6bc0e94cb786d2 0x74e29b8a48835f 0x248a524c5af17bd 0x16ec58f49238b6e) (w 0x2f7e3448c2e963f 0x27e04f80050141 0x310a050c5bb1a51 0x16d45254c2f8d12)) (q (w 0x2e3e3218b8e9497 0x2922621c687196d 0x1a0c48d4a498c8a 0x2c7e3428b1e9237) (w 0xfe265bc23b0b51 0x216a694c05509b6 0x28a26acc38d0646 0x37e00580df0296))) (q (q (w 0x9fc1418b27184a 0x1e1c1438789102e 0xdc41b988370652 0xdc46618cb89453) (w 0xca440b8197032a 0x1eb451487cf0a5a 0xca43c38373106e 0x36dc6cd452d86e2)) (q (w 0xdcc41b83690a5a 0x3564194881706e2 0xdc419488170f0e 0x14b6292854486e3) (w 0x346a3c3c0051825 0x164c4c547cf87da 0x28a619383868b27 0x2c9e143828919e5)))) (q (q (q (w 0x9846d1823b0459 0x309618483869827 0x14a2679cb5f0a3d 0xffc1fa4d598e3a) (w 0xda45a183709ac7 0xc341848c0e9687 0x366e0a58a94981f 0x1d6a6d1c38b1685)) (q (w 0x1b541834c239846 0x323428e43078d5e 0x23842aa88f48d5f 0x36de0a681948dab) (w 0x116c28c4dc38116 0x37161ce839f0906 0x16142c180570451 0x303e60783888453))) (q (q (w 0xdce1b98bad06e1 0x2eb608181071a19 0x426e3c097032e 0x37260cb8b7b020e) (w 0x65c5bd8107103d 0xbb45854dcb9b8e 0xdc40458197032a 0x10ec6e54b0b86e6)) (q (w 0x10ec3c94dc99b92 0x35418482ee9b97 0x207c0818a95001e 0x3724048825f1b96) (w 0x2c2c1b886271b8e 0xdcc141827f050e 0x2140cb4b0b9b46 0x189c58588849b8f))))) (q (q (q (q (w 0xdc2585c37106d2 0x2c2e1ba8b0b1b4e 0x3222557c095155d 0xc241c44dc986ba) (w 0x9fc1418bbf1b97 0x368c1b883751376 0x35542d6437586e6 0xbb458649bb8b0a)) (q (w 0x155447842ed832e 0x2b544c34dcd91ba 0x6541768103020e 0x214176caf3032e) (w 0x7240e58389053a 0xdcc6d183690652 0xa761b883750b86 0x35a4006800f1a19))) (q (q (w 0x208a6e7c27f0506 0x368c6e8c27f0506 0xa741b8862706e6 0x2a5406a82ee853b) (w 0xbb46bc825f0206 0xdc41b48329053a 0x97e1ba83731b46 0x35a4006800f0e29)) (q (w 0x291214ec28304fe 0x19cc38a87770aaa 0x368c1348be10cfa 0xbc430d86251616) (w 0xba41b982eb0616 0x35c41ba837104be 0xdc412f837305d6 0x19cc52242eb86ea)))) (q (q (q (w 0x368c1348be10cfa 0xc2414e42ed9616 0x1554176429d9116 0x189412f829d05e2) (w 0xda41b88da306e6 0x9fc184800e853b 0x7fc175829d1126 0xdc41b4861b04be)) (q (w 0x1dda12fc3731b46 0xa76004800d001e 0xbae00283f10d21 0xbb646285f31191) (w 0x230a185c3df0af9 0x97c14483698c4e 0x2d0c1b88da306e6 0x196208806484bf))) (q (q (w 0x2c521b8c0cf068d 0x183c62b4373852a 0x141c5a243758b4a 0x3400781bc8823) (w 0xac44a74a458012 0x23bc2f988ea9617 0x2f86141838c9687 0x18ca593cb2710b1)) (q (w 0x7941a34c578aaa 0x25464f41e582ca 0x35a6111897c993f 0x1c5a6b8c03f102d) (w 0x2ab45a3471787e6 0xae615c8344955b 0x1fd2188c3110711 0x35e66d3825f007e)))))) (q (q (q (q (q (w 0x2d1a307c60f0cc9 0x17f44c54da38876 0x369e0d487c89317 0xaec3078ca30c21) (w 0x328c11f860e9947 0x26ec11f85849947 0x190c3b28c889ba7 0x15542a247658d06)) (q (w 0x375e15482de9bab 0x1d1632187450bc9 0x16241058d0f04a9 0xd7409f86c90f7e) (w 0x1df453182790f5e 0x23404387c10f52 0x2f0421889ad00ce 0x264433b867b0cfe))) (q (q (w 0x144c3d28b530f56 0x323420685070f46 0x2dbc3db84af168a 0x18ac28b84e90f72) (w 0x343e31187b68d93 0x1edc6ecc4f516c9 0x20a641487b69bb7 0x20a43e286c90a3d)) (q (w 0x12bc4c746c99bb6 0x1edc36487c7132a 0x17cc30f87c28d93 0x241c1c482f10c66) (w 0x19ec33885cd0e7a 0xac02981b69053 0x9940cb819516f6 0x9e43d5809704c6)))) (q (q (q (w 0x6ac3d8882904d2 0x144c3e287a50aaa 0x1edc3e386190f46 0x1f04281877d0f72) (w 0x1a94224898d132a 0x1b2421b8443088e 0x2cfa364cd0f0f7a 0x42468b882982c2)) (q (w 0x2ca259fc7b716ce 0x14543d28b3f09b2 0x13d427983a1078e 0x1b243da87b716de) (w 0x2dbc27a8b450a3e 0x345a364c6c90f6e 0x16cc4fc4b298212 0x1bb41c149f98b6a))) (q (q (w 0x3400787a88ddb 0x293c19f4b3f8012 0x139426f813708ba 0x243bd4a4f84be) (w 0x6e25b3c00f001a 0x207a687c00f0012 0x345e007800d0012 0x376e2df85bb11b1)) (q (w 0xcf26eec1390fb9 0x5146ee4ddf8ca6 0xc642d288229bbb 0x199430c8389063a) (w 0x22d22d2c3890c76 0x192c43b463b80e6 0x3b43db4de18c9e 0x5ec02580629bc7))))) (q (q (q (q (w 0x97c693406382fe 0x4fc0a287c89a4f 0x144428987fa9bcb 0x378e6f1885a9bcf) (w 0x35b64308d6d10b1 0x359a6f4c00d0021 0x25e420f4d67801e 0x76446f497984aa)) (q (w 0x15fc2e94deb90ce 0x1a146c2457f87ee 0x1146844d8584be 0x2eda022c25704a6) (w 0x240c16e4bb784be 0x37b648283829a13 0x18cc2efc5df0a89 0x37c610582529bdf))) (q (q (w 0xb8a684c1d91a11 0x37ce12f80bd054e 0x37d607b80ff0371 0x18d431983c50ac9) (w 0xdbe1b78d789bef 0x349a1bdc37b1af1 0x1b4c6fcc6330a82 0x97c48a86b10ea6)) (q (w 0x1834560895a9bf7 0xf4c054803a8c1b 0x2ce447b888e8153 0x21840ec88d891ef) (w 0x22c259cc257128a 0x2c626fec5c10b76 0x1a2c4764b198d0e 0x16440504dff8d1a)))) (q (q (q (w 0x380e2838b989c03 0x21ba702c4b30fb6 0x131a703c25f007e 0x21466b4e098916) (w 0x382e1e4851e99af 0xec42194e0d99ba 0x30521d8c6a50126 0x175a707c6850876)) (q (w 0x1542708c59b0532 0x382c1d041e383c6 0x22aa3a4cb410e92 0x5344b649b19362) (w 0x2d5c0c94e0b9ae6 0x1ff4709c14f16af 0x385e1f9858c9c2b 0x2eaa70cc1cb1375))) (q (q (w 0xbd434c4e1b810a 0x53c6394e1d85fa 0x54e0a9896c9c3f 0x33ea4edc14b13b5) (w 0x232432488c505da 0x3886042819499f7 0x3052711c7410af1 0x25b260ac6450b5e)) (q (w 0x5345b54e259782 0x38a61f68bc09c4f 0x147a715c1430d1d 0x4e43ed4e2d9732) (w 0x38c64b288c29c5f 0x16bc2c88e231b09 0x11642eb4e238c92 0x168e2d186b09c67))))))) (q (q (q (q (q (q (w 0x111c5e6839d0e91 0x16741f38588979b 0x26ac1f68a1a9c6b 0x38e6224851e9c6f) (w 0x146c71dc503040d 0x2e6471fc51f1c7b 0x1e4c3ed8e41981a 0x68c3db81a5033e)) (q (w 0x2214722c7fd1c87 0x286c0a28bb69c8f 0x2aba724c7fd1176 0x654067896d088e) (w 0x25c46182eb032e 0x187445f8a330b62 0x1aae09b86aa9c97 0x24746eb833b01d2))) (q (q (w 0x3936154825f1366 0x99412d80cf036d 0x1e141348197032a 0xd4c3248e4d0dce) (w 0x12d44b241b7812e 0x18a40db82f90f6e 0x25c46182eb17fa 0x22fc5678a330b62)) (q (w 0x2b52726c85b118a 0x6dc0ca869f0a96 0x1adc2b241b7812e 0x7bc1e2801903ba) (w 0x18cc31a8dd71a4e 0x1ba43aa86cb0f0a 0x2b5a00cc68704be 0x33ec32e820b0a46)))) (q (q (q (w 0x260c3a389c50672 0x6dc45585b30032 0x90c12f8a9d1526 0xd4c34386490cae) (w 0x6de29e88c50552 0x39340db86171385 0x221442d88c11c96 0xce42ba8cfa836f)) (q (w 0xbec00c89830e8e 0x29dc54e8a930552 0x16bc2db88bf0c3a 0x90c42d825f036e) (w 0x22141a986490cae 0x2ae409b8ad88033 0x6de12f8197032a 0x1f6a0eec27d13b1))) (q (q (w 0x6b40d587b713b6 0x244045879312da 0x9a412d41ef810a 0x1b9c112896d0f0a) (w 0x65448e8ab9019e 0x19240f781b7032e 0x391c438888506a6 0x152e029896c836f)) (q (w 0x33c5868ab90056 0x7bc0cb81950acb 0x6de7238885036e 0x18740db86151385) (w 0x265c6b98aca836f 0x2b541058bb712da 0x2ae409b80cf0aca 0x7bc0cb819501d2))))) (q (q (q (q (w 0x1924438885b0552 0x2b3c43883530d0e 0x375a2b2c8c5110a 0x654074813713ea) (w 0x2a7417d81ef032e 0xaa41a9864904be 0x6dc2b2853d118a 0x21c4442885b0032)) (q (w 0x96c2a540199c8e 0x1f6a0dbc0cf04c6 0x6b40d587b71c16 0x7bc0cb8195019e) (w 0x4e46da87da8a97 0xb440314565826e 0x33ac1c48b730aeb 0x10f45f946b789f2))) (q (q (w 0x276e5cc8b2c8eab 0xe2c4facceb1ba1 0xe7c27a83e49527 0x2b2e30e88be87cb) (w 0x68456bcceb0f6d 0xa1c13f87931046 0x159445d4ad98506 0x2b641c54565828a)) (q (w 0x3612586c0190ffa 0x22ac5ba89d90e7e 0x140c08983a10762 0xf442c085509b0b) (w 0x2dd26e8cc9f04ce 0x140c37883a10762 0x2aa403180e90226 0xb446c38b73032e)))) (q (q (q (w 0xe2406f82f10632 0x1bc2705c82310b6 0x2aba725cbb71862 0x44c1ec802b1ba2) (w 0x6540cb8ceb019e 0x22fc45580970c2e 0x16bc2d885b31182 0xa0c13f88c31046)) (q (w 0x2c3400c838b0512 0x27d64fa80189ba3 0x65c2aa8d8500c5 0x29dc5518b730d6e) (w 0x37c18c82d11b0e 0x1edc0d387db0712 0x3744586887113ea 0x208c143879304d2))) (q (q (w 0x230c342828304fe 0x1ade2ee80190512 0x1f6a4facb83176d 0x1e4c3db81a71c16) (w 0x1adc46282a919d6 0x9fc46188230d0a 0x97c1448283050e 0x64438864910b6)) (q (w 0x641c58dd1161a 0x1ade078868e8033 0x6da586c43d1731 0x6540cb87930516) (w 0x208a6c2c1ef0a96 0xe24141827f0596 0x8f40bb4d878716 0x382e5cc851a9ba3)))))) (q (q (q (q (q (w 0x382a726c55514ed 0x393e32988c10b3e 0x2e62728c02703f9 0x11f43004e538812) (w 0x1d1c09b8c168c03 0x97c72481f9176e 0x13dc50d4c178c9e 0x318c25c851a9c93)) (q (w 0x6de0db81949cab 0x152c3c980851b8e 0x6de0db81969caf 0x5fa72cc1491771) (w 0x81c0568e5b891a 0x1e4c72ec51b0a3a 0x1e4c04281b70a96 0x6de72388850a96))) (q (q (w 0x2c3e12f864f161d 0x146c28e84bb040d 0x22142a587931cbf 0x945c24e619c8e) (w 0x2e0c0c9819509c6 0x6a43db4b85826e 0x22140db87db1cc2 0x163c4978632836f)) (q (w 0x5aa730c5c90aaa 0x65406789631a6a 0x265427b8dc708aa 0x2140db80191192) (w 0x14244644d359c8e 0x5aa0dbc1b70032 0x65406784db174a 0x1e4a723c431032e)))) (q (q (q (w 0x6dc3ed8d350356 0x152c3c941b7910a 0x2b643fe4d358516 0x10ec70688aa95b3) (w 0x110c7064e63886e 0x22ac2d98bc29c1b 0x19942c78e631c1a 0x22ec32a825f1186)) (q (w 0x110c7234bc39712 0x26545e18b75012e 0xb4c5c486670a12 0x1e4c3448ad90712) (w 0xa1c13f88c31046 0x21c413482890506 0x231c0db80191192 0x2b660cd87b68033))) (q (q (w 0xe2a5e1c64f1189 0xe2200cc1b70032 0x391e4118e0d8632 0x641c5828304fe) (w 0x16fc54e4019836e 0x29da0dbc62b1082 0x37cc5db4e638552 0x97c35886d3054e)) (q (w 0x83403d8a869be7 0x95c17b82f30422 0x1ac44df8b1904a6 0xd4c0ec8df304be) (w 0x94a732c6490d0e 0x1ac44df8b1905b2 0x310c12f86870c92 0x128c27489189887))))) (q (q (q (q (w 0x270c176851f0a3a 0x23244428687118e 0x187430b88c5088e 0x170446188bf1156) (w 0x246642085b50b7e 0x1a4c38d85291915 0x54733c68f0d2a 0x94c1708211041a)) (q (w 0xa9c48789b31202 0x1bb437382a90542 0x1a1c12f87850222 0x147a734c1d906a6) (w 0x1e4c22c8beb18f6 0x9a413b82751186 0x1c74108869698f7 0x149c19c81d7017a))) (q (q (w 0xaa46938dd7161e 0x208444c88c519f6 0x39ae464864904be 0x26cc48e87711596) (w 0x31ec73487850dce 0x226445e88211232 0xd4c46389c30ae2 0x6442088c9110a)) (q (w 0x1e12734c87110b6 0xe82482c25f120a 0x175c51d8e6d881a 0x318c737c51f1477) (w 0x1e4c22c8e7197d6 0x230c482826904ea 0x84c46481d9103a 0x734050481d9182)))) (q (q (q (w 0x1a54349871b0b2a 0x34ec15482a70d1e 0x24745208c330672 0x241437381d703a2) (w 0xd4c324825f0f0a 0x39b463145958426 0x244422c85d717d6 0x9dc13a88c30f26)) (q (w 0x207445f859504d2 0x22644e18e691182 0x210442d8821117a 0x232444283531232) (w 0xea22cac8710032 0x15142a4855f0836 0x1a4c38d86fd0a52 0x5434786950d2e))) (q (q (w 0xa9c4d9890105c2 0x84410682a90542 0x241408886ed0dce 0x192412f8b190f0a) (w 0xea60ec83530d0e 0x38e434a806b0f25 0x8344558257037e 0x310c73289bf0422)) (q (w 0x22f444c86b11be6 0x1a1c324825f1042 0x2a8220dc1d906a6 0x1af44c183390552) (w 0x157e324825f04a6 0x1bb65a084f316e9 0x1bf628d851f12ca 0x1e4c40ec1ab0fb5)))))))))) (q (q (q (q (q (w 0x24162618e391a82 0xf4c5788e191091 0x2dd427c84f30742 0x157c10586fd120a) (w 0x2dc428f851b0836 0xbcc17c87b70986 0x7641d482f105ee 0xd4c41088bd1132)) (q (w 0x2a7463d85711192 0x157a1d4c62b10b6 0x8242ed441b86a6 0x2d7c261840d081e) (w 0x1e4c22c851f0a3a 0x9a413b82751186 0x1bf60ec8a9c8abf 0x2304109855f0836))) (q (q (w 0x24642ca862b0752 0x210442d888506a6 0xea643888c90032 0x106e12f8b0305b9) (w 0x21042cac5bf1595 0x9465418250920b 0x302a482c0191209 0x63467d80ef01e2)) (q (w 0x1b4436586a10e8e 0x1b4612f88211132 0x29da48cc2fd150d 0x3c47334a8383b2) (w 0x97c1508335031a 0x3c417a89189607 0x37cc58182e305ba 0x1b4c3bc86a103b2)))) (q (q (q (w 0x97c3ba87230d62 0x94a48cc20d0422 0x74416e4b039836 0x2f141704b1985fa) (w 0x84c12f8b029817 0x5041538bb89607 0x7445814c3384be 0x9640c382e29607)) (q (w 0x75c0e881b49887 0xce40a1835b1886 0x26fc69d8c331772 0x192435886a30da6) (w 0x13a460b414384be 0x6d260bc25f0eca 0xb8c17e80ef01e2 0x1ac436981d91bf6))) (q (q (w 0x349a63dc2a904be 0x1c7470e869903a2 0x305c1ab8c7b0a4e 0x1b4c41088bd0ae2) (w 0x84412f86490d62 0x1ff41548143041a 0x305e10988c08287 0x2a7e12c81d9153d)) (q (w 0x1a4c29481f50a89 0x1e434b868f0e3a 0x764129825900ea 0x96416d818c83eb) (w 0x1a4c0a08e2a85b7 0x310c1ad81d703a2 0x26fc5dc83391a76 0x192435886a30da6))))) (w 0x14184be 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,117660227911855),(23,109413622153383),(31,12550848575),(34,225993278109537287556041821817481411195216556070158342),(47,779209057533853835),(49,8117486221324723585168),(50,1067447680156934282),(54,918844286824349742),(79,927837191354318991),(80,13355929156955920621615),(84,941344690694856838),(111,6678496061240477114512),(136,2596309380213084979248401463246886),(143,66498926681891257304948876),(160,11693407044962990211445988678546325955112494972959),(161,175867426349986655972222974969877901043646885838381103),(169,7896048723000072159366),(215,2089335797133173826439968242941962),(218,29922832695026112912244742),(219,136903560380527),(220,94018043199622),(221,842266598605668486),(222,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(230,194621209362531),(233,2454431560583041301546289728946210),(237,111829918476951087208980562),(238,111225898279992691517825041),(240,12416393279),(241,8560329705973257461895),(242,120410080764051),(243,1035927981531660455),(244,1035925232752582790),(245,1035927981128999046),(247,963866538196197441),(249,2329668603827992449123508991316224334333540157312899424290),(250,147287824056940923084251936788759133005732328087292291058418049042),(252,15348267597156242407486),(253,1058448729185902765),(254,1049465169229701254),(259,14228791441),(260,8597119583838369095820),(263,2170465435547780508135207559380998),(266,6899798441129872670736),(267,2028384577127457100133599765872650),(269,792729753295634571),(276,8707921672960638042284),(277,1053937981860438154),(278,1053944578930204810),(296,1257648061335378439182663844937742),(301,96768768532615),(303,516155),(317,2329632686237818421138839405581404890183520599456237453346),(334,1116991675178483832),(343,11289668611578937106450),(345,111225898279992691584794671),(348,133603213631658),(349,1139544862251368620),(350,837771247731761298),(351,1089973376620331187),(352,1089971177462849682),(365,3367801826284673290040621552354445682041634830),(371,100617394946216),(373,8671005660219421343883),(374,1135040161366614133),(387,2028399433919380983149711151349784),(389,896305464738879200475201789994),(392,16711688375),(401,118209916428351),(403,1116994424628682904),(432,95663820357678),(436,16107626608),(439,10603733055),(440,102816283811987),(441,132504104657065),(442,9335169527061702672557),(445,10603716655),(455,132504104665233),(460,30226244894692669781499910),(468,1135024766727962806),(469,1468229558448218118),(472,954876933946204295),(485,1049465171377447046),(488,1117024664621293736),(492,896316391606640786),(494,2332724719933924086383570313297926),(496,8634067138824709456076),(498,1089991520709894349),(501,986403780873633931),(507,9298244509318241820880),(510,995405479415865374),(520,121510599254173),(523,2332742054721694262400277683683342),(525,302075505649895039029792292902),(533,12885680192),(535,932356186828955793),(544,1058459725644046478),(555,1085484072456257681),(559,1085496718383546573),(561,1522266157712302098),(567,8080642281020750913695),(568,995415378779332754),(589,120407194714251),(591,76171292834334579537576138),(597,119309226336310),(598,119311441690777),(602,136903761952921),(603,7933005262641651941512),(606,14832836817),(610,130306826453197),(637,1139544312226996437),(638,139103053766856),(646,139103053611165),(659,194620672491619),(660,194621209395299),(661,130307833077937),(662,108203104102101054196080678),(663,15705358563),(664,1859799),(665,16242262243),(666,1139547061408850093),(668,2535600817311215543840439949131810),(677,963866538195558417),(687,1121513959321903151),(690,117651703848987),(691,1121528814205984976),(695,106115154436265),(697,20106865613482366968483541180318138385),(698,66498447183652126515765392),(703,76171219011325088962838731),(709,16309026880),(713,153825742750172195952898288667683769876514),(714,133605024981039),(721,2596450519885927753596649456615450),(722,139104932995265),(725,9298244509318241714380),(740,911162559004888583535338512432),(751,886402246914341514360197537830),(752,7707632599821125204926016757661747),(758,102815747006603),(767,15053101674829869383732),(768,13724936103172250427444),(773,1139545409590984885),(774,614092315121309640780722897103),(775,1139547061408858292),(796,1139540462862516376),(797,8929151935873978343439),(798,864791194617643062),(817,1135028616763613340),(832,15643415502335595233342),(839,14351864145614343323654),(840,8486466158039661658246),(841,14315123789751604543522),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,20771479611374824904953459660200058906),(846,111611101692043),(847,1058442130840871051),(848,3514655),(849,3547451),(850,14228791503),(851,3318039),(853,932341340804661275),(854,3547423),(855,119310971920584),(856,15938563407514948059198),(857,3187043),(858,111225640025577860217970735),(859,963137299869344482792256454666),(860,2596450521700091462463364203692094),(861,63174011824143693233062032),(864,11179303436497883742270),(866,21269940117222110271070761202089246734),(867,2777395),(868,121506236194840),(870,1135039063399211201),(872,232740850064943766027384199002760621574882149244452874),(873,3547447),(874,9298276032309361516649),(875,14832853192),(876,98416962224275),(879,118208171458695),(881,3350845),(882,80273610948675),(886,8892326056707424370783),(887,3547457),(888,2596450519885927753594450164989974),(889,13356005721448725102666),(890,3318099),(891,14942313105852063088706),(892,15052993570294320398402),(894,65974389039143),(895,2596428236361126785952045410631750),(896,2842959),(898,3481935),(899,3514703),(900,711649014735487006),(902,1802329),(903,3416411),(905,3514715),(906,1035908187906162790),(907,1058466323049701515),(908,1089951383434608754),(911,2454451367624186462040841685164049),(913,3449191),(914,932356186829086879),(917,1089990967195295774),(919,3023211),(920,1094495120404332698),(922,102815746965555),(927,3481969),(928,3481963),(930,316950433269082905973854011442),(931,3416435),(932,1085484072322040010),(938,1035948325181448397),(939,309521584070549424159477661725),(940,118209782210714),(943,1080944184179867760),(944,702641815480746012),(946,309521584070634995852744572988),(947,2596457951153752797660602337820734),(951,13614273654227544555582),(952,3383667),(953,1067474069576982676),(954,15495841549745918820414),(955,1116972981198831736),(956,15790989454925271646270),(957,1053922586415644778),(962,11806479192865622130736),(963,981886983818403975),(980,684627416971264024),(998,94905289007684416478355482),(999,1058466322848104590),(1015,911181903773496907051444265040),(1031,124826313759667768529502267),(1032,842274847291949210),(1034,819735405792378934),(1035,102266796490815),(1037,981870490875461722),(1038,117658213687313),(1039,927821796849270862),(1041,117659825176744),(1042,981864992377716826),(1043,114363102478407),(1044,120410617405579),(1045,623996742093032377856596467912),(1047,623996742093032377856596476104),(1049,94905288935628472513347613),(1050,1135006073687965820),(1053,8670951612624236003466),(1058,139104396075209),(1059,16980336848),(1060,65289816507438526236926088),(1061,139104530301109),(1147,8855301942176215605295),(1148,126457662546031),(1149,8929215044004330766538),(1150,837771247530205330),(1151,131956831797359),(1152,3383655),(1153,93998041037983202765258790),(1154,1094492369678942319),(1155,3449209),(1156,9298240006267967611082),(1157,2596448045819939104729817162383408),(1158,1139530562760556622),(1159,3383599),(1160,1135039612953878729),(1161,13872496542763753201752),(1162,15237587132713985097790),(1163,3088695),(1164,431409340640341913641355604113113533805832358292923431758234663510030),(1165,2535600815195263237065514183548953),(1166,3383611),(1167,118208171548814),(1168,3481959),(1169,316947410622438425180156444710),(1170,9335137988668561154249),(1171,302093943871829718097587798078),(1172,1058466873409683663),(1173,119311240405195),(1174,977397681265098894),(1175,139104060407925),(1176,1058448728514674830),(1177,747749032988717620942231429162),(1178,12550619179),(1179,3023151),(1180,111527465422395325798498342),(1181,16980476104),(1182,7084391984856363483200),(1183,133055739748507),(1184,102266795728959),(1185,131956831281259),(1186,91277847263391892245962766),(1187,102266258858047),(1188,932354533937168400),(1189,968374535870169230),(1190,11437526296992653131814),(1191,98968060395688),(1192,711654512695713822),(1193,309521583996834513706558095408),(1194,2629947),(1195,97020798308884142606401578),(1196,995401079087382592),(1197,1139543212648366288),(1198,14765744282),(1199,869297544836251801),(1200,1121502420356202632),(1201,13960290457),(1202,16175005903),(1203,118208171557017),(1204,87421510426678),(1205,113811198828698),(1206,117657543196806),(1207,968361341327933576),(1208,6715330993793694294070),(1209,16711401502),(1210,2535588437305806314868764947439645),(1211,16175005897),(1212,18278791686639621810442803507880083470),(1213,3449143),(1214,102816149790890),(1215,139098758217868),(1216,1135026965348048954),(1217,3416379),(1218,1134987379708313724),(1219,864771402066083904),(1220,837749804301860922),(1221,170161290407195015609613930756355599433762),(1222,121510733422799),(1223,16980312271),(1224,1040449725382910154),(1225,16980238489),(1226,16980353224),(1227,284754923200821343185946230806),(1228,139102986444973),(1229,119861129502799),(1230,139102583464014),(1231,1139528363737342043),(1232,3481903),(1233,1080970025589129360),(1234,11437814525719537303574),(1235,515043509754858294182025461899),(1236,869296994879168658),(1237,117661569892447),(1238,9150670557827942711496),(1239,16616688732438838669006218255830958086),(1240,7896134292492503793759),(1241,3383607),(1242,1139531116812337362),(1243,626472622208433566263493066932),(1244,1117012568180719711),(1245,9298240006267967209642),(1246,2596450519885927753590051581509646),(1247,3547439),(1248,12953444525),(1249,1117010368218447929),(1250,3416445),(1251,134704738697416),(1252,113810125045899),(1253,113812004135051),(1254,819739253143093302),(1255,114852675792886374056296508),(1256,14315123807345938333762),(1257,1080977170870689822),(1258,13282155690358707970088),(1259,96217939001483),(1260,111225898279992691517685777),(1261,120410416447641),(1262,102815008759955),(1263,869297544769192109),(1264,986391133402873998),(1265,7084265876919165763648),(1266,716150965162065966),(1267,842260551895662682),(1268,1058448728581857446),(1269,856691383371008017142481805338),(1270,16174817455),(1271,1062978718233223343),(1272,132504104665263),(1273,2580791),(1274,36225803707070121378866782631746822194),(1275,302075505649890532680580415510),(1276,5866749241205663326232),(1277,120410952949907),(1278,3383631),(1279,138552827453561),(1280,138555109851265),(1281,1134993976173994014),(1282,136352327803005),(1283,136353804197953),(1284,136352327802993),(1285,93998041037983202765225998),(1286,113813212225695),(1287,1139543212514140381),(1288,16174817453),(1289,62871780463815627778539664),(1290,954877484105007302),(1291,139103993233608),(1292,12953510041),(1293,119861130018911),(1294,990912328639307915),(1295,1040432130981970062),(1296,1035941174596984862),(1297,1134992872366907451),(1298,16711688345),(1299,927847088032440384),(1300,9150454355355390812312),(1301,1117012564959494239),(1302,108203325476542386792874022),(1303,1117005967889727583),(1304,121508115734677),(1305,126458200178799),(1306,8929278060856559296542),(1307,9150670557827942449320),(1308,131957099716711),(1309,8892326058356893155504),(1310,1135039063399211180),(1311,134702591033496),(1312,3383659),(1313,309521584070648513799190675530),(1314,124806650757288),(1315,2535600816102068336287974356025400),(1316,37783101309060161110409278),(1317,34156139369243293977493518),(1318,3449203),(1319,4462672391595829908402342205997098),(1320,118208104022046),(1321,109714741005477705530802224),(1322,21270183535850636224066445277879730218),(1323,120409073901718),(1324,9298244509318241452204),(1325,1053937981860438171),(1326,8634062630277010899082),(1327,9187532497135450030186),(1328,102816619380883),(1329,118210050646163),(1330,66196621656182437952249999),(1331,112132592644706963880214608),(1332,287236849347511855016967454742),(1333,12550750259),(1334,12549775403),(1335,102815008735379),(1336,15200693644016407478328),(1337,8043708237934213775455),(1338,14429339750),(1339,933990),(1340,1135026967362044060),(1341,102816753819802),(1342,14056995511447220715576),(1343,2596457951153937292122937868648504),(1344,968376734893326426),(1345,62675854155815),(1346,1116998822675251352),(1347,2028404384168011861222355525255174),(1348,8892375592454631850127),(1349,98416962257043),(1350,9298275992726473170974),(1351,287236849347511855567058911254),(1352,10671570967),(1353,117660697616537),(1354,100615985512595),(1355,120408805466259),(1356,12953518129),(1357,8080637762026618306694),(1358,983142),(1359,747791043419203646337919041550),(1360,2039922),(1361,983154),(1362,14362796146),(1363,933942),(1364,120407194837134),(1365,11437247068317056966678),(1366,14056981996249687916592),(1367,936862533691826311),(1368,1053944579265749130),(1369,264948790594866604011866636302),(1370,2580783),(1371,8633913992245169733770),(1372,8486322025257252348046),(1373,1116976274834137143),(1374,9150422825756194070571),(1375,93695551328666912121282582),(1376,132505379938511),(1377,9298217479472999424154),(1378,94906986144187786790887450),(1379,747749032988717620942164279310),(1380,13825409102),(1381,16309207142),(1382,108202919603130169624551471),(1383,16242229475),(1384,3121467),(1385,113810125013127),(1386,129207784136843),(1387,117660697665560),(1388,117657944973341),(1389,1058466322848465038),(1390,129207784038539),(1391,113643491664804369251631160),(1392,1139543212648317098),(1393,13651694063531701583922),(1394,990912328639144093),(1395,2474607494346439441127606554247194),(1396,1139544862318485724),(1397,963853891261636663),(1398,7084261359569871495198),(1399,111830139837875022511693879),(1400,2040035),(1401,1859767),(1402,1581113),(1403,91277699838055891182370830),(1404,1117027414004408500),(1405,7933045819780329840787),(1406,139102986346675),(1407,990912328639144083),(1408,76472638732917312979525774),(1409,747774118457931705712264994857),(1410,267427390867306544109615136794),(1411,8486322025257252274310),(1412,14497259677),(1413,842273747646120104),(1414,119311039062169),(1415,11585073225236054728730),(1416,139102986641621),(1417,3416427),(1418,106115154444457),(1419,1085481323139809415),(1420,93696215411453015573782569),(1421,16980344941),(1422,2596450519885927753596649456681002),(1423,2535581007247054731934273276076046),(1424,93695551328666912121307183),(1425,109416530981314513498554442),(1426,132506722107501),(1427,62266800973118305089495094),(1428,7932816107608877383704),(1429,9298248997517256466510),(1430,14698610895),(1431,132505916866767),(1432,932332543839166510),(1433,113810125037703),(1434,8560226104488653357120),(1435,1080959577744744497),(1436,50183103494235256947628264095243165710),(1437,14020088508102268911676),(1438,9150449786876590481433),(1439,810742502202212376),(1440,16174973137),(1441,9298249016208954138736),(1442,14564384972),(1443,13577366650333239574576),(1444,1040449725315760270),(1445,121510733488328),(1446,8892375600151817486536),(1447,7084252354570109820987),(1448,121510599164104),(1449,936862535503962271),(1450,129207314825421),(1451,12550660250),(1452,14497259731),(1453,235225534455054903770786086934),(1454,132506990534832),(1455,16711885004),(1456,13892722830),(1457,13893214406),(1458,14430109900),(1459,1053941280395296874),(1460,3023159),(1461,87421510361227),(1462,981897980679020598),(1463,981897978665754648),(1464,1769677),(1465,136353804820632),(1466,119861130412127),(1467,2332712330861091518368676564910094),(1468,87421577486478),(1469,10671513742),(1470,1802441),(1471,136902151110825),(1472,118208171581587),(1473,981902376980406299),(1474,544758301532247704559598133275),(1475,1058466322915647686),(1476,16980541659),(1477,14765629585),(1478,2596450523211285630467598665105464),(1479,309521584070634995852476137528),(1480,2596450519885927888721682251628570),(1481,7674741834561635860620),(1482,1121528813870252208),(1483,9297978704020017471542),(1484,14564294809),(1485,104576031414278396255133725),(1486,8670987647470515396778),(1487,134702725243050),(1488,702645114417438744),(1489,12550750355),(1490,114363102093451),(1491,1139539913509396685),(1492,936862535235395729),(1493,102815008792718),(1494,6752296548333794738314),(1495,716157013214765195),(1496,124524082349806706056069180),(1497,819738698689257489),(1498,118209782210702),(1499,316949526353262664134387187738),(1500,2596450519885927753596099096821786),(1501,111228886720091576758796392),(1502,16711909583),(1503,810742502202261534),(1504,114363102478471),(1505,133055269265467),(1506,12953452601),(1507,132505044336775),(1508,1802321),(1509,15975159621249294188566),(1510,8892366589103936471242),(1511,136903963369680),(1512,14765654105),(1513,15906570445),(1514,108203325476542386793103430),(1515,2535603292889062664220725840937040),(1516,1139547611231781084),(1517,8671005660219488985293),(1518,8671005660219757420744),(1519,1020120927506570785450281861200),(1520,106115221545129),(1521,8707921672962785788108),(1522,139104530301141),(1523,111228886720091576758763568),(1524,12952477745),(1525,1745104),(1526,139104597409992),(1527,13873000952519625441368),(1528,120407194837142),(1529,8486488679886492393677),(1530,990894733030301844),(1531,76473708761179823231574216),(1532,6752292044734167334958),(1533,10670530575),(1534,1085496717980852429),(1535,70730683825120790760251596),(1536,8634058125577939419334),(1537,139104395944143),(1538,16175038671),(1539,990879339733221515),(1540,138553096478876),(1541,93698872256013835895619606),(1542,13758603409),(1543,869295345074798638),(1544,102816753819818),(1545,8744810635517526139046),(1546,316950433158366405036788400176),(1547,1053959964508676139),(1548,990912328639324365),(1549,1581105),(1550,1089973926376145066),(1551,94905289007702009469853725),(1552,76171182131347190535807180),(1553,113950002831892620136742992),(1554,106115154485424),(1555,87421241925767),(1556,139102986576077),(1557,10671472663),(1558,2535581007851665260734022372622370),(1559,114852565094406983399596124),(1560,10670530583),(1561,2596450519885927740083100654493715),(1562,120960977616971),(1563,120960976576587),(1564,132506990542953),(1565,8117522254519789093004),(1566,70730204205267426326708425),(1567,129359785583222627934887998),(1568,931042135182645058132490453033),(1570,8707921668564537950412),(1571,1085497266998477000),(1572,132505110683753),(1573,16174817425),(1574,132506990485703),(1575,132506990485680),(1576,1094504467595583690),(1577,916177787804466874361016172628),(1578,1085496717980950733),(1579,113643749955257346237980728),(1580,1058466873409495179),(1581,139104396075228),(1582,16443252917),(1583,7969822195092963901585),(1584,1090000317138518221),(1585,16175038676),(1586,76171219020326789786992841),(1587,76171182131347189529133243),(1588,129205167038618),(1589,16175038679),(1590,117109666349102),(1591,990889236411687060),(1592,986403230916870298),(1593,113810125045905),(1594,73148720008360226878767308),(1595,623994928667413969166757707983),(1596,599234011523580212577161568458),(1598,8486479672687237652682),(1599,1058466323519676623),(1600,8670987639222433071242),(1601,1103511116020621519),(1602,16980582608),(1603,1058470171206344843),(1604,14020088512500852293692),(1605,108203325463027739284398121),(1606,121510599155912),(1607,106115422691473),(1608,1058460275534053515),(1609,9298244509318241714379),(1610,1058460275534569670),(1611,1139543212648243404),(1612,113812742332555),(1613,70730204196260227071967433),(1614,1094477525197996179),(1615,1040445326933483655),(1616,139104395952333),(1617,76473708765688922161709233),(1618,911162559004888583535002779696),(1619,12953395353),(1620,139104596926637),(1621,14765686991),(1622,16980312264),(1623,139104060121269),(1624,12953444497),(1625,8117544775266705023116),(1626,111611907031174),(1627,1080994218401956011),(1628,6715331001493094449206),(1629,837755296490397713),(1630,9150404751430072582169),(1631,87421510344839),(1632,1094503917571096746),(1633,819742553490382902),(1634,940873120095352194018654511133),(1635,2535600816102142132265419658395682),(1636,1058448728715903115),(1637,837769594638655542),(1638,14832697501),(1639,819754099772031030),(1640,73148683047312037668110543),(1641,12214648886),(1642,8154438274960673464374),(1643,1085463728873529489),(1644,129205167055002),(1645,120960977551507),(1646,936862535235526815),(1647,819734300642762777),(1648,6899902026121131114550),(1649,8670987648019868237962),(1650,14765645969),(1651,106114684625049),(1652,106114214731921),(1653,12953493657),(1654,12953428113),(1655,716156463526002742),(1656,120956816351372),(1657,16711811276),(1658,869296444452053046),(1659,968388282986668167),(1660,1139531116342476954),(1661,916151800327005093586069315639),(1662,1103514961828012178),(1663,9335133471323024957615),(1664,8620303888645783627377463232553007),(1665,98416425255046),(1666,579425458483194356600140841094),(1667,940873120095352198417707663405),(1668,2231320090790193022059305056460842),(1669,102816082509963),(1670,788210208669253766),(1671,810742502403670154),(1672,1002751381274109157571668623366),(1673,235226743528457478738983337998),(1674,8855306447427124691088),(1675,927840490828922958),(1676,13208765033581938229286),(1677,986402131404865678),(1678,1058470171944542378),(1679,6862837375892594237487),(1680,129206173646957),(1681,129204025663563),(1682,15385134060407697850418),(1683,11437499272096421175334),(1684,1053963822531436699),(1685,1139531115805270173),(1686,100615985488010),(1687,111228886720091576758796336),(1688,73148092724475682144600210),(1689,599229175598864247485581377675),(1690,8892294511166785577025),(1691,1089992620221554834),(1692,9298244509316563935374),(1694,121510062317725),(1695,14497210525),(1697,8043496572600890507354),(1698,87421241958547),(1699,13892837521),(1700,8043744287073070301279),(1701,9298249004114326233178),(1702,76473192162267170350948556),(1703,1035947225669755014),(1704,111829918476951087208980530),(1705,16308748318),(1706,129207784546474),(1707,927828394320977935),(1708,224308023345251),(1709,864790096045736000),(1710,129207314784410),(1711,102815008792726),(1712,8855274911783164182555),(1713,981899631557959818),(1714,7600923336362504347663),(1715,1089970077414260850),(1716,129205167063215),(1717,7121253958802984001682),(1718,55500015417953798553689371923616022542),(1719,1139543212648366256),(1720,12215107647),(1721,96217938993287),(1722,120407194804371),(1723,1080981022584717456),(1724,10603716638),(1725,837768498281513018),(1726,100615985512601),(1727,6899847980176219652230),(1728,71032730812578761746538634),(1729,69519950030899164897984651),(1730,1085485169685815361),(1731,117660697649327),(1732,788217355763310608),(1733,13758603412),(1734,1058466322915647630),(1735,9298248963432396005392),(1736,12550660235),(1737,139104933011692),(1738,73753441132047226266411154),(1739,6899902026120258699318),(1740,1704025),(1741,100615985537171),(1742,1058470170803527855),(1743,106115221545133),(1744,10200989720),(1745,111225787599529898527817745),(1746,941344690761965702),(1747,711654507393826841),(1748,16174882969),(1749,8892199937224012447774),(1750,1085482419764977679),(1751,9187347845151808798750),(1752,8892199938323725557814),(1753,7121262966551994310710),(1754,14698127514),(1755,87421711663243),(1756,119311441731791),(1757,14765711567),(1758,7822360836893427728552),(1759,121510733488343),(1760,87421443252359),(1761,96217939026059),(1762,8855410050012246818960),(1763,96217938968721),(1764,114852565094406981989916701),(1765,12953510069),(1766,9150675058121249792105),(1767,869293696008708238),(1768,797232252337733780),(1769,9298240006267967250602),(1770,108203325476542386793103398),(1771,93695994050526330485137430),(1772,121510733471952),(1773,128658296397871),(1774,981870484633411611),(1775,94904624722236330264051738),(1776,128655343706227),(1777,963870386016215063),(1778,711654509138894875),(1779,113260301639771),(1780,54408008319304680359378960),(1781,9150620988537844391975),(1782,21269879158566001321372526466933538854),(1783,511844165398355823125555162688826544422950),(1784,91280208662807758449795110),(1785,2596450519885927744588900177592339),(1786,968367938397724810),(1787,7627077366491404415415201426767912),(1788,511836190030376160359003292279129674022967),(1790,128656685785135),(1791,136355549028417),(1792,109412398870107956040917039),(1793,121510598779033),(1794,121510598746140),(1795,113261912113215),(1796,9150688561780017922200),(1797,14765621401),(1798,16711688373),(1799,20771662167918654304475664884731084817),(1800,9335137998013805895825),(1801,12550660253),(1802,117660294815774),(1803,1058470171944239243),(1805,842269348257308817),(1806,123617129618052973334986786),(1807,932347937874485393),(1808,96217939001489),(1809,37783101309056862575353898),(1810,7896143326083191816330),(1811,87421711687819),(1812,1058466322915647623),(1814,13960315033),(1815,963856086123929627),(1816,118761618792560),(1817,132506990280849),(1818,1085496716705767594),(1819,1058463573800632415),(1820,14497210513),(1821,121510061908113),(1822,118761282838673),(1823,14496800913),(1824,10537345169),(1825,14361829407),(1826,14362591297),(1827,1121513967912845480),(1828,1139532216122196063),(1829,216440855484375768282863714078954116014130),(1830,66528104816745),(1831,76473302838225809661976635),(1832,1049465169229701263),(1833,130306692227225),(1834,16712081628),(1835,963867089025884225),(1836,21270122658905521227383915823539503115),(1837,990911229328597132),(1838,120958158610577),(1839,14765203601),(1840,511845829468891917210318017982971723055152),(1841,56079052890163),(1845,276895555602557418405866302696238543661409802117373999),(1847,1085489020459942064),(1848,16174940336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fba621cc1b04ad 0x163c59785d30946 0x1d8c644865d09d2 0xce436d891d120e) (w 0x2fbe223864904be 0xebc2bf8a130aa1 0x131c3a482990ad2 0x147470285071476)) (q (w 0x22fc3ed8beb0a3e 0x170445584470b7e 0x15fe42085b51186 0x33ec17a82fd0369) (w 0x293469380ef01e2 0x83436d86d113ee 0x2c3c127824d0422 0x15fc1ae813917de))) (q (q (w 0x232432488c705da 0x16ec33d866f0ffa 0x22ac2da88c30b7e 0x231415488410b82) (w 0x16fc45f861d036e 0x2b2a127c84110b6 0x2684420885b15ee 0x19244c181f90dba)) (q (w 0x93c46488c70d06 0x21c412f80190752 0x10c422487928aff 0x38dc2bf806700de) (w 0x7e44d587fd1082 0x231c34186491306 0x641d4824f1192 0x230a2bfc87104be)))) (q (q (q (w 0x1b462c7859116ba 0x29da3a4cc631185 0x1b744d085dd15ee 0x284e324825f067a) (w 0x2d2c59d8d391185 0x112471c851d09d2 0x284c033806f0f26 0x26ac50d857f1182)) (q (w 0x24744c1876303f2 0x210442d825f067a 0x159400c824f0c92 0x1a0c43883a90ffa) (w 0x29da2bfc8c9118e 0x22f444c857103ea 0xd6c2ee88411042 0x216c619857f06ae))) (q (q (w 0x1dd439186b1137e 0x232432488c70d06 0x1ff412f8019049e 0x26ba0fac8710752) (w 0xb6c03a80791606 0x1a844df81f51182 0x22643bc86b11772 0x216c12f8821117a)) (q (w 0x6412786491082 0x231c34187fd0aca 0x21c4464857f06b6 0x2c7c46041f58752) (w 0x31fc13c806f05b7 0x112435288c30f26 0x147428d8437088e 0x7d44d58a1b09f2))))) (q (q (q (q (w 0x97c2bf835d0fb6 0x232400c884110e2 0x246453b41f58ffa 0x177441088bd1132) (w 0x15fe34186490426 0x11041708b991bc5 0x22ac3c982fd1c72 0x1f4037824b135e)) (q (w 0x2edc2bf806700f2 0x216c41088bd1132 0x230410682110aca 0x192435886d30426) (w 0x1ada2bfc25f0d06 0x92c17146b781de 0x2c6434986b7031a 0x1b4c2bf83570656))) (q (q (w 0x22643bc86b10d42 0x216c12f8821117a 0x84434185650c92 0x31f428f457f841a) (w 0x240439c85c7086e 0x2f3446185550a8a 0x1d54291858f03b2 0x33042c68589117e)) (q (w 0x15fc4d58a1b1c6e 0x7d410582131182 0x210442d88c70d06 0xea412787fd1192) (w 0x208a0fac8710032 0x13d45af457f851e 0x2ef248cce39177a 0x7444d74a1389f2)))) (q (q (q (w 0x2c0e106821103ae 0x38e259dca251bc5 0x22ac3c9844116be 0x1106033807d00de) (w 0x23020fac61503e9 0x117427489290da2 0x1d8c2f38c890cba 0x9a436d891d149a)) (q (w 0x192412f8d130672 0xb6a368c6830552 0x230c3c98c7f04f2 0x10dc22384490d4a) (w 0x1f6c27c851b0a3a 0xb6e12f86d106ba 0x1edc28e84f51731 0x1e4c17f84491c72))) (q (q (w 0x62c0c4806f132e 0x5044d58a1b05b6 0x22f444c868305da 0xaa43fe88c91042) (w 0x268454f42db918a 0x1b4642d825f0dba 0x22ec3ed84f91ca9 0x10c254fc1450272)) (q (w 0x1e4c69c8e390d5e 0x1bc2208dad1156 0xcfc368806700fa 0x192412f88c3153e) (w 0x216c15487fd1192 0x1bc13c8d128da3 0x24643ed879306ba 0x5044d58a1b1426)))))) (q (q (q (q (q (w 0xb6c46386d10d0a 0x232441088bd1132 0x216c46282a90ffa 0x50c5268cfa8283) (w 0x2314324825f0eea 0x50e17688c90d06 0x1f6c27c8c790a35 0x163c291874506ba)) (q (w 0x286c71b85890b1a 0x1a0c17681431356 0x50e46282a91192 0xb6e3fe8565176d) (w 0xb6c1988b3b0319 0x192412f87790d42 0x231415487fd1192 0x12445a042db90b6))) (q (q (w 0xc7c097851b0a3e 0x6340748de30986 0x2cec57a8dd68d43 0x1aa44bd885b04be) (w 0x1a144618a9f0d42 0x2314464825f05b6 0x82c0a188c70882 0x50410988c110b6)) (q (w 0xb6e42087fd049e 0xb6c71b8af10b19 0x84c4608143118e 0x93c0fa81410416) (w 0x64420885b10e2 0x76456541418752 0x3a40ec82e28287 0x7d630e8193117e)))) (q (q (q (w 0x25b417f80f90f6d 0x3a4067816105c2 0x391a127c197032a 0xb6e1c58295051e) (w 0x97c2dd82131639 0x22fc19a8ac68883 0x165412f861d03ea 0x7d636989bf026e)) (q (w 0x1654324825f0d62 0x198459288c2866b 0x22fc3ae876d15be 0x128c1ea861d03ea) (w 0x140c35283a10a3e 0x1edc5b982ff02f6 0x2344b680c701ea 0x2e0c19a8b75099a))) (q (q (w 0x231c34186491176 0x6540c9802500ce 0x1a0c19a40c7826e 0x36a429c88c282f7) (w 0x2aac17087b705fa 0xefc12f88211132 0x148c6ea88c2866b 0x82c1348585189e)) (q (w 0x1b3c4d08af704ae 0x198432f858f066a 0x97c0fa87290eda 0x76434185950c92) (w 0x197a0fac5dd14ee 0x27144bd8661066a 0x84c12c86bd0d7e 0x29dc0ec81f51182))))) (q (q (q (q (w 0x13d427983a102f6 0x3a4063895d09d2 0x4dc0ca819300ce 0x16542ee864904be) (w 0xb82063c8c70d06 0x19c074825717d2 0xea20bdc1950326 0x14a42a441f58716)) (q (w 0x38744d7871d002e 0x65c07482e105fa 0x7d2266c25f00ce 0x133412b81f584d2) (w 0x834581861d117e 0x1c8c19e82130422 0x2edc4c189bf0da6 0x22640fc86b10eea))) (q (q (w 0x192412f8821117a 0x231c34185950bba 0x21044648141018e 0x1a86438885b0032) (w 0x3a4354c2f105bd 0x9b40cb838d099a 0x94c033806904d2 0x2684490897b15ee)) (q (w 0x97c19e86dd0db6 0x109c2c4406983b2 0x2f743308beb0b1e 0x23243ed8c0909e2) (w 0x2aac3db426d9176 0x52c0c980e901ea 0x24c046896d04da 0x1af44e288c90c92)))) (q (q (q (w 0xb82136c6bf12f6 0x9b40cb80e915ea 0x21c412f86bf12f6 0x10ca136c8c90d06) (w 0xe2c1c483270d76 0x25b40f680f9005a 0x65c5bd82eb135e 0x9b412b806700d6)) (q (w 0x97c41088bd1132 0x22fc0ec88c710e2 0x5043c98c1b10b6 0x1ae00c88410752) (w 0x65c0f6c06704ad 0x27dc36e80e91342 0x83460d806b0676 0x1e4c034820b0422))) (q (q (w 0x22f444c8b751a8e 0x1774324825f1042 0x232406388c70b2a 0x764350857110e2) (w 0x5041d4861d117e 0x1a600c884110b6 0x25ec57b8067049d 0xcf436e86db1342)) (q (w 0x2b9a035c1d904be 0x3564645426d84be 0x133615389af0d2e 0x1b3c4fb80131242) (w 0x93c074816112da 0x22640cb819516f6 0x93e12f8821117a 0xe82368c04d1535))))))) (q (q (q (q (q (q (w 0x13cc330865f066a 0x25746ae80e909d2 0x133400986d10326 0x27144bd87230676) (w 0x95c35e86bf1306 0x8340fa824f00ce 0x764034806b0422 0x22642b8861d117e)) (q (w 0x192412f8821117a 0x231c34185950bba 0x21044648141018e 0x1a84438885b0032) (w 0xe3407489a48027 0x94c0338269032e 0x1ae0ec8af700d3 0x29da034c06904b1))) (q (q (w 0x1b6c4d0897b00d6 0x2304109833d0dba 0x97c06386a10026 0x1774438864910b6) (w 0x21040a083a90b2a 0x942009c8c90032 0xcc4196819500ce 0x25b2063c25f026e)) (q (w 0x5440a58b7515a6 0x7d60c98197009a 0x25ec34082e101d2 0x1aea127c6bf1342) (w 0x2dd419384331a8e 0x25b435880f9005a 0x2dec55486d3029a 0x19c16e8197032a)))) (q (q (q (w 0x93c12982570656 0x97c30e88bf03b2 0x216c57a88410b2a 0xe2c1c481ff04d2) (w 0x1a0c009835d0fb6 0x21c44648649118e 0x4e00c81410752 0x6544c181371bbd)) (q (w 0x96403480670d96 0x33ca128c21304be 0xcb628185070d4a 0x141c5af4331977a) (w 0x4a19ac51d0a3e 0x1ac0fc40138c2a 0x1b6c4c189a112f6 0x16fc12f83390dba))) (q (q (w 0x1b4c09b817a80d7 0x97c350c6b1176e 0xb8a35dc1d90b7e 0x260c4bd8b0f1862) (w 0x18a2368c6bd0d7e 0x1acc29347458a7a 0xb0c58c8cfb0d26 0x1d8c41186d30ee2)) (q (w 0x322414a828f0eda 0x147410684e91476 0x111c4b28bef17d6 0x16d42e088c31156) (w 0xaa412f8821117a 0xbb44648683118a 0x97c22086a11233 0x1a0c46282a90c92))))) (q (q (q (q (w 0x1bd423146a19192 0x1c6c26780c308f6 0x271429385e71912 0x3a43658a690e8e) (w 0x19ec09b819302f6 0x65c13481ec82f7 0x27dc17880e9071a 0x19ec128817b04da)) (q (w 0x2324324825f0d42 0x5ee17688c50552 0x83417a80c30369 0x39ac67d85e70422) (w 0x260c3a386d30672 0x24640fc86b1176e 0xaa4324825f0882 0xbb44648683118a))) (q (q (w 0xe32061c1d103ae 0x1b6c134897b0d52 0x7b612f83391a26 0x51c3ed8db51175) (w 0x2a3a09ec137027a 0x1a4c38d82f50a4e 0x83409e868f0d2a 0x19c07481ed0422)) (q (w 0x226409b81950326 0x51e1548821117a 0x128c5cc8aeb0c69 0x13a445d851b18c2) (w 0x1d8c2f38c890996 0x1b6c48e8907149a 0x19244608147161e 0x7b634188c50552)))) (q (q (q (w 0x2d0431a84bb15d5 0x146c28e88c30946 0x322432e84e90b22 0x1b6c48e89070ec6) (w 0x192412f82130672 0x5ea136c6830552 0x2314154825f0da2 0x7440f680c282f7)) (q (w 0x1d14136817b03ae 0xbb4464885b118a 0x155471840c3918e 0x18d43198b750946) (w 0x19c3a986b11552 0x349c12b89b30da6 0x97c2df81d9049e 0x158c5a088c282f7))) (q (q (w 0x146c28f86990a06 0x84c29384a30e3a 0xcfc67d86350c66 0x26cc4c187470ea6) (w 0x22f469380c70d96 0xd6c154825f1042 0xe2c134817b06ae 0xbb457a835d0fb6)) (q (w 0x232432488c50d06 0x18cc1e289d4818f 0x1d1c3a981f90c6a 0x30c45dc41ed8ee2) (w 0x149c2dd82130de2 0x192412f81ed19f6 0x232434188c50552 0x2fec4cb426d85da)))))) (q (q (q (q (q (w 0x149c4d08213128a 0x3a416f8a8f0d9e 0x1c74396826d03ea 0x5ec06381d10d32) (w 0x2bd41c587db04d2 0x30c1ae835b06ae 0x22f4463868305da 0x2324324825f1042)) (q (w 0x30e42d88c50552 0x31e12f86c10d75 0x147c36684470dd9 0x16146aa8b5f0a36) (w 0xaa412f86d082f7 0x31c105817a83eb 0x2304464864900d6 0x230a035c1d904a2))) (q (q (w 0x7d4035868505b6 0x232429e81d9159e 0x6dc42d88c50552 0x21c442080130186) (w 0x1ae00c83a90282 0x5aa063c2790f25 0x2a720bdc19516f6 0x4c061862b00d6)) (q (w 0xea40a088711082 0xcc4455406b8032 0x97c127825700e6 0xa3434287930dfa) (w 0xc7416d88231186 0x1f6c13482f10632 0x1ac1ae838b0712 0x4c061862b036e)))) (q (q (q (w 0x232432483a90282 0x64420885b10e2 0x1ae6b788c28027 0x91c12689570705) (w 0x18042f440c384be 0x1acc3a885270bca 0x18320a0c6930d32 0x1994285850d0ad2)) (q (w 0x2304455859b0cd2 0x16d42dd85c11186 0x1a541088e58836f 0x17a42fa80bf08c6) (w 0x97c0fc87470bca 0x2da44a641f58dea 0x2532123c1d90d6a 0x13fc58d424d9206))) (q (q (w 0x52402388bb0af6 0x61c0c887fc8293 0x61e033813701d2 0x94c12c82691816) (w 0x16fc12f833d0323 0x1554035424f83b2 0x95c2a382690aa6 0x6e2df80150036)) (q (w 0x230c12b82691add 0x15242a98555002e 0x387438e85290a8a 0x834266801b05c2) (w 0x2264460824f0422 0x16fc12f8821117a 0x6446ef401783b2 0x2a1a035c25f0426))))) (q (q (q (q (w 0x84410682f50036 0xce458c82dd05c6 0x97c41088bd1132 0xaa400b419183b2) (w 0x1c8c03588c10322 0x37cc4c189bf0da6 0x7640fc86b10eea 0x1792035c25f0b7e)) (q (w 0x1c6c0df85270bee 0x230c14a8d6e8323 0x212a127c5530aaa 0x93c46188230b36) (w 0xa3c6b7424f8aaa 0x154c2aa824f1186 0x5600a89ae849f 0x9b635b82f50d25))) (q (q (w 0x1e603c80750d29 0x97c11b820d04a5 0x1c742fb8698846f 0x7d405f85270bce) (w 0x97c0fc87470322 0x7d62cd85d6817f 0x377c12c80430029 0x11640fa88c10426)) (q (w 0x9c413588c30f26 0xb84134827704ea 0x26fc3698383129a 0x7e435889830dde) (w 0x97c41088bd1132 0x560ec85bf0d16 0x230c3c9845903e9 0x10e134827704ea)))) (q (q (q (w 0x2404266801b05c1 0x844106890f1366 0x10c1c18ded0dce 0x208445e88991182) (w 0x7642df868b04be 0x2dc1eb89948037 0x2de033851f0a3a 0x9ae07481930ff9)) (q (w 0xcf417081370306 0x1af435f898312f6 0x116405b8af70307 0x9dc13a88c30f26) (w 0x6c1098ded04d2 0x7642df868b04be 0x10c60b4015802a 0x9c612f81110836))) (q (q (w 0x1a2c13882a90029 0x9dc3a4401583b2 0x1ce4730874885b7 0x94c35f890f120e) (w 0x2314333860505b6 0x1a2c12f82a90656 0x1f6c28481d90b7e 0x230a16dc01506a2)) (q (w 0x19a42c7859b048e 0xd5e22c851c848f 0x9dc13a88c30f26 0x230410982530753) (w 0x253436789a1048e 0xd443ed850905b6 0x97c2df81d9002a 0x22144e18e63002b)))))))) (q (q (q (q (q (q (q (w 0x644208013118e 0x29da123c87110b6 0x84410686950322 0xb7c19d8339017a) (w 0x1b9c4d9891d0ee2 0x226446080430706 0x5412f8821117a 0x1a2c13881d103ae)) (q (w 0x1764507851c84e3 0x9d4461879308b2 0x1b9c1c1826904ee 0x9c41098339123a) (w 0x22fc345825f048e 0x231c44289c3002a 0x216c00c88410026 0x1c3431a427190e2))) (q (q (w 0x2860508733120e 0x62c08d80bd01e5 0x2a3c12a833f0c6a 0x7b44df86a30ea6) (w 0x23142f2874f0ee2 0x1acc39685270c3a 0x6fc34986990d4e 0x22f412681d703a2)) (q (w 0x22fc345825f1042 0x2f242e540f38be2 0x1eda0f6c6cf0e7e 0x6fc34a80eb1c16) (w 0x253458c82df03ae 0x16d4079821103da 0x163c2cd859f1186 0x230402186690cce)))) (q (q (q (w 0x97c41088bd1132 0x3ce28480150d16 0x1a520f6c3a90499 0x2ee458980bd0292) (w 0x208444c81f90de2 0x17c4050414984be 0x73433486670b1e 0x2dd2050c68b0bba)) (q (w 0x241c6fb41cd980a 0x293c1ed857b0e66 0x2e2433485f10b1e 0x73628488c3039a) (w 0x16a216dc5090cd1 0x2e64263848d0ee6 0x14745be851b0812 0x23140e685c305b6))) (q (q (w 0x15c400a868b0142 0x16ec10981ed03a2 0x216c12f88c70a12 0x1a64359872d0292) (w 0x75c0e881bf0d26 0x3cc2dd821303da 0xd343ed8509048e 0x1a2c138834f06a2)) (q (w 0x208445e88851386 0x210442d887104be 0x5646380130032 0xb8409b856504d5) (w 0x3ce12f81828143 0x1b4c19e818705c1 0x97c0fc86b11306 0x7d45f28b408293))))) (q (q (q (q (w 0x1dc4d741838b36 0x2dc22488ab00f6 0x9bc13c82730f26 0x94c13481831186) (w 0x22f444c80f304b2 0xaa4462825f1042 0x216c0358a76816f 0xa54425882280d7)) (q (w 0x60e2cd8183051e 0x26cc48e8901002d 0x366200bc2a9121e 0x61e2e68adf086e) (w 0x93c00b87390ea6 0x231446081831186 0x11fc2ff41cd8552 0x9cc56f86330d32))) (q (q (w 0x93c00b81cd0ea6 0x1ac0c188c314ee 0x230454180b7041a 0xa8432b8821117a) (w 0x5e42d82a9118a 0x62c19e89f305c1 0x9440a487fd0312 0x84c12f80f304b2)) (q (w 0x33940d0879280d7 0x26ac72489930f6e 0x5c541806a816f 0x377a00bc85b0552) (w 0x1afc4c1897b0142 0x28ea035c25f0d7a 0x38e467280a197d6 0x1f403788ab0f26)))) (q (q (q (w 0x94413487fd1b5a 0x97c035825904a6 0x60c46081430426 0x231400b86891186) (w 0x6fa00bc85b0552 0x1a413987fd00f2 0x1b4c11b825904a6 0x208445e8899137e)) (q (w 0x93c0c3406b84be 0x3ce0c188c30d12 0x1ac460d88c514ee 0x2a0c03587430eba) (w 0x97c0c188c30d12 0x378a035c8c510b6 0x1a43fe807d133a 0x26fc369825905c2))) (q (q (w 0x1a945e8406990b6 0x2e242f886050c6a 0x5264d58a1b1c92 0x199c2f780d71b29) (w 0x62614788c2830f 0x181c31988230aaa 0x3a40c981870be2 0x9a40ff852f16b6)) (q (w 0xe241c58a770c3a 0x1a43ae86b10292 0x97c0a188c510b6 0x5c195806b118a) (w 0x216c15482a1054e 0x1b841b34069853e 0x8dc12c819b00f2 0x378c17086cf1342)))))) (q (q (q (q (q (w 0x97c41088990f6e 0xc6c2bf407990b6 0x5261c48ceb0716 0x25ec0c38a9105c1) (w 0x94c19286bf0c0e 0xe2c297826903fe 0x1e43fe83890c3a 0xdf432b885b04be)) (q (w 0x1a244618a830292 0x5c195806b00d2 0xa9c150829f118e 0x2bd442d82a9118a) (w 0x21c415488c5120a 0x4c00c884110b6 0x50c16e4017802a 0x305a034c85b04be))) (q (q (w 0x9a40ec825301e6 0x1d4c358838b14ee 0x26cc369873f1342 0x216c12f80690d9e) (w 0x342445f40698bba 0x84c1c5861d04d2 0x1a2446181831182 0x2bd442d825f00d2)) (q (w 0x644208871120a 0x5c00a88c70026 0x264c56c87da80d3 0x170445f88ab036e) (w 0x7640c8406b8b7e 0x83458c82dd0d2a 0x3c407782130422 0x1bc45dc87470da6)))) (q (q (q (w 0x1e612f81f90d62 0x1a4a05bc0b70ff9 0x83416180ef8d6e 0xa3c12a88230422) (w 0x1f41c58269052a 0xb7c6f189931156 0x19942918ae281e3 0x84c460859b15c2)) (q (w 0x260c3a3833f0416 0x2c6407840f384be 0x230c07986bd0d96 0x159405b80790d12) (w 0x22f444c87fd00d6 0x231c42d825f1042 0x265431c406b918a 0x22ac2cd88451326))) (q (q (w 0x16ec2e088c31182 0x13dc5c140798b6a 0x19c62140b7970a 0x1e412f8137032a) (w 0x264c07c89b081e3 0x2e246a38b748293 0x5241938a3f0536 0x95c0338197032a)) (q (w 0xe241c581ff04d2 0x268435880f101e6 0xb7436786cb0da6 0x210403c885b04be) (w 0x146c729866881e3 0x6420a4c4f70a3a 0x84410680bf0d2a 0x4dc1348bb9128a))))) (q (q (q (q (w 0x65c0c9838b00ce 0x1bc43a389bf01d2 0x5244cd81f90d62 0x22f444c89931156) (w 0x2314463825f1042 0x7440eb81d900f2 0x61e12f8e4a817f 0x2dda0c5c4470bb1)) (q (w 0x64c03381371836 0x25ec16f80e9032e 0x216c12f83390db6 0x1a520dbc06b118a) (w 0x293416f819101d6 0x17dc0df41cd92f6 0x2c3c09e81470d2a 0x84410681cd0db6))) (q (q (w 0x22640c381b70426 0x216c12f8821117a 0x1ac03c88c5118e 0x3ac688413d8f6e) (w 0x3ae12f86f11772 0x2dd46a389250535 0xd6428f81bf01d6 0x14043ed80b71b7a)) (q (w 0x2e243338509132a 0x7fc41182c305a6 0x4f41c4838b064e 0x75c0e880bf0f6e) (w 0x22f444c80f103b2 0x1e4462885b1042 0x22aa03cc84100d6 0x249435e894500e6)))) (q (q (q (w 0x21144bb80f31182 0x199c2848995016e 0x1e4c67582d31712 0x9a414782991046) (w 0x230c1c4838b03fe 0x97c03580790d12 0x2bd446288c71082 0x21c400a801700d2)) (q (w 0x1e4a00ac0130032 0x5e0d68c8508b2 0x118a034c6150029 0x17942f485f9099e) (w 0x50438d870b0a4e 0x84410686950d2e 0x2c3c19c80bd0426 0x24743b889151bae))) (q (q (w 0x75c0e880c31366 0xe0c08886e703b2 0x392035c2a904be 0x1024678866b0c12) (w 0x130c25c8d8b0816 0x142419a851b16be 0x32b203cc3510fb6 0x1eda05bc4c31b52)) (q (w 0x1a3446180b7002e 0x208445e889900d6 0x21042af862b0cae 0x27d200bc07910b6) (w 0x13dc2e0868d16ea 0x146c45588c30a12 0x1edc2618993016e 0xaa403c801705f2))))))) (q (q (q (q (q (q (w 0x21c44428069118a 0x4c00c884110b6 0x18fc28d4017802a 0x69c3c9406b8cce) (w 0x97c5058d2680f3 0x1e4c45580730dfa 0x208c4ca828d0886 0x9a418c831d00d6)) (q (w 0x16d4315838b0712 0x216c64285a51186 0x5c0348af5118a 0x644208871002a) (w 0x6c56540158026 0x5e329864f118a 0x64420814310b5 0x21c400a864f118a))) (q (q (w 0x97c00b81108037 0x194c46080430cda 0xcbc199824c802f 0x231c4e1801b002e) (w 0x10c33a885b04be 0x5432988c1110a 0x64420801310e2 0x665af851a802f)) (q (w 0x230400b8bd90b3e 0x13dc32788c50ca6 0x5432a88bb0026 0x393431b401790e2) (w 0x5c0c188c30cda 0x194c460864f118a 0x6e0098871002a 0x24ac4da85eb0b05)))) (q (q (q (w 0x2df428e8be517da 0x194c4608e4f0a36 0x22ec27b864f118a 0x308c5f240438caa) (w 0x131c21b824f0036 0x2df428e88bf0946 0x231c17f861d0a36 0x13dc33a866d10b6)) (q (w 0x60c46186551176 0x194c460864f118a 0x5400b80430f6e 0x231430a88710026) (w 0x4e43880150c9e 0x163456e80531a35 0x5e2288456802b 0x2a9a00dc5251c45))) (q (q (w 0x15541598739101e 0xb5c438825f117e 0x65a021c8c70026 0x13e428e406980ce) (w 0x2de5f58e6e80d7 0x2f628e844f0031 0x321405e84551329 0x1edc22f8b98817f)) (q (w 0x1e1431883050aa6 0x1db43b486ef120e 0x230446282ed139e 0xd4c34385bb0b2a) (w 0x2a9a061c4a31192 0x97c46380c30eca 0x21c4464835305ae 0x34d4420801309d2))))) (q (q (q (q (w 0x14744b28beb1476 0x221472187fd088e 0x10042b38c7c8187 0x14740618b5f081a) (w 0x1eda061c965088e 0x1e4c25d80eb835a 0x3c61ab851b18c6 0x3ce7218d850ff9)) (q (w 0xd4c12f87651549 0x1704009888510e2 0x4f630d80128223 0x5062818b410669) (w 0x2104088813d118d 0x232407884e901e6 0x30e06188ab110a 0x84c4a28ab51bbd))) (q (q (w 0x6a44b187b6827b 0x1e4c22c80b68287 0x3c4079884104ea 0x2de44280c304d2) (w 0x26543ed84530285 0x221405b80f10a12 0x5340d487da816f 0x65472f8d2d0f6e)) (q (w 0x152c0f78793032e 0x4a061ce430ffa 0x10dc34680430c4a 0x30c42085b50a3a) (w 0x2dc4618013110a 0x130c07587928087 0x10c05ec51b017a 0x30c4208277110a)))) (q (q (q (w 0x2dc46188850026 0x147c35288aa8087 0x210470285030222 0x6ac2a587b70fb6) (w 0x221472187fd035a 0x44445540c389d2 0x371c0cb8841010e 0x221472187fd01f6)) (q (w 0x322446240eb8026 0x1e1437489c50c42 0x1e4c07587b7060a 0x221443883530186) (w 0x258a061c4e90026 0x6ac3db8793040e 0x13d43ed83a10352 0x2102075c4f909e6))) (q (q (w 0x30c13482771cae 0x1ff4021861b118e 0x230c44280131c86 0x2ca05bc8c9016e) (w 0x11544b140c38246 0x6ac3db879301e3 0x14244ca87db0352 0x10e44280b70086)) (q (w 0x6ac5ba81510fb5 0x25a45cc8793087a 0x147472187fd1cbe 0x2fc45ba40b78a36) (w 0x1f6c60384491a5a 0x6b40d4848d0f26 0x2f405b87b7098e 0xb5c28e8b7d0a36)))))) (q (q (q (q (q (w 0x207205bce430ffa 0x21c4b687931b36 0x25a40cb8ad3009a 0x390c3fe82d701f6) (w 0x2f605b80eb16ea 0x31cc0b98b931259 0x112471c80870a06 0x6b40d487930fb6)) (q (w 0x3ac5ba80bd0f6e 0x10c72187fd016e 0x208a021c8850026 0x10c184830d19da) (w 0x2de02183890026 0x2f64a18a3911b1 0x3ae323864311a1 0x3ce322864311c9))) (q (q (w 0x22ca07dc09504cd 0x23ca088c5b90b5e 0x50e07588d50c9a 0x22ba0a3c6430e31) (w 0x1eb20c1c5c10b7e 0x1ec20c3cabb197a 0x343a0dbcabb167a 0x340b441cd801a)) (q (w 0x194447241ed801e 0x1dbc15941ef8c9a 0x16fc0ec89bc846f 0x93632686b0848f) (w 0x93e2e085b51165 0x94644180730f19 0x5a2135c2771ac9 0x7341a5426f809a)))) (q (q (q (w 0x192446a4271929e 0x233432588d084e7 0x5540a941ef83de 0x14003816882a7) (w 0xa8610f858482d3 0x37a2153cb0b068d 0x5b216dc009001e 0x9ca0b6c005000e)) (q (w 0x2af447342738caa 0xcae1898c5e864b 0x2eda159ccc70565 0x192c404432f8552) (w 0x134c1ee84d08667 0x1224248812c8673 0xd3e49a857a8677 0xd9e45885911165))) (q (q (w 0x34004800f0ec1 0xea60a68bae86fb 0x34004800f0ebd 0xf762c88bd6878b) (w 0x73220dc64f10d5 0x76429644418472 0x21ec32988e488a3 0x192c47444579bc2)) (q (w 0x238c62b88e688c7 0x315c43e447f91b2 0x234a265c87510f2 0x239c47a87e9183e) (w 0x84c47144cd90fa 0x72c14d44cf90f2 0x1f43fa44d18392 0x347c43c450b90de))))) (q (q (q (q (w 0x22cc13c87908a1b 0xcbe327832e8a53 0x23ca139c2731301 0x21ea296c64f0c92) (w 0x14b6296887f0c86 0x21ea2a5ce2f10e1 0x23422afc64d0caa 0x157e2af88730c9e)) (q (w 0x15963dc86550f5d 0x159e3dc864d0f85 0x15a642e865510a5 0x3c00680091049) (w 0xcce19988048ae3 0xd122bfc65113d5 0x179e5858595839a 0x3922f5c14f0691))) (q (q (w 0x3960bb817d0922 0xdd22fcc3ed1901 0x166c11443758396 0x3cc23188f28bff) (w 0x23bc5c788ea81e7 0xc9400d88ec88c7 0x23d447888df11ce 0x186c463401b90fa)) (q (w 0x118c47646018c4e 0x181e48a8a7088c7 0xb9e2d2837505cd 0x181a15dcca90575) (w 0x12141f045a58aaa 0x199c33486110b4e 0x16d415985ca890b 0x8de2aa82368567)))) (q (q (q (w 0x1d9a2d3cbc310e1 0x34dc38b46098b22 0x18360a180f318b2 0x126a31cc14d1391) (w 0x1fc34e469780fe 0x1a760838c268d33 0x392350cc6f0715 0x1a9e0ca80e58092)) (q (w 0x34a231dc63b0f39 0x90403246a98802 0x2a600f80a880cb 0x2ca2120c24311ed) (w 0x97c19e46b581fa 0xcfe12f833e867b 0x251235bc25f1065 0x1a340ee46bb84be))) (q (q (w 0x1b2e12f880e83bb 0x37a1b8c0d106e1 0x1a242e440df8396 0x4f612f813c8b93) (w 0x3312306c00b0c19 0x140433346cf8c92 0x1b862408dc48da3 0x2c7a10bc1b1042d)) (q (w 0xddc12346e984be 0x1bb612f8bb8848f 0x2ce237ac5c112f1 0x6cc4d746fd84be) (w 0x168e12f85a28367 0x383a1d8c39d0761 0x193419c470b8b72 0xace34182b28673))))))))) (q (q (q (q (q (q (q (q (w 0x2f5213dc68d04f5 0x97c6eb47178b62 0x1c761bb8b188e37 0x15fa2e4c5b10b91) (w 0x1834296457f8a22 0x181630286d08c1b 0x3052368cddb0df9 0x191438546fd8d0a)) (q (w 0xce628883388e17 0x34ca396c3091045 0x40c0dc474580a2 0x943a28d7f020e) (w 0x58c0ca8193152a 0x73611d81cc8207 0x1c5211dc94f0b29 0x328430545958a4a))) (q (q (w 0xbba305c4fd0cce 0x28444114745839e 0x1d261c4830d0612 0x230446182790d75) (w 0x1dbe1498b148ea3 0x1dce50883731045 0x1eba407c64f0f15 0x1eba40ec7c30c9e)) (q (w 0x1e52419c7bf0ca6 0x1512425c78b0caa 0x92629285790492 0x84c26782790f31) (w 0x29041248914899f 0x16442e487391202 0x1554124c5b50c86 0xc240fd882291ef)))) (q (q (q (w 0x9244608389061a 0x22fc46182790aaa 0x232446388c50f26 0x147c5f584c683f7) (w 0x7ee31281fa8493 0x131e5b9845b0491 0x22fc46188f71181 0x2ab461748f79192)) (q (w 0x6c60d88f69207 0x374a00dc1fb0486 0xc341c5829b0472 0xe241218acf0036) (w 0xe2200dc625118a 0x33b43b781fb8e5a 0x1faa00dc01b0e5b 0x1cfc15948f7827e))) (q (q (w 0x6e3a4801a920b 0x13823a4c04d0139 0x13860b0819500a2 0x1b5248cc4f31681) (w 0x146a36ac607171e 0x1ee248ec5031cb6 0x24b63ff87950342 0x1faa4a1c1a10efd)) (q (w 0x6743f34945833a 0x2e843d249578f3a 0x20340cd87ea92f3 0x201c0cd87e49303) (w 0x13d41038e2c932f 0x250a4cdce5f09e6 0x318a4a1c9790336 0x6a4bcc51b0976))))) (q (q (q (q (w 0x3534334401b8c36 0x1d240c9499d8b52 0x6743b04749832e 0x2be433349a58022) (w 0x184415d49af8a36 0x208c29a85011363 0x372c186838b135e 0x30f200dc3890036)) (q (w 0x13dc4ca898f0d4a 0x1dcc00d49b38a02 0x92200dc61b1b96 0x1dce5b9851f187a) (w 0x179a4dac43b0dd1 0x372c15c838b0472 0x6e310801a8573 0x23e446d85bd1165))) (q (q (w 0x181c36a8dcc8bcf 0x23e60f986328dab 0x7ea00dc01b1081 0xe2c00d827f0506) (w 0x7ee2d888c28037 0x4d2175c08f05d5 0x118a4dec51f1b4a 0x27b460744638daa)) (q (w 0x16962d885a48dab 0x1f024e1cc1b12a5 0x69c3cf4997932e 0x151400e83989393) (w 0xe660d0879e803b 0x273e46d82790f2d 0x26d20f9cc2d03e5 0x11b426f49b584f2)))) (q (q (q (w 0x1f0c0cd87e693ab 0x27ce2788dc893d7 0x1f243d281a70f01 0x16e445749439286) (w 0x6e313801a93eb 0x27de6f28ddd0ffd 0xe24651830d0571 0x26ba15ccdcb0716)) (q (w 0x14ac3344a0b8a12 0x14ae284851d0716 0x51a4ddc1b91375 0x9ac12c41478c1a) (w 0x8fc51e426b84a6 0x23c13185890862 0xa9a507c22507e2 0x1f2210ec349043a))) (q (q (w 0x1d82153c15f02aa 0x2092509c15b029e 0x385a51cc9890caa 0x192c4484a3b844a) (w 0x57c3bb4a3f911a 0x16dc4464a4f82b6 0x248c4464a699116 0xe82538c88b1122)) (q (w 0xdd42ff4a8397ee 0xe6c20189ac86eb 0x2a0a201cc01085a 0x28da21fc39f087e) (w 0x4c251bc2690b1e 0x2362543c3c9079a 0x2b0421649f593ea 0x16dc2de88b0951f)))))) (q (q (q (q (q (w 0x13434849f593ea 0xbc43a2469180aa 0x11a623486a48e8b 0x286c0028d4915a5) (w 0x16445294a9196ea 0x294e33d86711c02 0x379c3ff85151159 0xcf64aa833c915b)) (q (w 0x8a44aac5d10715 0x14745be84c71422 0x186c0028c8109b6 0x28640488af30d3a) (w 0x8a60218107032e 0x1a6c5be84f71171 0x14a64618529098e 0x22e418484f7135d))) (q (q (w 0x2c1254dc35d0712 0xdcc54d813d146e 0x1f6410985250a52 0x14a643788b5115e) (w 0x260c0d782ad067d 0xf8c35e835906aa 0x19dc55986bb027a 0x306c20b82130a4a)) (q (w 0x226445e88710fb6 0x23042948aa7117e 0x2444208a190452 0x544021819700ce) (w 0x41c30d82d7026e 0x64c31286210d3a 0x2b4c3108103020e 0x2c6c2e44103820e)))) (q (q (q (w 0x243c46487391c92 0x1bc13c87510d36 0x1ff409c88c31182 0x111c58b8248835f) (w 0x14ac46442299356 0x6bc156ca530fb6 0x15545b0879304f2 0x22fc43888c30a4a)) (q (w 0xb5c4ed8229154e 0x2104312861b118e 0xf9457985f91182 0x40c00289ab0c42) (w 0x9e415642298086 0x230446181af0aaa 0xdcc61282e6835f 0x1f6c2a587cd1192))) (q (q (w 0x1cdc35187fd0c42 0x149433b867b0afa 0xb5c5538625117e 0x1ac42088710426) (w 0x111c1ed8ab304d2 0x149410981af178e 0x2a9c45f88710f26 0x186c46382d71182)) (q (w 0x20c03388410c4a 0x10c11481031356 0x40c4d580050bf2 0x31fc596406b95e6) (w 0x25455b8d8d0d4a 0x26ac002806b03be 0x390c215406b8206 0x40c3fe806b0572))))) (q (q (q (q (w 0x1b1c15742298c36 0xb1423d80c518a6 0x18cc2f18d51185e 0x34043ad874b0ed6) (w 0x8a446482ed0b22 0x22fc46185250aaa 0xb5c33b8671154e 0xca430d88c70992)) (q (w 0x189431088c100d6 0x392428e42299082 0x2cb2156c9ab088e 0xab44178c9307aa) (w 0x186c1148bc7088e 0x40c4d586250eaa 0xab672486688453 0x230c292855514a9))) (q (q (w 0xab44648aa7117e 0x19dc33d8671196e 0x230430d88c705ae 0x3ec10586250eaa) (w 0x2540ef826504d2 0xabe08189ab0452 0xa14417860b0011 0x8641578447162e)) (q (w 0x77c04a80fb04ca 0x186c31287550452 0x1ae03581031356 0x320c5798b891841) (w 0x2f1c5e0843d0d4a 0x40c4d5806b07da 0x200c28a88ae80d7 0x201c28a88b2812b)))) (q (q (q (w 0x1e9428a87b48207 0x2a44313806a83bf 0x232c289880280d7 0x2354289880c8433) (w 0x232c28888ae8453 0x233c28888b2855f 0xb9e2888794858b 0xd5659585111a95)) (q (w 0x3432035c62700d5 0x145445c4359812e 0x1a440ca43e3901a 0x233c2898806882f) (w 0x210c28987f08a53 0x373c10d800c8a97 0x230c52188c48437 0xf6c27b88c9117e))) (q (q (w 0x33c06984e709c6 0x2e645af810f118e 0x286c4d583e50946 0x43e59689aa81a7) (w 0x188446080d31436 0x14940d740d380d6 0x339446288710f26 0x231c46089ab0572)) (q (w 0x6be72488410c36 0x6bc021816514c1 0x6be035896d1436 0x2bfc0f483870085) (w 0x117414f84e905de 0x76c6a88c2f05e2 0x1d6c3a5876b0c66 0x231417685251a02))))))) (q (q (q (q (q (q (w 0x21040d788c90b22 0x230450d86210ce2 0x34c30d88c70aaa 0x22fc461806b12da) (w 0x9fc1748c1281a7 0x6be33485a91b3e 0xadc1a58cb70559 0x286c4d583e502ca)) (q (w 0x7a40d7804283d3 0x18844d583e51c92 0x34c035896d1436 0x1ce43b188f881a7) (w 0x12943998a41120e 0x19ec3388a430de6 0x14942c885550cee 0xe8c4808716835f))) (q (q (w 0x2634617842d0ec6 0x7a62928cdb09d2 0xf6c0d789db0f6d 0x22f446282ed03d2) (w 0x34c46488211132 0xf94460861b118e 0x22fc50d86211356 0x34e035896d1186)) (q (w 0xfb463b8e4919b5 0x2b3c035896d01a6 0x34e4d58a1b0c42 0x59e00581671a65) (w 0x1a440d7cd3109cd 0x188450d800b07de 0x34e4d5806b01a6 0x7a646685131009)))) (q (q (q (w 0x1212069c62701a5 0x13dc33485a90396 0xae628a88b4855b 0x29043798a350a4a) (w 0x19c42c885c70e72 0x145445842e98cf6 0xae440442ef900a 0x1dc422e81da8573)) (q (w 0x171c1ed873909be 0x19c42aa85f305d2 0xae417785910cf6 0x2344289880885d3) (w 0x31f439f8bba890b 0x290c48983db0eb6 0x164433d86710946 0x1cbc2e345c98aaa))) (q (q (w 0x19dc33d86710aee 0x164453381da8c17 0x2e2234dc67b0ce2 0x16a234ec1cb15f2) (w 0x13dc334869d19a2 0x2a5c06943e587ca 0x25b424d80d28b53 0x6ba24dc06b0b52)) (q (w 0x25b40b0849b00a2 0x34c310806b0b52 0x1ac20b41af8c4e 0x267220bc0d3011a) (w 0x14744cc84271902 0xc341c4449b931e 0x126c4d985351046 0x22ec4cf8dcb16e6))))) (q (q (q (q (w 0x56c0218197012e 0x34b4035896d152a 0x1cfc13c8be68937 0x28643b587930492) (w 0x23244f98d471812 0x65c04b88410936 0x56c3ed804310e2 0x19ec3388a950296)) (q (w 0x25b446288c31176 0x15544638d2d00d6 0x230c20b861b0c02 0x34c3108acf117e) (w 0x2dd2069c627035e 0x34e0d780d30c4e 0x105e50d81af9806 0x31f45a58e3718c9))) (q (q (w 0x111c5f989650a3a 0x34c20b849b9436 0x12a42578a82882f 0x105e31384168b53) (w 0xeb44d6840d105d 0xf54649469d8806 0x259463e83ed1056 0x6bc06984470c36)) (q (w 0x10fc64b8402835f 0x186c4b289251a9e 0x6bc069844700d6 0xef41cd85aa8d8f) (w 0x143a1dec4030796 0x259428e84891b36 0xef45ed8c8712da 0x34c223806b0c36)))) (q (q (q (w 0x1b1c3108acf082e 0x20a20d7c627035e 0x13cc54b896d08e6 0x2dd4310806b0a3a) (w 0x25b21dec1af1356 0x1ac2408a9709c2 0x146c5ba84f31356 0x2dd41de8b4109e6)) (q (w 0x21ca035c1af01a6 0x22e2069c86f0a22 0x1aa0d7c8d50a22 0x2e94272406b8c4e) (w 0x23464843bd87de 0x20fc28888428797 0xb9e1738790882f 0x11ce3ec85110fb9))) (q (q (w 0x146c270cc291689 0x19fc49c8b468b57 0x31c46146c78cf6 0x1cbe5a2898e818f) (w 0x2162035c62500d5 0x145603587f30a2a 0x76c22e882b09bd 0x17cc31a87530ee2)) (q (w 0x128c3388ca107c6 0x77c17f8b45095e 0x2f3c51785190966 0xae417785151356) (w 0x30641f041db812a 0x19a45e982ac83bf 0x40c61a8a42855b 0x14640ed84a3092a)))))) (q (q (q (q (q (w 0x25430c8a2f0572 0x76e17789ab0c46 0xba42328b410205 0x28bc0ed843703be) (w 0x26ac31180950c32 0x19a424a84c483b7 0x2d0415642e9968a 0x14640ef8465055b)) (q (w 0x18640ed83e305d2 0x12545aa41db9356 0x76c174c51b168a 0x1ac42d41db9356) (w 0x1644292860a88bb 0x14566dd81da898b 0x6da305c06b0025 0x241c31a82f10712))) (q (q (w 0x2102399c6710e7a 0x171c063855303c6 0x164433d8671168e 0x117439981e39186) (w 0x2312399c4a3118e 0x25b439988bf0b92 0x137c212860b15fe 0x10dc5cc8481143a)) (q (w 0x111c461843d0892 0x23240ed851d0d4a 0x230429988c705da 0xb3424945c98a2a) (w 0x82c1a282c1173e 0x78c39c8a410af6 0x2bfc1ed842512da 0x19dc33d8a1d09be)))) (q (q (q (w 0x1a94224843700d6 0x230c46085910a66 0x76c28e84470a2a 0x10940b3896c8927) (w 0xfbc0b343b98772 0xd140e482c082cf 0x9542a8820b07a2 0x21040338027018e)) (q (w 0x19ec33f8c9f086a 0x31e223844900d6 0x31c1ed84dd069d 0x1d0c39c89bf1482) (w 0x11ac1dc896d03c6 0x10dc33b867b0926 0x164429986a50892 0x147422388c31182))) (q (q (w 0x31e0ed851502ce 0x23142628c370d35 0x111c46184370aaa 0xbb446481db0a3a) (w 0x59e28a88c1118e 0x22fc2e480c70025 0x1454464806b02ce 0x172c1058d20818f)) (q (w 0x1d2c4df873f04aa 0x19ec33f86710e9e 0x1a9463f851a82cf 0x2ef406381db0a3a) (w 0xf944c740c783b6 0x76c28e8515088e 0x31e0ed8bbd018e 0x1ac3f9851310b9))))) (q (q (q (q (w 0x78e1f38b4483b7 0x26444d6859d1689 0xd3e59784af03c6 0xee643985130fe9) (w 0x10f428d8b451435 0x31c1e8c8ad0a3a 0xf96258851a818f 0x38921f7c61f018d)) (q (w 0xef64d583bd19b6 0x187445f8aeb148d 0x111c21e88c31732 0x31c251851d086e) (w 0x231c460845d1356 0x11ae28d83ef1192 0x26ac28e86050d49 0x1854063846b07de))) (q (q (w 0x11a41de446b818e 0xfbc4d58e371252 0x31e1e880c708d6 0xe2421543bd9bb2) (w 0x250a1e8c2f105f6 0x135c1f984a11bea 0x164417789090b0a 0x17cc2aa8bd70b1e)) (q (w 0x18643118a2f012a 0x81c08183c70a62 0xae41f18b410742 0x13dc27486770cf6) (w 0x10dc27c84f309ea 0x263406383bd0a2e 0x25630f83bd018e 0x25406384f90fb5)))) (q (q (q (w 0x43e04a810e8207 0x2e6431a82ff0d91 0x241c59686710946 0x230c2c8865b0ed2) (w 0xebc5c388c11222 0x19c4463862905da 0x1174274806b0cee 0x26ac4c684f71192)) (q (w 0x31c27984f50742 0x346421642b9812a 0x1bcc2f283db05b2 0x1d8c4808a410ee2) (w 0x19dc33d86710cb6 0x2cb216cc5910a4a 0x13d44d582b916be 0x1b2215cc095018e))) (q (q (w 0x13d417f810f1732 0x43e04a845d018e 0x31c4d584f70935 0xbbe15c861d012a) (w 0x270c36481a90855 0x230c59684a31732 0x232427a88c105de 0x40c4d580c709ee)) (q (w 0x187445f88c7021e 0x2cb2081c0950572 0x187408183ed18fa 0x2544d580c7131a) (w 0x26ac4c68cf30572 0x25606384f5012a 0x40e4c8840117fd 0x286c06384470d3a)))))))) (q (q (q (q (q (w 0x1c6a087c095115a 0xeb44ca42b9922e 0x31c223810f0806 0x25450d8623115a) (w 0x30bc16c8a7c821f 0x31c27486710be6 0x155404a81db115a 0x26542828c9a85b3)) (q (w 0x286c06382d90452 0xb6604a81e9115a 0x26cc11485f307b9 0x155416c8437087a) (w 0x19ec0f4810f0a52 0x22b406384e90cee 0x188c10c84851456 0x2592087c0951436))) (q (q (w 0x14c44568bfd168a 0x147a0f4c0951436 0x31c4ca8909191a 0xbbe257851e85b3) (w 0x43c0f4853105b2 0x152a16cc0951436 0xb841dc81d90446 0x18cc3ae86d30e36)) (q (w 0x3a46fa86c905fe 0x10942c784a10b0a 0x24242f98bd707e2 0x1a944c784830452) (w 0x155416c84370a2e 0x86408781e90a52 0x19c424285310c46 0x13a433b867b0cfe)))) (q (q (q (w 0x76c4568a1b018e 0x29fa063c0951456 0x31a087c6770ce2 0x186404a8a1b0c3e) (w 0x26d204ac0951436 0x213c43e88ed00e6 0x22dc47a88e70f3e 0x76e0b18b56818f)) (q (w 0x7a60d481ab0ef9 0x7a43bf81ad0f45 0x8660848c2683d3 0x285a114c14b02f9) (w 0x1ac66a42d98952 0xee628888cc875f 0xd9e16283670b22 0x22c21dec1090325))) (q (q (w 0x10ac4e183b98772 0x160c0d482af058a 0x11cc2988623188e 0x2d140d7840d0a0e) (w 0x26e464682ff132a 0x147436483af1b7e 0xebe28f84a30966 0x14721f1c93f0325)) (q (w 0xebc5ba83ef8dae 0x6a40d6877e875f 0x10bc0438b928807 0x125c50a4425812a) (w 0x10be1d7851f17d6 0x128222ec4030d91 0x2541db84698212 0x78c24b842c88d7))))) (q (q (q (q (w 0x10b60e189ba83c7 0x10c45e0808d12d9 0x14744ee8c8d012a 0x147c1d780950492) (w 0xebe217806b0026 0x11d453983b308d1 0x2dd4257839d012a 0x22d428888d0885f)) (q (w 0xebc1778b7488d3 0xbbe17783ae890b 0x2d5a249c1ad0855 0x1dcc1e5896d02b6) (w 0x258c17780130762 0x12141d7809500d6 0xec61d984a0875f 0x2521d9c1bd0859))) (q (q (w 0x1ac00983cb83b6 0xbbe17783af085b 0x214a1d7c1ad0021 0x121643087d10f9a) (w 0x2adc11681c7005d 0x103c2128078805f 0xcb46468b5f0fb6 0x1b2425f84b116ea)) (q (w 0xbbc28f84c30a3a 0x147c25f83ee865b 0x252177c32d05de 0x15545eb432d93ae) (w 0x19dc33d82c506ce 0x2a21b3c2ef086e 0x247c4b7812f040a 0xbbc28b809501fa)))) (q (q (w 0x65c01484a087df 0x2dba212c0950212 0x116417383ef034e 0xd54239849106ce) (w 0x265466683a1035e 0x26e4177840709d2 0x2dd431182af0c3e 0x2541f184a086cf)) (w 0xcb21f1c2ef0a2e 0x254035808b1b06 0x92f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,14362820790),(10,8670987648569691422859),(11,132505379938449),(12,16711909580),(13,106115154051166),(14,487302628425351566927432808165945480118343),(23,579416089308092343225110610058),(31,12550848575),(33,14362869946),(34,225993278109537287556041821817481411195216556070158342),(47,779209057533853835),(49,8117486221324723585168),(50,130302598029450),(52,10671538191),(53,1499231),(54,918844286824349742),(60,117657408086041),(74,1294431),(79,927837191354318991),(80,1085489020795486384),(84,114910240563337),(91,14362820753),(94,131957100691567),(95,16980582545),(97,65591900248762061748813964),(99,5111781310923889676399093340045432),(105,981897980947456058),(111,815238954265763984),(114,54407454853935372958818443),(117,133055537717371),(119,16616688722534411402086030355577626634),(120,13490135185),(121,138554707361915),(125,932341341542989959),(129,70730683838633239379574991),(135,309521584107519482298668646456),(136,131955220668523),(143,66498926681891257304948876),(158,32340979549718945017839630),(160,136905372704925),(161,138554707230843),(163,76171255823703907029196923),(164,16980336793),(169,963873135131844742),(179,7525355855828157138599012783742990),(180,981871590655615111),(182,981886983952621703),(189,8043618173089699971210),(193,126457662529583),(195,1116992773347090489),(196,963876435009052784),(197,132506722099376),(200,4505254168279410255556399132841752717999538210),(215,1135026966690234463),(217,2028404386284037923462673126735878),(218,29922832695026112912244742),(219,1116998270905163831),(220,94018043199622),(221,842266598605668486),(222,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(230,130304208887976),(233,2454431560583041301546289728946210),(237,14698373279),(238,13577312602188029632529),(239,8634067138824709480654),(240,12416393279),(241,1058465223873790159),(242,120410080764051),(243,1035927981531660455),(244,85772108693569),(245,1035927981128999046),(246,65893098771575330949005467),(247,133056612221051),(249,156341413499362624661256484100352984691513012048241631489140523042),(250,1139543212648169648),(252,15348267597156242407486),(253,131955757539431),(254,1049465169229701254),(259,14228791441),(260,8597119583838369095820),(263,2170465435547780508135207559380998),(266,6899798441129872670736),(267,247605539200129040543652315146),(268,118208171483271),(269,7121253956603356496011),(270,842273746907775115),(276,990879339733213324),(277,1053937981860438154),(278,1053944578930204810),(283,174244845044907583000300691366315278336047),(285,102816418201768),(288,1080969473349263407),(291,316949526095008244352936173582),(292,1117010369292337304),(294,130568711402837257109594174),(295,131955220668463),(296,7600923328665922953231),(301,96768768532615),(303,516155),(309,50182535492675658271146443778396864550),(310,164713282278461703394526902259402869497866),(311,8043492070650799079567),(312,842272097908883610),(313,138553096355963),(317,284378989985809742634159955213967892797199856072884258),(334,1116991675178483832),(336,1062978719843836077),(339,842258351797813276),(342,42041866003513379386973345569662705870),(343,1035947774887903327),(345,500916415749506919409726149589796422803490),(348,13909362977973501091862),(349,1139544862251368625),(350,837771247731761298),(351,1089973376620331187),(352,1089971177462849682),(354,1080983771161690207),(364,1139539912905384136),(365,810742502202146832),(371,981897978128883728),(372,129207382008023),(373,8671005660219421614219),(374,1135040161366614133),(375,1704031),(387,2028399433919380983149711151349784),(389,896305464738879200475201789994),(392,16711688375),(401,118209916428351),(402,9150639005139001606187),(403,1116994424628682904),(405,7969817691493336531089),(406,96217603334239),(407,316947410733078338533331492890),(408,16711803037),(409,1089999763288317982),(410,16711811229),(412,57491443542417847953778846112267059206),(413,995412625906122888),(414,11843359167465379938330),(415,11585104749883086422042),(423,74962293205217409976893647),(426,76171255841751290015031391),(427,16175038609),(428,7637740263871517638790),(432,95663820357678),(435,74962034887748883144310879),(436,16107626608),(439,10603733055),(440,12550594707),(441,132504104657065),(442,626472622208528154501192302766),(445,10603716655),(446,810742502202245148),(455,132504104665233),(460,1116971880478400537),(468,716158662482206859),(469,1468229558448218118),(471,5387097863744825860121),(472,7969961829224621981831),(473,9298240006262598221958),(476,1053962173397418079),(478,118208171556999),(482,1080962878159519856),(485,14698373215),(488,66526829289527),(492,896316391606640786),(494,2535603292889062664220176085123152),(496,8634067138824709456076),(497,8929219545403860631647),(498,16711909591),(501,986403780873633931),(503,995413725417734239),(507,9298244509318241820880),(510,995405479415865374),(513,85771571175449),(520,121510599254173),(523,981897980142149678),(525,864793391291850816),(530,972895731105980511),(533,12885680192),(534,14698594399),(535,73148055794953236390166623),(543,76473708761179823164465352),(544,98967926169768),(552,886399828804411835974293053487),(555,133056611958907),(558,8154163525694039777345),(559,1085496718383546573),(561,23021416409799551443590725019724360780079193112632),(564,1089990970416447583),(565,7969961829225024512095),(567,8080642281020750913695),(568,995415378779332754),(569,981897978934190108),(575,7626800101776696917023053826572344),(578,6369256027706776000641441565368346),(585,105559491813393),(587,1035924131697221727),(591,76171292834334579537576138),(597,119309226336310),(598,119311441690777),(602,136903761952921),(603,7933005262641651941512),(606,14832836817),(611,74962256217145972794523792),(613,7626800101776549144912080545464376),(614,6369300612288459218998474782474287),(615,594281947880267333963476230187),(616,1080963428250927248),(624,1139531666568175825),(637,1139544312226996437),(638,139103053766856),(645,7600896314764337471503),(646,8855274904080005603375),(659,194620672491619),(661,139103925969053),(662,138554706968699),(663,15705358563),(664,1859799),(665,16242262243),(666,1139547061408850093),(668,2535600817311215543840439949131810),(687,133055538217083),(690,981886983549706264),(691,1089990966792642584),(692,981886985562972214),(695,106115154436265),(696,981883686357368922),(697,20106865613482366968483541180318138385),(698,66498447183652126515765392),(703,12765628834750780792858),(709,16309026880),(713,153825742750172195952898288667683769876514),(714,69518621698681124309262435),(721,316949526353262664134387122202),(722,2596450523211174918477959016202296),(723,133055269781627),(724,76473708761179823835635920),(725,139102986625233),(751,886402246914341514360197537830),(752,7707632599821125204926016757661747),(755,131956832059503),(757,102815747006621),(758,102815747006603),(764,71032730817082911062605962),(767,76473450479738993033724076),(768,1499256),(771,2596450523211064242517116386263096),(772,21270183535851543029125133139899547710),(773,14362820703),(774,1135040161366761595),(775,1139547061408858292),(796,113810125070475),(797,8929151952371149299727),(798,864791194617643062),(817,1135028616763613340),(832,15643415502335595233342),(839,14351864145614343323654),(840,8486466158036507517062),(841,14315123789751604543522),(842,14942159955973048975366),(843,120407194738827),(844,111611101716619),(847,1058442130840871051),(848,990898032504709268),(849,3547451),(850,14228791503),(851,54407528654423566593441931),(852,128657693171867),(853,932341340804661275),(854,3547423),(855,119310971920584),(856,15938563407514948059198),(857,3187043),(858,968361341193633816),(859,11585118278274758623261),(860,2596450521700091462463364203692094),(861,11142315338119512449038),(864,11179303436497883742270),(866,21269940117222110271070761202089246734),(867,2535581007247608215315230474190886),(868,121506236194840),(869,15237587128865694400571),(870,1135039063399211201),(871,114852675792881974466011165),(872,747786514375139103323181146126),(873,3547447),(874,1085473625350701102),(875,14832853192),(876,98416962224275),(879,118208171458695),(880,1080981022718935184),(881,3350845),(882,80273610948675),(884,309519165923712734181814820878),(886,316949526353262663584027328538),(887,3547457),(888,2596450519885927753594450164989974),(890,1906744597028558015456429025345550),(891,14942313105852063088706),(892,15052993570294320398402),(894,37783101309054662612598832),(895,2596428236361126785952045410631750),(896,2842959),(898,3481935),(899,3514703),(900,711649014735487006),(901,309519165923775795572653817873),(902,1802329),(903,3416411),(905,3514715),(906,1035908187906162790),(907,13208413754460270772294),(908,1089951383434608754),(909,11437499272096421175318),(910,11437526291494759424041),(911,2454451367624186462040841685164049),(913,3449191),(914,932356186829086879),(917,1089990967195295774),(918,117660697682065),(919,139102651015372),(920,1094495120404332698),(922,102815746965555),(927,3481969),(928,3481963),(930,824256598410469415),(931,3416435),(932,7600842272124739649670),(939,309521584070549424159477661725),(940,118209782210714),(943,1080944184179867760),(944,702641815480746012),(946,309521584070634995852744572988),(947,2596457951153752797660602337820734),(951,106115154387089),(952,3383667),(954,15495841549745918820414),(955,1116972981198831736),(956,15790989454925271646270),(957,1053922586415644778),(962,11806479192865622130736),(963,981886983818403975),(980,684627416971264024),(999,1058466322848104590),(1015,911181903773496907051444265040),(1031,837748703783444496),(1032,842274847291949210),(1034,819735405792378934),(1035,102266796490815),(1037,981870490875461722),(1038,1089973374606598168),(1039,927821796849270862),(1041,117659825176744),(1042,981864992377716826),(1043,114363102478407),(1049,1053944577587634200),(1050,1135006073687965820),(1053,8670951612624236003466),(1058,139104396075209),(1059,16980336848),(1060,65289816507438526236926088),(1061,981886983012835344),(1147,9297861642867312123931),(1149,8929215044004330766538),(1150,837771247530205330),(1151,131956831797359),(1153,309521584070648513798452412464),(1154,578500795407480889079375560084239575015458),(1155,3449209),(1156,9298240006267967611082),(1157,2596448045819939104729817162383408),(1158,1139530562760556622),(1159,3383599),(1160,1135039612953878729),(1162,15237587132713985097790),(1164,132505984000209),(1165,2535600815195263237065514183548953),(1166,14295474316),(1167,118208171548814),(1168,3481959),(1169,316947410622438425180156444710),(1170,9335137988668561154249),(1171,302093943871829718097587798078),(1173,119311240405195),(1174,981871590387089498),(1175,139104060407925),(1176,1058448728514674830),(1177,747749032988717620942231429162),(1178,12550619179),(1179,3023151),(1181,16980476104),(1182,7084391984856363483200),(1183,133055739748507),(1184,102266795728959),(1185,86871888822416),(1186,1134992876326084625),(1187,102266258858047),(1188,932354533937168400),(1189,968374535870169230),(1190,11437526296992653131814),(1191,98968060395688),(1192,711654512695713822),(1193,309521583996834513706558095408),(1194,132507057660097),(1195,1089956881395236895),(1196,995401079087382592),(1197,1139543212648366288),(1198,14765744282),(1199,869297544836251801),(1200,1121502420356202632),(1201,13960290457),(1202,16175005903),(1203,118208171557017),(1204,87421510426678),(1205,113811198828698),(1206,117657543196806),(1207,968361341327933576),(1208,6715330993793694294070),(1209,16711401502),(1210,2535588437305806314868764947439645),(1211,16175005897),(1212,16175038617),(1213,3449143),(1214,102816149790890),(1215,139098758217868),(1216,1134993977985957913),(1218,1134987379708313724),(1219,864771402066083904),(1220,837749804301860922),(1221,170161290407195015609613930756355599433762),(1222,121510733422799),(1223,16980312271),(1224,1040449725382910154),(1225,16980238489),(1226,16980353224),(1227,1080950782457741424),(1228,139102986444973),(1229,14698094737),(1232,3481903),(1233,1080970025589129360),(1234,5756041755717075517471),(1235,515043509754858294182025461899),(1236,869296994879168658),(1238,9150670557827942711496),(1239,1139547061408727220),(1240,626472622208523650350869545137),(1243,626472622208433566263493066932),(1244,1117012568180719711),(1246,65288783417697960520188038),(1247,3547439),(1248,12953444525),(1250,3416445),(1251,134704738697416),(1252,1116971880478384153),(1253,113812004135051),(1254,819739253143093302),(1255,8855473062466562695215),(1256,14315123807345938333762),(1257,1080977170870689822),(1258,1094495670428688586),(1259,96217939001483),(1260,111225898279992691517685777),(1262,102815008759955),(1263,869297544769192109),(1264,986391133402873998),(1265,7084265876919165763648),(1266,716150965162065966),(1267,842260551895662682),(1268,1058448728581857446),(1269,1089956881932107807),(1270,16174817455),(1271,1062978718233223343),(1272,132504104665263),(1273,114852565094406981922807837),(1274,128658297176175),(1275,981871590654828571),(1276,5866749241205663326232),(1277,120410952949907),(1278,3383631),(1279,138552827453561),(1280,138555109851265),(1281,1134993976173994014),(1282,136352327803005),(1283,136353804197953),(1284,136352327802993),(1285,1139547061408399517),(1286,113813212225695),(1287,9298240006266692165771),(1288,16174817453),(1289,6899798441129537486876),(1290,954877484105007302),(1291,139103993233608),(1292,12953510041),(1295,1040432130981970062),(1296,1035941174596984862),(1297,1134992872366907451),(1298,16711688345),(1299,927847088032440384),(1300,9150454355355390812312),(1302,108203325476542386792874022),(1304,121508115734677),(1305,126458200178799),(1308,8043618165941666365563),(1309,1058470171944280203),(1310,1135039063399211180),(1311,1089999765570019392),(1314,124806650757288),(1315,2535600816102068336287974356025400),(1316,37783101309060161110409278),(1317,34156139369243293977493518),(1318,3449203),(1319,9150427321111833264248),(1320,118208104022046),(1323,120409073901718),(1324,9298244509318241452204),(1325,1053937981860438171),(1326,8634062630277010899082),(1327,9187532497135450030186),(1329,118210050646163),(1330,66196621656182437952249999),(1332,1053968769527701568),(1333,12550750259),(1334,12549775403),(1335,102815008735379),(1336,40213893525851410879625655606084878374),(1337,8043708237934213775455),(1338,14429339750),(1339,933990),(1340,1135026967362044060),(1341,102816753819802),(1344,968376734893326426),(1346,1116998822675251352),(1347,7416487435122425118868),(1348,8892375592454631850127),(1349,98416962257043),(1350,9298275992726473170974),(1351,1085484072322023622),(1353,117660697616537),(1356,12953518129),(1360,2039922),(1361,983154),(1367,936862533691826311),(1368,1053944579265749130),(1371,8633913992245169733770),(1372,8486322025257252348046),(1375,93695551328666912121282582),(1376,132505379938511),(1377,9298217479472999424154),(1378,94906986144187786790887450),(1380,13825409102),(1381,16309207142),(1382,108202919603130169624551471),(1383,16242229475),(1384,3121467),(1385,113810125013127),(1386,129207784136843),(1387,117660697665560),(1389,1058466322848465038),(1390,129207784038539),(1392,1139543212648317098),(1394,990912328639144093),(1396,1139544862318485724),(1397,963853891261636663),(1398,7084261359569871495198),(1399,111830139837875022511693879),(1400,2040035),(1401,1859767),(1402,1581113),(1403,91277699838055891182370830),(1405,7933045819780329840787),(1406,139102986346675),(1408,76472638732917312979525774),(1411,8486322025257252274310),(1412,14497259677),(1414,119311039062169),(1415,11585073225236054728730),(1416,139102986641621),(1417,3416427),(1424,93695551328666912121307183),(1425,109416530981314513498554442),(1427,62266800973118305089495094),(1430,14698610895),(1432,932332543839166510),(1433,113810125037703),(1434,8560226104488653357120),(1435,1080959577744744497),(1439,810742502202212376),(1440,16174973137),(1441,9298249016208954138736),(1442,14564384972),(1443,13577366650333239574576),(1444,1040449725315760270),(1446,8892375600151817486536),(1447,7084252354570109820987),(1448,121510599164104),(1449,936862535503962271),(1451,12550660250),(1452,14497259731),(1455,16711885004),(1456,13892722830),(1457,13893214406),(1458,14430109900),(1459,1053941280395296874),(1461,87421510361227),(1462,981897980679020598),(1463,981897978665754648),(1464,1769677),(1465,136353804820632),(1466,119861130412127),(1468,87421577486478),(1469,10671513742),(1470,1802441),(1471,136902151110825),(1472,118208171581587),(1477,14765629585),(1478,2596450523211285630467598665105464),(1479,309521584070634995852476137528),(1480,2596450519885927888721682251628570),(1482,1121528813870252208),(1483,9297978704020017471542),(1484,14564294809),(1485,104576031414278396255133725),(1486,8670987647470515396778),(1487,134702725243050),(1489,12550750355),(1491,1139539913509396685),(1492,936862535235395729),(1493,102815008792718),(1494,6752296548333794738314),(1496,124524082349806706056069180),(1497,819738698689257489),(1498,118209782210702),(1499,316949526353262664134387187738),(1503,810742502202261534),(1506,12953452601),(1509,15975159621249294188566),(1519,1020120927506570785450281861200),(1520,106115221545129),(1521,8707921672962785788108),(1525,1745104),(1530,990894733030301844),(1531,76473708761179823231574216),(1532,6752292044734167334958),(1534,1085496717980852429),(1540,138553096478876),(1542,13758603409),(1544,102816753819818),(1549,1581105),(1550,1089973926376145066),(1556,139102986576077),(1557,10671472663),(1558,2535581007851665260734022372622370),(1559,114852565094406983399596124),(1560,10670530583),(1564,132506990542953),(1565,8117522254519789093004),(1567,129359785583222627934887998),(1568,931042135182645058132490453033),(1570,8707921668564537950412),(1571,1085497266998477000),(1572,132505110683753),(1573,16174817425),(1574,132506990485703),(1575,132506990485680),(1576,1094504467595583690),(1578,1085496717980950733),(1579,113643749955257346237980728),(1581,139104396075228),(1582,16443252917),(1584,1090000317138518221),(1585,16175038676),(1587,76171182131347189529133243),(1588,129205167038618),(1589,16175038679),(1590,117109666349102),(1592,986403230916870298),(1594,73148720008360226878767308),(1601,1103511116020621519),(1602,16980582608),(1604,14020088512500852293692),(1605,108203325463027739284398121),(1606,121510599155912),(1607,106115422691473),(1610,1058460275534569670),(1611,1139543212648243404),(1612,113812742332555),(1614,1094477525197996179),(1616,139104395952333),(1617,76473708765688922161709233),(1618,911162559004888583535002779696),(1619,12953395353),(1621,14765686991),(1622,16980312264),(1623,139104060121269),(1624,12953444497),(1625,8117544775266705023116),(1626,111611907031174),(1628,6715331001493094449206),(1629,837755296490397713),(1631,87421510344839),(1633,819742553490382902),(1635,2535600816102142132265419658395682),(1636,1058448728715903115),(1637,837769594638655542),(1638,14832697501),(1639,819754099772031030),(1641,12214648886),(1643,1085463728873529489),(1644,129205167055002),(1646,936862535235526815),(1647,819734300642762777),(1648,6899902026121131114550),(1649,8670987648019868237962),(1651,106114684625049),(1652,106114214731921),(1653,12953493657),(1654,12953428113),(1655,716156463526002742),(1658,869296444452053046),(1659,968388282986668167),(1660,1139531116342476954),(1662,1103514961828012178),(1663,9335133471323024957615),(1665,98416425255046),(1666,579425458483194356600140841094),(1667,940873120095352198417707663405),(1669,102816082509963),(1670,788210208669253766),(1674,8855306447427124691088),(1675,927840490828922958),(1678,1058470171944542378),(1681,129204025663563),(1682,15385134060407697850418),(1683,11437499272096421175334),(1685,1139531115805270173),(1687,111228886720091576758796336),(1694,121510062317725),(1695,14497210525),(1697,8043496572600890507354),(1698,87421241958547),(1699,13892837521),(1705,16308748318),(1706,129207784546474),(1707,927828394320977935),(1709,864790096045736000),(1711,102815008792726),(1712,8855274911783164182555),(1713,981899631557959818),(1714,7600923336362504347663),(1715,1089970077414260850),(1716,129205167063215),(1717,7121253958802984001682),(1718,55500015417953798553689371923616022542),(1719,1139543212648366256),(1720,12215107647),(1721,96217938993287),(1722,120407194804371),(1723,1080981022584717456),(1724,10603716638),(1725,837768498281513018),(1726,100615985512601),(1728,71032730812578761746538634),(1729,69519950030899164897984651),(1731,117660697649327),(1732,788217355763310608),(1733,13758603412),(1734,1058466322915647630),(1735,9298248963432396005392),(1736,12550660235),(1737,139104933011692),(1739,6899902026120258699318),(1741,100615985537171),(1742,1058470170803527855),(1744,10200989720),(1745,111225787599529898527817745),(1746,941344690761965702),(1747,711654507393826841),(1748,16174882969),(1749,8892199937224012447774),(1750,1085482419764977679),(1751,9187347845151808798750),(1752,8892199938323725557814),(1753,7121262966551994310710),(1754,14698127514),(1755,87421711663243),(1756,119311441731791),(1757,14765711567),(1758,7822360836893427728552),(1759,121510733488343),(1760,87421443252359),(1761,96217939026059),(1763,96217938968721),(1765,12953510069),(1766,9150675058121249792105),(1767,869293696008708238),(1768,797232252337733780),(1769,9298240006267967250602),(1774,981870484633411611),(1778,711654509138894875),(1781,9150620988537844391975),(1783,511844165398355823125555162688826544422950),(1784,91280208662807758449795110),(1788,511836190030376160359003292279129674022967),(1790,128656685785135),(1791,136355549028417),(1793,121510598779033),(1794,121510598746140),(1795,113261912113215),(1796,9150688561780017922200),(1797,14765621401),(1798,16711688373),(1800,9335137998013805895825),(1801,12550660253),(1802,117660294815774),(1805,842269348257308817),(1806,123617129618052973334986786),(1807,932347937874485393),(1808,96217939001489),(1811,87421711687819),(1812,1058466322915647623),(1814,13960315033),(1817,132506990280849),(1818,1085496716705767594),(1820,14497210513),(1821,121510061908113),(1822,118761282838673),(1823,14496800913),(1824,10537345169),(1825,14361829407),(1826,14362591297),(1832,1049465169229701263),(1838,120958158610577),(1839,14765203601),(1848,16174940336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f420b857316dd 0x3a4082842f092e 0xf1c16282e707c6 0xabc1b3845308aa) (w 0x2544dc861f0c46 0x1ac5b683b916ea 0xd9e5ba861905de 0x291a217c4b30a35)) (q (w 0x31ac28d82c50946 0x2dd4177843705fe 0x6bc4dc806b16da 0x4140848a728937) (w 0x126a25fcb75012a 0xabc2178b6f0b56 0xee45ba82ef0c46 0xd9c5ba83e506ce))) (q (q (w 0xd9c224840286cf 0x36e417743b985de 0x1f6c5cc8b088937 0x13160d681ab0f6e) (w 0x137e333848b131d 0x146c3ed848d17e9 0x144648184e909e2 0x144e0ad815f0ebd)) (q (w 0x2d1428acccd0a35 0x14a61778443087a 0x12441dc83ef0d91 0x126c28d86a50a52) (w 0x1d7a1dcc2ef06ce 0x144c5318195011a 0x2d0c235897510f2 0x1f94274848311de)))) (q (q (q (w 0x14a4292851b131e 0x238c46d86a5168a 0x1ac475886311da 0x2541778447087a) (w 0x236460d89028a27 0x13a42898a7511c2 0x146c1778623086e 0x1c622a5c61f0936)) (q (w 0x1b3c43d8a631b22 0x16442e3873b138a 0x19ec33887e711e6 0x15ee1778437012a) (w 0x1ac04b8d050329 0x10dc38f45c9812a 0x57c0dc460585de 0x17240ca8b7b160e))) (q (q (w 0x172604a806b012e 0x19ec3d08d8f07b9 0xf7617784370cee 0x9e4302890310d1) (w 0x1ac2bd852507ba 0xf762aa82ef086e 0xbfc13c85f31215 0x2184472879911d2)) (q (w 0x19ec2a5855507ba 0x14a4289844900d6 0x31b424883ef0d92 0x19c4241846b0b92) (w 0x126c28d84e90d4a 0x187c21b83b90856 0xee617783670c46 0x1b1c1928a4f16ad))))) (q (q (q (q (w 0x239c3cf88f504f2 0x172463683b91bd6 0x146c352848308d6 0x10dc03586710936) (w 0x144c04a82ef0892 0x1cbc1b3861f0c46 0xc961778367087a 0x13142158c1b0a21)) (q (w 0x10f421b809514ee 0x1ac00988bb118e 0x1e4c22388c31182 0xbbc1b386a50892) (w 0x2c821dcc3251192 0x361c1c4884105e2 0x120c24785ef053e 0xf76035885b0cfe))) (q (q (w 0x128c5cc8aeb12a5 0x10ac60d83dd0a36 0x171c3a186d3098a 0x14f42aa86290a5e) (w 0x19c446485910772 0x231c21e84370cf6 0x230c460806b10b6 0x1a942248793088e)) (q (w 0xc96177832506ce 0x1a94192899509bd 0xc9617783670886 0x88458343b98c32) (w 0x8e430a8c1c87bb 0xe2c18c831d1046 0x1e4c0d5842b0712 0x1ac00982ef0892)))) (q (q (q (w 0xd9c19283310fb6 0x1b5c63543258772 0x23bc1b3c2ef08a6 0x146c24a81de8773) (w 0x25d41e58878891f 0x218c27484f90fca 0x188c46d852500d6 0xd9c471861f11d6)) (q (w 0x23b45a1848f064a 0xc9430f82ef06ce 0x11721b3c3250772 0x81c1e383e301fa) (w 0x25427984f90dae 0xbbc247832505de 0x21321dcc61f064a 0x1c642b98161065a))) (q (q (w 0x23c43ce88e514ea 0x27ec30f806b10ca 0x11fa196c325012a 0x240c43088770572) (w 0x1ac338838b04d2 0x17cc2e182ef086e 0x139c0288a5c8573 0x132404a81631502)) (q (w 0x240c430445d864a 0xbbc21b82b907a2 0x1ac1c5826909d2 0x31c24b87768573) (w 0x1b24196845d0572 0x3a408480fd093a 0x1b5c10383c707c6 0xd9c2e182ef09e6)))))) (q (q (q (q (q (w 0x2541dc842b13f6 0x123c30f8623064a 0x2612063c32505de 0x18140848851092e) (w 0x81c1e387a107c6 0x187c17784f30dae 0x188c470806b10d2 0x1494247809513f6)) (q (w 0x23d447488f311c2 0xbbc30f8623018e 0xab2063c367064a 0x77c236846509c2) (w 0xc9417780c709ee 0x10f45a28b2c818f 0x186419280c705de 0x31c2168324818f))) (q (q (w 0x25740b18012818f 0xab630f8b7483bf 0x6b42398e3b05cd 0x2c3a15cc2ef0352) (w 0x1b4c351871b1862 0xd742348c890eda 0x13a404a8473055a 0xc960358b6d035e)) (q (w 0x333422986cd1889 0xbfc15c842b064a 0x2dd45b689b901a6 0xbbc20380c700d6) (w 0xbbc10384028573 0xc9627c84f30d92 0xae2196c1091969 0x4a192c6c9064a)))) (q (q (q (w 0x24221b3c06b0c3e 0x14c41f18585065a 0x1b34063809513f6 0xbbc36b8b41078e) (w 0x10ac1b3860b09e6 0xae636482b9064a 0x1e2192c61916e9 0x13e430c87db040e)) (q (w 0x1b2415c832509e6 0x4dc562407985de 0x3a42918193173a 0x1a8c3b8871b0bca) (w 0x18d43ae87530da6 0xaa428d84a30952 0xbfc156846906aa 0x25433b86711372))) (q (q (w 0x2dbc03c80c705de 0x34c0358b6d16ea 0x34e03c8b7507ca 0x34c06382e90c15) (w 0x57c5b5407980f2 0x1e41e582ac81a7 0x2b5456e81948573 0x120c2128a7305d3)) (q (w 0x43c2aa82c51682 0x14c41578be30b1e 0x145c2038a630c46 0x31c04a82ef09d2) (w 0x1ac5b682ff16ea 0x95425f8068821f 0x82c11389bf04f2 0x1d7416282e7082e))))) (q (q (q (q (w 0x81c20489ef0b12 0x2d1449586351682 0x19fc33884a30952 0x31c04a82ef0cf6) (w 0x43c28d835516ea 0x2db44dc82ff06aa 0x1e403581af16de 0x1a603c83cb0572)) (q (w 0x1e403483cb0649 0x65c08283b280d3 0x2424235842707e2 0x25428d86a50906) (w 0x2d141778447018e 0x1e629882ef087a 0x1ac009810f80d2 0xabe4e58094835f))) (q (q (w 0x25c1058af700d9 0x2dec0ad8c9d00ce 0xbbc221843d0ce2 0x76403642b9812a) (w 0x3a401582e11262 0xae44b6809315a6 0x17343a189bf0da6 0x19ec33f86711836)) (q (w 0xabc221843d086e 0x2a8c2aa806b10b6 0x177404a80c714ee 0x124c17784471186) (w 0x216c3c98aa305fe 0x1ac2ee861f0f6e 0x6bc17780690892 0xb160848ad28573)))) (q (q (q (w 0x243c15187390565 0x9e40b382550bca 0x319c036820b0a46 0x19c21380970696) (w 0x56c0c981951a06 0x19ec33f867112da 0x110c21e84370cee 0x216c46282af012a)) (q (w 0x208446188c900d6 0x11dc22487931132 0x1a422381af0d4a 0x43c17682ef018e) (w 0x69c3ed406d8572 0x1b40498bab02cf 0x11243c987b7118e 0x1a40d7810f012a))) (q (q (w 0xcc40b3406d85de 0x43c3db879300da 0x1a603482ef0892 0x2d04635849107dd) (w 0xfd4484406d85de 0x134298842f16e2 0x12cc06381970326 0x2dd4036809501fa)) (q (w 0x10bc034406d80d2 0x28c401481c4821f 0x13426c83ef0942 0x3f46ba81970326) (w 0x1a408784b3012a 0x4cc16880e6821f 0x43c3054167825a 0x1b603683cb00da))))))) (q (q (q (q (q (q (w 0xabc1d9407980f2 0x2ccc03c801313ba 0x31c04a806900d6 0x1a6177806d088e) (w 0xbba036c59b17c5 0x12fa03cc0690b56 0x14c41e383e305d2 0x2541568079132a)) (q (w 0x2dd4063806905de 0x1a427b8078818f 0x25403581df018e 0x1ae03480c709ee) (w 0x1ac17784431959 0x1a944ca8b1100d2 0xbbc035844300d2 0x2152035c91500d3))) (q (q (w 0x1a0c4774079836e 0x23dc46a40958d12 0x4442d988e2818f 0x1a0c34288ec821f) (w 0x6940cf877e835f 0xab64bb8ccc83bf 0x164439c8c1b0b95 0xae60d487dc855f)) (q (w 0x1fda173c19f0fb9 0xba63ea87b10336 0x1e8a176c19f0fc5 0x306c5a342ef8346) (w 0x1ffc1738886864b 0x764360825885cf 0x16f4445432d80d2 0x10344d643319106)))) (q (q (q (w 0x43c458434b880e 0x115428f410f8222 0xbf40ea82e08223 0xd560cf87d885fb) (w 0x8221b3c0d111f9 0x23d2104c407081e 0x67c1774095812a 0xece1418b7e85df)) (q (w 0x1e421dcc31b17c1 0xf2e44187fb034a 0xf465048dff111d 0x4b21f1c07f0165) (w 0x313a1f2c0db01ee 0x1a2445943ef8b36 0x1a244714417916e 0x1a24467442591ce))) (q (q (w 0x19c48f442b91a6 0x202c3448806885b 0x237c34488da885f 0x1176257899488a7) (w 0x281447a868b1129 0x1ea4069877c88d3 0x100a235c1a90356 0x1e8c3b082a716d6)) (q (w 0x1e92153c18108d6 0x2040f444039b4e 0x298c1538109032e 0xba41778402854f) (w 0x2560d7809485d3 0x1fac4748b9b1019 0x53c4b341af9172 0x100e259851e85df))))) (q (q (q (q (w 0x952235c1b90689 0x9a46f844739aae 0x123e0d2879488ff 0x1b12249c19f0fe9) (w 0x1e34120843b00e6 0x268c5424495911e 0x126e0348b90892f 0x11640efc1df12a1)) (q (w 0x2b4435b449d8a3e 0x1a40c644bf93e6 0x131603484d2831b 0x107a269c06909a9) (w 0x1a4210441f80d2 0x1076034841c8843 0x2e3a211c0690845 0x1a437844d580d2))) (q (q (w 0x139e03486fe89bf 0x1ac2288c0691719 0x1a43ba451380d2 0x7e603481f88a47) (w 0x1a02294c0690ef1 0x1a4376452f80d2 0x15ce0348c3e8a97 0xd822bdc0690d95)) (q (w 0x1a4524436180d2 0x17be03489228b93 0x249a302c0690d71 0x1a46b6460b80d2) (w 0x18a603486f48c3b 0x1d9231ac0690ecd 0x1a45db467180d2 0x19ee034870a8cef)))) (q (q (q (w 0x93233fc0690df9 0x1a4123424d80d2 0x168e03485a2848f 0x118a197c069065d) (w 0x1a42d2446380d2 0x182603486088b4b 0x6a303c0690c0d 0x1a4538401b80d2)) (q (w 0x1a603482368d03 0x8de44286871191 0x8da34dc1a10f19 0x9c0f542378c32) (w 0x3944131469d84c6 0x7b413846b184c2 0xf14342883483db 0x1f9a138c31d0632))) (q (q (w 0x41438c431d9c82 0x1ade6db81970212 0x1ae61ef82130c51 0x37040c9814b0e31) (w 0xd341c143a98752 0x84434a81bf05e6 0x9540e881d7041a 0xdac37789bf04ae)) (q (w 0x20403f8718869b 0x115c1f98d2a8d2b 0x1c621f9c55f0a5a 0x359a07ac0f901ea) (w 0x2e2360c31b062e 0x5da362c12d097a 0x5cc05946c7814e 0x2b40bf41738a2e)))))) (q (q (q (q (q (w 0xf5c0b940ad8a3a 0x1ab42894173999a 0x2b940a1417f831a 0x2d14462418d8a5a) (w 0x2312356cc0d1c7e 0x1b2e28e86c98822 0x10f4352848d00c5 0x359a367c9c1097a)) (q (w 0xece4e08e0d0766 0xf3e1e786cf098d 0x24420582290e31 0xf3c35b8b450116) (w 0x1e740d088090766 0x12f42e187c30d5a 0x91c53a42298d96 0x54400d855f10ca))) (q (q (w 0x23c40be8689029e 0x2d1425880670816 0x1f0c0d088090d6e 0x213413c86cb097a) (w 0x2314356879d0452 0x23ac63588c48453 0x1622114c6c90452 0x9541ed83cf8416)) (q (w 0x1e7413c863b083e 0x2312263c8b50b66 0x1a144ec8dcd0c46 0xecc60d850911e6) (w 0xc9447284c706c2 0x1ac38389bf0e72 0x50c3ce85290a26 0x1424479868509f2)))) (q (q (q (w 0xfa1d9c8b50b66 0xecc12f887b0036 0x1b3422188eb0d0a 0x3334156843711e6) (w 0x8a428d851f0a12 0xfc43d42298d5a 0x185c63a43b384be 0x1ac39c832511ca)) (q (w 0x22d42d9861b0766 0x170c366844f086e 0x146c27980eb0cae 0x1f9c0d3879d040e) (w 0x14e2356c7c30452 0x171c08d84a705fa 0x23746e684630c66 0x195c2e1882d114a))) (q (q (w 0x144c36988f105fe 0xbf603587530e72 0xbf4231c53d14ed 0x1ab400d88650766) (w 0x16cc28d84f301d6 0x1e741038437116a 0x1f0c11487e7034e 0xbf625488c481d7)) (q (w 0x69c3ce820701d6 0x3ae3e182290fce 0x202429681db0285 0x172a253c22913d6) (w 0x6fc13486f70872 0x30b433083630716 0x158c2b085fd0bf6 0x181c28887390ec6))))) (q (q (q (q (w 0x21941d982ff00d6 0x229446b88f10036 0x23120dfc5b3105a 0x13a425381bf0962) (w 0x3ac28f851d0946 0x8a43e187e70cae 0x117446240eb916a 0x146a0dfc51f0a3a)) (q (w 0x6fc103850105fa 0x8a43f381a70f3a 0x3ae07588f30f86 0x1a1447880bf11e5) (w 0x351c07540bf8d12 0x1e744f58809017e 0x1f0c11487e7034e 0x2fc62588ea817f))) (q (q (w 0x8a43f381a70f3a 0x1b041c440bf8f86 0x10342eb828f01d7 0x2fc28f851d1732) (w 0x4bc07c89bc837f 0x8a450886c08453 0x1f9c0ce8809194e 0x12ec28d8ccd0922)) (q (w 0x6fc22c8b410f3a 0x4b20dfc0bf1b52 0x2392114c51b1462 0x23ac479867f0b12) (w 0x12ec25e892b135e 0x72c21b80a90452 0x64c18f81e1038e 0x2fc11c823f04d2)))) (q (q (q (w 0x262a17ec1bf032e 0x144423e85630ac2 0x50c24d88f30c0e 0x13a44ca83fb11a2) (w 0x14742518b990dae 0x16d417e851f12c6 0x4dc1c5827f109a 0x20b445288d70326)) (q (w 0x1a240f082f1045e 0x23ac05f831f11e2 0x279410d42fd837e 0x72c2da85b306c2) (w 0x14d40f7421b838e 0xd8e05f860d0292 0x10e629a8ca30715 0x57c634447d8396))) (q (q (w 0x75c0e881b310f6 0xc94472869f109a 0xb840e7847d11e6 0x144c03586d30e72) (w 0x10dc10d836309be 0x3d409280410a3e 0x1a2417e80e901fa 0xc3c18f886511e2)) (q (w 0x229446b82f103c2 0x8bc0df88eb017e 0x57c66440418712 0x2fc02080ea8367) (w 0xa346c589568083 0x2fc0938b990d82 0xe2402088090716 0x1c1c4df84c681d7)))))))) (q (q (q (q (q (q (q (w 0x19fc294851311ca 0x13e435288f30286 0x6743f385031416 0xa34426879d0b6a) (w 0xe2c134823f04fe 0x3ac28d851f086e 0xc5c36088f10d12 0x2fc1c481e1063e)) (q (w 0x10440481bf11d6 0x2fe20485888083 0x13040d581110f39 0x224428489950fce) (w 0x1d8c13d40eb8082 0xd4c289806b0dde 0x6ca0dfc68704be 0x19fc26f88e5053e))) (q (q (w 0x3d443283b305f6 0x53c0c98d7d01d2 0x229446b81bf10f6 0x23cc34384e9105a) (w 0x50c1df81a51012 0x23ac13e80eb09f2 0x6ac3f38ccd1b52 0x16cc55180411122)) (q (w 0x258c21b8443116a 0x1f9c6668da911d6 0x1e7402088910356 0xea471380f483c3) (w 0x1fc48f88c48437 0x1d14432422f83c2 0x26fc1a6838304ae 0x157c13b85130dde)))) (q (q (q (w 0x19c426894710f6 0x2ec0ad80d502ba 0x1c640cb81931b8e 0x235c2d9822f01ea) (w 0x3704343882d114a 0x78410d87e706be 0x10444880eb11e6 0x12c0618e388437)) (q (w 0x11240ca819701ea 0x78410d88b5010e 0x20240cf831c8187 0x78402088910186) (w 0x219431289ac8187 0x2e642068da905f6 0x116428f84c311e2 0x10444880c311d6))) (q (q (w 0x30e431b40f583c2 0xdb41c186eb120e 0x175c134828b109a 0xd7c478840d01ea) (w 0x1f9c25184c31732 0x23ac22c8e410a3e 0x23cc34381e10186 0x30e020889101d6)) (q (w 0x3ae0798c610285 0x47a07ac0c31cbd 0x1f9c0d288090816 0x2e6407a879d0356) (w 0x10444880c30a36 0x239208fc0c30a3a 0x268438286bb098e 0x23ac127863b0a5e))))) (q (q (q (q (w 0x1134204843d0d16 0x10dc2618b9911e2 0x157c061851d0a36 0x53c43d825f02a2) (w 0x1c646b9884d04ea 0x1f9c08f814b029a 0x1e740d288090356 0x30e020889101ea)) (q (w 0xdb443d8e1b1099 0x96c38c40f584be 0x20246e38e21019e 0x1f0c0d6879d0346) (w 0x10444882690186 0xd5c05082ac823f 0x213413b88eb08b2 0x6b43ce8269023e))) (q (q (w 0x30c3e181a90fce 0xd0a08fc0411122 0x1a5406882550416 0x53c5d58d5f00ce) (w 0x1b9c4d0878510f6 0x1f9c07a806b0a5e 0x20240d6879d0352 0x1a1c06187c30346)) (q (w 0x22d20a5c0411122 0xc140a585c11752 0x44419a83c911e2 0x20242818ccd040e) (w 0x1f9c0d6879d0346 0x224406187c30352 0xc140a541e18082 0x23ac5af85b511e2)))) (q (q (q (w 0x30340f083570a36 0x6a43f381ad0f3a 0x10444880c30f86 0x172c2c7866a8297) (w 0x1a342da806b0e72 0x23ac21b82070916 0x14241ab851d0a36 0x202407a814b11e6)) (q (w 0x1f9c0d6879d0346 0x224406187c30352 0x142472e414b8082 0xd4c19e878483c3) (w 0x99c10581e111e6 0x2194015825b05f2 0x2eb443d81370e32 0x371c70d8e21019e))) (q (q (w 0x47c0a58361010a 0x1e740d487e701ea 0x1f0c0d18809035a 0x3d602088910186) (w 0x50c07a805b07c5 0x333427c851707ae 0x6a43f38e3f0a12 0x68c40481ad0f3a)) (q (w 0x10444880c30f86 0x16c0a68178823f 0x3d4333818c80b7 0x1234240848b00b6) (w 0x38fc08f851d040e 0x6a4404879d0fce 0x30c3e181a3035a 0xd22020c0411122)))))) (q (q (q (q (q (w 0x84c2a5405b844e 0x128431183ba8187 0x47e26b890881eb 0x1ec20a5c16309c9) (w 0x1c0420f41798342 0x86e0ce878c831b 0x261a117c627007d 0x221212dc109020a)) (q (w 0x8be12f886b045e 0x11a213dc40107e9 0x1a344614237846e 0x304460e42fd910a) (w 0xcf634e8260863b 0x15fa1a1ca071109 0x2d141a1434d8e26 0x12a425c834286af))) (q (q (w 0x61c03c43439682 0x61e282851c80f3 0x8dc1ab85051941 0xd0c642823686af) (w 0x81c28e434386ae 0xf4425882fc86af 0x142428d43438686 0xf4430c82fc86c7)) (q (w 0xea60888cac85fb 0x32b21d9c4e90afd 0xd0c11b83d192ee 0x13bc4e8423785fa) (w 0xd0e0d2801085fb 0x214a10ec15f0439 0xf8e3688875048e 0x24ea1b7c36f045d)))) (q (q (q (w 0xffc5f144698b36 0x2934291447d8b06 0x18ac564448b8bca 0x1cfc297448d931e) (w 0x12e669281f8894f 0x6ac3fe8e130fb5 0x131e0218885034a 0x25f2277c44b0bad)) (q (w 0x221229cc2230512 0x17ee0d581a715ae 0x25b22fece431c29 0x1ff44ee8dc101a6) (w 0x221405b819f01a7 0x17f4442460d9896 0x1eda2fec0b71896 0x17f43ed81a90c1a))) (q (q (w 0x24122fecc4b110a 0xe84297843708ee 0x22ec60486470492 0x1a242da88991042) (w 0x9264648b73118e 0xf5c4b680810165 0x12f44ca815b00ca 0xea433383471b22)) (q (w 0x17f446182490cca 0x210413482c3007e 0xb2c18b838b050e 0x1cb41c4831905a6) (w 0x1b1a124c0b703b6 0xe2c1248bab029e 0x92605b838905a2 0x15541fa849f117d))))) (q (q (q (q (w 0x135448d8083118a 0x78425181731192 0x16d45b980ad1c7e 0x1edc46182871082) (w 0x304411588bb118e 0x29ec0a9815902aa 0x9243fe819b0fb6 0xbc401f885b19da)) (q (w 0x17f41c5828705a2 0xe2418c83170f6e 0xe2a056c72d016e 0x33b405688230526) (w 0x67c06987b6815b 0x2b444280430352 0x2041b8896c816f 0x10c5d58b6b1abe))) (q (q (w 0x391405b87db015a 0x3912069c0ad110a 0x221402180d3029e 0x2b605b87db015a) (w 0x4a05bc3490025 0x64c0a780431432 0x32cc1c4404381f2 0x2e64702851d0816)) (q (w 0x29ac26f40d382de 0x28c40b6812d01d2 0x694442838905e2 0x2dc05687930ffa) (w 0x254127885b0c8e 0x110c1e988bb1192 0xa3c11c8a19144a 0x208c66684f90a12)))) (q (q (q (w 0x34c653851f0a36 0x33ac1c5884106f6 0x1ff40d288851526 0x10e05687930086) (w 0x19a205bc2471595 0x2dc32388c90a0a 0xa3c4618689183a 0x208c2208b99047e)) (q (w 0x9a418d88c70452 0xe2c1c48a2519d6 0x58c45d801310b6 0x19c00f8a190026) (w 0x35cc0cb81931082 0x67444287fd01f2 0x1e4c02187db0356 0x32fc5d54043815a))) (q (q (w 0x1a240c440b7829e 0xc34463801b1046 0x372c1c583890622 0x1ff405b801301f3) (w 0x1f6c0d688850342 0x1e4c02187b7034e 0x17ac3fe4043815a 0x11040d381a10fb6)) (q (w 0x1e4c18f83190f6e 0x7fc07c8013015a 0x25b20b6c38b0712 0x4c02189dd0bda) (w 0x1f6c0a9834882e7 0x11040b987fd033a 0x10c0568793150a 0xe240ff80f90026))))))) (q (q (q (q (q (q (w 0x44a0b6c16d0716 0x54c3fe819301be 0x17ec3db87db0342 0x1e4c1c4816d062e) (w 0x3e40098043015a 0x36a466689788027 0x1e4c00984c68087 0x12440734013815a)) (q (w 0x37e3a0852e815b 0x1644342806b1761 0x3c44ca40e78c8a 0xc72089ce5f01f3) (w 0x54e11c823f1b26 0x5b62cf83e913dd 0x183a0b9c22315c1 0x11fc5704189995e))) (q (q (w 0x166c52d41e183ea 0x8ae6578c1114f6 0x8e61a38a5b0689 0x202a124c5bf1265) (w 0x142462d43119406 0x2ecc3c443718a56 0x1f446d8829919d6 0x21a411b838b06e2)) (q (w 0x219c34488630d06 0xdee626899486e3 0x214a23fc6d70a35 0x143224fc25f007e) (w 0x131e12b8259099e 0x133e448864d110d 0x1102286c6230025 0x14ae1c5838903fe)))) (q (q (q (w 0x65a2fdc0971b2d 0x99a2fec0971986 0x153e04b8b070a9e 0x153c017805313ad) (w 0xbe2fe85fb012e 0x2adc0e3850d03d5 0xbc21a8057045a 0xbe2fe85fb012e)) (q (w 0xbc116c50d160d 0x8b2017c5fd012e 0x2de2116c5fd012e 0x8b41128815012e) (w 0x25c0ca85fd005e 0x14c2868ab8805f 0x2dec40a8195032e 0x153e0848012845b))) (q (q (w 0x1622116c197045a 0x218c430827b0ba2 0x25c42dc851b0a3e 0xdc22fdc8590956) (w 0x348c2e543719c1a 0x1c1c39c861d083e 0x218c1b8852900d6 0xa24593827f199e)) (q (w 0x17ec0d588550506 0xbc42c826904ba 0x2143c480670fa2 0x56c0ae856910ba) (w 0x127c048808b102a 0xe2c42a402f845a 0x1e243e881ab06e3 0xbe017822d010a))))) (q (q (q (q (w 0x4a2fdc38b046d 0x22c40a8193020a 0xbc116c22d0122 0x2442a78196805f) (w 0xbe017822d1972 0x18d2116c0910dbd 0x8da2fec6430be6 0x12bc16c460d8712)) (q (w 0x19cc00d836e85b3 0x1e6c0d2888e8c3b 0x67c3f24637900e 0x37e06f857c8c77) (w 0x15f63f1819f1119 0x38e4330c4b30025 0x7b667581ec8d0f 0x152a345cbcb0a25))) (q (q (w 0xbfc3cf454b8552 0x68c3c0468d8efa 0x33fc26846958efa 0x7fc0e6469d8716) (w 0xe2434e8189063a 0x325c24641898716 0xe5c2bb88a0839b 0x21c48f448d8726)) (q (w 0x1ab642289948d3b 0x2b0427e8c8315d1 0xde46bc44fd888a 0x561f6801486f3) (w 0xfa45d3853111f5 0x2d142d346b7873e 0x13fc35b83a11612 0xd8235bc55f08ae)))) (q (q (q (w 0x2df435b46c184ce 0x169a27fc55f09fe 0x9f469745a78c32 0xe2453d852a8d6f) (w 0x1b260a786c78692 0x1b2e6b3864d0ae1 0xe2a367c5090a39 0x1b4628082071a2a)) (q (w 0x1f7236fcaf10b09 0x6940d587ff0bd6 0x1bb608987948dd7 0x10432681430dd6) (w 0x1bc62af81ef0446 0x133c1c4830f0639 0x157c0f782230de2 0x1bc60d68794861f))) (q (q (w 0x68c3ff85eb0571 0x7bc11180410c9a 0xae618785670abe 0x2e8c1448cff1ad5) (w 0xae426783451ad2 0x7bc0a1855f0446 0x9be06a826e8573 0x157c336801b0639)) (q (w 0xe24165852b061f 0x29c4bf87dc8de7 0x8ac168829b0336 0x19341c5852b03fe) (w 0x257c2b382b90082 0x157c0a18345043e 0x8ac14d40a783de 0xe2c29580a503fe)))))) (q (q (q (q (q (w 0x193405387ff042a 0x87c1a382b90082 0x7bc2af8143068a 0x159a052c6f30712) (w 0x28c0d18413121a 0x133c15c81430e56 0x29e020864d014a 0x2c06a80d10326)) (q (w 0xb2c16080d1800e 0x24c13d86688de7 0x87c2d081c30b12 0x7bc0a186cb043a) (w 0x157c37982b70596 0x193404086f0843b 0x9ee05284cf0082 0x157c13d89e70325))) (q (q (w 0xc4c2b380410c9a 0x87637982e5043a 0x29426781a30acd 0x1b2a10ec21d0e56) (w 0x87418a83130a6a 0x7bc0a182cb0de6 0x163421386ce843b 0x1341378af31076)) (q (w 0x157c0f781430692 0x233c2aa8a4a84df 0x234c307858f0b36 0x82c312861b1196) (w 0x9bc13dc2b100ce 0xae41b080a5099e 0x7bc020864d0cf2 0x1e52137c55f0286)))) (q (q (q (w 0x157c412807f0dd6 0x29426780410c9a 0x14049883a8563 0xadc13d826f0562) (w 0x19340f781430abe 0x19e415c83610082 0x852137c0a5099e 0x159a10ac3490dd6)) (q (w 0x2d4213dc1a30256 0xac6095812f07ae 0x1cac0d18567043a 0x2bf405284cf059a) (w 0x33f4332859f0582 0xade0a181ef04de 0x134024817705cd 0x193415b8025104a))) (q (q (w 0xb0416680a50082 0x2c053417784de 0x157c10a8177000e 0x10432680a5099e) (w 0x89c65f81b8814f 0x157c053834103de 0x157c05383411516 0x9400f827a82ef)) (q (w 0x34416081b9059a 0x29c11381770e56 0x7bc2af821d04de 0x159a053c0a5099e) (w 0x50c0d181a50dda 0x133c020864d01a3 0x285a0bbc72b014a 0x1f7210ac4bb0982))))) (q (q (q (q (w 0x1e540c981ab029e 0x350c53788250102 0x29426780410c9a 0x7bc0bb80a70366) (w 0x384c3ee40a78abe 0x29c2b381b38352 0x157c05284cf02ee 0x65a052c0410c9a)) (q (w 0x89c2f640a79a86 0x10432680a682ef 0x157c0f78177014a 0x6ce0d984ce814f) (w 0x29c2b3855f0712 0x157a10ec0410c9a 0x159c020864d0366 0x1b4405940a7814e))) (q (q (w 0x134401080650cce 0x279c1158caf05a6 0x65c0ca838b0a56 0x5dc05282b9043e) (w 0x29c364821d03de 0x50c2af80410c9a 0x29c187821c82ef 0xc242b840a782ee)) (q (w 0x1940594177861a 0x14240c4851f07ae 0xc6433386d1132a 0x14ac1158caf05a6) (w 0xae4020864d02ee 0x87c1138143014a 0xc3c1c481ef0abe 0x1f421140658712)))) (q (q (q (w 0x29c068872a814b 0x1043268065099e 0x1ca43ae8dee80cb 0x122a053c6750cda) (w 0x90423940d18a4a 0x190c3e1414386de 0x303400c41778f8e 0xffc05f4019999a)) (q (w 0x6ce1b6822e817f 0x148a10ec2230b09 0x1a9419a421f920e 0xde40bf422b90b2) (w 0x2d24009417f8302 0xb46868053160e 0xb5c4b58197019e 0x33e6bc8725012e))) (q (q (w 0x2b4a137c2d7007d 0xfc413dc9890056 0xac4c442b784be 0x97c4b5819700aa) (w 0x15d41c4402b812e 0xfb41f3896b02d6 0xac13380571562 0xa1c04b8dcf04fe)) (q (w 0x25aa015c36b045e 0xaa15cc09716f2 0x21f2015c09716f6 0x154443a85551c1a) (w 0x2abc21b85cd0aa6 0x65c2c0873f005a 0xadc26282670e22 0x15435488731312))))))))) (q (q (q (q (q (q (q (q (w 0xae44b5813709b6 0x373c43c802b09d2 0x19e433982690512 0x25c1b5822f0cfa) (w 0x9ea015c25f07b6 0x98c02b826504be 0x9bc15c80970056 0xb5c7038d79019e)) (q (w 0xac01f88388057 0xae12f82d706ee 0x56c5fc8b31032d 0x97c41c883702be) (w 0x42c42040579af2 0x20fc02b8193106e 0x6a02bc02b1af2 0x15c24f81b30ce6))) (q (q (w 0xac24f40578056 0xbac1128a1e8057 0x33e04b810b175a 0x25ac0298a1f0d21) (w 0x25c083810b175a 0x15c6bc8097032e 0x189c45540578056 0x1872015c02b00ae)) (q (w 0x6046b8802b0302 0xffc219402b8056 0x180c15d4057886a 0xf14344829c820f) (w 0x1dbc6e58ced044b 0x230c344860084cb 0x1f92133c01b0c4e 0x69c3f5426f834e)))) (q (q (q (w 0xa74341883484f7 0x2841478dcb053b 0x6c22389650a3a 0x99c1b982670c36) (w 0x147449289948143 0xade223898f108e 0x345a050c2670142 0x99c1b98a111b96)) (q (w 0x1a0c45b40a18142 0x224451f80d084cf 0x34611b888d1116 0x33e2166cafd0581) (w 0x1282172c39d08ca 0x19b400d42e789ae 0x25740ac87e285d7 0x76c199819f09ee))) (q (q (w 0x3cc0f782eb147e 0x76e020864b08ae 0x58c0ac82ed0665 0x104325845703de) (w 0x7bc27b80f285d7 0xd1c06c82cc85db 0x7bc17582ed09c6 0x3660ed845701e6)) (q (w 0x199c62e852b1839 0x36444681db01e6 0x13dc22b80410c96 0x4a06cc1ef01e6) (w 0x76e06c80f38c3e 0x77c3ea821b0fed 0x7be1cf845e83bf 0x8da10dc15f1425))))) (q (q (q (q (w 0x9c411b426584ca 0x9261bb824884e3 0x28b2052c5c10149 0x195c0a342cd8b62) (w 0xbae328830a828f 0xd3a176c22f0d01 0x16fc1964309888e 0xc361cd834a8617)) (q (w 0x1142187c25f0d71 0x93c0a143138b6e 0xc5634286088287 0x9aa034c68900d1) (w 0x3f407a41b38366 0x34611780d084d7 0xaba196c22f0929 0x19240df42af8d0a))) (q (q (w 0x11240438430837f 0xd0611182628667 0xbaa138c2710129 0x1a242d242eb8b72) (w 0xbb611b82ec8697 0x17f2185c3770615 0x16bc073434f8d06 0xc562d7831481cf)) (q (w 0x6ca034c5b500d1 0x29a406841b38b6a 0xdb628b84e081a3 0xaba196c5c10659) (w 0xc5c00442af8b5e 0x19443bd439d8636 0x21b21ebc15b13ce 0x1fca1f3c8a10ca6)))) (q (q (q (w 0x33ac29543f195da 0xc9e19389de884f 0x27fa218c35b1a0d 0x180400d84f70c4e) (w 0x114463588c688a3 0x232222bc01b012a 0x115c341845118d6 0x21f222bc01b012a)) (q (w 0x358434487e90272 0x1a243cd445f8302 0x325c1f044738f3e 0x211c631844d0902) (w 0x35dc31089b687c3 0x372c5be83e104ca 0x28420988470a36 0xf8622884570036))) (q (q (w 0x1146469868311a9 0x115e3d086830f3d 0xb6a132cc4b04c9 0x28436a80731b96) (w 0x122e508837304ca 0xd842b789c10449 0x122c23980731b96 0x6c050867304ca)) (q (w 0x21f4341887e84cb 0x6360c684c48917 0x4fc06386830fd1 0x189c50040c788a2) (w 0x1c3c1d944958036 0x1aec21b86bd0a3a 0x2d9c187cc1b061e 0x8ec6bd85ff027e)))))) (q (q (q (q (q (w 0x372c2b88a4506fa 0xdcc13283e1092a 0x28450886d50486 0x99418780a08767) (w 0xf846e585710daa 0x6a132ca1106e6 0x1b5412185ff053a 0xdcc5088dcb148a)) (q (w 0x94072809c861f 0x28646cd81950326 0x99409b8145177e 0x104c6bd830f16ce) (w 0x1b541218c4b0142 0xf841d98dcb0ae2 0x372c11d8a1106e6 0xe2a050c3731422))) (q (q (w 0x3964cc85011362 0x9963f486890fc9 0x67416d430f833a 0x21f21b9cbbf06fa) (w 0x231a1d9c8790d12 0xda400d86890c4e 0x4a00dc61b0142 0x6c6b840a18962)) (q (w 0x6bc46a436986de 0xf8617f8510835f 0x202a1f8c3f11015 0x87c24ac80318ae) (w 0xdbc00d8816843f 0x201c03e88b28983 0x1f4c1af887e899f 0x187c03244d79446)))) (q (q (q (w 0xccc3578e3889b7 0x1462270cc090892 0x2afa28bc9ad095e 0x66442a807901d2) (w 0xd5a29ac22f1296 0x5744c3455f92b2 0x424442456782c2 0x65c15c8c99130e)) (q (w 0x15342c6456f812e 0x154029869f160e 0x33c2b7802d130e 0x25c0cb81950572) (w 0x30e2dd80c2805b 0x33e0e781d90d81 0x14b22a6c6190025 0x193c44844ff89fe))) (q (q (w 0xe4424456f90d6 0x15c666588688073 0x15d624484bd1699 0x16063e386490f5d) (w 0x167e3c586490f41 0x16863e986490fd5 0x36d22d2c6150b4d 0x124409a45a782b2)) (q (w 0xcd422a80188bdb 0xd8c5be89c68033 0x2d1471e45fd8a12 0x12fa300cc0d16ca) (w 0xe241f844bf8552 0x163c4d643f185e2 0xa241b085bf069e 0xd846d682468c07))))) (q (q (q (q (w 0xe2c13482890c06 0x200c1fe84e91af2 0x2654188880d0a1a 0x180e3f988091016) (w 0x180c40385b1043d 0x35e43d282ff05d2 0x143440183fd199a 0x265454683111016)) (q (w 0x1fda10fc7f31012 0x1d4c1af863315ea 0x16c42aa806b0ce2 0xe2a301c8091af2) (w 0x2882304cceb1b56 0x1d5c33884a312ca 0xfc430487f706be 0x35e410f8603100e))) (q (q (w 0x1b5c3ff83fd09d2 0x200c66687c9101a 0x2a34188880b0a1a 0x127210fc809132a) (w 0x201c174830d1732 0x1fdc1af86710b62 0x35e4405821f0036 0x1f244ca880d09d2)) (q (w 0x14344018809199a 0xc466a9821f92e6 0x22fa1f8c61f043d 0x22421983ad03f6) (w 0x179c4ca844311fe 0x1b430f8ace8113 0xf244c7406d9466 0xadc0fdc5e7132a)))) (q (q (q (w 0x27d42cd837a875b 0x27d20fdc1fb075a 0xadc27b850500da 0x33744c9894280db) (w 0x23fc4ca80890886 0x14240fd806d0bce 0x2265b2801280db 0x7ee2828501040e)) (q (w 0xdca15bc19d06f9 0x77c4e083b919d6 0xdce28481fb1286 0xe1215bc2b7177d) (w 0xa6c15b837b862e 0x265215bc1df1286 0x72418d8b990072 0xe628285010a12))) (q (q (w 0xa6c15b837b05b5 0x10e215bc1df1286 0xdee00981cb0c3e 0xe415b8389063e) (w 0xdcc284894303be 0xdce00d885a856f 0x223c4458ca51125 0x164c47343ad846e)) (q (w 0x15642ab8831114e 0x17342e585370aaa 0x187c30886648773 0x146c280823f0396) (w 0xf7c20f43c98a9a 0x4cc168812c87fb 0x4ec6f287d28873 0x33b450884728aaf))))))) (q (q (q (q (q (q (w 0x37742ab88728ab3 0x1e640ce87e28aaf 0x72c2a68a848b27 0x6c54246038036) (w 0x123e24788868c13 0x1ffa1aac3551105 0x182c3f0448f891e 0x201a307c7e50fd2)) (q (w 0x6c01f46118c76 0x7600e85428c37 0xc143e8801b0fa9 0x9046d1430585fe) (w 0x1e8a30ec88f0f1a 0x7c42a24305860a 0xb6428c41f183ee 0x7de264889512b2))) (q (q (w 0x12c444985f30c15 0x1886321822f0946 0x1884250811f0a31 0x170c21b81f70cae) (w 0x47e448853d159e 0x1632310c95b111d 0x333428e463b8a62 0x154c2aa86208c97)) (q (w 0x31ac6d486d68c43 0xd240b1815905d2 0x221c4358555111e 0x22341ef82130626) (w 0x14bc49083db0b1a 0x14f45678891045e 0x162c44286191126 0x289c11b830b0416)))) (q (q (q (w 0x2cd2326c8830486 0x2d92328c5530aaa 0xc4c4468d55086e 0x193420f84370ca2) (w 0x2b3c44286191126 0x162c10582691122 0x1c14441830b048e 0x90c513852f1242)) (q (w 0x14f629e8237045e 0x90220ac883082a 0x1e22c5c449088e 0x1944303864d923e) (w 0x224c117823704d2 0x188c44585bf0c32 0x2252332c0670c4e 0x17cc44683ad03c2))) (q (q (w 0x151c3188313082a 0x224430c88930a62 0x268439f81d90c3e 0x1ac3a9852f1242) (w 0x199411b822f0b7e 0x188c445853d1aca 0x1121d6c62710aa 0x178c2f2865d018a)) (q (w 0x22340f088950be6 0x222420c853f0aee 0x1d044d088191102 0x1d1c03587630a5e) (w 0x8dc2df822f03f2 0x1554447855d00f6 0x225432684d4808b 0xb0c02282ed03c2))))) (q (q (q (q (w 0xa5c2e98d5b0b1e 0x1554328888f0522 0x94433283ad0aa6 0x14f44d080671aca) (w 0x14c411782370a5e 0x187c44886191126 0x188c44581d90b7e 0x116441862710aa)) (q (w 0x241c39185df0c61 0x19432181f6818b 0x187c448804501b2 0x78612d89e0808b) (w 0x89c12c81b300ce 0x171c2c785850416 0x16fc298822f046e 0x2154311888b03b2))) (q (q (w 0x15bc03280d90c4e 0x7846b242518c3e 0x89c12c81e180ce 0x9444478ae10416) (w 0x8dc06286bf0e7a 0x18644498531045e 0x188c44581d90b7e 0x11421b862710aa)) (q (w 0x22542b7806501b2 0x31630f88910c86 0x9a41ed81e10c51 0x35bc10582270b06) (w 0x15544478ae10b36 0x15bc44a80c50aa6 0x8bc06c80650c86 0x222c30c88930a62)))) (q (q (q (w 0x220c30f88910c46 0x14d2022c045086e 0x222c30c891f02c6 0x30ac17140c58c46) (w 0x13b417e41e18552 0xaac19c87d50d1e 0x221c16e8137029e 0x247c06281b70a6a)) (q (w 0x359403d81e110d6 0x220c29e806700ee 0x186440c88811112 0x21540ec861f1122) (w 0x1b4c29487130c4e 0x188c44585bf0a26 0x2b4a03bc22f046e 0x14d4170893d01d2))) (q (q (w 0x188c44581d9045e 0x215430c869d036e 0x58c3e7407b8c4e 0x934289888701b2) (w 0x316448822f046e 0x18640cc80fd0a69 0x223a0ccc6231116 0x13143f784e90612)) (q (w 0x1cfc1fc83db086e 0x15c21a84330e26 0x1941db85730a5e 0x57c0b1893d110e) (w 0x1b4c03d8199026e 0x224c1178237018a 0x90c30f88910c32 0x15e311888b0b7e)))))) (q (q (q (q (q (w 0x104c02b8a6313c5 0x1ee49a830a80af 0x2154311888b046e 0x1392062c0670c4e) (w 0x3641f68ac309ee 0x1ea062c61f018a 0x187c11b80c500ca 0x189c42a86231116)) (q (w 0x9b417140c580ce 0x8c41088d270e3a 0x144c18582470da6 0x8dc435856f0552) (w 0x20644408889045e 0x6660ec85bf1122 0x128c178813300f1 0x188400b888e8267))) (q (q (w 0x26fc09980a70aaa 0x7c1a4820b04b2 0x225405182e5004a 0x194321804515ba) (w 0x31429e809f01b2 0x90c4488531045e 0x19c0cc81d90b7e 0x222c31388550fee)) (q (w 0x187c30c88930c46 0x6cc49b85c6802f 0x163c1058555023e 0x316c334858d111e) (w 0x128c25084d909ba 0x1140148025112a 0x28c06c80650c86 0x224c29882370a7a)))) (q (q (q (w 0x90c30f88910c32 0x188c44581d90b7e 0x134033862710aa 0x20c0ef4025802e) (w 0x1160b28159130e 0x1fdc033819900ca 0x188c445862710aa 0x13430f86191126)) (q (w 0x112051c025002e 0x10c1204045809a 0x38e2041c08302d2 0x20c04c80c58966) (w 0x5fc07687b1008a 0x13401280a3048e 0x19c0cc8017026e 0x1864449861f046e))) (q (q (w 0x16fc121862710aa 0x5e3fb86231116 0x3b43d8858b0805 0x189c42a824702fe) (w 0x187c11b80650fee 0x4dc311888b0b7e 0xb840628078804b 0x215430c822f030a)) (q (w 0x21540ec87f70c4e 0x221c12686d30c4e 0x8bc311888b0b7e 0x1e3430f8891046e) (w 0x963fb802500de 0xb8c17a823301dd 0x349c197854b0e3a 0x93436982a9028a))))) (q (q (q (q (w 0xb8c14f8346808b 0x1d4022886b030a 0x76440c88811112 0x1b4c032862710aa) (w 0x222c2df8887049a 0x224411b822f0c46 0x11630c88930c3e 0x94022807b0331)) (q (w 0x1943fb862710aa 0x187c11b86231116 0xc4a012c6191126 0x112c446888f0aaa) (w 0x1161db8cf715b6 0x1554219844b111d 0x8dc2f783130746 0x224430c8893045e))) (q (q (w 0x188c44581d90c3e 0x261a03ac62710aa 0x1f3c56a85f902ca 0x14c40228075111a) (w 0x188c44586191126 0x187c448862710aa 0x2c0444a40458486 0x36432183ed15b6)) (q (w 0x2c8a03ac61f1122 0x154c21a85d507b6 0xbb429283130746 0x9a41208d1d111a) (w 0x1bc18582470416 0x24843a080450f1a 0x8dc01280750a5e 0x187c4488531045e)))) (q (q (q (w 0x188c44581d90b7e 0x5c3fb862710aa 0x9621b81f6802f 0x107a022c2370b8e) (w 0x1ce44fe8025804a 0x163c4478555008a 0x224c298858515c2 0x2254311888b0c32)) (q (w 0x1b0c383802480eb 0xf6c03a820b04b2 0x220c0ec85bf045e 0x364448864300ca) (w 0x188c4458d650a7a 0x187c00b862710aa 0x155439c8044804b 0x166c12c888f121e))) (q (q (w 0x16342c1820b0b1e 0x1943218895004a 0x5c6b2853d01b2 0x18644498531045e) (w 0x7642df861f1122 0x189c42a86231116 0x24841d282cc802f 0x8bc11b852f00ee)) (q (w 0x7642df86191126 0x189c42a86231116 0xb942af40259106 0x190c2b7889502c6) (w 0x223c2aa832d004a 0x224430c8893046e 0x188c44581d90c3e 0x220c00b862710aa)))))))) (q (q (q (q (q (q (w 0x313417340258992 0xb9412d83a118b6 0x166c0b18583044e 0x18641ba8c9715c2) (w 0x315400b82430c3e 0x156c2a340458a62 0x14bc03b8921074a 0x1864449822f046e)) (q (w 0x188c44581d90b7e 0x1d6441862710aa 0x225403280450049 0x224403a80d90c86) (w 0x21c0f040258c3e 0x3443168312808b 0x1d6448888b111a 0x14c45fe84ad12c9))) (q (q (w 0x1b4c693807500f2 0x14bc49081d90a26 0x16fc11782370ade 0x15c43582a91116) (w 0x21544488017004a 0x187c30c88930c4e 0x10b412340758c46 0x1e402280750482)) (q (w 0x15bc28986d31a4e 0x5c012805710d6 0x8bc11b85bf03b2 0x2154311888b0c32) (w 0x5e30f88910c4e 0x963c6804302f1 0x68c0d280430ef9 0x5142694025804a)))) (q (q (q (w 0x15e240812c808b 0x15ac2b683d512c9 0x1de546849480eb 0x15a03dc6270025) (w 0x191c3e34057890e 0x34743bd40838f72 0x28e40de89890ca6 0x1404783dc8133)) (q (w 0x101c20685da811f 0x397c2078b988147 0x3c423f40c58a3e 0xc0c31781f281a3) (w 0x38743e840ef8602 0x135c1ad87d50036 0x195c3e587df0fa6 0x4ce31187da823f))) (q (q (w 0x6420acc5b10fc2 0x315c2b18cc7058e 0x17cc32186890c66 0xca41b241658b32) (w 0x59407782c9023e 0x165c37c86f70dc6 0x1ce43b18a4d0b32 0x1ac2918671069e)) (q (w 0x1a243eb87cb0fbe 0x3be32185f3062a 0x17cc2e181330c1d 0x1f5208fc6430fd2) (w 0x9a41bf8133870a 0xf0c31985cd05e2 0x4ca0b2c6890ac2 0x17340ee82f104d2))))) (q (q (q (q (w 0x1acc293855518ae 0x1dfc62087d90d26 0x29e406884370d4a 0x1a243e587df0a3e) (w 0x1e8c25c8605058e 0x3bc23b84a508f2 0x1ce43a9859902ca 0x5640358671069e)) (q (w 0x1a2418a811f0946 0x1fa42f986430cae 0x147435b877e81a3 0x1ce427486591cbe) (w 0x331a077c68900d6 0x318418087dd09d6 0x2e6425984d50c62 0x19743f1851b0946))) (q (q (w 0x1f5c3e580ef01ce 0x1d8c3a984e90bba 0x17cc068868900d6 0x1f72073c7e90c86) (w 0x331c3f184eb18c2 0x3be3eb87cb0b22 0xbd40778a990b95 0x10dc26a863105e2)) (q (w 0x14742518b990966 0x1ce427485dd0a36 0x17cc344806b0ea6 0x1f5400d87d10c86) (w 0x39e3f480d101ce 0x39c182870d09a9 0x56406884e90fd2 0x1474586851a81a3)))) (q (q (q (w 0x424082877681cf 0x47e105833e81df 0x312201fc07b007d 0x1ec4a04133886e) (w 0x4a01fc22f007e 0xfc1c483690646 0x1ee30b833c807f 0x566635891916c9)) (q (w 0x5962da84a70565 0x5a61118dd31ad1 0x25e20bcce0d0a55 0x17e20c2cda90dae) (w 0x8540754191802a 0x3ae06c8b990966 0x2a220ccc3ef08d1 0xd046ce802703fa))) (q (q (w 0x173c358402793d2 0x6de1cd8bf68367 0x1fda0eec4f90a35 0x78c3da41e18d36) (w 0x2484413871683c7 0x1a9401586890a5e 0x12c43e284a90f6a 0xb2411981d283e7)) (q (w 0x1d04318865d0af2 0x14bc23d87530ec6 0x13541a7860500d6 0x1f1c2c785f30d06) (w 0x1ecc3d3843f135a 0x14943e285b707f6 0x9841b041f78f7a 0xf041dc8269048a)))))) (q (q (q (w 0x15dc1058235039e 0x7406f85450e2e 0xf6c39c89210e82 0x1ac29785f70bea) (w 0x1a242aa860b03e6 0x36429281f70f82 0x1ef42db861f0082 0x1f1425784a30f76)) (q (w 0xac5a283fb0962 0x1efc25487b50d4a 0xed42578a14803b 0x1ed425486a5003a) (w 0x12a43da86a503c6 0x78e0d2877c803b 0x5dc2f9803f0c15 0x1f140208a170f8e))) (w 0x12a425784a30c3e 0xf9c4b10f7a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,214),(10,1058470171944542347),(11,118210385412143),(12,16711393425),(13,1581239),(14,977399326840569880),(18,1085473073849827359),(19,4888642615820090189410923829395631),(21,639039),(22,8670902065331216572480),(23,100067303481398),(28,1139532214713000089),(31,63),(32,1982578),(33,16174522521),(34,104576584812092059776671775),(43,959382729375531144),(45,129205166882955),(47,779209057533853835),(49,8117486221324723585168),(50,16242131067),(52,302093943761104205012525252655),(53,1860057023036375102),(54,139103657762927),(58,1117020816129253544),(59,62478827583198944797349875342035583006),(60,1116998272919207993),(61,9187298300608306823336),(65,1135026963066347544),(68,1704140),(71,8486434621845811880075),(74,138555110064257),(76,62568774119544690008178811),(79,927837191354318991),(80,2040025),(81,1085495068377850032),(82,12322780866295170981919),(83,1069617372876151744336341958694),(84,114910240563337),(86,995394484165582994),(91,102815008792711),(94,131957100691567),(95,129206643695786),(97,38690127715139717798682650),(98,114359478132877),(99,76171477202652687275352091),(103,6272532552837344190503),(104,74959156763271189135605788),(105,119309964910745),(108,16242262139),(111,316949526353321231821270663210),(114,626472622208523650349594476717),(115,14765645977),(117,133055470837883),(119,9150553421901131235448),(120,13490135185),(121,243),(122,65289927305010855409795206),(124,139103053226129),(125,932341341542989959),(129,70730683838633239379574991),(131,9335174031211019190449),(135,131957100494959),(136,14497161361),(137,16979796113),(143,11585325460900047896602),(153,132498466873425),(158,32340979549718945017839630),(160,136905372704925),(161,747788326878469900157426458666),(163,8929187982269022707835),(164,16980336793),(165,990912328102273183),(169,76473745411448850015985837),(172,132505849749708),(178,11693407061300033432550324987017126742634235551778),(179,65289816381322892860866696),(180,9298240006267967332527),(182,9335110967619747274927),(185,9335137998015013806255),(187,1135040157205880856),(188,16711688363),(189,8043618173089699971210),(191,316949526353087007803786313742),(193,126457662529583),(194,16175030425),(195,16980246733),(196,626472622208523627809203470480),(197,132506722099376),(198,2474726346262798094271334486065166),(200,8670987648569691291822),(204,139104396075184),(215,7018337715373481954044637315301468),(217,72846525437937515333279914),(218,29922832695026112912244742),(219,9335169526511208890573),(220,94018043199622),(221,842266598605668486),(222,124804368777350),(223,170161290326090140832086530934941390692386),(224,92918531571846),(225,95117554827398),(226,99515601338502),(230,9335174030111171772494),(233,2454431560583041301546289728946210),(237,1917051),(238,14698610845),(239,105563720745104),(240,864777999537930265),(241,684626312559845400),(242,120410080764051),(243,1035927981531660455),(244,85772108693569),(245,1035927981128999046),(246,539800194699079200786558976153),(247,132506923630797),(248,13208364209366475677737),(249,71032878382032697248587800),(250,1139543212648169648),(252,1873567821918486590),(253,16980353169),(259,14228791441),(260,8597178146578054185105),(263,2170465435547780508135207559380998),(266,139103993274521),(267,247605539200129040543652315146),(268,118208171483271),(269,842260551895662620),(270,1062978719843836079),(271,1089992619281596446),(274,9150666023438097121409),(276,7969804172997873025160),(277,9187433411894454108214),(278,118209245339783),(279,12885426239),(283,1572993),(284,1053945129088696492),(285,102816418201768),(288,1080969473349263407),(291,38690127697123120131727374),(292,11142297321521979711530),(294,15938563403666657337406),(295,131955220668463),(301,7932964730244871307328),(303,516155),(306,1117024659453255708),(307,1117005965943611470),(309,534855084482648927517646463110),(311,1080949679992283153),(312,1135039059909247105),(313,138553096355963),(317,1134992876326035473),(334,9298276004824792498305),(336,1062978719843836077),(339,7932942212247070113857),(342,132505983975581),(343,15200986380191813951568),(344,8154379716068944035988),(347,1139542661952422032),(348,113811198828691),(349,1139544862251368625),(350,837771247731761298),(351,1089973376620331187),(352,1089971177462849682),(354,118211392823431),(364,139103993274583),(365,810742502202146832),(372,105563720745112),(373,13355924648408021327914),(375,968376734893449369),(387,2028399433919380983149711151349784),(388,9150670557277515866319),(389,38690127697123120064577550),(390,1117025214175879373),(391,9150666010241070784529),(392,121509457936414),(393,108203104088588605979025455),(394,37783433390990833203511358),(398,1089973926577488042),(402,13577672901705373409360),(403,74960522101592658541912216),(405,7969817691493336531089),(407,38689869474234035106930714),(408,1035941176878686272),(409,113813010768017),(410,16711811229),(413,995412625906122888),(415,11585104749883086422042),(417,5387097863744825860127),(421,36876702119275416187813944),(422,15827788350986566361114),(426,927847086824210463),(427,14765686929),(428,7637740263871517638790),(432,11677450286),(433,16980312221),(435,102266997989527),(438,139102785298641),(439,12886196287),(440,100067369812022),(441,14362878006),(444,10603716663),(445,1139547061274288301),(446,810742502202245148),(455,132504104665233),(460,1116971880478400537),(462,869296444452053127),(468,16980312209),(469,1468229558448218118),(471,5387097863744825860121),(472,7969961829224621981831),(473,1117024661466521658),(478,118208171556999),(482,1080962878159519856),(484,1139529467410391213),(485,927847086958968910),(487,129758144315435),(488,16980517080),(491,70729060245896936257798267),(492,896316391606640786),(496,2596450523211285630464298385334297),(497,50183103494236468530076297548616032270),(498,7969961800084342595720),(499,128655343706179),(501,986403780873633931),(504,995413728571932702),(505,8929061888627825533051),(507,9298244509318241820880),(510,100949364703452945466384398),(513,14430109849),(520,121510599254173),(523,1117024662808698958),(525,864793391291850816),(526,12322920481182758551622),(527,12322920481182758551566),(528,12322920481182758518798),(529,12322920480632667160590),(530,1117024664687747178),(531,12953411737),(533,1117024663614005338),(535,1117024659587473438),(536,940873120095352198417707655213),(540,972877035583225992),(544,98967926169768),(552,1135043460169998426),(553,1117024664419311718),(555,1135043455203942416),(558,139103053750487),(559,74962256091017690671734811),(561,1892466),(565,842270996652179590),(567,8080642281020750913695),(568,995415378779332754),(569,1117024658647949328),(574,8707921672962785812686),(578,6369256027706776000641441565368346),(581,1135043458022514746),(582,13356496618756112220227),(583,981890282487414874),(585,837756396472057885),(587,74962256122557184735379600),(589,316949526353253673979106279450),(590,1085486268056567873),(591,12214329398),(595,1661898639432073278),(597,119309226336310),(602,136903761952921),(603,7933005262641651941512),(606,14832836817),(607,37783396492986988307603485),(608,12483543103),(610,12765696388745191309338),(611,50183225198597609352348236050682134542),(613,7626800101776549144912080545464376),(614,6369300612288459218998474782474287),(615,8855364983772758269967),(616,1080963428250927248),(617,12765696388194831515674),(618,37783396492997435614281784),(619,1135009371148263485),(621,14631493755),(623,316949526353118546747019640854),(624,9298140911678505844881),(627,316946806196426601916638249030),(631,1085497266461343889),(637,1139544312226996437),(638,9335137998014544224463),(639,133053390495867),(645,7600896314764337471503),(646,231),(648,316949526759190140437536423992),(649,1945625415956414526),(650,14497153181),(651,74962293209726507498004688),(657,1891582220427968574),(660,1927611017446932542),(661,12953485483),(662,138554706968699),(663,1909596618937450558),(664,1859799),(665,16242262243),(668,1085496715766096047),(677,316949526537802161915496316954),(678,249),(679,10671546503),(683,8043618172539943247899),(684,1116998822070853648),(690,981886983549706264),(691,8080538682834816122944),(692,981886985562972214),(696,1135009372893569078),(698,1085495068377948360),(701,1860057022566613051),(702,1053947876390813727),(703,12765628834750780792858),(704,1135009370880303128),(713,1053928084376207391),(714,69518621698681124309262435),(719,1135009370343432208),(720,1135009371148738588),(721,38690127728651067040546842),(722,16711630971),(723,14698373277),(724,76473708761179823835635920),(725,139102986625233),(740,4612194984016132833342),(752,7707632599821125204926016757661747),(755,131956832059503),(757,102815747006621),(758,8154433775209471484040),(759,38689869460746876463071270),(765,1441921),(766,139104664256669),(767,76473450479738993033724076),(768,14429692049),(769,12953428120),(770,316949526574718196101484789822),(771,316949526759163115541237317688),(772,136352395329688),(773,36876702132791713634910270),(774,1507457),(776,1080950782457413697),(781,12953542719),(782,7464521003396424265348751385165871),(794,316950433490448339558178979902),(795,1080969474289565808),(796,113810125070475),(797,129207046324394),(798,864791194617643062),(805,13960282269),(816,1777817),(817,1135028616763613340),(824,37783396492997435882717244),(827,38690127728651067040612378),(829,37783101309046415067316241),(831,4612194984014522073136),(835,13892788369),(837,316949526353118546196928184342),(838,9150269686871960772624),(839,14351864145614343323654),(841,14315123789751604543522),(842,711652313672458256),(843,120407194738827),(844,111611101716619),(848,990898032504709268),(849,3547451),(850,14228791503),(851,54407528654423566593441931),(853,932341340804661275),(854,139104396075229),(856,8597218666330316988586),(858,968361341193633816),(866,547222695745580433061920735368),(867,12953542810),(870,1135039063399211201),(871,16980246685),(872,76473413523191105452359852),(873,3547447),(875,14832853192),(876,98416962224275),(879,136905037275306),(880,1080981022718935184),(882,80273610948675),(884,309519165923712734181814820878),(887,3547457),(898,3481935),(899,3514703),(900,711649014735487006),(903,3416411),(905,3514715),(906,1035908187906162790),(907,13208413754460270772294),(909,11437499272096421175318),(913,3449191),(919,139102651015372),(920,1094495120404332698),(922,102815746965555),(928,3481963),(931,3416435),(932,7600842272124739649670),(940,118209782210714),(943,1080944184179867760),(944,702641815480746012),(955,1116972981198831736),(957,1053922586415644778),(962,11806479192865622130736),(963,981886983818403975),(999,1058466322848104590),(1031,837748703783444496),(1032,842274847291949210),(1034,819735405792378934),(1037,981870490875461722),(1038,1089973374606598168),(1039,927821796849270862),(1042,981864992377716826),(1049,1053944577587634200),(1059,16980336848),(1061,981886983012835344),(1151,131956831797359),(1155,3449209),(1156,9298240006267967611082),(1160,1135039612953878729),(1164,132505984000209),(1166,14295474316),(1167,118208171548814),(1168,3481959),(1173,119311240405195),(1174,981871590387089498),(1175,139104060407925),(1176,1058448728514674830),(1179,3023151),(1182,7084391984856363483200),(1183,133055739748507),(1185,86871888822416),(1186,1134992876326084625),(1188,932354533937168400),(1190,11437526296992653131814),(1191,98968060395688),(1194,132507057660097),(1197,1139543212648366288),(1198,14765744282),(1199,869297544836251801),(1200,1121502420356202632),(1201,13960290457),(1202,16175005903),(1203,118208171557017),(1204,87421510426678),(1205,113811198828698),(1207,968361341327933576),(1211,16175005897),(1212,16175038617),(1213,3449143),(1214,102816149790890),(1216,1134993977985957913),(1218,1134987379708313724),(1219,864771402066083904),(1220,837749804301860922),(1222,121510733422799),(1224,1040449725382910154),(1225,16980238489),(1226,16980353224),(1227,1080950782457741424),(1228,139102986444973),(1229,14698094737),(1232,3481903),(1234,5756041755717075517471),(1235,515043509754858294182025461899),(1236,869296994879168658),(1238,9150670557827942711496),(1246,65288783417697960520188038),(1247,3547439),(1248,12953444525),(1252,1116971880478384153),(1253,113812004135051),(1254,819739253143093302),(1255,8855473062466562695215),(1257,1080977170870689822),(1258,1094495670428688586),(1259,96217939001483),(1264,986391133402873998),(1267,842260551895662682),(1270,16174817455),(1272,132504104665263),(1275,981871590654828571),(1276,5866749241205663326232),(1277,120410952949907),(1285,1139547061408399517),(1286,113813212225695),(1287,9298240006266692165771),(1288,16174817453),(1298,16711688345),(1299,927847088032440384),(1300,9150454355355390812312),(1309,1058470171944280203),(1310,1135039063399211180),(1314,124806650757288),(1318,3449203),(1320,118208104022046),(1323,120409073901718),(1324,9298244509318241452204),(1326,8634062630277010899082),(1327,9187532497135450030186),(1329,118210050646163),(1330,66196621656182437952249999),(1334,12549775403),(1340,1135026967362044060),(1341,102816753819802),(1346,1116998822675251352),(1347,7416487435122425118868),(1351,1085484072322023622),(1360,2039922),(1382,108202919603130169624551471),(1383,16242229475),(1385,113810125013127),(1389,1058466322848465038),(1399,111830139837875022511693879),(1400,2040035),(1402,1581113),(1405,7933045819780329840787),(1411,8486322025257252274310),(1417,3416427),(1430,14698610895),(1432,932332543839166510),(1433,113810125037703),(1435,1080959577744744497),(1439,810742502202212376),(1440,16174973137),(1442,14564384972),(1444,1040449725315760270),(1447,7084252354570109820987),(1449,936862535503962271),(1452,14497259731),(1456,13892722830),(1457,13893214406),(1458,14430109900),(1459,1053941280395296874),(1461,87421510361227),(1464,1769677),(1465,136353804820632),(1469,10671513742),(1470,1802441),(1471,136902151110825),(1472,118208171581587),(1477,14765629585),(1482,1121528813870252208),(1483,9297978704020017471542),(1484,14564294809),(1487,134702725243050),(1493,102815008792718),(1498,118209782210702),(1503,810742502202261534),(1506,12953452601),(1519,1020120927506570785450281861200),(1521,8707921672962785788108),(1525,1745104),(1540,138553096478876),(1544,102816753819818),(1549,1581105),(1550,1089973926376145066),(1556,139102986576077),(1559,114852565094406983399596124),(1565,8117522254519789093004),(1571,1085497266998477000),(1574,132506990485703),(1576,1094504467595583690),(1581,139104396075228),(1582,16443252917),(1585,16175038676),(1589,16175038679),(1592,986403230916870298),(1594,73148720008360226878767308),(1605,108203325463027739284398121),(1606,121510599155912),(1607,106115422691473),(1610,1058460275534569670),(1612,113812742332555),(1619,12953395353),(1621,14765686991),(1624,12953444497),(1628,6715331001493094449206),(1629,837755296490397713),(1638,14832697501),(1639,819754099772031030),(1641,12214648886),(1643,1085463728873529489),(1644,129205167055002),(1647,819734300642762777),(1648,6899902026121131114550),(1649,8670987648019868237962),(1651,106114684625049),(1652,106114214731921),(1653,12953493657),(1654,12953428113),(1655,716156463526002742),(1658,869296444452053046),(1663,9335133471323024957615),(1666,579425458483194356600140841094),(1669,102816082509963),(1678,1058470171944542378),(1683,11437499272096421175334),(1685,1139531115805270173),(1694,121510062317725),(1695,14497210525),(1698,87421241958547),(1707,927828394320977935),(1711,102815008792726),(1713,981899631557959818),(1720,12215107647),(1723,1080981022584717456),(1728,71032730812578761746538634),(1729,69519950030899164897984651),(1732,788217355763310608),(1733,13758603412),(1734,1058466322915647630),(1736,12550660235),(1742,1058470170803527855),(1744,10200989720),(1746,941344690761965702),(1748,16174882969),(1751,9187347845151808798750),(1753,7121262966551994310710),(1754,14698127514),(1755,87421711663243),(1757,14765711567),(1758,7822360836893427728552),(1759,121510733488343),(1761,96217939026059),(1763,96217938968721),(1767,869293696008708238),(1768,797232252337733780),(1769,9298240006267967250602),(1788,511836190030376160359003292279129674022967),(1790,128656685785135),(1793,121510598779033),(1796,9150688561780017922200),(1797,14765621401),(1798,16711688373),(1800,9335137998013805895825),(1801,12550660253),(1807,932347937874485393),(1808,96217939001489),(1811,87421711687819),(1812,1058466322915647623),(1814,13960315033),(1817,132506990280849),(1818,1085496716705767594),(1820,14497210513),(1823,14496800913),(1824,10537345169),(1839,14765203601),(1848,16174940336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d04186859d0a2d 0x2d1425881f30f82 0x19c20f9c6230952 0x186c3d841f786ba) (w 0x7f612f87af06d6 0xdb428e42319b42 0x182c2f987c7132a 0x1f0425784a30462)) (q (w 0x10406c84b10f8a 0x7cc31187bd0c3e 0xd4c23d865e8467 0xaa4152830703a6) (w 0x18c421881f10bca 0x1d4c3b18723149a 0x17cc03585230c0a 0x6dc3e3868309aa))) (q (q (w 0x1ecc3d380410a4a 0x1f143de83fb0f76 0x1ebc419861f04be 0x188c11984a91682) (w 0x7cc3df801d0b72 0x6de25184b1168a 0x2d0425886230b51 0x14420e9c4a90466)) (q (w 0x189c3d6807906d6 0x1efc32285b90f62 0x7c63e287c70d06 0xa243d58073048d) (w 0xe1c00d87ad04d2 0xbc4122c38f0efa 0x128c0f8861b0a22 0x188c3de801d0b72)))) (q (q (q (w 0x1efc32281b70466 0x74c3e3868303e6 0x10200ec4b10f8a 0x7c62f981b78c3e) (w 0x1f140e987c7003a 0x7c43e2401d8962 0x7ce4b287b483a7 0x1914341801d048a)) (q (w 0x1f143de87bf0f8e 0x28a452c423385e2 0x8e2122c01b0512 0x76416e829f064e) (w 0x18cc2a982450f56 0x1ac36987530466 0x6c3d681fd0a26 0x16dc32287c50d06))) (q (q (w 0x1f1c0e987bd0f7e 0x91615687a28467 0x74274865f06be 0x1d8c28d87c70d06) (w 0x1ec4322801d00d6 0x1efc2db81d30466 0x1f1c3e286830f7a 0x17444be41d38462)) (q (w 0x163c31a84e90a32 0x1040bb821d0be6 0x74111861f0a62 0x1eb40fe87c70d06) (w 0xf6c31d42318c4e 0x1cc185841f0416 0x1ed421b84590efa 0x1c1400e83090a32))))) (q (q (q (q (w 0x11f2119c1fd0a5e 0x9a42eb8919088e 0x163c2c2820b0492 0x1d8c11984e90cb6) (w 0x5dc289806b137e 0x1f1c341861f0a62 0x1eb4119c1fd0f8a 0x1f1411887ab0c4e)) (q (w 0x8c63e287c703e2 0x74c11885bd03e5 0x25920e9c7bd003a 0x150431941f3803a) (w 0x1f143d88079129a 0x2f146fc42318f5a 0xd842f282310512 0x8cc3698753149a))) (q (q (w 0x16f4289806b0a46 0x10415481f30f6a 0x1f143e386830c3e 0x16043de87ad04be) (w 0x9120f9c1d30f5e 0x74274865f06ba 0x16dc03587630a36 0x1a0c00e81f30f7e)) (q (w 0x16043de87c50f8e 0x7c40e987af04be 0x186431387c50f8e 0x74e00e83d10c46) (w 0x7c60fe86270f59 0xa9a0f9c6b50325 0x1ad40c987b1029e 0x188c3de41fd9b22)))) (q (q (q (w 0x6da119c5b10463 0x5343d18351065e 0x8dc3d68195026e 0x8cc0fe87af0f62) (w 0x8ce5da81d30f82 0x91640e87310ac9 0x1eb412282470461 0x1343d58b370eb2)) (q (w 0x19c028807f0116 0x1ec411b81d30466 0x8ce0f9808b83fa 0x187c020832f1b41) (w 0x1eac1a985b5026e 0x741d48dc70f8e 0x1ec411b81d30f82 0x22c35a81fd0f5e))) (q (q (w 0x1ad40cb42458466 0xd4c3e3408b8116 0x146c19787a30a12 0x187c0208da10356) (w 0x9143be808b13f2 0x7f43d78233026e 0x8dc0e987c1003a 0x18040f1408b8f62)) (q (w 0xba404587a50f62 0x1554118408b8116 0x1ce460d86890b9a 0x1ed404185b300d6) (w 0x38e436b8995086e 0x74088851b0a3e 0x74c3e0868903e2 0x9e403440838116)))))) (q (q (q (q (q (w 0x1ef456781690f56 0x17cc18a87bf0c46 0x1f1c3e0804102ee 0x13a40f881d30c3e) (w 0x1df428f84370a36 0x20e00e87c50106 0x180c5428cff0da1 0x7428d851f0106)) (q (w 0x1864045801b03a6 0x78e5b8845a8107 0x1734134838b0115 0x187c020857b0e72) (w 0x10dc2aa80830f5e 0x1a2431187bd0b62 0x74c3e086190f8a 0x2162041c01d0a3e))) (q (q (w 0x2a120e9c78900e2 0x6c1c4838b02a6 0x6c24b41538396 0xf4422e8c6a83e3) (w 0x238c118c01303fb 0x284452f83888467 0x8cc474868311ce 0x1092119c23711c6)) (q (w 0x8ce11985c30a9a 0x8cc10982310765 0x12cc1e442458a9a 0x7fc11d815304a3) (w 0xe241c5831d056a 0x6c1228013068a 0x22e20a9c20b046e 0xc741c4424584ce)))) (q (q (q (w 0x4c30f82370036 0x153404a42678416 0xaac151820e84db 0x99c2a6848a8523) (w 0x54e119821302a6 0x6c431868910cd 0x8c01d4233846e 0x8e2508131150e)) (q (w 0x253a01dce2d1285 0xa3c1c481318596 0x219a133c237052a 0xaf214bc8690d06) (w 0xa8e00d83670db2 0xafa152c26704d9 0x8dc00d81071c1a 0x37441878558820f))) (q (q (w 0x7fc06a80cb044a 0x10bc1c489a90596 0x99c11b801b020e 0x9444af40cb854a) (w 0x4c00d8389150a 0xb3c30c80d5846e 0x99c06580130576 0x153406a40cb854a)) (q (w 0x32c1c482cb0546 0x32e2fd82a5046e 0x35611b801b052d 0x237a083c4f709c5) (w 0x4a128c8e10d06 0x1a0c473426798d6 0x90c11c429791d2 0x8dc2fd828f0196))))) (q (q (q (q (w 0x1d41fb851c8547 0x3cc02042a5888e 0xab617585250557 0x99c48c84f50111) (w 0xa9412282ad08a2 0x94412486bd1626 0x3540a98269052a 0x153414b82370bf6)) (q (w 0x1144063857e81ab 0x99c27486d7199a 0x1cc12a86bd0e1e 0x54c13486730cde) (w 0x8dc2fd829908ae 0x1534151848b052e 0x2dca063c0d51222 0xe8436b810319d6))) (q (q (w 0x9142238beb0a3a 0xa7406a8911018e 0x17ec14a828f0a9a 0x2572063c231046e) (w 0x4dc09f842b09ee 0x40e62e822481ab 0x1434229413f846e 0x19bc118c25903b2)) (q (w 0x153411981530ce6 0x2d8420b4245818e 0x11cc122806700fa 0xcfc36e89a1033a) (w 0xaa40a9866d08be 0x99411982ab0766 0x105a03ec0c70a9a 0x154403983d91326)))) (q (q (q (w 0x114c149820308e6 0xbc40e781d9071a 0x1b6c4bd871b05c6 0x65c09b80e9067e) (w 0x19b40338b7b032a 0x14cc0a9801b0ce6 0x8e41d982a90bba 0xaac12180cb038e)) (q (w 0x31c2a682370466 0x1b744d08230848b 0x8cc0a986730cde 0x8c612280c70a9a) (w 0x10bc11880d5067d 0x54c336826500fa 0x71c11c83b30552 0x8cc15582430196))) (q (q (w 0x72450580c70a9a 0x1f615585dd0a9a 0xe2409f82d301c9 0x8dc1c582bb046e) (w 0x153403e82ab0bba 0x1854309407d818e 0x80c28d86410a06 0x31c03e826c8197)) (q (w 0x31e041801280fb 0x111c30f85d118e9 0x31ac186815916ca 0x1f40098623012a) (w 0x3562a682370716 0x316a072c6890f81 0x4fe06a807d0d5a 0x1404044cdbd0111))))))) (q (q (q (q (q (q (w 0x17ec12181cb0a0a 0x2d14704415381aa 0x146c5c58b7d0cce 0x4fc268854d02a6) (w 0x35606a85fb0486 0x4fe11b82991c65 0x6c2a680d51509 0x8ec2ff40d5846e)) (q (w 0x54e03e8243148a 0x4a072c0e50f89 0x182411b41c7968a 0x3562a680d50392) (w 0xe4101c6610a35 0xe606a8095046e 0x17ec121837b0535 0x25408982370072))) (q (q (w 0x2554716403981aa 0xa546734231846e 0x4d401089bc8467 0x8dc14e8317025e) (w 0x2e641d0813f0922 0x36a4119823112f2 0x33ac0a94021846e 0x15b40f78a110042)) (q (w 0x8cc286807d1b52 0x289411b80d50072 0x40a010c23701aa 0x17ec144827f0506) (w 0x8dc339802106c2 0x14240d382648073 0xa1c23980390cce 0xa0c1128ceb01ca)))) (q (q (q (w 0xd842fd828904fe 0x153411b86730042 0x160c29880128073 0x844f6836080fb) (w 0xe404a82370ce6 0x9fc138860c812b 0x19cc01083610512 0x1ea01cc039046e)) (q (w 0x841b0801b16fe 0xe404a82370ce6 0x2540bc82368043 0x1a1c0ef40218042) (w 0x221431388548073 0xe4441407b865e 0x224a01cc2e90b66 0x18945ca8855097e))) (q (q (w 0x1a1c1988a270516 0x25622c8113112a 0x19dc24d87630bc1 0x254010864900d6) (w 0xdbc0c2888709e2 0x22541ae87f70272 0x1f5417481df0226 0x223c01c807a812b)) (q (w 0x1fdc09c8041012a 0x77c089889506ba 0x3cc01087d505d2 0x68c3e0403990d6) (w 0x16cc25385cc80f7 0x6943d240958042 0x4a06ac695035a 0x92c34540e5923e))))) (q (q (q (q (w 0x841bb854b0552 0x40e236804081e7 0xb0209cc0210705 0x177423a413f8bba) (w 0x5e6398804082a7 0x137a0c2c5dd159d 0x8427341ef8042 0x1ae010806a844b)) (q (w 0x148a118c0210a25 0x840fc42338042 0x8de010852883f3 0x10211cc0210a5d) (w 0x3144020423b89f6 0x92e2ee893e848b 0x1812128c0210bdd 0x8412642658042))) (q (q (w 0x91e0108246849b 0x132a133c0210b45 0x84197426d8042 0xa5e2ee852c84e3) (w 0x51a14dc0210c0d 0x177450541478bba 0x1064ea8040853b 0xf8a151c5dd1839)) (q (w 0x17741f942a58042 0x6262ee8188855b 0x5fa06fc02101bd 0x1774032417f8042) (w 0x3662ee80d880cb 0x30a0bbc5dd02ed 0x841f040c38042 0xad62ee84fe8567)))) (q (q (q (w 0x59210fc5dd043d 0x177407541658042 0x86010807681d7 0x8ba03bc6e102a5) (w 0x57c0dd422f86d6 0x88c1a4822302b6 0xd3411b41bb845a 0xaee2dc803f09e2)) (q (w 0x6c15ec52b0545 0xafc4f68cfe857f 0x86c09b82bb130a 0x6ec3bd83d713ce) (w 0x8b40af8359103e 0x6ee0db86c702b6 0x2c1a160c1ab1b11 0x6ec49e82c10c46))) (q (q (w 0x189c116815b0436 0x6dc2ca80de8583 0xb04163c20b0c46 0x207c1ef85b907ae) (w 0xd646c0877b13ce 0x338411781bd02c6 0x8b40ad815f0c4e 0xb1c1a4415b8376)) (q (w 0x207c2dc815b07be 0x6ec117822d06b2 0x209423783488377 0x6ee0ad822d0376) (w 0x1dea160c10314b9 0x56c11681bb19b2 0x189c40a41bb94c6 0x6ee11681bb14c6)))))) (q (q (q (q (q (w 0x336426d80d90581 0x8b40dd8a6306b2 0x56e0ad89d702b6 0x6ee33e85bb06c1) (w 0x30a160c2a903dd 0x86440a40c38552 0x6da163cb811c4e 0x1e2164c4a10496)) (q (w 0x135417882cb8712 0x2152166c86710d2 0x19c4178835f0712 0x219c22e886909aa) (w 0x12ac25184e90962 0x2e2c3c442cf8fa2 0x20c173c1a705cb 0xb3c3e88b450966))) (q (q (w 0xb2a167c013093e 0x18ac26a82f10cc2 0xb2e6b884ab0946 0xb2e16580a110cd) (w 0xbb6009860119bd 0xbd63f982cf0f5a 0x10dc38383fd10b9 0x27340a4886103a6)) (q (w 0x3ac07386cf046e 0xbd424f82150226 0x1fcc16588690a12 0x5f2075c2cf0956) (w 0x4a0a4c3a10816 0x14c42c142158952 0x4f403e88608597 0x19c048836104f2)))) (q (q (q (w 0xe84204892b032e 0x218c1ab878916fa 0x4dc28e821518c6 0x32e42a7814f10a6) (w 0x1f607582cf093e 0xb5442a866b172d 0x362c61d82d10712 0x19840a7885300fa)) (q (w 0x8541d0840b0812 0x3ac167851d16fa 0x2df428e82150292 0xcd4166407d859e) (w 0x198403e84bd0a12 0xb3c24f84ab0946 0x7f408982b680fb 0x1284066816681d7))) (q (q (w 0x14041e383d3096e 0x3f425e8363132a 0xf1c1648968819b 0x247a09ec0fd097a) (w 0xcec09782050152 0x3f409e83a10922 0x3ae20384bd01d6 0x1e24088845d06e5)) (q (w 0x1f440d481a710aa 0x4f63d689950a12 0x4c075850516c9 0x1a466940eb827a) (w 0xea45c581c680d3 0x17f4333413d81d6 0x1eb4069851a82cf 0x3ac3f9863d0342))))) (q (q (q (q (w 0x1822069c13d0f12 0x362c31f82d3024e 0xe24075851b0cce 0x217a0b3c0eb02ce) (w 0x254166c55508c6 0x219c695827d0ad2 0x10dc495807d10c6 0x10c26184bb1c26)) (q (w 0x1eb428e8363139a 0x34c0b38855035a 0x1e240758657093e 0x80c3d640d3827a) (w 0x1e2406987d1034e 0x1722069c0eb027a 0x34c434849f059a 0x191c0a5885c81d7))) (q (q (w 0x218209ec8690ae2 0x155442f824501d6 0x219c09e806b17be 0x10241ff88630986) (w 0x12ac03e87ad086e 0xb9c28e8c630946 0xe7c069849f16e2 0x1fcc0ce82e481d7)) (q (w 0x146a075c7d101d6 0x1eb20a5c357042a 0x52c3c481a71c16 0x4d2075c0eb0fa2) (w 0xe2c14680af19ea 0x38b45cc83a10922 0x4a405c414b81e2 0x33ac6d940b9871a)))) (q (q (q (w 0x101c2078b710172 0xaaa05cc0eb0296 0x5920a5cb7100fa 0x191c23b8beb086e) (w 0x215c409885d0a1e 0x3ac0698869093e 0xa6443182690296 0xa1c41b8db30586)) (q (w 0x4a0a5c8670716 0x52c36b8111095e 0xe2c6d98e0d01d6 0x69c07287ac8297) (w 0x3963e8814b0f12 0x69c3d686610a3d 0x5963e8814b0f12 0x25a20b3c24510bd))) (q (q (w 0xc5c00980fd0452 0x12f465380a90712 0x69c3d680e502ca 0x1f44075814b0f12) (w 0x67405c878881cb 0x1fcc3e8819b0f5a 0xf3c13340b981ca 0x21a43238853090a)) (q (w 0x1b9c134813881cb 0x4a4062806b0d8a 0x12ac25e8125024e 0x3ae1788e5f093e) (w 0x1244057896f0025 0x3ac28f8e5f14f2 0x21a41af885d0c8e 0x1fcc0d487ad1336)))))))) (q (q (q (q (q (q (q (w 0x6ac3c480d3033e 0x2be3e880b910aa 0x1fc058804b16d5 0x29e472f833b19de) (w 0x266c42e864701d6 0x21a41af81a90f5a 0x1e240cf87f301a6 0x1f4405c88550356)) (q (w 0x9ac00940af815e 0x120c05780330163 0x3c41af80eb14f2 0x21a442e86471cbe) (w 0x6a43d6899b09c2 0x1e24069819f0fe6 0x1f4405c88550356 0xe7c24882b0815f))) (q (q (w 0x122424180b081d7 0x266c2708e5f01e2 0xcc069819f0fe6 0x6a43d681ab0f12) (w 0x2c63e880b910aa 0x20dc09b8ce101c9 0x8c46e381930d46 0x100420684ab0246)) (q (w 0xcc058850f14f2 0x191c72f835f093e 0x6ac3c4899b10ba 0x67c3f981a90f5a) (w 0x21a43e880b910aa 0x351409540b181a6 0x1fc0408cef102a 0x6ac3c481a90f5a)))) (q (q (q (w 0x2e442a819f0fe6 0x39605880af0fa2 0x48e25e85ed040d 0x39409180c50165) (w 0x1e2472f80af0162 0x21540d481ab0f5a 0x3904057c7d10172 0x2e609083888163)) (q (w 0x2bc1c486a119e9 0x21842aa8166818b 0x4f4433867f012a 0x10dc42c827d0812) (w 0x2e6425d892b0986 0x1474073886300fa 0x215431e80430a36 0x34c434849f018a))) (q (q (w 0x1f60588789015e 0x258c1e984b70025 0x2c4057863d199a 0x9e403440c580fa) (w 0x33d443389c1106e 0x217409a89610c8e 0x218c22d84f907a6 0x2bc0698869093e)) (q (w 0x10dc0588789018a 0x10c03e8407097a 0x1f40578d3d015e 0x3162838e2c80d3) (w 0x312072c14d12d1 0x1a6057807d00d2 0x33bc0c981710405 0x2bc07280af00d2))))) (q (q (q (q (w 0x5141ed818c80fb 0x191c04f885300b2 0x109c42e89c10692 0x5d40b884f9199e) (w 0x21a428d8ca709d2 0x74c03480e101a6 0x218c21d85b30c7a 0x2bc03e87f30086)) (q (w 0x1984058878910b2 0x118c4df824c80b3 0xc40e781e704ae 0x270441b809f04f2) (w 0x217467a811d0636 0x13e41c483c707a6 0x127c28d851f199a 0x218c2d9863d03a6))) (q (q (w 0x216403e87f30086 0x16440a80b10f12 0x1984057806901b6 0x1a40718caa8063) (w 0x1a940628031015e 0xc4057806901c6 0x2bc30080128063 0x1e14709885280b3)) (q (w 0x1fcc05780d310d2 0x1a601887ad0346 0x1f63c481ad06e1 0x1e240d68a8510a9) (w 0xc43d68059013f 0x7fc06540598142 0x8fc22086de8143 0x2bc02c80a1199e)))) (q (q (q (w 0x19ec11540b181a6 0x21a424f80b110c2 0x333c11e891d04d2 0x38fc3c480d30142) (w 0x218a050c059015e 0x2bc28d80a10282 0x38fc04f40a180b2 0xc43d680af0142)) (q (w 0x115403e409f80b2 0x2bc28d851f199a 0x27c02c80310f5a 0x1f6163801280b3) (w 0x27e3c4860110b5 0x22203ec07d015d 0x1f40318503005e 0x2bc1c482d11b16))) (q (q (w 0xbe02c81cb0392 0x1e403586e700d1 0x1e2471f80190956 0x9a40178855035a) (w 0xc43d680af093e 0x34c434885d0c8e 0x21540d6809e8033 0xe2c01887ad015e)) (q (w 0x5446da40198032 0x660578019005f 0x1eb400c82ed0fe5 0x2d9200cc0af0062) (w 0x36ec66685070886 0x16661486ce8063 0xe82034c067048d 0x6ac008407d8a0a)))))) (q (q (q (q (q (w 0x322c148894c8113 0xc4c29b81d90a4a 0xbdc230820e813f 0x29b416e85e905e6) (w 0xe441d3809f10fa 0xbac2a485370426 0x1b4c292831303b2 0x8cc52687230462)) (q (w 0x3204fc2390e82 0xe24050c3170636 0x16d4079817e815f 0x6040fd89428163) (w 0x189c00c40c58a12 0x1e340e381108197 0x1f543d88995034e 0xea2070c5090a0a))) (q (q (w 0x141407081e9038e 0x46c0f740e18a12 0x39612f82a90696 0x1a343cf81890f16) (w 0x18643cd806d0f2e 0x69c00981fd0c46 0x194070801b01a6 0x3943e940f389ee)) (q (w 0x1b43f4818905fe 0x188c30c87e50fc2 0x38400d80d303fa 0x3cc28484f700ca) (w 0x1b606381fb0026 0x1f44b180cd0025 0xada03ec50100da 0x265403e806d1b52)))) (q (q (q (w 0x1f407c806c80fb 0x3363828238818f 0x4e2069ca4d0465 0x2622070c2310dde) (w 0x2252072c15d02c2 0x91a079c4d7169e 0xd0c4c340f984d2 0x3cc26b886a8237)) (q (w 0x47608e838881e7 0x366768ceb0019 0x6c00280310229 0x1424c81148243) (w 0x8041c641238036 0x49e0a981b6824b 0x6c00280b90219 0x4d402f80a08173))) (q (q (w 0x6c002810d0172 0x26fc118405f8246 0x2e61b08623054a 0x14086811d00bd) (w 0xaa43fa405f8036 0x6dc032817f03de 0xe2426080e905e2 0x17c0ab8155026e)) (q (w 0x45600d8005022a 0xd841318ceb1b9d 0x45400c411d849e 0x14c0aa84c1023a) (w 0x434090805f009a 0x2ba08ac0050036 0x452057c26304fe 0x2bc26083611aae))))) (q (q (q (q (w 0x1340aa80530242 0x6c002810d00be 0x140868ca7001a 0x2844050400d8036) (w 0x14086800d0712 0xad4160400d8036 0xe6c6668c6280bf 0x304432040af873e)) (q (w 0x188c44c410d973e 0xe5c3278aee822b 0xe4c022411d872a 0x2262022c655072a) (w 0x4dc5324121836e 0x3b419f88990f66 0x2d4c2c687f90416 0xfb46c68e290dca))) (q (q (w 0x1aac3fc41239476 0x226c022c04509a6 0x16f407488970246 0x1a8c38981f90e36) (w 0x1d3c3a687470da6 0xe4c32782a9023a 0x4840c2889f072a 0x384c3eb4123822a)) (q (w 0x1e3c0d281ab0ff2 0x1764144828b1102 0x21b4111821d0366 0x4840c282d70246) (w 0x33420e4123822a 0x9c32188970b7a 0x8740b985d11152 0x61444f83930722)))) (q (q (q (w 0x4dc08f4027886e 0x3361f68c710b1a 0x1161ca83930089 0x111402280cd1135) (w 0x1c6c2de80e9112e 0x1b4c351871303f2 0x4743a7874d0e8e 0x9c436864f0552)) (q (w 0xb5c09081850246 0x662022c115113e 0x22a4066c25304d2 0x47e4368649066e) (w 0x1e3c0b1806f0ff1 0x107444b844b0f9e 0x19c1c98391086e 0x2944f087f880df))) (q (q (w 0x19c0378d8d112e 0x482091c3930722 0x82c1f6858d030a 0x48c2118259112e) (w 0x3a439387070726 0x1b4c16e811f05c2 0x1ca44df89210472 0x7641c883970a92)) (q (w 0x227c022883d0b7e 0xd1408f4123822a 0xa7c4df89210472 0x152439486d305ba) (w 0x7641c883970b7e 0x45444f8045107a 0x47c10580cc823f 0x48c44d86471152))))))) (q (q (q (q (q (q (w 0x1ca449089bf0472 0x20f42df81d90a92 0x227c1cb8391008a 0x9d43c74045822a) (w 0x166c1c384ef1102 0x1bc6c640cd84d2 0x33445486471136 0x8e412c824900ce)) (q (w 0x1c9c49089bf0e0e 0x16fc0ec85490e52 0x45444f83970722 0x62a037c04505e2) (w 0x88c08a82d70d62 0x47e30c8898819b 0x4a617d8123914e 0x33606682891102))) (q (q (w 0x1be022806f107a 0x3c2f8814704c9 0x4343208aa10012 0x229c3d984b50c32) (w 0x167444082fb05f2 0x22a41408289050a 0xe5c4ad85d90ba6 0x88c02282f1072a)) (q (w 0xbec57888a68013 0x6cc144821d1102 0x88c08a82d70d62 0x226401381b6821b) (w 0x11416b810d0012 0x2608a889f0b7a 0x190c17d8aa1114d 0x7d41c688a91102)))) (q (q (q (w 0x92420e8269086e 0x24844df87070472 0x7642a487290e4e 0x225c2de8009107a) (w 0xe5c1c9839100de 0x1141788115113e 0x1be1c78880804f 0x1ba086c91f1131)) (q (w 0x1e3c08687b305f2 0x29403380730ff2 0x1c1c17883930846 0x16fc0ec85490e4e) (w 0x227c1c88397107a 0x190c454406f822a 0x2202052c1cd1542 0x29445382fb0712))) (q (q (w 0x82c44b8e3505e2 0x248411c806f004e 0xe441cb81d90a92 0x45444f883d0b7e) (w 0x33444b4027808a 0x2602280270012 0x229c17d89f11101 0x9e02282f1023e)) (q (w 0x10dc0398e110f1d 0xe4c1c8841d0846 0x2a3c62689ac80df 0x1bc44b84fd07da) (w 0x22a444d859b0476 0x169432486551102 0x1d1c11c8129023a 0x1c9c39089210e0e))))) (q (q (q (q (w 0x20f42df81d90a92 0x114004886d004e 0x45444f83970722 0x21b429c883c8013) (w 0x2412f8377045e 0x107409985768013 0x1c8c38287410a86 0xe4c1c882330472)) (q (w 0x482013c5b7072e 0x27b4117802701b2 0x244508115113e 0x11600481da804f) (w 0xa0414282c3001d 0x3ec13082170dca 0x15dc0e781d5046a 0x1c8c3a0820b0a92))) (q (q (w 0x114119823901be 0xe4c1c88329011e 0xb5c000889d072e 0x227c00488a10b6e) (w 0x225c0158243022a 0x111c2e94001804e 0x8cc39185430aa6 0x1d042bb858f0722)) (q (w 0xf9c1cb802b0472 0x2445085b70002 0x225c1c98115113e 0x76c11c4001804e) (w 0xddc0ec85491242 0x22842db8001107a 0xe4408a889f0012 0xe445664001872e)))) (q (q (q (w 0x445185b5072e 0x190c2f982648013 0x1472013c395072e 0x10dc3c783a908ba) (w 0xe44211841d00e6 0x2b6a022c5b50726 0x9643728067076e 0x34741f6820b03ca)) (q (w 0x8e44508065002a 0x1ca44908251137e 0x61444f871703b2 0x18640db850d114e) (w 0xddc1cb83910026 0x20f400088a30b6a 0x1c0c3918008802b 0x228c2868045113e))) (q (q (w 0x9c0db40098002 0x186445380091152 0x445185b506ee 0x20f400a88971132) (w 0x47432780d28013 0x16d41bb81b7002b 0x21b400088a3107a 0x3672004c8990012)) (q (w 0x9e06c806507da 0x8cc39187170245 0x241cb8391004e 0xac00088a30b62) (w 0x5443640278826 0xac0908185004e 0x228c44f85b10826 0x97c00a40278002)))))) (q (q (q (q (q (w 0x227c2d8886d0242 0x123200ac0011146 0x73c03385c51262 0x150c2a48423083a) (w 0x8e439187050e82 0xe5c1c983910466 0x228c44f85b10012 0x5401388970002)) (q (w 0x10dc2aa82248057 0x2d1430c8519114e 0x8740b684f70b1e 0x61406c806502d2) (w 0x228c1c98391036e 0x2444b889f0002 0x240ad83790056 0x45444c8015004e))) (q (q (w 0x431388568003 0x10c22d40019132 0x44c4c980590a3a 0x16b2004c50916fa) (w 0xa8c2c281cb02b2 0xa5c1f486270a62 0x36431d80d900ca 0x1942d38944802b)) (q (w 0x9e14b86430f42 0x5dc0c085a71301 0x19414b80271336 0x295c40640278c86) (w 0x1943218297004e 0x42408289848057 0x9c406802b008b 0x36414b8015044e)))) (q (q (q (w 0xb6428d40158c86 0xba430080d4804f 0x3540f087b08057 0x1965c58b4480b3) (w 0x18043d0406f8a36 0x23e40689810342 0x29627b85ab108d 0x4ba066ce410c6d)) (q (w 0x36c25983e5040a 0x6744cd879a81a7 0x3563f28807132e 0xf1203dc0cd00f5) (w 0x1282066c31b062e 0x12cc4b7826b079a 0x34fc70180e681b7 0x93c267817e81bf))) (q (q (w 0x61c5b240e7900e 0x43601f825681f7 0xb7a08ac03f04a9 0xfc170411d807e) (w 0x48601f82e2823f 0x7ba091c03f09a9 0xfc0354129807e 0x4ce01f823080d7)) (q (w 0x8da09ac03f0465 0xfc11c4139807e 0x506000868e827b 0xd82001c0010005) (w 0xfc3384147807e 0x55e01f867a8297 0xd2a0aec03f0cfd 0xfc14d4165807e))))) (q (q (q (q (w 0x600081be82cf 0xaca0b4c03f098d 0xfc067416d807e 0x34601f80d0819f) (w 0x27a04ac03f0129 0xfc05c409f807e 0x5c601f81f68173 0x38202fc03f00bd)) (q (w 0x6042ab403f807e 0x36005800c81c3 0x1a9a093c12708e1 0x13d401d400b8016) (w 0xa9201dc98d09f2 0x374c1304173937e 0x201c03d861082eb 0xb4441407b911e))) (q (q (w 0x207c2d9875e805b 0x6062d9879082ef 0x16cc0a3802d1119 0xb644785b50b5e) (w 0x21aa0c3c9070269 0x4820c4c887028a 0x4661548d270232 0x4861548af50251)) (q (w 0x46202fc32900bd 0x5fa08cc6d303b2 0x1174032418b81d2 0x14ec34940658752) (w 0x83410885e50282 0x48a0a0c1b10552 0x63643e887f05fe 0x83410881b50281)))) (q (q (q (w 0x4340eb81d1031a 0x128c4df8a4d022a 0x4cc09a82c3036e 0x2ac127800f0a3e) (w 0x9a414c8293051a 0x1864032838b04e6 0x5ac03380870176 0x46409940ab82f6)) (q (w 0x207c31185c10e2a 0x193c061877b0322 0x27ec07281bd036e 0x2ee09b82430032) (w 0x6405d86010155 0x2ae10c80830036 0x4a417f86190eed 0x17040db864f0552))) (q (q (w 0x4140438989103e 0x2ac0c9819501d2 0x864041801b0032 0x864531846a8157) (w 0xe2414981308177 0x2ac67680bb0716 0xc9431d88768157 0x1ac43c887f0e72)) (q (w 0x116412781b70242 0x302407489a7086e 0x57c029804b04e6 0x2dac0328333032e) (w 0x1a6403f8e270d2e 0x12e00d80190156 0x3262029ccbb0f15 0x1f62032c7911292))))))))) (q (q (q (q (q (q (q (q (w 0x1940d387e11692 0x1340a685c10b7e 0x4840db405580aa 0x192055c0e900cb) (w 0x3a402980550caa 0x1340b0881b032e 0x20c00d8019029a 0x212c05540558096)) (q (w 0x64c00d801902f2 0x69c02a819500a2 0x20c025816f00a6 0x4a430c868c80cb) (w 0x14c032880f0552 0x6c00c816f034e 0x64c074804b0106 0x18643f4406580aa))) (q (q (w 0x193c154812905fe 0x2ae00d801900a6 0x273a05dc41102f9 0x18ec05c816903b2) (w 0x147c31185031682 0x4cc4df80bb0a36 0x1940db80ab055a 0x90c041801b0032)) (q (w 0x19c0c980e90096 0x6540288049009e 0x188c0c1405180aa 0x654046805100cb) (w 0x32545b2405180aa 0x1f8c3f08447076a 0x19202ac7d90fca 0x2d8c5b240658062)))) (q (q (q (w 0x1e443cd8949088e 0x16fc0328055034e 0x90c2e085b50376 0xa544c8807480ab) (w 0x12bc2588575191a 0x111c4b28c6b1ce2 0x1d6137879a80cb 0x1e7c34681650f2d)) (q (w 0x100425184b11322 0x2d9428e851f0b3e 0x19c07c408d81f6 0x167c0bd87970716) (w 0x12a43978b2d0c46 0x23604686a5087a 0x16840bd80690fc1 0x12a43978b2d0c46))) (q (q (w 0x592034c6a5087a 0x26443f487e105fe 0x168420084a30962 0x3ec5b2851d0a3e) (w 0x2340d3827900d2 0x6c00c806500ea 0x1a6028804b0106 0x91c06884630fc1)) (q (w 0x1cc13c85a10fd6 0x23625881f080e7 0x1ca055c5c30486 0x146c0db807d0c32) (w 0x643bf87d90156 0x1ce034804b0036 0x18643d081710f3d 0x146c27481b700fa))))) (q (q (q (q (w 0x170c03981a7011a 0x12c02980550486 0x103462340558106 0x1ce2578b45097a) (w 0x5ec04e87870779 0x31ac0398b7102b2 0x20c034805500ea 0x146028804b0486)) (q (w 0x12c45a280af03e1 0x18640f840558486 0x147c2818b4100d3 0x90c02880550a36) (w 0x9ec3d040518096 0x90c31581f080ab 0x1cd409440738096 0x5402d804f1bfa))) (q (q (w 0x7f40db819501d2 0x144e5815f0e92 0x6c00c82ff0486 0xef404e819480b7) (w 0x128c0c18122811b 0x63c01484a10c46 0x86a055c243013a 0x65c0848011034e)) (q (w 0x53c12580550156 0xbfc5318243011a 0x31ac0db801b0032 0x1cc02d806503fa) (w 0x16e028804b0106 0x1864039c9c90fd1 0x16e02d804b0106 0x27402788110015)))) (q (q (q (w 0x53c05b80310712 0x12c121805b1756 0x714304400b80a2 0x370c5c084b1045a) (w 0x1d8c617877a8097 0x1ac4848777130a 0x8b430c875f02ee 0xfd45a08015030a)) (q (w 0x6dc281862309f2 0x2dc428f836309d2 0xc46e1804b0a36 0x6040b8404b9702) (w 0xa2403a80d1034e 0x15430c80730716 0x12c02981b700da 0x20c005814702b6))) (q (q (w 0xd62028c51b09d2 0x25c4b58d05141e 0x1cbc31182c50572 0x6c5b8805100ca) (w 0x146005814702b6 0x6dc40d84bf01a1 0x27b402a8dbf00ea 0x56c02980fb0a3a)) (q (w 0x6402584b100e6 0x51c02880830036 0x12640cb40538016 0x24bc0b6405b80a2) (w 0x128c16c81db021e 0x1e640d387e2811b 0x9a412e815d0b12 0x16c04680550716)))))) (q (q (q (q (q (w 0x12f4495840900ea 0x28340298437089a 0x12a42588b4500e6 0x6c00c804b00a2) (w 0x32c400581470106 0x252005c00b028e 0x188c00a87970aaa 0x18c21b81b7018a)) (q (w 0xb443cf8d8b16ca 0xa2416d879b0632 0xe2c1c482690506 0xc44e081a10f22) (w 0x2c65889430106 0x540c380208097 0x18c0db86230a12 0x201c4e982d11b16))) (q (q (w 0xa241788daf177e 0x27041c583890506 0x32c44a1804b0062 0x29c0db40218016) (w 0x155408f86d30266 0x1fa431187e103b2 0x6c00c819b01da 0x51c2da86010106)) (q (w 0xc445c5404b8042 0xfc2028c4af168a 0x146028851b0222 0x1fa417f800b0096) (w 0x66c00d80190c32 0x2c041860100a2 0x2d9410480a28097 0x12c4cb829908b2)))) (q (q (q (w 0x12e005860100de 0x3334208897700d1 0x2c010804b1286 0x16e1cc880a80a7) (w 0xeac02380030df5 0x107c0b2856103ae 0x47408f80c10842 0x5fc3c187910f36)) (q (w 0xbfc0b381a101da 0x4cc36981390e0e 0x5945284003849e 0xbfc6ab8003100e) (w 0x191c020892c8007 0xc1b6808f002a 0x2d1421b83ff00b6 0x147463584a30962))) (q (q (w 0x250c01880530a36 0x2c01081470096 0xe00d80190106 0x26c0dc80cf0e29) (w 0x3a407f800d023e 0x1dc17886d30942 0x179c1f283890266 0x188c1e383d3002a)) (q (w 0xc40218ccd036e 0x146c27c85090a3e 0x3443f2400b8966 0x1ac157400d8fd6) (w 0x7b2010c593017a 0x329c36680210542 0x31c3318311086e 0x1e2c0c2851f0a36))))) (q (q (q (q (w 0x1e7c3ca87a1097e 0x188c006819d0f36 0x31c33183110c32 0xc00584b30a36) (w 0xaf2010c01b0032 0x5c43c5803199d6 0x1e443cf87a10b66 0x1fd2020c01b033a)) (q (w 0x202c40681710062 0x1864006804113a6 0x13a4010803b01aa 0x2c259851b018e) (w 0x8600d80190006 0x1600280a11379 0xc61dd8afb1349 0xc41ce80ff0045))) (q (q (w 0x329c3118a11000a 0x1946d4831116e2 0x845a084910906 0x147c00d80190016) (w 0x5400184b30a36 0x12cc28d81b7018e 0x142c0bf40058006 0x2e12780e70162)) (q (w 0x5c409782f104d9 0x2c26680e90be6 0x1a8c0358753001a 0x4e438981af0266) (w 0x51a005c0e10bce 0x2e71c800b1962 0x2f8c0058ced03d9 0x18642988ce90d9a)))) (q (q (q (w 0x266c10384910c46 0x14428d84e916e2 0x5428f84591c72 0x146c06384b3036e) (w 0xc2598005036e 0x14720801b0032 0x33ac00140058006 0xc6c092812a8017)) (q (w 0x26460d82468043 0x4fc31183450e2a 0x8e0a3801b0372 0x860648021001d) (w 0x1340338b330045 0xe22011c967123e 0x84011809d073a 0x259c48f804d01fa))) (q (q (w 0x6c00c807d1332 0x6dc001800519d6 0xe2418f829c8047 0x2940b5403199d6) (w 0x56c4e080210062 0x13407e81b70046 0x146758967123e 0x91c38a40238006)) (q (w 0x193c1c5862304d2 0x51c0108989036e 0x371c10c8c8f19da 0x6c00c8ceb0046) (w 0x247c026806701fa 0x86001800512ce 0x207c066815716cd 0x9fc1448d8902ea))))))) (q (q (q (q (q (q (w 0x9a412381471662 0x6e44c287150716 0xc6c0f5801900ce 0x5cc09940238036) (w 0x9fc6e988ff028e 0xe2c2958269051e 0x298c00780318036 0x19c31185310046)) (q (w 0x544b3891f009a 0x6dc00583890636 0x3e00180050042 0x19c31185310061) (w 0x12cc1144023802a 0x338c60d82a48063 0x19c00d82ef0a56 0x3f45698967009a))) (q (q (w 0x188c48f8091028e 0xafc3c3401b8a62 0xe7200dc9670036 0x259c0b183890046) (w 0x60c09e4023923e 0x8c00d86231342 0x3c0488ad3028e 0x840db80150016)) (q (w 0xc002891f01fa 0x1602b81528007 0x4240c9801f0061 0x2c25984388017) (w 0x4240cb801f0212 0x5403680268017 0x146c1258192801f 0xb2a00dc1090942)))) (q (q (q (w 0x2d142578c8d081a 0x82c05f851c803f 0x7c6358241022a 0x19c0078133137e) (w 0xa92007c003168a 0x2440a380670c4e 0x31ac1208a5701b2 0x26fc25781090dae)) (q (w 0x60c00780d90266 0x6c04881470126 0xc00580810052 0x27c3cb401f8c46) (w 0x643c887950f32 0x7c00b8627035a 0x6c258800f01b2 0x24c0a381830106))) (q (q (w 0xc04080910052 0x1f52005c6230016 0x3e0f4878d034e 0x6dc084800b032d) (w 0x6e30080588017 0xc201801f85d2 0x1452011c00b0043 0xc02c81df0966)) (q (w 0x8e01183d30016 0xcc013c60105d1 0x8e00580030046 0x2e0058003003d) (w 0x13e466681270761 0x4b400380e30a36 0x8c00584b301fe 0xa4056851a8053))))) (q (q (q (q (w 0x3fc2598439025a 0x1e01180070016 0xc00d84b303b9 0xba44cd81de8017) (w 0x52a005c00b0006 0x7a402a8073005a 0x5640db82070c32 0x2dc428f84e909e6)) (q (w 0x6e00180830a36 0xd5c1f581e9130d 0x6c2548b451b7e 0xbc08389fb000e) (w 0x3cc001819301fa 0x6e0018107005e 0x51c3118e390305 0x22c35a8dc70966))) (q (q (w 0x6ac0d482710022 0x1d8400c81b706a2 0x544313856701ca 0xc00d813702c2) (w 0x5da00dc9fb000e 0x6ac16d82710666 0x704635801906a2 0x3943b081c50386)) (q (w 0x92c26e86270ace 0xc09b816102a2 0x6c08189fb000e 0x1d840d481f28047) (w 0x7a2014c9fb000e 0xa601489670d2e 0x20c0d386970f19 0xa43ea898712ce)))) (q (q (q (w 0xa64fd80070006 0x13e45be81490c95 0x6c23280230052 0xf2005c00b0037) (w 0x8e05980b50402 0x21aa014c00f0105 0x52a016c78b035a 0x18e40a381b7049e)) (q (w 0x1e8400883531b86 0x13a400381ad0f3e 0xb6001802d1702 0xbe0a680610175) (w 0x7401783af130d 0x141c5c085210966 0x72017c0070006 0x3e00184b3001e))) (q (q (w 0x147a00ec0030051 0xbc5b24029801e 0x2a411440298052 0x1ad42598967123e) (w 0x7140e081ad0116 0x1c00189870022 0xb400b402f9702 0x5f466689770c32)) (q (w 0x12404180bb06c6 0x5346db814712ce 0xa4001802f1b86 0x128421480da805b) (w 0x1340b580d70192 0x7407e891f0326 0x1c014802d001e 0x714190400f8016)))))) (q (q (q (q (q (w 0x119c09780350c4e 0x81c135848700ae 0x1c001844908aa 0x147c07e84b30c32) (w 0x335c0a3401d8966 0x207c0dc85c102ee 0xa409181b68053 0x6a43b086cf008a)) (q (w 0x42c12d80ef00f2 0x20c0038003020a 0x5c2014c4b10946 0x1f544498895144e) (w 0x17040a5402d90d6 0x6a43f487d90fd6 0x13a420880f3005a 0x12c400180fb0a3a))) (q (q (w 0xa46e381b7028e 0xa600e80830a3e 0x12bc5a284050045 0x21c199851f000e) (w 0xdf2014c01d0052 0x70c0e081a91c7e 0x1c0018987038a 0xb40828196805b)) (q (w 0x41423380f4805b 0x1ba42c38b66805f 0x26143af8277147a 0x26240e281c30382) (w 0xbc4c381bd0372 0xb40338085028e 0x1c00182070752 0x115422c8449086e)))) (q (q (q (w 0x113c6b18b450106 0x2c00e80290892 0x188c6c1401d801e 0x189c03f8dc71c42) (w 0x1f9413b803e8053 0x6400b81a905f2 0x389c079808308b2 0x2d141d480030c4e)) (q (w 0x740148147089e 0xa40a3824f001e 0x5e0078459003a 0x2d1400b8b5904d5) (w 0x1c2278455040e 0x1740114017801e 0x100c28f84af168a 0x5a011c07f000e))) (q (q (w 0x3c00e80230892 0x3c0018026801f 0x764fb8270802f 0xd52011c4930fa5) (w 0x8c00e89d30b66 0x3cc31386110032 0x44c30082ab0072 0x3c0058003002e)) (q (w 0x34c6d2401788b2 0x12cc00380f707ca 0x7608d87088033 0x1282014c4b303c5) (w 0xf1c1e981b7000a 0x17a002c4b30052 0x3a40db82710702 0x6943c58145000a))))) (q (q (q (q (w 0x18dc2d9800b091e 0x1640ef80190086 0xc00780170796 0x2034000880a800b) (w 0x13a42848619077e 0x1fd45b8851b08b6 0x12cc00288010fda 0x77c02186370b66)) (q (w 0x3c00b83cb00b2 0x62c25040018006 0x146c22d8127078e 0x1e340388d7716e2) (w 0x2c00087f70312 0x10c31b85b30966 0xf2c02c81df0032 0x32c001800f002e))) (q (q (w 0x16406f81de8003 0x3c00180010892 0xc20180588003 0x12cc000851e800b) (w 0x3c0018005004e 0x6c26d40018002 0x8c20d40058002 0x1415582b50c9e)) (q (w 0xd24000c0030002 0x2e080832a800b 0x38e428d83bb0591 0x4003862314f6) (w 0x37421c812f006e 0x12cc00381c501ee 0x6e409f8344801f 0x3dc0758206802f)))) (q (q (q (w 0x146c28f8321002e 0xc31381b70c32 0x3c2598001000e 0x3dc19d82068037) (w 0x6dc28d851f002e 0xd40078001000e 0x2e259801b0016 0x77c00e80190a3d)) (q (w 0x1c00184b30016 0x7a007c003003e 0x18ea00bc003022e 0x13142be83db044e) (w 0x4e409d87130576 0x1ec36b85b3110e 0x112422c84551106 0x225400084e90042))) (q (q (w 0x3c08980150faa 0x22c30082ab0fee 0x22c72f8003002e 0x187200cc003002e) (w 0x51c4468143126e 0xd241058221044e 0x5543fb80250796 0x640ef8009112a)) (q (w 0x400780170116 0x640ef8d3f0006 0xc00b808b0966 0x12cc71c81de802f) (w 0x5c001802b01be 0x2408981de8033 0x2600b80030056 0x87c0cf86190019)))))))) (q (q (q (w 0x6dc0ef849d01e2 0x5c01584b30a36 0x51a006c0090006 0x342c4df820b0286) (w 0x188c2f381330692 0x340aa80430c02 0xc01581b7002a 0x6400b800f0002)) (q (w 0x13c00240098012 0x4004815f032a 0x6b448f8b3e800b 0x2740e281c10386) (w 0x298c4c3815b0022 0x1c00180010012 0x2c2f582a6801b 0x144c381b9001a))) (q (q (w 0x2453180070006 0xebc35a40058002 0x272c4c38d5f1c3e 0x40048a63000a) (w 0x222006c0070006 0x3415387610016 0xc00289cb130e 0x40048a63000e)) (w 0x26 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3973,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2991⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,Z1212,(R u98 Z2145 98),(R u63 (R Z3247 u59 59) 63)⟩,⟨Z548,Z1407,(R u112 Z2367 112),Z3682⟩,⟨Z724,(R u16 Z1618 16),Z2745,Z3897⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3995 u43 43),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,Z1983,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z351,Z4093,Z351,Z351⟩,Z1236,(R Z2218 u111 111),Z3337⟩,⟨Z599,Z1442,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3786⟩,⟨(R u16 Z782 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z3917⟩⟩,⟨⟨⟨Z194,(R Z4023 u43 43),Z194,Z194⟩,(R u82 Z1121 82),Z2041,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4119 u43 43),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,(R u112 Z2267 112),Z3540⟩,⟨Z630,Z1490,Z2598,Z3830⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R u63 Z2826 63),Z3936⟩⟩,⟨⟨⟨Z282,Z4045,Z282,Z282⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3201⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,(R Z1366 u59 59),(R Z2324 u111 111),Z3603⟩,⟨Z659,Z1519,Z2664,Z3868⟩,⟨Z961,Z1867,Z2922,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z3004⟩,⟨⟨Z336,Z4071,Z336,Z336⟩,Z1217,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨Z556,Z1421,(R u112 Z2371 112),Z3704⟩,⟨Z739,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,Z1991,(R u123 Z3068 123)⟩,⟨⟨Z386,Z4101,Z386,Z386⟩,Z1248,(R u112 Z2250 112),Z3463⟩,⟨Z611,Z1447,Z2512,Z3792⟩,⟨(R u16 Z789 16),(R Z1768 u43 43),(R Z2802 u114 114),Z3921⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4029,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1140,(R u112 Z2046 112),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z437 65),(R Z4123 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),Z2276,Z3572⟩,⟨Z638,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2620 u59 59),Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2881,Z3940⟩⟩,⟨⟨⟨Z303,Z4049,Z303,Z303⟩,Z1182,Z2096,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u123 Z1376 123),Z2329,Z3615⟩,⟨Z666,(R u63 Z1557 63),Z2679,Z3876⟩,⟨Z966,Z1886,(R Z2938 u59 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1037,(R u98 Z1950 98),(R Z3015 u114 114)⟩,⟨⟨Z343,Z4076,Z343,Z343⟩,Z1224,(R u98 Z2161 98),Z3318⟩,⟨Z561,Z1427,(R u63 Z2396 63),Z3738⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 (R u1 Z1663 1) 34),Z2755,Z3906⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R Z400 u80 80),Z4109,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1262,(R u112 Z2255 112),Z3489⟩,⟨Z615,Z1455,(R (R Z2538 u97 97) u114 114),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R u63 Z2811 63),Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1150,Z2053,(R u63 Z3138 63)⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),Z2299,Z3578⟩,⟨Z648,Z1503,(R Z2643 u119 119),Z3849⟩,⟨Z922,(R u98 Z1837 98),Z2901,Z3944⟩⟩,⟨⟨⟨Z309,(R Z4054 u43 43),Z309,Z309⟩,Z1187,(R Z2112 u97 97),(R u63 Z3235 63)⟩,⟨⟨Z529,Z4165,Z529,Z529⟩,Z1394,Z2339,Z3620⟩,⟨Z704,(R u63 Z1566 63),Z2700,Z3881⟩,⟨(R u18 Z972 18),Z1894,Z2965,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3987,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1971,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z347,(R Z4081 u43 43),Z347,Z347⟩,Z1228,(R u123 Z2206 123),Z3328⟩,⟨(R u16 Z571 16),Z1433,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3765⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2768,Z3913⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,(R u82 Z1103 82),Z2014,(R u123 Z3100 123)⟩,⟨⟨(R Z405 u80 80),Z4113,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1274,(R u112 Z2261 112),Z3517⟩,⟨Z621,Z1469,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R u63 Z2820 63),Z3930⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,Z1155,(R u112 Z2057 112),Z3197⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,Z2309,Z3591⟩,⟨Z654,Z1508,Z2654,Z3861⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨Z317,Z4061,Z317,Z317⟩,Z1192,(R u34 Z2119 34),(R u63 Z3240 63)⟩,⟨Z543,Z1400,(R u112 Z2359 112),Z3641⟩,⟨(R Z719 u80 80),(R u63 Z1572 63),Z2722,Z3885⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z2975,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3975,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2992⟩,⟨⟨Z333,Z4067,Z333,Z333⟩,Z1213,(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨Z550,Z1412,(R u112 Z2368 112),Z3683⟩,⟨(R u16 Z725 16),Z1628,(R (R Z2747 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u43 43),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z1984,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z352,Z4095,Z352,Z352⟩,Z1239,Z2223,Z3339⟩,⟨Z600,Z1443,Z2488,Z3787⟩,⟨(R u16 Z783 16),Z1746,Z2793,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u112 Z2042 112),(R u63 Z3125 63)⟩,⟨⟨(R u1 Z424 1),(R Z4120 u43 43),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,(R u112 Z2268 112),Z3542⟩,⟨Z632,(R (R Z1494 u94 94) u95 95),(R Z2615 u59 59),Z3832⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),Z2859,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4046,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R Z2086 u43 43),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R Z1367 u59 59),(R (R Z2325 u111 111) u125 125),Z3604⟩,⟨Z660,Z1520,Z2665,Z3873⟩,⟨Z962,Z1868,(R Z2933 u59 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3979,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R u98 Z1944 98),Z3010⟩,⟨⟨Z340,Z4073,Z340,Z340⟩,Z1218,(R u98 Z2157 98),(R u63 Z3271 63)⟩,⟨Z557,Z1423,Z2374,Z3706⟩,⟨Z742,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z2751 u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,Z1997,Z3071⟩,⟨⟨Z389,(R Z4103 u43 43),Z389,Z389⟩,Z1251,Z2252,Z3465⟩,⟨(R Z612 u80 80),Z1452,Z2513,Z3793⟩,⟨(R u16 Z791 16),(R Z1770 u43 43),(R Z2804 u114 114),Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2047,(R u63 Z3135 63)⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),Z2277,Z3574⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z3839⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2883,Z3941⟩⟩,⟨⟨⟨Z306,Z4050,Z306,Z306⟩,Z1184,Z2097,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,(R u123 Z1377 123),Z2335,Z3616⟩,⟨Z669,(R u63 Z1560 63),(R Z2695 u114 114),Z3877⟩,⟨Z967,Z1887,Z2946,Z3960⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z1038,Z1958,(R Z3016 u114 114)⟩,⟨⟨Z344,Z4077,Z344,Z344⟩,Z1225,Z2166,Z3319⟩,⟨Z562,Z1428,(R u63 Z2398 63),Z3739⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2756,(R Z3907 u43 43)⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨⟨(R Z401 u80 80),Z4110,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1267,(R u112 Z2256 112),Z3495⟩,⟨(R Z616 u80 80),Z1456,(R (R Z2539 u97 97) u114 114),Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,(R u63 Z2814 63),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1151,(R u112 Z2054 112),(R u63 Z3139 63)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),Z2300,Z3579⟩,⟨Z650,Z1504,Z2647,Z3858⟩,⟨Z924,(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,Z1189,(R Z2114 u97 97),(R u63 Z3236 63)⟩,⟨⟨(R Z534 u43 43),Z4166,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1395,(R u112 Z2356 112),Z3632⟩,⟨Z706,(R u63 Z1568 63),Z2707,Z3882⟩,⟨(R u18 Z981 18),Z1898,Z2966,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3988,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,Z1976,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z348,Z4083,Z348,Z348⟩,Z1231,(R u123 Z2210 123),Z3331⟩,⟨(R u16 Z572 16),Z1437,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3773⟩,⟨(R u16 Z778 16),(R u98 Z1735 98),Z2781,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2021,(R u123 Z3101 123)⟩,⟨⟨Z406,(R Z4114 u43 43),Z406,Z406⟩,Z1280,(R u112 Z2262 112),Z3536⟩,⟨Z622,Z1470,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u97 97),(R u63 Z2821 63),Z3932⟩⟩,⟨⟨⟨Z275,(R Z4039 u43 43),Z275,Z275⟩,Z1156,Z2060,Z3198⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,Z1355,Z2311,Z3593⟩,⟨Z656,Z1509,Z2655,Z3862⟩,⟨Z936,Z1852,(R Z2911 u128 128),(R Z3950 u43 43)⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,Z1200,(R u34 Z2122 34),(R u63 Z3244 63)⟩,⟨Z544,Z1401,Z2361,Z3644⟩,⟨(R (R Z720 u80 80) u94 94),(R u63 Z1573 63),Z2724,Z3886⟩,⟨(R u82 Z998 82),Z1905,Z2977,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3976,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2997⟩,⟨⟨Z334,(R Z4068 u43 43),Z334,Z334⟩,Z1215,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨Z551,Z1413,(R u112 Z2369 112),Z3684⟩,⟨(R u16 Z729 16),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z2748 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z1985,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,Z1242,Z2239,Z3341⟩,⟨Z601,Z1444,Z2499,Z3789⟩,⟨(R u16 Z785 16),Z1752,Z2794,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,Z2043,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z426 1),(R Z4121 u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2269,Z3543⟩,⟨Z634,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2616 u59 59),Z3833⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2871,Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4047,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2091,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z663,Z1521,Z2670,Z3874⟩,⟨Z963,Z1880,(R Z2934 u59 59),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3980,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,(R u98 Z1948 98),(R Z3012 u114 114)⟩,⟨⟨Z341,Z4074,Z341,Z341⟩,Z1222,(R u98 Z2158 98),(R u63 Z3273 63)⟩,⟨Z559,Z1425,Z2375,Z3733⟩,⟨Z750,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1074,(R (R Z2005 u111 111) u119 119),Z3086⟩,⟨⟨Z395,Z4104,Z395,Z395⟩,Z1254,Z2253,Z3467⟩,⟨(R Z613 u80 80),Z1453,Z2525,Z3800⟩,⟨(R u16 Z794 16),Z1777,(R Z2805 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1142,(R u112 Z2051 112),(R u63 Z3136 63)⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),Z2280,Z3575⟩,⟨Z646,Z1501,Z2636,Z3840⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1829 98),Z2884,Z3942⟩⟩,⟨⟨⟨Z307,Z4051,Z307,Z307⟩,Z1185,Z2102,(R u63 Z3232 63)⟩,⟨⟨Z518,Z4163,Z518,Z518⟩,(R u123 Z1387 123),Z2336,Z3617⟩,⟨Z670,(R u63 Z1562 63),(R Z2697 u114 114),Z3879⟩,⟨Z970,Z1892,(R u123 Z2953 123),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,Z1965,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z345,Z4078,Z345,Z345⟩,Z1226,(R u123 Z2199 123),Z3325⟩,⟨Z564,Z1430,(R u63 Z2402 63),Z3756⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2762,Z3908⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨⟨(R Z403 u80 80),Z4111,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1268,Z2257,Z3496⟩,⟨(R Z617 u80 80),Z1464,(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R u63 Z2815 63),Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1153,(R u112 Z2055 112),(R u63 Z3140 63)⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),Z2302,Z3582⟩,⟨Z652,Z1506,Z2652,Z3859⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨Z314,Z4059,Z314,Z314⟩,Z1190,(R Z2115 u97 97),(R u63 Z3238 63)⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,Z1398,(R u112 Z2357 112),Z3633⟩,⟨Z715,(R u63 Z1569 63),Z2713,Z3883⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),Z2968,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,Z1979,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z349,Z4087,Z349,Z349⟩,Z1234,(R u123 Z2212 123),Z3333⟩,⟨Z594,Z1438,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3774⟩,⟨(R u16 Z779 16),(R u98 Z1736 98),Z2782,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R u112 Z2039 112),(R u123 Z3105 123)⟩,⟨⟨(R u1 Z417 1),(R Z4116 u43 43),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,Z2265,Z3538⟩,⟨Z624,Z1471,Z2594,Z3828⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),(R u63 Z2823 63),Z3934⟩⟩,⟨⟨⟨Z277,Z4040,Z277,Z277⟩,Z1158,Z2064,Z3199⟩,⟨⟨Z488,Z4155,Z488,Z488⟩,(R Z1363 u59 59),Z2320,Z3594⟩,⟨Z657,Z1510,Z2656,Z3864⟩,⟨Z940,Z1854,Z2912,Z3951⟩⟩,⟨⟨⟨Z320,Z4063,Z320,Z320⟩,Z1202,(R u34 Z2125 34),(R u63 Z3245 63)⟩,⟨Z545,Z1403,Z2363,Z3651⟩,⟨(R (R Z721 u80 80) u94 94),Z1606,Z2726,Z3895⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2978,(R Z3970 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u98 Z1942 98),Z2998⟩,⟨⟨Z335,Z4069,Z335,Z335⟩,Z1216,(R u98 Z2152 98),(R u63 Z3268 63)⟩,⟨Z555,Z1415,(R u112 Z2370 112),Z3686⟩,⟨Z735,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2749 u119 119),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,Z1988,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z382,Z4099,Z382,Z382⟩,Z1247,Z2243,Z3428⟩,⟨Z607,Z1445,Z2511,Z3791⟩,⟨(R u16 Z788 16),Z1765,Z2799,Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1136,(R u112 Z2045 112),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z434 65),(R Z4122 u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2273,Z3560⟩,⟨Z637,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2619 u59 59),Z3835⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2880,Z3939⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u123 Z1371 123),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z664,Z1526,Z2678,Z3875⟩,⟨Z965,Z1881,(R Z2935 u59 59),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,(R u98 Z1949 98),(R Z3013 u114 114)⟩,⟨⟨Z342,Z4075,Z342,Z342⟩,Z1223,(R u98 Z2160 98),Z3317⟩,⟨Z560,Z1426,Z2380,Z3735⟩,⟨Z761,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2753,Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R Z2006 u111 111),Z3091⟩,⟨⟨Z398,Z4108,Z398,Z398⟩,Z1256,(R u112 Z2254 112),Z3488⟩,⟨(R Z614 u80 80),Z1454,(R (R Z2537 u97 97) u114 114),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u63 Z2808 63),Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1145,(R u112 Z2052 112),(R u63 Z3137 63)⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2289,Z3577⟩,⟨Z647,Z1502,(R u123 Z2640 123),Z3841⟩,⟨Z917,(R u98 Z1836 98),Z2898,Z3943⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,Z1186,Z2103,(R u63 Z3234 63)⟩,⟨⟨Z524,Z4164,Z524,Z524⟩,(R Z1388 u95 95),Z2338,Z3619⟩,⟨Z671,(R u63 Z1563 63),(R Z2699 u114 114),Z3880⟩,⟨(R u18 Z971 18),Z1893,(R Z2963 u125 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1044,Z1969,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,Z1227,(R u123 Z2204 123),Z3327⟩,⟨Z565,Z1432,(R u112 Z2472 112),Z3763⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2767,Z3912⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R u18 Z1087 18),Z2011,(R Z3096 u59 59)⟩,⟨⟨(R Z404 u80 80),Z4112,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1273,Z2258,Z3498⟩,⟨Z618,Z1465,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R u63 Z2817 63),(R Z3929 u43 43)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1154,Z2056,Z3177⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2307,Z3589⟩,⟨Z653,Z1507,Z2653,Z3860⟩,⟨Z934,(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,Z1191,Z2117,(R u63 Z3239 63)⟩,⟨Z542,Z1399,(R u112 Z2358 112),Z3639⟩,⟨(R (R Z718 u80 80) u94 94),(R u63 Z1571 63),Z2721,Z3884⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),Z2969,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,Z1982,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z350,Z4091,Z350,Z350⟩,Z1235,(R u123 Z2216 123),Z3335⟩,⟨Z595,Z1439,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3784⟩,⟨(R u16 Z780 16),(R u98 Z1739 98),Z2787,Z3916⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4022,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),Z2040,Z3113⟩,⟨⟨(R u1 Z421 1),(R Z4118 u43 43),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,(R u112 Z2266 112),Z3539⟩,⟨Z628,Z1473,Z2597,Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u63 Z2824 63),Z3935⟩⟩,⟨⟨⟨Z281,Z4044,Z281,Z281⟩,Z1161,Z2070,Z3200⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R Z1364 u59 59),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z658,Z1516,Z2657,Z3866⟩,⟨Z960,Z1866,Z2917,Z3953⟩⟩,⟨⟨⟨Z328,Z4064,Z328,Z328⟩,Z1210,(R u34 Z2131 34),(R u63 Z3246 63)⟩,⟨Z547,Z1404,Z2365,Z3680⟩,⟨(R (R Z723 u80 80) u94 94),Z1617,Z2732,Z3896⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2990,Z3971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
