import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 1008894837821472912) (lf 1646729) (lf 132507057873069)) (node (node (lf 43433863536647) (lf 1785946) (lf 43433863536647) (lf 43433863536647)) (lf 1417261) (lf 53331750412305) (lf 1135043461982863540)) (node (lf 99516339658901) (lf 133602945179827) (lf 16711753881) (lf 3522847)) (node (lf 120407194820747) (lf 12685107379) (lf 57731273252903) (lf 3424599))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 129207314784459) (lf 62129454063665)) (node (node (lf 113811198697607) (lf 138553095848026) (lf 113811198697607) (lf 113811198697607)) (lf 15906218125) (lf 132505178595473) (lf 68727329366077)) (node (lf 3691241495) (lf 7852204085) (lf 14698496154) (lf 3457325)) (node (lf 103914386186389) (lf 103916399665309) (lf 62129454243913) (lf 3162467))) (node (node (node (lf 2885804043) (lf 136349911810076) (lf 2885804043) (lf 2885804043)) (lf 3825541159) (lf 7315628109) (lf 63228563054643)) (node (lf 79724190736521) (lf 11745452199) (lf 63227623530515) (lf 8658067577)) (node (lf 10330428900450345598996) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 88521357615255) (lf 696393) (lf 132506789159081) (lf 3506539))) (node (node (node (lf 112709673787531) (lf 1490998) (lf 112709673787531) (lf 112709673787531)) (lf 58827026571307) (lf 114912858300615) (lf 68727329415253)) (node (lf 3422724115) (lf 132503030833297) (lf 1745107) (lf 3449251)) (node (lf 32437673615371) (lf 136901614297269) (lf 106390194929471084095471648) (lf 3260741)) (node (lf 53328528777233) (lf 113812943986823) (lf 129758144315562) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 160532187676712) (lf 58829174317131) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 1966192) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 62127843418129) (lf 2039929)) (node (lf 17044108140563) (lf 133602945163411) (lf 1794139) (lf 3277089)) (node (lf 6862900449933387776138) (lf 103916399648923) (lf 1612345298024710182) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 113259898847256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 120410416439435) (lf 13577380161131920359472)) (node (node (lf 7600842271574581174410) (lf 138553498501216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189316623) (lf 132506252353737) (lf 14020102025498824900668)) (node (lf 87421443301511) (lf 12148170901) (lf 68725987057755) (lf 3457327)) (node (lf 846764701413228684) (lf 139100905971869) (lf 66528037642313) (lf 3424615))) (node (node (node (lf 5033517067) (lf 1294366) (lf 5033517067) (lf 5033517067)) (lf 7046897705) (lf 15906513101) (lf 1666395090623021106)) (node (lf 97316510998665) (lf 1450033) (lf 12470512453668838203410) (lf 8658034785)) (node (lf 1269787) (lf 12282388647) (lf 6510338079) (lf 3359035)) (node (lf 10671579287) (lf 1745101) (lf 1925227) (lf 3342701))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827026554891) (lf 114363102478534) (lf 13724918087124272185396)) (node (lf 5570256915) (lf 1466419) (lf 1745045) (lf 3383707)) (node (lf 50031738707979) (lf 136901614280857) (lf 1859683) (lf 3162443)) (node (lf 88521357631641) (lf 126457260597382) (lf 62129722712141) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 1179664) (lf 2617368583) (lf 2617368583)) (lf 12081004712) (lf 58829174300683) (lf 1080994218401956012)) (node (node (lf 113809185431687) (lf 126457662455886) (lf 113809185431687) (lf 113809185431687)) (lf 11879686315) (lf 123709085573325) (lf 1693423836756607032)) (node (lf 2080579607) (lf 1089971177462849682) (lf 12765570287955625001034) (lf 3227941)) (node (lf 1286173) (lf 846779546229620890) (lf 127008828350631) (lf 3539291))) (node (node (node (lf 92918464454791) (lf 1277980) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 1053955576194228362) (lf 132506990739664)) (node (node (lf 44531361898509) (lf 138554706460786) (lf 44531361898509) (lf 44531361898509)) (lf 1360113478899384334) (lf 8855446076609906966728) (lf 16980541676)) (node (lf 711652314142883974) (lf 16443220149) (lf 68725718605901) (lf 3162419)) (node (lf 18144022454295) (lf 1532087) (lf 13282196226605859799080) (lf 3178857))) (node (node (node (lf 11476787339) (lf 126454441230366) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 44535523139655) (lf 134156727894194)) (node (lf 114910844690577) (lf 62125695688721) (lf 133605361344659) (lf 3195139)) (node (lf 50029859676187) (lf 1515577) (lf 778319) (lf 3522875)) (node (lf 1318945) (lf 56630151028807) (lf 1630362445917274154) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 138550679928886) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 113813011087502) (lf 136905641320661)) (node (lf 10403111059) (lf 63225475784723) (lf 188022797156374) (lf 3522833)) (node (lf 102814874558611) (lf 33539064487979) (lf 194621209395299) (lf 3440975)) (node (lf 123705863954585) (lf 7047094345) (lf 68727060930637) (lf 3219847)))) (node (node (node (node (lf 79187223900077411688054791) (lf 126453501706256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628540153895) (lf 12175328519691929477130) (lf 70926084186217)) (node (node (lf 113810124955787) (lf 123159932829786) (lf 113810124955787) (lf 113810124955787)) (lf 11879686285) (lf 132505178595529) (lf 16712016057)) (node (lf 2080563219) (lf 4094074931) (lf 120410684874907) (lf 3162407)) (node (lf 51131384569883) (lf 33539064438813) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 1035927981128999046) (lf 6241755211) (lf 1085497268139327664)) (node (lf 44533509529617) (lf 97318524510351) (lf 1728595) (lf 139104597409980)) (node (lf 819742003734659206) (lf 31339772796951) (lf 68725987057741) (lf 3408183)) (node (lf 10551960966121102983190) (lf 1499295) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 13624500363) (lf 138549069316126) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 12322848423588720623686) (lf 2007157)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 6241820755) (lf 3293443)) (node (lf 50029725442059) (lf 66524279136281) (lf 53332555735073) (lf 3547567)) (node (lf 18144022437905) (lf 56630151012359) (lf 129207851638955) (lf 3473779))) (node (node (node (lf 43432789794827) (lf 123157785346106) (lf 43432789794827) (lf 43432789794827)) (lf 837765199746654346) (lf 53331750412361) (lf 134706483601589)) (node (lf 14161436819) (lf 63225878437907) (lf 16711852185) (lf 3408159)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 16242262243) (lf 3162451)) (node (lf 123705863938193) (lf 13490512009) (lf 13429788191944845393964) (lf 3359103))))) (node (node (node (node (node (lf 141838208024582) (lf 3506559) (lf 141838208024582) (lf 141838208024582)) (lf 1008894837687255184) (lf 15638012041) (lf 139104127639757)) (node (node (lf 43433863667727) (lf 1835104) (lf 43433863667727) (lf 43433863667727)) (lf 3288703019) (lf 62127843434513) (lf 1117027414004367540)) (node (lf 117108525703317) (lf 133603213615283) (lf 136354475966664) (lf 3178785)) (node (lf 120409073901723) (lf 12685107371) (lf 1612345848116297798) (lf 3473751))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (lf 10847144907794660253702) (lf 120410282221707) (lf 13577380161132188991568)) (node (node (lf 113811198828687) (lf 128657893703776) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488486540) (lf 132506252353741) (lf 68727329235005)) (node (lf 3691175943) (lf 7852236853) (lf 120410617757850) (lf 3359023)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 62129454243881) (lf 3228003))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 7046766631) (lf 14027432139) (lf 1666395641519816786)) (node (lf 114908697059469) (lf 96218744414351) (lf 7718264915) (lf 8658067569)) (node (lf 10330428900450345598984) (lf 1396146674501730326) (lf 6510338139) (lf 3211577)) (node (lf 88521357615247) (lf 178126521466952) (lf 1080992019110232232) (lf 3539307))) (node (node (node (lf 95118293082253) (lf 113261912113206) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 114912858300559) (lf 68727329415221)) (node (lf 3422740499) (lf 132503030800529) (lf 16443416787) (lf 3482023)) (node (lf 50029859659787) (lf 101717107875993) (lf 12987084341976450596896) (lf 3293509)) (node (lf 53328528744465) (lf 127007486173319) (lf 129207784521898) (lf 3309941)))) (node (node (node (node (lf 9799024774) (lf 86871082516496) (lf 9799024774) (lf 9799024774)) (lf 1417385) (lf 58829979623499) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 1982578) (lf 113809185431691) (lf 113809185431691)) (lf 7315267629) (lf 62128917192777) (lf 66528306077753)) (node (lf 1677910035) (lf 133603213598867) (lf 51133398278219) (lf 3293473)) (node (lf 8043618172539944263826) (lf 12550824107) (lf 128108608643271) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 86871887822876) (lf 13745036271623) (lf 13745036271623)) (lf 127005875314855) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 7600842271574581174406) (lf 131956831289446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 25841409253391) (lf 123709085524113) (lf 14020102025498824769596)) (node (lf 100615582834823) (lf 16443154611) (lf 53332555816989) (lf 3506479)) (node (lf 846763051944411276) (lf 139100905906333) (lf 66528037642281) (lf 3457383))) (node (node (node (lf 10403029131) (lf 113260301500446) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 15906480269) (lf 134706483716307)) (node (lf 114908697043081) (lf 26941189365777) (lf 133605361361107) (lf 8657969249)) (node (lf 17044376608787) (lf 12282388631) (lf 778331) (lf 3391803)) (node (lf 10671579279) (lf 14228750536) (lf 59930564976683) (lf 3285391))) (node (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831861259) (lf 936862535504150670) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 32439284441139) (lf 5570617367) (lf 3522823)) (node (lf 85231410240267290920763402) (lf 136901614182553) (lf 63229100089443) (lf 3342667)) (node (lf 88521357631633) (lf 1646665) (lf 62129722712109) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 113259361976336) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 58829979607051) (lf 1135037413930401964)) (node (node (lf 113810124972175) (lf 128656685744206) (lf 113810124972175) (lf 113810124972175)) (lf 12684992683) (lf 132505178595533) (lf 1693423836756508728)) (node (lf 1677910023) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3260709)) (node (lf 33537319477275) (lf 1548349) (lf 127558852821190) (lf 3244381))) (node (node (node (lf 92919001325703) (lf 113260167282716) (lf 92919001325703) (lf 92919001325703)) (lf 819750800968704134) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 26940249612303) (lf 138555109113976) (lf 26940249612303) (lf 26940249612303)) (lf 1360112928808026126) (lf 8265082710607389065360) (lf 139104597409980)) (node (lf 819742003801809042) (lf 16443154581) (lf 68725718605853) (lf 3277107)) (node (lf 18144022454287) (lf 1532079) (lf 136905372803303) (lf 3211625))) (node (node (node (lf 13624270987) (lf 128653464518686) (lf 13624270987) (lf 13624270987)) (lf 12416589993) (lf 44535523139599) (lf 134156727763122)) (node (lf 6493974569610265067656) (lf 11215841098488869093392) (lf 119860996235410) (lf 3227907)) (node (lf 32437539397651) (lf 31339772813337) (lf 778271) (lf 3244349)) (node (lf 18144022470681) (lf 6912811079) (lf 1630361895557480490) (lf 3539313))) (node (node (node (lf 43432789811215) (lf 1523770) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 1712209) (lf 136905641320629)) (node (lf 14161207443) (lf 32439284424723) (lf 1540282755110715414) (lf 3522841)) (node (lf 120407060603027) (lf 33539064487963) (lf 133606435250403) (lf 3457359)) (node (lf 123705863954577) (lf 14027399367) (lf 68727060930605) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 128652524994576) (lf 11208302727) (lf 11208302727)) (lf 30239724199943) (lf 120410416455883) (lf 62129722695761)) (node (node (lf 113811198697611) (lf 126458467762266) (lf 113811198697611) (lf 113811198697611)) (lf 15906250925) (lf 114912858284177) (lf 136905574121656)) (node (lf 3691175955) (lf 3557187605) (lf 14698561738) (lf 3211559)) (node (lf 51131384602653) (lf 68723570860077) (lf 127008761233574) (lf 3440993))) (node (node (node (lf 900812294652559497) (lf 128653330300956) (lf 900812294652559497) (lf 900812294652559497)) (lf 1035927981531652230) (lf 7315497035) (lf 1990771)) (node (lf 82208726765350394861289480) (lf 11879702695) (lf 6107603027) (lf 139104597409980)) (node (lf 1253401) (lf 31339772698647) (lf 68725987057693) (lf 3424567)) (node (lf 10551960966121102983182) (lf 1433759) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 7453250302387237781643) (lf 100067235512366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 68727597867123)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 7852433491) (lf 3326211)) (node (lf 50031738724379) (lf 11511025036863824265240) (lf 12987084341976450695248) (lf 3178821)) (node (lf 53328528793625) (lf 6912794631) (lf 129758144512202) (lf 3506547))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 1053944579064430763) (lf 62127843434569) (lf 139104933028053)) (node (lf 7748434236364146507923) (lf 11289668611578937106450) (lf 16711950537) (lf 3440927)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 1892455) (lf 3391829)) (node (lf 123705863905425) (lf 1712329) (lf 13429788193594314162220) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (lf 368681) (lf 1663051) (lf 139104127639725)) (node (node (lf 81605370651179753903570950) (lf 1884262) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4094009387) (lf 62128917192781) (lf 1135041812513849524)) (node (lf 954862087250813074) (lf 133602810945683) (lf 123159531028632) (lf 3211553)) (node (lf 120409073868947) (lf 12685107355) (lf 1612345848116297766) (lf 3490135))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 10847144912192706764806) (lf 129206375243915) (lf 13577380161132188991536)) (node (node (lf 6420178585566483398790) (lf 133055940280416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1433647) (lf 123709085556881) (lf 68726792364093)) (node (lf 87421443301523) (lf 12416622771) (lf 53332555817045) (lf 3408175)) (node (lf 720662262378037388) (lf 139100906021037) (lf 66527500755017) (lf 3309923))) (node (node (node (lf 2885902347) (lf 100066161770526) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 15906480331) (lf 1666395641519816754)) (node (lf 114908697059465) (lf 11745419407) (lf 6107586579) (lf 8658067553)) (node (lf 10805780617) (lf 1396146124410372118) (lf 794719) (lf 3277113)) (node (lf 10805829787) (lf 1679561) (lf 1117020816129196200) (lf 3178861))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488267) (lf 114912858267791) (lf 68727597867093)) (node (lf 5570224147) (lf 797232803100295312) (lf 14295916693) (lf 3514795)) (node (lf 50031738740763) (lf 136901614297257) (lf 15101206689) (lf 3342661)) (node (lf 10625473221738958618640) (lf 126457663258823) (lf 1941613) (lf 3342709)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 2031736) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 62127843385361) (lf 1693423836756607080)) (node (lf 17044108140551) (lf 837769598330101906) (lf 51133398278171) (lf 3178789)) (node (lf 8043618172539944263818) (lf 12550824091) (lf 128108608643239) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 129207314768011) (lf 132507057660081)) (node (node (lf 7600842271574514024582) (lf 138553901154406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899417126) (lf 132505178546321) (lf 14020102025498287898684)) (node (lf 100615985488019) (lf 12685090997) (lf 68725718605909) (lf 3522863)) (node (lf 846764701413179532) (lf 851282596235411612) (lf 13282160193960348811304) (lf 3506535))) (node (node (node (lf 13624254603) (lf 119857371365406) (lf 13624254603) (lf 13624254603)) (lf 12416524455) (lf 1062963875027697804) (lf 134706483716275)) (node (lf 97317584773261) (lf 62125695688749) (lf 120410819158163) (lf 3162371)) (node (lf 17044376608779) (lf 12282290327) (lf 6376087631) (lf 3473723)) (node (lf 10671546511) (lf 1630279) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 10994520702001000833034) (lf 114363102478478) (lf 13724936103172250435636)) (node (lf 10403094675) (lf 63225610018867) (lf 188022797254726) (lf 3244301)) (node (lf 87421711769747) (lf 833265998702641304) (lf 194620672491619) (lf 3359055)) (node (lf 123705863954589) (lf 5436416071) (lf 68726792478797) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 12175256455500821782538) (lf 1135039063399170220)) (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 15906218155) (lf 114912858316945) (lf 16712114409)) (node (lf 3691192343) (lf 1482805) (lf 12765570287955624935450) (lf 3309861)) (node (lf 51129505521691) (lf 33539064504349) (lf 127558852821158) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 119857237147676) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531660455) (lf 1679437) (lf 132506990543024)) (node (lf 44532435656719) (lf 97318524510375) (lf 8855378520966094717072) (lf 16980541628)) (node (lf 819738705199775878) (lf 1499191) (lf 68725987057749) (lf 3309875)) (node (lf 18144022421519) (lf 1532063) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 11476885643) (lf 131951999451166) (lf 11476885643) (lf 11476885643)) (lf 11879653513) (lf 44535523106831) (lf 1099011914909499570)) (node (lf 7674566190327676371080) (lf 11216124826914660876304) (lf 133055135768722) (lf 3260675)) (node (lf 50029725442067) (lf 66524279136309) (lf 6375989279) (lf 3309885)) (node (lf 18144022470673) (lf 6912860231) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 129204227498123) (lf 53331750412365) (lf 139104664576213)) (node (lf 12013756563) (lf 63225878470707) (lf 16711950549) (lf 3244315)) (node (lf 102814874558603) (lf 33539064422427) (lf 15705358563) (lf 3490127)) (node (lf 88521223381137) (lf 1646791) (lf 68726792233005) (lf 3391869)))) (node (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 129206509478091) (lf 62129722695729)) (node (node (lf 96217938911367) (lf 128657491050586) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 132506252353743) (lf 2072701)) (node (lf 30238650327047) (lf 7852171315) (lf 120410617757850) (lf 3326247)) (node (lf 88521223397517) (lf 68723570860061) (lf 1908841) (lf 3490145))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 6241787981) (lf 64329148555315)) (node (lf 82209907356971112272592904) (lf 97318524477583) (lf 7718215763) (lf 1056863)) (node (lf 31337759285257) (lf 30239992635415) (lf 68725718556701) (lf 3473719)) (node (lf 10551960966121102950414) (lf 102266796621982) (lf 136905372803273) (lf 3441003))) (node (node (node (lf 9887797121271134789642) (lf 1425454) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1400875) (lf 12322848423588720590862) (lf 66528306159701)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 7852499029) (lf 3350935)) (node (lf 32437673615379) (lf 11511308765289616048152) (lf 12986944728738600452128) (lf 3195205)) (node (lf 53328528793617) (lf 12027736546106405347334) (lf 129758144512170) (lf 3539315))) (node (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 1053937981860438154) (lf 44535523123217) (lf 139104933028021)) (node (lf 15944596496403) (lf 11289920813158069854226) (lf 15101141145) (lf 3473695)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 57731273482311) (lf 3359063)) (node (lf 725166411895472272) (lf 15638077641) (lf 139104396091627) (lf 3408255))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 434217) (lf 50033081294923) (lf 130307900154029)) (node (node (lf 87420906365067) (lf 1917034) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 53331750395921) (lf 1135043461982617780)) (node (lf 1237015) (lf 133603213631667) (lf 136353670561944) (lf 3244321)) (node (lf 120409073868939) (lf 103916399648939) (lf 1612345848116068390) (lf 3539287))) (node (node (node (lf 13356032135) (lf 1245208) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 129207314800843) (lf 13577380161132188794928)) (node (node (lf 7600842263877932630150) (lf 136354475212896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349391) (lf 132505178579089) (lf 14020102025498824900700)) (node (lf 100615582834835) (lf 12685058227) (lf 53332555817037) (lf 3440943)) (node (lf 846764701413228692) (lf 139100906021021) (lf 66527500754985) (lf 3342691))) (node (node (node (lf 5033385995) (lf 102265185058846) (lf 5033385995) (lf 5033385995)) (lf 7046832169) (lf 13758980237) (lf 1666395641519685682)) (node (lf 97317584773263) (lf 792729753094504590) (lf 7718199315) (lf 8658034801)) (node (lf 6789122479188201341064) (lf 12416639155) (lf 6510338127) (lf 3309881)) (node (lf 10805829775) (lf 1745097) (lf 1117024664621220008) (lf 3244397))) (node (node (node (lf 774704907479523466) (lf 123157516910646) (lf 774704907479523466) (lf 774704907479523466)) (lf 58827831894059) (lf 113813078204559) (lf 68727597867061)) (node (lf 3422773267) (lf 1080961229026328744) (lf 2007253) (lf 3547567)) (node (lf 50031738707987) (lf 136901614297241) (lf 15101198496) (lf 3162439)) (node (lf 10625756950164750401552) (lf 113263121064070) (lf 68727060930667) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 50033081278475) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 2064508) (lf 96216999387271) (lf 96216999387271)) (lf 90673421238059478307651596) (lf 62128917192721) (lf 13872528070710125199416)) (node (lf 30238650343447) (lf 1089973376620331187) (lf 51133398212635) (lf 3195173)) (node (lf 8043618172539877081226) (lf 12550758555) (lf 128108608413863) (lf 3490139))) (node (node (node (lf 84122371432583) (lf 102265050841116) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 981897982156300426) (lf 132506789224625)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 1360113478899417102) (lf 132506252353681) (lf 139104664527037)) (node (lf 100615985488007) (lf 16443187381) (lf 51133398294557) (lf 3244337)) (node (lf 1302559) (lf 1135011022429913260) (lf 13282196222757367775272) (lf 3539303))) (node (node (node (lf 10403045515) (lf 123155906297886) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 1695823) (lf 134156727894226)) (node (lf 114910844559501) (lf 62125695688745) (lf 133604958691475) (lf 3187075)) (node (lf 32437673631771) (lf 828762948696850582) (lf 6376087583) (lf 3506491)) (node (lf 720663361889681550) (lf 5302198343) (lf 1630362445917470762) (lf 3457393))) (node (node (node (lf 25839664226311) (lf 136351656640566) (lf 25839664226311) (lf 25839664226311)) (lf 10994736881380184383498) (lf 114363102445710) (lf 139104933028083)) (node (lf 14161191059) (lf 63225878454323) (lf 188022797254678) (lf 3211535)) (node (lf 120407194837147) (lf 1531963) (lf 194621209362531) (lf 3408207)) (node (lf 88521357598865) (lf 7047028807) (lf 68726792478765) (lf 3187075)))) (node (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 56628003282983) (lf 12175328513094859710474) (lf 1974385)) (node (node (lf 96217938911371) (lf 138552290541646) (lf 96217938911371) (lf 96217938911371)) (lf 12685025453) (lf 123709085573321) (lf 16712114361)) (node (lf 30238650327059) (lf 3825639475) (lf 12765570287405265141786) (lf 3326245)) (node (lf 51129237069837) (lf 68723570860085) (lf 1044962122311188646) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 1035923583082487942) (lf 5436448843) (lf 132506722107568)) (node (lf 44533509398543) (lf 11879702699) (lf 8855446076609772716176) (lf 16980476092)) (node (lf 819742003801809030) (lf 31339772796967) (lf 53332555767837) (lf 3359031)) (node (lf 17044242358287) (lf 1499311) (lf 132506789404841) (lf 3342697))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 15637815465) (lf 43435743043599) (lf 133605831098546)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 1744981) (lf 3285391)) (node (lf 32437539397643) (lf 66524279136297) (lf 1843297) (lf 3350935)) (node (lf 53328528793629) (lf 5302181895) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 129204361715851) (lf 62127843434573) (lf 139104664576181)) (node (lf 14161240211) (lf 63225610002451) (lf 15101239449) (lf 3359007)) (node (lf 120407060603019) (lf 32439015923739) (lf 16242229475) (lf 3539279)) (node (lf 123705863938201) (lf 15638012103) (lf 13429734148749316948012) (lf 3416479)))) (node (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 56628003266567) (lf 113813212455051) (lf 70926084186193)) (node (node (lf 113810124955783) (lf 136354072559706) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 123709085573265) (lf 68727329366109)) (node (lf 2080563207) (lf 4094107701) (lf 14698561690) (lf 3309867)) (node (lf 103914654638235) (lf 11658900734476825231388) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 1812062219) (lf 133051376877596) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 7315529805) (lf 64329148424243)) (node (lf 82209907429036952849072140) (lf 11879702671) (lf 5704933395) (lf 25636634718)) (node (lf 10330320810210796666888) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3506487)) (node (lf 10551960965571011592206) (lf 630857) (lf 136905372803241) (lf 3457387))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 12322848423038629232654) (lf 66528306159669)) (node (lf 1204243) (lf 132503030849681) (lf 12544308438262509879316) (lf 3416479)) (node (lf 50029859659795) (lf 101717107974297) (lf 12987084341976450695200) (lf 3227973)) (node (lf 53328528777241) (lf 127007486189767) (lf 1062978719843958954) (lf 3178869))) (node (node (node (lf 43432789794823) (lf 1687630) (lf 43432789794823) (lf 43432789794823)) (lf 1053944578930204810) (lf 62128917192783) (lf 139104664330421)) (node (lf 86321931657363) (lf 11289920815357093109778) (lf 16711950489) (lf 3490079)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 57731273482279) (lf 3408215)) (node (lf 1008894837821505688) (lf 1908937) (lf 132507057873101) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d640882d110b9 0x22de23f854708b1 0x11b245cc3fb0795 0xfcc23648bb88e6) (w 0xf342c148bd88e2 0x230645a8628917f 0x1bda461c071055d 0x1fb439346f78ff6)) (q (w 0x231e0b281b8918b 0x254464c49508d9 0x1fae3f687ea9197 0x164a466c16510f1) (w 0x1fb43cd48cf8ae6 0x23462cf868c8f37 0x1afa469c6f70f31 0x235e37288d59006))) (q (q (w 0x236e0de88d98dfe 0x237637487f90d7d 0x1fec3f448df8fd2 0x1e643fd87f891c3) (w 0x23962b188e38d7e 0x1c523a4c7fb0e91 0xf0c10487630f2e 0x23a646f869091cf)) (q (w 0x1624475c6e30f55 0x23be46f88d091db 0x146a39bc8e10e6d 0x9442e348e1884e) (w 0x22e622188b891e3 0x1fec3e648f388de 0x1afc31487f911eb 0x126c1e547f98b3e)))) (q (q (q (w 0x1b9c38048f7892a 0x20140b281bb0e03 0x9742ee48f98d7e 0x1d7c3f387c691f7) (w 0xab22fcc3c30bf2 0x1b9c40248fd843a 0x1f4437e48ff8d7e 0xf3423749018e52)) (q (w 0x241624d846e9207 0x241e00584d10865 0x11c2484c1650375 0x167c46048f391e6) (w 0x242e13382ae9183 0x11ba486c30b0015 0x1fbc398490f893e 0x82417e870d0e63))) (q (q (w 0xcbe19786869223 0x1b0433383970d51 0xb3c2d586249227 0x245e48081ba922b) (w 0x18c248cc3250619 0x138445c491b8bfa 0x2476290851f0ace 0xf0c3c987e70ebd)) (q (w 0x8b42ca491f8a7e 0x217443088850b66 0x194a490c88d1112 0xe9c43949238cde) (w 0xd8c0a34925911e 0x1e763cf879c924f 0x1dd23b9c7d10ee5 0x1cae39587758f3e))))) (q (q (q (q (w 0x1582370c6e10e75 0x5dc005492991a6 0x1fec3c4492b82e6 0x24b6372874e8f13) (w 0x1e3a497c7f70e95 0x1b14447492d925a 0x1ffe3ff86be9263 0x13dc1e584910acd)) (q (w 0x23fc3a0493389fa 0x24d620d852091ff 0x220a49bc6e30e51 0x240c549398a8a) (w 0x12441e5418b831a 0x212a49dc87f031b 0x154c424493d8aa6 0x24f62a8893c927f))) (q (q (w 0x5f44a0c1810015 0x251639b83429287 0x146a39fc6e50e7d 0x1e024a3c5671172) (w 0x252e37d89498fda 0x1fec3be494d89e2 0x253e37086fa8efb 0x254631486e70fa5)) (q (w 0x1cfe37f873f0689 0x1afc39487d11001 0x1cb24a9c2b10e53 0x255e15889558dce) (w 0x25243b849598f0e 0x25763be879892b7 0x1bfa4afc7f70fe9 0x1fc438746e58dca)))) (q (q (q (w 0x1cca37fc2090e86 0x1b5e38982ff0dae 0x1c5a4b0c75b0785 0x148236ec2090dba) (w 0x26400547178852 0x24bc39c496390fe 0x194239cc34506f6 0x1fec3b649658cde)) (q (w 0x1fdc3c5476d8f32 0x22324b4c77f12cf 0x1b1c446496b8d82 0x25be251856692db) (w 0x11744b8c7730df9 0x220c364888c92e7 0x89c2db859892eb 0x25e6475878292ef))) (q (q (w 0xd0c15888c50e75 0x11a402980a48e77 0x25340de48c588de 0x25f63f6877092f7) (w 0x222a4bfc4290a35 0x260e44089818986 0x214a4c2c59f0b0d 0x24040de49878ad6)) (q (w 0x181c2ef49898562 0x18c22efc41d04e2 0x94431b498b8c1a 0xff42e2498d8496) (w 0x200a4c7c6350c66 0xffc31b48038f3e 0x110c25b499187f6 0x12de237847107f6)))))) (q (q (q (q (q (w 0x22624c9c6e30f9d 0x20de41b88a90a66 0x22a6149829f0bc1 0x11ba3fdc7fb0f71) (w 0x99c1be499587c6 0x12e42914997873a 0x1f5e3f687d69333 0x1ee24cdc4430865)) (q (w 0x112430947b991ea 0x267631b863311eb 0x1a4a4cfc25305c9 0x1ee42e849a18fd2) (w 0x11cc23747b98c4e 0x26963f786cc9347 0x269e10480030e1a 0x1f524d4c26104d2))) (q (q (w 0x99c15947d58fee 0x1b3c36680029357 0x1b3e1f983e88d9b 0x4b6097812d0015) (w 0x191a097c02508dd 0x1cdc34949ad8cb6 0x1b3c23647378686 0x1fdc39246cf88e2)) (q (w 0x26c60c1851e935f 0x1d424d9c4990795 0x196c35546e78dce 0x26d61ac86908ea3) (w 0x1fca4dbc21d0b11 0x1b8c39e47498e92 0x15402b85e28e7b 0x26ee21384709373)))) (q (q (q (w 0x26f602880530bc5 0x18a24d0c59f1341 0x17724dfc48f05a2 0x196435849c18bfa) (w 0x27161c986b49387 0x17f435849c78cb2 0x272e27386829393 0x273632185e51385)) (q (w 0x147a4e7c6590d69 0x1f443df49d1830a 0x1ac24eac74d13a7 0x1eaa4ebc6b70662) (w 0xbd41bd473d8e7a 0x276613385d08f57 0x99c2e889d506f9 0x27762f286b093b7))) (q (q (w 0x146a4efc7f70f75 0x138c26a49e18996 0x279624c846e93c7 0x279e09481250015) (w 0x1ada4f4c56b0ba5 0x1b9c1bc49eb8bca 0x27be2da863093db 0xabc4d7c9af0f75)) (q (w 0x1fbc3bc49f18ba6 0x16742c147798eb6 0x1da63f7876893e7 0x21724fac4270a45) (w 0xd0a4fbc93f0146 0x179c35649f98426 0x148407b894093f7 0x24fc01389418a36))))) (q (q (q (q (w 0x154443f842713fb 0x25024ffc54b1102 0x109c4ff8471013e 0x22042a8887f127e) (w 0x250449f49ff8a96 0x11c2500c54b1102 0x21fc49f8a01013e 0x27f44404a018aa2)) (q (w 0x22324feca010a96 0x1adc4474a0186b2 0x2232502c5e51407 0x1ac4442867b1182) (w 0x16742b4888f0b26 0x18a42e985e50bce 0x1b7c3e687bb0c4e 0xab439187250dd2))) (q (q (w 0x99c1e58889116a 0x11cc24b849f093a 0xeec237887310ba 0x84c35e8027076a) (w 0x27fc443893f1272 0x22044fe841b080a 0x1b7e2a8887f0a96 0x15e41e583df0b25)) (q (w 0x2c20d8907099a 0xf7c23746e98852 0x944374851e8e47 0xee41dd82330476) (w 0x27fc49f86df1286 0x22042a8887f13fa 0x22d44f846df8a96 0x99c2c988890ad2)))) (q (q (q (w 0x8cc4398251131a 0x119c1dc83b50476 0x27c04989f708c6 0x24fc36f806d0146) (w 0x27fc443855110fe 0x189a11dc9fd080a 0x1fb43d446df8bce 0x21fc24b893a8dd3)) (q (w 0x1eee027846c8e4b 0xe7441847ed8a42 0x28e051846c9183 0x241e43f809f12c5) (w 0x1adc44785e70f71 0x83445a8611075a 0x127401d88890416 0x11bc0148473092e))) (q (q (w 0x2174133823b0d7a 0x17123dcc873110e 0x24ee318863504ae 0x258e2b381c5127d) (w 0x24e24f8c4e70795 0xf2a4fbc46112c6 0x250c01484e70802 0x1ad44fb89fd927e)) (q (w 0x1b8c3a6837d0726 0x174421884330f7e 0x101411d85e5088a 0x27fe44380570292) (w 0x15c11d89fd0865 0x27f62a588808477 0x21fc20d823b0d61 0x10c211dc9fd0aa2))))))) (q (q (q (q (q (q (w 0x159a4fbc05713ee 0x62c2a18883038a 0x281e221841b1102 0x281c504c55110fd) (w 0x27fc11d89f7140f 0x109c4fe423b90e6 0xeec49f49f79412 0x282e1dd884893ff)) (q (w 0x8ec13389ff10b9 0x8ee43989f7110e 0x222449c849d12c5 0x1b8c3df85d10bce) (w 0x2174133837d0e9a 0xe74503843113fe 0x1014418823b111e 0x27dc44380570292))) (q (q (w 0x5bc49f423b90e6 0x1efe0f685668dc7 0x110c44189639092 0x220421985430a9e) (w 0x1b8e4fb80570dc6 0x21224fbc183127d 0x27dc440854f076a 0xf2a11dc6e30476)) (q (w 0x133400546e389f6 0x101423087250f72 0x7c4213851f0852 0xed41dd81ed03e6) (w 0x21fc20d8939039e 0x1ee611d893f0aa2 0x13844fbc3f50795 0x106c28f87b908de)))) (q (q (q (w 0x27f42a8887f0476 0x159c0e3893e8477 0x282449c823b08c6 0x1ee613388728477) (w 0x241a4ffc5e1110d 0x11a42388725099a 0x154428d8a0790fe 0x27f449c823b127e)) (q (w 0x283607b851a93fb 0x11b4011804f0016 0x282444089fd0476 0x28261dc886093fb) (w 0x8ec44089fd0a41 0x159c0e3846c93fb 0x21242a6887f0476 0x146a4fec9fd0a9e))) (q (q (w 0x152c4408a0f89c2 0x15444fe823b0e4a 0x15ac443423b9272 0x27342e649fd910a) (w 0x2846192836c939b 0x24fa509c3bb10b9 0x174250ac23b0392 0x285428f4a1793a6)) (q (w 0x1c9250ac54b1102 0x241c49c846f09c2 0x28540798135004a 0x21fc214812d13ce) (w 0x24fc2a588810aa2 0x94503412d8476 0x4b444089410a36 0x24e449f85510a96))))) (q (q (q (q (w 0x125c0c6412d8476 0x8ee24e8468831b 0x1d6a24bc9510e59 0x1cb61e18003134a) (w 0x1d6e17582f3134d 0x159a254c4a90795 0xe4c35b493987f6 0x254627386b0927f)) (q (w 0x158a4d2c3f507cd 0x15c23849e7891e 0x1482503c099039e 0x132c28f4a158842) (w 0x286e21384689433 0x203642d80711019 0x6e236bc6d70411 0x1be242dc5530222))) (q (q (w 0x196c4744a1d8fee 0x2886471855e943f 0x1444511c9670ff9 0x150c36285290d7e) (w 0x101c207872c944b 0x28a62b9864e944f 0x147c28d80570861 0x28b614f82109457)) (q (w 0x28be2e983770c91 0x28c62ce86590d19 0xe2519c5e70b99 0x18da1fcc01d07f2) (w 0x25742b14a358b66 0x28743c54a3789e2 0x59428a88c70f17 0x131425d872c943b)))) (q (q (q (w 0x200640086be9473 0x13dc1e54a3b8fa2 0x13d43714a3d89fa 0x12a625184a88dc7) (w 0x158a46bc8d70f1d 0x53c0dc4a3f91a6 0x216c088894c9483 0x291629485149487)) (q (w 0x1afa3ddc0570f75 0x1d5c3b547fd8ffa 0x105e00184170db6 0x1074523c6030bb5) (w 0x292e18386509493 0x29362d0848b0c45 0x6e247fc8ff0681 0x253c1a04a4f91b2))) (q (q (w 0x294603988da929f 0x1e063c0879b0abd 0x1e6e277894b0379 0x188a51fca3f0371) (w 0x25340dc4a5388fe 0x165252ac121129b 0x158a52bc22b0b6e 0x92c11b4a5988f2)) (q (w 0x1afc401878494b7 0x231a52ec4f11007 0x14ec5104a5f91b2 0x298e3fb87fc94c3) (w 0x299635387f58fea 0xf0a533c5291441 0x15a42f147658eca 0x1f3e51d87ce94d3)))))) (q (q (q (q (q (w 0x1e7c3c24a3b8c46 0x29760908a5c8f0b 0x2012535c00904f1 0x29b635f837f0dce) (w 0x1d02537c42b0015 0xd6447f47418eb2 0x7ec0524a71822a 0xf34239846894e7)) (q (w 0x11b4011846894eb 0x29e6471855a94ef 0x29da53dc39d06f5 0x7442b34a7d893a) (w 0x2a063a0834494ff 0x2a0e2348a7707d1 0x19aa542c16514d9 0x4840dc4a878642))) (q (q (w 0x2a2e2cf85829513 0x2a362dd822b0b29 0x2a3e33983010ca1 0x29e23afc75f0785) (w 0x9c1f34a7988fe 0x2a4e2c98a918b2a 0x166a54ac3e30b35 0x1d2a478c59311e2)) (q (w 0x298e1be874b94c6 0xdfa54bc66f0d61 0x10745414a9982ca 0x2a761e5818d1537) (w 0x170a54fc4210a35 0xc043294aa184a2 0x59428a4aa38ce6 0x1d8e3b183c2954b)))) (q (q (q (w 0x193c32b832b0d0d 0x17e614585f8954f 0x2aa626284bb144d 0x1e3a3bcc7790785) (w 0x4841a0478f8f3e 0x2aae0b18a388f3f 0x10ba3a5c74b06f5 0x2ab62ee85db00b2)) (q (w 0x1ac23d4c97d0f51 0x238c2b0497d8cea 0x1afc5118512955f 0x2ac61ea88b69447) (w 0xe1e1c3829304f1 0x6ea559c5b30c61 0x25cc0dd4ab580e6 0x1b1c468497380e6))) (q (q (w 0x26d636489b491a3 0x2912463c54f118d 0x1b1c48a4a458a86 0x279e36589e6922b) (w 0x299a51bc545146d 0x15245214a678a86 0x28fe2a48a3e9487 0xa4b9c55512e5)) (q (w 0x1b6c00146d98db2 0x1b4636880028db7 0xa369c6d30005 0x1bac00c40038daa) (w 0x1b5638682088033 0x822375c70f0411 0x1c4c104470d8e22 0x82638a82088e1f))))) (q (q (q (q (w 0xf0a147c721051d 0x1d841e147118eba 0x137e3bd84de8787 0x137a35fc8050d7d) (w 0x1f4414744df8fee 0x1bc63ac86f0851f 0x62379c7590de5 0x1fbc3d040198eb2)) (q (w 0x1c563f787668e27 0x1b4238cc7ef0e31 0x1fc437546d18fe2 0x1c463f887108dd7) (w 0x1b4a390c7e70f45 0x1f9c38646d38fce 0x1d663f3875e8e1b 0x1c3a001c7cb0005))) (q (q (w 0x1f2c1e1470f8f96 0x1c2e3cb870a8787 0x1d8a36cc7970db1 0x1d5c38e475d8f2e) (w 0x1b6e3ab86da8e3b 0x28723abc5531511 0x1b14533475f8a9e 0x1d8e0ed8a428ec3)) (q (w 0x160a3b3c55314b9 0xf34234477b92f2 0x1e8607c84d28f2f 0xa6c10585c50c6d) (w 0x56c53d45c58c26 0x134c07c86508f47 0x1f46304893a8f97 0x1f9e2d285a711cd)))) (q (q (q (w 0x1cd23e7c7cf0c4d 0x108c29047ef8db2 0x1fde0a7837a8fe3 0x117a402c41b1505) (w 0x5443ab4a1d92b6 0x194427186569487 0x117c4b881ba94bb 0x11a4029843292e3)) (q (w 0xa6c3094a6788de 0x1842309c6310c6e 0x1ac435a8a7b853e 0x47c08c86da9513) (w 0xf3c3964ab7837a 0xf8c0054ab987ae 0x2af62b485cc9577 0x1e9a55fc0f309a5))) (q (q (w 0x7e42b34ac18db6 0x194a562c4a51587 0x41c0e74ac78972 0x2b2e0a8885a9593) (w 0x1f3a566c74906f9 0xa5c17247cf8bce 0x18c431a86b70b6e 0x12e428f4acf8c12)) (q (w 0x13bc569c14915a3 0x2b5e3fa86aa95ab 0x14c00283e908dd 0x2a0c56dc43315b3) (w 0x1e8c31f851295bb 0xa5430a4adf8d56 0x2b8e2ed8ae18bc6 0x2a572c11509dd)))))))) (q (q (q (q (q (q (q (w 0xf3c5134ae78042 0x1d743da4a2787ae 0x2bae2fe8aac95d3 0x1e0a576cac10ad9) (w 0x15ac27685cd13a6 0x2bbe261840d07aa 0x2a578c3cd1375 0x2bce28c87bb14ee)) (q (w 0x216a46cc8d91569 0x17c44734af583b2 0x179c31148e78be6 0x2be6196821095ef) (w 0x147a57dc67b1511 0x5242904afd8292 0x1ac2580c40515ff 0x109c5714b038cf6))) (q (q (w 0x14cc0ad8ade960b 0x2c1e19886b695bf 0x1e32341c3310d05 0x1674318478d8fae) (w 0x1ac434186b69613 0x2af62f28abc8d07 0x1f22585c2490b59 0xb8410847c98dba)) (q (w 0x25443414b0d85c6 0x2c462f386a6961f 0x1912589c5b50b25 0xfcc3184b158ad2) (w 0xff43194b1787ee 0x15cc55343fd8c6a 0x2c6e2b985da9633 0x2a1e3468a870d25)))) (q (q (q (w 0x116258ec6770ca1 0x132258fc43d0872 0x132627684f101ca 0x1a42590c16f0a3d) (w 0x842585c68d1616 0x5cc0054b238752 0x1d643c98540964b 0x1e4e3d2856c8a83)) (q (w 0x2c9e2ff84210bb5 0x17e2594c44701a9 0x167c31186290882 0x2cae36e87b68bf3) (w 0x1482588c65b1621 0xd412d4b2d885a 0x148402a85e2965f 0x1652599c42d1663))) (q (q (w 0x1ada59ac59b07ee 0x2c242c14b37870a 0x24a649481b89673 0x2cee1fd83ff1235) (w 0x135259ec0ff01f5 0x2a7c59fc52101ee 0x159a5a0c3c90842 0x179431c4b438952)) (q (w 0x2d161ea84ec8c73 0x18e25a3c5f10c45 0x16d430946398b3a 0x10c42904b49878a) (w 0x28ac26a800901ee 0x2d361d282109697 0x8ca574cae90b5d 0x18243584b4f804e))))) (q (q (q (q (w 0x12e420289cc96a3 0x164a4e6c51f0a42 0xf2a5a7c595169e 0x129c3184b538842) (w 0x17fc2ed4b558bfe 0x2d662de83ca96af 0x156a5adc5b90b25 0xfd45494b5d8a6a)) (q (w 0x13e41e54b5f8b26 0x17fc3184b618a02 0x2cfe59f851a96c7 0x1a6a5b2c1730a3d) (w 0x291a5b3c67d06c2 0xe8c35a4a478842 0x190a5b5c67d16d3 0x161a5b6c7ff0fae))) (q (q (w 0xeac35b4b6f8b3a 0x8425b9c60516e3 0x10142ed4b7586ca 0x2de62b485dc96ef) (w 0x246a5bdc4050a2d 0xeac1084b7d8952 0x11cc31b4b7f8752 0x2d162618b449703)) (q (w 0x2d125b1c4a916c5 0x134432b48039006 0x2e161fd8b489707 0xc325c3c29f0d69) (w 0xc9407a8347071a 0x6e2192c69b0ca6 0x111428d4b89821e 0x2e363ce87c09717)))) (q (q (q (w 0x194a57bc47f15ed 0x34a5c7c6730606 0x182c3594b9180c6 0xf2c3048a969727) (w 0x193a5cbc4cb172b 0x10143cb47cb8f96 0x2b7e1ce8ade8f2f 0x1e2427687970a21)) (q (w 0xf2459f47898efa 0xfd45414797960a 0x13844704b9988d2 0x2e7620d8b3e9737) (w 0x9e25cfc41d0795 0x15ac2c14ba1852a 0x2a5d2c3cd1747 0x2ea60488ba78116))) (q (q (w 0x190c324831d0cd9 0x2eb627188e09757 0x2e725d7cafb0795 0x2c0c1e54b9d8792) (w 0x1e5e21387969607 0x2ec633182ed0c89 0x13bc276801707b9 0xf2c301868287bb)) (q (w 0x146028846c9767 0x2d5a5dac42b0bc6 0x3dc5794b57883a 0x2bce21388e10a42) (w 0x8662d382190b09 0x1e225dbc1210379 0x101423647898986 0x1d743f186689773)))))) (q (q (q (q (q (w 0x2eee2ce85988cd3 0x11b25dec06d08d9 0x19c43274bbf8856 0x13440c285229783) (w 0x232620e88c89787 0x16625e2c4450c61 0x27e61e6835113f2 0x26ca5e3c41d08d1)) (q (w 0x16f430949b38926 0x2a6a5e4c3cb0932 0x25441e54a9b878a 0x2f362fe8b3b1797) (w 0x1aca5e7c2530c6d 0xf242814bd1852e 0x4844634bd3878a 0x2f5e1ff850297ab))) (q (q (w 0xc322e2c4450b89 0x2f143094bd9864e 0x17162e2893a978b 0x1a4a5edc6590ca5) (w 0x1ccc17d48df91be 0x1cce174864885f7 0x184a5eec75d0fc5 0x106c2c18bdf8b3a)) (q (w 0x2f86237846d079a 0x11c25f1c3cd1345 0x92c1724be587c6 0x9ae13585d297cf) (w 0x2d925f4c2311529 0x92c2cc4b6589a2 0x164c1ff88f097d7 0x2fbe3c287da97db)))) (q (q (q (w 0x2fc61e486090d05 0xef25adc3df16b5 0x92c1194bf3869e 0x2fde22483ca97eb) (w 0x1ad4358844914f5 0x16ec1b2869a94f7 0x2fee1f0846e97f3 0x73a5fec4c309dd)) (q (w 0x130c2764bff82da 0x300e214800a9803 0x1e6e08884c30f35 0xdf24d0c8dd1341) (w 0x2cec533492d925a 0x1ac2602c3c507ea 0x301e30486310d2a 0x30261e584e11455))) (q (q (w 0x1f8a605c4910dc5 0x139c3424c0d8db2 0x239a607c69b0d0b 0x1a2473c6670cca) (w 0x56c2894c11888e 0x30562b988f09827 0x178a60bc0f30015 0x12542194c198ae6)) (q (w 0xe743564c1b88e2 0x5740b086da983b 0x57c0b186d8983f 0x8415e8bf49843) (w 0x139c270864e97eb 0x147a612c5731847 0x16cc2c98579064a 0x309e04d8470864b))))) (q (q (q (q (w 0x1ad2614c4e109a5 0x10c20b4c2b864e 0x28365068520985b 0x1b8a4bdc11112f5) (w 0x16525b1c4f516c6 0x138455f4c2f844e 0xf5450e8b44957f 0x145c4b484ec943b)) (q (w 0x2f765ee8a8692d3 0x28f2618c49f0acd 0x9541fc4c33958a 0x6b261ac0d501b2) (w 0x8e261bc1a901da 0x15cc570423984a2 0xffc1e54ae19636 0x309461dcb5f1873))) (q (q (w 0x19cc3284c3d8ae6 0xa5c31a4c3f8606 0x69c14e80689883 0x56c4cb4069834a) (w 0x31161ef83ca9887 0x23ac59c4c47926a 0x3126109859a9673 0x18d2625c29900cd)) (q (w 0xb644c74c4d857e 0x270c321498f8416 0x313e4aa82ae9387 0x12ca24bc4970561) (w 0xcac1864c518886 0x11ba629c6570c9e 0x17bc354499b9336 0x315e14289a698ab)))) (q (q (q (w 0x164c2cd82510465 0x316e250881698b3 0x2b2262ec09f1329 0x2e842ed4ac980da) (w 0x26bc2e84ba18bc6 0x317e1ff8598935f 0x269a630c3cd0b11 0x191a631c21f042e)) (q (w 0x17942f04c6585ea 0x16742c24c67880a 0x31ae3ea864698d3 0xcfa636c9550559) (w 0x8c2cd4c6f85ea 0x5bc2904c718042 0x14004813498e7 0x27ae4f585d098eb))) (q (q (w 0x279263bc4731771 0x28641e549e587c2 0x184c1fb846e98f3 0x16cc2ca46138932) (w 0xbac1cb837898f7 0x317e1ef8c5e98fb 0x31fe133856b0b9d 0x892640c3f707d1)) (q (w 0x31d2641c6d10e36 0xfd41f44c758772 0x292e3378a4a87d3 0x1ad2642c5bd0c61) (w 0x321e33786510702 0x30e648c8c390d35 0x194432780f9190e 0x180c3584c878cde))))))) (q (q (q (q (q (q (w 0x32246118c869913 0x18dc30a4c878cde 0x1a6c1b6820b04a6 0x2d841e588b907fe) (w 0xe2c61f85dd0bc6 0x193c07c8c871872 0x178a61ccc230ca2 0x25ca645c5dd088a)) (q (w 0x21d440788470906 0x223c3618a6c90eb 0x21d60e8888910ea 0x148406b85670292) (w 0x1e841fc8505127a 0x8bc1dd859b079a 0x2c13c8a7718e2 0x83c106825d05d2))) (q (q (w 0xfe607c838b061a 0x9dc5da83e718b1 0x21d40a34973800a 0x246412e82e907f2) (w 0x24f401283cd0652 0xadc00e80d714ee 0x1e84290814918e2 0xeec005822f0b36)) (q (w 0xe2c186820f04f2 0x17fc2e1897301f2 0xf1422484450896 0x322c1c5830d041a) (w 0x10843e5402581f2 0x246434d80250bb6 0x321c61c8c8b0716 0x308c328864f01f2)))) (q (q (q (w 0x1d4041880a804b 0x212c0388812856f 0xf5422e42b7856e 0x170e39482b287f3) (w 0x2202394c08311b5 0x298441e47a18ec2 0x484277480b915e 0x21240ee88109027)) (q (w 0x14ec2af483d9106 0x22be30085dc90eb 0x117a49ec47f08b5 0x225644a88ab07aa) (w 0x25ce311847f10fd 0x1afa529c6cb14a5 0x20c42449ed93da 0x1b6438f4a6190fe))) (q (q (w 0x2974197426d84da 0x2740054c398ca2 0x5fc0054097812e 0xf8c014417b82f6) (w 0x323659a83e682ff 0x2212647c5730b35 0xf342cd4c9187aa 0x2e1e5c386b09927)) (q (w 0x325613886050bb9 0x210a340c6b70d01 0x18da421c5290a56 0x17f43194c978952) (w 0x326e3d3856e9933 0x14ec4504c9d8dba 0x2ff2421c843106a 0x15ac43447818f02))))) (q (q (q (q (w 0x328601a80da993f 0x20da563c659158d 0x22400548379086 0x12ac1e54089811e) (w 0xa5410844a5894a 0xb7416c82108957 0x328e13888ae9087 0x2a8634d83ff1541)) (q (w 0x10b4652c1770a41 0x32a623f8560994f 0x2632655c59f0c49 0x17042ca859307e6) (w 0x32b617182108b83 0x32be276895b08b1 0x2d261e384a91691 0x2c1e2fe8b071391))) (q (q (w 0x622658c5b30c65 0xe8c3594cb380ae 0x16fc5e74cb58cfa 0x32de2fe86b2979f) (w 0xf2a65cc67d0d61 0x5e428f4cbb895a 0x1ea63d48582997b 0x28ee36185e71475)) (q (w 0x173a65fc3a90d69 0x14a44264cc184ce 0xffc1fa88ce9987 0x331e2dd8594998b) (w 0x33261f3800709a5 0x92665c72b0561 0xf2a666c6510602 0x1b52667c5ff0b6a)))) (q (q (q (w 0xec413c47318e62 0x16e41e54cd1845a 0x335602b818e99a7 0x220a66bc42708d9) (w 0x234c2ae49319262 0x1af635e852b1596 0x200266cc3ab0d75 0x12d2476c56b11da)) (q (w 0x1aea66dc3c70792 0xada308c3c90c22 0x192266ec49d095e 0x2fbe2618bfd17de) (w 0x22f2309c3c50c25 0x267266fc3c50866 0x74c5c44ce18b7e 0x2ba61e78ae89713))) (q (q (w 0x218a671c6030d6d 0x1aa672c86d08fe 0x11242f04ce7809a 0x20c4314ce98886) (w 0x19fe33f83ca99d7 0x1adc35a844913e1 0xf242824ced87f6 0x1346084cef878a)) (q (w 0x2a962a78aa49823 0x321236fc6c30dbd 0x1b043a84c858932 0x27ee36189fa8ea3) (w 0x2ff2409c5531025 0x155455a4bfd8a96 0x2d762a28b5c956b 0x2d12484c54f1211)))))) (q (q (q (q (q (w 0x74c5654b458a9a 0x30161fd8c049597 0x32a25dbc553176d 0x1b2c57b4ca98d96) (w 0x200e2a6880295ef 0x338235ec1d30d79 0xf545744ce18416 0x23be36388ee95d3)) (q (w 0x201250fc6c1143d 0x1b2c53c4805878a 0x25a62a5896894f3 0x25ca3cdc54f0f35) (w 0x154c4bd49738d96 0x3346668834e92f7 0x2ada657c551195d 0x13d459f4ab78aa6))) (q (q (w 0x2a400280aa99e3 0x4cc00381368153 0x4ce3658a4c8157 0x2b9209bc6c516b9) (w 0x152c6004a4d8a8a 0x24f62a3893c95cb 0x2c425aec5471951 0x151c53c4b118d8e)) (q (w 0x28762a88a1c94f3 0x1e22577c55115dd 0x1b1c2fc47898a96 0x120403a845c8bf3) (w 0x1942600c54507aa 0x622654ca5d0d0e 0x325a679c005000e 0x15cc5484cf585be)))) (q (q (q (w 0x15ac2c24a91919e 0x33e6213852099ef 0x8e6013858f0471 0x15c22c7c3d50b0d) (w 0xf544564cfb8f4e 0x179c2e74cfd912e 0x1643674cff911e 0xf3420289689a03)) (q (w 0x77c4184d0388da 0x165459a85c69a0b 0x1bac3a1835a9a0f 0x176c02c82788e87) (w 0xf4c51c4d098bba 0xcc6198869a9a17 0x1852686c39d0ea1 0x1ad2687c5dd1916))) (q (q (w 0x32342cd4d11875a 0x1421586ce991b 0x22945fe88989a27 0x34562068516914b) (w 0xe268bc40d0ba5 0x112c03544038806 0x112e04a80d680d7 0x2e4e30586811725)) (q (w 0x2e6268cc65b10dd 0x167c3474d1b8aca 0x2f960508be49a3b 0x1aca68fc1790a41) (w 0x120c36f46818d02 0x1b043fa87509a43 0x144c56386aa8feb 0x23743c787f3158f))))) (q (q (q (q (w 0xf544254d2391aa 0xd6408a87369a4b 0x349e17a83408e6f 0x255a5bac36116e9) (w 0x1cc47c4957843a 0x20d60a7883491f3 0x26be13389af1215 0x1a6a694c5b3169d)) (q (w 0x59441a4d2b8cde 0x2ff44ae855c906b 0x99c435455d822a 0x77c403495d90be) (w 0x1b2447241df83c2 0x56c0b2882a900f 0x209408888469057 0x4840888822904b))) (q (q (w 0xabc48089089047 0x34b610e8988908f 0x1cae157872b08b5 0x211a697c4050ba1) (w 0x31b435f484780e2 0x34c6250863698db 0x20024b8c55512e1 0x20c22f4d338d86)) (q (w 0x4841a14d3587aa 0xab40208c569a6f 0x53c5c44c578562 0x34e61818b1c9713) (w 0xd1239ec73d0b09 0xc841044d3b85e6 0x19f44ba4d3d8482 0x20c4c44d3f9262)))) (q (q (q (w 0x22963c288a49313 0x2222632c4c318c9 0x179c6604d41916a 0x35412a82e69a87) (w 0x139c28340d581b2 0xb9e496851484ab 0x24b6150829b01b1 0x35160b280710375)) (q (w 0x1d72423c267108d 0x12145a34d478a6a 0xa061408d0e968f 0x352629c85350ec9) (w 0x351a216c42d0bc5 0x1e942b74d478a72 0x2a561178a949a97 0x1b726a6c0150445))) (q (q (w 0xd5436e4d4f84be 0x8742c24d5186ae 0x35561b182109aa7 0x27426abc06d08dd) (w 0x2444ca4d5989a2 0x2ee60368bb89ab7 0x28326aec9d30b9d 0x31c46464d5f884e)) (q (w 0x358e2138a769ac3 0x3596045842908d9 0x1a6a6b3c1610d99 0x89c6634d698b66) (w 0x16526b5c573198f 0x35746994d6d8b3a 0x10742f04d6f8bce 0x17826b9c5ff1ae3))))))))) (q (q (q (q (q (q (q (q (w 0x134a6bac5ff0842 0x14526bbc65714ba 0x12a22e5c6ad0b96 0x259c5634d7989ea) (w 0x12444024ac792be 0x35f608e86cc9af7 0x28f26bfc25d058d 0x1e742af4d818922)) (q (w 0x53c29d837b0e9e 0x1d3e3628549073a 0x15240b285291251 0x16dc64c45498d8a) (w 0x304e2958c129253 0x1b5264cc4db0cd9 0x13d45a14d838e32 0x361e32c89c89b0b))) (q (q (w 0x12926c4c4e90359 0x1ad26c5c56709ee 0xbd43a54d8d8cde 0x36461cc86d49b1f) (w 0x330268ec6c71a39 0xfbc2d84d938ad2 0xcfa6cac5850b12 0xd126cbc357042a)) (q (w 0x359a6ccc2b3036e 0x366e36a8d6782ba 0x36641cd821b042a 0x2554536837918fa) (w 0x367635f86e70e82 0x27b26bec1171af9 0x1c4c2b649ed84ce 0x19ec4d94d9f8daa)))) (q (q (q (w 0x191464c86489b43 0x368e2b98c869933 0x1b626d2c5eb1981 0xc326d3c07d00ee) (w 0x19d435a4da981f2 0x18941f885ae9b57 0x16be144828d0c4e 0x159a6d6c5fd0c69)) (q (w 0x36c60f98daf895e 0xaba6d9c4af1585 0xb7c31a4db59202 0xa4414d85e09b6f) (w 0x18dc3068b589b73 0x129c65d4b598c6a 0xde25accb591977 0x11e422c4dbb84ce))) (q (q (w 0x1dac3b2841907a2 0x1dae2b586488833 0x1aea5c0c2c91701 0xc0458e4dbd8726) (w 0x17ea6e0c5731b7f 0x12b431b47c98f92 0x10142354dc38b6a 0x371e33e86b49b8b)) (q (w 0x15ac3fe89df0ba5 0x372e3db8d949b93 0x2b0a6e6c0831211 0x10344ec4dcf893e) (w 0x37466028ada93b3 0x362a6e9cbb90ba1 0x1e844474d8b83f6 0x1fbe3f782fe9bab))))) (q (q (q (q (w 0x227e4598529113d 0x34c26ebc3cd0b31 0x24041594dd98b6e 0x39c3f74901837a) (w 0x4844a787568fdf 0x181e30385e0929f 0x32c26edc3d5136d 0x236a6eec29f052e)) (q (w 0x377e424885d14c2 0x2b5a6f0c5bb0b31 0xb8c31b4ad78a52 0x21126f1c4a10b7e) (w 0x28044134ceb99d6 0x208c08a88209403 0x44404181bc9bcb 0x37a633787ca9bcf))) (q (q (w 0x176a6b8c6031ae1 0x8744a94deb973e 0x37b61258b4e92a7 0x2b926f7c52b1441) (w 0x14342774df1879a 0x23545108a4f0f0a 0x37d623f88e49be7 0x37de43f80751021)) (q (w 0x20526fcc2e31251 0x216240ec81d0a52 0x332c1fc4cc39986 0xba43a54ccb843a) (w 0x37f612586329bf7 0x16526ffc12110c9 0x10dc28a4e018af2 0x1ff455789671c07)))) (q (q (q (w 0x8c40bf4e058a4e 0x5fe017812b0122 0x842703c0630351 0x1c0c74e098656) (w 0x1d844384e0b800a 0x381e1d58e069c1b 0x51a707c1030349 0x4645274e118202)) (q (w 0x37661718dd89c27 0x1f46d38c211c25 0x5d40b8800a9c27 0x1b4c37a816a82e3) (w 0x385e23c855a9c2b 0x1a6a2c7c21d0b1d 0x2aca1b5c36b0b76 0x130c3244e198bfe))) (q (q (w 0x18c1514e1b85ea 0x387629287648547 0xebe1d7829d0349 0x18ca70fc1690db1) (w 0x59c70f4abd957a 0x249649288309c3f 0x1cb237fc6ff06b9 0x99c5424e21897a)) (q (w 0xc1e174830710e6 0x2a162778d0b09e1 0x1f8c3b285a5150d 0x288470986db0a4a) (w 0x2a140da81190ec2 0x23743f4807d00ee 0x380a685c7ff1292 0x149c510855b0366)))))) (q (q (q (q (q (w 0x1ff43cc89671a16 0x75c4184d0b91ba 0x2a661338a989c07 0x20c2709c40915d1) (w 0x18245594e238a56 0x2d844d98e189c4b 0x6c42894e1989f2 0x842713c4c317fa)) (q (w 0x38ae12b8e298522 0x206a716c21d19ed 0x21ee43d88531a8a 0x351643e890910b1) (w 0x34c22180370961 0x21ec44e44b181b2 0x38be0ed882690f7 0x201a6f9c1111be5))) (q (q (w 0x215c425885508fe 0xac42d58c8290ab 0x20222d5c2d10c52 0x77e0ef881f03c6) (w 0x202660c82951635 0x225a40fc53b1081 0x22ca419c8330a76 0x252456a481f903e)) (q (w 0x210608887ff149e 0x1f2a459c4271741 0x76c4204ad59846 0x38c626e8bdc9083) (w 0x344a719c5fd1a11 0x2eb41974e35937a 0x38de5d68686865f 0x22826a2cd451141)))) (q (q (q (w 0x203a450c87d02ca 0x6e4038881502ca 0x118428e480f837a 0x158c23f8832902b) (w 0x1140dd48338abe 0x1afc37289550566 0x2a8271cc07711aa 0xb341044aa18cde)) (q (w 0x12142458e309c77 0x201c51088ef0fd2 0x1d0a718c59f11ba 0x542d54e3d8492) (w 0x26fe2cf89be8b57 0x1c3c1e185f30265 0x1994333835b0e8a 0x2d1c3f488d111be))) (q (q (w 0xd6e46e87cd0b3e 0xac40b0815d0b55 0xb4424788db0376 0x235437281dd00e2) (w 0x1afc3e68955137e 0x15ac4e645ab91ba 0x27a613389e8939b 0x20cc4054e3f880a)) (q (w 0x2992405c8dd0f32 0x95c2ca4e418bce 0x245c1574e438456 0x391618c8910922f) (w 0x100a723c65b11dd 0xa84035425984b2 0x100e1528d4080d7 0xfe26a0c3351bc9))))) (q (q (q (q (w 0x150c60943f98aa2 0x34d62a88d349827 0x2d1a4c4c5551311 0x151c52c4b478d86) (w 0x32ae3638caa94b3 0x26fa6f2c6c91c2d 0x83c5c949bf8d8e 0x15462a88de69727)) (q (w 0x15722a9c55314a9 0x75c3a745458a8a 0x81610285ae8abb 0x1ca22d7c6c515ad) (w 0x150c3c047298aaa 0x15562aa88d88e9f 0x156a3c0c54b1c4d 0x152c54248d98d92))) (q (q (w 0x2a1666b8be094ab 0x296256bc5431bdd 0x151c6f24a598d92 0x379633a8a8897c3) (w 0x1f3a2a5c54b17dd 0xb845ac47cf8d86 0x150e2a185ae96b3 0x10622a6c54d11f1)) (q (w 0x153c18344198a8e 0x151e0eb8ad6860f 0x2f22a7c15b1075 0x214205dc0bb1702) (w 0x19042e940bd9a4a 0x159c45c8b3e8b5f 0x2b5e27b8b4291f3 0x350c48a89131939)))) (q (q (q (w 0x120c1fc4b818bce 0x327614f8d0e97df 0x22b217dc00305f5 0x143c2e84d259c62) (w 0x178415c846c9bcf 0x1fde1ce87f68573 0x892686c5331a19 0x1bac488871b0002)) (q (w 0xa2418c823f0003 0x242c54c837d0566 0x24bc49b891184ce 0x37be0b286f90dfa) (w 0x385e0a4851f1069 0x279a713c0751215 0x11fc1fc41dd83ba 0x392e71788489c93))) (q (q (w 0x222a127c24f046d 0x2042723c88f1c8e 0x298415941e383c6 0x393e1dc8e4a9c9b) (w 0x391e4428e471111 0x3946403848f1021 0x11aa692c7a11a49 0x201c4058473186a)) (q (w 0x34940c0817703fe 0x13c31d85571ca2 0x20a20ffc0570096 0x148421488551082) (w 0x222469283b91bea 0x22240ff8e470c76 0x134428f41ff9c8e 0xd3c10682369017))))))) (q (q (q (q (q (q (w 0x20ca197c32f1c6e 0x3c40b9832f11c6 0x194c32b85751016 0x7fc005830909a2) (w 0x391c31d88891a4a 0x2de20ffce4f076e 0xab42c2888704ba 0x85c16785e50bce)) (q (w 0x264c49b88eb122a 0x223c2cf8d3306b6 0x217419a813b110a 0xd6e0458d12865f) (w 0x22241db832f03fd 0xcbe6fa887e83ff 0x21240eb81711061 0x179435c417182f6))) (q (q (w 0x20e42a3889a82f7 0x1c5c43f454790a2 0x1b6c2458e1c8d73 0x424414c5630abe) (w 0x20e670380d49067 0x14ac41881f500be 0x209c2b1855f08e6 0x2424036807d1066)) (q (w 0x38143cc86e51022 0x297c46e88d50b56 0x21cc424888102ca 0x2efa2d5c03d10ba) (w 0xcd42d548338116 0x16ae0ff83b10772 0x16ae2d58df50d71 0x126c24a8e0f0795)))) (q (q (q (w 0x1ae602f808b1072 0x10342ad85250bf1 0x11fc22e893d07a2 0x20c435c8a6110fe) (w 0xee4725884903ae 0x1f343ba89bf1022 0x220446e88d50f32 0x74442e869d110a)) (q (w 0x78e0f1882687a3 0x12c423f82c90ff1 0x1ae4290887f00a6 0x21240eb883100be) (w 0x22141dc8e4b107a 0x16ac1e881d10aae 0x1dc41443d183fe 0x1e64372890900fa))) (q (q (w 0x59446e88d51c0a 0x109c4f488868963 0x277c7188521080a 0x12c4440832f0ffa) (w 0x217434e83b91092 0xcbe00580df10e6 0xd47038b23034d 0x18c1d581a2806b)) (q (w 0x51c1af83630422 0x75c41880ff006a 0x392c41e8849024e 0x2c19781d10772) (w 0xec40ff8557110a 0x7d40a3403587a2 0x2e9444341a381fe 0x11cc43f883308d6))))) (q (q (q (q (w 0x167c4038e311bea 0x26fc40887ff0dd2 0x217434e88dd0f9a 0xcbe02b804f110a) (w 0x14ac424816d1061 0x221a06fc0df0962 0x22044708a0d1c7e 0x38c46fa887f01be)) (q (w 0x277c07b869d1442 0x2174197800b0ffa 0x35206fc88510e6 0x11cc2f280d917a2) (w 0x23743e687f91956 0xb3c166874282db 0x23bc190865902da 0x4ec2cf833511be))) (q (q (w 0x23743e689bf1022 0x392c0e8888510ba 0x37c025804f0772 0x68c127834e82db) (w 0x3d41dc8e4b0316 0x380c424432f81e2 0x12c60be817307a3 0xd444df832f1021)) (q (w 0x12c446e88df0f9a 0x167c06f816d0016 0xec401a885d110a 0xd61db888903fe) (w 0x220206fc2770859 0x345443f416d9c46 0x2e0a0ffc8871102 0xd4446432f8612)))) (q (q (q (w 0x4641e9872c806b 0x10b65fe8ae5023e 0x1daa028c05900a1 0x23b444344b18986) (w 0x212a2d5c8851116 0x223a216cb45085a 0x297c42445f98ec2 0x2ee443f46b990e6)) (q (w 0x15ac6e689090ba6 0x21cc443884904ce 0x235437283b90ed7 0x201c23987fd13be) (w 0xec4442888b10ba 0x20ce5b98e329053 0x151a41cc8b1107e 0x2b942168cfd1066))) (q (q (w 0x11cc1dc8bb51072 0x1e14292852b0a4e 0x23543b08a21100e 0xec44148577007a) (w 0x41c35c442d806a 0x10b61db842c8a8f 0x1ae642c8d0b1a89 0x20a644383071091)) (q (w 0x29b41c9850f13d5 0x20ce174826713da 0x21ea3e8c7d10795 0x94c171834f1066) (w 0x18dc3058a5b0422 0x36fc3e883ff0c62 0x151c23988730bf2 0x15d401a8a21100e)))))) (q (q (q (q (q (w 0x1ff44ef88d50dca 0x15d41dc8c2310ba 0x10b61db83b1085a 0x151e42e83b90d71) (w 0x11cc4e48a311235 0x1ae63ff88070fd6 0x10b621680350bf2 0xee4442876b1115)) (q (w 0x23743cc856308e6 0x1ff44ef88d50dca 0x22b23b5c3b110ba 0x342c55b45478a8e) (w 0xf542c0884b1c72 0x1ecc58588d50dca 0xf34388876514ce 0x13b41e283eb0d1a))) (q (q (w 0x194425c87d10cb2 0x2c184865714ba 0xd430b83b90a8e 0x11cc372863b0aea) (w 0x157c29285270ac6 0x23543c287610f32 0x1dac42e88dd0fd2 0x2e4a1f5c3b1085a)) (q (w 0x10b671989c10526 0xfac1d885770bf2 0x1b942a345f9806a 0x18ec35c88d50ec2) (w 0x17e41f583b1006a 0xf14222893a87d7 0x1f422a3ca6708d2 0xfaa2fcc3c90926)))) (q (q (q (w 0xedc42e43eb876e 0x20e6300898e9067 0x38ca1f5c3eb1101 0x1aa241fc9c10526) (w 0x221a420c68d0c72 0x1f5c4ef884b939a 0x222c3ff87fd0d72 0x15f427646b9910a)) (q (w 0x1a3428f84b916da 0x1e1446e87e90cb6 0x2214445888f11aa 0x263411b457d87d6) (w 0xcae1958c2a846f 0xd42be86b907d5 0x2214425888a8afb 0x3244601887e8d73))) (q (q (w 0x212e46a878509da 0x212a42acc9110fd 0x147c29084b909a2 0x11a22bec3eb0afa) (w 0x14ec418484b9366 0x226e510887b911e 0x5cc44d48ad82ee 0x15f46ea88ad0016)) (q (w 0x22b61d486ba9137 0x2214445880310fd 0xedc3b588809163 0x1dac1db842c8ed7) (w 0xec401a889b0aee 0x12e442a84ec8ed7 0x2c02b87bb0a36 0x239423988d50f0a))))) (q (q (q (q (w 0x24563b588e38afa 0x222c44382671b91 0xd3a49dc88510e6 0x217211bc351046e) (w 0x283420283b71276 0x24561d8876b122a 0x1b3e02b804f0d9d 0x22144398c7f1115)) (q (w 0x5cc1d6493b910e 0x263c0058b070d6e 0x24542fe842d1372 0x15dc44d83b10ed6) (w 0x195a3b5c57d006a 0x8da44dc0f501ee 0x8de47288e908e6 0x8da1f5c8e307d5))) (q (q (w 0x3c407b86530cb2 0x15f401a83eb01ea 0x220211bc3b70ed6 0x14a43c043eb9162) (w 0x15f64458881111e 0xfac25083e90a8d 0xd42ab83b9107a 0x15f442443eb846e)) (q (w 0x1ffc3fe894912ce 0xd41f583b1085a 0xfae11b83b90aee 0x22042ba88291aed) (w 0x34d42d28aa88a8f 0x215443f858309da 0x151c2e4835b0ae2 0x46408f86d90f4a)))) (q (q (q (w 0x21246858165037e 0x252431d88731102 0x1afc38087ff0dd2 0x20f401e88010ee6) (w 0xf600588850aae 0x11a22a3c2370772 0x21540b284a116f6 0xf3443988811092)) (q (w 0x3fc07d84b909da 0x259c2a38309024e 0xec43ff87fd1292 0x2174725883d07a2) (w 0x8dc01a85570772 0x5c401e40fb87d6 0x2f6c348403d846e 0x93c0a3454786a2))) (q (q (w 0x3b407b8547069e 0x1fa401e80f501e2 0xee4725885d11ba 0x8dc0e883eb01f6) (w 0x12842148468807b 0x147a076c3cd10aa 0x392c02f8e0f09aa 0x20f400583d103a2)) (q (w 0x8dc2ab803d0772 0x15dc21686b881f7 0x32c0648840849f 0x68c0d381a50726) (w 0x223c32d8a1f06a2 0x1fcc3eb89df049e 0x23743ff87fd0fd2 0x155c41e81d11116)))))))) (q (q (q (q (q (q (q (w 0xf4472580ff024e 0xf407d83b10772 0x13b2064c035046e 0x12e43ff894901da) (w 0x32e2ab883d0a3e 0x134418481271679 0xd406480cb0016 0xf41dc83d11c96)) (q (w 0xee41e8892b046e 0x204201ac237007a 0xd201ec83103c2 0x131c7104035876e) (w 0x32e2508d648193 0x3442076c0351119 0x106c37140fb970e 0x2e841f1857683c3))) (q (q (w 0x8de00284271376 0x146a127c1790355 0x111459f43eb8846 0x6ac0fe45478792) (w 0x1dae0c087f08afb 0x2a3c0c4290fd9 0x28aa3f6c781141a 0x313c3ee43eb87d6)) (q (w 0x12446f2818c9053 0xecc42e4491893a 0x71422285209083 0x19e02580669163) (w 0x238e1e484cb1455 0x15d448acc5d0015 0x263e0c08b2c9257 0x33824e6c5b316bd)))) (q (q (q (w 0x34a42d985950496 0x10c6221843093d3 0x26ea4f5cad11359 0x11242ed4a3187c6) (w 0x237609688dc94b7 0x2182596ca0110c1 0x212453088851a5a 0x5942894b79825a)) (q (w 0x2dee463878b025a 0x212246bc12d11ad 0x74e418882703a6 0x4b40ad839d05cd) (w 0x4b451042e7881a 0x2e0e03a872a9443 0x56c0968dfb1a45 0x4b410e85c2974b))) (q (q (w 0x2e961ce8ba48b87 0x22225dcc1651091 0x242c4434bbf8d86 0x2f6e13c85e097a3) (w 0x2762615ca791111 0x10345194c358bce 0x25b64b68888989f 0x4b459688ff10c1)) (q (w 0x33861e8888298ff 0xff267ec2df1b85 0x1b2c4444d0b8bfa 0x78e0f188829a23) (w 0x2222615cc2b10fd 0x223a68ac87f08fe 0x1d422f496b92d6 0x21fc4438811081a))))) (q (q (q (q (w 0x120c5c14d23825a 0x221c4448811081a 0x21825c1c12d0806 0x29844428d258b86) (w 0x35161c981a69a5b 0x223a113c2271bc1 0x4b43ff4bbf977e 0x359666283ca8fff)) (q (w 0x100c2418075092d 0x1f1a6e6c8891022 0x4b451147218e42 0x37862fe86b69447) (w 0x37ee1d283a30421 0x1e8a701c5bf0c61 0x6e23a4cd0d0e92 0x4b40de41b9825a))) (q (q (w 0x13b609684ec837b 0x157a2b1c12d0ac5 0x4b40dd455f825a 0x6fe09681be8377) (w 0x144a28ac12d0a29 0x4b42884513825a 0x158609685608a23 0x13c22adc12d0ab5)) (q (w 0x4b427944f1825a 0x13be09684ee89e7 0x116a28bc12d0a2d 0x4b422e445b825a) (w 0x1166096845888bb 0x236a22fc12d08bd 0x4b44f348db825a 0x287e0968a1e93cf)))) (q (q (q (w 0x23fa520c12d1481 0x4b453848ff825a 0x23a609688e894e3 0x1ff235fc12d0d7d) (w 0x4b446a47fd825a 0x2006096880091ab 0x1322536c12d14d9 0x4b452744c9825a)) (q (w 0x2b7e0968ade949f 0xf7258fc12d163d 0x4b444a43dd825a 0x239609688e4912b) (w 0x23b251dc12d1475 0x4b45b648ed825a 0x2abe0968aae96db 0x1caa477c12d11dd))) (q (q (w 0x4b4532472b825a 0x1fd609687f494cb 0x2e223a5c12d0e95 0x4b44034b89825a) (w 0x34360968d32900f 0x172a699c12d1add 0x4b44f645cb825a 0x1f3e09687ce93db)) (q (w 0x3672563c12d158d 0x4b446c4d6f825a 0x36760968dc891b3 0x254a636c12d18d9) (w 0x4b46654953825a 0x37260968dde9997 0x298a6efc12d1c09 0x4b45284a63825a)))))) (q (q (q (q (q (w 0x37ce0968df294a3 0x38c26c7c12d1b1d 0x4b448b4e05825a 0x268609689a0922f) (w 0x2402703c12d1c81 0x4b44074901825a 0x21d60968874901f 0xd246fc12d11bd)) (q (w 0x4b42d54035825a 0x7fe09681fe8b57 0x1fe26fac12d1be9 0x4b44a647f9825a) (w 0x297e0968a5e929b 0x3b20eec12d03b9 0x111456d40ed825a 0x4b624e86351506))) (q (q (w 0x28424a6c1111299 0x35a431b8b7504a6 0x18342ff85750b66 0x45454087ae9423) (w 0x21844428583043a 0x2122707c855104e 0x74c42a882712f6 0xee415b8cd50356)) (q (w 0x383c1d88309020a 0xa646dc82d910ba 0x13fc1088b0d052e 0x33562ba856905d2) (w 0x1eb4707c78509e1 0x21844428583022a 0x33541808855104e 0x2a7c54e856909fe)))) (q (q (q (w 0x18c42ba859d0b7e 0x1b8c50886351566 0x13ec329864f0952 0x350442247ad89fe) (w 0x1dec2764a119046 0x2a742ce8855110a 0x15a427d857516c6 0x71442d88488ef7)) (q (w 0x14845a1814903a2 0x274c2e6840d1102 0x13bc3c387830e02 0x221c43f8861022a) (w 0xafc4cf4cd5904e 0x33542368b43018e 0x1834222863716ea 0x16cc6b485730bca))) (q (q (w 0x12a4371877b1566 0x1eb425c84ff0ad2 0x12743c08aba8ef7 0x1e062d989cd0b26) (w 0x78624e81e11731 0x8d615d83490469 0xb9418181f30779 0xed40fe42bb8422)) (q (w 0xc3408281ab0607 0x2aee107829705c2 0xca416f83bb0af9 0x2aec10882bb064e) (w 0x2a401d80288577 0xee41db834b161a 0x2c11a82bb0602 0x146421186350b7e))))) (q (q (q (q (w 0x13fc2228447178a 0x7841f280f9172a 0x8d6371856709f6 0x33414c819d00cd) (w 0x2462033c635089a 0x6e442440cd868e 0x284427787870e02 0x1a6c2df82110602)) (q (w 0x714033860d019a 0x8d42908149071a 0x159c37181d1164e 0x3e43c084b909fe) (w 0x1dec3e587ad0ca2 0x7b441840678952 0x242c5de8d22833b 0x1f0444089550eea))) (q (q (w 0xf342e78b8b0f86 0x166413385690c96 0x2634171885d0b2a 0x221c439821105ba) (w 0x17945e2899d0592 0x2e5433984a90c62 0x19c34a86e309f6 0xc6c07089a8846b)) (q (w 0x50c0a083410056 0x113c29684148283 0x1d7425f8cd509be 0xac09e802d0db2) (w 0xd1415580ba8057 0xb607e80e100ba 0x26a4037821b0031 0x1bb4015813f005a)))) (q (q (q (w 0x1b5438682090ed2 0x1dfc5e2814106a6 0x1e1c3a086f30de2 0x173c13082690b9a) (w 0x454278878313a6 0x29fc25486310bca 0x20442b483cd10c2 0xec44478827110e)) (q (w 0xb8c42e85950b32 0x12a411e82dd0496 0x1b8c21a82350422 0x2674339865909fe) (w 0x13ec5ca80670d2a 0x1a5425486e31316 0x2564278401980ce 0x25ea015c115043a))) (q (q (w 0x21841dc884903b2 0x21fc40880750056 0x2174413888510aa 0x84416482dd05c6) (w 0x2f14318860d1732 0x13fc25486e3192e 0x19cc27d8b950032 0x1a545b180670d2a)) (q (w 0x19cc108401980ce 0x1ea422f402d8f96 0x36e431a405d87aa 0x13d400c40678c02) (w 0xe746dd40199116 0x223c443883110e6 0x3864a584f28177 0x3f6251862b1559))))))) (q (q (q (q (q (q (w 0x217209ec0730379 0x17c0d2413f858e 0x1034133872a8283 0x8d62518e248287) (w 0x117214cc08b08dd 0x149c2b042bb8106 0x3bc0d5431b88ea 0xd1e0a781ba8653)) (q (w 0x4c21a5cdb50379 0x158a098c0050012 0x1cb21f2c6f70f32 0xab220ac4d901d2) (w 0x182c62044bf8482 0x16dc1b18b2e89bf 0xa6c51a452d8456 0x1804658429b9566))) (q (q (w 0x183646e87988afb 0x16742c746ed8ab6 0x1bb636486ec8de7 0x1afa067c0cf0359) (w 0x1da60df872b8e02 0xe23bdc95f0ff9 0x99c53640398802 0x158c3b6845c8803)) (q (w 0x139c34d476d88fe 0x16545ad824d0796 0x1b8469b47818b76 0x124c5e647a98df6) (w 0x286a3d6c5fd1566 0x37ca48cc3fb07ea 0xb4446149598d96 0x60e0c185209187)))) (q (q (q (w 0x209a4c5cbfd1101 0x259c28b4a7f83b2 0x2cbe24188109577 0x20424cdc99b08e1) (w 0x12745424bbd80e6 0x220c299819c950b 0xb7c4444cd58a52 0x37dc241845a9a47)) (q (w 0x44c3964d419022 0x2ff4297815902aa 0x259c4a485110a2e 0x556261876f0ee2) (w 0x5661fc895b1689 0x288a297c49d0535 0x129c581495b8986 0xbd44a74db5895a))) (q (q (w 0x5940a88924929f 0x3876039845a924b 0x2172710c4c30a2d 0x1e2c28b4e2385ba) (w 0x38962d98b628f17 0x25ea718c57916bd 0x8ec23683cd00da 0x38e61dd81fc9c6f)) (q (w 0x7b40fc8bbd1091 0x144429985671062 0x259c26184a3143a 0x2a7443f8b450efe) (w 0x16cc44284fb09ea 0x2d04440888f16c6 0x1b8c5df80190c76 0x159a5dec93112d6))))) (q (q (q (q (w 0x2ddc5de4cd599aa 0x2d8c2ff85b30aee 0x25ac37180190c76 0x16525bbc931177e) (w 0x16cc2978a3517ce 0x103443f8d1b0146 0x2822051c1f3080a 0x13fc4138bfd022a)) (q (w 0x24c44b58bbf0032 0x14440518b42977b 0x33545de877f12ce 0x221c37184a309ea) (w 0x18ec5bb8579111e 0x25ac5df80190986 0x2e8c44240a39262 0x2f141e6859d0b66))) (q (q (w 0x1b443f846d08de 0x744408879b027a 0x2b2c4188567158a 0x1e1c3c1870111d6) (w 0x28c424811117fa 0x128c27f88270032 0x24c45df896b0dc6 0x38da051cb77110e)) (q (w 0x20425d1c4a30836 0x20c039885d1b6e 0x21fc559885512f6 0x128c2b381d11746) (w 0x13fc41380a31102 0x24c45df896b0dc6 0x2ef656288109747 0x6431d85471745)))) (q (q (q (w 0x25ac37180a31102 0x284a5d1c931177e 0x2e8c4248db11bee 0x1725d1c931177e) (w 0x33c420284451612 0x18ec442856b1746 0x22045bb88870032 0x25ac37184a30146)) (q (w 0x273443f8931177e 0x6431d8b770af2 0x2e74498896b177e 0x18ec37180a31102) (w 0x24c44b58bbf0032 0x28e0e3884880bb 0x6ea498c2b110b9 0x1aa4b5c7770e02))) (q (q (w 0x2c2623680d7009a 0x2122225c2df0895 0x20f44088887108e 0x2dde6888882908f) (w 0x1aca5d1c4df05c9 0x2d3602e8cb5169a 0x2dda3e5c7cb1115 0x26c6804bbf8e4a)) (q (w 0x9ee13d827f000a 0x2a6a5f3c5bf1699 0x32144d983cb1566 0x222c4a78860996b) (w 0x77c2958544929f 0x220c4188861104e 0x18242de8adc83bf 0x36b431a8a350c6e)))))) (q (q (q (q (q (w 0x17426f8af88a57 0x253e0b2894e8a8b 0x275c56ec4df0421 0x222a57cc05d0d6e) (w 0x101471049239246 0x5443c58a4299ab 0x212450881bc9a03 0x13ec5bb4d11907a)) (q (w 0x71c0fe4db792da 0x159c1fa83c711e6 0x93a71bc4fd07f6 0x4144d78873074e) (w 0xb94052820d000e 0x1b4164805d10ba 0x5cc194851e820b 0x28410883a90016))) (q (q (w 0x1efc443810505ba 0x23cc4c884fd1c6e 0xfd450d85e5078e 0x182c6088429080a) (w 0x1741fd83ff0c62 0x1c0468841059b6e 0x21cc3e183b50762 0x21742b589af0b9a)) (q (w 0x222c5ad82bf110a 0x26441648d8d0af2 0x1741ff86310bca 0xf1c6db88f300da) (w 0xfec50d8887080a 0x4144ba850107ea 0x25d45e78544849f 0x93c357869b057f)))) (q (q (q (w 0xffc318810512ea 0x30141fd805d1b6e 0xf1c1fa8db71096 0x93409f410580ba) (w 0x844316846313b6 0xcb415f887304f6 0x1794202869b070a 0x1ad41c989510c16)) (q (w 0x1384192851f0292 0x13d444384e700ba 0x109c082841b0796 0x20f40dd8848827f) (w 0x18ac237806d0396 0x147c0a48951027e 0xf2c27a805d09c2 0x222a09fc1050836))) (q (q (w 0x17342b5824f9846 0x221409f86f913be 0x101419288870aea 0x179427084e7084e) (w 0x41420d83cb12a2 0x70c0fe413f80ba 0x159c51e846f033e 0x1ad409f8975093a)) (q (w 0xf2c270851f09ce 0x4fe02e81050836 0x28f40cf81c503f9 0x139c35a89750ace) (w 0x276c50941c580ba 0xc9644389b110e6 0x2124194c94d104d 0x13d45b08325107a))))) (q (q (q (q (w 0x4fc1e68461038a 0x179428f83930292 0x139c4a884e10d6a 0x101402e81050796) (w 0x2dda09fc4270836 0x106c09f896d0dc6 0xeb41958650827f 0x7f40c1876b1256)) (q (w 0x3634644819f0c1e 0xf2c2b38a970cde 0x1484506818d167e 0x25b45bb84ff09ea) (w 0x60e09f805d020a 0x28342708b9709a9 0x4fc02e81050a36 0x29f43f641c58306))) (q (q (w 0x60c0e28975093a 0x25ec413413f827e 0x2645678849147a 0x159c0e8806d0136) (w 0x26e4ba849d00ba 0x11340fb8c4b0c69 0x60e1e585070c12 0x209c051c97b0145)) (q (w 0x2a0c04d818309ee 0x11b4036823b079a 0x41402e856703a2 0xf2a04dc975093a) (w 0x127427a8a83046a 0x363415e8e008307 0x139c6b482bf133e 0x2acc14d86090796)))) (q (q (q (w 0x11b429585b30f5a 0x26c0c1813f1506 0x8420e2c05d020a 0x36343298ddd064e) (w 0x164c2cc8579049a 0x36ea11acd690b66 0x217466082bd93aa 0x21cc004827f058e)) (q (w 0xe042b48591019a 0x37742f2862d05d2 0x2a5c329864f0726 0x35a4443805d1b1a) (w 0x31bc1528920864b 0x2dac1b088731a52 0x15ec344861700ba 0x377435d438586a2))) (q (q (w 0x1d041c282110c16 0x165457282130f0e 0xc942bc888b0f02 0x35a411a83cd08ca) (w 0x2f3409f88810b66 0x1384273805d0926 0x182c4a843859366 0x5c606444d80ba)) (q (w 0x2b945d5816702d2 0x25243eb837d17fa 0x99c3e187bd0dce 0x17434e88731276) (w 0x221c445856b0986 0x252c2774461910a 0x11964eb821088c7 0x17434d85bf0c56)))))))))) (q (q (q (q (q (q (w 0x11841d381de8b23 0x77e1c9888b00ba 0x20f4424894f10e5 0x77c42e83bb0766) (w 0x94c1b286330bca 0xd44344832d0422 0x11342c886990d6a 0x2f34239813f1102)) (q (w 0x139c26b849316c2 0x60c0e283851366 0x193c04d805d020a 0x139c27083850aea) (w 0x71424989b3179a 0x2efa04dc05d0136 0x1b40514183889e 0x209c234846d079a))) (q (q (w 0x60c2b381d109fe 0x26c5bb896d09ea 0x161415580be8137 0x42c00b8e15032e) (w 0x186413382690222 0x2b9428b85110c3e 0x1e3c2e685d317fa 0x1bc447589d30f0a)) (q (w 0x130c3ee87d90fb6 0x130c2b589c30ad6 0x11140e88a971116 0x302c3718567104e) (w 0x2ddc444840309fe 0x2204408840500ba 0x1aea051c09b027e 0x18c434a85bf1746)))) (q (q (q (w 0x17424986090a56 0x18b435840bf827e 0x4fc2198ad900ba 0x41405f83cb09ce) (w 0x193c23041838136 0x16fc0c186330bca 0xe9c1d483ab0422 0x220402e81ab0726)) (q (w 0x1b3c02686890aea 0x135c09f8433000a 0xf2c27484e109ce 0x26c08282a5017e) (w 0x212463a8a068307 0x60c10188310d7a 0x2b6444183e908e6 0x10cc3718827000a))) (q (q (w 0x220405180bf16c2 0x41404d8885027e 0x2b6a051c5c9054a 0x25d44b685f9093a) (w 0x1742e480a3017f 0x28e04d813f020a 0xf2c4b684f516ed 0x41402e841d179a)) (q (w 0x18642e641838136 0x23ac4e983cd0b06 0x13bc03687831336 0xeec42481110f36) (w 0x2a5c44584c30ad6 0x209c56c844503a2 0x13fc60586e30ace 0x101402e8b771112))))) (q (q (q (q (w 0x26c442813f1102 0x221c051885d020a 0x1a5445641978306 0xeec318821103fa) (w 0x4b430482d905ba 0x127427f86e30ace 0x2174082813f00ba 0x65c0c188870146)) (q (w 0x2b646038432825b 0x41404d813f00ba 0x20c20d5c1970306 0x212410086bd034a) (w 0x1b3c1dd88271106 0x13e42198005009a 0x11cc45c849309d2 0x22040cb812d0356))) (q (q (w 0x28c42e809b027e 0x60c05f8183110e 0x26c09f810500ba 0x2fe24e8bbe8147) (w 0x139c6b482bf0d69 0xe1455986090796 0x41402e897516ee 0x674424412d8146)) (q (w 0xc0a0cbc15b02ca 0x17435a819d874e 0x130c0cb89688357 0x21720e2c1ab10e6) (w 0x65c18683b713b6 0x25f42f2888710e6 0xe4c27086530656 0xf340e2888b0d6a)))) (q (q (q (w 0x12742b3805308de 0xf24219800912da 0x13dc0c1813f1102 0x4b427a809b080a) (w 0x1ad41c084e700ba 0xf340e2888b0ca6 0x14c24e846f0ace 0x60c219896d1102)) (q (w 0x139c27084f509ee 0x101409f805d0792 0x1720e2c12d0136 0x11920efc96d159e) (w 0x18c42db81df05b2 0x127451e84450c6a 0x41402e896d0a0e 0x71409680a30136))) (q (q (w 0x22746dd854e820b 0x130c0ad896883bf 0x20c40b289628403 0x806261820112d2) (w 0x714096844f017d 0x6741008872817f 0x222c34a8593079a 0x2a5c35886b70af2)) (q (w 0x60c37184451102 0x41427f80bf0ace 0x26c20280a3025a 0x220204dc05d027e) (w 0x5240a880a3926a 0x2a5c3cd888a817f 0x106c222806d1102 0x25341e6846911e6)))))) (q (q (q (w 0x20c44248827017e 0x74402e84f50dc6 0x159c0fd81f903e6 0xf2428341058136) (w 0x27bc5e5412d878a 0x60e06388f2827f 0x6761e58dc307ea 0x10144ed844b10b9)) (q (w 0x1794065851b00d6 0x299c1e6832880d7 0xe8c4398e1700d6 0x139c27086b50726) (w 0x4fc3058211033a 0xe40968bcd110e 0x4144b688491bb2 0x7cc0e8805d1ab6))) (w 0x26c2b381fb03f2 0x197 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,136905372737650),(18,9187577560622870315190),(21,31132422646971391524675598),(22,75264598406563865749192872),(26,74961887142613322904313953),(28,92369178402950),(30,85771571437601),(40,114363102224523),(46,2064513),(51,1085496716772851885),(52,61661120465599488792330378),(53,22016511348725000961170474700252931775094564806682),(68,96217066512527),(75,96217938935951),(77,13892714625),(81,113813212053594),(84,927837191354318991),(85,100066162573463),(93,94909975052706117683920943),(94,1035941174596657182),(95,932357824888152091),(100,4243124977508542398470),(101,1040455222941048961),(102,102266997989522),(103,63173310847861194681909393),(106,594274089419844137426158207116),(111,1058470171944280203),(112,157785422086166),(118,9150620989088540393569),(125,1139544858627047580),(126,596758131924656327539518218446),(151,936862532081139847),(152,86871620378763),(153,13577312604388663763017),(155,1585335794821406800),(158,10551893412126692392977),(160,5903665253400882323595),(161,264946674421302480245042307086),(170,829454586296168440444766887961),(172,4243215057747964452878),(182,119857237205085),(184,842258351462817825),(189,139104597016685),(191,8523328107792261324935),(193,7822351841239246315665),(197,981886983952629915),(198,123709286916303),(203,1013398432951787547),(209,55616380669045303061651592),(213,9002853369621467234433),(220,1288047087694594070),(221,1288047087694594062),(222,1288047087694561294),(223,1288046537603203086),(233,86871888822305),(238,1585329197751197713),(239,52176945458194211648724393209652174875),(240,9187564042676491477199),(241,123155504037921),(255,12766200861180406939674),(258,911232676960712175905661231149),(260,222104838832168),(268,13208413748962376736809),(275,1121523314097250473),(282,626472924513770033903904112838),(283,599234011486632664189098901639),(284,128106460790951),(285,1085491219147604166),(295,15168348274),(298,136355885154456),(300,128103306305670),(309,13355924648406880313355),(310,17531121683048928624328710),(317,8634112168222302503083),(320,9298240006267967193133),(327,128452353101016640017219596),(332,936862535235281035),(333,1121528813870252205),(337,71333560125763489681875089),(347,927828394320977935),(348,71335294263840300300902575),(349,12322785372643577421855),(350,13392818115662571782191),(351,8892339564206429249665),(371,309517351981630540618521722909),(381,17531416866987303042629638),(387,601694174053453080856019460127),(397,106390194929469433955590176),(402,338961783836348441060619930517757731389569),(405,16980025523),(407,1094498968963309715),(408,1121523863249158325),(419,10551803340134145040398),(421,14508844018487257410486286),(429,1058472370161983627),(437,1121530463137374361),(451,851278747542053002),(471,623978908407807981102010941588),(481,220457719136328),(488,86871888371745),(494,12619041175976452669512),(498,1292603468309725216),(500,15436669062),(501,1053962723422486667),(508,1504258905759932430),(510,132506990485680),(512,4722848400468722704410),(513,131951059410991),(522,28110587807869520008265734),(523,32039412254177976394006534),(524,67797402372312750923445173886997069834),(534,626472622208528154501192302766),(536,1053957225595887754),(556,1504246261309063238),(557,1504246261309063182),(558,1504246261309030414),(559,1504245711217672206),(561,19260915734),(562,139104060014760),(584,9335147004664445804751),(587,316946806048744545341571121166),(594,123709286916241),(596,132506252378321),(597,130304208887976),(600,13651108587333000847410),(603,8855446075509857976462),(607,11142090152090762821673),(612,12619095225769587802182),(623,1139543210836074669),(630,22951903302),(631,22951903254),(632,22951804950),(633,188021991850006),(648,1558296054712647754),(649,1558296054712647706),(650,1558296054712582170),(651,1558295504352788506),(662,72846303851798961763590289),(663,9187564043226247192749),(672,37480131907821365445066780),(673,563013731606028348),(674,8892267496166762283137),(675,133056813555917),(676,309514329630138465305336471574),(677,517967839324684310),(678,38688983890906357032017937),(680,10551893420373096783897),(681,315282212633436186),(682,4722722284834474115089),(685,1585337444088905808),(686,4612122900030191558685),(687,1585337444088905760),(688,12987084341976316379168),(689,1585337444088807456),(702,9187564045425672847533),(711,13208337187767436369967),(725,8929278100440655380518),(727,109412029908191688335450154),(736,1085494518957547689),(737,4722830383870988599310),(738,623996742093032377856596467912),(741,63145347830456800377835441619514777626),(751,8670987641972487217325),(764,76473708761179823164465352),(771,1058458625931321514),(774,2891904),(776,76473561182725833286451372),(777,9298244509316563935374),(796,1085481871217631337),(820,36272091640008665385730100),(831,1139545409590984885),(832,9335169527061367193780),(833,1139547061408858324),(834,138554908754100),(860,916185046192999028430816895130),(863,3539072),(870,213856219643910),(871,1035941724151701638),(872,216055242899462),(873,218254266155014),(874,213308745809960),(875,34456525915544702910005266),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,13577366650333239574576),(880,3449143),(881,16711950540),(882,3514655),(883,3547451),(884,3449191),(885,216057524879400),(886,66526963794000),(889,13208918152119367163951),(891,3383583),(895,4427475311459307946008),(896,3547423),(901,3318049),(902,218256548134952),(903,220455571390504),(904,216059672625224),(905,3187043),(906,3187015),(907,120410416038027),(908,3186983),(910,3350823),(912,2990435),(913,1040445877025054862),(914,123709286916174),(916,4722722293080878473238),(917,2351232),(918,3099395317538511470598),(920,168778524885032),(921,1666430276136091730),(923,4722911475602852986905),(924,18136064257745605194104854),(925,16926990832651539683917838),(926,1400676665629884454),(927,1292563332980850710),(928,3547447),(929,2103172047373022330904),(932,37783396492986988307562525),(933,576493741612089370),(935,38689869415704834284453910),(936,14020088512500852293692),(939,1288059732145463322),(940,218258695880776),(941,17833685210871661313736710),(942,222656742391880),(943,27808651491856696322809878),(944,68725987041312),(945,436887648842498073),(946,224306009833544),(947,70373442248735),(948,576477796478664718),(950,38689795628721391211380750),(953,3481935),(954,3514703),(956,186372858675272),(957,3121280),(958,3383639),(962,3514711),(964,15237947467413754445915),(965,1292583126337929242),(966,3039579),(967,3514715),(969,222108463186019),(971,76171255940846431783051471),(974,3514721),(975,1396146674501828639),(976,119855156830240),(977,11585118278274758623261),(980,1292563883072208927),(981,11585073225236054728730),(988,102261762416683),(989,114363102093451),(991,123709018071197),(996,37480832969660159670714408),(997,1099002568523808882),(999,563012083009585200),(1000,76473708761179823500034248),(1002,3416435),(1003,3449203),(1011,36573880323514957748928556),(1013,3449209),(1015,34456525915544701768908806),(1016,120410281820299),(1018,563016481593065532),(1019,11585118260681968443421),(1020,4722911480553876881456),(1021,3383659),(1022,3408000),(1023,3440768),(1024,3473536),(1025,576523981134979151),(1026,1035948324778795213),(1027,66526963695648),(1028,1094503917571096749),(1029,133605360877715),(1030,6715398548333900587023),(1031,708167595791243854139286085654),(1033,188021991727135),(1034,8080619775119389679770),(1038,9298140877039728304144),(1039,9298275991627162722397),(1041,100065758928919),(1042,837756402310529047),(1044,1670861853187981326),(1045,711654509138894875),(1049,1499182),(1050,981870484633411611),(1051,1135030266030686301),(1052,9150670557278186627245),(1054,123155906691105),(1055,76473450479738993235148974),(1056,1531950),(1057,132503232192687),(1059,579423644061276083556872224815),(1061,1085484072322023622),(1066,15436726343),(1069,1288047087694594073),(1082,12987084357369814319133),(1085,138548934877277),(1098,100954161410918088182415374),(1101,133605830647955),(1103,9298276025712023183453),(1104,9298140900131283918875),(1106,15828396409512551776278),(1108,129206173802669),(1111,1085496717980573866),(1112,1067473521968685215),(1113,71032730817082911062605962),(1114,95667176218673),(1115,12322934001327489499206),(1116,14228791499),(1117,113813010628689),(1118,113813011112078),(1119,1612398074985767010),(1120,85770296074299),(1121,11142342353119804121105),(1122,62871780463815627174445190),(1123,10551947470165694996502),(1124,1058459725644046478),(1125,932357836364963985),(1126,8264979067335235330075),(1127,1094503917638443206),(1128,1693419988130340967),(1129,2892063),(1130,3506304),(1131,2842752),(1132,1585333595798208592),(1133,576478346570022926),(1134,3383424),(1135,70376865202232),(1136,129207314825423),(1137,1094503367010066638),(1138,70375254392864),(1139,37783396502006285545832488),(1140,70376865300536),(1141,3481959),(1142,4722884455657577693222),(1143,66528239034471),(1144,9150666051479267770566),(1145,116562125701262),(1146,1135037413930442924),(1147,116562259992721),(1148,1089994819580362912),(1149,129758144512043),(1150,11142297321521979711530),(1151,576491542320398358),(1152,14206428078128464511811598),(1153,114363101986887),(1154,932355637073027214),(1155,87420973473870),(1156,10551947470165694996494),(1157,11142315338119512449038),(1158,1094477525801844870),(1159,1013423728900579470),(1160,3501628076212217737214886696519013108675723278),(1161,14020088512500382261301),(1162,8523332624586430890122),(1163,14508844018487257410519054),(1164,129207314800841),(1165,1139543212648366288),(1166,123709756276890),(1167,29017651170518961222123548),(1169,1139547609016713330),(1170,851248505401106459),(1171,55314591967526261657600136),(1172,9335137998015349260457),(1174,8744693534779314937998),(1175,3416379),(1176,1360182748199043086),(1177,123708950970521),(1178,120410416455834),(1179,3481903),(1180,15101141152),(1182,12322934001327489499150),(1183,16980475965),(1184,120410080534662),(1185,120407194820742),(1186,1697887849535553558),(1187,1013430326910402720),(1188,3449175),(1189,2810143),(1190,315269568182566937),(1192,16980476117),(1193,4722830383871055749134),(1194,3547439),(1195,15975344268833882234894),(1196,4169401059852140404761),(1197,576523980396781594),(1198,8633913996085943459883),(1199,3416445),(1200,213310893555784),(1202,1139547611231699122),(1203,3416411),(1205,1508723469435748366),(1206,16644964481),(1207,132506252320928),(1208,23879015370781403396653070),(1209,13577731441903123890273),(1210,16644833409),(1211,1085494517078286505),(1212,2941271),(1213,315269568182558734),(1214,139104530301141),(1215,120410617798795),(1216,16241090643),(1217,16242131027),(1218,13208413754460270542886),(1219,8633787858466026315806),(1220,23878056036510077672480790),(1221,188031119024150),(1222,132505111175335),(1223,129207314407563),(1224,16174882992),(1225,3481969),(1226,1040445877024571527),(1227,94905289007684416478355482),(1228,120410080493651),(1230,9298244509318241452204),(1232,576527280341049400),(1233,113812742193233),(1234,13826056326),(1235,1918659564040838266886),(1236,32340684347767820887670790),(1237,11142315338119445266446),(1238,13651153631026661179442),(1240,120410617634975),(1241,132505379938511),(1242,13872496542762679066649),(1243,13208332681418425950255),(1244,129207784136843),(1245,1058466322848465038),(1246,129207784038539),(1247,111225640025575111036100625),(1248,1139543212648317098),(1250,16980541501),(1251,16979501117),(1252,139104597450987),(1253,136355885498548),(1254,1121528813870399694),(1255,16980082805),(1256,120410617634963),(1257,3481963),(1259,16980476085),(1260,109411771653779054783848495),(1261,32644945066126123295170586),(1262,16980541549),(1263,3416427),(1264,133605361361098),(1265,134706416476306),(1266,1085481323139809415),(1267,1585329197751205905),(1268,623997044324487282064853745838),(1269,111833718681880553656836146),(1270,4722848401019082522671),(1272,16443343048),(1273,1612416766616289350),(1274,1058466323049865370),(1275,14228750535),(1276,93700311349817185785012246),(1277,14020088508102268911676),(1278,128658296430691),(1279,129755929460842),(1280,136349642858551),(1281,15839232124),(1282,12617482349),(1284,1302582),(1285,1433630),(1286,14698496147),(1287,14698586314),(1288,100066162573335),(1289,1302574),(1290,129207314784410),(1291,1914089222441615402),(1292,133605361361050),(1293,1058466322915647686),(1294,4243215057747897303054),(1295,68727597850680),(1296,70375254491168),(1297,576511335945879578),(1298,563003285842837578),(1299,3357685767219580559378),(1300,1099011915513651410),(1301,1053962723422486732),(1302,130304812941480),(1303,7505387856700126030729720984199195),(1304,8671010166567827783815),(1305,13356005721448725102666),(1306,1121528813870252208),(1307,4722803376018663145494),(1308,3357681261970483920902),(1309,563012083009781840),(1310,15101165721),(1311,38689205256323997699883030),(1312,10551803340134145040406),(1313,10551947467966671740957),(1314,12765709902292852490266),(1315,1139539913509396685),(1316,1139539913509298381),(1317,9335174031210079281335),(1318,1540284404378034201),(1319,576478346570055702),(1320,4722722284834474082321),(1321,13577312604388730871887),(1322,103366958016199327614058502),(1323,1085494518957400233),(1324,12987052816778052313120),(1325,1058470171273437386),(1326,133605831123122),(1327,4722776342873476685846),(1328,113260301246479),(1329,576493741612023834),(1330,576529479565672540),(1331,8634058125577939419334),(1332,129206173646947),(1333,837765199746654355),(1334,576493191252230170),(1335,1058459725509836934),(1336,576527276448301081),(1337,557125611892137604671543001222),(1338,113813010128967),(1339,114363102478471),(1340,62128917282895),(1341,1139544862251368657),(1342,1085491219147604103),(1343,83565098557457),(1344,1950088878576943126),(1345,1035942277397692616),(1346,7261726632733180496448369571192930),(1347,931043344366755122988932989012),(1348,1139544862251368652),(1349,13208413754460270772294),(1350,1121523315976364201),(1351,1121529913046130869),(1352,8966176093294126809288),(1353,1044962122311254216),(1354,1040455772629491847),(1355,139104933011692),(1356,94904624852840169098043423),(1357,1058472370229600461),(1358,8671005666267071373512),(1359,129207314825421),(1360,76473745663680668939780263),(1361,1121529911972389045),(1362,12765561280205473407007),(1363,9298276039463033012434),(1364,3357681263619953197062),(1365,27506124898062205689487366),(1366,8707921672962785788108),(1367,576514084792041504),(1368,12322934004627232383050),(1369,1121528814205984976),(1370,10551893412126692425745),(1371,15090724699382107717642),(1372,3099408830539973672970),(1373,1878051077896093722),(1374,109416679050727388246532170),(1375,14631461015),(1376,195164521971718),(1377,123709018054801),(1378,123708816728209),(1379,8458366497383761163934009743867930),(1380,720663361888641039),(1381,1288079523287638041),(1382,1715904447336759322),(1383,76473450461714700194660496),(1384,14698102867),(1385,14697521179),(1386,134156727894234),(1387,132506251952281),(1388,8486439136441965019275),(1390,9335137983169123745960),(1391,7708172398800220013494626989596701),(1392,76171292834334579537576138),(1393,9298240006267967471818),(1394,188024206614598),(1395,91819019985034),(1396,36271648783040158756298792),(1397,76473450479738995181469900),(1398,3911169165215450349574),(1399,4243237584543737929807),(1400,1058466322848006215),(1401,129207314809039),(1402,1288046537603227665),(1403,111225787599529900205940815),(1404,1085497266528387201),(1405,9335174029561348923596),(1406,14698561563),(1407,14698496027),(1408,14697455643),(1409,1139547610761756872),(1410,76171182131347190535807180),(1411,139104396075189),(1412,586846450401634976841080094856),(1413,931039717589282765553613455432),(1414,132503232192657),(1415,139104865894636),(1416,114852565094406983399596124),(1417,1085494518957547718),(1418,1666456664482406450),(1419,132506990485703),(1420,76171477315286115515269330),(1421,1094504467595583690),(1422,1139544311555596466),(1423,1504253408134668358),(1424,120410617405597),(1425,1139514621117661341),(1426,986374640459923590),(1427,1085496717980950733),(1428,62871706699349633019265160),(1429,198465338834984),(1430,136351656902713),(1431,79172421165135),(1432,1058470171944501387),(1433,129207784661131),(1434,127008761258150),(1435,139104060137627),(1436,128457260727661745998151750),(1437,139104396075209),(1438,63475173277808086433841299),(1439,133055605539018),(1440,133056679338189),(1441,132506252378272),(1442,1540294301392265295),(1443,13577366650333038387277),(1444,9298244509318174744777),(1445,8929278094398979686604),(1446,9187577556771357917313),(1447,8560329705972183711912),(1448,139104597450957),(1449,1058466323184050376),(1450,1085496718383489169),(1451,1085496717980852429),(1452,1121528812594897041),(1453,1121523315976560841),(1454,12987016787981905813536),(1455,127558852821198),(1456,16711778457),(1457,1121528814138884321),(1458,133605360902291),(1459,1139547610493149365),(1460,139104597008565),(1461,139104932552885),(1462,576524531696156754),(1463,1612416766616059942),(1464,139104060022941),(1465,139103992914077),(1466,136901614297260),(1467,16107962497),(1468,569514684466311517818929283094),(1469,27808651527885493341773846),(1470,9335137998015416770772),(1471,139100905865373),(1472,4237642543515028428393852329292736487647207468),(1473,72544182901672625974927402),(1474,1135039612953878729),(1475,16980541613),(1476,10551803352778528759833),(1477,130306826453197),(1478,2974049),(1479,1121529911972421813),(1480,53199119357155448965939336),(1481,9335169527061702738093),(1482,9335174031211086119112),(1483,76473745663681217957617864),(1484,126457797533898),(1485,129207314849999),(1486,133055605498061),(1487,1058462474557808840),(1488,8670987639222433071242),(1490,73446966471072129072193565),(1491,932325396946477190),(1492,113809252556943),(1494,1103511116020621519),(1495,9335174029561348849864),(1496,13651153627726985224245),(1497,9335169527061300281544),(1498,1058470171206344843),(1499,1288059732145463310),(1500,86867525984283),(1501,127006881923177),(1502,123708816728080),(1504,1121529913046376658),(1505,1094495119531794579),(1506,9298244509318241714379),(1507,1058460275534569670),(1508,76171514199766512648708300),(1510,139104396075212),(1511,1121528812326559913),(1512,11142887295272188502030),(1513,16644833485),(1514,10551947470167238508575),(1515,136355080044756),(1516,851282596369686674),(1517,71335294236807155785498762),(1518,7626502961104250170341420549374024),(1519,9298244509316631068777),(1520,12987052816778924777545),(1521,113808983597127),(1522,1040445326933483655),(1523,75264635367615904592912513),(1524,1040455772629557383),(1525,1044962120431968425),(1526,1117024664487215302),(1527,12322934004626023915534),(1528,1139547061408899277),(1529,56221839815635784063762582),(1530,100067437764751),(1531,130306356682952),(1532,1121530463137489065),(1533,936862535436583047),(1534,188024206614550),(1535,5903674262249538740366),(1536,12322888965331215573009),(1537,986402131471908998),(1538,1139543211507310793),(1539,1139547611097333965),(1540,1053962723154034888),(1541,136904298864847),(1542,205060126621702),(1543,9298280542513306992820),(1545,12765583798204147130397),(1546,74962367014719950362837190),(1547,116008611299462),(1548,1094503917571096746),(1549,579421832554398342737652990090),(1550,114852675792881974466011165),(1551,1842004685268148230),(1552,1824007878944710662),(1553,16309305557),(1554,133606435250389),(1555,932356186829086859),(1556,14631461010),(1557,131955220553820),(1558,32039412254177976394047494),(1559,1044962122311000233),(1560,123708950970513),(1561,123705595469969),(1562,896306371543924372040243961903),(1563,846764701413171340),(1564,9298276039463032791218),(1565,1040455772965290188),(1566,1094503917571129548),(1567,1121529913046163637),(1568,1085497266528559277),(1569,94905289007702009469853725),(1570,1040448076048335047),(1571,8523382166934332694682),(1572,127008761233447),(1574,1085497266528444559),(1575,109412398870107956041179215),(1576,8265082710607321956496),(1577,8966135548799832473746),(1578,114852675792886373519163437),(1579,6125438744705404038538038238920710),(1580,8523413684433464967302),(1581,8892339564757392293904),(1582,1040445877024710791),(1583,127007486189734),(1584,1612398074918617126),(1585,31131758528153741401669642),(1586,13651113095329869160503),(1587,129204025663563),(1588,1612416766616289318),(1589,1878064824006098994),(1590,576487143736950822),(1591,11437499272096421175334),(1592,127008760782983),(1593,120410080534685),(1595,113808983597131),(1596,1094495119666118810),(1597,1121528813870399654),(1598,11585118260682304167978),(1599,9150404799263593086998),(1600,128108541304966),(1601,30829600828698431366184966),(1602,1121528814205788361),(1603,9335174031210683580598),(1604,139104597401805),(1605,129207784546474),(1606,1040455772562309254),(1607,1094503917571063974),(1608,15435685959),(1609,127008760971335),(1610,1139539913509036205),(1611,1085495068646342832),(1612,921139219441970303187357696050),(1613,224308023312483),(1614,76171182140359338062487722),(1615,8486321992267675230262),(1616,62870636635070971071570062),(1617,1085496717980590253),(1618,120410080518283),(1619,129207314391179),(1620,9298276039463032750258),(1621,13577348635934797389872),(1622,1085466478122467473),(1623,369339155211698246),(1624,1121528814205984944),(1625,7490215850328657715346),(1626,9187564045975697391823),(1627,1139544862318485692),(1628,139104932954293),(1629,132505379938449),(1630,120410617634973),(1631,139104596959389),(1632,13355929156955920621615),(1633,9298140884736309698590),(1634,133606435250377),(1635,1121523315976298665),(1636,8043735295270669844679),(1637,31132791689943105130586126),(1638,9187577560622870315189),(1639,8892398125847945208020),(1640,571983915489858026226276548746),(1641,1121524415823773900),(1642,1558357079218675738),(1643,1058466322915647630),(1644,1139544861982433437),(1645,1080981022584717456),(1646,8892344068353730928655),(1647,8634058125027780444298),(1648,123155906789409),(1649,139103993176252),(1650,8855364996965891448886),(1651,918845935957803149),(1652,129206643695786),(1653,7600878300365559554063),(1654,16980254908),(1655,15034065048),(1656,1121529363223503050),(1657,837756402579759239),(1658,8892375602350840471697),(1659,13208386729564038815782),(1660,129207314800794),(1661,224308023345251),(1662,1085494517279613073),(1663,13356577678601401155626),(1664,27506087995557513233948701),(1665,62871780468301630118969370),(1666,85768416796697),(1667,9150666051479267508390),(1668,8707921672960638042284),(1669,1139543212648112304),(1670,28455182449),(1671,9298240006267967209642),(1673,1058472370161959051),(1674,131955220553809),(1675,13355924648408021327914),(1676,9150404784419448447030),(1677,1035951623246528673),(1678,13872496542763753201720),(1679,120410080764061),(1680,111225787599529898527817745),(1681,97318524297328),(1682,6715191360210583502862),(1683,11437499272096421175318),(1684,75264524642109965081100456),(1685,1139547611231748280),(1686,69520835506141548071215146),(1687,1630414672786972714),(1688,1085495067438088337),(1689,563012083009732650),(1690,12322888955435275378719),(1691,1396146674501730335),(1692,1139544311555645621),(1693,11437247068317056942099),(1694,1819518574713471015),(1695,134705208270977),(1696,100952906644960378473758767),(1697,109412398870107956040917039),(1698,720662262378037309),(1699,1824026575072108616),(1700,1837537373954220104),(1701,222109000056931),(1702,10847144907794660253719),(1703,15089702393262884872232),(1704,1842038771873669164),(1705,13208337187768711438383),(1706,833266548458487961),(1707,114363102445583),(1708,133605361148051),(1709,1040445877024596103),(1710,1914089222441812010),(1711,129207314800787),(1712,1040455772562309263),(1713,1058466322915647623),(1714,1094503917571178700),(1715,1751932692720738310),(1716,1121530463808970936),(1717,9187573052624927580329),(1718,127008760971369),(1719,316950431165883833704062992415),(1720,1139539912234213546),(1721,1085496716705767594),(1722,1085496717511073962),(1723,1094498968896159890),(1724,136905372737745),(1725,1035951624051876045),(1726,1751930493697449994),(1727,792729752825872427),(1728,123709085573273),(1729,162181455118376),(1730,136905372737696),(1731,139104396075125),(1732,959370085461631116),(1733,15100747921),(1734,139104933011644),(1735,4722884429816101527578),(1736,14314948153214964662301),(1737,13356465085861937504303),(1738,891425031574052344718489354278),(1739,11437526291494759424041),(1740,6288294709540321106910483858055195),(1741,17833574498879822037737478),(1742,4722884455657577725994),(1743,3911169165217732329512),(1744,9335174032310597722319),(1745,9335174031210683621558),(1746,109411956121223638827786285),(1747,1823983689688825871),(1748,950361788171845811),(1749,139104530112700),(1750,1139543212648169648),(1751,132506251952273),(1752,132506251944081),(1753,132506251927697),(1754,9335174030111238922385),(1755,16107774081),(1756,129206173704365),(1757,11585037196439035723823),(1758,139104597409853),(1759,1139544311555612853),(1760,9335147005214604058805),(1762,936862535235256395),(1763,139104932561077),(1764,7600842271573506523158),(1765,1010267275345448851108805279782),(1766,72540862415688911043289126),(1767,123708950945937),(1768,5132046387553455102179950936555723),(1769,109415461452963107158966287),(1770,138553095626784),(1771,127558852329543),(1772,1085494517682217105),(1773,13208332681419029930031),(1774,1121528813870096557),(1775,4722803382066446860314),(1776,139104396075196),(1777,1121528812259319953),(1778,9335147007963584700620),(1779,109411771653780155100643355),(1780,9335174031210079535316),(1781,8707921672962383143112),(1782,70126220951324129169359015),(1783,47688366808428672603897123629693132814),(1784,188029843955803),(1785,4722803382063426953241),(1786,576522881220599840),(1787,113259361722383),(1788,9335137998015349203089),(1789,139100906021032),(1790,1085497268139008167),(1791,981884780364947479),(1793,1121528814205796521),(1794,316950131222090942203143397408),(1795,4722929496602325114972),(1796,134702188298408),(1797,981886983952621703),(1798,9297978721614216740896),(1799,28790276118),(1800,55617266144289887205113992),(1801,297137952068360558589661208616),(1804,9187564045425673101465),(1805,13651108582384392953911),(1806,12322785372643845726225),(1807,1824007880823758854),(1808,1558308699096301594),(1809,132503030800430),(1810,1121528814138876129),(1811,91277847339953085911261201),(1812,98967926169768),(1813,128105185681579),(1814,108203104088588605979025455),(1815,83569393541151),(1816,1089999768255258830),(1817,76473450479738993033724076),(1818,1058472371437559947),(1820,788218455946100880),(1821,14905478146905801613352),(1822,3874072990348069928984),(1825,1040455771018895529),(1826,34456636605016344422055954),(1828,12322934004627232382990),(1829,86871619936289),(1830,11142761248908380553254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33cc035820d0071 0x7e40f98873075a 0x2544305809b03f6 0x139c35a8393110e) (w 0x2b64219851f0292 0x2f3406585671a36 0x17427083c70792 0xb8c584410592da)) (q (w 0x2c10880910062 0x10cc08289d10746 0x2b645e686b50c16 0xf2427384e112a2) (w 0x346c04d81f9078e 0x32c2b3896d00ba 0xfd40c189908063 0x7ec4b680310a0e))) (q (q (w 0x2602018c09b0ace 0x35ec2228881152e 0x2524277805d1a36 0x2fc0e8885b0df6) (w 0x13d41e581f91062 0x7ec413811109f6 0xc404d81f31092 0xb1a018c5670196)) (q (w 0xe400d809505be 0x5244ed806b10ba 0x284200dc5e50a3e 0xffc4798b670126) (w 0x13b42778505079a 0x374201cc4b909c2 0x1ef44a480390036 0x2e6413d84050b9a)))) (q (q (q (w 0x21cc30485e516c2 0x15ac1d4839316d6 0xcac2ba89651116 0x35a444285fd110e) (w 0x84469f86b5057e 0x378c02e8af90c16 0xc44ba809b16ee 0x128424f8b768037)) (q (w 0x21fc00dc01b0136 0x179459c87828063 0x15ac1ea8aef168a 0x2b5201cc03116ee) (w 0xe4035c88b0cde 0xe64ba805d1102 0x3e406683ff0d35 0x19bc4b2864f172e))) (q (q (w 0x2fe6038c088137 0x2fc1e283c71695 0x221c2ba80390136 0x2ddc4ba801b00ba) (w 0x2f3201cc36f110a 0x25d402e8039180e 0x1a545a6403996ee 0x1742fe891b1c06)) (q (w 0x2f9a04dcb7712ea 0x2ddc4ba86310d2a 0x2204577806a8197 0x336018897500ba) (w 0x41612985450d69 0x1745bb89750d36 0x4b43378b4a825b 0x2fc1e3899107fe))))) (q (q (q (q (w 0x32c2f28609019a 0x21cc04d88870aea 0x6c02e88850072 0x34aa01ccb7712ea) (w 0x2d7c2bc866f020a 0xe42d98a351236 0x2ddc4ba801b00ba 0x26e00d8df68073)) (q (w 0x146a05fc3b110e5 0xe0435b40cb8972 0xe1c2f08846820b 0xa9402e86b70772) (w 0x147c440801b18a2 0xc3c00480f501f2 0xb2408288730626 0x1743168cb9152e))) (q (q (w 0xe41fd897516ee 0x97413389fe820b 0x92c1a781070696 0x1a5c424883d0422) (w 0x1adc35883b9052e 0x1743168cb90592 0xe41fd8c5116ee 0x2fc4ba81050036)) (q (w 0x22144ab8776820b 0x15e4206859508b6 0xe0c44085e1110e 0x84459b824b0a42) (w 0x11cc01886b7052e 0x18b465c8a970592 0x25d45bb862f00ba 0x6c01c83fb18a2)))) (q (q (q (w 0x1912096c10510c2 0x17842b4825d1052 0x22040a188871c66 0x19641d683bd18e6) (w 0xbd435b86b1052e 0x414430812d10e6 0x11cc018801b18a2 0x32e416482a507f6)) (q (w 0x2ddc3168a971116 0x2c3401c805d12ea 0x25d402e862d1972 0x172082c03916ee) (w 0x4b65bb89751b6a 0x33409fc9cd1109 0x1dbc4ef85cd0ad2 0x6c440840d08b6))) (q (q (w 0x2f3444384730062 0x4b42f2805d094e 0x28ac01c8b7712ea 0x32ec25384e1179a) (w 0xe45bb801b00ba 0x1ac434a8632819b 0x41406684b30892 0x2ddc4ba801b00ba)) (q (w 0x4fa066c03907f6 0x221c01885e515de 0x129c5e68a2b1102 0x139c327888b0036) (w 0x2ddc01c8cbb09c2 0x32ec4a8805d12ea 0x4165bb805d0072 0x15e42ba83250469)))))) (q (q (q (q (q (w 0x139c2708bcd020a 0x1b404d8cbb094e 0x2ddc4ba805d019a 0x8c192409b8072) (w 0x15e42ba823507ce 0x41427384e1179a 0x6c02e8cbb094e 0x2ddc01c83fb12ea)) (q (w 0xb7465c8210819b 0x2ddc4ba805d05b2 0x18cc34a8b50820b 0x3342598449020a) (w 0xe41fd809b10ba 0x6c02e897516ee 0x1744a88b428073 0x38c204dc0390aca))) (q (q (w 0x1a2066c01b0c76 0xc3407a83ad0012 0x1ad41db83b30656 0x12bc066888b0ca6) (w 0x13a4273862b0c16 0x17f42b28b4309c2 0xe4251809b00ba 0x15946118b42819b)) (q (w 0x17f406685750072 0x222a082c05d0136 0x334442810515de 0x2d0c2708a2b1102) (w 0x17942fe8031110e 0x128c00d805d0136 0x221204dc0390aca 0x17943158aef16be)))) (q (q (q (w 0x2f3444380310036 0x2c3c01c84a300ba 0x2f342bc8a2b1102 0x128c00d805d09ea) (w 0xe2066c0391116 0x138406641058952 0xaf443940cd820a 0x308c2b483810b9a)) (q (w 0xe4c206865305d2 0x28ac35a85e51102 0x139c270897d110e 0xc40668b43179a) (w 0x128c2b2809b10ba 0x26e01c801b00ba 0x1b9c439819706f5 0x15a42e687c30702))) (q (q (w 0x103404d85671846 0xc400d8a2b1102 0xe4c4be85e5110e 0x139c32982e90d6a) (w 0xe402e83c9179a 0x45443040cd89c2 0xb8c0d54105904e 0x84444285b70c6e)) (q (w 0x179430583a315de 0x65c4398b0f0d6a 0x139c3bf89670a2e 0x103404d856709ee) (w 0x222c26188870062 0x2f345158881019a 0x17400d83c909c2 0x276a096c03909ea))))) (q (q (q (q (w 0xe4c1d88873032e 0x139c58786b50bca 0x221c206809b0ace 0xf342cd822d10ba) (w 0x2ff4082857915ca 0x4b45a2888509ee 0x2204066888b0062 0x6c2708bcd1456)) (q (w 0xf2401c84f500ba 0xa34143837c819b 0x2bbc2f28b0e825b 0x1744428b4b1102) (w 0x4fe443801b10fe 0x2f3409f85791875 0x33400d805d17e2 0xe4371813f9116))) (q (q (w 0x4fc04d805d180e 0x1742bd87d0827f 0x4fc31d8019019a 0x50e1ff80390136) (w 0x50c44285b715b9 0x17435b89d70136 0xaa0a1c09b0c62 0x84c39d402b87aa)) (q (w 0x21fc01588850b32 0xf2c1fa83ff0036 0x4145968861019a 0x4fc31d8019147a) (w 0xb244c840198072 0x209c1dc80188307 0x182442e8039147a 0x215200cc05d0286)))) (q (q (q (w 0x26244bd82130b32 0x21fc00c88490222 0x26c2b381d10036 0x3341e583f507fe) (w 0x182451e882710ba 0x6601c805d0286 0x65e6fb8db114c1 0x21740cb81830031)) (q (w 0x182406683cb0036 0x6601c805d0286 0x19dc35a83a91c71 0x33d44c882dd0422) (w 0x28f41e583ff0032 0x3340a1860b0c12 0x26c2b3813f00ba 0x44450540198072))) (q (q (w 0xecc46388728137 0xedc42487011422 0x17341dd81d10f86 0x179422485690ace) (w 0xf2c27f8a971bd2 0x646db896d09ea 0x336284805d0072 0x2b2c4188b7f0d69)) (q (w 0x644b684ff104e 0x1a54505805d0072 0x25b400d8cc716be 0x2154657413f8032) (w 0x60e206801b0287 0xa1c00880e704d9 0xfc2a585d3145e 0x15ac1ea8aef0b12))))))) (q (q (q (q (q (q (w 0x23ac3b988ab112a 0x145c3ea878313a6 0x130c277877f12ce 0x2bbc4424197881a) (w 0x4fc0c181970c3e 0x6c27787870e02 0x130c2e48579054a 0x6420680cd1116)) (q (w 0x25b427f88270136 0x159a04dc0190072 0x4fe0f980cd894a 0x259c0aa816b0a2d) (w 0x32bc37a876f079e 0x9a424186d308b6 0x2e0c6fb881104ce 0x172421a801b1112))) (q (q (w 0x130c04d885d081a 0x212409f81130216 0xf2c27f88270222 0x644b684f51b6e) (w 0x64444410b8072 0x1a5449286b48227 0x1a741da8b5f1092 0x17400c896d0036)) (q (w 0x26c42e826710e6 0x145c2e4863b0af2 0x42c277877f12ce 0x29820aac40d0986) (w 0x187c5c1845b027e 0x644b684f50036 0x5542e888890072 0x13bc3c1877313a6)))) (q (q (q (w 0x172400c84c30216 0x42e04d885d081a 0x212409f8d410225 0x1f0438087750aa2) (w 0x159c2e681d10f86 0x37a42f284490ad2 0x6c085888b152e 0x13d41e584ff104e)) (q (w 0xe400c8db712da 0x2174206850900ba 0x292c445410b8136 0x99c50e886110e6) (w 0x100c5c18df70056 0x13fc413801b00ba 0x2174206803912da 0x22142e485750136))) (q (q (w 0x25c2015c0190216 0x74c4248a6102a2 0xac562813f1062 0x13d41e584ff0036) (w 0x26c42e840d1b6e 0x25b4085888507aa 0x6e2015c0190072 0x12e40a484ef1296)) (q (w 0x26e2228b8b0a42 0xf34085c59310a9 0x13fc413801b129a 0x23e40e885c90af2) (w 0x22042a386b10d2a 0x36dc27a83cb0056 0x6401c896d00ba 0xa41e684588227))))) (q (q (q (q (w 0x1ce43a682130ee6 0x82c17a87ab0076 0x2c241810510c2 0x20441dc8873075a) (w 0x7040e189b102fa 0x222c44484ff027e 0x275c59f8423080a 0x147c0cf81490726)) (q (w 0xf2c2a386b711f2 0x646db896d09ea 0x2122014c05d0072 0x147c0a480290226) (w 0x1ae2014c02b1102 0x1dfc4e987d50b26 0x209c08884ef0f06 0x1ac434a857909fe))) (q (q (w 0x36dc27a83cb0a8e 0x644b6805d0072 0x120c0858cae8077 0xec424813f1022) (w 0x146426a8007134a 0x1ac434a80290972 0x15e459f8547080a 0x25b427a83cb0036)) (q (w 0x22042e480391b6e 0x64444805d0056 0x112445885668053 0x25b427a83cb152e) (w 0x17401c80191b6e 0x2124088809a8077 0x11242b381d10076 0xac4408029152e)))) (q (q (q (w 0x13d41e584ff104e 0xe400c8db712da 0xbd42a5402980ba 0x21cc08288610ad2) (w 0x22141da83b916be 0x20446fb848302b2 0x6c1dd813f10ba 0x1a54445888909fe)) (q (w 0x2a5c5a088810d62 0x13d41e5805d0c06 0xa44438db712da 0x6e01c80190062) (w 0x2b2c57a8bbd1061 0x24945fe87870e02 0x220400d88490222 0x2a5c35b888b1682))) (q (q (w 0xc401488870c06 0x13fc27a88270796 0xe400c896d1b6e 0x218200cc05d0d3a) (w 0xbd4439401b9066 0xae1dd80a68053 0x20c2018c96b08b5 0x193c445403983ee)) (q (w 0x1760a481ba8077 0x220a04dc60b16e1 0x130c28940a79c96 0x44e00c88da8217) (w 0x6446e415580da 0x5ae00c8aae82b3 0x60e2ed84431559 0x65e32287d70ffd)))))) (q (q (q (q (q (w 0x18a40cec8dd0f99 0x2a4c1f98592833f 0x7061e985828357 0x23520e1c11109dd) (w 0x14cc5d241c58f0a 0x80600c8a6c83e7 0x259c101c0190ff9 0x8d600c88d4845b)) (q (w 0x13ca129c01911fd 0x1e14279426d838a 0xaf63bd86a884f7 0x8d215fc01916d9) (w 0x13ac22f43038f0a 0x1ff2187c775037e 0x20c0df432598d6 0x6fc22b84f28653))) (q (q (w 0x1dcc400434b8a2e 0xfce2508634870b 0xfd6047802f01b5 0x249a1ffca171001) (w 0x157a019c0330256 0x1b9411a44238a52 0x18da226c1b90897 0x129c06e44598b6e)) (q (w 0x64510446180ca 0xcb6196833089d7 0xaf2198c9d31001 0x24ca15ec5e70d86) (w 0x644a944f383e2 0x15160498cd68a57 0x11b4237841b1889 0x52450c454791ee)))) (q (q (q (w 0x153e23f85628a97 0x2b5a2c4c6410a2d 0x37842bc459183ee 0x165c5fa846e8b7f) (w 0x1866049846e8b2f 0x6ea1ffc40d07fd 0x108468f461f8e56 0x18b600c86be8c57)) (q (w 0x145a317c98303fd 0x2a2c4424697881a 0x3c13189a68d33 0x293c0dd837d0082) (w 0x1ff449788d50dca 0x11ec23b87648083 0x11ee00c88e488ef 0x1abe1ea8e0f11a9))) (q (q (w 0x299235cc0190ffd 0x28e427646bd8cb6 0x146c659851e8da7 0xcc619885d28de3) (w 0x2b942788dff1099 0x643b388488deb 0x1cee09088608e73 0x1afa3a6ce2f1105)) (q (w 0x64198476b9502 0x1dee00c89ec8edf 0x23523bfc2f514d9 0x175c13f47818d86) (w 0x9fe1638051052a 0x32d2163c01918d9 0xa4c2ee479b8bfe 0x8e413f47ad8d6e))))) (q (q (q (q (w 0x34c41f9846d08de 0x12841db82df012a 0x9fe39589088473 0x9de21582770bc5) (w 0x27221f9c5e71a5d 0x2cc2395c9b3175a 0x110c59447bd884e 0x1f460878a5e8f83)) (q (w 0x1f666d682571235 0x2eca3eec1f70acd 0x33a27bc4f709fa 0x19ec4fb40cf81a2) (w 0x23dc39140d18d36 0x1c8e041845e89fb 0x1fb609080e1176d 0x1f3a0cbc56b032d))) (q (q (w 0x6435747cf88fe 0x1ca600c87288d5f 0x2524414cad109dd 0x2b1437148478ffe) (w 0x67600c819c912b 0x12da223c44719cd 0x8d225bc46f0aca 0x2bdc44145659c1e)) (q (w 0x22ae661884e913b 0x338441e81750281 0x34c41e417583a2 0x22ac55740d383a2) (w 0x5946f781ba9157 0x35a427c836c915b 0x82c1078b590ce2 0x22c66bc829a86db)))) (q (q (q (w 0x28ca46ec48308b9 0x19cc6b448ff880a 0x12a4282436186c2 0x35a451a84e71322) (w 0xfb41f786229243 0x249e08a84f0924b 0x24ae0c68bfb1539 0x11ba367c0050d9d)) (q (w 0x159a49dc4710886 0x254237494b893a 0x253e25c84ec929b 0x22024abc49f1021) (w 0x221c442888b0962 0x22140cb888a92c7 0x2cd20cbc019110e 0x12e43f64969845e))) (q (q (w 0x19ee33d86b492d7 0x23e24a7c3d5129d 0x132c32944e789ce 0xa6446248f98cea) (w 0x2316580845e8533 0x20c442481d51021 0x193e337864e92db 0x22ba4bac13b0e99)) (q (w 0xf246f248af84e6 0x21d6362887492f7 0x108a296c2e30a59 0x1b2c2a744238d8a) (w 0xd636480348a9f 0xb9a1f5c97f07d5 0x6407642e78a66 0x13f61e384fc81db)))))))) (q (q (q (q (q (q (q (w 0xa6227bc4ff09ed 0x76c6f94299800a 0x25fe3618e068d8b 0x31fa3fcc6c70ff1) (w 0x24c23649818032 0x1a2401a4983893e 0x1b1e36389a0806b 0x1db22d5c0190b55)) (q (w 0x1b0435e476d8d96 0x1b063658df48d7b 0x256207ec49d01f9 0x646e441db83b6) (w 0x256600c8d2c8d97 0x2442183c019060d 0xdb447a491182ca 0x11b21b6ccb1146a))) (q (q (w 0x315245ec8bd17ee 0x1cbc16a48f58736 0x2f3451542d58e1a 0x159c5a184a309c2) (w 0x266e19582109313 0x1ab24cfc5b7185d 0x185455649a1959a 0x18d47158630934b)) (q (w 0x26be64585ff0306 0x63c0c5804b0359 0x62e1d781a68097 0xebe2db8dfd0b29) (w 0x145a4d8c35911d1 0x59434b49c391ae 0xd0c18b87ee8d2f 0x28b454b47ef868a)))) (q (q (q (w 0x26bc57549d19b1a 0x363414f8a9693ab 0xf961f281ba93b7 0x21ca455c8ab109d) (w 0x220443f88110a9a 0x245a2a6c8490032 0x64306491784ba 0x27b633b8cbe8c1b)) (q (w 0x13b2025c04b034d 0x27840c649ef87aa 0x178a4f0ca1b084e 0x161a4fbc5db0956) (w 0x1b4310846b079a 0x11cc2e188fd043a 0x188600c877e88d7 0x27fe29489c9111d))) (q (q (w 0x13ba503c3b91079 0xf44414a0b8972 0x285e2ff8e02807b 0x27dc50ec6731999) (w 0x158c23c8d48945b 0x46c4d34a4b8abe 0x842536c3570246 0x74a16bc2d705b6)) (q (w 0x5e448e42db874e 0x247e220891e9503 0x2ff24f8c93913e1 0x257c1014a8b8606) (w 0x1d2617a8748953b 0x2abe03a82d11995 0x20024adc01912b5 0x2b364758acb8032))))) (q (q (q (q (w 0x2b56400877308bd 0x155256cc40d08b5 0x20ba0eac1d50032 0x20d443b81511056) (w 0x6446b862e82a3 0xc3e372830e8aab 0x3192317c26714c5 0x1f5449787ab138e)) (q (w 0x20be16e89289057 0x154643f8551104d 0x20d61e68c1510a9 0x80c11a830f1575) (w 0x348246bc083081a 0x24a644488110806 0x271e132807b0b85 0x173255dc11b1a75))) (q (q (w 0x161221bc437087e 0x1eb256dc2490482 0xf243cd47ad8c0a 0x2b765cd89b28f37) (w 0x26ba44dc5731135 0x341444149af964e 0x327c4354aeb904e 0x2bd613388fc95df)) (q (w 0x24665cd89190795 0x18da57cc0190709 0x1ffc16486e90de6 0x1174444847312a6) (w 0xf5400c8af911ba 0x13440be89f48de7 0x2b520bec87f120e 0x202a3ffc0191922)))) (q (q (q (w 0x234043800b1286 0x1ffc638802a810f 0x5f4227806d010e 0xec4692402b880a) (w 0x642f18ba104ba 0x221404b885d00da 0x2c01080230b36 0x26f4015852309a2)) (q (w 0x1e144a7402b8ae6 0x1ffc20288d50a46 0x1b40e5802b110a 0x2042015c17d0032) (w 0x241c42e8a090de6 0x1c036809d011a 0x840118c8f110a 0x11f4554826c810f))) (q (q (w 0x1c7c137408d88be 0x58c6108165012f 0x170c4a987690506 0x21840b280be813b) (w 0x1afc380809d037e 0x744499409d8032 0x2fc6c580a8817f 0x21cc13f8111104e)) (q (w 0x27409088610762 0x212403685c9001a 0x323c442885d010e 0x220c00c80210046) (w 0x85c1448e448153 0xdf415982af06fe 0x101c23c86d2817f 0x21fc42a87ff07f2)))))) (q (q (q (q (q (w 0x2a42ab883d0122 0x59413f80bf04ca 0x46443083b110e6 0x1dd43c2809d0242) (w 0x1afc46a89550dce 0x172431d806d10ba 0x21c424800d0032 0x8c64788851102)) (q (w 0x2341fc409d8042 0xedc4308121070a 0x284408887f10aa 0x64036809d011e) (w 0x8c6478885001a 0x220404388490042 0x52422581ba811b 0x21c424806d19f2))) (q (q (w 0x10143ff408f811a 0x2a60368523013b 0x6405fc1c513dd 0x72e202851a82fb) (w 0x12e4054814912e2 0x2124442806d02fa 0x234047887f10aa 0x840118c8f010e)) (q (w 0x1afc3808346811f 0x1dcc46281be8153 0x13c43c387830e02 0x2a7c25c80be82fb) (w 0x5f40888827147a 0x644f0887f10aa 0x2fe64788851092 0x5f6202894f0a35)))) (q (q (q (w 0x24443f88850ffe 0x323c04680bf107a 0x21c03680210046 0x8600c81c5011e) (w 0x1ffa043c04f1649 0x10144fa887f00da 0x21e01080870a46 0x21c2688ca70015)) (q (w 0x1482043c57b0042 0x27443f405380a6 0x2c26889f50a46 0x15ec010806d00a6) (w 0x23600c80a880a7 0x2a7c51e408f90e6 0x1b40478ce103a6 0x13440c288311092))) (q (q (w 0x21c029804f0016 0x1daa029c02b0042 0x323417481210426 0xcbc4fa865710c2) (w 0x26f400584d11136 0x6402988850ae6 0xae01588490042 0x2222029c44b037d)) (q (w 0x92c694408791de 0x237a047cc7b1962 0x16142b887a71aa2 0x100a04ec80111d6) (w 0x29fa054c49f093a 0x209a05fc8110b22 0x33e44404185947a 0x6e446381c58292))))) (q (q (q (q (w 0x30946b2426d8242 0x11f629486ec870b 0x158a136c26d10e5 0x220c05385d3171a) (w 0x11cc24f840504ce 0x356c238887310ba 0x15a400c83b1076e 0x2441f182310b36)) (q (w 0xc1c6bb417f82fe 0x106c44385751102 0x265453b83cb083a 0x212404888f717f6) (w 0x127e1db885d0772 0xc1c200854b1101 0x5fc2ba8a5d05d2 0xee44248019110e))) (q (q (w 0xedc42e83b110e6 0x152e26588e08a47 0x12c1af829d0421 0x40c0a38033034a) (w 0x382c095802f03ea 0x1d8c5f18a3e8097 0x644138e4b0222 0x373c441804b1092)) (q (w 0x21cc44081650122 0x5b4510404b9092 0x646c5888319c2 0x74c0888a5e828f) (w 0x12c0a3829d904e 0x127c291854b1102 0x21cc1dc88490032 0x6414e449f8762)))) (q (q (q (w 0x51e44081471092 0x5fc1338d9d1109 0x33e42908887080a 0xee400c8cf3028e) (w 0x222c1db885d10e6 0x283a0a3c3b1093e 0x99c4428d9d080a 0x12c11b888702fe)) (q (w 0x21cc1dc80910032 0x127c44583b710ba 0x3672025c1470762 0x101420e888704ce) (w 0x265453b83cb110a 0x222c02588f717f6 0xedc439885d093e 0x2c00c80910762))) (q (q (w 0x51e2ce88be8097 0x1794202863308e2 0x33046ce82c90806 0x64133856b1216) (w 0x130c0b2851682ff 0x2e8414ec881080a 0x21cc0bf8887046e 0x15dc445881100e2)) (q (w 0x24dc46a878f0af6 0x6440089d311d6 0x109c14e417f90ba 0x239214ec8731742) (w 0x127e2398883140e 0x179420286350476 0x33046ce82c90806 0x221c133856b1216))))))) (q (q (q (q (q (q (w 0x274c0bf8023053a 0x2354400878f126e 0x21cc00c888b0aee 0x212440880710762) (w 0xedc42e857b0772 0x29dc53e849e8047 0x17450c417f8032 0x124c24e8433140e)) (q (w 0x17442f286351366 0xb24201817f080a 0x1b9449b89d31216 0x221c13388d51002) (w 0x1c41d888730032 0x212440883b710ba 0x40c034417f8772 0x281c4b688271256))) (q (q (w 0x382c13f81d103b2 0x6420e84271102 0x204403883b110e6 0x5fc01083b91092) (w 0x8c2bd83b710ba 0x223427f882680d3 0x220413f87f903b2 0x29f4054854b1112)) (q (w 0x1c443980191256 0x11cc010857b1092 0x100c48b85e08477 0x14844d988bd0292) (w 0x281c13f88810a96 0x840348a770476 0x21cc00c802302fe 0xedc42e80710762)))) (q (q (q (w 0x861dc88491022 0x9fc0dd8aff1101 0x360441340238032 0x1b9401181d9140e) (w 0x2174038801911aa 0xee453b88491022 0x2c02583b710e6 0x5944e140238762)) (q (w 0x101421388810986 0x642b9888b0046 0xee442483b110e6 0x22141f182310b36) (w 0x8e005804b0042 0x2a42908a0700b9 0x242c4888a771102 0x1b9449b892f080a))) (q (q (w 0x235440087fd0662 0x221c2bc82670c76 0xf8c2cd85690046 0x1c401088850462) (w 0xedc424887310ba 0x6419a83b90762 0x8602588110016 0x8e44484030dbd)) (q (w 0x214442684b110a5 0x235447288a48097 0x9741648c6c80bb 0x2a620e8ba080d3) (w 0x5fe00280070041 0x4ba11dc78509dd 0xd7c708401f803e 0x20444f38888853b))))) (q (q (q (q (w 0x22a45ed435f9106 0x10ac02885e0893f 0x33846c581d28963 0x14402d452392da) (w 0x22c3dd841f00c2 0x16e64e85dc80a3 0x242c47e8da71a95 0x170c2b7406184ce)) (q (w 0x1b5410487131b4e 0x350c03082cd059e 0x1d456c406184ce 0x18d415c827880eb) (w 0x35cc20e85ff00ce 0xc046bb40678926 0x362403186108573 0x159c56284a513e2))) (q (q (w 0x174e2398d62883b 0x374a308c7bd1165 0x1b4e40088db13a6 0xe9436fc60b0d6d) (w 0x293c07285168de7 0x1d8e46a878f02be 0xc23b4c3d509e1 0xc628f81490396)) (q (w 0x298a0e5c3590685 0x4641a5476b8032 0x2f8c2b1434b898a 0x1bdc4a4879909e2) (w 0x95c5f547bb8df6 0x1ef600c88de84af 0x20c23fcc165037d 0x101451747ff82b6)))) (q (q (q (w 0xbc426086489017 0x1f143e386cd0eb2 0x91c30e85fb0f92 0xfbc02180130516) (w 0x255467b82b318da 0x1f5440088eb0d7e 0x15ac198843b0ffa 0xcc61ce87f485e3)) (q (w 0x1d2a21dc65b0579 0x141a260c6c3073a 0x17ee2fe8b3b12a2 0xc92361c5e51b25) (w 0xbd43fa8d8f0a1a 0xb7c69847c58cb6 0x1f26647888a8f8f 0x1f56292852712c1))) (q (q (w 0x1ff629384750ab5 0x222a426cd8d1115 0x99c6b748a5990e 0xbac17980609153) (w 0x22a44aa89d305ea 0xc92030c6bf1002 0x1afe17a877f15a6 0xac2364c6c90ac5)) (q (w 0x1b8410a8d37048a 0x1bf637e89370df6 0x29523bfc94b1311 0x209a400c7271292) (w 0x127423648b3821e 0x195e32b888a917f 0xde2462c8e31115 0x190432b48d58eb6)))))) (q (q (q (q (q (w 0x165246dc4b90ad2 0x20c3fc48df9bda 0x238e0398bee8ff3 0x4f2472c483155d) (w 0x10ec444413d8e7e 0x25b221dc88f110e 0x187a39fc1d31b16 0x67a30fc0190106)) (q (w 0x64528419f8032 0x130c32d8b6c920f 0x17c453249178032 0x145a298c0190a62) (w 0xd2a2f8c163081e 0x1a64444434b82be 0x24ae513845a8d33 0x19e658c86791451))) (q (q (w 0xc4a4a8c5731439 0xc0444543138c76 0xc16182888a8603 0x222a339c6731115) (w 0x194444546778cee 0x194e329888a8ca3 0x222a32ac6551115 0x243444545738ae6)) (q (w 0x15e631d8578921b 0x222a326c64d1115 0x18ec188464b8c96 0x158e00c85628623) (w 0x222a2afc0190abd 0x19d4445466f8cde 0x1a4600c86908ceb 0x1a32349c0190d25)))) (q (q (q (w 0x64347468d8032 0x132e265888a8d1f 0x1352267c4cf1115 0x134444544d58c76) (w 0x189e00c862689a3 0x1a9a311c0190c45 0x6435646a78032 0x189600c86248d5b)) (q (w 0x1582354c0190d51 0x642ad45618032 0x1aae00c86aa8ab7 0x222a338c6711115) (w 0xc24445430b8616 0x18a600c86288613 0x15da4a9c63b13c5 0x18ec4e545778c76))) (q (q (w 0x262600c8a3692e3 0x222a4deca191115 0x2a5c44549c3954e 0x278600c8a709397) (w 0x222a4f1c019147d 0x25f444549f19546 0x1d9e00c876692fb 0x222a4bdc97b1115)) (q (w 0x18ec3414a079632 0x233e467888a8d07 0x2c2a474c01911d1 0x645434a0f8032) (w 0x287652e888a9433 0x222a510c01915bd 0x18ec59f4a279636 0x28de5e1888a945f))))) (q (q (q (q (w 0x200a51fc63b1681 0x18ec58748038032 0x294631d8bf0949f 0x33c252ecc151115) (w 0x30944454a638c76 0x1e5e31d879694cb 0x222a538cb651115 0x2b844454025804a)) (q (w 0x29fe61f888a94fb 0x2f72543cc791115 0x30f44454a978032 0x23b600c88ec9547) (w 0x222a553cc391115 0x32a4445496592ca 0x2a46548888a955f 0x222a56ac63b1725))) (q (q (w 0x6439b4ad9963a 0x1a0631d86808e6f 0x222a56fcd2b1115 0x314c4454ae1971e) (w 0x1d2e00c874a9613 0x1a12585cd391115 0x642e546858c76 0x2c366e0888a8b97)) (q (w 0x222a587cdbf1115 0x35dc4454a8f951e 0x64563888a9633 0x2c6e6d1888a958f) (w 0x2e7258ec0191add 0x641024b258c76 0x2ca660c888a840b 0x3672598cd591115)))) (q (q (q (w 0x35ac4454b378032 0x2cee00c8dde9673 0x1b123a7c0190e9d 0xc1c44546c58032) (w 0x2026404888a860f 0x381259fc0191b1d 0x28a44454b418032 0x2a86550888a9453)) (q (w 0x16aa5a2c0191839 0xcbc44545ab8c76 0x10b631d842c865f 0x8da52fc01914bd) (w 0x642e142378c76 0x2d2e00c8dcc8b87 0x7ca511c0191445 0x125a0f9c88b0032))) (q (q (w 0x6418d44978032 0xb6016888a8637 0x222a327c64f1115 0x640204b4d972a) (w 0x1f4600c87d08083 0x16fa1ffc01907fd 0x6442345bf8c76 0xd861b0888a908f)) (q (w 0x258a1b6c36d1115 0x18ec60749638c76 0x65e31d819696cb 0x139a492c0191249) (w 0x18ec27b44e78c76 0xc9600c832489ef 0x23d247cc8f91115 0x2f0444548f58032))))))))) (q (q (q (q (q (q (q (q (w 0xf9600c83e496db 0x15524edc9db1115 0x6423545558c76 0x27b64f6888a88d7) (w 0x10024e8c9d11115 0x644d044018032 0x26c600c89b09343 0x292a13fc01904fd)) (q (w 0x644554a4b8032 0x20d641a888a9157 0x271a516ca2d1115 0x36ac44549c78032) (w 0x2dde662888a96e3 0x18ba15cc2b91115 0x226c445462f8032 0xe161c2888a9137))) (q (q (w 0x1a2015c02b1115 0x124444540698032 0x152e2a5888a8923 0x17600c863b00b9) (w 0x1d8a31dc0190da5 0x6404e46d38032 0x1d8e00c87ba813b 0x1f12178c01905e1)) (q (w 0x643fe47bb8032 0x1ff600c88a88f8b 0x1afa030c01900c1 0x19e444540198032) (w 0x1afe4a8888a8cf3 0xdf2445c8b51261 0x56c299839d0b96 0x1ad4304867e86fb)))) (q (q (q (w 0x15ac6ae45cb8d6e 0x11ec441467f9596 0x21fc17388309153 0x15d454742e7910e) (w 0xc8c19248b586c2 0x18b437382ef1b76 0x30dc0c781a89263 0x6a603689a2831f)) (q (w 0x65a307c60f19b1 0x21824a8c86105ea 0x268e44288871c5a 0x20ee41d81d710a5) (w 0x23a25c1c2f50801 0x2e3e3298b8d8cb2 0x1aa25c9c07f037d 0x14ec1984b958bca))) (q (q (w 0x146c2708a2e8663 0x1d4448f86a8945f 0x3bc26a47518cb6 0x7b40b7891c923f) (w 0x158e3cc8562972f 0x194a5cccdd709e1 0x5242264b9b85d2 0x2e8e0fb8932973b)) (q (w 0xe9c3ee84490d6d 0x2eae2028a7c974b 0x5aa5d6c52902d5 0x11cc3764bb38d3e) (w 0x137c2548502977b 0x25f435b829707fa 0x2cfa281c9db0c16 0x5244cc4bbf8292))))) (q (q (q (q (w 0xbd459f86471333 0x196426f844310e6 0x16f458186b90fae 0x1bcc30586b70726) (w 0xa5c3198b870a06 0x2cfa221c60b0d6e 0x21741dd8849029e 0xbd441888870ef6)) (q (w 0x110c56a83ab0726 0x2b541d288730a06 0x147a26fc5030886 0xf2c2718873177e) (w 0xa5c1fe84df1392 0x294456a8393074a 0xff630585030886 0x110e1078971170d))) (q (q (w 0x137e10783a50d01 0x22343058b8d0d65 0x12a625486348b7b 0x32ea319c60b12fa) (w 0xf4620864792fa 0x16f41d582970c66 0x1dba221c60b0886 0x5b45de45bd8ade)) (q (w 0x2b5c44688831882 0xeac0e883fd0c16 0x110e36f84431402 0x2cfc41f877b03bd) (w 0x21cc4e5857705ea 0xeec42e862d0dce 0x37741c983fd0c16 0x77e22183a50756)))) (q (q (q (w 0x3382319c1d11b09 0x110c1d5863303be 0xb6469441df8dbe 0x2c4a16cc20b1962) (w 0x130c1924443962e 0x25c6038852a8dbf 0x1ae43748d531109 0x2b342c24a018b3a)) (q (w 0x2c5e090844c9627 0x182c43983a50d6d 0x1acc32c8950874b 0x2cfc12e83931382) (w 0xcd4440815b0c42 0xe942bb83fd0c16 0xb620adc09b1062 0x1acc56a8659162a))) (q (q (w 0x1ffc44043a58c16 0xe941c987ab0fff 0x56c04d833505ea 0x1ae43eb862d0dce) (w 0x37742df43a587fa 0x21ca2dfc60b05b2 0x56c2df84df074a 0x5aa0adc60b066a)) (q (w 0x26c0ef83fd02da 0x220c305863508e6 0x77c14b86b683bf 0x1e742b041df8c16) (w 0x1adc14b84a8874b 0x56c0ef860b12fa 0x77e2fa86ac82b7 0xcfa1fec4850ab5)))))) (q (q (q (q (q (w 0x2a2a1a0c3411a9a 0x18c06e44a9820e 0x2d448540dd85c2 0x16fe545888089bf) (w 0x17d62b68d3d0c89 0x23742c085991109 0x25543ba859d1116 0x100c3168235033e)) (q (w 0x2044241885d0c2e 0x118e23181bc8f57 0xf2a445c6591735 0x2c9c2fe897d0886) (w 0x2f6435d4ad58ae6 0x2e1e1e68618962b 0x2e3625e84dd057d 0xf720e0c3f10381))) (q (q (w 0xf763ea87150986 0x237238ac6cd0fa9 0x1b4c36648dd879a 0x2ef60b486209737) (w 0x1f6a5dfce0d10cd 0x227c45343a5874a 0x9ee13d8234913f 0x17da21dc43b1119)) (q (w 0x223a2fbc56d0e42 0x1a8c19247219182 0xbd42618b3f12b6 0x230654e89fa914f) (w 0x25c24fdc5e70cfd 0x2e9c41e497185a2 0x2e9e18184ee953b 0x44a5e0c4730c4d)))) (q (q (q (w 0x5943c54bc380e2 0x1e2e4408873118e 0x82463c1510899 0x2a742384bcb81e6) (w 0x74400284291266 0x13402b81a497b3 0x15e5ec8c28809b 0x12e408384050f15)) (q (w 0xec4424813100ae 0x203a3c5c0f31796 0x112e613885d0896 0x7d402f8b9d0349) (w 0x554238444b8896 0x1e2c22588c682ab 0x41c26984e50762 0x21245e5813100ae))) (q (q (w 0x41c0aa444b81e6 0x3cc424813100ae 0x15e5e5844b0852 0x9ea0aacaff0899) (w 0x112e08383cd0972 0x7d40a0405780ae 0x2ac6c0801e8283 0x2ae02b80f30272)) (q (w 0x7c239883d1151 0x2ac02b80f30272 0x1c8639088728157 0x7c05584e111ed) (w 0x15e02b80f30272 0x2ae40b881d0ac1 0x220209cc4731759 0x8d43c788370a22))))) (q (q (q (q (w 0x203e1e6827a8f17 0x159a40bc4e10319 0x2076079813503e2 0x15c40e809f025d) (w 0x4be02b83b9102e 0x11ba2b1c77d0ac5 0xee402b477d901e 0x20760978882902f)) (q (w 0x293400f84730ac5 0x12e44138861026a 0x7e40e881701e6 0x7c0948c03157d) (w 0x148200fc05701e6 0x11c209ac0570392 0x15c00f844b039a 0x1e145268882803f))) (q (q (w 0x305c0948827046a 0x218409780570972 0x2a243c54129902e 0x10ac026803d0942) (w 0x2640e88471080a 0xf2427284e3101e 0x3cc25c810709a6 0x7c02b8129025e)) (q (w 0x3ce2148134803f 0x264079801f0ef9 0x15c25c81070252 0x15e5ab89ae803f) (w 0x1dec36683951b21 0x2e0c17a815702a6 0x72a079c2150436 0x12e44914129822a)))) (q (q (q (w 0x94c3c282e909de 0x13c2097c115046a 0x145455484510246 0x1e142ac84791446) (w 0x117209ac2350f1e 0x18344f341c99256 0x7360b981a68397 0x112e2b98b570709)) (q (w 0x11762b98b270709 0x184222fcaf908bd 0x38a46d645638ae6 0x15cc52b8b0d1382) (w 0xc045538cd08c1b 0x164425a477d841e 0x362c4998ba50ace 0x1a431a478b9272))) (q (q (w 0x297464584a3199e 0x84c5328b770796 0x8bc42e8573119e 0x1a5401240698f92) (w 0x8c4467857300d2 0x322c1c240698f92 0x31643e482c10947 0x2db2034c0690ae6)) (q (w 0x15cc251480f899e 0x171c1e28a7c902f 0x2a3c5878a1d199e 0x16451389f70602) (w 0x233c1288573102e 0x2fb2180c0690f92 0x1a54328481d8ae6 0x2aba41bc5730692))))))) (q (q (q (q (q (q (w 0xd341a4860d0efa 0x15cc41b881d01fa 0xc0403488cf0f92 0x2a42034c5730946) (w 0x171c013800b0856 0x15cc30a820b1a0e 0x3f63018384804f 0x33220c1c18d0305)) (q (w 0x3f44be8aad078a 0x2e7a180c57300d2 0x7e42a6434987be 0xe1c0e883ad0776) (w 0x275c2b386570706 0xd2418086b70f5a 0x25f451380590306 0x205c034857301fa))) (q (q (w 0x281c34a8a9080b3 0x1a42b98cc90076 0x2ab41e280fd80b2 0x289c03485730692) (w 0x3f20c1c573049e 0xec453540fd94ca 0xad47048b4f1632 0x29f464b87cb0496)) (q (w 0x15cc1e28b3507ee 0xa542eb805900d2 0x92e53288170306 0x7444248a111201) (w 0x1a1c27f8567038e 0x2a41d88233041a 0x97410982c310ba 0x11245da83e300b2)))) (q (q (q (w 0x1b42b987cb0796 0x1a412580fd117a 0x299440b81830bae 0x8342dd868680d3) (w 0x8340168d06841b 0x2d5c03487cb0b2a 0x299412583cb01fa 0x205c02c8183052a)) (q (w 0x58c0dd40598ae6 0xc1c32b406980f2 0x17244fe876e81fb 0x7fc25c80fc82c7) (w 0x21244ac8165045a 0x17242ba8509089e 0x3f6206826702c6 0x14243ff893f0c5d))) (q (q (w 0x3f61dc80fc8307 0x8361278cbb0c69 0x2222116c247134d 0x17242ba8c35041a) (w 0x113c6fb840d02c6 0x179410189df0b86 0x87416382c907fe 0x221407e886104ce)) (q (w 0xb3c49f88d48467 0x17242ba820d1112 0x2042278df7138e 0x179431686e70b86) (w 0xb1c16483ff0516 0x221407e8861043a 0x99c0b18233111e 0x60c44740fd881a))))) (q (q (q (q (w 0x113c2e4826705ce 0x60c2f283fe8307 0x296c6b1418384ce 0x622106cb05084e) (w 0x13ba0c4c521141a 0x7644244233882a 0x1d9a0ecc8271022 0x291c1c2424b879a)) (q (w 0x1b3215ac573052b 0x2ffa161c08100f6 0x11cc6e242e783d6 0xc8c36f43018a2a) (w 0x169434643078632 0xd261e689848647 0xd3633c86771451 0xe1e17486590ca1))) (q (q (w 0x1f52151c3ab0545 0x11e403483ad9afa 0x8d423d84eb0dca 0xfde58389d48777) (w 0xaea1ffcbbb0f79 0x234c2af42bb95f2 0x159422a847a8947 0x171e09081128b4b)) (q (w 0x147c51f84cd0795 0x142e28589ee8baf 0x183611a87750391 0x2b7a33cc21d0251) (w 0xd3c55089650b1a 0x222c129468796ea 0xecc11c477d91d2 0x5460d781508473)))) (q (q (q (w 0x220a1d9c1af0a45 0x151c0c688110396 0x2224027842908da 0xee426581770a46) (w 0x26cc236418d8d9e 0x132c214804f031a 0x21cc0468830831b 0x1bc20e5c849011b)) (q (w 0xee41d8800902ee 0x14820c6c717031a 0x25b2367c4290d9e 0x22a205fc83d017e) (w 0x53c3b546f188e6 0x10a4517818c902f 0x21cc59f8860831b 0x3384618896c903b))) (q (q (w 0x52440e483783a2 0x132c1f5488b8e42 0x484070875687d7 0x2124463c86101c3) (w 0x309c1e6851b0972 0x20dc0a48429031a 0x10a429081770302 0x48440681ba906f)) (q (w 0x5dc291480d8dca 0x24ae17b83449203 0x240638b81811201 0x60638b81811091) (w 0x151c11a880d0899 0x13c3678149106e 0x604480818d0e2e 0x1542148b2907d6)))))) (q (q (q (q (q (w 0x1daa1f5c6cf0e2e 0x3844ae885f138a 0x2428d84b912a6 0xf340a4883710ba) (w 0x10a40c0890108e2 0x61c1f5818d009e 0xe743b540e18e2e 0x2574416885f10e2)) (q (w 0x20dc0708b1710ba 0x24040c381770292 0x3860c687170302 0x11b40708ce91231) (w 0x10a438b8055009e 0x3866af800a80ab 0x1e436d418180aa 0x6364dc81ce830f))) (q (q (w 0x124c2ff84b100cd 0xfae12e876a80cf 0x94c11a863f0475 0x8ee1ac81151362) (w 0x10a61f6843d0829 0x1892258c5a50225 0x56416387cd0afe 0x7c60f88ad68aff)) (q (w 0x222442488e31021 0xca442e45a5910a 0x9ae208826a8bff 0x18fe1bc804506f5) (w 0x1b3e1cd812d0d59 0x11f238bc7b9110d 0x15cc5844135826a 0x49609282e68f73)))) (q (q (q (w 0xb9e03183ab0359 0x3641fa805f0015 0x2241e88e4b03a2 0x1ce2044c557107a) (w 0x32ec04443d187aa 0x1d3a044c557107a 0x11fc01843f58a52 0x2036178867e8e9f)) (q (w 0x117a416c1b517f9 0x29641d6445f87aa 0xeb6372879d00d2 0x1f5241bc3a90b95) (w 0x10e40b547d58916 0x8d43ba847508b6 0x2406171845891c7 0x21ca084c1090db1))) (q (q (w 0x1af249fc88102ca 0x187c42e49538a52 0x22616f808892bb 0x26be12f8265134d) (w 0x1dac12f82650eb5 0xdee31686e706f6 0x2d3a3a4c7491061 0xb9c10849b98ae6)) (q (w 0x20ec45149c581fe 0x365c6cf86449077 0x27566a382089147 0x1e36289878d1359) (w 0x20424f3c29d0421 0x23dc236413f827e 0x28a6174877a944f 0x25b252dc2410dfd))))) (q (q (q (q (w 0x21724b6c1d91746 0x5243104a5d812a 0x254e4a9888294cb 0x220a535c3b710c1) (w 0x217253ec59f12e6 0xc441c842d785ae 0x2a8629488828623 0x272a553c2c30da9)) (q (w 0x1b0443f4aad8c06 0x156414486ac955f 0x1d7431186250412 0x15663328b4711ce) (w 0x122c376869f0c45 0xd5c1aa868d0ab2 0x1ef44af87cd0fd2 0x306a2acc20302b2))) (q (q (w 0xf8e0028d5b07c6 0x3fc0d180f10349 0x1a7e1dd8a5e81e3 0x1d141cd81df0785) (w 0x1aaa0efc35d0dfe 0x77e0ef831f0642 0x307a3a2c2e90689 0xc7412948e780fe)) (q (w 0xc763ae87e30cd6 0x1f8e008801311d9 0x2afe02280470edd 0x12fa56bc2f50689) (w 0x15a44f944bf848a 0x89e113885c93e7 0x256e49f895b1101 0x376c1a282e911b5)))) (q (q (q (w 0x15cc1fb48db843a 0x21fc357888495f3 0x1b6c67d81c0960b 0x10f411941c19552) (w 0x1e141f68013007e 0x1594226811309d6 0x2a2c02e8899046a 0x13ac214847a80bb)) (q (w 0x1134089803f0026 0x159411a878509de 0x10a62658b6c8467 0xfd643b83f510f9) (w 0x21f6261852916f5 0x1e1457283ed07b9 0xf7611a84eb08f6 0x14d423c87790991))) (q (q (w 0x11ec4a48773163e 0x132635c8acb09d6 0x18c5ac8ddd1b11 0xbd4261887680c7) (w 0x22623bcc6450c86 0x30b40dd4877919a 0x1e3c3728b3b1c42 0x5840294899846a)) (q (w 0x88c38d86d100f2 0xbd4693834506ae 0x262a38dc62d0e82 0x16cc3e348cd9292) (w 0x2b5e0908ad68f8f 0x1eaa586c48b08f5 0x1dd4444881111ba 0x100c1588213046a)))))))) (q (q (q (q (q (q (q (w 0x1eae316895510ba 0x128e29484a317a9 0x222446ec59f0ab1 0x2c7e1e283e6961f) (w 0x2ca633b83a9196d 0xc2409381731679 0x241c4084b3b89a2 0x1ea63d48bb6920f)) (q (w 0x1452560cac10ae1 0x5b40b5c16b08a6 0x1b940dd88831102 0x3384101823512ce) (w 0x25720a8c151035e 0x26c232495d876e 0x2cf62fe882f08cb 0x21ba42fc3bb10bd))) (q (q (w 0xeb44384b478776 0x11340b5889f0a52 0x220c11a86e50376 0x4b42fb43ad927e) (w 0x2cf44478953122e 0x1a5c28b8887080e 0x21cc44684c302ca 0x54430b857b1102)) (q (w 0x4b61018967125e 0x101e42e893f0c3d 0x245c15f8d87111d 0x221c36d87a70ada) (w 0x1fe434b85f1023e 0x21cc44684c30696 0x1b9410189670af6 0x4b442e82350f0a)))) (q (q (q (w 0x217c43c412d9102 0x25842068b9a8a2f 0x8d4372806910d6 0x2d1c2928a590d3e) (w 0x11343ce831b02d6 0x8d437281bb00fe 0x24fc22685171106 0x2be41018967076e)) (q (w 0x1a6203844f025a 0x80c4b383b70759 0x108c450431b80d2 0xc6c42e861f10ee) (w 0x1a603482350f3a 0xb8c42e8abd185d 0x84446b840d0b6e 0x2be44f6809b110e))) (q (q (w 0x80c4ef80bf089e 0x114c23e431b835e 0x4840298883148a 0x80c4b3816510c2) (w 0x2aa21d6c3b7111a 0x14a45228a2317c2 0x8d43ce820312ce 0x21743fc811f1106)) (q (w 0x1b9418d888f075a 0x21cc4468165046a 0x2204096815100d2 0x15346c588b280d3) (w 0x187c42e83b710c2 0x1a422781af14be 0x2fa096c87302ca 0x4b40e881519b5e))))) (q (q (q (q (w 0x1a64408069035e 0x20c2096c293031d 0x21fa149c8270b22 0x316c236431b80d2) (w 0x1c4710840507ba 0x80c13f896700da 0x21cc1d6c1650af6 0xc6c1db885d00d2)) (q (w 0x388420288be880f 0x21cc0b2827f00da 0xc6c203820312ce 0x130c4098860880f) (w 0x101c211c2350f0a 0x114e681846e880f 0xbf428bcda70e69 0x153641f8de085fb))) (q (q (w 0xbf22fbc3b70ae6 0x9fc52f831901c6 0x17dc44384010c5e 0x101c19a83b710ba) (w 0x2b622fbc87302ca 0x2a54108800b060a 0x15cc4178ca304ee 0x11bc3048c4c860b)) (q (w 0xf342a9469794ce 0x1b2444146978d2e 0x1e6434b8473093a 0x21844468bd50dee) (w 0x5942fb83bd060a 0x101c0d7831b10e6 0xae44048210860b 0xae62b980090856)))) (q (q (q (w 0x362c215c111104d 0x20443b0888314be 0x221c4568071111e 0x15ec43983b710ba) (w 0xc1418d844b066a 0xb1423745f7880e 0x210c22c42c58f92 0xf2c267834d0422)) (q (w 0x2d5c65182c507be 0x15cc54a82770016 0xd344cf8210858b 0x2c16289b3099e) (w 0x15cc6518277152a 0x223c2518882858b 0xf34533434d90c2 0x209c28389270792))) (q (q (w 0x25241be88310b22 0x1bec497896712be 0x223c4438bd50df2 0xc141a68b4910c2) (w 0xc6c16288730bee 0x4844f142c5880e 0x11cc24e88611106 0xc6c4398165058a)) (q (w 0x17dc0d783bd0bee 0x84c03689aa858b 0x2202182c59b08de 0x17f423242c5858a) (w 0xa74060818e8637 0x18bc09389c50726 0x221c2298a9d0116 0x252c6ec80a70636)))))) (q (q (q (q (q (w 0x21742508d5b03a2 0xd3643984c3076e 0x1a4434686cf1c79 0x1fa43f982ef0dce) (w 0x42c3c4878d0f22 0x130c4ba88830a52 0xd3444785670cb6 0x74449f8873111a)) (q (w 0x6bc05f84a11102 0x1a443f83b3066a 0xf342b2410b858a 0x244403681b508de) (w 0x221c31689550dce 0x217408588730896 0x22042bd8335076e 0x21fc0d780bf0942))) (q (q (w 0x14a085c069058a 0x21cc0b2824b1aae 0x128408588610242 0xb1405f888110fe) (w 0x1b52034c1af00d2 0x15ec1ee410b9afa 0x335423642c5889e 0x8d413f878f00da)) (q (w 0x257439d434d82ca 0x220443f8a5f06fb 0x220a203c873127e 0x101c162c881058a) (w 0xd34038895688a7 0xd36439883304fe 0x2184232c12114bd 0x101c229834d0947)))) (q (q (q (w 0x722203c8731102 0x114e23f882d0a4a 0x15b42418b8d0391 0x1b6438487a503ce) (w 0x20c3fc811f0006 0xd2c22984c30be2 0x1e143c7862d0e02 0x1c6a0f3c2350eea)) (q (w 0x20cc43081211726 0x1e3c1a581c303ce 0x8d44ad87010f0a 0x21fc2aa85c90c5a) (w 0x130c439893f0af6 0x101c29181911102 0x355407841e7835e 0x30c07f82e7053a))) (q (q (w 0x11c42348a9d018a 0x14a4572888f079a 0x74441e888302fe 0x388441384051266) (w 0x1e143c781070222 0x24fc11a8a8b12b6 0x101c0d7852303a2 0x1a444481e71102)) (q (w 0x30e4408423111a 0x220c45487d509d5 0x204441386cd1b16 0x1f403b81110232) (w 0x20cc13f8a5f00e2 0x1a444488731102 0x31644088730946 0x332078c1010281))))) (q (q (q (q (w 0x144054414192f6 0x2ae427841e7892a 0x149430681b500f2 0x1e6423f87c50ab6) (w 0x1e143c7834b02b2 0xb9e3168701046a 0x1e9c447856f189d 0x1e440886db0282)) (q (w 0x1034187807300fe 0x220c02c888703fe 0x1e3c4ef834b05ce 0x8d410187010f0a) (w 0x7442bd887f0c5a 0x222449f88810186 0xe12173c0c500d2 0x20f42b983b703ce))) (q (q (w 0x241447841e780b2 0xd2e029824b00da 0x20f40f388610242 0x30c0d780590ae6) (w 0xb9c0628069127e 0x13bc26282fc80d3 0x100431781b50632 0x15ec19a88331222)) (q (w 0x1e1431686e712aa 0x40c02641e7846a 0x11c449d88f70866 0x14c125806d08de) (w 0x20f40f388610242 0x220429181d1014e 0x209a026c1af110e 0x243c6c583cd124e)))) (q (q (q (w 0x484029806d12da 0x1e1402681e710c2 0xb9c0348887046a 0x314440893f10e6) (w 0x1582026c1af0186 0x147a034c4750a72 0x342c1e589c909c6 0x1b445d40c394a2)) (q (w 0x40e3958af2818b 0x79e43f8aff0c3d 0x20cc43081210465 0x220c02681e70467) (w 0x197425e82be83cf 0x307c3d387650ada 0x1dd452c8723002e 0x238c0ac82350f32))) (q (q (w 0x6bc530861f0e52 0x79c202823310fe 0x223443985c90af6 0x14d455c41e79106) (w 0x13ac264816102ba 0x6bc530861f11c6 0x79c22e423390fe 0x1b0444141e7809a)) (q (w 0x79e43f81e71112 0x22a2173c2131c99 0x108e44184079a2a 0x114e02a8d5f0041) (w 0x154a251c04d03ce 0x14840a489e314ea 0x220c25188610242 0x79e02681e7084e))))))) (q (q (q (q (q (w 0x341c013820b1a11 0x108411887c9166a 0x15cc1978ba10016 0xad45998027876e) (w 0x132c44d87b88947 0x2c9448c44bd937a 0x4443ee8826899f 0x1484202845b08e6)) (q (w 0x23411a81490eea 0x6bc53087290c3e 0x155643f81e7009a 0x209c2b2cd8b1021) (w 0x57403f871a8be3 0x2184090844d0226 0x21cc2bd85551066 0xa4a03fc87f111a))) (q (q (w 0x1ca44ae8111029e 0x79c251883310e6 0x1fc2b9887f009a 0x37c4b4800a83cf) (w 0x134413d86cb106a 0x48415a8a070972 0x79c43084bd08ba 0x6bc026807f0ae6)) (q (w 0x2184090815480ff 0x109c02a8a0d0042 0x20a203fc04d00fe 0x1b9419481558292) (w 0x9a0f3c2350f0a 0x542013c573052a 0xc3a0a8c1d1035e 0x15a415f8a2f080a)))) (q (q (q (w 0x372149c2351526 0xdc14e8211095a 0x79c08381b10526 0x1fa432d868d0b3a) (w 0x298418d8159111e 0x29c0e888330a5a 0x6bc291887f107a 0xa4e03f804d111a)) (q (w 0x2c1c04d8df90421 0x131c0f3871a852b 0x4843b3832507ae 0xa54447865b05ea) (w 0x20f42bd829310c2 0x22340d7852310fe 0xa4e026807f10e6 0x298422d8405145d))) (q (q (w 0x21fc11a8775035e 0xf5c263871a852b 0x218409087671026 0x8d43c282951066) (w 0x15ec43f82931a2a 0x22344418873009a 0x1174149c04d099e 0xc0c4094295809a)) (q (w 0x21843dc83038972 0x329c5388295004e 0x1fc0d78523009a 0x4440c242938526) (w 0x21fc51f883303ce 0x26020c2c04d0526 0x218409082f5147a 0x13451f8873030a))))) (w 0x61602684cf0526 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,8080196385067437056042),(13,442414),(15,14161666199),(16,113811735593098),(17,111230030490288337657135151),(18,9187577556224219463794),(19,5030631863957386532182972982968434),(20,102262299353139),(21,129207314276466),(22,75263971181233261386203250),(24,66196436616743308373516302),(25,6752269527285920596103),(26,1035928528602734689),(28,123705863905308),(29,134155586912370),(30,123155772473377),(32,2170366398229017461856369264246802),(37,916146359718113004726369271838),(38,1117019715812147231),(40,936862535705043083),(41,17044175241230),(42,14698537099),(43,1085496717980836020),(44,1058472921126355058),(45,9298240006267967348906),(46,8265123192964712226838),(48,37783101309035419481268255),(49,75264524642080826546430097),(51,1085496716705767610),(52,12987070831176561827872),(53,1139547610090782834),(58,100949253950924861789822993),(63,9150643533478445187103),(67,131949516456039),(68,596751178461064942661185314849),(70,837755294745616398),(71,75264524664630714949877934),(75,14905446625006609326090),(77,139104395567261),(78,299615947804099218073278840870),(81,113813212053594),(83,123155906756641),(84,71032730763038616022532234),(85,871585958248666644077842006032),(93,94909975052706117683920943),(94,1035941174596657182),(95,1085454381278830623),(97,626472622171607635956560248947),(98,113813010128911),(100,4243124977508542398470),(101,14698496083),(102,123709286514833),(103,7711585796857854591121),(104,9335174025161289031864),(105,67706339863979995392180257),(106,594274089419844137426158207116),(110,72845455256526777952116872),(111,1058470171944280203),(112,1058466322847973510),(118,1117019163707097185),(120,6678428504497019035787),(121,34760565182894980355907613),(125,1139544858627047580),(126,8485984209099603533871),(129,1139543212648259791),(130,12215058455),(132,14942002325038624227334),(133,16624648679265192862998538),(137,17594266599438),(146,5866771764703640297614),(148,1396182408629633049),(150,4422025859583029519351496062369930),(151,9335173960280169701401),(152,86871620378763),(153,13577312604388663763017),(154,309521583406466632557460201498),(155,1585335794821406800),(156,941321048107474976),(158,195611150781955346336275677201),(159,123709286506512),(160,76473413581746694486368370),(161,8486430060514978160714),(163,1612416773058781282),(168,132506250911775),(170,188031185412118),(172,413),(173,139104395567159),(177,1035891143395065898),(181,856683827031219585549185794063),(182,119857237205085),(184,842258351462817825),(186,8264983605023549251617),(189,139104597016685),(190,1540351475996811339),(191,13893034119),(192,129207314800774),(193,5755866086190589894703),(194,9150643533478445867039),(195,15089792453708613804038),(196,8080583733674698309770),(197,76169189635252962353954964),(198,71032730551344142352498827),(199,539798683504857145659517665418),(203,1053968764427460658),(206,369),(207,62129386946608),(209,55616380669045303061651592),(212,113812741693455),(213,1044962122311278798),(220,1288047087694594070),(221,1288047087694594062),(222,1288047087694561294),(223,1288046537603203086),(224,3991988576910657747943719657078734842891419654),(225,188021991530521),(226,129206508535835),(228,100948663623589305692340238),(229,837756402578751502),(230,8080520668986196787347),(233,86871888822305),(234,355801414938869777),(236,86871620321313),(237,508960090313973785),(238,1585329197751197713),(239,63140865398117378243453527212329074712),(240,9187564042676491477199),(241,123155504037921),(243,986331752257806358),(248,132506251944089),(249,563012631691485213),(255,12766200861180406939674),(256,32438948806682),(257,416),(258,111234457600773039487164461),(260,222104838832168),(262,76171182131347190535807111),(268,13208413748962376736809),(275,1121523314097201198),(278,31736221446968253834412038),(281,4178485897820030385125494888857631),(282,428),(283,581898014790542441863391010931),(284,132505044115601),(285,66528171450393),(293,13355114527),(295,15168348274),(297,30790016974870),(298,136355885154456),(299,127006882013353),(300,128103306305670),(309,13355924648407215857675),(310,86446867004508010619076639),(315,1058470171138973835),(317,5503500310),(319,409860003831472142),(320,9298240006267967193133),(327,128452353101016640017219596),(329,9150643533480996585503),(332,7674777888649368551563),(333,1121528813870252205),(334,55315034689386229911437448),(337,76473265746556739791331473),(346,1139539913844940914),(347,927828394320977935),(348,581901641973924235914247233650),(349,360331405596942367),(350,563013732679901244),(351,63779392733266),(353,1751943688910684175),(354,8523404688231003742240),(355,26391433527334),(362,4132304886632550826000),(363,98967925956654),(364,75264524664630714949877933),(365,9334903784441547784225),(371,11142761253863632003114),(376,2515303550009019421672902249234470),(381,17531416866987303042629638),(382,282266651374322593258251894799),(384,856717076402198422209696505882),(385,14160420895),(386,6125859696912937899834266526113839),(387,63228026003509),(388,100617327632498),(389,102816350888050),(392,465521978768795551508016021619),(393,837768498751094899),(398,2515308503279485165888258095636502),(401,1693419988130259017),(402,63779392602162),(404,10551893420373029634070),(405,16980025523),(406,136904768463029),(407,1017933924591100018),(408,4612231017210728374301),(416,767611684168065468537604784168),(419,10551803340134145040398),(420,13208765039629923311654),(421,41210936219633878557178778461139058710),(422,557135586452599198144184713247),(429,1058472370161983627),(431,1585399025263312928),(432,9187564043223428407410),(437,1121530463137374361),(438,5111783787106199814651092227203186),(445,18136064257743956060880902),(446,355801964828901399),(450,129208120082546),(451,124252666609715),(466,1670888794243072032),(470,328070587713935261378736514046296269783071),(471,1085497268072366249),(473,10469253151),(477,29319808788890781904789527),(481,220457719136328),(488,86868331454519),(494,4243210557447610155040),(497,70730683825116388485349511),(498,3579028655864109285390),(500,15436669062),(501,94012271190042),(505,13356357008817132494890),(506,623987673119707418546487427094),(507,9335137998015014060238),(508,1504258905759932430),(510,1585329197751697485),(511,1040440376714797112),(512,481917599077490714),(513,131951059410991),(515,1080987069696450592),(522,28110587807869520008265734),(523,32039412254177976394006534),(524,67797402372312750923445173886997069834),(526,626470204061668936626499461265),(529,131956429406240),(532,1121520566727778418),(533,10200801303),(534,626472622171607639805522198643),(536,1053957225595887754),(539,1630361895557537869),(541,9298276037814301646908),(545,1085497268072366281),(547,111611974221965),(549,1085496718316396658),(550,17594266632214),(553,129207314800823),(556,1085494517749383337),(558,1085496718316494962),(559,56630151036942),(560,72845344589573134576918664),(561,369312763710980110),(562,409860005374984223),(565,59489078611643519304379446552884011050),(571,1837530776011939919),(573,6510215200),(574,563016480385097808),(584,9335106467318923386994),(587,34155991687194967395319822),(591,71335294236808805858263178),(594,123709286916241),(596,10134380635),(597,130304208887976),(600,436892596711972886),(603,8855369509365907325070),(606,71032915284526946693070962),(607,1360118426701742121),(608,4612194957624229470234),(612,37783138157504614667698208),(613,120410819158130),(616,120410684416114),(618,116562393710707),(623,747748125482682656079890096145),(627,1103505618462048371),(629,6510313504),(630,22951903302),(631,22951903254),(632,22951804950),(633,123708950962329),(635,1139539913441747059),(638,1040445326866129038),(641,139104395567218),(645,12618036868312350711883),(648,1558296054712647754),(649,1558296054712647706),(650,1558296054712582170),(651,1382630926206517263),(657,10604478497),(661,463901001410535438),(662,8892371075658583056529),(663,9187564043226247192749),(664,563013732679770189),(672,37480131907821365445066780),(673,563013731606028348),(674,8670956117324985524369),(675,8523382166934332252302),(676,309514329630138465305336471574),(677,1058466323251191922),(678,9335137998015013798062),(679,1585329197751590944),(680,10552465435251139936287),(681,315282212633436186),(684,37783396483986938428579873),(685,193520556802128),(686,4612122900030191558685),(687,193520556802080),(688,1585320401323032608),(689,71032915284523648158122098),(690,15100747792),(697,129208120270962),(699,15436898419),(700,15705333875),(702,9187564045425672847533),(703,34156139364758386114945066),(708,104576326593708772664172570),(711,13208337187767436369967),(712,132506251927705),(715,574474002033364376239985836209),(722,12323506031602990973007),(725,1053968764359983142),(727,109412029908191688335450154),(734,13060808273374600577066),(735,14630674454),(736,1085494518957547689),(737,463901001343385614),(738,623996742093032377856596467912),(739,30238717501454),(741,1139543210299195573),(745,1058466322847948881),(747,8670956112923382145139),(751,8670987641972487217325),(760,15099691024),(762,67133519155187911042231414372339908647),(764,76473708761179823164465352),(765,1139547061341741208),(767,10552321279929815875606),(771,1058458625931321514),(775,1139544859902058653),(776,8670987648569691291822),(777,9298244509316563935374),(780,936862535235395729),(783,355810211233259546),(784,517946396431958042),(785,1657386792527921232),(786,1657386792527921200),(787,1657386792527724592),(788,1657386792259289136),(789,1058466322714157213),(790,432),(791,481918149437284378),(793,136905372737569),(796,1085481871217631337),(797,515045622238861879591110434838),(799,1414163272303001611),(803,9335137998563628425330),(805,134705409843314),(806,134705409581170),(807,1139547610090717298),(808,134155586650226),(809,134154512908402),(810,1099002567986659442),(811,124258908258418),(820,36272091640008665385730100),(823,139104933027954),(824,136905641074802),(825,136905640812658),(826,139104664330354),(827,139104664068210),(828,11437526317883374034969),(829,139104932765884),(831,517973337956999210),(832,9335169523759611019379),(833,1139547061006008435),(834,138554908246131),(835,626472924365934841745554718834),(838,206716307144808),(839,1693419988130267192),(840,206716307144760),(841,206716307046456),(844,13208949747138566045766),(847,29319808788892982471557151),(851,1711436585663037532),(852,1711436585663037500),(853,1711436585662906428),(854,1711436585126035516),(855,6912860182),(860,420),(862,563016481593196636),(863,1121525515335147634),(864,62128917176352),(865,13356510187279153061935),(866,53332421107737),(867,66528037625912),(868,1585333595798110240),(869,927837191353401366),(870,213856219643910),(872,216055242899462),(873,409868250168680467),(874,213308745809960),(875,34456525915544702910005266),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,63779392675890),(880,3449143),(881,16711950540),(882,3514655),(883,3547451),(884,3449191),(885,216057524879400),(886,66526963794000),(888,15034097696),(889,139104395681965),(890,12618554831202262343750),(891,3383583),(894,10588678822130062974990),(895,4427475311459307946008),(896,3547423),(901,3318049),(902,218256548134952),(903,220455571390504),(904,216059672625224),(905,3187043),(906,29319882629919617180581894),(907,128655343083563),(908,3186983),(909,164715775311175016414308963896036180508678),(910,3350823),(912,138550948626493),(914,123709286916174),(916,355810211233259542),(918,3099395317538511470598),(920,168778524885032),(921,1666430276136091730),(923,544992733207773209),(924,10603774007),(925,12214067223),(926,1400676665629884454),(927,123705662603297),(928,3547447),(929,2103172047373022330904),(930,1396214294466838550),(932,47152719195987748139262007),(933,32989308665882),(934,123155503128607),(935,542281209981927381692559122446),(936,63140865400600210088290008187105935388),(939,1288059732145463322),(940,218258695880776),(941,17833685210871661313736710),(942,222656742391880),(943,27808651491856696322809878),(944,68725987041312),(945,10589363421503983714326),(946,224306009833544),(947,4698071071),(948,188023401209878),(949,32989308600346),(950,4169401053257620783118),(951,58830449360938),(953,3481935),(954,3514703),(956,111833681932502646108471351),(957,481918149437308975),(958,7748177509188844838934),(959,1139543211977171104),(960,28723617905),(962,3514711),(965,9335065914028267380889),(967,3514715),(969,222108463186019),(971,76171182131347190535807091),(973,1121528814138679501),(974,3514721),(975,1396146674501828639),(976,119855156830240),(977,11585118278274758623261),(980,2066283055127843823630),(981,1080959577744859150),(982,139103993348269),(988,71032915243979706371031154),(989,37783396492986988374745143),(990,8121024568),(991,123709018071197),(992,7564079388915934544008),(995,9187564043225038971025),(996,1058472919313989746),(997,1099002568523808882),(999,4612194984015663063088),(1000,3357573164031870754841),(1003,3449203),(1004,1139543212648169641),(1009,517972787932028935),(1011,36573880323514957748928556),(1013,3449209),(1014,3025581310300999901198),(1015,6287829244992428595538186706436102),(1016,120410281820299),(1018,563016481593065532),(1019,11585118260681968443421),(1020,86441553765684210439544854),(1021,3383659),(1022,37782879731931553494065183),(1023,119857236893723),(1024,91579931274956693160673286),(1025,63228831555663),(1026,1035948324778795213),(1027,66526963695648),(1029,7505387883296789250697935456788507),(1030,307043890308155370335036063782),(1031,1121520566324584562),(1033,188021991727135),(1034,8080619775119389679770),(1035,270248416054075421),(1038,837769593967050778),(1039,9298275991627162722397),(1041,100065758928919),(1042,837756402310529047),(1045,126039851265290377382780954),(1046,12618090910404474822671),(1049,1499182),(1051,1139543210299138205),(1052,9150670557278186627245),(1053,8634085119684489592865),(1054,123155906691105),(1055,76473450479738993235148974),(1056,1531950),(1059,14698102806),(1061,1085484072322023622),(1062,139104932561010),(1066,15436726343),(1069,1288047087694594073),(1082,1585335794820972573),(1085,138548934877277),(1086,309519770017737199617038344214),(1093,9297996782746333306995),(1098,136904298438801),(1100,19109802615014026311653378775262052358),(1101,1058472916428152946),(1102,111229440108902988961873999),(1105,4126059831970073725397927969633190445918314540),(1106,9335174026812032729202),(1107,4612203982416274448410),(1108,15033040928),(1109,76170591758938245439946782),(1110,18943669410329915171187442776304508942),(1111,1085496717980688557),(1112,1121528813870391469),(1113,83566574952471),(1114,9187564044872695849074),(1115,12322934001327489499206),(1116,14228791499),(1118,1067469673812541582),(1119,1085491219147604110),(1120,563012083009683516),(1121,11142342353119804121105),(1122,1053962723623813234),(1123,6714984176484775878682),(1124,1058459725644046478),(1125,932357836364963985),(1126,231461828321302),(1127,1058473471284658290),(1128,1693419988130340967),(1129,2892063),(1130,6368825186185023938097789209231366),(1132,1585333595798208592),(1133,886458763679755531976452726806),(1134,37783396483986388672765985),(1135,8560329705972183736494),(1136,129207314825423),(1137,436892599731879950),(1138,4169428074854378496017),(1139,15089792469102649106447),(1140,8121122872),(1141,3481959),(1142,517972787932479526),(1143,66528239034471),(1144,9150666051479267770566),(1145,116562125701262),(1146,14020088509751536082989),(1147,116562259992721),(1148,1139531116543623282),(1149,129758144512043),(1150,11142297321521979711530),(1151,13356357008817132494946),(1152,1085494517749325969),(1153,114363101986887),(1155,648561779198386198),(1156,10551947470165694996494),(1157,11142315338119512449038),(1158,842271545871089778),(1161,14020088512500382261301),(1162,8523332624586430890122),(1163,563016481593114715),(1164,129207314800844),(1165,1139543212648366288),(1166,123709756276890),(1167,116562393735283),(1168,9187564043223495475352),(1169,1139547609016713330),(1170,1657386792527667271),(1171,188021186420761),(1172,111230030490288337657126959),(1173,11437499269896189689875),(1174,8744693534779314937998),(1175,3416379),(1176,4243233067197262110767),(1178,120410416455834),(1179,3481903),(1180,15101141152),(1181,113813212414094),(1182,12322934001327489499150),(1183,119859249930267),(1184,120410080534662),(1185,120407194820742),(1186,1697887849535553558),(1187,1013430326910402720),(1188,3449175),(1189,132506252337312),(1190,936862535235526801),(1191,188030649163855),(1192,8634112154473709068347),(1194,3547439),(1196,8486430115495793778730),(1197,981886981066424351),(1198,824202164665835546),(1200,213310893555784),(1201,13651644583316340760626),(1202,1139547610090455154),(1203,3416411),(1205,7784841281318064218126),(1207,132506252320928),(1208,4169428061659701960721),(1209,13577731441903123890273),(1211,1085494517078286505),(1212,2941271),(1213,1139542662825287794),(1214,139104060350578),(1215,563013732679901276),(1216,1116992773346967574),(1217,1013423729169129617),(1218,13208413754460270542886),(1219,8633787858466026315806),(1220,436893149017931798),(1221,188031119024150),(1222,132505111175335),(1223,129207314407563),(1224,16174882992),(1225,3481969),(1226,1040445877024571527),(1227,94905289007684416478355482),(1228,120410079911963),(1229,139100234809512),(1230,9298244509318241452204),(1232,37782916774041237999403034),(1233,108207494967663784778072111),(1234,623994324019996184319509495980),(1235,1918659564040838266886),(1236,32340684347767820887670790),(1237,11142315338119445266446),(1238,13651153631026661179442),(1239,17833574512392270791196678),(1240,66528238559257),(1241,132505379938511),(1242,13872496542762679066649),(1243,13208332681418425950255),(1244,71032952232041246404968562),(1245,1058466322848465038),(1246,120410818691186),(1247,111225640025575111036100625),(1248,1139543212648317098),(1249,9298276030116244635762),(1251,3800385095994014294027),(1252,139104597450987),(1253,139104932954226),(1254,1121528813870399694),(1255,16980082805),(1256,1139547607003365490),(1257,3481963),(1258,37782510950181812616658984),(1259,16980476085),(1260,109411771653779054783848495),(1261,139104932438130),(1262,16980541549),(1263,3416427),(1264,66524144877593),(1266,1085481323139809415),(1267,453138044387519280696312119432),(1268,623997044324487282064853745838),(1269,111833718681880553656836146),(1270,139100368904306),(1271,188023401234511),(1272,1121511768218574962),(1273,1612416774937829446),(1274,1058466323049865370),(1275,1058470170803470504),(1276,93700311349817185785012246),(1277,4612203994514123972650),(1278,128658296430691),(1279,9003096604679584063579),(1280,1049465163591639087),(1281,15839232124),(1282,12617482349),(1283,76171477279255118197964914),(1284,1302582),(1285,22952960022),(1286,14698496147),(1287,113652309244507547402813512),(1288,100066162573335),(1289,1302574),(1290,129207314784410),(1291,9187564045424129581225),(1292,113652751979878864227467348),(1293,1058466322915647686),(1294,124259109585010),(1295,68727597850680),(1296,940939013525403965817992208413),(1297,50583642456090),(1298,563003285842837578),(1299,954876934013198478),(1300,806203161198420015),(1301,1053962723422486732),(1302,9187537018878160076914),(1303,14698496115),(1304,8671010166567827783815),(1305,13356005721448725102666),(1306,1121528813870252208),(1307,986399381619105906),(1308,3357681261970483920902),(1309,563012083009781840),(1310,15101165721),(1311,129207314784371),(1312,10551803340134145040406),(1313,10551947467966671740957),(1314,12765709902292852490266),(1315,1139539913509396685),(1316,1139539913509298381),(1317,15054128499941815476256),(1318,1540284404378034201),(1319,139104865845363),(1320,1139547061341495411),(1321,13577312604388730871887),(1322,103366958016199327614058502),(1323,1085494518957400233),(1324,12987052816778052313120),(1325,4427475311459307937816),(1326,113809185431598),(1327,409860003831472150),(1328,113260301246479),(1329,1121520016971874419),(1330,698121168120897578),(1331,8634058125577939419334),(1332,129206173646947),(1333,1433654),(1334,36572109219893505184423946),(1335,1058459725509836934),(1336,120407060537458),(1337,557125611892137604671543001222),(1339,114363102478471),(1340,62128917282895),(1341,1139544862251368657),(1342,111229440473698957228081255),(1343,1121520564580032626),(1344,1013430325232271517),(1345,1035942277397692616),(1346,7261726632733180496448369571192930),(1347,986400482003206258),(1348,1139544862251368652),(1349,7718264854),(1350,1121523315976364201),(1351,1121520564311597170),(1352,8671014676764458287218),(1353,1044962122311254216),(1354,1040455772629491847),(1355,930968390707639553604031447112),(1356,94904624852840169098043423),(1357,1058472370229600461),(1358,67707483562114764608946209),(1359,129207314825421),(1360,123153691680859),(1361,1058472919851171954),(1362,12765561280205473407007),(1363,23878203610465966420541455),(1365,27506124898062205689487366),(1366,1139547610694656114),(1367,113257281757216),(1368,12322934004627232383050),(1369,1121528814205984976),(1370,10551893412126692425745),(1371,15090724699382107717642),(1372,3099408830539973672970),(1373,1396148323769171987),(1375,58830448975883),(1376,4206335084793312657414),(1377,123709018054801),(1378,123708816728209),(1379,1032495794575179479632694444058),(1380,720663361888641039),(1381,424),(1382,359),(1383,76473450461714700194660496),(1384,14698102867),(1385,14697521179),(1386,9335137998015349612658),(1387,11437499272096353927199),(1388,1139534962686836850),(1389,1612345298024603689),(1390,1085496717511106767),(1391,1139547610493157490),(1392,1121511768487010418),(1393,9298240006267967471818),(1394,188024206614598),(1395,91819019985034),(1396,36271648783040158756298792),(1397,123155772538913),(1398,3911169165215450349574),(1399,8634112154473641828406),(1400,1058466322848006215),(1401,129207314809039),(1402,91277847448039477437923375),(1403,111225787599529900205940815),(1404,76473450479741743960539250),(1405,9335174029561348923596),(1406,14698561563),(1407,14698496027),(1408,14697455643),(1409,1139547610761756872),(1410,15436726294),(1411,139104396075189),(1412,8338874179505261527154),(1413,1139534963089514610),(1414,62128917127200),(1415,72540161407888364140945441),(1416,114852565094406983399596124),(1417,57181517660198),(1418,76473561164685044417454226),(1419,30238717501466),(1420,1017933374499733618),(1421,9335174026812368273522),(1422,37781108826483329887191071),(1423,113263456608390),(1424,120410617405597),(1425,1139514621117661341),(1426,120410416455795),(1427,1085496717980950733),(1428,9335137998011993661554),(1429,198465338834984),(1430,136351656902713),(1431,79172421165135),(1432,120409073803378),(1434,127008761258150),(1435,517972787932512298),(1436,9187537021625127215218),(1437,8080498149338524049522),(1439,517946946456313882),(1440,37481165033591828967596064),(1441,132506252378272),(1442,14020088505352482938909),(1444,9298244509318174744777),(1445,8855085730906832756774),(1446,9335174030109628235890),(1447,8560329705972183711912),(1448,139104597450957),(1449,1058466323184050376),(1450,1085496718383489169),(1452,1121528812594897041),(1453,1121523315976560841),(1454,12987016787981905813536),(1455,127558852821198),(1456,16711778457),(1457,1121528814138884321),(1458,9298280537012527595635),(1459,1139547610493149365),(1460,139104597008565),(1461,139104932552885),(1462,1121520566325100658),(1463,1612416766616059942),(1464,139102516641906),(1465,139103992914077),(1468,569514684466311517818929283094),(1470,9335137998015416770772),(1471,139100905865373),(1472,4237642543515028428393852329292736487647207468),(1473,4243233054552609906714),(1474,1135039612953878729),(1475,936862532618035271),(1476,10551803352778528759833),(1477,130306826453197),(1479,945853786403782712),(1480,53199119357155448965939336),(1482,1711498158918238268),(1483,123709756268701),(1484,1540358631413039126),(1486,85214298890262),(1488,8670987639222433071242),(1489,123708950945945),(1491,671766),(1492,113809252556943),(1493,76171182131349938307481675),(1494,563003285842821152),(1495,9335174029561348849864),(1496,13651153627726985224245),(1497,4612212999513684181024),(1499,1288059732145463310),(1500,86867525984283),(1502,4243160996958571937803),(1503,9298167919527810482208),(1504,1657439569421631536),(1505,211686776753012753),(1506,9298244509318241714379),(1507,1058460275534569670),(1508,76171514199766512648708300),(1510,139104396075212),(1511,1121528812326559913),(1512,11142887295272188502030),(1513,16644833485),(1515,136355080044756),(1519,9298244509316631068777),(1522,1040445326933483655),(1524,1040455772629557383),(1526,1117024664487215302),(1529,56221839815635784063762582),(1532,1121530463137489065),(1536,12322888965331215573009),(1538,1139543211507310793),(1541,136904298864847),(1542,205060126621702),(1545,12765583798204147130397),(1551,1842004685268148230),(1552,1824007878944710662),(1556,14631461010),(1557,131955220553820),(1559,1044962122311000233),(1560,123708950970513),(1561,123705595469969),(1562,896306371543924372040243961903),(1569,94905289007702009469853725),(1570,1040448076048335047),(1571,8523382166934332694682),(1572,127008761233447),(1576,8265082710607321956496),(1579,6125438744705404038538038238920710),(1580,8523413684433464967302),(1582,1040445877024710791),(1583,127007486189734),(1584,1612398074918617126),(1585,31131758528153741401669642),(1586,13651113095329869160503),(1587,129204025663563),(1588,1612416766616289318),(1591,11437499272096421175334),(1592,127008760782983),(1593,120410080534685),(1595,113808983597131),(1597,1121528813870399654),(1598,11585118260682304167978),(1600,128108541304966),(1601,30829600828698431366184966),(1602,1121528814205788361),(1604,139104597401805),(1605,129207784546474),(1606,1040455772562309254),(1609,127008760971335),(1610,1139539913509036205),(1612,921139219441970303187357696050),(1613,224308023312483),(1616,62870636635070971071570062),(1618,120410080518283),(1619,129207314391179),(1621,13577348635934797389872),(1622,1085466478122467473),(1624,1121528814205984944),(1629,132505379938449),(1630,120410617634973),(1632,13355929156955920621615),(1635,1121523315976298665),(1641,1121524415823773900),(1643,1058466322915647630),(1645,1080981022584717456),(1646,8892344068353730928655),(1647,8634058125027780444298),(1648,123155906789409),(1649,139103993176252),(1650,8855364996965891448886),(1652,129206643695786),(1653,7600878300365559554063),(1654,16980254908),(1655,15034065048),(1660,129207314800794),(1662,1085494517279613073),(1663,13356577678601401155626),(1664,27506087995557513233948701),(1668,8707921672960638042284),(1669,1139543212648112304),(1670,28455182449),(1671,9298240006267967209642),(1673,1058472370161959051),(1674,131955220553809),(1675,13355924648408021327914),(1676,9150404784419448447030),(1678,13872496542763753201720),(1679,120410080764061),(1681,97318524297328),(1683,11437499272096421175318),(1684,75264524642109965081100456),(1688,1085495067438088337),(1689,563012083009732650),(1690,12322888955435275378719),(1691,1396146674501730335),(1694,1819518574713471015),(1697,109412398870107956040917039),(1698,720662262378037309),(1699,1824026575072108616),(1700,1837537373954220104),(1703,15089702393262884872232),(1704,1842038771873669164),(1707,114363102445583),(1709,1040445877024596103),(1711,129207314800787),(1712,1040455772562309263),(1715,1751932692720738310),(1716,1121530463808970936),(1718,127008760971369),(1720,1139539912234213546),(1722,1085496717511073962),(1724,136905372737745),(1726,1751930493697449994),(1727,792729752825872427),(1729,162181455118376),(1730,136905372737696),(1731,139104396075125),(1733,15100747921),(1738,891425031574052344718489354278),(1739,11437526291494759424041),(1740,6288294709540321106910483858055195),(1741,17833574498879822037737478),(1744,9335174032310597722319),(1746,109411956121223638827786285),(1747,1823983689688825871),(1748,950361788171845811),(1752,132506251944081),(1753,132506251927697),(1754,9335174030111238922385),(1756,129206173704365),(1757,11585037196439035723823),(1758,139104597409853),(1763,139104932561077),(1765,1010267275345448851108805279782),(1767,123708950945937),(1770,138553095626784),(1772,1085494517682217105),(1773,13208332681419029930031),(1774,1121528813870096557),(1776,139104396075196),(1777,1121528812259319953),(1779,109411771653780155100643355),(1781,8707921672962383143112),(1784,188029843955803),(1787,113259361722383),(1789,139100906021032),(1791,981884780364947479),(1801,297137952068360558589661208616),(1804,9187564045425673101465),(1805,13651108582384392953911),(1806,12322785372643845726225),(1807,1824007880823758854),(1808,1558308699096301594),(1809,132503030800430),(1810,1121528814138876129),(1811,91277847339953085911261201),(1814,108203104088588605979025455),(1815,83569393541151),(1818,1058472371437559947),(1821,14905478146905801613352),(1825,1040455771018895529),(1828,12322934004627232382990),(1830,11142761248908380553254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e413d83cd17d9 0x329c013873b0f72 0x614538857302a2 0x6bc03f85230526) (w 0x4842584027809a 0x61641b821080ff 0x5611f80151905 0x11ea149cab71495)) (q (w 0x544d542958902 0x1ca40b0815d1216 0xcd4419895d14c2 0x255443f857b035e) (w 0x12e440940158c5a 0xc6e5288a2b061f 0x1a3c63782430681 0x1ff4525871d1aa2))) (q (q (w 0xd0617a865b11ea 0x8d43c2831b0099 0x544308341111e 0x1fa43f986b90dc2) (w 0x221c43f81590f32 0x15ec0138873111a 0x116e36088888683 0xd0643f88830682)) (q (w 0x4ac00e8b9113cd 0x84c2cd8c8d1ac2 0x298448589ab0592 0x21cc2bc883314ae) (w 0x12063168955110e 0xf5c38d8afd1705 0x204c3b384b9098e 0x128e11a87850242)))) (q (q (q (w 0x32411289311b05 0x102420883cf07ae 0x26ac15d82cf059a 0x222468a890b127a) (w 0x2184419848114c2 0x29c670883d0946 0x1dd44aa834103a2 0x220c43f82350c5a)) (q (w 0x6bc439888d110e 0x896013804d0af6 0xd062a384d70a81 0x311c2da85970c6d) (w 0x147c26689b30796 0x16bc200441182e6 0x147c28d8149080a 0xf3427684b904ce))) (q (q (w 0x1e144ef8473060a 0x8d4101847b12aa 0x21cc2bc88330c5a 0x92c6ab4481910e) (w 0x1c044548bb708e6 0x128e43082250c5a 0x25aa208ca510821 0x11b428e83cd00da)) (q (w 0xf2420d84931096 0x89424084a2895b 0x12064418027009a 0x6c4251c3930c5d) (w 0xc141e684f1039a 0x18b411a89550f0a 0x7360e885791066 0x223c11c87fd10b9))))) (q (q (q (q (w 0x734430841105ea 0x12846ad800b01fe 0x12040538ce1107a 0x89402a8579035e) (w 0x9c4438873009a 0x1dc0b081ba8823 0x13c4276811f0192 0x122c2428305079a)) (q (w 0x1e1444188a908e6 0x2052064c833046a 0x126c47b88f1099a 0x338407f8173039a) (w 0x6bc01080c9014e 0x1c044aa857900aa 0x1e640ee88110c5a 0x220c443888902b2))) (q (q (w 0x92c6248ad68193 0x18b43a080c910c2 0x15e411288730822 0x1cb2064c027009a) (w 0x53408f84790a6e 0x11ec27588e30296 0x52e041895d0e52 0x5361db862f10b9)) (q (w 0x19642e785690ca1 0x73613188f50bde 0x7762268149108d 0x772112cb3b0015) (w 0x137450743058242 0x1fa46b385410f62 0x11e411984eb023e 0x12c40ac88e30c3e)))) (q (q (q (w 0x15ec30b88a90296 0x21cc064804d0a12 0x298443f8883111a 0x220c2038833035e) (w 0x5741eb8c828297 0x8ce19484f102c2 0x100414483190001 0x8fc11981b10c5e)) (q (w 0x1e144aa82af0566 0x52c11a862d0dca 0x15ec0d7887f14c2 0x20cc13383350192) (w 0x6013888710e6 0x1dbc0a5c4051419 0x84119c32f0ad2 0x20cc133800100aa))) (q (q (w 0x221c439804d0192 0x239c2264001804e 0x45c36d42af8226 0x2182203c2af023a) (w 0x17fa208c87f00fe 0x29c428f80890292 0x3384372887f118a 0x204c25c8121107a)) (q (w 0x104411a878510c2 0x9c06481af0002 0x1502044c883009a 0x10d420285691466) (w 0x29c4515851b1612 0x2244448a7909b2 0x204c3b384b9079e 0x277c2088ce103ae)))))) (q (q (q (q (q (w 0x21fc11a82030f0a 0x6bc02680c90a12 0x21844418027110e 0x19dc32940898002) (w 0x25dc4cd821103af 0x147c0a48553079a 0x1b44ca44118a06 0x132c231800b1366)) (q (w 0x10d602a84b909a2 0x134000830510c1 0x12062b4876e88c7 0x21742028c5904ce) (w 0x128411c84691ab6 0x179458a44b1910e 0x151c2e688f90cea 0xd2c202806d0ad2))) (q (q (w 0x5240b9851b00a6 0x484443804d0a3e 0x204c25c820313be 0x92c25882350f0a) (w 0x118c670883d10c2 0x32443980010112 0x1a9a1a5c1af004e 0x249434588f513aa)) (q (w 0xd2c44785e70ab2 0xd5c1aa84b11112 0x1e1440984b90efa 0x92c3b387cd0fe6) (w 0x21cc0648159046a 0x20f40448027110e 0x4844468883035e 0x6000886108c6)))) (q (q (q (w 0x9c4398015110d 0x139c53d8566802b 0x5dc21840898efe 0x148c2b3891d145e) (w 0x4013804d035e 0x842064c01503a2 0x1adc1d581a10066 0x141c0bb84490016)) (q (w 0x24e44f6891d0796 0x148c53881d10ace 0x1dac1cd8b808343 0x6c44c989d30fe6) (w 0x99c0f38d0d02b2 0x20cc43f8889111e 0x684439888d110e 0x540648151118a))) (q (q (w 0x9c026857b035e 0x179452740158002 0x99c50684050ba2 0x277c43988870042) (w 0x1541db885d0406 0x32600a8027009a 0x106c2838a73117d 0x1a320d0c0550792)) (q (w 0x196c3f481a117be 0x20cc4478159054a 0x12745a48567111a 0x2fa4000804d035e) (w 0x32400a80270af2 0x230c6e788108343 0x221c21d82670e42 0x2174316895510e6))))) (q (q (q (q (w 0x3240d083b71112 0x32600a80270002 0x221c01082670465 0x9c1db885d10e6) (w 0x134064801500aa 0x3262488566802b 0x16440d0c8b31301 0xc6c44787f71062)) (q (w 0x21cc000804d05ea 0x1b9c11a878510c2 0x6c600a80270c5a 0x2ad441381fb1021) (w 0x241a0f3c14f1712 0x20c42c881f91166 0x6c44628b4303ce 0x21fc4398001009a))) (q (q (w 0x5411a86e510c2 0x68443041b1804e 0xe60f380388343 0x189c21c8e1d05a5) (w 0x1e5423b872f0a7e 0x287c1ab8d510e1a 0x26b41cb839b09b2 0x1842f38b110fee)) (q (w 0xe4044888f0876 0x13428482f50342 0x223443980010aae 0x1f34430887f110e) (w 0x1dd437281590fe6 0x1b9c35c87d7046a 0x222400a80270c5a 0x7542f840398362)))) (q (q (q (w 0x5020eac14f1712 0x1cc5db414183f2 0x75441881411022 0x1d5a039c86110e6) (w 0x5064398831029e 0x1e9c290856f11fd 0x48422682af0292 0x222401c8073111e)) (q (w 0x80c37289df0362 0x221c43f8861046a 0x9c026857b10e6 0x28f201cc0150002) (w 0x1540c481fd0836 0x62604a854680e7 0x29c400580a11329 0xef411c856700e6))) (q (q (w 0x20c2039c055093a 0x4843728ba31482 0xe400082350342 0x54430887305ea) (w 0x48421a84108143 0x92c03684b68343 0x6844bd81890226 0x4840d780c9077a)) (q (w 0x15a454a40c990c2 0x29c4202800b1466 0x1b940a481410a42 0x8d4226885d13a6) (w 0x1cc44480611a1a 0x28409080c9111e 0x154439888710c2 0x9c02681af0072))))))) (q (q (q (q (q (q (w 0x14a01cc0150002 0x88c2e8801106ea 0x1b5429f87190872 0xd5c26c879515ae) (w 0xc944e98d510dc2 0xe6c35c825312fe 0x18468685e7072e 0x10ec17a81910cb6)) (q (w 0x221c291888f1112 0x2240a88873111a 0x134284857b035e 0x7440008557004e) (w 0x5401c88610242 0x25ec181894680e7 0x2e8c61881d88143 0x15a447f40c983a2))) (q (q (w 0xf3425c8bed0a36 0x274c3c287671026 0x223c4448d0d046a 0x1cc0a880a1110e) (w 0x5401c81d110c2 0x602680270002 0x11ea00ac6590031 0x17e4219846d08e6)) (q (w 0x217200cc00513ca 0x12e440540399afe 0x1ce08c8898809b 0x2862bb83b70c21) (w 0x46613185ef0b9d 0x2c8a0a0c1f90839 0x53c061883105ba 0xe4c3b58149127e)))) (q (q (q (w 0x270441c825d1bc2 0x44398577085a 0x113408587428187 0x19fc0248375050a) (w 0x1ae43748adb0b9a 0x148449f410b863e 0xb7410841518292 0x82408681088343)) (q (w 0x1241ba8285089a 0x2b6c2e6867f0216 0x12618f86b90dd2 0x1d2c07182ef0081) (w 0x13428f4041889a 0x1360a4893f02a2 0x19fc1b889cf032d 0x28141c98887110a))) (q (q (w 0x30c00088730726 0x1344394109911e 0x80c4ef86b90fae 0x1340a6881c809b) (w 0x30c4fe88870212 0x30e447800110e6 0x286c036827f1101 0x11cc403410988de)) (q (w 0x223434c83cd0212 0x21fc44186b90dd2 0x52467c893e8217 0x2a942928758821b) (w 0xb4c20288810e5e 0x1b4154846d19ae 0x261411f810d0376 0x12142478109079a))))) (q (q (q (q (w 0x32ac311828908e6 0x4ce2cf88730266 0x220449f85890401 0x1774202842704ba) (w 0x8d43c788730bb6 0x20741538832829b 0x4cc086876b0376 0x42c0a685e51956)) (q (w 0x15dc44186c110fe 0x2214446888910e6 0x1e3c37281590f9a 0x30c35c86e9046a) (w 0x7e4046410b8002 0x120c22a85671022 0x21cc1e6810910fe 0x11cc08580c31112))) (q (q (w 0x362c1db8822811b 0xaa405b885d1022 0x8d4372844d0376 0x2b0c597887e8213) (w 0x53c0a88831084e 0x2344c28109127e 0x21cc655862308e6 0x221444688890b3e)) (q (w 0x1ae437481590f9a 0x23608580010186 0x147c35884e30d05 0x1daa084c149127e) (w 0x424502839311f6 0x21cc2bb808d0bca 0xe2046c001111e 0x32ac660867f0592)))) (q (q (q (w 0x10456d868e8073 0x280c35883930cb2 0x6ec03680390bca 0x221c2c28213009a) (w 0x1ba44ef808d13fa 0x167c3e687e90dca 0x56411a86b90406 0x21cc44780c31112)) (q (w 0xe60008885111a 0x196c020cad1057d 0xdcc4f5408d8292 0x30e0a4865b0d52) (w 0x101c00680ed10c1 0x53443f8a4b0db6 0x57404680c30bca 0x2234439857702c2))) (q (q (w 0x5643f987990072 0x23600086b90fae 0x28443f81871495 0x191407282f510c2) (w 0x1e6432d8873057e 0x3c35c87d702b2 0x30e3f3868c8143 0x244c29c85350736)) (q (w 0x196c43986bd0d52 0x4260ac87f30fd2 0x292c03c82f90db5 0x53412e887f0402) (w 0x28408485e50bba 0x23422681bb001e 0x21cc2bb87611102 0x1e644468039110a)))))) (q (q (q (q (q (w 0x411a86e502b2 0x12e40e18826811b 0x2474418851f03ee 0x21cc0a4893f029e) (w 0x209a050c2350f0a 0x20c42c8810b90b6 0x1fcc43988811442 0x18b4373878f02b2)) (q (w 0x2e52086c2350dca 0xb7c6d986350e42 0x2ad442e8811095e 0x1a740d7887f14c2) (w 0x127466b41338376 0x6ec036810d0266 0x196c04688830142 0x5643f9888d0072))) (q (q (w 0x221404382350dca 0x444680390cb6 0x1a3429a87e6810f 0x221408485ed0abe) (w 0x196c47a87e90f32 0x21cc17781590fe6 0x1fd426c8750811b 0x2860b2814f06e6)) (q (w 0x20ca084c9171101 0x2a140dd81af14c2 0x1b4441869d0212 0x254404680a10376) (w 0x1ba43f48323110e 0x27f415f88850d72 0x1fcc32d8087032e 0x21cc446803902b2)))) (q (q (q (w 0x23600082350dca 0x10ec68e85e70091 0x27f4443808d1112 0x80c3f489df010e) (w 0x4442887302b2 0x223401c865b0d3a 0x1260fc80cc8073 0x1aba043c9b308dd)) (q (w 0x2622046c45f036e 0x28623f876d036e 0x33650a8d0b150d 0x272435b864b107d) (w 0x6401a41098bfa 0x4360338bcc8033 0xba42ea8dbd0e95 0x12e433a86530076))) (q (q (w 0xf341f084ed0796 0x11cc54d8a7708de 0x1e140ac87990d92 0x1da201dc035046a) (w 0x11cc57941338242 0x3436d414d8d92 0x22fa006c0351496 0xd624e86130b8a)) (q (w 0x6a0a8caff0371 0x6e43f861f0d3e 0x9fc036803b0e75 0x220449f801b14be) (w 0x401c8873111a 0x1e3c0b5401b911e 0xee43f827f046a 0x14a42a48c770ebd))))) (q (q (q (q (w 0x1d8400d888282d7 0x42a00dc8811106 0x217403888111b16 0x9fc49f873b076e) (w 0x1b94439888114be 0x1c5200dc01b046a 0xec03c8a5901ca 0x9fc007887f03fe)) (q (w 0x5643cc888114be 0x1cea01dc2350f1e 0x9fc0368a5f0032 0x24fc00d803b1102) (w 0x660008873111a 0x1a7400c8b411111 0x221444680391baa 0x1c440840198002))) (q (q (w 0x209c1db8d8b10ba 0x220c090811110c2 0x220452f827f0032 0x26c0d0401990e6) (w 0x2ca4066851f0212 0x3420388608037 0x20c400d888f1496 0x5240a7816102ba)) (q (w 0x360ac879910e6 0x3400dc37d0899 0x6401c8001111a 0x21fc22d887f1106) (w 0x12e4463400d9106 0xf346af88e10042 0x15467c89bb0292 0xe4006803b8056)))) (q (q (q (w 0x1014046400d8032 0x6c046c1490a42 0x64000888510fe 0x335c2a587248037) (w 0x42601580cd889e 0x6401c800d0036 0x5244a7851e801b 0x6e11a8785110a)) (q (w 0x187c42e875714d5 0x8d437280190036 0xcbc010401b8002 0x1540ee812110c2) (w 0xe400c801b10fe 0x3600680010aea 0x6628a8c670d59 0x6e22f81b50d5d))) (q (q (w 0xe611a87850a16 0x188a085c40d0035 0xfe2088c5e9087a 0x103c0da811f0382) (w 0x8d43ba810b0d5e 0x42e26286b90dd2 0x8d43c785151446 0x6d40be845e823f)) (q (w 0x8d43c283d509e2 0x17f432387d8829f 0x32243258a4682fb 0x27bc085801a830f) (w 0x6e11a87851006 0x42e441817f01d9 0x18da0d0c3010dd9 0x222442e84a11a46)))))))) (q (q (q (q (q (q (q (w 0x29542ce859f00ee 0x6842948527152e 0xf341e983db0976 0x14c3b3881300da) (w 0x42c4308121119a 0x1e143c7801b10fe 0x56411a86b90fd2 0x44428881127e)) (q (w 0x223444181af107a 0x2f5c12d401b801a 0xb8c1b1822909d2 0x37414e82110066) (w 0x3b42398d15005e 0x41c0da886107f2 0x8d435787670eea 0x20f4053888503a2))) (q (q (w 0x215443f8883035e 0x27b40be82108067 0xcc291409b8136 0xce00681af0002) (w 0x223c4dd84a11511 0x196c04a894d1276 0x874346885d0cb2 0x22144398ad70b02)) (q (w 0x218444681af107a 0xf34000800d0216 0x1b410e89aa812b 0x2534237888710ba) (w 0x221a06ec4a11436 0x2a5c47083fd0222 0x2c3c2cf88ef09b6 0x12e404a80dd1112)))) (q (q (q (w 0x25541e683d31026 0x1f343f487850dc2 0x1ae431687670f32 0x22144398159046a) (w 0x223444181af107a 0xcc08588610036 0x47a00dc001001a 0x220449f88030072)) (q (w 0x4006887f110a 0xe60a788848067 0xca04ac187153d 0x34000887f0072) (w 0xce06485228003 0x34000801b035e 0x17f46da891a8003 0xb7c5b38d28801b))) (q (q (w 0xa6c51a89010422 0x6e2d981ab0b66 0x15cc01cc0570709 0xda434d40578d7e) (w 0x19345f940dd8ce6 0x146c2398bc481db 0x2fe410840318062 0x42e1b0866f13b6)) (q (w 0x2a3c4fb84210709 0x35a2088c573151a 0xf2c3258cef06ce 0x20c01888c51526) (w 0x16cc08583b710ba 0x4440858b850222 0x47e0bb87f08063 0x16cc00685790035))))) (q (q (q (q (w 0x2a245c586b08037 0x191432486590972 0x33f4548836c829f 0x11ea0bbc5b305be) (w 0x5f612581130352 0xffa0a8c8d302a1 0x12e44fa41878426 0x109c0a8814c8343)) (q (w 0x16d42e089b882a3 0x6ae5e983848353 0x29920d8c79b1231 0x131c19089f5135e) (w 0x191410d82150972 0x1b843eb8ad70c92 0x48417a86b904a6 0x204c21c8414836b))) (q (q (w 0x1d9c53c83cf07ae 0x70602382350f0a 0x7562b389390969 0x97c36c87a70be9) (w 0x18fc1bc815d183e 0x1f5c17a8b3f1b76 0x86c31686e70d72 0x79e2108aa282bb)) (q (w 0x6a20fbc4b9171d 0x2c9c1e541a98ae6 0x1df20fdc573097a 0x70449e41fd8972) (w 0x48411a80530eea 0x7fe10e8ad68383 0x80616782cd0eb5 0x1dea114c21d18c1)))) (q (q (q (w 0x6ea119c2ef072e 0x1b94071831905fa 0x8d4200862f089a 0x96e26c84ea847f) (w 0x26a2142c56f0231 0x1f4144c2f705da 0x1ae43708113068a 0x87403e87ee855f)) (q (w 0xb3c39842bf807e 0x170c29582ff0506 0x25a169c1b301ce 0x14ac02282830db2) (w 0x45c08e81b70b86 0x6ec023893c808b 0xafc0de407980f2 0x25e38087410372))) (q (q (w 0x21604286d10ddd 0x2bb470d41b9801e 0xafe2bd81bd8246 0xb764dd8d5f1751) (w 0x151c02184811439 0xcf44d5806d0372 0x2bc3168955089e 0xb7e17982e904ce)) (q (w 0x5ea178c2f1136d 0x143c19285d10cb2 0x5ee10189df0a1a 0x99c57a80b70b85) (w 0x386c70f8792816f 0x2c414742fd914e 0x2c65c0890b0736 0x15b43d38d51143d)))))) (q (q (q (q (q (w 0x196c3dd86450736 0x1ae43eb82f50af6 0xbc61788cc0851f 0xe640a98aa71355) (w 0x1dec5c180f3072a 0x54e316895505ea 0x2b0409188db04f5 0xf546ed89c71576)) (q (w 0x18b43a085c9043a 0x16f2180c6b90dd2 0x351c22883d50f4a 0x296423d855f0992) (w 0x2d12181c2350f3a 0xc7e2f3831b8a76 0xc964b28da90c9d 0x1b8a1a5c59f0e6d))) (q (q (w 0x282c3be43638f36 0x9c6138885c86d3 0x292117c22f10b9 0xa9413c40a5854a) (w 0x9f6152827c84f3 0xef2172c2a505c9 0xb0442e437d854a 0x2b615280ac8583)) (q (w 0x21721cac5df10b9 0xa9456743999196 0xede1528b4e8757 0x31621dec2a51741) (w 0xa9406a43d3854a 0xf861528d2881ab 0x21721ffc2a51a11 0xa94365440f9672)))) (q (q (q (w 0x1076152842c8823 0x8da216c2a50c21 0xa942a64237854a 0x37e06f885c8863) (w 0x2172219c2a513d1 0x325442e4439998e 0x9de13b885c8877 0x217211cc23910b9)) (q (w 0xa9414c4451985e 0x23e152808e8533 0x237a054c2a50151 0x2a5442e4455854a) (w 0x117e3e3885c88b7 0x26e2231c2a50f55 0xa9424f447f854a 0x3b615280ec8903))) (q (q (w 0x6a224fc2a50ac5 0x2f9442e41a9854a 0x5de0bb885c854b 0xac20c4c18910b9) (w 0x320205ac0b9016a 0x344a00ec0db003a 0x6543a540998132 0xe6c1bc419b8336)) (q (w 0x1f5c1aa88a304be 0x1ae450f87410dce 0x1dea258c2f50c5a 0x7320c9c4010326) (w 0x137a0e6c39b1452 0x7345c044b58172 0x15a470d8572896f 0xf4c58f842e8993))))) (q (q (q (q (w 0xf340c3442f877a 0x1d62418074830f 0x284a241c0011091 0xd22265c577085a) (w 0x20445098619043a 0x17943118473091e 0xd121a4c59f0bba 0x8744df85c30372)) (q (w 0x18840b481671426 0x1d04374834904ba 0x56431686b90f9a 0x220c444888105ea) (w 0x120c0008873110a 0x120c265844f0aee 0x10c53641b9911a 0xa2c55887691c92))) (q (q (w 0x1dd43c28a5306aa 0x167c0cf86c70f9a 0x345443f8159046a 0x6e444288831112) (w 0x1074509419f911a 0x67e2418577033e 0xab20dcca130905 0x2744aa825f059a)) (q (w 0x27610e859f0c5a 0x221444688891426 0x21cc241819f0b92 0x1bb433a89fe8517) (w 0x167448d84731366 0x221408188811626 0x21fc5668dda8693 0x2234441821d0692)))) (q (q (q (w 0x10c42b4819f110a 0x22020cfc28b0372 0xf3416e86190272 0x8744df85871022) (w 0x167c4c988eb1426 0x220c444888f1a1a 0x4e60cf8483110a 0x108a145caaf1111)) (q (w 0x237444741398272 0x221444182dd9112 0x4e64468139033e 0x37521a4c42d1101) (w 0x220c0ac8799029a 0x169c6a7441d833e 0xf6400785870b86 0xd0c07182eb0db6))) (q (q (w 0x1ba43168741067e 0xbae4e3821d0d72 0xde404082f30db5 0x354412f839b0b86) (w 0x292c0dc89c705d6 0x56431687990dce 0x220c447841d10fe 0xbae0cf8873110a)) (q (w 0xddc0e7806d0b85 0x121c0f243778292 0x1f9c37588d90e0a 0xdec1cd839d0d46) (w 0x199c083812306ee 0xd0c19f85a70cca 0x8740e887bd11d2 0x1d0433c81590f32))))))) (q (q (q (q (q (q (w 0x1eec1a4437b8c5a 0xf21a4c8730aee 0x335c67c84a102de 0x2e1c2c343d98056) (w 0x11cc05a868b1022 0xf64440847d0a86 0x18b44aa821d0692 0xd2644286b90dd2)) (q (w 0x4dc29c86a30185 0x1c140f280b50dda 0x1e641cd839d0dd6 0x18b44aa81590fd2) (w 0x269c12f83788187 0x1abc4e381230672 0xd54061834910fe 0x19e455d837b06ae))) (q (q (w 0x87431687410dce 0x21cc442888f1426 0x4e40cf84830002 0x4e6446888305d6) (w 0x34746378387067d 0x18b43a081590fd2 0x167c10e85850ad2 0x21fa0cfc6b90dd2)) (q (w 0x2cb42798d8b1696 0x222410e859f033e 0x2df212fc335110a 0x22144be821d18d2) (w 0x17f421885690aee 0x1ae4374887304be 0x97e0dc84830272 0x1ffc29983eb0031)))) (q (q (q (w 0x1e3c0ac87f31102 0x23ba00cc831046a 0x2214447809d0cb6 0x6e412f85c910e6) (w 0x97e2c88104813b 0xd0c175c1f10209 0xd263168741066a 0x8741a481f11659)) (q (w 0x120c09c8335110a 0x2760dc809d1112 0x146c19385d50ca9 0x13844be86b501f6) (w 0x25451e83cb04aa 0x223204acb971272 0x9b4424409d813a 0x4e6316870101f7))) (q (q (w 0x9b64448883155e 0x27452e88c916c1 0xd24357887e8693 0x9b441e874d0242) (w 0x2d82136c849110a 0x284c1364349955a 0xf6619a837c84db 0x1f7c33643eb84da)) (q (w 0x137419081230d9a 0xd1455d81690a22 0x20ac2618c65067e 0x221444082f5043a) (w 0x1d04101869d10e6 0x1f5c11a878f0c5a 0x10761de84050d72 0x1a242bb842d0132))))) (q (q (q (q (w 0x11cc30c4487813a 0x26dc1e6835f08f6 0x5643cc88851106 0x22942b486b90dd2) (w 0x9b419a83eb090e 0xc0443f44cb813a 0x108a180c873110a 0x38d420e44cb8996)) (q (w 0x9b43448577085a 0x4bc413441d813a 0x4be56f8b6106a2 0x229455685691402) (w 0x9b404e8335083a 0x41c0c683bc86a3 0xd14202806d14c2 0xbd410e8ab11c92))) (q (q (w 0x2214441888910fe 0x1dd4316874110e6 0x9b40c6c577046a 0xc041a884cb03a2) (w 0x3ea1a8c26d06a2 0x3ee31687011426 0x1d5c13d8ad3127d 0x107631687010242)) (q (w 0x1074265ca131091 0x366a07dc0fb10aa 0x2edc56b87570022 0x76456281d28023) (w 0x107627f81d38dc6 0x27407d84cd9426 0x322437144cf86a2 0xf6426744df8cde)))) (q (q (q (w 0x23942b2810489c7 0x222443f821d068a 0x18b43a08335110a 0x138c243887305ea) (w 0xd4426f84cf06a2 0xbd43cf4351813a 0x297c0e2844c890f 0x14d42038418838b)) (q (w 0x1a45ae8079175a 0x212409c887f1a2a 0x22144418889111e 0x5643cc83510b92) (w 0x8d43ba862d0e02 0x8340c0406990e6 0x836509806880f3 0xd44267c42d1ba9))) (q (q (w 0x834441828b0aee 0x22045dc88a6841b 0x32c13d428b911e 0x212445b8121080a) (w 0x8d43ba88831112 0x1e5c43f83d50197 0xd4444288730516 0x139e50984e38aee)) (q (w 0x130c51284050779 0x15dc21680991102 0xd44441888f031a 0x138c273820d03a2) (w 0x21fc44a85a48133 0x21243fb88310272 0x1dd443982f50132 0xd4444788890f02)))))) (q (q (q (q (q (w 0x63604e862d0dce 0x7642d28ba310fd 0x284c0c68523112a 0x222444787810eea) (w 0x63604e809906a2 0x159a106ca3f0dc5 0x412271c1ed1816 0x874273c34509fe)) (q (w 0xcd443982f5110a 0x63431687410132 0x7fc4244099813a 0xec3d0418d910a) (w 0x4220ffc8491106 0x21fa034c0690132 0x1cec2268885011a 0x1a6424833500d2))) (q (q (w 0x21cc046c4651101 0x284c034c84900d2 0xac57889b688cb 0x140e2168569110a) (w 0x142e35c86e90132 0x153c43f446588ca 0x146e23284228a1b 0x3752292cbad1101)) (q (w 0x146e1a888830a36 0xc02114c5690451 0x2640348a1308ca 0x6600c888e88cb) (w 0x119418084e30e42 0x1a428d8a1310e6 0x1a604e83510132 0xf4644283d110fd)))) (q (q (q (w 0x264180850b04d9 0x2d84082446584da 0x7c1bb450b866a 0xdde1748ac70ca6) (w 0x2b041908adb0dfd 0x18fc19f81150246 0x19642f98377068a 0x1fcc10185430d5a)) (q (w 0x1ae437486e702b2 0x1d0410e8abb0a52 0x11ac2ad41158c5a 0xdc41b98a45080a) (w 0x25540ac8799068a 0x8d43c7862d0e82 0x14a410e86b90dd2 0x24c464850a86e3))) (q (q (w 0x315c2d1862886e7 0xdcc4088403091e 0x4541cb83710246 0x223c440821d1576) (w 0x172444288831112 0x5643e681d10d12 0x21cc316874112aa 0x274034809906a2)) (q (w 0xc0423283eb04da 0x6208ac09904da 0x1ae437488730a06 0xcc27187211426) (w 0x27404c811500d2 0x2254291401986a2 0x21fc50985a504db 0x45403480990602))))) (q (q (q (q (w 0x6404e82350eea 0x284c21884ce8033 0x15dc00c88830272 0x1d5c0a48cf880d3) (w 0x4565248bcc8133 0x286a132c2651779 0x1ba456e842d0452 0x223a114c0190d72)) (q (w 0x7fc00c8067179a 0x8a46ea406980d2 0x284c5e688851106 0x1a600c806700d2) (w 0x484441887d1101 0x284c41e41ff9092 0x2e1a1a8c2390453 0x209c0f189270942))) (q (q (w 0xdf411a878516c2 0xcd4034835100ce 0x1b8a034c09d0032 0x64034835180ce) (w 0x1fc4244069813a 0x84203fc88310fe 0x284c1e8437196b2 0x1b6c525437380d2)) (q (w 0x271c1a28abb0246 0x21fc44782f5043a 0x1e6443988851106 0x1a4316874102b2) (w 0xdcc00c85770862 0xf043d1841886ef 0x1c242d881e5077e 0x48c36d80030f6e)))) (q (q (q (w 0x31bc1a28abb0492 0x30042c781af124e 0x215417a821d138e 0x220c43f818d111e) (w 0x1b9c3a08873110a 0x8d43c287750c5a 0x10c41bb86b90dd2 0x185c34485c90aee)) (q (w 0x27403483730032 0xc03483008007 0xbac0c6400386e6 0xcd4442821d068a) (w 0x18b43a080190006 0x63607d887305ea 0x3ea175c5911041 0x1a6034818d0602))) (q (q (w 0x3ee44087ff114d 0x64001863300d1 0xf744404003813a 0x9c26540199106) (w 0x53400c40698006 0x220c44684230d82 0x15ec0ac87991112 0x12e4590409d8006)) (q (w 0x223c14789ad1102 0x17244f0882709ee 0x223404e82f51092 0x9c43986b90fae) (w 0x2b4c440414d8006 0x223c3a489ad0982 0x20c44f0882709ee 0x222435c87d7029a))))))))) (q (q (q (q (q (q (q (q (w 0x27443982f5111a 0x13bc564893c813b 0x101421384b910fe 0x5360b78c730a3e) (w 0x262c08d82650379 0x11cc2a2418d9102 0xf40cd86ed1856 0x12c20cdc8831062)) (q (w 0x66a0dec88f0cb6 0x1724441818d029a 0x1e143ba82f51112 0x74435c87d7046a) (w 0x66c27b81bc8337 0x223417a89e1104e 0x21242bd85c910e6 0x274001802700d2))) (q (q (w 0x15a46c38644813b 0x6f435c87d70862 0xbd4001857b0b92 0x223404e806910e6) (w 0x27e04f8236813b 0x66e091821b0689 0x6f62b98a490709 0x10c42118003013a)) (q (w 0x27400180690ae6 0x8de15a805880d3 0x1a604e800300d2 0x220c6ea849f0845) (w 0x9c04e88491426 0x7ea132c0690006 0x284c4418dd50352 0x27413280271092)))) (q (q (q (w 0x1a603483350006 0x127c4c781e70779 0x2124509806900b2 0x2740018573004e) (w 0x2740d5800280d3 0x7ec04a805883f7 0x27400180271092 0x247204ac06903a2)) (q (w 0x281c4c783bd0a32 0x284c0fd8059097a 0x15cc03481d1012a 0xcd4013809d1092) (w 0x246455740278006 0x180c3594069947e 0x25633e83a916c2 0x222204ecdf1044d))) (q (q (w 0x263c240406980d2 0x7ee30184210d6e 0xafa113c5bb16bd 0x20ac545816702d2) (w 0x220435c82030fae 0x99600185c910e6 0x16542c9824d01a1 0x1a413240d18b76)) (q (w 0x1bc448d40699106 0xc01380690b66 0x9965b080a680d3 0x25cc444428f9426) (w 0x56458187cd0bca 0x10b41db859d0b72 0x34651f80d1051e 0x29c67080950421))))) (q (q (q (q (w 0xa3e50984390876 0x15ec2e4818d10e5 0x1f5c11a87850006 0x344147818d8d72) (w 0x1a40018027066a 0xa3e51f8b6081a3 0x84430282710545 0x13243ed8785013a)) (q (w 0x25416b828f1102 0x21cc41e80a719c2 0x1a400180271426 0x2d840a68aea812b) (w 0x1e143ba81d11112 0x34404a837d046a 0x1a451f8027066a 0x21cc2648880812b))) (q (q (w 0x1f5c3bc409d8006 0x25404e414d8d72 0x220c06886b90fae 0x2d840fd814c812b) (w 0x368450989cd0ad2 0x1ac441e81e30cb2 0x16cc2fe891b001a 0xc0138069012a)) (q (w 0x275c21c8210801b 0x1eb4371860307fe 0x9c106800c80d3 0x9c371800c812b) (w 0x2542b4814c81a3 0x34430186b10cb2 0x34001802700d2 0x220c45b887e801b)))) (q (q (q (w 0xf3400680791112 0x10142cd82350eea 0x18541ff85db0582 0x1a6001800d1a1e) (w 0x9c03481b11399 0x1922034ca3f0006 0x1f5c17a86211332 0x97443980958d72)) (q (w 0x252068c4270bc2 0x2562b4825d0bb2 0x15421382790bc1 0x284c132807e829b) (w 0x1a430a856901a2 0x29e2068c027001a 0x22dc03d8ab90a72 0x223c444887f127a))) (q (q (w 0x192426d84c71106 0x101443982f50c8a 0x5344c782790bc2 0x1dd43eb80d106fa) (w 0x18542b482350d72 0x34619a800d00d2 0x222a0a6c5d5145d 0x1384274851f019e)) (q (w 0xb8c1e58211065a 0x2acc65883fb0966 0x3440d885b3066a 0x5340018027001a) (w 0x25443940cf80d2 0x33c21080690bc2 0x1f5c0148648812b 0x2545c584b90d72)))))) (q (q (q (q (q (w 0xa606780690ad2 0x34034ca130515 0x33e0ff888e812b 0x21cc006802900d1) (w 0x3466ea888280d3 0x220c0a6c52912b5 0x25443941e39092 0x223c17e8880812b)) (q (w 0x1d043eb819b03f7 0x7fe17a862d0d72 0x634034426590e6 0x5cc41840298052) (w 0x132c17a8cf90aba 0x344398883111e 0xc21382a50016 0x284c067406980aa))) (q (q (w 0x1a6034800d10e6 0x192404f89430341 0x1ae40da87d71092 0x27e17a842d0ad2) (w 0x1a6034818d10e6 0x220404e85290749 0x108a04ec883111e 0x35d404e40cf80d2)) (q (w 0xb6417082910966 0x18042be847307f6 0xcd403480cf0536 0xa40068003004e) (w 0x27c15280e080d3 0xc213805510e6 0x77c38e8d48813b 0xf5c1e782410446)))) (q (q (q (w 0x1ce409d8ad70f3e 0x220c50980a71092 0x5643f982f5111e 0x57204fc62d0e82) (w 0x2b5c3cf805306ea 0x21245308121163a 0x33e316874105ea 0x147c0c584e5123d)) (q (w 0x744014820f02de 0x21cc006888f019e 0xc2bd8069013a 0x33c43d8c2a819f) (w 0x5643cc8137013e 0x220c447887f1a2a 0x9c344857b10e6 0x2740018069001a))) (q (q (w 0xb846288db880d3 0x1a414d857d07f6 0xa40018027013a 0x172413280950053) (w 0xa400680030af6 0x1a659286e28053 0x4e427180fb111d 0xa4034800d10e6)) (q (w 0x7fc5094095804e 0x172404a88730066 0xa4034800d0af6 0x298a034c003004e) (w 0x22542b38cdb1172 0x7ec0918a8a812b 0x7b404a409d9102 0x52450a86e2812b))))) (q (q (q (q (w 0xcd404a8721103a 0x9c034800d0052 0x220449f88a680d3 0x21cc106888f1092) (w 0x25600680270052 0x1a435c87d70139 0x254439857b0b92 0xa47128003001a)) (q (w 0x2042006c003004e 0x15240b5848f14ba 0x220c44788891102 0xb41ca83ca8053) (w 0x116c13b800b101e 0x15cc5ad8079081e 0x15cc03c8dd4805b 0xc0138b1b1106))) (q (q (w 0x1a6211800d066a 0x1e411381e71459 0x15cc58d806900b2 0x3419a8003004e) (w 0x203c05483ca80d3 0x18541ff40958012 0x134c10783c9013b 0x2543dc8b19061a)) (q (w 0x2c6c03c8b5b005a 0x8bc005402d8ae6 0xf3429087c91136 0x15cc06f80cb03ce) (w 0xc006802d10fe 0x29e204fc027066a 0x222404f88810a52 0x21fc58d888f1106)))) (q (q (q (w 0xc19a8027005a 0x75204fca13001a 0x28b42918421112a 0x103c04f80591426) (w 0x1a401681d10ae6 0xcd40018027001a 0x11fc105809c80d3 0xef421083cb0b72)) (q (w 0x15cc58d84bd131e 0xf2410789a4813b 0x1ee458c84d3061a 0x24217409f8ae6) (w 0x27e2b9809f000e 0x1a404f809d06f9 0xc0138b1b005a 0xe2016c00d066a))) (q (q (w 0x342b9802d0d7e 0x1d5a001c003004e 0x212444389fd009a 0x36001862d0e02) (w 0x221c4fe804d162d 0x1f5c4b140278006 0x1e7a016c0030d72 0x18b43a08ad714b6)) (q (w 0x464331884905ea 0x191410189df0cb6 0xbd435c87d70ad6 0xe40a7888e8073) (w 0xbd409d8e1b1102 0x221443980a70ad6 0x1ae43eb800d110e 0x53a006ca130006))))))) (q (q (q (q (q (q (w 0xc35c87d713fa 0x2e7201cc87305ea 0x12e45d1851d1166 0x1fdc32484051062) (w 0x132c44389fd1466 0x18b4373888f1112 0x80c4ef86b90fae 0x21cc17a800d0006)) (q (w 0x168451d40698072 0x1024203876508ee 0x2544519826b0cc2 0x21fc424888713fa) (w 0xcd4442888f1112 0x21cc001820313be 0xb450980690072 0x2016c87305ea))) (q (q (w 0xbd4509804b083a 0x1f5c0e8808910e6 0xb400680030d72 0x12e50980328073) (w 0x131c1218221134d 0x192433188ed0b06 0x254442a811904d6 0x223c43f888713fa)) (q (w 0x277c3748335110a 0x1ae43eb82f50406 0x21cc006804b00d3 0x36001802d0072) (w 0x268c57a861d1981 0x2214444888713fa 0x18b44aa8873066a 0x80c4ef86b90dd2)))) (q (q (q (w 0x2602006c00d0006 0x2eba016c4f3020a 0x324c39c4039964a 0x15e44248ad70426) (w 0x226001862d0e82 0x284c04ec873001a 0x5600a86b4813f 0x66400c80930681)) (q (w 0x201c1af83dd087a 0x1e642bd844f09d6 0x220c4468b0d02b2 0x27400684231112) (w 0xc443877b1706 0x6604f887305ea 0x13aa054c935175d 0x2d6c054888102f6))) (q (q (w 0x14340a488870af2 0x1e6400688830032 0x99c444869d02b2 0x221c3bd83931706) (w 0x27c43982f50006 0x20c467687be8033 0xb46cb887f02a6 0x18b43a08335111a)) (q (w 0xbd4443877b0726 0x138c05487fe805b 0x2042054c14916b6 0x22043ff80750282) (w 0xb4054887f002a 0x2e0c3bd83930032 0x15e4444888704ce 0x27c11a8775001a))))) (q (q (q (q (w 0x21cc17a809d0006 0x19ec26a851e802b 0x204424780228033 0x31cc29240759112) (w 0x1434049846d08e6 0x1f343cc888300ea 0x1b9c05d809d02b2 0x174420282f50c5a)) (q (w 0x222400a888f0bce 0x221c10189df04ce 0x2a604f800310e6 0x143c25c851d1101) (w 0x10140a48b11135a 0x2254494887e8197 0x32c44680cf89c6 0x2e0c2f385d10152))) (q (q (w 0x221c44780bb04ce 0x5643f987cd1112 0x1ae43eb862d0dce 0xc04f820313be) (w 0x5443982f5013a 0x139407f84d4802b 0x2582054c51f034e 0xff4366865d07da)) (q (w 0x59c6328ae50dda 0x2a4440816902f6 0x5643cc89e1104e 0x1ae43eb82350f0a) (w 0xe7a06fc14905ea 0xc1c3aa87b5040a 0x3bc0d340e19c3e 0x384440851f0032)))) (q (q (q (w 0xe4c0a4869d111a 0xb444140199062 0x20c400c868901be 0x1dec0c9819b0726) (w 0x27417a82671706 0x15ec4398889110e 0x1d040ac87cd001a 0x744001809f0c5a)) (q (w 0x1c2c0f2400d802a 0x2ba41048019924e 0x1f3c2048137048e 0x179c43f8d1512e6) (w 0xb603a80af1112 0x14840e784a91101 0x1e6403a802d0126 0x8d43c281590f9a))) (q (q (w 0xb620281af03a2 0x223401680cf1105 0x5241cd85d10196 0x64c11985e70176) (w 0xbd41338b830ef6 0x2224443809d111e 0x5643f987cd10e6 0x1ae43eb862d0dce)) (q (w 0xc04f820313be 0x371a006c00d002a 0x564b28325064e 0x2132016c00d066a) (w 0x223204ec36b16fe 0x27e44288831682 0x19ac19c84db09dd 0x354401f87e50802)))))) (q (q (q (q (q (w 0xd5416683db134e 0x170c4c28abb06ae 0x8740cf88d115ea 0x1fa434e8885111a) (w 0x18b43a0895502b2 0x1ae437482350f0a 0x21cc0dc800d04ce 0x32e4448003110e)) (q (w 0x13b430d84d9152d 0x11bc20283cd0ba2 0x11cc242809308da 0x11ec211855f06be) (w 0x220c4468267161a 0x1a74439800d110e 0x8d43ce87850906 0x80c4ef81590fd2))) (q (q (w 0x33e44480030372 0x2a2435884450731 0x38622288bc81bf 0x24c54486b10792) (w 0x12d44ee862681df 0x3be07784031022 0x4941e5841f1229 0x24c51388f709fa)) (q (w 0x84c19d8b9881f7 0x167407d8403058e 0x26d4348868d104e 0x1f3407786590cea) (w 0x18b44aa81590fd2 0x221c13382350f0a 0x15bc6d240ef9106 0x1c0c38387130e1a)))) (q (q (q (w 0x4961688e2681f7 0x27642e884090a81 0x46c161413984ce 0x187418e89611216) (w 0x16a426e81390bd2 0x18b44aa87bd11d2 0x79208dc20313be 0x12fc1ac835501f6)) (q (w 0x21fc53c81250236 0x18b44aa819101de 0x2124133820313be 0x220c34e857b110e) (w 0x13bc16f888081df 0x8d43c787851826 0x330430e868c81f7 0xcdc2b48659058e))) (q (q (w 0x1fa45c786570ca6 0x99c10189df02b2 0x1ec100411b85d2 0xcf443f89ab058e) (w 0x12e427780fb0246 0xf441881930236 0x18b44aa888301de 0x221c13382350f0a)) (q (w 0x443981b9111a 0xc067800d0196 0x37c557407b9112 0x19bc0ac879906be) (w 0x1ec001800d1106 0x27405340cb9112 0x19bc50980cb19c2 0x1ec0168575001a))))) (q (q (q (q (w 0x17944e5409d8006 0x221c10189df1982 0x1ec0168569013a 0x1ee439800d0006) (w 0x29f42e8840508d5 0x22342cf85e71476 0x25543e68885111e 0x277c35c86e90c5a)) (q (w 0x221c13388890406 0x21cc001807b02b2 0x12dc446409d8372 0x221c04e857b111e) (w 0x1f343f989df1112 0x340dc81590406 0x276001807b10e6 0x1ec43981210051))) (q (q (w 0x32e090817c8053 0x222455783050051 0x23da014c4cb1106 0x15d452e846f16da) (w 0x12e442a883d0006 0x6bc3b38813079a 0x8d43c2809d001a 0x622067c4cb0052)) (q (w 0x92c23840df89f2 0x220449f8a45080a 0x1e3c04e8a5d01be 0x33c03d888f046a) (w 0x6bc41e88831c5e 0x14e457440298052 0x4dc12387670ab6 0x21fc68a87cf15ee)))) (q (q (q (w 0x222404e86890052 0x1e64441888f110e 0xc03d81590f9a 0x31cc44040298996) (w 0x20c420284eb0a52 0x277c424831f0ba2 0x56410180610fe6 0x222443982670bce)) (q (w 0x1ec4478003110e 0x62067c0291106 0xb344d3820907b6 0x15fc55d8043059e) (w 0x18b43a0821d0b86 0x19a200cc2350f0a 0x351c4bf83fd09b6 0x7945268927124a))) (q (q (w 0x642b787a50e16 0xc7c63e85d1015e 0x1b9c3c289df00ea 0x34cc3cc87cd0fe6) (w 0x18b411a820300c2 0xa413380cf02b2 0x221c44788830bce 0x1ec439800d1112)) (q (w 0x6604e86890006 0x249a014c4f90a8d 0x13fc0dc4061830e 0x55444040758032) (w 0x212445987d1089a 0x209c11a878510e6 0x2e9a03ac0751426 0x276491807b8972)))))))) (q (q (q (q (w 0x2042067c3d900e9 0x362c43f80df824a 0x71c07040ef89e6 0x19642b386b11512) (w 0x25ec06784911362 0x38600c8003001a 0x38443f8125027d 0x221c44680ef104e)) (q (w 0x33c03a88731112 0x64001800d12f6 0x2c2070c62d12aa 0x100c40880231956) (w 0x12da058c5e704ce 0x2c46c58b2d033e 0x34446888f0163 0x1fcc3e68acb0032))) (q (q (w 0x80c4ef862d12aa 0x3840ac88871112 0x1d443983350006 0x1794660888681c3) (w 0xb433785690d62 0x80c4ef800d10e6 0xb6001807501c2 0x122403781570e59)) (q (w 0x14f4485862507e2 0x204431786ad05e6 0x2ec41884030046 0x6427189830e42) (w 0x5643f987cd019e 0x101431686e712aa 0x179c43982670ba2 0x2224443802d111e)))) (q (q (q (w 0x1d4070820313be 0xe1c15e406f8006 0x24a444a87210176 0x350c2b4806f10fe) (w 0x21cc4448887111e 0x5643e6800d0032 0x80c4ef862d0dce 0xb4001807501c2)) (q (w 0x120c00c84cd005b 0x129406f406f9426 0x344bd85670e4a 0x22240e8801910e6) (w 0xb43168955110e 0x223203ac00300de 0x1f3456583350162 0x18b44aa81590fe6))) (q (q (w 0x2c610189df1112 0x20c431781951181 0x8a067c88f0e42 0x33c2b3889508e6) (w 0x1f3403a888f0162 0x34444888702b2 0xb40e8801910e6 0x2a2006c00300de)) (q (w 0x664440883103d2 0x442484eb02f6 0xe4c5c1814904ce 0x6e443982f50ef6) (w 0xcc003110e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,15772106807),(6,16107651127),(8,51513385890556177173616610987471011871),(10,9335174021861546049650),(12,626472620142096435499158134816),(13,76473745654668520271782003),(14,576949579216356897037319544974),(15,14161666199),(16,113811735593098),(17,111230030490288337657135151),(18,9187577556224219463794),(19,8486340006662694502431),(20,75264155653174848054763662),(21,129207314276466),(24,338961285132419011977617561165426862587935),(25,123708950954017),(26,623996742093032377857737351310),(28,626472924366164547868888203379),(29,8670956116768987545631),(30,123155772473377),(32,986372988575047778),(34,262474420308425731350280232983),(36,123709286490257),(37,123708950036513),(38,6862706768207549816859),(40,936862535705043083),(41,17044175241230),(42,14698537099),(43,1121528814138876018),(44,1058472921126355058),(45,9298240006267967348906),(46,8265123192964712226838),(48,103371680517779193178939417),(49,75264524642080826546430097),(51,1085496716705767610),(52,76170960747889305787523127),(53,1139547610090782834),(57,19109802615014026311653378775262093318),(60,9298240006267967594703),(61,1728534),(63,1008919576832303136),(66,23575160368203281872273414),(67,1085484072321990798),(68,8523233518453640355895),(70,981817158051037215),(71,75264524664630714949877807),(74,5050901891439676725387322205290543),(75,8782565639842110285384908540207126),(76,86446867058562751019614239),(77,9335137998010382950514),(78,1139547606868705302),(79,74961887327255409128775712),(80,34155733428286429455441947),(81,113813212053594),(82,5829819724262903169071),(83,123155906756641),(84,66195625320334924484649075),(85,871585958248666644077842006032),(86,7600770205733803311151),(90,11142198237931459846161),(91,747748126294438480562763456529),(93,94909975052706117683920943),(94,1035941174596657182),(95,1085454381278830623),(97,11419330876944643449414968183578153070633911828504),(98,113813010128911),(100,1013423726216323105),(101,932298452870889503),(102,8670983144970063560818),(104,138553499271200),(105,67706339863979995392180257),(106,594274089346003109689253003311),(110,1121523862712033394),(118,4969752433894334578095672135663663),(120,6678428504497019035787),(121,34760565182894980355907613),(125,21102738213475675284603105322635071525035285135389),(126,8485984209099603533871),(129,1139543212648259791),(130,12215058455),(132,1058469622188728434),(133,9335174030110903165042),(134,1139543212648161466),(136,9187537021628080119922),(137,17594266599438),(138,1139543212648317135),(140,13356005718149585920045),(143,120410281844875),(148,1396182408629633049),(150,4422025859583029519351496062369930),(151,9335174025161288335415),(152,86871620378763),(153,1540287702711590943),(154,309521583406466632557460201498),(155,1585335794821406800),(158,195611150781955346336275677201),(161,8486430060514978160714),(163,1612416773058781282),(165,14698045515),(166,65893319920805891824902175),(168,581898014790249665549031432214),(172,413),(173,139104395567159),(177,1035891143395065898),(182,119857237205085),(184,842258351462817825),(186,8264983605023549251617),(187,5111783787106089021596657205002286),(189,5131915129939209256279175743225883),(190,7637388925918326808598),(191,13893034119),(192,129207314800774),(193,5755866086190589894703),(194,9335137978769936285853),(199,539798683504857145659517665418),(201,3947868971642803986461),(203,1053968764427460658),(205,1396146124410445831),(206,369),(209,55616380669045303061651592),(212,72846451641938078321229871),(213,1117021915708129394),(216,1121528814138777807),(220,16644522030),(221,1288047087694594062),(222,1139539913844842610),(223,1288046537603203086),(224,4169401053256614141966),(225,188021991530521),(226,8670901992204095709206),(228,100948663623589305692340238),(229,837756402578751502),(230,940943842255763620476385353773),(233,1121520012877824033),(235,1139526166593814642),(236,86871620321313),(237,508960090313973785),(238,120398670979094),(240,9187564042676491477199),(241,67707889516591771647107163),(248,132506251944089),(249,563012631691485213),(251,801707261776519224),(254,4464625521828722827286),(257,416),(260,222104838832168),(268,13208413748962376736809),(274,66195440839381188409868402),(275,1121523315976552617),(276,123154966364193),(278,31736221446968253834412038),(282,428),(283,1139539913844990066),(284,132505043869742),(285,66528171450393),(287,282282669899700414925699801114),(293,13355114527),(295,15168348274),(297,30790016974870),(298,136355885154456),(299,127006882013353),(300,128103306305670),(301,53332018880544),(303,1085491217469513751),(310,1121520012877766689),(316,837764100167647279),(317,5503500310),(318,1053936882281431087),(319,409860003831472142),(320,9298240006267967193133),(322,896375582989850701324553248813),(324,284758549830683712087677796358),(329,7140116319970370113856100943118346),(330,53331615809553),(332,7674777888648294653999),(333,1121528813870252205),(334,55315034689386229911437448),(343,19109822793423367188100046196108943382),(347,927828394320977935),(348,581901641973924235914247233650),(349,360331405596942367),(353,1751943688910684175),(354,8523404688231003742240),(355,26391433527334),(361,155187536750620208121331455836306624733211),(362,4132304886632550826000),(365,9334903784441547784225),(366,76171181617869204861935649),(370,797231703320035375),(371,11142761253863632003114),(373,8892344040316117172248),(376,4036922185888840249218562394648995687376961574),(381,17531416866987303042629638),(385,2535600816404299764167284502118432),(386,120400214491167),(388,100617327632498),(389,102816350888050),(391,188030648770591),(392,465521978768795551508016021619),(393,837768498751094899),(397,14020088505352818483229),(401,1693419988130259017),(404,10551893420373029634070),(405,16980025523),(406,136904768463029),(407,1017933924591100018),(408,4612231017210728374301),(419,10551803340134145040398),(420,1139547610694230130),(421,4464621029224144486425),(422,557135586452599198144184713247),(424,9187564045425270448314),(429,1058472370161983627),(431,1585399025263312928),(432,9187564043223428407410),(433,1121528814138826959),(436,12618117944648166465558),(438,5111783787106199814651092227203186),(440,9187564032777866510481),(445,216440357003577609081793375633442158682142),(446,102266796490799),(469,76473450461714700194414639),(470,328070587713935261378736514046296269783071),(471,1085497268072366249),(473,10469253151),(477,29319808788890781904789527),(481,220457719136328),(489,8523413684433464639535),(496,75264524642109965081051183),(497,70730683825116388485349511),(498,3579028655864109285390),(500,15436669062),(505,13356357008817132494890),(506,623987673119707418546487427094),(507,9335137998015014060238),(508,1504258905759932430),(512,481917599077490714),(520,927828387811295254),(522,28110587807869520008265734),(523,32039412254177976394006534),(526,136904298446881),(532,1121520566727778418),(533,10200801303),(534,8670987648569691291695),(536,9335137998015013797935),(537,623997044324487282064853745711),(538,4888632708974676500066140877479958),(539,1630361895557537869),(545,1085497268072366281),(547,111611974221965),(549,1085496718316396658),(550,17594266632214),(552,1044962122310950958),(553,129207314800823),(554,8560329705972183736367),(556,1085494517749383337),(558,1085496718316494962),(559,9187564043225038725166),(560,72845344589573134576918664),(561,1080943080708104206),(573,6510215200),(574,563016480385097808),(575,71032952232041246001872943),(577,16644522142),(579,11437499272096421175327),(584,9335106467318923386994),(587,34155991687194967395319822),(593,851239157404917786),(597,130304208887976),(598,596753295262052562554144948255),(602,91277847348960285098778641),(607,1360118426701742121),(613,376862),(616,120410684416114),(623,1139547610694819954),(625,1121520016166215837),(627,93700938512092443804319782),(630,22951903302),(631,22951903254),(632,22951804950),(648,1558296054712647754),(649,1558296054712647706),(650,1558296054712582170),(651,1382630926206517263),(657,10604478497),(661,463901001410535438),(662,8892371075658583056529),(663,9187564043226247192749),(664,563013732679770189),(673,563013731606028348),(680,10552465435251139936287),(685,193520556802128),(687,193520556802080),(688,1585320401323032608),(697,129208120270962),(699,15436898419),(700,15705333875),(711,13208337187767436369967),(712,132506251927705),(725,1053968764359983142),(735,14630674454),(737,463901001343385614),(739,30238717501454),(741,1139543210299195573),(745,1058466322847948881),(747,8670956112923382145139),(765,1139547061341741208),(771,1058458625931321514),(775,1139544859902058653),(780,936862535235395729),(783,355810211233259546),(786,1657386792527921200),(788,1657386792259289136),(789,1058466322714157213),(790,432),(791,481918149437284378),(796,1085481871217631337),(797,515045622238861879591110434838),(807,1139547610090717298),(808,134155586650226),(809,134154512908402),(811,124258908258418),(823,139104933027954),(824,136905641074802),(825,136905640812658),(826,139104664330354),(827,139104664068210),(828,11437526317883374034969),(831,517973337956999210),(832,9335169523759611019379),(834,138554908246131),(835,626472924365934841745554718834),(838,206716307144808),(841,206716307046456),(852,1711436585663037500),(853,1711436585662906428),(855,6912860182),(860,420),(863,1121525515335147634),(865,13356510187279153061935),(866,53332421107737),(873,409868250168680467),(875,34456525915544702910005266),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,63779392675890),(880,3449143),(881,16711950540),(882,3514655),(883,3547451),(884,3449191),(886,66526963794000),(889,139104395681965),(890,12618554831202262343750),(891,3383583),(894,10588678822130062974990),(896,3547423),(901,3318049),(902,218256548134952),(903,220455571390504),(904,216059672625224),(905,3187043),(907,128655343083563),(912,138550948626493),(916,355810211233259542),(921,1666430276136091730),(925,12214067223),(926,1400676665629884454),(927,123705662603297),(928,3547447),(930,1396214294466838550),(935,542281209981927381692559122446),(939,1288059732145463322),(942,222656742391880),(944,68725987041312),(945,10589363421503983714326),(946,224306009833544),(947,4698071071),(948,188023401209878),(951,58830449360938),(953,3481935),(954,3514703),(957,481918149437308975),(958,7748177509188844838934),(960,28723617905),(962,3514711),(965,9335065914028267380889),(967,3514715),(973,1121528814138679501),(974,3514721),(980,2066283055127843823630),(982,139103993348269),(990,8121024568),(991,123709018071197),(992,7564079388915934544008),(996,1058472919313989746),(997,1099002568523808882),(999,4612194984015663063088),(1003,3449203),(1009,517972787932028935),(1013,3449209),(1014,3025581310300999901198),(1018,563016481593065532),(1020,86441553765684210439544854),(1021,3383659),(1023,119857236893723),(1024,91579931274956693160673286),(1026,1035948324778795213),(1027,66526963695648),(1030,307043890308155370335036063782),(1033,188021991727135),(1035,270248416054075421),(1039,9298275991627162722397),(1042,837756402310529047),(1046,12618090910404474822671),(1049,1499182),(1053,8634085119684489592865),(1054,123155906691105),(1056,1531950),(1062,139104932561010),(1066,15436726343),(1082,1585335794820972573),(1098,136904298438801),(1102,111229440108902988961873999),(1108,15033040928),(1109,76170591758938245439946782),(1110,18943669410329915171187442776304508942),(1111,1085496717980688557),(1112,1121528813870391469),(1113,83566574952471),(1114,9187564044872695849074),(1118,1067469673812541582),(1119,1085491219147604110),(1120,563012083009683516),(1121,11142342353119804121105),(1122,1053962723623813234),(1124,1058459725644046478),(1126,231461828321302),(1127,1058473471284658290),(1128,1693419988130340967),(1130,6368825186185023938097789209231366),(1133,886458763679755531976452726806),(1134,37783396483986388672765985),(1137,436892599731879950),(1141,3481959),(1142,517972787932479526),(1144,9150666051479267770566),(1145,116562125701262),(1146,14020088509751536082989),(1147,116562259992721),(1148,1139531116543623282),(1150,11142297321521979711530),(1152,1085494517749325969),(1153,114363101986887),(1156,10551947470165694996494),(1157,11142315338119512449038),(1158,842271545871089778),(1164,129207314800844),(1168,9187564043223495475352),(1169,1139547609016713330),(1173,11437499269896189689875),(1174,8744693534779314937998),(1175,3416379),(1178,120410416455834),(1179,3481903),(1180,15101141152),(1182,12322934001327489499150),(1183,119859249930267),(1184,120410080534662),(1185,120407194820742),(1186,1697887849535553558),(1188,3449175),(1189,132506252337312),(1194,3547439),(1196,8486430115495793778730),(1202,1139547610090455154),(1203,3416411),(1207,132506252320928),(1208,4169428061659701960721),(1209,13577731441903123890273),(1212,2941271),(1213,1139542662825287794),(1215,563013732679901276),(1216,1116992773346967574),(1219,8633787858466026315806),(1221,188031119024150),(1222,132505111175335),(1224,16174882992),(1227,94905289007684416478355482),(1230,9298244509318241452204),(1232,37782916774041237999403034),(1233,108207494967663784778072111),(1234,623994324019996184319509495980),(1235,1918659564040838266886),(1236,32340684347767820887670790),(1237,11142315338119445266446),(1238,13651153631026661179442),(1241,132505379938511),(1243,13208332681418425950255),(1246,120410818691186),(1248,1139543212648317098),(1249,9298276030116244635762),(1251,3800385095994014294027),(1254,1121528813870399694),(1256,1139547607003365490),(1257,3481963),(1260,109411771653779054783848495),(1261,139104932438130),(1263,3416427),(1270,139100368904306),(1271,188023401234511),(1272,1121511768218574962),(1273,1612416774937829446),(1275,1058470170803470504),(1276,93700311349817185785012246),(1277,4612203994514123972650),(1278,128658296430691),(1284,1302582),(1287,113652309244507547402813512),(1288,100066162573335),(1289,1302574),(1291,9187564045424129581225),(1292,113652751979878864227467348),(1294,124259109585010),(1296,940939013525403965817992208413),(1297,50583642456090),(1299,954876934013198478),(1302,9187537018878160076914),(1304,8671010166567827783815),(1305,13356005721448725102666),(1306,1121528813870252208),(1307,986399381619105906),(1308,3357681261970483920902),(1310,15101165721),(1313,10551947467966671740957),(1314,12765709902292852490266),(1315,1139539913509396685),(1316,1139539913509298381),(1318,1540284404378034201),(1323,1085494518957400233),(1324,12987052816778052313120),(1328,113260301246479),(1331,8634058125577939419334),(1332,129206173646947),(1335,1058459725509836934),(1339,114363102478471),(1343,1121520564580032626),(1344,1013430325232271517),(1345,1035942277397692616),(1347,986400482003206258),(1348,1139544862251368652),(1350,1121523315976364201),(1351,1121520564311597170),(1352,8671014676764458287218),(1353,1044962122311254216),(1355,930968390707639553604031447112),(1356,94904624852840169098043423),(1357,1058472370229600461),(1358,67707483562114764608946209),(1360,123153691680859),(1365,27506124898062205689487366),(1367,113257281757216),(1369,1121528814205984976),(1371,15090724699382107717642),(1373,1396148323769171987),(1375,58830448975883),(1381,424),(1384,14698102867),(1386,9335137998015349612658),(1388,1139534962686836850),(1389,1612345298024603689),(1392,1121511768487010418),(1393,9298240006267967471818),(1394,188024206614598),(1395,91819019985034),(1399,8634112154473641828406),(1402,91277847448039477437923375),(1404,76473450479741743960539250),(1405,9335174029561348923596),(1408,14697455643),(1410,15436726294),(1411,139104396075189),(1413,1139534963089514610),(1417,57181517660198),(1419,30238717501466),(1420,1017933374499733618),(1421,9335174026812368273522),(1425,1139514621117661341),(1427,1085496717980950733),(1429,198465338834984),(1430,136351656902713),(1432,120409073803378),(1434,127008761258150),(1435,517972787932512298),(1444,9298244509318174744777),(1446,9335174030109628235890),(1448,139104597450957),(1449,1058466323184050376),(1450,1085496718383489169),(1453,1121523315976560841),(1456,16711778457),(1457,1121528814138884321),(1458,9298280537012527595635),(1459,1139547610493149365),(1460,139104597008565),(1461,139104932552885),(1463,1612416766616059942),(1464,139102516641906),(1465,139103992914077),(1468,569514684466311517818929283094),(1473,4243233054552609906714),(1477,130306826453197),(1489,123708950945945),(1491,671766),(1493,76171182131349938307481675),(1494,563003285842821152),(1496,13651153627726985224245),(1497,4612212999513684181024),(1499,1288059732145463310),(1503,9298167919527810482208),(1504,1657439569421631536),(1505,211686776753012753),(1506,9298244509318241714379),(1507,1058460275534569670),(1508,76171514199766512648708300),(1510,139104396075212),(1511,1121528812326559913),(1512,11142887295272188502030),(1532,1121530463137489065),(1538,1139543211507310793),(1542,205060126621702),(1552,1824007878944710662),(1556,14631461010),(1561,123705595469969),(1562,896306371543924372040243961903),(1569,94905289007702009469853725),(1570,1040448076048335047),(1582,1040445877024710791),(1583,127007486189734),(1585,31131758528153741401669642),(1586,13651113095329869160503),(1591,11437499272096421175334),(1592,127008760782983),(1593,120410080534685),(1597,1121528813870399654),(1598,11585118260682304167978),(1602,1121528814205788361),(1605,129207784546474),(1606,1040455772562309254),(1612,921139219441970303187357696050),(1613,224308023312483),(1616,62870636635070971071570062),(1618,120410080518283),(1621,13577348635934797389872),(1622,1085466478122467473),(1624,1121528814205984944),(1629,132505379938449),(1630,120410617634973),(1632,13355929156955920621615),(1641,1121524415823773900),(1646,8892344068353730928655),(1647,8634058125027780444298),(1648,123155906789409),(1649,139103993176252),(1650,8855364996965891448886),(1652,129206643695786),(1653,7600878300365559554063),(1660,129207314800794),(1663,13356577678601401155626),(1664,27506087995557513233948701),(1674,131955220553809),(1675,13355924648408021327914),(1676,9150404784419448447030),(1679,120410080764061),(1683,11437499272096421175318),(1688,1085495067438088337),(1690,12322888955435275378719),(1691,1396146674501730335),(1694,1819518574713471015),(1697,109412398870107956040917039),(1698,720662262378037309),(1700,1837537373954220104),(1704,1842038771873669164),(1709,1040445877024596103),(1716,1121530463808970936),(1718,127008760971369),(1720,1139539912234213546),(1724,136905372737745),(1726,1751930493697449994),(1730,136905372737696),(1733,15100747921),(1738,891425031574052344718489354278),(1739,11437526291494759424041),(1740,6288294709540321106910483858055195),(1744,9335174032310597722319),(1747,1823983689688825871),(1752,132506251944081),(1763,139104932561077),(1765,1010267275345448851108805279782),(1767,123708950945937),(1770,138553095626784),(1772,1085494517682217105),(1773,13208332681419029930031),(1774,1121528813870096557),(1776,139104396075196),(1777,1121528812259319953),(1779,109411771653780155100643355),(1781,8707921672962383143112),(1787,113259361722383),(1789,139100906021032),(1791,981884780364947479),(1801,297137952068360558589661208616),(1804,9187564045425673101465),(1808,1558308699096301594),(1809,132503030800430),(1810,1121528814138876129),(1814,108203104088588605979025455),(1821,14905478146905801613352),(1825,1040455771018895529),(1828,12322934004627232382990),(1830,11142761248908380553254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c1f6840b0ec9 0x2b94288865d0dda 0x31940bd816702d2 0x20c405488810986) (w 0x640e881930336 0x1e3c3c28267111a 0x1f5c3168741046a 0xe4c5c181490d72)) (q (w 0x6e443982f50ef6 0x221200cc003110e 0x84c10e87bd1ada 0x15e400c8b2d18de) (w 0x1d044468873066a 0x6600181b90c5a 0xb24408806d1941 0x99c57a80b70b86))) (q (q (w 0x1b0c2ca402d88e6 0x22142db898d0c62 0x11cc4f68211005a 0x21cc0ad81e908f6) (w 0x18b44aa80011092 0x221c0dc820313be 0x220c00c8003001a 0xbc2238940805b)) (q (w 0x1b40f780db01b2 0x2dc2e182c91022 0x1be239826715ea 0x1d600584d10a3d) (w 0x2c662e80551286 0x16b450782070cd5 0x1c4454b87e10f66 0x2c443f8a590786)))) (q (q (q (w 0x5b429b806f110a 0x11ec2af8473087a 0x1a7430b802d1062 0x2124446887302b6) (w 0x1fa411a879d0002 0x6e4316895502b2 0x64001800d110e 0x7430c402d9106)) (q (w 0x21fc00ecd310942 0x20440f287030586 0x2aec164806d0166 0x221410e8af50b86) (w 0x1be0e882671092 0x106c0588499150d 0x18ba067cc7302de 0x1ac41c985e51bce))) (q (q (w 0x277c133867516e2 0x311412b40db8406 0x36c4d984590756 0x376440884b50dda) (w 0x33c44089ed0422 0xeba067c62d12aa 0x174410885690bca 0x31cc20289ed0ede)) (q (w 0x61206dc20313be 0x17942b48443075e 0x36c44089d91a2e 0x64403780cf10fe) (w 0x2554133884902b6 0x80c4ef862d0e82 0x27bc19c81f680df 0x1b400e887f0d5e))))) (q (q (q (q (w 0x221457a85c30592 0xba44438267111a 0x84425c81d6819f 0xba40ad8dd901f6) (w 0xcf422b89aa81b7 0x12e43b784ef09da 0x19dc56c86530ad2 0x23e465d89010422)) (q (w 0x36c43f81831102 0x20c40c982e9019e 0xb40e8806f007a 0x2124446815b0276) (w 0x1e1443982670002 0x6e43168955046a 0x64001800d110e 0x7f4526402d9106))) (q (q (w 0x2cb44138335020a 0xcd44418019005a 0x6611a8785111a 0x31bc12f80f31061) (w 0x18b43a083351a4e 0xb40828368805b 0x1e1400c81f1165a 0x223442481b9046a)) (q (w 0xc19a8873110e 0x7200cc00d0002 0xf60f5801d8126 0x2482037cb2b0b61) (w 0x1154304824d16c2 0x16cc2ca808f07c2 0x9e01384ca811f 0x27f4133821d05e1)))) (q (q (q (w 0x277c3748887110a 0x1ad2049c6b90406 0x1144108867d065a 0xc19a8579011e) (w 0x3400c85b302b6 0x33e0908848811f 0x18b43a08d271426 0x1a74001809310e6)) (q (w 0xa341bc40db90e6 0x1f8438782630cfe 0x27f41908c9915b6 0x1b9c4438197110a) (w 0x1ae43eb86e90c5a 0xc43982f501b6 0x5400c86890d3a 0x6400183350aea))) (q (q (w 0x4ba047c08f002b 0x16cc047866f16a2 0x560068019002a 0x4642438adb0021) (w 0x27f444788490cc6 0x1c044438197110a 0x277c374862d0e82 0x284c35c82f50406)) (q (w 0x1dec3508cc08023 0x221c0cb89fd0126 0x6617a820313be 0xc013808f90e6) (w 0x20f411c8068804f 0x54013800d1426 0x21cc00c88730006 0x12c00840198006)))))) (q (q (q (q (q (w 0x5400c887300d2 0xc04740118006 0x2dbc5e240118022 0x26cc043846d079a) (w 0x26f42568bc88033 0x1d843ab88810292 0x223c424800100fe 0x1c04008800d1106)) (q (w 0x9e00180150c5a 0x3443981e10119 0x484357404b8002 0x2124025806990fe) (w 0x284c013c027110a 0x20440f4801c8097 0x209c05b883110fe 0x19e445488750606))) (q (q (w 0x1e64008800d0a12 0x223c013874102b2 0x18b44aa8af50592 0x2214439888704ce) (w 0x220c0258003002a 0x220c00a8dd5111a 0x163c040822c810f 0x10a400c887f138e)) (q (w 0x1fcc2ba81cd1576 0x1ae4374874102b2 0x255457a820313be 0x18b43738c7d043a) (w 0x99c2e1806d111e 0x544428873110e 0x44006804b0006 0x20c401e8810811b)))) (q (q (q (w 0x3f462180b710fe 0x21c0468881175a 0x9c373800d1106 0x221457a82c9111e) (w 0x25540258873110e 0xf600180150c5a 0x18ba043cdb11bed 0x138c04687210ffe)) (q (w 0x1b401e8087006a 0x221c44282670b86 0x21cc0018015001a 0x2f22013c0270096) (w 0x21201ec9b3100a 0xce43b484f107b6 0x2cc317877b007e 0x170c55d83570186))) (q (q (w 0x8741bd867918fa 0x2234424826715ea 0x1d044aa80010372 0x8d43c2862d0dce) (w 0x21cc0138003110e 0x220c00a888f110a 0x212411c80688097 0x9c5098885107a)) (q (w 0x13e400c4069801a 0x1ba419a80a712b2 0x170c036821d0d72 0x7344d34019910a) (w 0x271c2c78081048e 0x204400c801d10fe 0x170c1648abb0166 0x99c57a821d18fa))))) (q (q (q (q (w 0x2214447804b00d2 0x1fcc008800d10e6 0x1b9c3a0895502b2 0x277c35c86e90c5a) (w 0x221c0e880150406 0x2008c0270006 0x3450988491b0a 0x66008802703a2)) (q (w 0x215c428867905d5 0x18b43a0800d0002 0x9c29180190022 0x9c0e8800d1b0a) (w 0xd4043401d8022 0x221413385c300da 0x540068873110e 0x7400c80110006))) (q (q (w 0x646c2800c8033 0x4601381d10022 0x283a00cc4290079 0x1edc403868d07e2) (w 0x196c6cb88f50dba 0x15ec006861705ea 0x5643f987e90022 0x1b9c1338c7d0e82)) (q (w 0x5444788730c5a 0x201c23980b0803b 0x9e00880151baa 0x375413385090605) (w 0x21cc00e802710fe 0x2ea00ec015111e 0xb417a8b2d0b22 0x340018015066a)))) (q (q (q (w 0x2c43ff402790e6 0x12743df87210c5e 0x3400a801110e6 0x7c44628506805b) (w 0xbcc6fb81c8807b 0x260423984af09ae 0x97c2c887bf0796 0x22040c181ed12de)) (q (w 0x9c016887f007a 0x223400e88831692 0x400888731092 0x8d43ba862d0dce) (w 0xc00a800d110e 0x1bb200ec1b9066a 0x2f440f286a50172 0x11c01f870b0ba2))) (q (q (w 0x66c47a89a70412 0x8ec074877b1b2e 0xbd432d89ad0662 0x5643f980011706) (w 0x1ae43eb874112aa 0x99c63e820313be 0x18b437381b9110e 0x5444788730006)) (q (w 0xfe00e888d1106 0x8543de8247058d 0xa14386404786ae 0x12e38187070e26) (w 0x1d7409183ed09e1 0x17b446a86650412 0x55c37686ab0bde 0xe7429d89970636))))))) (q (q (q (q (q (q (w 0x8d43c281590fe6 0x11c31686e718fa 0x184094406984ce 0x1e14316874106b2) (w 0x326c3b74061846a 0x14840e684050dba 0x12d423e888102de 0x1a4418806103ca)) (q (w 0x220c01f80470096 0x5643f980110af6 0x7410189df12aa 0x31f444680011092) (w 0x1b9c0dc888704ce 0x223c43980030c5a 0x184413401d802a 0xf444081830b22))) (q (q (w 0x2d24013802d10fe 0x221c424888d003a 0x1b9c000801110e6 0xc00a800d0c5a) (w 0x32c03f40018372 0x764418a131092 0x21cc0088a130111 0x8a422f8176804f)) (q (w 0x3419a801d004e 0x760008011002a 0xbd463d821309cd 0x13c2013c3350af2) (w 0x19cc0828d6913f2 0x2674711821109fe 0xcd400e80271162 0x1d0400880010b66)))) (q (q (q (w 0x21cc11a87850c5a 0x760018015001a 0x86c46a86a50ab5 0x242c1568043042a) (w 0x11cc6bc82c91106 0x1dbc2f28ab31962 0x99c2b481191982 0x1b9c4ef801d0866)) (q (w 0x18b4101879912aa 0x21cc443888f02b2 0xc00a800d066a 0x2192000c0010022) (w 0x44304003977e 0x2bea008c833001b 0x10ac0e240158792 0xee4241401d9092))) (q (q (w 0x45044027801a 0xf61be8010805b 0x113413f800f00e5 0x212449f88831102) (w 0x15dc21685c9089e 0x72007c8730022 0xd7c03688c916c2 0x1b943ce88811212)) (q (w 0x21cc00782350076 0xf200ec849004e 0xb1400e403b88a6 0x29bc4fb403f8076) (w 0x2a345ad8a8f012a 0x4400e803f0ae6 0x76013803d02fe 0x9c00e8a490dc5))))) (q (q (q (q (w 0x373c418403f8aee 0x259c51080479022 0x80c3f986e700e2 0x22040ac862d04fe) (w 0x21cc0088849111e 0x442bb842d007e 0x137c00e403f803a 0x72025c03f004e)) (q (w 0x11a034c03f0212 0x4413f81f300e2 0x2124447888110e6 0x1a4025803f003a) (w 0x21241a68880807f 0x5fc0c08047807a 0xec02c801d007a 0xf2a00ec01d007e))) (q (q (w 0xdc1f488f7178e 0x2c09381a309f2 0x20f4670817f06b6 0x9e201bc0a706ce) (w 0x35c424a805116e6 0xfe013801116c2 0x29c01f81e3111d 0xec440883d19c2)) (q (w 0xae4005403f803a 0x15cc5468b5b012a 0x4401b803b007e 0x74013803d02fe) (w 0x289a00ec01d0066 0x540dd881100da 0x10144aa804d1186 0x1dbc372862d111e)))) (q (q (q (w 0x1c5c4fe823513f6 0x744428849110e 0x5601388890022 0xee02a832f0015) (w 0x8fa01fc57502fe 0x44398887127e 0xfe01f804b8022 0xab46d382cf0411)) (q (w 0xf2034cc631356 0x212400a801d007e 0x179c0a585d0802b 0x15401c8021111e) (w 0xf42bc82c516b6 0x1c5c4438889002a 0x4400e820313be 0x15403a4015804e))) (q (q (w 0x5411f804b0292 0x21cc01e817f0002 0x56008801d110e 0x2c18484d11245) (w 0x3112010c17f00aa 0xfe47b846f00a2 0x19bc5fc89f113a1 0x5600a884880e7)) (q (w 0x9c27d8039008d 0x20c2023c015003a 0x20446e78721102e 0x255443987171186) (w 0x11c03ac0110c5a 0x11e00a801d1112 0x19bc4bd85750f95 0x3e44ed868680ff)))))) (q (q (q (q (q (w 0x1fc039801f1852 0x1d4444401f8042 0x7400a8047003e 0x564248027007a) (w 0x1dc38682170565 0xbbc1cf80690ea6 0x134200862f05f2 0x15ac34e862d12aa)) (q (w 0x44133867f0bd6 0x221c1d98191110a 0x54444801d10e6 0x594251818e803f) (w 0x1254032888100a2 0x7c5ad8b610072 0xecc0e88011004e 0x221c439883d014e))) (q (q (w 0x7e00a801d0af2 0x68c0d280c1144d 0x49c07f817309f2 0x7440bf80550016) (w 0xe60538367107a 0x7c44781e31101 0xe41f98888808f 0x277c00f888f008e)) (q (w 0xf41d980270406 0x4400e888704ce 0x1aa00fc01510e6 0x131403440398042) (w 0x291429484131446 0xc641cd88891106 0x22040b28a990c5e 0x255401c888f0076)))) (q (q (q (w 0x80c316892f12ce 0x99c0bf8575110a 0x183c5914039910e 0x19bc4268b6117f2) (w 0x29c02a82248077 0xf2c032818e808f 0x20f40e884f90a02 0x5fc00a8047014e)) (q (w 0xfa026c03d004e 0x134045803f89f2 0x9c00a80a7107a 0x179c55089a0809b) (w 0x1341c9888904ce 0x223c023888102ca 0x221c00f80390076 0x5fc00880a710e6))) (q (q (w 0x541d9801d004e 0x541d980c9007a 0x52c00540159092 0x44443871702c6) (w 0x3c01e817f00aa 0x101406281ba803b 0x220c0b1893f08f6 0x8d437288870e2e)) (q (w 0x3e00e800f0022 0x1aea00ec79b1799 0x182c14d8ddd1b42 0x742bc8a8d0422) (w 0x204200fc5b316ce 0xb1c03882c91a62 0x4444387171356 0x31ec109862d12aa))))) (q (q (q (q (w 0x9c2d988730af2 0x5400781b10073 0x20941fa4047804e 0xeb4440404d90f2) (w 0x11c70c804d089e 0x3c01e8011003e 0x3c01c8027002a 0x43400a400f802a)) (q (w 0x15d41278b4c8073 0xf40108c050072 0x344010c015004e 0x3c00a80671232) (w 0x12c2ba80188073 0x5400780210072 0x2e2c5594019804e 0x194c3388bc91366))) (q (q (w 0x2c085830909a2 0xf4025817f00aa 0x9c00a80190896 0x2f14236400f801e) (w 0x3e00788488033 0x22fc010c0c705c9 0x7c5e285791c86 0x16cc2978e25146a)) (q (w 0xe624e8d8503c2 0x9c00a8363001d 0x6ec03688be808f 0x1c5c0b1893f080a) (w 0x8d43728011110e 0xf400a800f0072 0xe60088047004e 0x390c45f80211b09)))) (q (q (q (w 0x28d400f8bc50af2 0xe42d9852f1c4a 0x12740138011007a 0x9a00fc015001e) (w 0x12a01cc01506a2 0x3c013803903c2 0x3b201cc01f002a 0x8ac5fc80a50262)) (q (w 0x36140638a5706ca 0x1b8c22288bd0422 0x28d427a836109fe 0x7c01c852f1566) (w 0x9c008803d02fe 0x212400a800f093a 0x10146428a82801f 0x7e33f8b370bca))) (q (q (w 0x7c27c88b506e1 0x221401b888704ce 0x20f46f184a1014e 0x19419681ac803f) (w 0x35a45b082110666 0x378c00f85b30536 0x20f443983670942 0x4401e80a719c2)) (q (w 0x3c0e88027002a 0x3e016800f0066 0x564448883155e 0x4415b846310fd) (w 0x5444a801f801e 0xd1c41840158906 0x3c439884914c2 0x4411a86e5002a)))))))) (q (q (q (q (q (q (q (w 0x221a006c00d0772 0x21245308881115a 0x56007800110e6 0x21244418d150575) (w 0xf54008800f10fe 0x9b4007887f110a 0x2202019c00d004e 0x1fe4194893d1602)) (q (w 0x21fc424888314c2 0x1cca01bc873001e 0xe6646834f0ad2 0x354108804f01e1) (w 0x393412e8ce90c0e 0x130c01c82130456 0xf2c212811f1102 0x441b381d109f2))) (q (q (w 0x1ae43eb8acb126e 0x44308501001e 0x17c05380270066 0xf600f800d19c2) (w 0x2c01e8107006d 0x1b9456587730022 0x220201bc889046a 0xe407a84c30bae)) (q (w 0x49c1b3800f069e 0xe6053800110c2 0x83c14b8ce30d09 0x163406a80d90d36) (w 0x393412e8c8b19d2 0xf2c03280390426 0xdc00480ad09f2 0x441b38ce103a2)))) (q (q (q (w 0x1ae43eb8acb126e 0x44308501001e 0x29c00f80270066 0xa741894009801a) (w 0x8c4095802f069e 0x443081d1000e 0x99c173859a806f 0xf9c00488870af2)) (q (w 0x2b2c49b8501006e 0x21cc670801f0066 0x21840538367001e 0x440138001001a) (w 0x84413a812c8013 0x15cc35f8c8b151a 0x443081d10222 0x16642ce889c806f))) (q (q (w 0x25543e68e4d0426 0x3c43f87c30ff6 0x21cc4438267111e 0xcbc08f800a8073) (w 0x350c61a85691102 0x443083e70072 0x21cc670800f10fe 0xf60068887111e)) (q (w 0x5243e986e706fd 0x1f0416485210c4a 0x2a4c638859d01a6 0x194007887303a2) (w 0xd3c174802f19c2 0x8c405383670256 0xe2023c00110c2 0x3b4660869b0b16))))) (q (q (q (q (w 0x29c1b388730ad2 0x221c2f3800110c2 0xe6006888f1112 0x2a4c02386950f95) (w 0xf4118812b0072 0xdc44382670bce 0x140427c83cb00ca 0x44004803b111e)) (q (w 0x3c0538ce110e6 0x2224019800110c2 0x9b400f800d004e 0xb40068027003e) (w 0x1d9412d89ee8013 0x5841fc8ab708f2 0x238c38087730f0a 0x18b456582350c3e))) (q (q (w 0x21fc4418a61110a 0x72a006c00f10e6 0x342c8800f14c2 0x2042006c0090022) (w 0x3c2a8401f912a 0x9e00882350dca 0x21fa006c849001a 0x6c408800f052a)) (q (w 0x3400788830012 0x1e7414940338906 0x187c11a81610dca 0xcc447800f10fe) (w 0x44439888314c2 0x15c00a4033801e 0x2184018857b0012 0x4019801110fe)))) (q (q (q (w 0x342418009001e 0x3427f8026801b 0x2202006c8490906 0x160a00ac883029a) (w 0x15ac66082c90c72 0x21cc004888717a2 0x120c5938b60804f 0x10c444780150012)) (q (w 0xf541fc8473004e 0x1dd42bb80a7110a 0x23ac10189df046a 0x20c31689551596) (w 0x44004800d10fe 0x120c0048d85001e 0x46424800d03a2 0xcb408080650359))) (q (q (w 0x33841b38b6516c2 0x3443081d1014e 0x3c00d85b30002 0x2d8c24180090022) (w 0x16cc00789cd0af2 0x4600480110906 0x5600480bf1091 0x285c51689f316a9)) (q (w 0xbc056401b894e 0x220423080d9194a 0x221c5e8840d0592 0x20c69a84050036) (w 0x25543b988eb1066 0x22141ea862d1596 0x194439800f10fe 0x36140538b61094e)))))) (q (q (q (q (q (w 0x443081d10a46 0x3400a80090022 0x14b4108400f8906 0x212200dc36100c6) (w 0x3614053801b001e 0x218400a80110a46 0x4241800d03a2 0xdbc000c02d0012)) (q (w 0x361d180008013 0x2007c3a10001 0x2434000401184e6 0x6e0bc8000802b) (w 0x2013c3890001 0xe9c000402d8722 0xc6004826e805f 0x2019c00905fd))) (q (q (w 0x210400040378762 0xee1da80008073 0x201ec38b0001 0xe3c0004047871a) (w 0x1361c080008097 0x2027c3830001 0x28dc00040518616 0x1965b5800080bf)) (q (w 0x2033ca7f0001 0x2b840004069997a 0x1ce585800080d7 0x203acb310001) (w 0x5d4000407f82e2 0x2166fd80008103 0x2043c0090dad 0x2a040004089915e)))) (q (q (q (w 0x23616d80008117 0x2047c00905f5 0x18ac00040938de6 0x2963c58000812b) (w 0x2056cd1f0001 0xc4400040b196d2 0x11600480448003 0xb4a04bc009012d)) (q (w 0x2bbc32440098012 0x2ce08b80e301ca 0x190a013c0271099 0x2de57788711a32) (w 0x11343c78e211bfd 0x4cc44240b9846a 0x11ba05dc86110fe 0x3062b58019028e))) (q (q (w 0x2c12061c73d0689 0x2592062c8610242 0x1e1437a4027804e 0x290c44040c7846a) (w 0x33fc44340c990c2 0xe467c89588197 0x21243f6886081a7 0x233206aca6110aa)) (q (w 0x1140dd40d98242 0x18f446840458226 0x8742cf83451626 0x2124442888d0242) (w 0x1ae437081590fd2 0x222443080db8072 0x16e02d802c81bf 0xbb444186c506b9))))) (q (q (q (q (w 0xd1411e88950e8e 0x34dc10888311842 0x1eb452187570242 0x298403e8cf91102) (w 0x1a242bb85c9008a 0x1b8411a86e501be 0x221410e88490d72 0xaba070c03910c2)) (q (w 0x168c40680e38242 0x38444389a30b56 0x21844b8821d1022 0x23ac34e8849110a) (w 0x38644480391596 0x8241768d990171 0x24dc16382cf059a 0x87435c86e11596))) (q (q (w 0x97414080308173 0x1b4c6d3871f0172 0x23244408ae3080a 0x1b4530807700f2) (w 0x22144b880451022 0x8d437285c90aee 0x2e642488610063 0x8744fd85a301c5)) (q (w 0x221444788871346 0x2184071cacb11d6 0x38444480b91092 0x20b42e140b98072) (w 0xd14174802d04ba 0x1b8411a87850242 0x2204442821d0d72 0x29c670802f0152)))) (q (q (q (w 0x2a6424841d03a2 0x369c71d40e190c2 0x24dc2e182c7097e 0x16a072c21d1596) (w 0xbdc17680e504ba 0x87469b834505d2 0x1ae43708577110a 0x212401c88610242)) (q (w 0xf6c144405b9112 0x27ec47685a3068a 0x223c44389a3043a 0xe4072c121110a) (w 0x1b8456588eb10c2 0x38402d88490d72 0x37c05c88890072 0x17f402786808173))) (q (q (w 0x13e05c85771382 0x26a4176865f032d 0x203415780b3023a 0x268c10e85a711da) (w 0x22144468861110e 0x1f5c56588eb1092 0x1a7402780e18d72 0x974069404f8072)) (q (w 0x34e08a89c107ee 0x9a46ca8d7d0f61 0x844406823d055e 0x27f410e815b136e) (w 0x21244428861110e 0x2b2c475869d0c2e 0xe4027868901a6 0x112027c0b90aee))))))) (q (q (q (q (q (q (w 0x362022c2350dca 0x11435c8a6119f2 0x212444280390b92 0xd5419f40d390c2) (w 0x86410440d985da 0x9a4130856b0db2 0x170c02280b3023a 0x1f5c56588eb0226)) (q (w 0x1ae4370821d01b2 0x9a436d8dca81b3 0x170c059811d048e 0x1ae43eb81130a56) (w 0x2b2c475821d0b0a 0x3b625089028167 0x2984077c8110b56 0x87406c806d00e2))) (q (q (w 0x36601c8885111a 0x1f8c2f78043134d 0x10e2e1867f0ede 0x105206cc0d91091) (w 0xc643fa86a90882 0x23b2078c0eb011e 0x2afc078821f002e 0x8d437281130376)) (q (w 0x1ae43eb86450fe6 0x5e0ac87e90646 0x219c18c8d490fe9 0x33ac01a808f0db6) (w 0x5c036807d00ee 0x21ac322832301d6 0x21c4577886f1a32 0x3644348845016e)))) (q (q (q (w 0x56435c87e90fae 0x13c05c803901a6 0x8740908344802f 0xd601c86b90dc2) (w 0x16146ca82491a6d 0x1284055408f843a 0x33e4237847319ba 0xf34530806d0072)) (q (w 0x1ed4047864104f6 0x1e7434486171b4e 0x17240228071046a 0x23ac090803505ee) (w 0xe435c86e11596 0x22446f188188157 0x171c05bc08300e2 0x13c01c80ab0422))) (q (q (w 0x15dc05c80170112 0x15ac05940899092 0x3b413d4045808a 0x23c2b586411036) (w 0xd417b8da70f6a 0x23ac34486170242 0x1b435c86e11596 0x10a01ac03900e2)) (q (w 0xc5c56d80439352 0x11341a1834501ce 0x224c44b856b0242 0x11403e8083006a) (w 0x23ac3448617043a 0xe435c86e11596 0x1c0a28258806b 0xa84496800101ae))))) (q (q (q (q (w 0x6431a829f0956 0x206410884a105c2 0x20c03880b71122 0xe401a85c700da) (w 0x91c130806e8003 0x102003c52b0b86 0x22ac42785cd1766 0x11c42398cdd080a)) (q (w 0x2b2c4e988eb0182 0x261c42c88530072 0x1c05e806d10a2 0x26dc1e683ef1762) (w 0x214c42c89871c5a 0x23ac3eb800110a2 0xe40448acb0d72 0x5c344804f0c2e))) (q (q (w 0x128406040018172 0x60008860800f 0x170c122828305a9 0xf3406340178a56) (w 0x21fc2508cf908de 0x2bc00b806d0106 0xbb41a18617017e 0x48435c86e1068a)) (q (w 0xd64308039043a 0x10644280b90002 0x185c05f80af002d 0x1c4077887e809f) (w 0xbb4027806d0106 0x48410e8343068a 0xe435c86e110c2 0x405c8041110a)))) (q (q (q (w 0x36c44440019092 0x2222020c00100ca 0x19610a82c7059e 0xe402080311111) (w 0x382018c8611092 0x10634e800d1b8e 0x212402080e31111 0x401c803110c2)) (q (w 0x1be10e82c68063 0x2042044c1171255 0x1b45308887000e 0x23ac30b804500e2) (w 0x36434488491596 0xe444280d30062 0xe406980010082 0x3884440400790c2))) (q (q (w 0x178c43f840519f2 0x9740d980830f1e 0x2214037852b046a 0x218442485770072) (w 0x30441d4031800e 0xb42508567001e 0x1b404182e910fe 0x1bc295834504ba)) (q (w 0x48405f8885043a 0x1b8456588eb03a2 0xc442480390d72 0x3e000800710c2) (w 0x212400380351109 0x13c00980428063 0x27f42d58887111e 0x87469b8089048a)))))) (q (q (q (q (q (w 0xe435c86e1110a 0xc5400780311092 0x3e00388610002 0xccc49c808104f9) (w 0xcac05885cb005a 0xe4007800d160e 0x1c0e88001041e 0x37a009c05b001f)) (q (w 0x218401c80a9001e 0x392003c0070026 0x1ae43708acb11d6 0x212401c800710c2) (w 0x37a003c00f1112 0x3c003800d1b8e 0x52458b40018002 0x1e43088490002))) (q (q (w 0xabc016823d0109 0x1d041a282e904ba 0x38ec156400d8c5a 0x369c18b800d00ca) (w 0x1d0404483450686 0x18ea006c62d12aa 0x3e0ac87cd1782 0x223436f80a316c1)) (q (w 0xd4c1aa8d3d104e 0x369c4d382ed04a6 0x6dc0a4807d00ee 0x13ba009c039042a) (w 0x3c2f5801301d2 0x1e1400682a90556 0x6dc0a48039046a 0x21fa006cb171112)))) (q (q (q (w 0x34443400f8106 0x11ba006c039001e 0x1b440884a10496 0x34007803900e2) (w 0x218442485c70072 0x4e5188180801b 0x212400785c71091 0x4c2df400f8072)) (q (w 0x34090811300da 0x1e424800f000e 0x2182006c7290071 0x33e42df4007800e) (w 0x171c58b8149036e 0x9243124013801e 0xaac15382af0686 0x221c20285e70ba2))) (q (q (w 0x18b43a085bf0a42 0x80c4ef81590f9a 0x5240db88890072 0x223c2e38013162e) (w 0x7e44184007800e 0x220440884c31a02 0x2c2e985608027 0xc602a8151103e)) (q (w 0x4a01ac12100b9 0xd445f894b080a 0x44c0368071060a 0xe40078121000e) (w 0x1e01b88611092 0x1e1443081211315 0x2b44409400f846a 0x8d402987850292))))) (q (q (q (q (w 0x3c090803914c2 0x1a2009c03710c2 0xd667083cb09c2 0x356c01b857907a5) (w 0x106c01a83df0936 0x4c01c80ad084e 0x4e0038ce1107a 0x6c00980370001)) (q (w 0x1cfc000c00719c2 0x1c0e8808b000e 0x2441f140018002 0xdc000800e800f) (w 0x146388cde8003 0x2122002c3d311e2 0x2be2000c03b0002 0x8da007c00115aa))) (q (q (w 0x2dc402440138002 0x429181d9011a 0x1062088038806b 0x11fc51685b916a5) (w 0x25c3164043844e 0x32024c10f008b 0x21fc4308849021e 0x3202dc0a7104e)) (q (w 0x36430887f1166 0x1df43c284b90385 0x22340008827046a 0x7645088895165a) (w 0x16c006852310c2 0x3601d80371092 0x43378b510dc5 0x1d0437488da80b7)))) (q (q (q (w 0x16ec548405d84f6 0x444d28211078a 0x137a008c57300ce 0x13442640658002) (w 0x262037c92300cf 0x76c440802b0ec6 0x209c43088891106 0x3401b8a111092)) (q (w 0x40de40818002 0x223410e834a8107 0x209c4308889110a 0xe40408065010b) (w 0x1960068083006e 0x34032801d0bf5 0x21840248884803b 0xdc01c8849104e))) (q (q (w 0x19c04e40498002 0x19600080371422 0x2124430817d1105 0x3401b8a11006e) (w 0x11bc03a8ae680cf 0xf7c62f8a670532 0x12444bd8507078a 0x401c806500ce)) (q (w 0x2a22032c01d001a 0x1446148027126a 0x15d433789650c9e 0x40068065003a) (w 0xdc01c8065010a 0x8442398bce803b 0x16c21a806b1152 0x344ed866f1ad2))))))))) (q (q (q (q (q (q (q (w 0x138403740278002 0x21240138c050a0a 0x401b8a1100b6 0x23e2013c00d003a) (w 0x41e58a87008e 0x23cc12b802080b7 0x861e383df1322 0x138435a804d0ca5)) (q (w 0x24c010850704aa 0xe401380671296 0x12400e800d0002 0x7401a80a6803b) (w 0x862b98078803b 0xdc50881dd1091 0x20c400f8882804f 0x44c06481db00e2))) (q (q (w 0x212441388891102 0x18b438080370072 0x7e01b8a11004e 0x220c0368cdd0031) (w 0x209c44086c50226 0x16cc50880271092 0xdc01c801f0896 0x12400e8001001a)) (q (w 0x64030888c8033 0x124413803710c2 0xdc03088608033 0x29c0e9888d104e) (w 0x252c042401d8032 0xdc0e88039003a 0x6405381d3001a 0x25c448400d8076)))) (q (q (q (w 0xe4000862d0e52 0x1bdc3cc80308033 0x11401c401d8036 0x84021401f8002) (w 0xe458d842908ba 0x9e0008573006e 0xc64de80471439 0x218c67280a107c9)) (q (w 0x484433886d19d6 0x94446783cd0082 0x1cc02d8b350422 0xe404187ad148e) (w 0xd600085731092 0x86010873b0081 0xd60008849006a 0xe459381a90795))) (q (q (w 0xc600085730062 0x1d3a01ac037006a 0x298443f80d50972 0xd400c40418072) (w 0x6643080cf1092 0x1124290804b0bc1 0x2c53b800d16c2 0x109c000805f00aa)) (q (w 0x220a005c0370032 0xd444488490082 0x4840a8888c806b 0xd442488611106) (w 0x7404c40358016 0x4213805f19f2 0x212408188830242 0x218400580350032))))) (q (q (q (q (w 0x334c23f400b806e 0xe400882271916 0x2c6c2b980250ce2 0x1fb400140118002) (w 0x1b41e686570972 0x322c45e8469007a 0x37ac1e584450892 0x94338801116b6)) (q (w 0x2c42485731636 0x48400f40038002 0x2124008c861110a 0x20c06840038006) (w 0x2c4418889155e 0x64000809e8033 0x2224068869d0006 0x2be2001c0370016))) (q (q (w 0x2c00880010106 0x15a001c8490006 0xc06840198002 0x162001c0370016) (w 0xc0088001004e 0xc00980108017 0x4c01880208027 0x3ac04340138002)) (q (w 0x4f437e83550596 0x4845db87a916f2 0x29846c580d51022 0xc006800110fe) (w 0x221410e800b111a 0x33401c88610026 0x2e00180010056 0x400580590021)))) (q (q (q (w 0xe01b88490006 0x2e00680010691 0x21fc53081c11111 0x220c01c8083001e) (w 0x21fc68a8142801f 0x26c67c84b9080a 0x20f400d8069015a 0xc00085231106)) (q (w 0x4e4a286928023 0x21c380815f037d 0x15c42c280c30f5e 0xd541ab8d510f4e) (w 0x2a5c26d8812803b 0x1c9c3f5894911a2 0x125c158848b090a 0x4c000801d059a))) (q (q (w 0x48401c821d0b3e 0x16144bc8812803b 0x1e9c6d38571098a 0xd5c0008d510412) (w 0xe410e801306aa 0x200447e40138242 0x32ac3148287087e 0x1dc00982cd033a)) (q (w 0x4842cf801d00fa 0x221400888810072 0x1a742e48883001e 0x3784444800b111a) (w 0x21840018523005e 0x29840e0400b9092 0x1f22007c88310fe 0x4600082130496)))))) (q (q (q (q (q (w 0x91418b82cd010d 0x4469b83450562 0x484000805302be 0x2b2c49b86b90dc2) (w 0x2eac28a40118072 0x4403681b31192 0x14a41018967001e 0xe444480271102)) (q (w 0x223c430883d0002 0x6444180030016 0x4400081aa8023 0x11e41eb8aaa8023) (w 0x11f43b38ba708ea 0x4e090887f026a 0x39243bb805d0ee1 0xe443f8a6110aa))) (q (q (w 0x33e200cc8851106 0x1964298401b8036 0x12e426284170ca6 0x144c28a807d00ee) (w 0xba418b8009037e 0x1e3c3708d37068a 0x14a43c086b90dca 0x64227801b1102)) (q (w 0x2c44785230b92 0x221410e88830242 0xe400188610022 0x124c54d40098002) (w 0x244448b61160a 0x444308121001a 0x220c00582dc8013 0x29a2005c00310c2)))) (q (q (q (w 0x34d46ed825d080a 0x25543b988eb0566 0x2ec53087870f06 0xe4430821d10fe) (w 0xd5403680168033 0x1b841e68d3708de 0x6425086b90ece 0x24446800b0c2e)) (q (w 0xe40088885043a 0xc430883d015e 0x25451e40099092 0x148c00680370012) (w 0x164062400b8006 0x401b80090016 0x2c5d1800c8017 0xc29180370012))) (q (q (w 0x18c65640039092 0x16cc06e836d03ea 0x2132004c00d0002 0xeec208400b805e) (w 0xc14440817d10fe 0x4601c88830242 0x218200bccbb1201 0x4601b88490022)) (q (w 0x384a005c0010015 0x24f415d8137048e 0x298468a89730f9e 0x1f343cc888310fe) (w 0x6644485e702b2 0x244519856907a5 0x2b4014840508ce 0x3400488890032))))) (q (q (q (q (w 0x223c344883d110e 0x2b2c3b9820313be 0xe400885230016 0xc3c32b401b8006) (w 0x221410e834505d2 0x1b84090801b0aea 0xe400086b91292 0x32a00dc8610006)) (q (w 0x1944016856904ba 0x5454e803e803b 0x196403f801d00a2 0x23044bf80070726) (w 0x3400488890032 0x277c344883d110e 0xe456587730406 0x223c00d88810a52))) (q (q (w 0xc00085230016 0x150a003c8830022 0x196407b80ff1a8a 0xba432886571632) (w 0x15d4442821d068a 0x1b8400d8881000e 0x220c005888f0d72 0xe429181d1001a)) (q (w 0x218409080010006 0x283a003c8490022 0x35443db87650cca 0x1dbc519843704c2) (w 0x15ec3be89c30ad2 0x5643f480010072 0x195c10e87448013 0x1a2005c575110a)))) (q (q (q (w 0x1ae44a488130972 0x56008852310c2 0x1dbc50c84131819 0x86c2cc89a90b3a) (w 0x5643f480390426 0x98416340198002 0x641a28087059a 0x222400780050ad2)) (q (w 0x1d9c1e686e1110e 0x5444084bb098a 0x12e43be835506ae 0x435c89491026) (w 0x218409080030072 0x842002c007111a 0x56c4f68b71002e 0x1a74430883d000a))) (q (q (w 0x40088523005e 0x48440984b90016 0xe435c89490dc2 0x1600088610006) (w 0x299c20283c90011 0x484443801308d2 0xfb4239820313be 0x223c00a888108fa)) (q (w 0x12e43b383cd000a 0x1c44688831026 0x218400186b91292 0x145c02740098022) (w 0xd1444483550066 0x221410e88dd1a6e 0x220c40984c50012 0x484003888d0002))))))) (q (q (q (w 0xe435c89490dc2 0x223c00a888110c2 0xdc4248011000a 0x20440908bc28003) (w 0x32002c03910c2 0x212400280011b16 0x148c03d8068800b 0x30cc0064007800a)) (q (w 0x86c51c8ba68013 0x2d4246848904d2 0x2440880231186 0x221c44788811112) (w 0x2b2c49b81590f9a 0x7440528121000e 0x148c2c888610006 0xe4000800d000a))) (w 0x1d80371092 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h107 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z828 u96 96),(R u108 (R u98 Z1840 98) 108),Z2783⟩,⟨⟨Z319,(R (R Z4069 u32 32) u96 96),Z319,Z319⟩,Z1076,Z2020,(R Z3013 u114 114)⟩,⟨Z497,Z1265,(R u108 Z2269 108),Z3467⟩,⟨Z659,(R u95 Z1474 95),Z2604,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3919,(R u65 Z126 65),(R u65 Z126 65)⟩,Z937,Z1886,Z2878⟩,⟨⟨Z345,Z4132,Z345,Z345⟩,(R u82 Z1121 82),Z2047,Z3195⟩,⟨(R u43 Z531 43),(R u18 Z1303 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3531⟩,⟨Z703,Z1532,Z2653,Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3959,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z972 18),(R u34 Z1922 34),Z2932⟩,⟨Z380,(R u95 Z1166 95),Z2074,(R u63 Z3265 63)⟩,⟨(R Z588 u44 44),(R (R Z1364 u31 31) u59 59),Z2354,Z3579⟩,⟨Z751,(R u34 Z1720 34),Z2692,Z3808⟩⟩,⟨⟨⟨Z277,(R (R Z4035 u32 32) u96 96),Z277,Z277⟩,Z1027,Z1985,Z2971⟩,⟨(R u1 Z414 1),Z1224,(R u108 (R u98 Z2145 98) 108),Z3333⟩,⟨Z632,Z1424,Z2459,Z3637⟩,⟨Z792,Z1779,(R (R Z2750 u119 119) u125 125),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1855,Z2793⟩,⟨⟨Z329,(R (R Z4075 u32 32) u96 96),Z329,Z329⟩,(R u18 Z1087 18),Z2027,Z3071⟩,⟨Z513,Z1277,Z2276,Z3472⟩,⟨Z665,Z1479,(R (R Z2620 u55 55) u59 59),Z3733⟩⟩,⟨⟨⟨Z139,Z3928,Z139,Z139⟩,Z951,Z1893,(R Z2884 u55 55)⟩,⟨⟨Z350,Z4140,Z350,Z350⟩,Z1135,Z2054,(R Z3199 u61 61)⟩,⟨Z543,(R u82 Z1322 82),Z2332,Z3540⟩,⟨(R Z721 u110 110),Z1545,Z2664,Z3787⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3966 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z985 18),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61)⟩,⟨Z391,Z1182,(R Z2089 u33 33),(R u63 Z3270 63)⟩,⟨Z618,(R u95 Z1378 95),(R u63 Z2392 63),Z3589⟩,⟨(R u95 Z762 95),(R u98 Z1739 98),Z2700,Z3817⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1039,(R (R Z2005 u111 111) u119 119),(R Z2989 u50 50)⟩,⟨(R u1 Z424 1),Z1235,(R u108 (R u98 Z2158 98) 108),Z3341⟩,⟨Z638,Z1436,Z2488,Z3661⟩,⟨Z804,(R (R Z1796 u97 97) u107 107),Z2756,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3903 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,(R Z2802 u114 114)⟩,⟨⟨Z333,Z4108,Z333,Z333⟩,(R u82 Z1103 82),Z2039,(R (R Z3094 u44 44) u59 59)⟩,⟨(R u43 Z519 43),(R Z1285 u81 81),(R Z2297 u61 61),Z3491⟩,⟨Z671,(R Z1498 u125 125),Z2636,Z3741⟩⟩,⟨⟨⟨Z173,(R (R Z3946 u32 32) u96 96),Z173,Z173⟩,Z963,(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z357,Z4166,Z357,Z357⟩,(R (R Z1154 u31 31) u55 55),Z2058,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R Z560 u107 107),(R u82 Z1332 82),Z2337,Z3553⟩,⟨Z725,(R u127 (R u95 Z1592 95) 127),(R Z2673 u50 50),Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3975,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),Z1959,(R (R Z2960 u123 123) u125 125)⟩,⟨Z399,Z1192,Z2109,Z3319⟩,⟨Z622,Z1394,(R u63 (R u43 Z2399 43) 63),Z3596⟩,⟨Z777,Z1752,(R (R Z2724 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z308,Z4049,Z308,Z308⟩,Z1053,(R (R Z2010 u111 111) u119 119),Z2994⟩,⟨(R u65 Z443 65),Z1245,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3399⟩,⟨Z650,Z1452,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3683⟩,⟨Z810,(R u34 Z1811 34),Z2767,Z3868⟩⟩⟩,⟨⟨⟨⟨Z113,Z3912,Z113,Z113⟩,Z926,(R Z1877 u33 33),Z2870⟩,⟨⟨Z341,Z4124,Z341,Z341⟩,(R u82 Z1114 82),Z2043,(R u108 Z3117 108)⟩,⟨(R u43 Z525 43),(R u18 Z1293 18),Z2320,Z3498⟩,⟨Z681,Z1508,(R (R Z2645 u119 119) u123 123),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u81 81),(R u34 Z1910 34),(R Z2911 u128 128)⟩,⟨Z373,Z1158,Z2064,(R (R Z3228 u110 110) u125 125)⟩,⟨(R Z564 u107 107),Z1344,Z2343,Z3574⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1598 95) 127),Z2681,Z3801⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R Z1979 u55 55),Z2965⟩,⟨Z403,Z1212,(R u34 Z2122 34),Z3325⟩,⟨Z627,Z1404,Z2450,Z3620⟩,⟨Z782,Z1765,Z2745,Z3839⟩⟩,⟨⟨⟨Z315,Z4056,Z315,Z315⟩,(R Z1070 u81 81),Z2016,Z3001⟩,⟨(R u65 Z452 65),Z1254,(R u108 Z2265 108),Z3462⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3697⟩,⟨Z818,(R u98 Z1829 98),(R Z2778 u50 50),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3885,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z829 u96 96),(R u98 Z1841 98),Z2787⟩,⟨⟨Z320,(R (R Z4070 u32 32) u96 96),Z320,Z320⟩,(R u18 Z1077 18),Z2021,(R Z3015 u114 114)⟩,⟨Z498,Z1268,(R u108 (R Z2270 u107 107) 108),Z3469⟩,⟨Z660,(R u95 Z1475 95),(R (R Z2615 u55 55) u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z940 u17 17),Z1887,(R Z2880 u55 55)⟩,⟨⟨Z346,Z4136,Z346,Z346⟩,Z1126,Z2051,Z3196⟩,⟨(R u43 Z532 43),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨Z718,Z1533,Z2654,Z3769⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61)⟩,⟨Z383,Z1167,(R u43 Z2076 43),(R u63 Z3266 63)⟩,⟨(R Z590 u44 44),(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3582⟩,⟨Z752,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2696 u114 114),Z3809⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1032,Z1988,Z2972⟩,⟨(R u1 Z420 1),Z1227,(R u98 Z2151 98),Z3335⟩,⟨Z633,Z1428,(R Z2460 u44 44),Z3639⟩,⟨Z795,Z1791,(R (R Z2752 u119 119) u125 125),Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3897,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z906 82),Z1860,Z2794⟩,⟨⟨Z330,(R (R Z4076 u32 32) u96 96),Z330,Z330⟩,(R u18 Z1089 18),Z2028,Z3086⟩,⟨(R u43 Z516 43),Z1280,Z2281,Z3473⟩,⟨Z667,(R u95 Z1484 95),Z2623,Z3735⟩⟩,⟨⟨⟨Z146,Z3940,Z146,Z146⟩,Z952,Z1894,Z2897⟩,⟨⟨Z351,Z4154,Z351,Z351⟩,Z1141,Z2055,(R Z3200 u61 61)⟩,⟨Z546,(R u82 Z1323 82),Z2333,Z3542⟩,⟨(R Z722 u110 110),Z1546,Z2665,Z3789⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3969,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),Z2946⟩,⟨Z392,Z1185,Z2096,(R u63 Z3272 63)⟩,⟨Z619,(R u95 Z1379 95),(R u63 (R u43 Z2394 43) 63),Z3591⟩,⟨(R u95 Z764 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3823⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1043,(R Z2006 u111 111),(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),Z1236,(R u43 Z2185 43),Z3349⟩,⟨Z639,Z1440,Z2499,Z3670⟩,⟨Z805,Z1799,Z2757,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3906,(R u1 Z101 1),(R u1 Z101 1)⟩,Z917,Z1872,(R Z2804 u114 114)⟩,⟨⟨Z335,Z4109,Z335,Z335⟩,(R u82 Z1107 82),Z2040,(R (R Z3096 u44 44) u59 59)⟩,⟨(R u43 Z521 43),(R Z1286 u81 81),(R Z2299 u61 61),Z3493⟩,⟨Z674,Z1500,(R (R Z2641 u119 119) u123 123),Z3745⟩⟩,⟨⟨⟨Z175,Z3949,Z175,Z175⟩,(R Z964 u81 81),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z361,Z4167,Z361,Z361⟩,(R (R Z1155 u31 31) u55 55),Z2059,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z561 u107 107),(R u82 Z1334 82),Z2339,Z3559⟩,⟨Z726,(R u127 (R u95 Z1594 95) 127),Z2678,Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1007 82),Z1962,(R (R Z2961 u123 123) u125 125)⟩,⟨Z400,(R Z1203 u32 32),(R (R Z2112 u97 97) u107 107),Z3321⟩,⟨Z624,Z1397,(R u63 (R u43 Z2401 43) 63),Z3601⟩,⟨Z778,(R u43 Z1754 43),(R (R Z2726 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨Z309,(R (R Z4050 u32 32) u96 96),Z309,Z309⟩,Z1058,Z2011,Z2995⟩,⟨(R u65 Z447 65),Z1247,(R (R u43 Z2196 43) u59 59),Z3439⟩,⟨Z651,Z1453,Z2525,Z3684⟩,⟨Z812,(R u98 Z1826 98),Z2768,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,Z1880,Z2871⟩,⟨⟨Z342,Z4127,Z342,Z342⟩,(R u82 Z1115 82),Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u43 Z528 43),(R u18 Z1296 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3500⟩,⟨Z687,Z1509,(R (R Z2646 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3956,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z969 u81 81),(R u34 Z1911 34),Z2912⟩,⟨Z374,(R u95 Z1160 95),(R u43 Z2065 43),(R (R Z3229 u110 110) u128 128)⟩,⟨Z565,Z1349,Z2345,Z3575⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1599 95) 127),Z2682,Z3803⟩⟩,⟨⟨⟨Z244,Z4017,Z244,Z244⟩,Z1021,(R Z1982 u55 55),Z2966⟩,⟨Z404,Z1214,(R u34 Z2125 34),Z3327⟩,⟨Z628,(R Z1415 u32 32),(R Z2456 u44 44),Z3632⟩,⟨Z784,(R u43 Z1766 43),(R (R Z2747 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,(R Z1071 u81 81),Z2017,Z3003⟩,⟨Z455,(R Z1256 u17 17),(R u108 Z2266 108),Z3463⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),Z2594,Z3708⟩,⟨Z821,(R u108 (R u98 Z1836 98) 108),(R Z2779 u50 50),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z890 18),Z1852,Z2788⟩,⟨⟨Z322,(R (R Z4073 u32 32) u96 96),Z322,Z322⟩,(R u18 Z1081 18),Z2025,(R Z3016 u114 114)⟩,⟨(R Z509 u66 66),Z1271,(R u108 (R Z2271 u107 107) 108),Z3470⟩,⟨Z663,(R u95 Z1476 95),(R (R Z2616 u55 55) u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z941 u17 17),Z1888,(R Z2881 u55 55)⟩,⟨⟨Z347,Z4138,Z347,Z347⟩,Z1129,Z2052,Z3197⟩,⟨Z539,(R u82 Z1316 82),Z2330,Z3538⟩,⟨(R Z719 u110 110),Z1535,Z2655,Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3964,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61)⟩,⟨Z386,(R u95 Z1172 95),(R u43 Z2077 43),(R u63 Z3267 63)⟩,⟨(R u108 Z609 108),(R (R Z1367 u31 31) u59 59),(R u63 (R u43 Z2388 43) 63),Z3585⟩,⟨(R u95 Z753 95),(R u98 Z1735 98),(R Z2697 u114 114),Z3810⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,Z1037,Z1991,Z2977⟩,⟨(R u1 Z421 1),(R Z1229 u96 96),(R u98 Z2152 98),Z3337⟩,⟨Z634,Z1429,(R u108 Z2479 108),Z3641⟩,⟨(R Z798 u32 32),(R (R Z1793 u97 97) u107 107),Z2753,Z3849⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u82 Z907 82),Z1866,Z2795⟩,⟨⟨Z331,(R (R Z4077 u32 32) u96 96),Z331,Z331⟩,(R u18 Z1094 18),Z2030,(R (R Z3092 u44 44) u59 59)⟩,⟨Z517,(R Z1282 u81 81),Z2283,Z3488⟩,⟨Z668,(R u95 Z1485 95),Z2624,Z3737⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z961,Z1898,Z2901⟩,⟨⟨Z352,Z4157,Z352,Z352⟩,(R (R Z1151 u31 31) u55 55),Z2056,(R Z3201 u61 61)⟩,⟨Z550,(R u82 Z1325 82),Z2335,Z3543⟩,⟨(R Z723 u110 110),(R Z1547 u96 96),(R Z2670 u50 50),Z3791⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3971,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z998 82),(R Z1955 u110 110),Z2947⟩,⟨Z393,Z1186,Z2097,Z3317⟩,⟨Z620,(R u95 Z1384 95),(R u63 Z2396 63),Z3594⟩,⟨(R u95 Z767 95),Z1746,(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R Z1044 u17 17),(R (R Z2008 u111 111) u119 119),(R Z2991 u50 50)⟩,⟨(R u65 Z437 65),Z1239,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3375⟩,⟨Z645,(R Z1441 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩,⟨Z807,(R u34 Z1800 34),Z2761,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R Z1874 u33 33),(R Z2805 u114 114)⟩,⟨⟨Z336,Z4110,Z336,Z336⟩,(R u82 Z1109 82),Z2041,(R u108 Z3111 108)⟩,⟨(R u43 Z522 43),Z1288,(R Z2300 u61 61),Z3495⟩,⟨Z675,Z1506,(R (R Z2642 u119 119) u123 123),Z3749⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,(R Z965 u81 81),Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨Z362,Z1156,Z2060,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R Z562 u107 107),Z1341,Z2341,Z3560⟩,⟨Z729,(R u127 (R u95 Z1595 95) 127),Z2679,Z3799⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3977,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1008 82),Z1965,(R Z2963 u125 125)⟩,⟨Z401,(R Z1208 u32 32),(R (R Z2114 u97 97) u107 107),Z3323⟩,⟨Z625,Z1398,(R u63 Z2402 63),Z3603⟩,⟨Z779,(R u43 Z1763 43),Z2732,Z3835⟩⟩,⟨⟨⟨Z310,Z4053,Z310,Z310⟩,Z1059,Z2013,Z2997⟩,⟨(R u65 Z449 65),Z1248,(R u108 Z2261 108),Z3445⟩,⟨Z652,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨Z814,(R u108 (R u98 Z1827 98) 108),Z2773,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,Z935,Z1881,Z2872⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,(R u82 Z1119 82),Z2045,Z3177⟩,⟨Z529,(R u18 Z1297 18),(R (R Z2324 u110 110) u111 111),Z3506⟩,⟨Z699,Z1510,Z2647,Z3762⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z970,(R u34 Z1916 34),Z2921⟩,⟨Z375,Z1161,(R u43 Z2067 43),(R u63 Z3235 63)⟩,⟨Z579,Z1355,Z2348,Z3577⟩,⟨(R Z749 u31 31),(R (R u95 Z1600 95) u96 96),Z2690,Z3805⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4019 u32 32) u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1023,(R Z1983 u55 55),Z2968⟩,⟨Z405,Z1215,(R u34 Z2134 34),Z3328⟩,⟨Z630,(R Z1420 u32 32),(R Z2457 u44 44),Z3633⟩,⟨Z786,(R Z1769 u33 33),(R (R Z2748 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨Z317,Z4064,Z317,Z317⟩,(R Z1072 u81 81),Z2018,Z3004⟩,⟨Z460,(R Z1259 u17 17),(R u108 Z2267 108),Z3464⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2597,Z3716⟩,⟨(R Z824 u96 96),(R u98 Z1837 98),Z2781,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),Z1854,Z2789⟩,⟨⟨Z328,(R (R Z4074 u32 32) u96 96),Z328,Z328⟩,(R u18 Z1083 18),Z2026,(R Z3017 u114 114)⟩,⟨Z512,Z1274,(R u108 (R Z2273 u107 107) 108),Z3471⟩,⟨Z664,Z1478,(R (R Z2619 u55 55) u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3925 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z950,Z1892,(R Z2883 u55 55)⟩,⟨⟨Z349,Z4139,Z349,Z349⟩,Z1132,Z2053,(R Z3198 u61 61)⟩,⟨Z541,(R u82 Z1319 82),Z2331,Z3539⟩,⟨(R Z720 u110 110),Z1536,Z2656,Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3965,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z983 18),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61)⟩,⟨Z387,(R Z1178 u119 119),(R u43 Z2080 43),(R u63 Z3269 63)⟩,⟨Z612,(R u95 Z1368 95),(R u63 Z2390 63),Z3586⟩,⟨(R u95 Z758 95),(R u98 Z1736 98),(R Z2699 u114 114),Z3813⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4041,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1038,Z1997,Z2978⟩,⟨(R u1 Z423 1),(R Z1230 u96 96),(R u108 (R u98 Z2157 98) 108),Z3339⟩,⟨Z637,Z1430,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3642⟩,⟨(R Z803 u32 32),(R (R Z1794 u97 97) u107 107),Z2755,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),Z1867,Z2799⟩,⟨⟨Z332,(R (R Z4078 u32 32) u96 96),Z332,Z332⟩,Z1100,Z2031,(R Z3093 u59 59)⟩,⟨Z518,(R Z1283 u81 81),Z2285,Z3489⟩,⟨Z670,(R u95 Z1487 95),Z2630,Z3739⟩⟩,⟨⟨⟨Z172,Z3945,Z172,Z172⟩,Z962,(R Z1900 u97 97),Z2904⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,(R (R Z1153 u31 31) u55 55),Z2057,Z3221⟩,⟨Z555,(R u82 Z1329 82),Z2336,Z3547⟩,⟨Z724,(R Z1548 u96 96),(R Z2671 u50 50),Z3792⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3972,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨Z395,Z1189,Z2100,Z3318⟩,⟨Z621,(R Z1391 u123 123),(R u63 Z2398 63),Z3595⟩,⟨(R Z772 u111 111),(R u43 Z1751 43),(R (R Z2722 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z306,Z4048,Z306,Z306⟩,(R Z1048 u17 17),(R (R Z2009 u111 111) u119 119),Z2992⟩,⟨(R u65 Z441 65),Z1242,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3384⟩,⟨Z648,Z1447,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3682⟩,⟨Z808,(R u34 Z1802 34),Z2762,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z924,(R Z1875 u33 33),Z2859⟩,⟨⟨Z340,Z4113,Z340,Z340⟩,(R u82 Z1113 82),Z2042,(R u108 Z3113 108)⟩,⟨Z524,(R u18 Z1290 18),(R Z2302 u61 61),Z3496⟩,⟨Z680,Z1507,(R Z2643 u119 119),Z3756⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,(R Z966 u81 81),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128)⟩,⟨Z363,(R u95 Z1157 95),Z2063,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R Z563 u107 107),Z1343,Z2342,Z3572⟩,⟨Z735,(R u127 (R u95 Z1597 95) 127),Z2680,Z3800⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1009 82),Z1971,(R (R Z2964 u123 123) u125 125)⟩,⟨Z402,Z1211,Z2117,Z3324⟩,⟨Z626,Z1403,Z2435,Z3613⟩,⟨Z781,(R u43 Z1764 43),Z2736,Z3837⟩⟩,⟨⟨⟨Z314,Z4055,Z314,Z314⟩,Z1065,Z2014,Z2998⟩,⟨(R u65 Z450 65),Z1251,(R u108 Z2262 108),Z3460⟩,⟨Z653,Z1464,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩,⟨Z816,(R u98 Z1828 98),(R Z2776 u50 50),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,Z936,Z1882,Z2873⟩,⟨⟨Z344,Z4131,Z344,Z344⟩,(R u82 Z1120 82),Z2046,Z3194⟩,⟨(R u43 Z530 43),(R u18 Z1299 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3524⟩,⟨Z700,(R Z1526 u32 32),Z2652,Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3958,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u34 Z1917 34),Z2922⟩,⟨Z377,(R u95 Z1163 95),(R u43 Z2068 43),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z587 u44 44),(R (R Z1363 u31 31) u59 59),Z2351,Z3578⟩,⟨(R Z750 u31 31),(R u34 Z1719 34),Z2691,Z3806⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,Z1025,(R Z1984 u55 55),Z2969⟩,⟨Z406,Z1218,(R Z2140 u44 44),Z3331⟩,⟨Z631,Z1423,(R Z2458 u44 44),Z3635⟩,⟨Z790,Z1778,(R Z2749 u119 119),Z3842⟩⟩,⟨⟨⟨Z318,(R (R Z4067 u32 32) u96 96),Z318,Z318⟩,(R Z1074 u81 81),Z2019,Z3010⟩,⟨Z486,(R Z1260 u17 17),(R u108 Z2268 108),Z3465⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2598,Z3718⟩,⟨(R Z826 u96 96),(R u108 (R u98 Z1839 98) 108),Z2782,Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
