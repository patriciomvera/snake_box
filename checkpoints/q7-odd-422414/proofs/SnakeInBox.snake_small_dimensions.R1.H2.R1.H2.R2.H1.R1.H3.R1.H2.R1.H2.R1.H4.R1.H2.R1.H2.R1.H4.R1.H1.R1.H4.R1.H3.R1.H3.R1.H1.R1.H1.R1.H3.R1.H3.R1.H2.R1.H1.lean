import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 13825065027) (lf 548883) (lf 548883)) (lf 63225610018867) (lf 136903762043081) (lf 3547567)) (node (lf 10256524826167014998022) (lf 136901614297241) (lf 57731273482279) (lf 3359067)) (node (lf 253981) (lf 1745097) (lf 9298240007368016167084) (lf 3359103)) (node (lf 58827831894059) (lf 114912858300615) (lf 66528440393785) (lf 113260301500446))) (node (node (node (lf 1663131) (lf 138552290541646) (lf 1663131) (lf 1663131)) (lf 7852171315) (lf 1810525) (lf 3162411)) (node (lf 828746454143238280) (lf 103916399648923) (lf 1908841) (lf 3359079)) (node (lf 10625612833327407104016) (lf 126458200129735) (lf 1990771) (lf 14362476560)) (node (lf 4094009387) (lf 7583965201) (lf 8389615731) (lf 14630469667))) (node (node (node (lf 10671497359) (lf 136354072559706) (lf 10671497359) (lf 10671497359)) (lf 65424767508519) (lf 995415378645057692) (lf 3473719)) (node (lf 12550643867) (lf 68723839311925) (lf 1925227) (lf 3441009)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 134156727894226) (lf 113259898847256)) (node (lf 11142112670088899641358) (lf 133605361361107) (lf 14020088513050675216444) (lf 14362787894))) (node (node (node (lf 936828446616682632) (lf 136355548954736) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558581) (lf 106994141370980030466244642) (lf 3195205)) (node (lf 990895282651873420) (lf 4228341815) (lf 68727060930667) (lf 3375481)) (node (lf 3288670247) (lf 14027432139) (lf 136905641320629) (lf 14362574876)) (node (lf 62126769446959) (lf 9003002018649834406036) (lf 1720442135784439870) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 63225610002451) (lf 51133398278171) (lf 3244315)) (node (lf 118209782210711) (lf 1116994424494424216) (lf 13208400238713586335814) (lf 3490139)) (node (lf 4362330129) (lf 125358554317000) (lf 62129722499121) (lf 3473791)) (node (lf 102816082665643) (lf 114363102478478) (lf 13872496543863466164312) (lf 15369224222))) (node (node (node (lf 13758505101) (lf 15436791910) (lf 13758505101) (lf 13758505101)) (lf 12416622771) (lf 68725718605853) (lf 3359023)) (node (lf 972878684850651272) (lf 103366643826842) (lf 66527500755017) (lf 3539303)) (node (lf 811043) (lf 14027399367) (lf 64329148555315) (lf 128652524994576)) (node (lf 11879686315) (lf 114912858284177) (lf 8255332459) (lf 102266258800686))) (node (node (node (lf 113810124972175) (lf 15705350250) (lf 113810124972175) (lf 113810124972175)) (lf 93696104730989123407757334) (lf 778319) (lf 3391803)) (node (lf 14698143899) (lf 139100906021045) (lf 67627280851019) (lf 3359091)) (node (lf 56628003266567) (lf 129207314784459) (lf 2007157) (lf 128653061865496)) (node (lf 792729753094504590) (lf 133055538430163) (lf 16980549821) (lf 131953610063926))) (node (node (node (lf 936845489248239752) (lf 138555109113976) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023607) (lf 133056612303075) (lf 3211591)) (node (lf 2080563215) (lf 4228309023) (lf 68726792478765) (lf 3473785)) (node (lf 11879653543) (lf 15906513101) (lf 9150688575524852891828) (lf 126454307012636)) (node (lf 62126769446929) (lf 118211661586583) (lf 16913465584) (lf 548928)))) (node (node (node (node (lf 1171597) (lf 16912449603) (lf 1171597) (lf 1171597)) (lf 133602945179827) (lf 104576584825608357357895706) (lf 3178789)) (node (lf 5972893719) (lf 33539064422427) (lf 128108608643271) (lf 3490145)) (node (lf 237593) (lf 12027628456416746422278) (lf 1657386792527724592) (lf 85771570872336)) (node (lf 129205167038635) (lf 5436465229) (lf 16712114409) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 16644751480) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 139103053766869) (lf 3506479)) (node (lf 50031738724379) (lf 35738222026805) (lf 136905372803303) (lf 3457387)) (node (lf 1482921) (lf 14564335817) (lf 111830139851395719213367346) (lf 138548129792016)) (node (lf 15906250925) (lf 1080978823360118984) (lf 8255266875) (lf 14362722350))) (node (node (node (lf 13892968591) (lf 131956831289446) (lf 13892968591) (lf 13892968591)) (lf 101717107859607) (lf 761945) (lf 3350935)) (node (lf 1286173) (lf 139100905971869) (lf 13355992207901063921706) (lf 3506547)) (node (lf 127005338443943) (lf 14698537163) (lf 68727329415253) (lf 138548666662936)) (node (lf 96768768655502) (lf 14832804051) (lf 139104664395965) (lf 12482773050))) (node (node (lf 5570256915) (lf 66524816023593) (lf 958565) (lf 3359055)) (node (lf 87421510402190) (lf 4362543153) (lf 110016382146554406048989228) (lf 3219847)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 8121147495) (lf 136349911810076)) (node (lf 132503030849705) (lf 118211594469526) (lf 3227907) (lf 827456)))) (node (node (node (node (lf 1269903) (lf 126457662455886) (lf 1269903) (lf 1269903)) (lf 133053122248883) (lf 990912328639266970) (lf 3309861)) (node (lf 119307280507017) (lf 94905178124558541550665754) (lf 127558852821158) (lf 3195235)) (node (lf 4362280977) (lf 127008023060679) (lf 16175145169) (lf 102264245534736)) (node (lf 15772016811) (lf 5436465169) (lf 16712016089) (lf 524323))) (node (node (node (lf 25840603750407) (lf 126458467762266) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 139103053766813) (lf 3309875)) (node (lf 10404224882845128286226) (lf 33539064504349) (lf 136904835915945) (lf 3309933)) (node (lf 1876149) (lf 8560262142083443769480) (lf 134706483716307) (lf 100065759117336)) (node (lf 26941189349415) (lf 63228026183699) (lf 68727329366109) (lf 102266795671606))) (node (node (node (lf 5435957263) (lf 131957099724906) (lf 5435957263) (lf 5435957263)) (lf 828762948696850582) (lf 1859683) (lf 3473729)) (node (lf 121508719730837) (lf 4362592315) (lf 129758144512170) (lf 3342709)) (node (lf 126455515512999) (lf 1679437) (lf 112434528969722038816768052) (lf 102265050841116)) (node (lf 62125695688749) (lf 16443449557) (lf 1007679) (lf 119859250413626))) (node (node (lf 116560313417877) (lf 101717107974297) (lf 2007269) (lf 3490127)) (node (lf 87421510402190) (lf 680003) (lf 132507057873069) (lf 3441021)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 7986798647) (lf 100066161770526)) (node (lf 1080961229026328744) (lf 8120901657) (lf 3350935) (lf 16107044928))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1753155) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 63225878454323) (lf 119311441666201) (lf 3383707)) (node (lf 100615985504407) (lf 136901614280857) (lf 65427989127239) (lf 3391835)) (node (lf 2080579601) (lf 1876169) (lf 9298240007367613317292) (lf 3383707)) (node (lf 10994520702001000833058) (lf 114912858267791) (lf 66528440295513) (lf 14362591262))) (node (node (node (lf 1663147) (lf 14631485530) (lf 1663147) (lf 1663147)) (lf 4094107701) (lf 6241869909) (lf 3244331)) (node (lf 972861642219094152) (lf 102816351084699) (lf 66528037642343) (lf 3424615)) (node (lf 319523) (lf 1646665) (lf 65428794531939) (lf 119856431841296)) (node (lf 7315234859) (lf 132505178595533) (lf 8389615723) (lf 15435874339))) (node (node (node (lf 11745239183) (lf 138553095848026) (lf 11745239183) (lf 11745239183)) (lf 65424633258023) (lf 1135028616763703452) (lf 3522871)) (node (lf 14698127515) (lf 68723839311917) (lf 67627280851043) (lf 3457393)) (node (lf 56628540153895) (lf 120410416455883) (lf 134156727894194) (lf 14362542104)) (node (lf 11142112669538808283150) (lf 133605361377491) (lf 14020088513050138345532) (lf 119858981978166))) (node (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136309) (lf 133606435250403) (lf 3227973)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 62129722712141) (lf 3408249)) (node (lf 3825541159) (lf 14832738507) (lf 139104664576213) (lf 119857237147676)) (node (lf 62125695688721) (lf 119311441748167) (lf 2072825) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 92487031301390908245950482) (lf 50033349713947) (lf 3490079)) (node (lf 100066162573463) (lf 1531963) (lf 13208400238713586335782) (lf 3539291)) (node (lf 253969) (lf 1630279) (lf 62129454063665) (lf 3506559)) (node (lf 11745468587) (lf 114363102445710) (lf 13872496543863466164280) (lf 126454441230366))) (node (node (node (lf 13758603405) (lf 15705227370) (lf 13758603405) (lf 13758603405)) (lf 12685058227) (lf 8389369941) (lf 3408175)) (node (lf 1269787) (lf 103366643761306) (lf 66527500754985) (lf 3342697)) (node (lf 434217) (lf 14564270279) (lf 64329148424243) (lf 131951059927056)) (node (lf 12684992683) (lf 132505178595473) (lf 8255332443) (lf 11677466670))) (node (node (node (lf 113811198713999) (lf 16108003440) (lf 113811198713999) (lf 113811198713999)) (lf 93696104730988573316399126) (lf 778271) (lf 3473723)) (node (lf 120409073901723) (lf 103916399599773) (lf 67627280850987) (lf 3391859)) (node (lf 56628540137479) (lf 14698520779) (lf 68727597867123) (lf 131951596797976)) (node (lf 96768768688294) (lf 1744981) (lf 16980484317) (lf 133053121708086))) (node (node (lf 3422740499) (lf 66524279136297) (lf 827491) (lf 3342663)) (node (lf 17044242358287) (lf 4228243487) (lf 68727060930637) (lf 3506553)) (node (lf 12416524455) (lf 14027432077) (lf 9298262528114529304756) (lf 128653330300956)) (node (lf 97318524526737) (lf 118761685926086) (lf 3162371) (lf 13825065024)))) (node (node (node (node (lf 1269901) (lf 14362984526) (lf 1269901) (lf 1269901)) (lf 133603213615283) (lf 104576584825607806998102042) (lf 3195173)) (node (lf 84122774184073) (lf 67624059232299) (lf 128108608413863) (lf 3514795)) (node (lf 4362313745) (lf 12027736542807803314182) (lf 1657386792259289136) (lf 86871082516496)) (node (lf 15772000427) (lf 62127843434573) (lf 16712114393) (lf 136350046027806))) (node (node (node (lf 25840603766799) (lf 16913186940) (lf 25840603766799) (lf 25840603766799)) (lf 12416622741) (lf 121510733455517) (lf 3522863)) (node (lf 32437673615379) (lf 35738222026797) (lf 132506789404873) (lf 3506539)) (node (lf 1876137) (lf 15638077641) (lf 111830139851395719213236274) (lf 85772107743256)) (node (lf 15906349229) (lf 1080978823225868432) (lf 8255135803) (lf 119858445107246))) (node (node (node (lf 113811198828687) (lf 133056342933606) (lf 113811198828687) (lf 113811198828687)) (lf 100617327796375) (lf 761937) (lf 3375425)) (node (lf 121506572230805) (lf 139100905906333) (lf 13355992207901063725098) (lf 3539315)) (node (lf 127005875314855) (lf 15772278987) (lf 68727329415221) (lf 86871887822876)) (node (lf 96218677297294) (lf 16443416787) (lf 1139544861982818492) (lf 12482797626))) (node (node (lf 99516339658901) (lf 66524816023577) (lf 1876195) (lf 3408207)) (node (lf 10671571094) (lf 11806208975238779568176) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 11879653513) (lf 1695823) (lf 8121147447) (lf 138548935098396)) (node (lf 132503030849681) (lf 1777753) (lf 3285391) (lf 1876032)))) (node (node (node (node (lf 1400975) (lf 128656685744206) (lf 1400975) (lf 1400975)) (lf 133053390684339) (lf 120960977617050) (lf 3326245)) (node (lf 119307280490633) (lf 94905178124558541550600218) (lf 1044962122311188646) (lf 3260771)) (node (lf 204817) (lf 127008023109831) (lf 16175145137) (lf 9664200720)) (node (lf 15772115115) (lf 62127843434513) (lf 16712016057) (lf 548899))) (node (node (node (lf 43432789794823) (lf 128657491050586) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796967) (lf 139103053717661) (lf 3326259)) (node (lf 10671595675) (lf 68723570860085) (lf 8855486620552901755048) (lf 3285391)) (node (lf 125356406571176) (lf 1663051) (lf 134706483716275) (lf 102264782405656)) (node (lf 25841409253391) (lf 12470512450370236071954) (lf 68727329366077) (lf 12214337590))) (node (node (node (lf 114910844559501) (lf 133056611369066) (lf 114910844559501) (lf 114910844559501)) (lf 101167352037526) (lf 63229100089443) (lf 3522881)) (node (lf 846763051944411276) (lf 4362592311) (lf 129758144315562) (lf 3211639)) (node (lf 126456052383911) (lf 5436448843) (lf 112434676543674628493180980) (lf 10469507100)) (node (lf 35737416622121) (lf 16443482325) (lf 974943) (lf 15369453626))) (node (node (lf 1237015) (lf 136901614297269) (lf 1892455) (lf 3539279)) (node (lf 2080612377) (lf 811075) (lf 139104127639757) (lf 3473789)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 13798705064518622167094) (lf 102265185058846)) (node (lf 1080961228892078224) (lf 12691900403601361141784) (lf 3449251) (lf 16241279040))))) (node (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 32439284424723) (lf 136903762043033) (lf 3244303)) (node (lf 118208171548823) (lf 136901614182553) (lf 65427854876743) (lf 3440987)) (node (lf 4362330137) (lf 1745101) (lf 1974385) (lf 3408255)) (node (lf 10994736874783114616866) (lf 113813078204559) (lf 66528306077785) (lf 119857371365406))) (node (node (node (lf 909820593553129612) (lf 1753189) (lf 909820593553129612) (lf 909820593553129612)) (lf 7852204085) (lf 8389369947) (lf 3309867)) (node (lf 972878684850667668) (lf 846779546229620890) (lf 62129454243913) (lf 3457383)) (node (lf 352291) (lf 5973286983) (lf 67627817787491) (lf 15369109520)) (node (lf 7315267629) (lf 114912858316945) (lf 8389615707) (lf 15704342563))) (node (node (node (lf 13892722831) (lf 15436914790) (lf 13892722831) (lf 13892722831)) (lf 93696104730989123407855654) (lf 1135028616763637916) (lf 3211577)) (node (lf 120409073885339) (lf 68723839311901) (lf 59930565173323) (lf 3482023)) (node (lf 30239724199943) (lf 129206509478091) (lf 134156727763122) (lf 119856968712216)) (node (lf 97318524510375) (lf 119861130461395) (lf 16980549869) (lf 126456051843126))) (node (node (node (lf 936845489248256140) (lf 136355683172466) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737953558569) (lf 128658297356515) (lf 3293509)) (node (lf 990895282651824268) (lf 4228341791) (lf 62129722712109) (lf 3424633)) (node (lf 3825606697) (lf 15906480331) (lf 139104664576181) (lf 10469810204)) (node (lf 62126769446957) (lf 119311441748119) (lf 2072817) (lf 136351925076026)))) (node (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 92487031319405306755432466) (lf 104576584825608357357961290) (lf 3522847)) (node (lf 117659959230615) (lf 33539064487979) (lf 13208400238713586106406) (lf 3318163)) (node (lf 532511) (lf 56630151028807) (lf 1657386792527921232) (lf 3539327)) (node (lf 129204361732267) (lf 113813011087502) (lf 13872496543863466033208) (lf 128653464518686))) (node (node (node (lf 95118293082253) (lf 16107880560) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 8389369933) (lf 3440943)) (node (lf 32437673631771) (lf 102816283967642) (lf 66528037642281) (lf 3359083)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 65428660183091) (lf 133050571571216)) (node (lf 15906218155) (lf 132505178579089) (lf 8255332411) (lf 11677491246))) (node (node (node (lf 11745353871) (lf 16644874360) (lf 11745353871) (lf 11745353871)) (lf 101717107957927) (lf 6376087631) (lf 3506491)) (node (lf 14698373275) (lf 139100906021037) (lf 58830516477995) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 15772262603) (lf 66528306159701) (lf 133051108442136)) (node (lf 792729753094504590) (lf 7852466261) (lf 16980484285) (lf 136351656640566))) (node (node (lf 5570224147) (lf 66524279136281) (lf 860261) (lf 3162443)) (node (lf 86441664369572064459407374) (lf 4362575929) (lf 68727060930605) (lf 3539321)) (node (lf 11342766217) (lf 15906611405) (lf 9298276040562678857908) (lf 131951865233436)) (node (lf 132503030849709) (lf 118761685926038) (lf 3187075) (lf 1753152)))) (node (node (node (node (lf 1400973) (lf 119860592590926) (lf 1400973) (lf 1400973)) (lf 133603213631667) (lf 121510733439179) (lf 3227941)) (node (lf 119307280507029) (lf 32439015923739) (lf 127008828350631) (lf 3539297)) (node (lf 237585) (lf 118211393167559) (lf 16175177961) (lf 95667175669776)) (node (lf 12550791339) (lf 5436465225) (lf 16712114361) (lf 138549069316126))) (node (node (node (lf 43432789811215) (lf 14630559834) (lf 43432789811215) (lf 43432789811215)) (lf 16443187381) (lf 139103053766861) (lf 3162419)) (node (lf 50031738740763) (lf 35738222026781) (lf 132506789404841) (lf 3178861)) (node (lf 1482925) (lf 15638143177) (lf 111829992268435379385417778) (lf 86871619387416)) (node (lf 15906218125) (lf 1728595) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 927837191354318991) (lf 136354877866086) (lf 927837191354318991) (lf 927837191354318991)) (lf 101167352135846) (lf 729169) (lf 3408193)) (node (lf 121508719730843) (lf 1135011022429913260) (lf 13355992207350703931434) (lf 3277173)) (node (lf 127005875364007) (lf 15772377291) (lf 68727597867093) (lf 95667980976156)) (node (lf 1450033) (lf 14295916693) (lf 1007735) (lf 113262180548666))) (node (node (lf 117108525703317) (lf 94298575369917379513745432) (lf 1908965) (lf 3440975)) (node (lf 10671571086) (lf 581699) (lf 139104396091627) (lf 3391869)) (node (lf 15637815465) (lf 44535523139655) (lf 7986896999) (lf 10603487262)) (node (lf 132503030833297) (lf 8120901717) (lf 3293443) (lf 15435874368)))) (node (node (node (node (lf 1663119) (lf 131955220676686) (lf 1663119) (lf 1663119)) (lf 1482805) (lf 120960977551514) (lf 3309863)) (node (lf 119309428007061) (lf 94905178124557991190806554) (lf 127558852591782) (lf 3309923)) (node (lf 532505) (lf 117661570236615) (lf 132506789224625) (lf 9664225296)) (node (lf 1417261) (lf 7583965261) (lf 136904835801273) (lf 13825064995))) (node (node (node (lf 43433863667727) (lf 131956025983066) (lf 43433863667727) (lf 43433863667727)) (lf 31339772796951) (lf 139103053652125) (lf 3359031)) (node (lf 102815008792731) (lf 68723570860077) (lf 9150634525732254580904) (lf 3375473)) (node (lf 1368103) (lf 50033081294923) (lf 134706483585203) (lf 10201071640)) (node (lf 11142112670088899674150) (lf 120410953392339) (lf 14020088513050675347548) (lf 12214362166))) (node (node (node (lf 114910844559497) (lf 136355146301546) (lf 114910844559497) (lf 114910844559497)) (lf 100617260679318) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 990878240020267148) (lf 4362592303) (lf 129207784521898) (lf 3252619)) (node (lf 126456052433063) (lf 7315529805) (lf 139104933028083) (lf 10469531676)) (node (lf 62125695688745) (lf 14832803989) (lf 974911) (lf 126456320278586))) (node (node (lf 30238650327059) (lf 101717107875993) (lf 65427989127267) (lf 3162451)) (node (lf 2080612369) (lf 11953940565911115726914) (lf 139104127639725) (lf 3506557)) (node (lf 1400875) (lf 12322848423588720590862) (lf 2039929) (lf 10603724830)) (node (lf 1466419) (lf 136903762043093) (lf 3482023) (lf 16643981376))))) (node (node (node (node (node (lf 2617368583) (lf 827459) (lf 2617368583) (lf 2617368583)) (lf 63225878470707) (lf 1117012018828214424) (lf 3162391)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 65427854876711) (lf 3473755)) (node (lf 253977) (lf 1876173) (lf 62129722695729) (lf 3441023)) (node (lf 10994736881380184383522) (lf 114363102478534) (lf 66528306077753) (lf 10604027934))) (node (node (node (lf 10537279629) (lf 1876182) (lf 10537279629) (lf 10537279629)) (lf 7852236853) (lf 6241869853) (lf 3326251)) (node (lf 972878684850667656) (lf 103366643826858) (lf 62129454243881) (lf 3506535)) (node (lf 417827) (lf 7047159881) (lf 67627817787443) (lf 126453501706256)) (node (lf 7315365933) (lf 132505178595529) (lf 8389615675) (lf 100067235512366))) (node (node (node (lf 96217938927759) (lf 15704342629) (lf 96217938927759) (lf 96217938927759)) (lf 93696104730989123407855638) (lf 778331) (lf 3359035)) (node (lf 12550660251) (lf 103916399665309) (lf 59930565173291) (lf 3539313)) (node (lf 56628540203047) (lf 13893214411) (lf 133605831098546) (lf 126454038577176)) (node (lf 97318524477583) (lf 133055269994707) (lf 16980549853) (lf 128655075131446))) (node (node (node (lf 936845489248256136) (lf 138554706460786) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558553) (lf 133056343867619) (lf 3342661)) (node (lf 1302559) (lf 4228309039) (lf 68726792478797) (lf 3449251)) (node (lf 7046832169) (lf 14832771277) (lf 134706483601589) (lf 15369207836)) (node (lf 62126769446953) (lf 119311441649815) (lf 2040049) (lf 138550948364346)))) (node (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 102816619602099) (lf 104576584825608357357961242) (lf 3293473)) (node (lf 1253401) (lf 67624059232307) (lf 13208400238163494748198) (lf 3375457)) (node (lf 4362313753) (lf 56630151012359) (lf 1657386792527921200) (lf 83572547584016)) (node (lf 12550774955) (lf 1712209) (lf 13872496543862660726840) (lf 131951999451166))) (node (node (node (lf 112710479126669) (lf 16242098290) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 8389369885) (lf 3457327)) (node (lf 50029859676187) (lf 1548349) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 1417385) (lf 13490512009) (lf 111830139851395719213367378) (lf 136349106503696)) (node (lf 12685025453) (lf 132505178546321) (lf 8255266907) (lf 113261375242286))) (node (node (node (lf 13892837519) (lf 128658296356966) (lf 13892837519) (lf 13892837519)) (lf 101717107957911) (lf 6376087583) (lf 3522875)) (node (lf 981886983952629915) (lf 139100906021021) (lf 13355992207901063921738) (lf 3473779)) (node (lf 100617059377319) (lf 129207314800843) (lf 66528306159669) (lf 136349643374616)) (node (lf 96768768688270) (lf 14564368595) (lf 16980353213) (lf 138550679928886))) (node (node (lf 3422773267) (lf 66524816023605) (lf 893029) (lf 3244363)) (node (lf 87421510402190) (lf 4362575921) (lf 68726792233005) (lf 3187075)) (node (lf 15637749927) (lf 14832738445) (lf 8121147507) (lf 133051376877596)) (node (lf 97318524493969) (lf 118761685827734) (lf 3195139) (lf 14630469696)))) (node (node (node (node (lf 1663117) (lf 15369617486) (lf 1663117) (lf 1663117)) (lf 102266796671155) (lf 120960977617098) (lf 3260709)) (node (lf 101715094462601) (lf 94905178124558541550665770) (lf 127558852821190) (lf 3162467)) (node (lf 532509) (lf 127007486189767) (lf 16175177905) (lf 100065222246416)) (node (lf 129205167055019) (lf 7583965263) (lf 136905641107641) (lf 12482723875))) (node (node (node (lf 43433863553039) (lf 15369715802) (lf 43433863553039) (lf 43433863553039)) (lf 16443220149) (lf 121510733389981) (lf 3277107)) (node (lf 50031738707987) (lf 68723839311931) (lf 136904835915977) (lf 3244397)) (node (lf 1876141) (lf 15638012041) (lf 111830139851395168316571698) (lf 95667712540696)) (node (lf 1433647) (lf 63228026200147) (lf 68727732084797) (lf 136351119769646))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 1585318752055656528) (lf 3440961)) (node (lf 121506572181645) (lf 1135011022027194524) (lf 129758144512202) (lf 3309941)) (node (lf 100067236446375) (lf 1053962173398221003) (lf 68727597867061) (lf 100066027552796)) (node (lf 35737416622125) (lf 14832836821) (lf 1007711) (lf 14362820666))) (node (node (lf 116560313385109) (lf 94300641436780481642561560) (lf 1941733) (lf 3457359)) (node (lf 10671538318) (lf 614467) (lf 132507057873101) (lf 3416479)) (node (lf 12416524425) (lf 43435743043599) (lf 7986896951) (lf 95668115193886)) (node (lf 132503030800529) (lf 8120901705) (lf 3326211) (lf 15704342592)))) (node (node (node (node (lf 1400987) (lf 136353267253326) (lf 1400987) (lf 1400987)) (lf 4094074931) (lf 120410617757850) (lf 3326247)) (node (lf 119309428007049) (lf 103916399648939) (lf 127008761233574) (lf 3342691)) (node (lf 532497) (lf 126457663258823) (lf 1085497268139327664) (lf 113259361976336)) (node (lf 3288703019) (lf 7583965257) (lf 1121530463204868280) (lf 1753123))) (node (node (node (lf 9961593105863934074886) (lf 133055537627226) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 65424767508531) (lf 1135028616763703500) (lf 3424567)) (node (lf 120407194837147) (lf 68723570860061) (lf 9150666052578913616040) (lf 3408241)) (node (lf 30239724216359) (lf 58829979639883) (lf 133605898215603) (lf 10201096216)) (node (lf 11142112670088899674126) (lf 133605092925651) (lf 14020088513050675347516) (lf 113261912113206))) (node (node (node (lf 792713258540826760) (lf 138554169589866) (lf 792713258540826760) (lf 792713258540826760)) (lf 1515577) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 990895282651873428) (lf 4362592287) (lf 1941613) (lf 3342711)) (node (lf 1384489) (lf 7315628109) (lf 136905641320661) (lf 113260167282716)) (node (lf 35737416622097) (lf 16443416725) (lf 778303) (lf 128655343566906))) (node (node (lf 30238650327047) (lf 136901614297257) (lf 57731273482311) (lf 3211609)) (node (lf 4362330141) (lf 1679561) (lf 9298240007368016167116) (lf 3539325)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 66528440393817) (lf 10603749406)) (node (lf 32439284441139) (lf 119311441764505) (lf 3514795) (lf 16912449600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca435c3c307d5 0x7a43d5486d88de 0x78438d486f83c6 0xde238ac86f0e2a) (w 0x21c61cb886f8892 0x21ce09181290915 0xe2243ac3310611 0x122243bc38d0652)) (q (w 0x1c0c35048798ae2 0x21f6086878e90f7 0x1e4a43fc10d0f15 0xe941c44881821a) (w 0x196e300865a9107 0x195c442c6e70dc9 0x1b9437386c0910f 0x222623184968dcb))) (q (q (w 0x18a2445c4030611 0xb6c3d346298e06 0x15c42c4488d85ba 0x1c042f0488f8946) (w 0x1c0c34748918c06 0x225638187009127 0x3da323c7030c8d 0xe843894897810a)) (q (w 0x17f435248998f1e 0x1b8244dc48f0d4b 0x22762f08895912a 0x1e0a44fc571111e) (w 0xd3c20b48a1821a 0x229608e87489147 0xaa2453c16f097d 0x105a454c2a7003e)))) (q (q (q (w 0xd8443a48ab8786 0xc22457c38b115b 0x1c0c35e48b1868e 0x144c45ac7011167) (w 0x22de2b884a30bc2 0x1ca245cc01d0715 0xea418448bb823e 0xdc418448bd874a)) (q (w 0x1836300860c917f 0x13cc33186dd0d6d 0x65c0e944f385fa 0x230e0a381bc9183) (w 0x1af2462c21504ad 0x1c2c2f048c78c52 0xad615a876c8e17 0xe1a464c2e30f55))) (q (q (w 0xba43be48cb917a 0x16c43ec48cd8f76 0xb6c3dc48cf8b5e 0x15c441448d185b2) (w 0x2356223882291a7 0x1f0246bc8d31061 0xe3246cc8310ae6 0x15cc3e248af915e)) (q (w 0x15e442a48db8ae2 0x95246dc8db0f9a 0x54c24e88dd82f2 0x111c225878491bf) (w 0x238e0c081be91c3 0x239616e82d90f51 0x184431ac6ef0c69 0x3e2473c12d0416))))) (q (q (q (q (w 0x9a412248e98112 0xcb424984bc91d7 0x23b615b82f2897b 0x16fa11ac2350ad9) (w 0x143a477c5570576 0xfba478c1dd095a 0x1a82479c3290662 0x1b9428746a19166)) (q (w 0x73c00e84da8dcb 0x23de0aa849891eb 0x1eac3dd87f50962 0x1f42258c7fd0ff2) (w 0x3ca47cc7ff059e 0x1ddc3d888fb810a 0x20c04287c091fb 0x14c07a48ff81e6))) (q (q (w 0x240e02687a69203 0x241604284030145 0x19da348c6930d21 0x1a4c33c46778d8a) (w 0x18fa483c6310cf3 0xb843bd45fb8bf6 0x242638186808c7f 0x16943f3490b8d1e)) (q (w 0x17fc326490d8fb2 0x243e37b86488c9b 0x1bca326c64d0d11 0x17e433349119212) (w 0xe1a489c61b05fa 0x1c1c2f049158636 0x245e1a887ea8e0f 0x2052445c3ff1115)))) (q (q (q (w 0x17f43174919809e 0x247612f82489237 0xa6231ec7030c79 0x15cc3df491f83fa) (w 0xb943be4921903e 0x1b14384492385b2 0x704317c5e10c5e 0x18ce3008632924b)) (q (w 0x20c2493c18b039d 0x24a63f687c104d2 0xc22495c15504b9 0x1bdc37a4435886a) (w 0x17fe2ff860a925b 0x4b432286f10c25 0x24be02780f48c17 0x1702498c053039d))) (q (q (w 0x17cc31b49338b42 0x4ea2f9c617041a 0x197c17e4617904e 0x1de42b987928c6f) (w 0x4b42fc861a926b 0x93400c81d28bf3 0x186e0c482ab054e 0x3d249bc2db0ef1)) (q (w 0x31c3d58939809a 0x24ee3e887bb05ce 0x1faa49ec01b0559 0x65c0e5493f809e) (w 0x250e17387aa9283 0x3e24a2c19709b5 0x15bc3fd494780a6 0x15cc3fe49498ffa)))))) (q (q (q (q (q (w 0x64079494b8f76 0x2244a7c0f7129b 0x15762ae854292a3 0x19c24a9c46309b1) (w 0x255e34789558e06 0xe1a341c6f70d05 0x20ea4acc38b003a 0x233e46787df0b66)) (q (w 0x256e3bb82e50f51 0x256c17582e30ef5 0x19d6373867492b7 0x74a4aec1550939) (w 0xb743bb495f82aa 0xbac3d549618efa 0x12324b0c96105be 0x34c03c49638946))) (q (q (w 0x112c3c1407987ba 0x2596225878a81a7 0x1e444b3c45b0f19 0x1e224b5c44b12d3) (w 0x11e42a0496d8896 0x6540e7496f88e6 0x20ba4b9c05112e3 0x17f436149758aea)) (q (w 0x8426d846892ef 0x11dc1b4850292f3 0xc0418283b292f7 0x25fe38186ac92fb) (w 0x260615f81810535 0x1b32463c8c70a1d 0x6c02f46cd8dce 0x1c0c3644983802a)))) (q (q (q (w 0x1c0e06580f28d93 0x1c824c2c01b01e9 0x47c3f74987823e 0x7f415349898e46) (w 0x163a4c6c17d1317 0x24b4371498f8dc2 0x264e37785ea9323 0x265609680030c22)) (q (w 0x3ca365c6f70d95 0x17ac001499780f6 0xca419045eb8bda 0x266605f80f48bdb) (w 0x1afa356c6ad09a5 0x180c356499b925a 0x192c48d81bc8d5b 0xe342f68388933b))) (q (q (w 0x267e37b862a8bdb 0x9a43a746498c92 0x6043db426784ce 0x45c3af47b78fca) (w 0x112440a49a18fd6 0xe9c18449a3888e 0x1806300864e934b 0x119a327c147091d)) (q (w 0xadc3f5446788e6 0x26a632386f2934f 0x8426e49ab8532 0x137c26c49ad803e) (w 0x13724d7c5bf02fa 0x204a4d8c01b003a 0x22cc33849b3869e 0x17f62fe86588ce3))))) (q (q (q (q (w 0x22ce224844b0f01 0x1df22fec5fd0d85 0xc40df46c384d2 0x26de1038536936b) (w 0x10d24dcc01f1309 0x26ee20b84358862 0x1df24dec0c9083d 0x128419c49bf822e)) (q (w 0x1d4c08a87129383 0x271622587769387 0x1ac24e3c44b0f19 0x192e32589c98d8a) (w 0x272e0d581af039d 0x134a4e6c169039d 0x192c14d49cf8302 0x1bdc357464b89a6))) (q (q (w 0x274e300829693a3 0x2462357c99f0d5d 0x24664d18373088e 0x19f24cfc0ab01e5) (w 0x19b233ec65f0dde 0x77c395466d8dde 0x1ed60db81e10f6a 0x1ff24eac4e10b85)) (q (w 0x245c3f7426d84da 0x107a48bc4470892 0x138428849d78786 0x1b9e37386a293b3) (w 0x3ca463c8c70381 0x5ac12b49db8112 0xc6c1c649dd82b2 0x278600c838893bf)))) (q (q (q (w 0x278e0e7801f01e9 0xfb44f2c3d70611 0x1df24f3c36711e6 0x111c22587ef137a) (w 0x27a618a8386937b 0x3241c683e901f1 0x1fbc3f5877d127e 0x26f422384490896)) (q (w 0x32407849bd8fda 0x245e48b89bc93d7 0x1fda144c12f0511 0xf4418449bd89b6) (w 0x27be15487d093db 0x3d2497c0c9125d 0x7407a49f18192 0x8407a49f393ae))) (q (q (w 0x9724fbc38d13eb 0x1bcc2e149dd93ba 0x264c32f46038c06 0x26524c9c2fd0006) (w 0x3d2102c1ff040a 0x85412e49f98082 0x27f610a82ac93f7 0x1192489c9130259)) (q (w 0xc14222446588e6 0xf6c2a044438886 0x27fe1a78386888b 0x18a2f9c5f30259) (w 0x106a500c36706de 0x151a501c41f06c6 0x22542c64a05842a 0x15bc2a588958bc2))))))) (q (q (q (q (q (q (w 0x28263418704940f 0x1094505c5e1081a 0xcf44c94a0d888e 0x103430186809327) (w 0xfa41f383e08c07 0xdec4ab84568d03 0x13842674957872e 0x2bc2084a0f8b46)) (q (w 0x1a1a508c5af067e 0xfc2358c6b10d8a 0x109420846c58636 0x27340e94a138b4a) (w 0x278601089e0939b 0x1a2429786930da1 0xd0e1a188828da3 0x3ba441c2150a85))) (q (q (w 0xe5c28640ef8082 0x1ddc05d8754942b 0x285e01380248eab 0x126250cc19b13f9) (w 0x56250dc153096a 0x1c142f04a1d82d2 0x288613e825a943f 0x178437a86f70e09)) (q (w 0xbf237bc5bd0deb 0x1bcc2df46678cce 0x288e17487a68e0b 0x115a512c08901ed) (w 0x1c32380c7011126 0x178414e88938c02 0x26a64d485c2944f 0x1c34321c65d0c85)))) (q (q (q (w 0x85a32ec5e1048e 0x190c1254a1b9436 0xe2400d84dc9453 0x28b618f83ea9457) (w 0x1442190c321070d 0x56412a4a2f872e 0x95409881589463 0x28d61f984569467)) (q (w 0x26a615b89a9052d 0x178251bc31f07dd 0x31c07948b5916a 0x1a5c377865e9473) (w 0x128c43c465f85fa 0x28f60b8825a9477 0x126251fc01b01ed 0x290e25c8a4182a6))) (q (q (w 0x29162b082110a85 0x16f2331c66305f9 0x160c2bf850d1336 0x125c453849e8aff) (w 0x291e19d84da914f 0xa722cbc59704ad 0xd141904a49816a 0xd160b784ba8643)) (q (w 0x1222525c5490b81 0x2d42084a4d88b2 0xfc40438406949f 0x199417e4a5187d6) (w 0x294e22c85408ccb 0x15042a3822f0ad9 0x295e0d284f294ab 0x23f2380c7010bc1))))) (q (q (q (q (w 0x1d5608681170eaa 0x1a2233ec67d05f9 0x33420f46898d26 0x224e44985e08d27) (w 0x135a1f0c07507c1 0x296626c88fd8046 0x1dda449c8930531 0x19d43514a239446)) (q (w 0x2824207467590e2 0xc6c1f546a38bc2 0x254c23188fc9413 0x296e185837c91fb) (w 0x15aa2b4c4790ad1 0x11d425e456b88f2 0x8d623c8234897b 0x12ea2b6c4790ad9))) (q (q (w 0x11d425f44bb88ea 0x140e23b8502897f 0x140227fc47709fd 0x2464470450188ee) (w 0x61609281849233 0x23ba2adc4710ab5 0xbd418948ef8b4e 0xd0617b83408627)) (q (w 0x12ba0c3c125030d 0x11c42ac44af88da 0x836093820c8ab3 0x13c2105c1270415) (w 0xbe41dd44f188de 0x60e09281828777 0xc420a6c1230299 0x4a422f431185ea)))) (q (q (q (w 0x1176094845c88bf 0x284a230c12908c1 0xb644764a13888e 0x23ae16d88ea91db) (w 0x2602473c12711cd 0x169450649818b4e 0x24ee49d88cc941b 0x180a4c9c2f71325)) (q (w 0x17d400146038b4a 0x17de2fb80028beb 0xa2f7c5ef0005 0x184409640038be2) (w 0x1846309812c8be3 0x4b2309c6150259 0x198417e412d8c32 0x185636d857a85fb))) (q (q (w 0x17822bdc6df0af5 0x1c242f046198e1a 0x198637786968bc3 0x1882303c6ef0c0d) (w 0x1bc434c46218dde 0x17be37885ee8d2f 0xbf2308c6f10c21 0x1b7400142fd8de2)) (q (w 0x184e36e86128007 0x1a6a331c6dd0cc5 0x1a3430746998d76 0x17d634685f48c1f) (w 0x187a332c68d0cc9 0x1944313461f8ca2 0x18ee328863a8c4f 0x117a2fbc6510bed)))))) (q (q (q (q (q (w 0xbec22e445f85f6 0x118617d846088bb 0x117222fc46b08bd 0x11ac230445d88d6) (w 0x11a6239846888c3 0x23aa25ec16f0979 0xb8c4c046518ae6 0x1a6e22489568d1b)) (q (w 0x19ca35dc01f12f1 0x12ac48946db8d06 0x224432944a98952 0x1b7e45a85108dbb) (w 0x1072377c29109a5 0xf4422246f18696 0x150c1e98546888b 0x1c3605580f48e13))) (q (q (w 0x2f415448eb8062 0x25e616185f892af 0x2c42e189110821 0x287a4c0c2bf0852) (w 0x10a45084a5d8d06 0x294e1da8a529423 0x151252fc5f70d3d 0x138436f4a61876a)) (q (w 0x298e04383ec8dbf 0x264a532c92d0b81 0x1bcc2e04a678772 0x29ae26f8a5894d3) (w 0x29b6270833f0c05 0x27e2295c52b0b81 0x6b42814a6f817a 0x135c539c4dd14e3)))) (q (q (q (w 0x28241c0846714eb 0x199435c438187d6 0x1ae60d384f189e2 0x3da53bc0210719) (w 0x13ac4894a7980f6 0x2ac4cb491389da 0x22d645a850c932f 0x29d253dc4e10a19)) (q (w 0x1b343424a75869e 0x16ac368840c8d0b 0xeee33e83ba8da3 0xed433ec33f0819) (w 0x282e19f8a0a94fb 0x115a189c0090625 0xe5c3804a7f8d22 0x2a0604283ec8e03))) (q (q (w 0x2a0e21d843d0611 0xf82542c3b50819 0x1c2a543c563077e 0x2882544c56f0b56) (w 0x5942c54a2182a6 0x1cda545c4ad0a26 0x1d563d5811d0eaa 0x2a3618583b507d5)) (q (w 0xfaa547c871081a 0x12cc24b4a918792 0xc6424b4a938632 0x2a4e2318a92952b) (w 0xde254bc08507dd 0x135a189c37b0626 0x8942ad4a9988c6 0xefc2a0455b8b1e))))) (q (q (q (q (w 0x156c2c445638ac6 0x2a6e04383ee8ab7 0x135a54ec3190939 0x295a1a4c4f70692) (w 0x128c286851306be 0x2a7e18583ee86bf 0xfaa355c5f90d55 0x30c4eb4aa18632)) (q (w 0x3341aa841c9547 0x127c1968498954b 0x15142e882a8954f 0x15b411a8a328ba3) (w 0x2aae06282a89553 0x862556c2370ad9 0xab4557c2ab0456 0x159410985429563))) (q (q (w 0x2ad606082aa9567 0x9c44764ab78336 0x79c1794ab983ce 0x155c2aa891304e2) (w 0x143255dc5c30b82 0xe4e1c98abd89d6 0x2afe18083191521 0x952560c5ad1121)) (q (w 0x10cc1844ac3842a 0xdb45384ac5886e 0x612538c4d709ba 0x1442563c6130c46) (w 0x2fc0794ac98ce2 0x2b360ab84989597 0x97412d82290435 0xc6420083ee959f)))) (q (q (q (w 0xfbc0188a5a95a3 0xf3c4564a5b81f2 0x10041fe830895a7 0x2a5625b8a948803) (w 0x21d61eb836710e9 0x60a10cc219054d 0x14ba56ac5f10c42 0x125a56bc7070d9a)) (q (w 0x340534ad98942 0x299e1db8a6695b7 0x2a3a2cbc5970a85 0x105a547c9551212) (w 0xc2256ec36d06ca 0xe5c53d4adf86ce 0x1584109854494f7 0x197e32f846095c3))) (q (q (w 0x28c2571c3c50a81 0x118c54a4a31842a 0x118433085f0952b 0x2b9e02480f495cb) (w 0x228a574c31b092d 0x19b41a048a3879e 0x22e448a466d8c6e 0x2bb611b82a895d7)) (q (w 0x28aa577cac50839 0xf5c4514a2b86a6 0x2bc61a889149147 0x1102499c54b1265) (w 0x79c2fc4af38602 0x50c24541e783ca 0x1b5c2ac41438956 0xd8c4f246d78cca)))))))) (q (q (q (q (q (q (q (w 0x89c1e686d695eb 0x2be61a9838895ef 0x2bee1df855f0a81 0x2bde2e18af70b79) (w 0x27a21d1c3a31349 0xbfc19043a7874e 0x26965258ae28643 0x27b24f4c22b042d)) (q (w 0x7f42a149ed86c6 0x2b8e061841c9497 0x229a57ec3cf0791 0x55a57fc497066a) (w 0xda41844b0182d2 0x2c161a883889607 0x144a54bc88b152d 0x193414d4b078946))) (q (q (w 0x2c2e18a886a9613 0xa6a586c1fd04a9 0x20c07b4b0f8c02 0x142628484569623) (w 0x2c4e2ab85551225 0x229a58ac0b1081d 0x2ec07a4b1788c6 0x136c28b81ce9633)) (q (w 0x2c760cc84da9637 0x2c6258fc1950555 0x1d5c3bc8b218082 0x47c08b810d0e2e) (w 0x1ce2592c7bb1647 0x21439c4b2791fe 0x1c5c08d8b269653 0xab2593c0410032)))) (q (q (q (w 0x45c3dd4b2b832e 0x1f041fc8b28965b 0x2cb43ab47cd8f9a 0x1372596c0bb1653) (w 0x1b744764b2f88c6 0x2cc60cd82ac8dbb 0x3d24eac5a313a9 0xe22593cb27165a)) (q (w 0x17c2596c0450756 0x293a599c1d703b6 0x15d45604a4f8b66 0x14be2a5852e9583) (w 0xaaa59ac10d0f75 0x71c5804b37818a 0x2b6622c8ad8838f 0xf661ec83cf0a81))) (q (q (w 0x2c06593810b0ef1 0x73a593c10d0ef1 0x118c1ec4b3983e6 0x2cee0f681ce87b3) (w 0xf1259ec0510719 0x56c0e94b3f879e 0x54424c4b41939a 0x2a642318a729687)) (q (w 0x84c2b0854294e7 0x294e5298a0e968b 0xe325a3c1510395 0x22cc069831b0032) (w 0x170c0fe89aa9693 0x136c1c084df0a8a 0x4f40ea81cc8703 0x1a3424789d9138a))))) (q (q (q (q (w 0x25ac323887b12ee 0x275422286f30df6 0xafc1c089c708ca 0xe0c066801f0ef6) (w 0x1e543a989650616 0x2b140558b4907d6 0x10841eb83db086a 0x176c2ef8417083e)) (q (w 0xef43c7838f0bae 0x34c45988e10612 0x2384459835112da 0x22cc1d283a90756) (w 0x736022838881a7 0x106a069c0d31166 0xd4406942bf886a 0x1062069c8e11166))) (q (q (w 0xe1c1c688750032 0x15242cf438186a2 0x1c4c08f89168707 0x184c33740d381a6) (w 0x34e22580d2882f 0x112e06980c91345 0xb5e0d7822b05ad 0x107c20e83d115bd)) (q (w 0x150411782168baf 0x2b4c1f745db8a8e 0x13a42df46138716 0x1a36195831e8cdf) (w 0x151a459c3f107da 0x23861e18541045e 0xf0c47082170a8d 0x25960aa825a91c3)))) (q (q (q (w 0xabc15b82a90fad 0xc6c0118b4092d7 0x27da4b6c38b0712 0x5bc0ab49a3809e) (w 0x1d124d5c497093e 0x271e04289c5823a 0x34c4e3891901ed 0x2356223891711aa)) (q (w 0xa5a48bc36d0a05 0x27c446a46498c92 0x1abc26948d581a6 0x246608e87408d5f) (w 0x112e22580f301a5 0x1d04020811b0e3d 0x34c409844b010a 0xc6c24f444b8892))) (q (q (w 0x34c027844a938f 0xe2419485d681a7 0x34c46a444b871a 0x175e18d89aa81a7) (w 0x4c40b5821b04ad 0x265246acacf02b2 0x14ca4fbc1490282 0x18cc0de4ad38d96)) (q (w 0x2d26103824495bf 0x11cc23a8ae91089 0x277c30986c49697 0x11ac4ca46138636) (w 0xc6c24e446b85f6 0x194c31e8244932b 0x12ee25d859e969b 0x70a5a7c1b30a05)))))) (q (q (q (q (q (w 0xfcc54f4b518c92 0x2d4e18c83ee953f 0x10725aac4390839 0x2d5e34983c707a2) (w 0x2c324dac17d1369 0x18040de8297027a 0x26442df4b0d8c66 0x2d661e883c69323)) (q (w 0xafe18483c1057d 0xb840ff82bb052d 0x13641b284dc96b7 0xdc01e871296bb) (w 0x1e04019871e96bf 0x4443ad4b6196be 0x1e0408687ea96c7 0x2d9e1cd851296cb))) (q (q (w 0x223644689430f75 0x250e17582e70ef1 0x2da63be810b0e35 0x1d140838a390f09) (w 0x1e5405e80f296d7 0x109c3a88773020e 0xe5c22b8b6b084a 0x13e627c84d896d7)) (q (w 0x2db6034810d16d1 0xaaa5b7c39706f5 0x2d3e5ae84d9169e 0xadc4e9c9d30c31) (w 0xf43be4b718b4e 0x2b244384b738fd6 0x137426c833b09be 0x32c1564ac9872e)))) (q (q (q (w 0x18fe31f877896eb 0x288a5bbc019039d 0x31c15549439286 0x2de65bb82aa9447) (w 0x2dee3c4813b0312 0x233646682df126d 0x72c1268b770559 0x2dec09d81ab126f)) (q (w 0x1dec13e827912c2 0x6ae3c488cd1246 0x1dea5bec1af0c35 0x23345bfc9230c36) (w 0x1e2409d4b8192c2 0x2e0c0d78b809707 0x233413e82790356 0x26464c8858a8357))) (q (q (w 0x1f425c0c7f30275 0x2e044b089230c36 0xb7c466827904fa 0x1c2411a461b8356) (w 0x2e163fd82358a86 0x2e0430d81af126d 0x6ac16f87d1032a 0x2584466827904fa)) (q (w 0x1340e941ab9246 0xb843e8888d032a 0x97230dc1ab0f76 0x20c07949238106) (w 0x14c43428410926f 0x152c22d833f0852 0x2f43fd87ef0eb6 0xb8c3e889fb0196))))) (q (q (q (q (w 0x176449f804d0f56 0x24fe05585df0bba 0x24dc49f8b110355 0x6ac04182810ffa) (w 0x6ac30d892303fa 0x13407b461b8fea 0x16d412682349247 0x24fe2a587fb0afa)) (q (w 0x24fc14382290469 0x11942da854b0ff6 0x15f430d816b0982 0x186c0b5815a927f) (w 0x177421286d093f7 0x1a3454046d18bbe 0x1fb436883b507e2 0xcfc1b987f508b6))) (q (q (w 0x6ac041857d170a 0x24fc30d89fb049a 0x1a362da84c108ca 0x1fac07b805302b1) (w 0x5ac0d580830d1a 0x27aa346c61b13f6 0x1340ac46d18106 0x27ec34687ef0da2)) (q (w 0x1a3630d816b0356 0x1ff4368c28102b5 0x186e30d816b0d1a 0x4563ad81150e35) (w 0xb84114823113dd 0xa1a346c7bb050e 0x24fe0b58229049a 0x24ee3dd82e11275)))) (q (q (q (w 0x1eac06382e30fa1 0x31c3e849eb82aa 0x27ae4f587bb05c2 0x6ac4f589371275) (w 0x23243e8461b8c36 0x27be553831c9193 0x27ee3e88a390355 0x27ec171804d0f55)) (q (w 0x1344464b858356 0x6ac5c28083170f 0xb840ca87d0970b 0x20c44687bb03a6) (w 0x6ac30d8b8501ee 0x1eac17189fa8c37 0x2e1607981aa93f7 0x1f425c4c463093d))) (q (q (w 0xb840c689cb0556 0xa0c14287bb1702 0x118c24c4b8b8502 0xb8413c87ba971b) (w 0x5c45c7c7d11702 0x74c0e88197031a 0x6c401084da9723 0x186c3fb82791702)) (q (w 0x27ec0e28b8502d6 0x8c415387d09727 0x2e4c3dd828705c2 0x24fc0b589fb038a) (w 0x65c0c68b8e838b 0x27ac36881c4927f 0x24fc0e781ab170a 0x186c3fb8b9102d6))))))) (q (q (q (q (q (q (w 0x22cc3f641c593f6 0x27ec02681c48da3 0x2e2c34641c58356 0x2e443e8816b018e) (w 0x22343dd804d05c2 0x186c3fb81c50106 0x8c415341c58356 0x5c40b581ca8c37)) (q (w 0x24fe1668a228d1b 0x20c49f82a301e5 0x9e413e8b810356 0xaa249fc1c50ffe) (w 0xb340d5893f018e 0x9f45c081c50ffe 0x20c49141c584f2 0xb8c3d581ab1247))) (q (q (w 0x8620e2c1c50fa2 0xf441e24219859a 0x7160e2893a927f 0xaaa49dc4fd09b1) (w 0x3d20c4c1891396 0x6ac5c280831206 0x240e0e282db05ba 0x72230dc2290c35)) (q (w 0x1ee24f5c17102d6 0xb6c16c81ab018e 0x20724fdc903038a 0x27ea5c2c3990742) (w 0x6ac02681ab1622 0x6ac06388e493f7 0x6ae4fd81c51206 0x1eea0e2c8e51191)))) (q (q (q (w 0xb8646887d105c2 0xde2464c4270eb1 0xcfc1bd4379867e 0xb864a882e091cb) (w 0xb84481c0c701e9 0x13448149fb809a 0x2e2e06582aa9623 0x31c4fd89db1119)) (q (w 0xaaa170c2e113b7 0x27ee06380f50036 0x2e3e3e082e70f61 0xa9a5c8c459093d) (w 0x2e1c4664b938592 0x2e1c48188cc970f 0x2e5605e8938970f 0x2e5e3f682db0f81))) (q (q (w 0x29825ccc19709b9 0xb6c3f74a618a92 0xb3c1544b9b8f86 0x2e7e270878c973b) (w 0x73a5d0c08b07d9 0xbca5d1c1950086 0x4d45bd4b4d969a 0x2dee0d981b1025e)) (q (w 0xa9c15681af16ed 0x2e9e1aa8ae2974b 0x109421787850ea6 0x128c2874ba98842) (w 0x2e0a5d6c1e11757 0x2cda5d7c1f503ee 0x16cc58a4b37859e 0x1cd408e877c962b))))) (q (q (q (q (w 0x2ece08e87349763 0x10425dac11b0e69 0xebc1844bb7867e 0x2ee6062841a875f) (w 0x22d25ddc31f1521 0xcd425f48b589c2 0x82a2cec59d02f2 0x187431c814d0256)) (q (w 0xa6c003806f0bea 0x191c0de81bf052e 0x16c417986530c52 0x604268420b8302) (w 0x1876212878489a3 0x18e619a832b1111 0x12625dec153042d 0xabc0714bbf8972))) (q (q (w 0x286c5c14bc18ea6 0x137453981ad0336 0x1d4a50dc4631532 0x26040da81b301c6) (w 0x1e542d284df0a06 0x2f0e18d87829303 0x2b225e2c3550789 0x29525e3c77d03c2)) (q (w 0xc645e285410b8a 0x8c26c87890602 0x8545664bc988c6 0x12fc4c0877b16f6) (w 0x111426c8b8309f2 0x1e245ae83090e12 0x10a45e0498188c6 0x224437985bd0b7e)))) (q (q (q (w 0x54c0a889351286 0x4bc28184b50932 0x159c1ef85a51302 0x158c2a087950a92) (w 0x5c010831d077e 0x11141aa8785089a 0x2d7426f8bc90612 0x1e2419d802309b2)) (q (w 0xf7e5e1878108c6 0x158c2a085671435 0x118c1828709077e 0x84411a82569287) (w 0x260609884bf159a 0x54c24c817904b5 0x15b45c18543042e 0x13ec52a83e91302))) (q (q (w 0xc744a1830909ee 0x2f0c3c481990336 0xf7c26e8a99035a 0x754031431d88c6) (w 0xf7e0e181bd16c2 0x1c4c5af839906f9 0x169c2f0494380c6 0xc7418c87829303)) (q (w 0x73c5e38776863b 0x6c44d887810616 0x64c27c878f09b2 0x2e0c50dcbc308c6) (w 0x118c18e82111486 0x2f062f38b4e96bf 0x66c3bd85a71351 0x137c5ae8ba902fa)))))) (q (q (q (q (q (w 0x2964281877d119a 0x7f45af8a1b0bce 0xc742f1879508c6 0x250c48383de9353) (w 0x1ddc4ad816902da 0x66c00a8b8312f6 0x1e040be81ad0332 0xc645e243df827a)) (q (w 0x1e2426e8b5d0612 0x118c4d487090a8e 0xc2c06983de9287 0x8c54c89b11786) (w 0x64c5c184b90932 0x150c2b085e31286 0x179c231831d1352 0x12cc184431d863a))) (q (q (w 0xbfc53943df89ee 0x15842b283df097e 0x2e0c10885430e12 0x6640c98a991356) (w 0x127c0b787890046 0x250e18e888908c6 0x1c4a31ac6350be1 0x14340ea839b00c6)) (q (w 0x113444886bd0a1e 0x5c3c287810b66 0x18fc1aa89b106a6 0x84410989350ef6) (w 0xccc19b85650a86 0x13f43c784bf1706 0x5bc25085e309ea 0x137418e8889093e)))) (q (q (q (w 0x118c4a184d909be 0x5545bd821689fb 0x78c4634565826a 0xd4c031871316c2) (w 0x2224250895b1362 0x137418e849f027a 0x118c4a184d909be 0x8544d5463f8eee)) (q (w 0x15b42a185650c7e 0x12fc1808333066e 0xc74444849f02de 0x6d40d881350f1e) (w 0x136427e8b5d0a06 0x1e0a27ec4631286 0x13f425b830915f6 0x2d7418e88890f12))) (q (q (w 0x1e0a25bc4631286 0x2e0c2b38541077e 0x1e2425b84f907be 0xc74444849f02de) (w 0xc76231894309b2 0x1e521efc34f0711 0x178225bc77b0b4e 0x13f62d4845b1136)) (q (w 0x1d0a2b2c333097d 0x18fe418856787f2 0x72a3bbc6bd0a19 0x105c1a048898036) (w 0x1df417087ec8683 0x253a170c2e505b2 0x1444b642e58106 0x226e0cc88f4882f))))) (q (q (q (q (w 0x1e42444c88903a1 0x23a2463c78b063a 0x1344b848f5818e 0x43408f87129287) (w 0x22541768a64929f 0x256e2d28425143e 0x136a4b6c17d09b5 0x1cc054497186d2)) (q (w 0x286e1f28b3e9353 0x2da21a2c4750689 0x113c5274a65929e 0x293e2d38b5a889f) (w 0x2a1a35dc4730d75 0x11345084a7387fe 0x50e2b981429423 0x1342094c12908d5))) (q (q (w 0x25bc52a446b8b62 0xeee17c83ba89a3 0x19b236bc4710dad 0x39c5b6466d85ee) (w 0x282e2d78a0a94ab 0x2c4a489c46f1225 0xb645b84a8788de 0x48e09189f685b3)) (q (w 0x2daa254c46d0951 0xb8c58649f78892 0x29ce21d8a7285c7 0x281a586c44916dd) (w 0x11243804a078b42 0x282e2268a0a8e03 0x13f245ac5a31169 0x181401f44fd8aea)))) (q (q (q (w 0x15b42a1403f8006 0x116c24546058e12 0x2cfe1a7844a9627 0x2dda4f1c04d13c5) (w 0x2a9c25f4b5b803e 0x191413a4b5f8932 0x8c1c442758c22 0x19160268b188c23)) (q (w 0xafe15f84350de1 0x12ba21ac53f08cd 0x14c4fa44af8d56 0x1bc602380f68d57) (w 0x140e26c8b5d0a05 0x26f24f7c9ef093d 0x17b24dec33b067e 0xcfc2094b6186a6))) (q (q (w 0x20bc2a5883296d3 0x2db619f84d496d7 0x12f60e884bd0715 0x8d25b7c08704ad) (w 0x1ac426a4b71842a 0x18140a984648d63 0x2b0a5bbc2151586 0x4ea5bdca3102d2)) (q (w 0x83c09d4ba988e6 0x15ae1e9856a9787 0x15025e2c4a30b15 0x31420e4bc78786) (w 0x298e1da8a629793 0x53c5d181eb1705 0x2e8e12b825b041e 0x276248bc91709b5))))))))) (q (q (q (q (q (q (q (q (w 0x2f0a4cdc9d51336 0x2f2e15682ab0596 0x2f36163820f0549 0x25825e7c215054d) (w 0xb843bd8bd1832a 0xb845c3877a97a7 0x2f5e346896097ab 0xfb41f8832b13c9)) (q (w 0x2f66087875293cb 0x1dec1188b830596 0x1df40d5873505c2 0x2f6c5bf896097b7) (w 0x1dec0ca82a696ff 0x2dfc5e1896105c2 0xb843bd878917b6 0x5ac5e981ca96ff))) (q (q (w 0x2e1c5bf896102e2 0x253a5bfc2e10ef6 0x1df44b081d30086 0x3044df875297a7) (w 0x26fe170877b055a 0x26fc1298ba3129d 0x1dec5e989610efa 0x253e5ea8b7f05c2)) (q (w 0x13624dfc0c11799 0x1c4a5bfc5030362 0x5d45af4ba383c6 0x2f4e0aa8254979b) (w 0xb843bd8bd1129d 0x184600d8610929f 0x24ca5e8c3970f1d 0x17025eac5a10dea)))) (q (q (q (w 0x1bcc530c40f14c2 0x169438588910d12 0x2f525eec0d317b7 0x22445344bd58ade) (w 0xc743c64a698b4a 0x91a5efc791063b 0x1a345d44be1840e 0x9fc5d44be38c36)) (q (w 0xb241544be584f6 0x2bb6576888297cf 0x2fa600f802313ad 0x1d8a25ec0530979) (w 0x1abc47140ad815a 0x1abe17085b10302 0xb842d881810c95 0x2fae2d8829a8c97))) (q (q (w 0x2b25f6c3ad0611 0x1a1429b40ad816a 0x16b42d487de97df 0x2fce03d83ec97e3) (w 0x1d4a5a4c2e11691 0x1efa5fac0b1016a 0x115a472c7c711ca 0x241c1bd4bf787f2)) (q (w 0xcec2694907837e 0x2b7e56f861897f3 0xf0c50189e50835 0xca4198886a9407) (w 0x2606170898090d7 0xab2449c2e11125 0x3340cd84dd086a 0x149424544358d26))))) (q (q (q (q (w 0x175444286e70b16 0x2fee0fe86508d27 0x220a49dc1911275 0x6f25b8cb710b2a) (w 0x2ffe1558bfd82fa 0x2dfe26c851716fd 0x15242fc84ed0b7d 0x116423085430d3e)) (q (w 0xb840c282969803 0xa0c13d808a830b 0x36c017843e8507 0xb7c4a74c0381be) (w 0xbae175894e980b 0x1fe2603c577105d 0x213a38ac7b50e2a 0x70447187c7028e))) (q (q (w 0x11ae270846a8f6b 0x194030817303f1 0xb845c387d482e7 0xa2609a82889813) (w 0x2c262d98b090821 0x1774158826f0415 0x302e2b785730ae2 0x6d60da81b100c9)) (q (w 0x1fb2606c42101c1 0x303e2f2882d175a 0x2242608c2dd0fd9 0x7343904c1381a6) (w 0x87409441cd9026 0x7f40ed81d70c0a 0x6f40e1806b000a 0x24a40a382490ca2)))) (q (q (q (w 0x234c2be84590f82 0x1812094c7ed08f6 0x1f5a11ac2351466 0x8d40fe821505b2) (w 0x18cc32187ed0252 0x234c60880d30c32 0x116441985a30afa 0x20bc23d81b7099a)) (q (w 0x121c4ce412988b6 0x169c15b82d9052e 0xb740fe82150fae 0x131426b882a890f) (w 0x131619d845909be 0xe3c1cb83a10399 0x6f431486bd0a22 0x150c2ca8255027a))) (q (q (w 0x20cc0698459090e 0x179c41681e10bc6 0x131419d87ed05ba 0x133426e882a839b) (w 0x121e19d845902fa 0xc86409832114e9 0xe3c1cb882b1046 0x178428885a30b4a)) (q (w 0x6f4314891b0d7a 0x7343e081470af2 0x11ec22c84c5090e 0x7842f1883301a6) (w 0x1fb416e85e7105a 0xe3c1cb8320839b 0x26cc26b4321905a 0x144423f84df10e2)))))) (q (q (q (q (q (w 0x20ac41183210a26 0x1af42f085a30b4a 0x18c4314891b0cf2 0x1fb441981e1037a) (w 0x179c2f180d3105a 0x6dc5c7847b08b2 0x13363e08579028e 0x7f437686430ca1)) (q (w 0x155c302858b0b2b 0x118434f85f9043a 0x162a318c4590a42 0x20bc5b585a1113a) (w 0x20c43cf88250c62 0x1fb42f2883301a6 0x1f5c06389f88c63 0x296426f86f70b4e))) (q (q (w 0x22842f2883301a6 0x22763f6882b08b2 0x2272469c5a11121 0x11ec46b858508a2) (w 0x16542c645859062 0x17e410e85570c0a 0x281c41784610d3e 0x24a40a386310b0a)) (q (w 0x11643cf88250f82 0x34c418847b11ae 0x1fb416e85e51066 0x20c02080f68b2b) (w 0x1f5c10a82348c63 0x20cc2d085a7105e 0x4343188782846b 0x4743a1889d8fda)))) (q (q (q (w 0x1044cc499d8fda 0x1c844ce8594940f 0x1fb40ed81d703be 0x1fb44f188a08b2b) (w 0x15242a18b6a933b 0x2214328858b03fa 0x179430c87070c86 0x26724f1c7ed01a6)) (q (w 0x155c5724a3383aa 0x28cc3d84a758a96 0x170a2cac82d0b2a 0x1a74332842d09de) (w 0xfd42a58a7508c2 0xd3c411442d87ee 0x10b422885c089df 0x26740f98986885b))) (q (q (w 0x267641687ed130f 0x5f41578bcf16d5 0x1f5c0de82f30b16 0x246c32d88850f82) (w 0x186438389e30dba 0x179441980d30bc2 0x1ac12449e38fda 0x2d34329820d0c7a)) (q (w 0x2fec4b54a3385e6 0x1d8437680c50c86 0x28cc2db82c50b16 0x1f5c3e0869f0c76) (w 0x169c11a84611046 0x9c44f185a10b4a 0x116409581410956 0x20cc418847b11ae))))) (q (q (q (q (w 0x165441687ed0bca 0x162a095c99d0f62 0x47c17687210b0a 0x221421682c314ea) (w 0x200c50f8707125a 0x11ec46b879f104a 0x1fb42f2883301a6 0x506418882d0256)) (q (w 0x28cc0fe821d0c09 0xb044bc442d969a 0x1a7c0a3863b085a 0x20bc23087c11252) (w 0x20942d085a7046a 0x11ec46b84590f3e 0x20b43f685e51066 0x4ac4ce87b10b2a))) (q (q (w 0x1c820a0c1410583 0x10b608f8743113a 0xbcc2c2c11d1252 0x3145ff45b78fda) (w 0x256c2c488230902 0xadc16187d714ea 0x45c3b085b7055e 0x246c32d88850282)) (q (w 0xb042f086190e0e 0x20944ce87b10256 0x20c423d88d70f3e 0x1fb42f2883301a6) (w 0x250a095c595105a 0x1f5c3d8819716fe 0x4ac17082dd180a 0x116441685e50fda)))) (q (q (q (w 0x221c179412b9056 0xe7432f41418b1e 0x25dc2c585130a4a 0xbcc32b8659110a) (w 0x1182160c3f707ea 0x198c211840d076e 0x1ad435b88230cc2 0x204c26b886d069e)) (q (w 0xe5c26f84c5034e 0x144c287839f073a 0x178438589770d12 0x20ac22c88251006) (w 0x11c58c44c581a6 0x45c3c187210ec2 0x2b92023c10d023e 0x194a292c5ad0566))) (q (q (w 0x11ec46b85959826 0x1e0c31887208c77 0x10b232fc10d023e 0xbcc331c92904e6) (w 0x162a31dc8310c76 0x2adc3b046b58b76 0xb1615b82c50fae 0x235c31d82af098a)) (q (w 0x4ac251882b08f6 0xb040a0463b9062 0x209440186630283 0x4ac251847b11ae) (w 0x162a160c63b1062 0x1452f46638dca 0x1944124846100d6 0x18cc32186930382))))))) (q (q (q (q (q (q (w 0x160a386c70d82 0x1f040028a6b1759 0x200c08e87430cbe 0x11ec46b84590f3e) (w 0x20c409584a31056 0x1631d80470f62 0x20bc2d58aa51045 0x29642e585c51106)) (q (w 0x9bc11a85250fae 0xb0400282711252 0x1e7c41280470c76 0x20ac418847b08b2) (w 0x8d602387b0800b 0x4ac00282c183c2 0x14962aa83ba800b 0x1fb21cec39d1579))) (q (q (w 0x6cc5bc4005800a 0x65c26c850316fe 0x1a4e535850e8c77 0x1ade2a4888316d5) (w 0x95c07982a113f5 0x223c12f863f0106 0x128c23d88d70b16 0x281c3b0463f9062)) (q (w 0x10be212842f1046 0x159c21785090b79 0x1a4c0f187210c62 0x1bac49689770d22) (w 0x1adc31f86e30dd2 0x18ec3d88b8f05d6 0x20c425185051066 0xb843eb85df0bb2)))) (q (q (q (w 0x13642e68a228a13 0xb7460287b1032e 0xb843eb85090fda 0x1164415812b000a) (w 0x4ae4fd8782800b 0x73c1c4817d17f1 0x1141c545098096 0x134c0dc848d0616)) (q (w 0x75428487b10252 0x272440987210a1e 0xe5c1d089770d4a 0x34c45a85e1071e) (w 0x235c41985a309c2 0x20c4251800508f6 0x18c622a858e8253 0x1e0c51380b30245))) (q (q (w 0x1d0c04181fd0fae 0x9bc12d82551586 0x1f04318825f04e6 0x1ec40de813d028e) (w 0x144c26384e5008e 0x20bc41288030a1e 0x1fb441884a308b6 0x22142f0891b12ee)) (q (w 0x34c23d88d70e0e 0x9ce3f682c1000a 0xbcc157810d0255 0x8542e488a88257) (w 0x4aa31fc9291106 0xb042fec50f0bfa 0x16c426187d70c7e 0x128c09487ed04e6))))) (q (q (q (q (w 0x116c417883108b2 0x4ac3eb4129800a 0xadc2db427391da 0x130e3f685e51066) (w 0x2bb438480cd0789 0x1f5c10a8a050c0a 0x9cc49484c30b6f 0x130e3f685e51066)) (q (w 0x2fac0a389970491 0x197c3c181810f82 0x1d0c023810d0f62 0x1d8231fc2b7023a) (w 0x45c3c186c794de 0x1ec40ef8721021a 0x1fb431f87d7133a 0x196c26186010c86))) (q (q (w 0x179441985a30c32 0x4a441680d311ae 0x11ec002845b105e 0x196c26182f108b2) (w 0x20cc3f685a30c32 0x4a441685e501a6 0x20bc23d88d708b2 0xf12094c00508b6)) (q (w 0x1812261c2a90196 0x1c2426185c9046e 0x2e5c4418215140a 0x1fb417087d7180a) (w 0x1422d882f0252 0xf2c4d2400588b2 0xe7c4118665084a 0x1a74289839d0642)))) (q (q (q (w 0x1864417846108fa 0x200c2d382b71582 0x34c23d8459104a 0x20b42f188330fda) (w 0x194c41580050bce 0x25dc32a892d0cb6 0x25d446941298cb2 0x61c0de439f905e)) (q (w 0x144c288848109da 0xed450287c088fb 0x109430c840d0af2 0x11f419088230b4a) (w 0x734230869f0c4e 0x18ec3d8839f0a42 0x24244bb81290fae 0x194c32c865b0c52))) (q (q (w 0x20cc069847b08b2 0x142f3882d0bc6 0x27d426e41299056 0x6f40e0817d0062) (w 0x15e40a386190c66 0x1ec43c1865f0f82 0x474023810d0e86 0x1a4a2e4c8330b4e)) (q (w 0x20b41cf86bd08b2 0x34c2f188330bce 0x284c277439f800a 0x2f0456480ab1026) (w 0x6f40be848709ba 0x20b4419847f0902 0x179c2f1863b0f62 0xe7c23fc459000a)))))) (q (q (q (q (q (w 0x186438586330d12 0x20cc069882f0b42 0x13321cfc0050bc6 0x13641da817d140a) (w 0x143c41184df141a 0x1a2423e847f0642 0x186438586bd0c66 0x734416847b1122)) (q (w 0x1a7c313863b0f62 0x1f5c1cf852108c2 0x11642f380d30b92 0x142f188330fda) (w 0x8c21a43219056 0x10d6518812f0a06 0x5f42fc819d0a05 0x1f04266826104ca))) (q (q (w 0xc842d28823086a 0x14840e684610d3e 0x11ec3cf8825073e 0x1ec4419827304be) (w 0x4a42e487d70c76 0x179c2f180d30fda 0x73622c882b000a 0x281421a855f0789)) (q (w 0x15e44ba87c11106 0x17243eb863b039a 0x1164094827304be 0x1fb406985e708f6) (w 0x20ac00285e31066 0x179c41687ed0582 0x114c4ea4129800a 0x276437982b7039b)))) (q (q (q (w 0x7bc30b43218d7a 0x27521cfc50903d6 0x208a21ac42505da 0xc41c4843506a2) (w 0x2d141cf87b10382 0x204c39083210fae 0xe3c1cb83a10902 0x272413989d90a1e)) (q (w 0x194c35e86f30c66 0x116444886190bc2 0x13842d187ed01a6 0x179c41685e31066) (w 0x4a422d882f000a 0xe7e08e842c8253 0x4a42bc842d8f82 0x20b43f682c10fda))) (q (q (w 0x185a094c0050bce 0x250c261814f035e 0x28145b8855f04aa 0x20bc5a28883042a) (w 0x1ec431d882b08b6 0x2e5c16e8c050fae 0x178c3f6812905c2 0x1622c80050bce)) (q (w 0x140a094c5491495 0xa5c0ce843582fa 0x29ac2df4185830a 0x16fc17186fe833b) (w 0x11fe2d3859488fb 0x2ac2fc826511fd 0x14a416c889302fe 0x120615b85a70aa6))))) (q (q (q (q (w 0x15642158a6b0b85 0x1bcc0ce82250902 0x1e7c412857d1122 0x1b5434f882b08b2) (w 0x34c002845d0d32 0x23fa215c2b70b4e 0x20c413484818176 0x1ec43c187610856)) (q (w 0x11c08681170e86 0x10ae23f8273023a 0x137c30b818d09b1 0x158460085bf02be) (w 0x18542a181ff0a92 0x6140fe852d105e 0x20942be85e7105a 0x20ac2da84590f3e))) (q (q (w 0x117434f86270d2e 0x194c32385a7000a 0x121e3d88655125a 0x135c0e8838513dd) (w 0x55428a851b093e 0x121c2f488d911ee 0x1441484590f62 0xa5a1c2c82b0b6a)) (q (w 0x11642968523135e 0x24b432986470b4e 0x4d428144878caa 0x7f414b821702fa) (w 0x2ff426c44c38a86 0x16fc24c84df027a 0x8e426185490b22 0x16d42be85e70c2a)))) (q (q (q (w 0x57c30b44cd8b4e 0x5f40bf84f914ea 0x150c0fe8211052e 0x11643cf88250a92) (w 0x23640ce85a71056 0x20bc26688310bd2 0x191c4968385090e 0x116432986550c52)) (q (w 0x1a5c41585b51052 0x1f5c2d3800508ba 0x121e32481bc870b 0x99412085f902fe) (w 0x1d84240823f04c2 0x45c3a187b10f06 0x9cc08e8047021a 0x169c15b842b070a))) (q (q (w 0x1a7c3cf88250fae 0x1c82139c00508ba 0x47c08b87830d8e 0x9ce1398385821a) (w 0x11fc215c3850fad 0x179c160882c88ff 0x7f446e87c0899b 0x5440c28a4f0932)) (q (w 0x63437686170c02 0x141c26c858b02fa 0x16d4414845909be 0x117434f86271056) (w 0x20b43d885a7000a 0x7fc3e0418d843a 0x128430088f7030a 0x63447789910dfe)))))))) (q (q (q (q (q (q (q (w 0x7940f38a7504de 0x1e7c412882d1572 0x20ac2da882908b2 0x20c415b85a70c4e) (w 0x1a7c139847f099a 0x261c3d8800508ba 0x1bd40ce41858f62 0x76c0eb8a7501a6)) (q (w 0xadc2668831030a 0x11643cf88250b4e 0x61621582731056 0x1d820c6c1551111) (w 0x1d0c0ebc7830902 0x79e2b9842c83cb 0x61426681ff9062 0x168c2ca418584e6))) (q (q (w 0x304c1904273830a 0x20b416081850b46 0x45c0eb447f8fae 0x75e4768269021a) (w 0x117c3308b330469 0x1e7c412854b0aae 0x2282240c831000a 0x17e2266c20711fe)) (q (w 0x117c302869f043a 0x1ec40ed84cd105e 0x7f45f580ab008e 0x69430c82d90c02) (w 0x1e7c41285bf098e 0x168c2da800508b2 0x75c24080d3030a 0x179c418811d0e86)))) (q (q (q (w 0x9cc3eb82b708fe 0x6142d180d30dea 0x5545e641d7870a 0x632139c18d11ee) (w 0x20a422c88f70a36 0x1c0a6447f800a 0x15ea0a6c1bd037e 0x14b4121806f0bee)) (q (w 0x6f414b8beb000e 0xc84314864711c6 0x143cf88030afa 0x78415b81d70b46) (w 0x11f2037c1850302 0x15bc105825f0b02 0x1bc41888d90ae6 0x11c3d881e10302))) (q (q (w 0x1e7c40187d7056e 0x13840eb85a3000a 0x1be1c28185105a 0xb8c2fc86ff0cdd) (w 0x82c12f858104e2 0x15bc2b985a31816 0x1702105c181056e 0x191c3c186f3085e)) (q (w 0x18140fe8297021a 0x77c10e85570e42 0xadc0c0820b1666 0x11643cf88251006) (w 0x198434f81850b46 0x11fc3d8800508be 0x2364418856f105e 0x16d403781d70bce))))) (q (q (q (q (w 0x23642b7882f0b6e 0x75c03785e71062 0x9ca037c4590b6a 0x1794002882908b2) (w 0x2b244d941858bc6 0xc2c0de817d09ba 0x116424c8497027a 0x179441680051052)) (q (w 0x5340bf85f883af 0x504137826904e2 0x16cc41181d70942 0x209440186291122) (w 0x178c41880d30f3e 0x11c3d881e10fae 0x1bc41985e5105a 0x117434f861f1056))) (q (q (w 0x9a40f24141800a 0x53608e810d022e 0x20c40a0865305e6 0x11c3d881e10bc6) (w 0x1bc41985e5105a 0x75e31885128283 0x18b431488850d7a 0x131409e8293037a)) (q (w 0x57c13884ad16be 0x50415982b10bf2 0x1e7c412845d0d3e 0x20c4002882908b2) (w 0x1ec40f087d70bc6 0x20cc2f2882d008e 0x5c031414180de 0xe8440987210712)))) (q (q (q (w 0x5ec289838f072e 0x12645af84a102ea 0x6f4018813d02bf 0x186435e863311c6) (w 0x5042d881811122 0x1f5c02387b103c2 0x34c002882908b2 0x20cc2f185e5105a)) (q (w 0x20c40f3838500de 0x1fb403788330bc6 0xb740c287b080df 0x50603787ed172e) (w 0x6164fd82a104ad 0xe3c1cb8a2b1025 0x30443d841e58a22 0x1f5c22c882b0c76))) (q (q (w 0x14140a0806f05c2 0x13406381888417 0x5542cd82551786 0x301452187b111ee) (w 0x209c3f68b9705ba 0x1f5c002882908b2 0x23fa137c06f05c2 0x1f5c0d58083030a)) (q (w 0x2b9a0c2c23905c2 0x4444098761017a 0x1bec4bb8511072e 0x46c390842f0b7a) (w 0x1ec417581850e86 0x11645cb82730d6e 0x1f5c2ec80051052 0x9bc418806f05c2)))))) (q (q (q (q (q (w 0x504419820b09c2 0x142c2c442718a0a 0x1be4348888508ae 0x159c21785bd0dfa) (w 0xbac0f181850e42 0x2e5c13986b70f62 0x141410584e104e2 0x1764002882908b2)) (q (w 0xb843eb85df0bba 0x20c40a0883300de 0x12f44f7414184de 0x23dc0aa851b0a32) (w 0x2e5c16e8c050f62 0x9bc0a0882d0fda 0x1164002882900de 0x1be0ca8ba4800b))) (q (q (w 0x2d3a0a0c0470fd9 0xe7c3f641858042 0x9be2d3842a8417 0x2ac5648ae71025) (w 0x81c16c829902fa 0xc2c2a484c3105e 0x172441489ab033a 0x4343eb87210f06)) (q (w 0x1bcc3008385023e 0x16d428288910c32 0x9c613780d30f82 0x4bc09e8bfd0a05) (w 0x1f5a139cacd0932 0x9cc2c883850986 0x1ec428286290c8e 0x20a4603826f0b6a)))) (q (q (q (w 0x9ce3e082710af2 0x2ec149c02701b5 0x150c10b822b045a 0x1e0c3b0819d0a92) (w 0x47c08681170e42 0x301c13986f3070a 0x6763e0826f04e2 0x20ac0ce82af0589)) (q (w 0x1fb4282820b0bd2 0x10aa0cec5b50282 0x10aa105c00508d6 0x82c4bf82718642) (w 0x5043d887ed033a 0xc40af8828833b 0x6f40df813d028e 0x178c28284d902fa))) (q (q (w 0x137c0f2415f8c52 0xbcc32c897702be 0x1fb41cf87c11252 0x20cc0a087b10bc6) (w 0x2a9c184415f833a 0x4f40a383c11052 0x208c41786510a82 0x16b414784fb0b8a)) (q (w 0x209c3eb8a590b66 0xe142f188310f62 0x22440af839f0f82 0x34c0a087ed0c7a) (w 0x19a0afc19d1066 0x204c0b4816d0092 0xe3c1cb8499159a 0x143c28888290942))))) (q (q (q (q (w 0x178c41887b1181e 0x434390878314d6 0x57c35e839f023e 0x67441981410fda) (w 0x20c43f6882b03ce 0x57e0ce88330bc6 0x1c841a183c10611 0x15241d088130a82)) (q (w 0xc2c2c5851310e2 0x1264553849f0942 0x6f40df813d0062 0x20bc41384c90996) (w 0x7962d788230b52 0x204c18b89e1057d 0x12841c78397092e 0x209c0f285fd0a22))) (q (q (w 0x178c46c88310f62 0x16a441785af1046 0x19644bb8657110a 0x7962d887d70256) (w 0x20a425181470915 0x236444881e50417 0x21ec1cf87c11252 0x1fb4002862912aa)) (q (w 0x20c406981410f62 0x57c0ce88330bc6 0x9ce0188b1883cb 0x1864319828f91c6) (w 0x1f5c3c187610b62 0x15cc095810d022e 0x794329842d04d2 0x178c069883102be)))) (q (q (q (w 0x5043d8819d1066 0x5043d8412b8fda 0x57e231820a8283 0x1fb4419826f1825) (w 0x20bc2d6842a833b 0x22441cf87c102be 0x6742f180d31062 0x4ac3f680050282)) (q (w 0x20a20a0c82b10f6 0x10b42bc8c0708c6 0x1fb40a0882b02bf 0x16c421541418256) (w 0x5043f680d31122 0x142358234833b 0x20cc2f181fe83cb 0x6741c287d703ca))) (q (q (w 0x5063f6897f0282 0x17d401881450381 0x2ac038812d01ea 0xb64449853702fe) (w 0x186431982b7040e 0x4b62d38a1f0d96 0x20a40a382730381 0x18cc096882f08c6)) (q (w 0x1d8413082650c32 0x45c21687b10f06 0x23b40698047021a 0x1e7c41288030b4e) (w 0x194c09587ed000a 0x1fb2096c8330282 0x4b40bfc7d7070a 0x181c2f8412d9056))))))) (q (q (q (q (q (q (w 0x2c036813f0102 0x14c429b82270566 0x81c1798be11692 0x47421687b104d2) (w 0x1e7c4128047021a 0x190c36585ad000a 0x194c2d68619143e 0x144c2c28630800b)) (q (w 0x20bc23188290946 0x1af409587ed000a 0x20c406981410dc2 0x10ac415812d0bc6) (w 0x1fb4415815f0fda 0xa3c3b040058256 0x43408b87b10f06 0x16c430c8633008e))) (q (q (w 0x34c3f680050fae 0x20ca023c7ed070a 0x11c0ff85e304e2 0xb043f68141000a) (w 0x6640e740058fda 0x1b60218926808f 0xe32040c051039d 0x168c36f412b86a6)) (q (w 0x506002899c825b 0x34c2d3814d0db9 0x20c43f685e51066 0x5fc002882d0bce) (w 0x1e0c5908760829b 0x1c843f6810d022e 0x5340a087b103be 0x11458241418fda)))) (q (q (q (w 0x20c40f38140829b 0x1441685e70fda 0x14170842a800b 0x5445df40058fda) (w 0x57e58786188283 0xf120bfc0ab128d 0x29820cec5470e12 0x7220efc92d0d06)) (q (w 0x1fc2f541e5827a 0x7fe2138b1483cf 0xa5a105c031039d 0x191c17081bd0486) (w 0x90424342358c52 0x8d432988ed047e 0x8d615b85a705c2 0x3ae0e180eb0495))) (q (q (w 0x4fc2f880b30bd5 0x293c07582bd028a 0x190c3198a27052e 0xb842d386190c02) (w 0x3ae03e81e68167 0x274a0a2c3f708ad 0xbca0f3c2e10302 0x2d40ef423f8ca6)) (q (w 0x112a121c5a7084a 0x98626e89b1003e 0xb8405a891f0485 0xcfc22742438b4e) (w 0xbf433f83fa84cb 0x48c0ed81bc84df 0x6c426d412391ce 0xeb41d741db8352))))) (q (q (q (q (w 0x9ce016806484e3 0x952147c1791481 0x1222158c22b0462 0xcfc4e742b3861a) (w 0x1cc16a42bf8b66 0x168c2d2883a8583 0xb8e2d0883e858b 0xbae43484251081)) (q (w 0x77a17ec1951569 0x1444e641df8b4a 0x10942d285c0862f 0xb8e2d282e28643) (w 0xe162d185a110b5 0x2e1438f83970e55 0x210c2d58866873f 0x109453442e385c6))) (q (q (w 0x99c136873c875f 0x1cf416e873684cf 0x16ac2d7885a84db 0x15e40a389248783) (w 0x10ae0f08a2e87f7 0x202a216c61d0f29 0x10be17c88051416 0x210a22ec1fd1125)) (q (w 0x15cc3b8446b8b4e 0xd7435c447d8eae 0x9ca1aec5bd0b82 0x16a441f427383ea) (w 0x3821e0c3c11076 0x2f0c5f3447f805a 0xeac13944818276 0x11fe169847e890f)))) (q (q (q (w 0xb0607082c101b9 0x372256c02106e1 0x130e21984bd80ea 0x11aa050c0730141) (w 0x9f456d446b8b66 0x9e41088b6e84fb 0x13260138060898b 0x382265c16b0931)) (q (w 0x81c44944ad895a 0x45c3b144cd8aee 0xc30480b889df 0x7f403d865c8173) (w 0x140e2d4879089f3 0x141e08b811f0e21 0x231a284c459091d 0x512285c5790aee))) (q (q (w 0x299c2074145872a 0x263432845158822 0x210c2d7885e8a33 0x138440e42c5858a) (w 0x15e43e0451b9036 0x15c43c545239052 0x2ec07745298f26 0x5660b681588a5b)) (q (w 0x2e022a3c16d014d 0x182c13b4553859a 0x1566080875a84ef 0xab22b3c1811491) (w 0x1ac4227457b819a 0x16b43e845818302 0x164648885bc8b0b 0x1de22cac1a90275)))))) (q (q (q (q (q (w 0x16de3c8859b8aee 0x16fe2bb85750f89 0x216a2e2c1471625 0x17265f887e30b62) (w 0x217a205c40b0a6d 0x15cc3e145df8b52 0x16c43bd45eb9082 0x42c38845f58f1a)) (q (w 0x55c5af45fd8202 0x181e5d1878e82af 0x18263c685a30f29 0x1dea2fec5fd1385) (w 0x2d42305c7d5007a 0x16b426646158302 0x11ae235890c899b 0x1e12285c50b0ef1))) (q (q (w 0x219a30bc77b0b66 0x1f8a30ec5ad0b4e 0x187630e87e70b42 0x17c1b0800f0761) (w 0x1694391461f80ca 0x4f424e46318e62 0x1d2c08e87f8893b 0x16ac2d987e28c7f)) (q (w 0x434083873c8c8f 0x1f642d6883e8c93 0x4345d946478c8e 0x1d142d9873a8cab) (w 0x1f242b988608cb3 0x1ce42bc87468cbf 0x1d142d5874c8ccb 0x140e281878c8cdf)))) (q (q (q (w 0x4ea33fc5af176d 0x42c5da46938e4a 0x1c4c083870e8d33 0x2f415546998d32) (w 0x208428d85c28d3b 0x3841ee80768a37 0x177c433407781b6 0xd8c0124385870a)) (q (w 0x14fc57f83ee87bb 0x11ec362831b1696 0x1f742b887e48bbf 0x15bc2b888528d63) (w 0x1ae62ba88648d6f 0x2afa20cc0c30831 0x2bfc453856515e2 0x11ec18d8b4b15d2))) (q (q (w 0x1adc35c88548acb 0x1ae623a84968d6f 0x1372362c31b07dd 0x22444c746c78336) (w 0x22ba36ec4a30dab 0x23243ec46df8636 0x22442dc87768dc7 0x15c4251889f0e02)) (q (w 0x21c00245b9872e 0xe840f185128dcb 0xd5455146e98946 0x5400f80da8dd7) (w 0xe861d089d88ddb 0x22a237ac4e10ded 0x5d424c46f9842a 0x15c4422470982a6))))) (q (q (q (q (w 0x1c864ea883c8e23 0x12392c0bb01e5 0x22439247378112 0x1d0e02089f08e73) (w 0x140427f83690369 0x13fe0208a24836b 0xf0c064896f1405 0x1c560db87148e8b)) (q (w 0xa62036c1eb00d9 0xb8414d429985c2 0xa76170829c8537 0x238a14bc2e1052d) (w 0x11341bc474785c2 0x7fe22381fe86f3 0x12ba3abc20f15d9 0x49456a446d88da))) (q (q (w 0x13c623784f0895f 0x79a3b0c2e11611 0xb9c1fd41e78b62 0x159e2d7856687f7) (w 0x289a2c0c5b30b01 0xb843da477785c2 0x49e09382048f07 0x2dda0afc2e102bd)) (q (w 0x16ac28a42058262 0x90e22382428a2b 0x5123cfc4630a81 0x113433f41458892) (w 0x159e17085668893 0x18521d7c447075d 0x113428a44478b62 0x14561cc837a889b)))) (q (q (q (w 0x4ea30ac01d16ad 0x16cc39141ad835a 0x7f414c467f8e32 0x1f060a789408f6b) (w 0x123a3e2c04d11e9 0xe3c18589d90d42 0xc42350c389071a 0x10845ea43118cd6)) (q (w 0x271c0b785648cd7 0x2a84184416f95d2 0x1e2c4a7889e8acb 0x159a3ebc78f0f26) (w 0x10c023456783fa 0x1f8e3248bb0808f 0x47407a80410e35 0x9b44b080c70236))) (w 0x209608d871a9047 0x1f8a413c2cb0549 0x47439d48299622 0x73b8fa2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652358),(2,214),(31,193138595101796551330933891078),(35,129204428857489),(54,11745468561),(55,102816284008621),(59,6936786505969716887692),(60,121508115734677),(64,113811266068650),(80,6789217056979600720008),(86,981870484633411611),(89,1393957204802607286540847644049235681617395743),(92,163425615864568328805763137542),(105,95),(117,14351864157160289329175),(119,87421510402193),(138,10470162496),(145,225993643518444017146163707373511088709166775149084690),(147,247607957310063223078939590662),(148,133605830336563),(149,129206509420686),(150,309520677302469797786337919024),(160,1121523315976298665),(161,13208413748962376736809),(162,1585333595462557769),(166,120410483581073),(171,74962256293718160368320680),(172,126455515504777),(175,36876591353218939564146714),(183,74962330121229603585056975),(185,72543223806133316550246540),(191,932341340804661275),(193,1342104577880981547),(194,76171182131347189461901482),(195,1342130966965354539),(196,842269349196808334),(198,127005875372207),(206,1094498968896454834),(213,12416393279),(214,1067478468093370536),(218,9298240007368015487118),(226,12483674175),(227,100067437764751),(230,14020088508102268821564),(235,931042135182654065331342344240),(237,129206173704365),(239,8458366497383650343857979038072858),(242,792729753094307879),(243,35667259705234688779370543),(255,1558295504352665629),(258,623996742166819330510323900585),(261,96768768688143),(262,11289920815357093109778),(268,76473487157030168680571050),(282,309520977762821076142776508458),(287,15200409884801337065520),(289,1032536902406527517464153514015),(304,8670996659618042208458),(306,104576031414278396255363103),(307,136349642858551),(310,95667712679960),(311,297135835857880420980431011864),(312,1085492868750647441),(313,8892267487368790024334),(314,2028399433919380983149711151349784),(315,2434136759790973803798492227059736),(318,7969817691493336531089),(321,1121498024188821655),(324,136351858401432),(327,1040455771153162409),(329,846763051944411281),(331,11585104750433446281258),(332,11585104750433446281242),(333,11585104750433446215706),(334,11585104749883086422042),(344,103916131229862),(345,108203214755541699263062089),(346,8855139778499468304443),(351,109411771653779054783848495),(352,623988277582873964031627174028),(354,138554170359931),(363,1135011021960126620),(364,37783285717932660224311338),(368,516155),(369,138554707230843),(370,12282224793),(373,1135043460169924701),(382,103366643802269),(392,1837511533753065478),(393,827042477460491789297842208840),(395,113811198918825),(398,1094501713648107550),(400,1711436585662898236),(416,2150183029571791866376423528005666),(417,986402131606118542),(418,1080992019110232231),(420,1085496717980950733),(430,4237311749177358838688117838567301463753162818),(431,4103505916690493054526937070523963172245274690),(444,12322906976431257542726),(448,8412701705241055846598),(449,1121523865061097589),(450,138554707361915),(457,13577366650333038239821),(462,1657393389933232205),(463,131955220938833),(464,13577366650333239312401),(465,1085492868750647503),(467,1085485721589465289),(471,4612217506961199448124),(477,34458075586179676921987090),(480,133056612221051),(492,1094503917571219669),(494,8154384211972057055372),(495,1058466322915647630),(496,73752592536779443454320793),(509,36876037950893978760372238),(512,1121521666105204940),(517,7504793646388258560818868507787291),(523,968388282986971311),(524,990912328639266973),(533,13577312604387052888111),(534,1135026963468754974),(535,70730203759347282951561278),(538,9298240006267967209515),(545,138553297944732),(546,133605831188693),(547,264937908971150434294726705166),(548,12765628834750780792858),(549,8412701699742960402574),(550,57491443542417847953778846112267059206),(551,12765561280205473407007),(558,54103931964785077801934874),(559,194621209362531),(560,194621209395299),(562,15705358563),(563,16242229475),(564,16242262243),(565,138553096355963),(566,297137347494716228791800496162),(574,1116992773615968284),(575,9335043388333347782801),(576,76472970648196654032027802),(579,8892262983769162653838),(590,127558852591655),(596,2454431560583041301546289728946210),(598,71334740861516988563038348),(599,30225285546890752019488808),(600,68308736531263476317208622),(603,1135009371282956318),(605,616567892894588971334980010152),(606,8117526745474831425676),(607,1117024664621220008),(609,8080633257327412322444),(610,1094492919233421465),(612,936835043887792264),(613,1044962122311082153),(614,4243174508307478405146),(616,9298276039463033012434),(631,119857237147713),(632,277331515939597768003812868140),(633,2515288693821595292415957181939756),(636,443228175515393621087599657015),(638,34760565381074805980643366),(639,118209782210705),(640,1135039063399415980),(641,1089999763288317982),(643,10470162497),(644,13208891138769550884902),(645,1058445978594369566),(650,12322848423038628798478),(652,767579650770084912868771586086),(653,7707939643711617773671350822092860),(657,126458199982199),(658,2535600817311252396802238707204114),(660,1117019162029252638),(661,940872213290275484610427584563),(662,87421711728785),(663,916113412504594915006008279122),(675,7969822195093903450262),(681,9334903784443024310336),(684,10469507103),(685,7627107075843421453935468731891796),(686,1139547611231699122),(689,1139544311555875029),(690,69823878770938177635631308),(691,94907281256061970101428255),(692,1117027414004367540),(693,1135041812513841332),(694,1135043461982617780),(701,120409074057386),(703,2535603294400441313178694900719696),(704,264948790484262715057731133471),(706,102262836715584),(712,12802603404185844940892),(714,1026919682966642856),(715,75264598406563314047271062),(717,819742001586921502),(718,131957033476281),(731,1089971175985963038),(732,2535603294400219907206117262483518),(735,126456051982451),(738,886400735683243987683269599279),(740,133056611958907),(744,76473524203656097062863002),(747,8523413693780991590574),(749,1094498968359354550),(751,614091710584567810178229362838),(752,1909593320134000702),(757,1117012566570098778),(758,1035945575932575886),(759,1769950939722170374),(760,14315123789751604543522),(761,2312442300355490579888528234397714),(762,1053944577990287390),(763,1842008533760098310),(764,15089887040847405711394),(765,3449143),(766,10604478608),(767,3514655),(768,3547451),(769,309517654286876930768894509116),(770,9298276039463032750258),(771,8855148803289835233310),(772,1135035759562022942),(773,7600896314764337471503),(774,3547423),(775,3318049),(776,13960339627),(777,8523422700980246069390),(778,8929210537654111912079),(779,981886983952359454),(780,1945622117152964670),(781,102816753819818),(782,138554706968699),(783,594273486026863496936943632524),(784,3186987),(787,3350827),(788,3383599),(791,1364657765222170686),(792,1135026962529476624),(793,3547439),(794,11326751249810657181730),(795,14315123807345938333762),(796,1094503917571219657),(797,9298240006267967332527),(798,3383607),(799,16107372656),(801,3547447),(802,11745353885),(803,133055538217083),(804,1245215),(805,32644945066126123295170586),(806,2842939),(807,108203214751035348977377327),(808,11437526296992653131814),(810,10604445761),(812,981886983549706264),(813,3547457),(814,302093036365578558460349792278),(815,1117024661198004336),(816,3187043),(817,299617157098894249325358415920),(818,1035927980054863896),(819,15052993570294320398402),(821,66797763764725472429588540),(822,32040223946947669793529928),(823,1089990966792642584),(824,3023183),(826,1616854393935183942),(827,3481935),(828,3514703),(830,856691383371008017142481829967),(831,981886983012835344),(832,73752592532275843088703636),(833,3416411),(834,3039579),(836,3514715),(838,101716571013289),(840,3514721),(841,810742502202146832),(843,3219811),(844,10604445840),(845,4169378540207890579470),(846,846779545692659869),(848,281787365697842301269304666085021188489254),(849,302093036365713685692436430874),(850,3481959),(853,113813078007967),(854,15237560103419437989930),(855,32644945066125572801159182),(856,1117019163908300858),(858,930968692939112474409955729464),(859,136355684073591),(860,127008962789574),(861,133056746512539),(865,711635265403674654),(866,1040450275608486038),(867,129207784521915),(868,3383667),(869,3416435),(870,3449203),(872,1035943376841785408),(874,302093943945576157047574478904),(875,297140974714950986839901093940),(877,2842959),(878,2474753588802491960462753829208120),(879,69823878775441777262977166),(881,981886983817895994),(882,12282175639),(883,3449191),(884,13577348635934461386769),(885,1094503916765896861),(886,103365569912980),(887,896305464665092210984210620443),(888,96217938968721),(890,2535603293493636268002731140808766),(891,309521886412797393246775640126),(892,133603280773303),(896,36876591438804926616690750),(897,120409073901718),(898,15200680133768086650940),(899,1891578921624518718),(900,1040455771018895529),(901,1927607718643482686),(902,10671472667),(904,126459206115447),(906,131951059410991),(912,940906973449409311594649436220),(914,10671595670),(923,12282224791),(924,118209782210717),(925,12483493946),(929,14698143889),(930,1094495120403980438),(931,11142315338119512449038),(938,1425454),(939,8966135536155247419546),(944,232760536037143348928926007322),(955,36876591353218389204353050),(961,747786514375139103323181146126),(975,1099011915513651410),(986,11585361489697134043162),(987,9150422825756194070571),(992,8670811988390934077609),(994,968376736504209567),(998,9150404803113427607606),(1003,5030631862443535596142272185040926),(1009,1294488),(1041,102816015384639),(1042,9664200729),(1043,6899884019420209848474),(1044,12550791320),(1077,1094495120404390089),(1079,1504246261309063238),(1080,1504264403250921542),(1081,1612353544764842019),(1082,125359158403281),(1083,113813011112078),(1084,13208413749512468447302),(1085,3383655),(1086,131951999451201),(1087,126454441230401),(1088,136350046027841),(1089,1099011914909311159),(1090,3449209),(1092,11812593830),(1093,1026940026482163865),(1094,12215238719),(1095,13872496542763753201752),(1096,1860053724232925246),(1097,36876591353218939564212250),(1098,302093943945630200243102924856),(1099,118208171548814),(1100,1080950781651853342),(1101,129758144102575),(1103,302093943871829718097587798078),(1105,1058466323519676623),(1106,128653061865537),(1108,12617998514),(1109,1094495670428688586),(1110,1026940026280878283),(1112,1026937277166215368),(1113,1035946125889749142),(1114,309520677302469803284835729470),(1115,302093943761104212710314721328),(1116,114363102486726),(1117,128652524994625),(1118,1026937277300465809),(1119,584376615431939793531317059724),(1120,1058448728514674830),(1121,91277699689437103546294314),(1122,1094477526137757846),(1125,8412670174545569169553),(1126,12215107647),(1127,128657491705979),(1128,102266795728959),(1130,8929260061856581927062),(1133,136354878374007),(1135,1040440377856114857),(1136,8966135553749580988598),(1138,6774904225824438227951665614864398),(1140,968374535870169230),(1141,10670530575),(1142,11806479192865622130736),(1144,13577348635934796931113),(1145,118211527385238),(1146,968376736504078478),(1147,1044962122311065775),(1148,851266649557827642),(1149,118208171557017),(1150,133606502392039),(1152,113811198828698),(1153,12550660238),(1154,7933005262641651941512),(1155,1906744597028558015456429025345550),(1156,3383643),(1157,2892123),(1159,3416379),(1160,3121499),(1161,2535581007851665260734022372622370),(1162,1040449725382910154),(1163,76171182131344440615600298),(1164,113259898847297),(1166,93698576846899878155304982),(1168,1117005969500332110),(1169,100617059295385),(1173,1040432131183337622),(1174,3416445),(1175,14698537119),(1176,932341891634380959),(1177,14020088512500852293692),(1178,1116992773750186014),(1179,100615985512601),(1180,11745353882),(1181,1139539913509134509),(1182,102816283836559),(1183,121510666354899),(1186,1062978718233223343),(1188,136355683164224),(1189,136351656632384),(1190,10671538319),(1191,10603716638),(1192,14429905055),(1193,1094504467595583658),(1194,3383631),(1195,846779546229530781),(1196,13960339654),(1198,1044962120432017583),(1199,1040432130981970062),(1200,11678236735),(1201,108203325499062034197168166),(1202,1040432681274695830),(1203,8633787858466026315806),(1204,8929278060856559296542),(1206,129758144315435),(1207,16309330130),(1208,1058460825156141226),(1209,113812004274351),(1211,3481969),(1213,1135039063399211180),(1214,131955691233424),(1215,3383659),(1216,1909594969401442363),(1217,96768500048008),(1218,11476918426),(1220,14630912090),(1221,103366643761203),(1225,2028466290842674116885172300431366),(1226,1044962121573064870),(1228,120407194837134),(1229,37783101309053563100954672),(1231,10671538203),(1232,13825704014),(1233,13893157023),(1235,927810247950049339),(1236,7969822201690302128264),(1237,1040455772025569454),(1238,15772434587),(1240,15772434575),(1242,11142603614676092059695),(1243,916112505662629218849355423799),(1244,1400991),(1245,9335079442422691348680),(1246,8707628864760642625600),(1247,842273747780321437),(1248,7969930299079226622057),(1250,119856968712257),(1251,1040455773166624934),(1252,3481963),(1253,103915594293390),(1254,96218677321870),(1256,3416427),(1258,14020088508102268911676),(1259,1094495120404332698),(1260,13577366650333239574576),(1261,118210050646079),(1262,1035928531555958934),(1263,1040449725315760270),(1264,13960339611),(1266,8412710711340798935190),(1267,8412710711340798976150),(1268,103916332564659),(1269,833262149740863630),(1270,1026942225236975816),(1271,1040455773099507878),(1273,1094495120403980442),(1275,7140032168158544756798453321498703),(1276,10671571089),(1277,12617998495),(1278,1094477526070542490),(1279,1058466322915647686),(1280,8154384215269987958920),(1282,1094498968359362743),(1283,120407194837137),(1284,1040450275608510671),(1285,35667259696244533498601534),(1286,4612217493216700219454),(1287,13356005721448725102666),(1288,104576695564619044209549341),(1289,1558314196654440474),(1290,1657386792527921231),(1291,7453250304037310570638),(1292,1094503914618151066),(1293,119861331779735),(1294,126455716888743),(1295,1873564523115036734),(1296,1040432130579177622),(1297,103366643761311),(1298,118209782210702),(1300,130870573684138420438614038),(1301,129207784571087),(1302,8486475169637500305608),(1303,1657386792527716400),(1306,1585386372155015248),(1307,8486475169637231820950),(1308,12550660246),(1309,13208413754460270772294),(1310,824256049930616982),(1311,11476918422),(1313,1121523315976364201),(1314,1121529913046130869),(1315,129758144053323),(1318,13208891138769618264134),(1320,74961333870937287085834423),(1321,896342341883292443312474710090),(1322,936845488912662559),(1323,2515288693821595292415957181939761),(1324,15839617250),(1325,6774859662702258768415708425093199),(1326,1562816148826472510),(1329,972895729294188627),(1330,1294480),(1334,2535581007247571375893920432644156),(1336,9298240006267967611082),(1337,9335146994218279608473),(1339,113812742299790),(1340,10671472663),(1341,13577366650333239771215),(1342,856718282523955312747640217679),(1343,1932095923363184720),(1344,972895731106177177),(1345,1139536064882999453),(1346,104579868472155366803333194),(1347,2535600817311215543840439949131810),(1348,15790957925878515589182),(1349,931042135182654066981213962281),(1350,118761684885575),(1351,68625776815221763999069926096676446282),(1352,8929206035155875692742),(1353,8966203116541158547657),(1354,9187573052624927908041),(1355,8412683683694915084441),(1356,1094504467595583690),(1357,972895730301067417),(1358,1044962121573015718),(1359,118207567044679),(1363,127008761258150),(1364,623996742240588306150480822446),(1365,986391685037965469),(1366,1135043461982617789),(1367,8929066404873313271962),(1368,1089973926376063130),(1369,1139544311555645621),(1370,103366643761309),(1371,129205234262173),(1372,96718677800186443045756969),(1373,284378989985809742634159955213967892797199856072884258),(1375,8929264583050610270409),(1377,1094477526137757862),(1378,1026942225773822109),(1379,262473513392659557448776220706),(1381,120407194837142),(1382,8560329705972183711912),(1383,1089973376687325334),(1384,1121523315238314134),(1385,126035018231867612016033842),(1387,302093037177474011576182390846),(1388,127006881423459),(1390,130306826453197),(1391,302093036365578554061766344742),(1392,1121529911972421813),(1393,120960977551517),(1396,1044962122311327951),(1397,1040449725382910150),(1399,8412701696994047139994),(1401,995415378108162204),(1402,1026942225639629000),(1403,4237311749177439973278897065300328415385681986),(1404,129206576603278),(1405,1121529913046393045),(1406,133055538471123),(1407,74962256293719262833090758),(1408,12214255633),(1409,1067478470241165512),(1411,13577348635934461657136),(1413,8966104026902922125513),(1414,1504264403250921486),(1416,12550791327),(1417,108203214805083494590242854),(1418,104575551798932480008347677),(1419,614091710584585833374241325254),(1420,10671595662),(1421,8892389100502855794830),(1422,129758144315567),(1423,103366643802266),(1424,10671595665),(1425,12214345782),(1426,1490998),(1427,100066161860662),(1428,12215091254),(1429,1058448728716075162),(1430,132505044336785),(1431,1094503917571096746),(1432,129205167079578),(1434,12214255647),(1435,1139531114798727325),(1436,1085463728873414798),(1437,1085463729074946190),(1438,113813011087535),(1439,8670996655768945770638),(1440,1035927981598785678),(1441,1044962122311000233),(1442,1121529913046163637),(1443,1040428282691272873),(1445,125908511481958),(1447,76171182131347188388020378),(1449,1040450275608436886),(1450,1139531115805253786),(1451,8929210537655118815386),(1452,133055739773139),(1453,11812593819),(1454,129207784546474),(1455,9150666051479267508390),(1456,1058472370632253582),(1457,10469507097),(1458,13825720398),(1459,13577312602188029493265),(1460,856691383371008016592122011674),(1462,109412288162616967747461162),(1463,968375087236792473),(1464,9298253512116429856951),(1465,927828388952268815),(1466,986391134678106271),(1469,73450729886136926427553966),(1470,6899915550115629490349),(1472,98967590600768),(1473,810742502202261534),(1475,12550848575),(1476,1094503917571063974),(1477,986391685037899935),(1478,1094503917638443174),(1480,127006881923171),(1481,1139513522210095274),(1482,102816082550941),(1484,1058470170803527855),(1485,119858981978175),(1486,1139513522008596634),(1487,8633787863964255625246),(1488,7969961829223346978968),(1491,129207382007965),(1492,124806650757288),(1493,13577348635934797389872),(1495,8892141388778314014750),(1496,10604445726),(1500,990912328639144093),(1501,599232500292505206097327014088),(1502,8523233530552564129959),(1505,8412557571359201657000),(1506,113643491687329515422146616),(1507,1099011914909573335),(1508,990912328102273181),(1509,68915671624569631903293594),(1511,1094478076094898346),(1512,1080950777423978526),(1513,1040432681274720431),(1514,37783396492988639789695036),(1515,833259400894595135),(1516,711654507393826841),(1517,40378910950396946238214569407233359898),(1518,4929066278124627217336800972865562),(1519,1040418382992457758),(1521,8375664084311025746090),(1522,1121521114201645228),(1524,133605361377451),(1526,8892357580805304287377),(1527,104878816388611050562011186),(1528,128655343706227),(1529,118761685925911),(1530,711654509138894875),(1531,12987052815129657344025),(1537,623987674079266906143974391953),(1538,10603733055),(1539,133055269232695),(1540,113261912113215),(1542,846763051944345693),(1545,227057339383870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11943abc7570c09 0x2582415c2151432 0x2f449b42e585ca 0x45c086876d0f1e) (w 0x20c6060875a905b 0x20ce3be81011056 0x4343a980c11055 0x1fe2415c833022e)) (q (w 0x2c843c5483390fa 0x19241fc7690e4e 0x22dc41f4845804e 0x115408b811f021a) (w 0x10944ea483f83c2 0x9b608e826c90a7 0x1202172c2e51045 0xbf2166c2ab059a))) (q (q (w 0x4044a74823859e 0x208c3ad88291246 0x216e491882890ab 0xb9442a82df129e) (w 0x248c39d42e58bd2 0x7143e882df129e 0x1fba16fc2e105ca 0xb3c4fd42e58b5e)) (q (w 0x4443f1875b10ab 0x63c24048618e7a 0x21dc3f542cd859a 0x108454185a90e02) (w 0x8c00d80e10fee 0x8543fd8027156e 0x1d6c16782ab0552 0x24dc3be8a650202)))) (q (q (q (w 0x40441844818fe6 0xb32418c0c70efa 0xfcc3f6808704fa 0x20c449b848114ca) (w 0x1fcc3fa857110c2 0x1cca240c2df0bd2 0x45c08e87e310aa 0x1e02418c4810bd2)) (q (w 0x16a443b883f0e02 0x3843c884211506 0x5400d82150f1a 0xaac15480230336) (w 0x1d4c2948789059e 0x17a416f8755126e 0x120408681171062 0x31c06087529063))) (q (q (w 0x120408b810d1062 0x1fe4416863e8903 0x11457c44818902 0x20c6541847e905b) (w 0x21860308173001e 0xe9454184bd0611 0x9c02288610752 0xd7e211835e90c3)) (q (w 0xd7c03d8a3507dd 0xc2c3f6830d067e 0x3b41cb837d161a 0x1d6c4308b730fd6) (w 0x1f8c3be8101016a 0x19e4374871b13f2 0x1c2c34786bd0bfe 0x1fbc2b885b31122))))) (q (q (q (q (w 0x1fcc3f887f50fa2 0xd7e3aa85b50fd2 0x219649b89f90e1d 0x1e041cb88b70f15) (w 0x1d4c3c4861710c2 0x47443287e314ca 0x78408b811f021a 0x1cf21afc75506be)) (q (w 0x24dc4fc8825904a 0x7542d888b690cf 0xd5430f83970fee 0x218420e87eb003a) (w 0x4043ad8439004e 0x219c3f18a650efa 0xd7c3f987f50fa2 0xe5c2fa88b68c3f))) (q (q (w 0x218420e878106aa 0x1e2c3c487530872 0x47443287e314ca 0x78408b811f021a) (w 0x1d542f4835f0c3e 0x1cf21afc48105be 0x3dc3ad80830222 0x174a30fc0190176)) (q (w 0x5cc0d7800f1506 0xe3c26f806500c2 0x224435e88b71756 0x76413a48618ae2) (w 0x8942a4886103ba 0x1fcc11c86d5113e 0x23c25187990fe2 0x224435e86e90e36)))) (q (q (q (w 0x8963fa87550ae2 0x11440028a63081d 0x1c2c344822507e6 0x4043ad87f50ae2) (w 0x1d6c06187ef0b66 0x187c3f1877d0202 0x1f4405580130032 0x9d62ac877c844b)) (q (w 0x18e50e815900c5 0x156605d80830e65 0x1564372c6e50fc5 0x1f5c2a4886090cb) (w 0x2994067878b0f12 0x78443280f70fc6 0x47408681170eaa 0x17a416f8481044a))) (q (q (w 0x1f5e1af80190026 0x1d4a41fc83f0ea9 0x1f5c07b88618186 0x43408b801910ca) (w 0xd7c112883f023a 0x1f5e16f84810bd2 0x20fe00c855901ed 0x20fe41f88610c2d)) (q (w 0x45c086811d0fae 0xb7c2f4835f044a 0x2c843c742258902 0x47c086876d0e56) (w 0x89611287f9022e 0x10740cc85cb09b5 0x1fbc3fb835f86aa 0x12063e885b30b62)))))) (q (q (q (q (q (w 0x1fea1afc35f0be9 0x1fba3ebc7f70b52 0x1d4a430c7d10b66 0x9d613a8117021a) (w 0x1d4e41489231046 0x8b44fc829304e9 0x1b72149c21b0456 0x4f412f848d153e)) (q (w 0x128c1498acf04ae 0x21962b887070dce 0x21a63f988311701 0x4343c488311705) (w 0xc2c1f7840310d2 0x299409e814f091a 0x20c63f1808704ea 0x115428981d51111))) (q (q (w 0x20c412d825f0dba 0x140438865098a 0x224438386bd0dce 0x1f8c3a985710946) (w 0x1fd2418c93914ca 0x24e4418886590fe 0x20c611282df0bd2 0x248c434c0c104e9)) (q (w 0x47439948299052 0x248c30f80bb022e 0x1fbc5b487ea90db 0x224c3bd487f8fee) (w 0xed443f810d05da 0x11641f8838d09ba 0x4f4246848b0616 0x97c5b7825b03fa)))) (q (q (q (w 0x1232443c7e3010e 0x144c18581d503ca 0x1b741f9845507de 0x1b9c0028087110e) (w 0x1c2c38386bd0d12 0x1f8c2b884a31122 0x21b413a80c310ca 0x8400c801f1052)) (q (w 0x89416f88310156 0xb7e436893883cb 0x1204086835f0c2d 0x434430435f8ea6) (w 0x20a4061883f08ab 0x9d4047835f01a2 0x17a40f282df0fc6 0x3c03041e5844a))) (q (q (w 0x434491878e85bf 0x8940f287f90c7e 0x38e11680e283cb 0x1e4a112c6db06f1) (w 0x4343b8872f1642 0x7943fe8117023e 0xc041e78a3683cb 0x10c59c422d8792)) (q (w 0x1fec27e87f686bf 0x17943ab43cf8fea 0x854156819708ca 0x8b611688b28903) (w 0x2d5a246c5e50ffd 0x2a5a3a9c2ab0046 0xe8c1c347578616 0xb8460287d09053))))) (q (q (q (q (w 0x8400c85ec9063 0x6400f8b1a8bdb 0x20c136483f8042 0x9b64b0886701e6) (w 0x1c3e08f811d0e1d 0x3cc433808313f2 0x21b60868b8090cf 0x962443ca65175e)) (q (w 0x221c4df82790526 0x1840328063001a 0xeac3088045090e 0x9d4532822d004e) (w 0x1443387e3010e 0x4742ac406383ca 0x6430f80f7022e 0x2782243c06304b3))) (q (q (w 0x21c532822d0756 0x18c24380050fc6 0x2e74415406383ca 0x185a116c275042a) (w 0x2cb4459445588aa 0x284c207833b076a 0xeac4164487884a 0x1236243848c8ab3)) (q (w 0x1f443f7877d016a 0x48a30bca1f0d06 0xadc0c081e709d2 0xc3c28484d68247) (w 0x10344c9833b0292 0x22cc3c083b5028a 0x137c091878d0ab2 0x170c05b85570aaa)))) (q (q (q (w 0x1e5415b8487075e 0x1bcc3478521085a 0x18cc38386e71122 0x15c450f86830c32) (w 0x1dd43bf87870f0a 0x48e086877b0bca 0x8e400280870c2e 0x15c453287e303ca)) (q (w 0x8b4433845510ca 0x18c13688670eaa 0x79424687ee8293 0x140438123010e) (w 0x1f8c05581e50472 0x15c450f868314ca 0x1d54434845510ca 0x18c0a4825912c2))) (q (q (w 0x48e12c886680c7 0x2ee4157866b11f1 0x52614583c70ea6 0x100c445834b15dd) (w 0x4ec0c78bca845b 0x2774107822d04fa 0x1fec0a4820f810e 0x52601384c30fe6)) (q (w 0xb3c2108bd50f29 0xf1c3a98bb9055e 0x4343c4820f0f22 0x9c26189610292) (w 0x48c13a87e314ca 0x1404389dc8293 0x29940a482930fc6 0x13420a4c0630246))))))) (q (q (q (q (q (q (w 0x107c21c835508ca 0xf0c002420f8836 0x1f8c01384c3041e 0x48c0a4827514ca) (w 0x48c13a80c300c6 0x116c5b6406380c6 0x1fec3f787f70fd6 0x25a45b687808293)) (q (w 0x52408687850f1a 0x83e222843e8293 0x27440a485e50582 0x20c41d683ab143e) (w 0x6540328465119e 0x10c023817d0316 0x9d43f1835f004e 0x15c453281f310ca))) (q (q (w 0x794031886710ca 0x45628381148293 0x115c509835b0951 0x1a3c34185570aaa) (w 0x224450f88950daa 0x2d6a116c4250ae2 0x52412c8a6503e6 0x1fca0a4c1e500c6)) (q (w 0x2fb212cc789021a 0x260c2618065001e 0x7cc1af80270086 0x29943f1806303ca) (w 0x524091825904ea 0x52409182750186 0x5261d5814c80c7 0x53648782b70485)))) (q (q (q (w 0x2bfa121c1950559 0x31c49e426d8d72 0x1ab2149c8f5042a 0x21437842c182fa) (w 0x2144a6889686b7 0xf1e0ca8b4086bf 0x1122243c5730f8d 0x99c3dd4225844a)) (q (w 0x12361b1835684cf 0x1e32254c7211075 0x13a63c287811416 0x141e06980b5081d) (w 0x2062284c52909d1 0x1fda30bc81f0ae2 0x15e43fa461f914a 0x22451b466b8f76))) (q (q (w 0x1c7c08f87ea8d5b 0x1cf41fc86d48d73 0x34c4a582670ffa 0x1bc62bc8a0a84cf) (w 0x1fda38fc11f0ffd 0x4343f74721821a 0x89605a82248ea7 0x1ffa3c4c9c50fdd)) (q (w 0x1caa415c795021a 0x20c615b811f13aa 0x1e323a9c7530f09 0x4343bd48678e42) (w 0x1e1407f876290d3 0x1cf407d877c910f 0x41439940fb8eb6 0x112414889d4820b))))) (q (q (q (q (w 0x272434486f309a6 0xb844c0870b1122 0x1c92148c0d309c2 0x474335489d810a) (w 0x2c8435c46658cca 0x1fbc15b84a8913f 0x1bf653f86fc8953 0x34c41e84a9072e)) (q (w 0xe5c37e89d49143 0x34c15b810d0f1e 0x113c48584568dfb 0x1bf43fc877d072e) (w 0x228443380d3067e 0x121e243885c8dfb 0x99641e82650f1d 0x242419f86ef0891))) (q (q (w 0x14b438c46ef92fe 0x1f4439d811f010a 0xb8422e8bda914b 0xc0421f445d81a6) (w 0x2c8445d48a785fe 0x231e1da86f0915f 0x19cc54086831509 0xdc08d85150e7a)) (q (w 0x2274221403781a6 0x1454590870e8a2b 0x227438748c98886 0x145439e48d39642) (w 0x2c8438d45158236 0x145622188c90a2a 0x2fdc52d80850e79 0x231c42b48c981a6)))) (q (q (q (w 0x1cc2463c821145a 0x15e4274471f8e3e 0x70a46bc78b0ef2 0x34c0a385790c5e) (w 0x51427383ba8387 0x118c1b6820e89cf 0x1ed42a2420f91fa 0x1bfc1e883db0c02)) (q (w 0x137c1b685c3087e 0x18be145846b0842 0x2dc2aa84e70b85 0x11741d7892d0d22) (w 0x148450f870b09d2 0x34c3c6878705c2 0xc41398b8289cf 0x1a1c1b3867706fe))) (q (q (w 0xf44185840d087e 0xfb41f7827d076a 0x139c49a8087098a 0x1e343c98bb1067e) (w 0x2d9453282b70886 0x34c210828b08d6 0xf43aa4273821a 0x4ec185806d06fe)) (q (w 0x21c26283ef04fa 0x287c4a58a650fc6 0x112434386830cee 0x1df43fb80b5067e) (w 0x108413987f30fd6 0x179c145846b05c2 0x193414d406d81a6 0x193605a850704e7)))))) (q (q (q (q (q (w 0x69443c858711d9 0x5144c984f1061e 0x1b9c05b85550b86 0x283432d892d0d22) (w 0x1c2c383845d075e 0x1e2c2948619143e 0x1dfc3ba87810f26 0xb8415b864d0f0e)) (q (w 0x15c452e44f181a6 0x1df43fe87f50a0e 0x136c22c817d09e2 0xd641b6836309ae) (w 0x28b41da83d1087e 0x108403684c1041e 0x1414145846b05c2 0x34c2f38515114e))) (q (q (w 0x20aa036c5150ea6 0x1b603685158a2a 0x146e3f582b70a35 0x117422482b70fed) (w 0x34c1708a1f0d06 0xa4619f82908dff 0x1efa3dac7f90fee 0x21e640f857312a2)) (q (w 0x29b22b2c96f0ac9 0xed42b248d981a6 0x117437f89a691bb 0xa6409485c08dff) (w 0x1ff42b887f48253 0x1bcc09482b711c7 0x141c34589090c02 0x20c445d48e7816a)))) (q (q (q (w 0x34c1708a1f125a 0x23be540863e9063 0x23d650584e1076a 0x216442e81451575) (w 0x23e62e1846f0f4a 0x13841da88ef0f1d 0xadc2e188f91416 0x2d428d842f0f6a)) (q (w 0x1bfc32d892d0d22 0xb8430c8a1f0e16 0x10be069828b08d6 0xde243cc87916c9) (w 0x1bcc1f589550616 0xe5c46c89d5076a 0x254432f848711df 0x15fa47cc2b70842))) (q (q (w 0x1e3c3c984e1072e 0x23e437e810d0f1a 0x10bc145846b10f2 0x15fc37e48798842) (w 0x252c1cb84e112a2 0x1fac3fc87fd0fee 0x11ac210842f10f2 0x160c53d442f8516)) (q (w 0x1bcc37d889112ee 0x12a4420883b1142 0x10842178815107a 0x1b4145846b05c2) (w 0x141c274442f81a6 0x99614882648953 0x18fc148c085146d 0x1e741a0457f8f1e))))) (q (q (q (q (w 0x160e0a28a868683 0x21cc2c1479d8f46 0xbdc1a0879d0946 0x11bc51683b5081a) (w 0x34c27584ed0aae 0x1df41cb88c88683 0x15fc1a08ab90fd6 0x170c2e080ab016a)) (q (w 0x1a0c30c865b08ba 0x1a4433c8a1f125a 0xb8438386e70e16 0x16ec545434181a6) (w 0x51450a83f51226 0x1fd425183970e02 0x1e643f587e90ff2 0x1b841a082b70576))) (q (q (w 0x1c2c44886910d7a 0x1c9a1a0c0d305c2 0x1fd408f886509fe 0x11ac1a088db0ae2) (w 0xa443a743418516 0x287c0a6811d0f26 0x792276c0d305c2 0x13b446d855781a6)) (q (w 0x229c10783410ffa 0x1b4145846b0842 0x18121a0c42f0982 0x136a276c13908e6) (w 0xed4206833b1372 0xb8450f8683145a 0x88c2c5457f81a6 0x58454389130b82)))) (q (q (q (w 0x18dc33084610916 0x28540a2851307ea 0x1b9c1c983970b72 0x24b434886bd0dc2) (w 0x287c38588910e0e 0x11ac17085210842 0x20d440284c10516 0x20e425188150f42)) (q (w 0x1b441e842f041e 0x15c406983411082 0xd04420820f1072 0x23d442c4161885e) (w 0x34c50f892d0b86 0xe4e04280ee8683 0xd04270811d0e92 0x24b43da82b70b86))) (q (q (w 0xd0606982e1143e 0x20c41a082650f19 0x1a0c496851b0f6a 0x1bfc50f80ab016a) (w 0xa2c23582e10842 0x83c132c0d300da 0xadc05a845c8683 0x15fa217c7eb0f02)) (q (w 0x28b41e8843f06da 0x994145846b0842 0xaca230c341114e 0xa5c11086d7064e) (w 0x135c26d845902fa 0xadc38083af079a 0x1dfc19d833d06da 0x10fc3c5877d0f1e)))))))) (q (q (q (q (q (q (q (w 0xed41e88507081a 0xa2c23582e10842 0x10bc51680d30afa 0x1b9c13288a708c2) (w 0x287c38386010d06 0x148421083410c32 0x1b4145846b05c2 0x11b2110c0d302c2)) (q (w 0x19143aa4265864e 0x34c19f87610302 0x23ec31f42b3915e 0x22422c85da8683) (w 0xed44bf83ed141e 0xd044ea88d90de6 0x1d221a0c28b067e 0x2ac1a0811d113a))) (q (q (w 0x23bc3fb42b38566 0x227c15983418ff2 0x29ec0b382648567 0x1a3c35e89d908ae) (w 0x1fdc27086ef072e 0xaf43cc87eb0ff2 0x59e06982b70576 0x11ac2be847b0566)) (q (w 0x23bc41942658516 0x29ec1858ad888c3 0x25fc4bb8379099e 0xe5c37986fb12aa) (w 0x11b619f89d509c2 0x9945b2846110cd 0x11ec221820f02ce 0x1b4145846b0842)))) (q (q (q (w 0x1efa132c1610afa 0x1f1a230c8190af2 0x19aa245c84f0af2 0x1644224451b856e) (w 0x9cc207457f89c2 0x136c0be89850156 0xa2c23584210566 0xd8c1b683b500da)) (q (w 0x229c51683d1087e 0x146c06982650886 0x229c13282210d5a 0x133c242886484e7) (w 0x1bcc4aa897f06f2 0x21f44ea84e1072e 0xa2c2358867067e 0x12161408b6e8567))) (q (q (w 0x14fc326850b0fc6 0xd8c26d84d702fa 0xed41e8843f06da 0x58421082b3145a) (w 0x2d9445382650442 0xa2c235806d04e6 0x275448884488567 0x27b44b6864c8a17)) (q (w 0x142c4338a2d076a 0x1fe43be80b50c5e 0x99421082b30fe6 0x1b41398b65114e) (w 0x1b5a159c28b08d6 0xf3421f830d06b2 0x1bf422282250afe 0x148421084650fee))))) (q (q (q (q (w 0x1fd43f4828b08d6 0x1df405a87f9072e 0x14fc24286488a17 0x142c51689ed14e2) (w 0x1df43fa85790f76 0xacc15b82bb0fe6 0x994453827316ca 0x5842be806d0442)) (q (w 0x18042b3854282c3 0x11242c0868b08b2 0x1e3a110c0b5067e 0x15e43e44265973e) (w 0x214296427390a2 0x7a439187530f12 0x83c1cb883b1336 0x20f440a84210886))) (q (q (w 0x5843f782b700da 0x1d4c148878880db 0x1b60b088a700da 0x14520b0c0d3151d) (w 0x3fc082406d80da 0x1e4c15b84e6820b 0x267c37f42918efa 0xaee44e8b648567)) (q (w 0xa4637f80b50521 0x7f409e84470ea9 0x27c5b7825b12ca 0x2ebc03280690062) (w 0x21c262810d0f1a 0xb8415b8a651646 0x2952223c5730bd2 0x1d544b281f3013e)))) (q (q (q (w 0x42c2b6871b0442 0x1df43dd8087098a 0x17a42b984470fee 0x88644087fc813f) (w 0x11ac44e8291013e 0x110c21082bb0516 0x83c21f836f06ce 0x1b445383d7080e)) (q (w 0x27c44e8752813f 0xf5c4538443080e 0x24643f5409f80da 0x187c236863e8577) (w 0x179c15d88a102ce 0x83c04f857d080a 0xa2c235842108f6 0x10ba04fc06d07e6))) (q (q (w 0x11ac40a86170566 0x239c14841678516 0x1c9423282e10a12 0x3ba148c28b08d6) (w 0x1d4c4c481290156 0x15c450f890f125a 0x21043f78839056e 0xed450d81670522)) (q (w 0x11ac170846509a2 0x1172094c0d30516 0xadc30b8421133e 0x59e5b280850fd6) (w 0xa460428a3f09b5 0x13c2159c3d7080e 0x15540a2877d0776 0x1a4405a80b708e2)))))) (q (q (q (q (q (w 0x15c4385845d075e 0x34c170852110ca 0x1eec11d848e885f 0x113c22b8b6f06ea) (w 0x1a0c34886e703fa 0x1c2c383877704be 0x2d42b8822d143e 0x1e643f4877d0fea)) (q (w 0xb8421782b7057a 0x136c22c817d01a6 0x884260850509ae 0x1fe40a6878e845b) (w 0x21942b885b9143e 0x34c11082e1045a 0xfcc21081670566 0x101c1b1836d06b2))) (q (q (w 0xa443a9414d87ae 0x10842038129029a 0x229c221828b08d6 0xf5c21f836306da) (w 0x1e32094c09f00da 0x13fc332414d8cfa 0x59e2f3863f0e02 0xfcc17084210e1e)) (q (w 0x59c38d422d880a 0xb84116873d0236 0x11ac1f984050576 0x1b404f81290842) (w 0x4a420287e30516 0x41c3c7409f80da 0x283a094c7010e96 0xed45054167867e)))) (q (q (q (w 0x43444e8794845b 0x229c22184070ffe 0xa4604f806d07ae 0xa44202811d0ea1) (w 0x1b6036809f0ffe 0xb845058b150ed5 0x2242ed409f81a6 0x1a0c04f429187da)) (q (w 0x27e06982e1143e 0x252c159c11708f9 0x10be27787ee86eb 0x11cc09984751599) (w 0x117627f870e888f 0x187c50588db11c6 0x22ea238c4210f12 0x103c3fb80ab01de))) (q (q (w 0x3be06984211416 0x1db223ac5e500d9 0xfac058830b10e2 0x1a0c33c83b50892) (w 0xb8450f870b013e 0x187a058c0d3067e 0x27c05883b51502 0x26844a88375085e)) (q (w 0x1d7a04fc28b119e 0x27a058c81503fe 0x246204fc4750842 0x1fac5418319152e) (w 0x187a0ffc43d102e 0x21245418319152e 0x121621e84211416 0x2143e685730e9d))))) (q (q (q (q (w 0x115c438830b07de 0x584343868f0cee 0xe5c19f811d081a 0x254432f894b090e) (w 0x15941da8421090a 0xb840ff843d0876 0x2a5c3c441ff81a6 0x7fc41b8a830632)) (q (w 0x10f423a828b119e 0x1d020ffc06d013e 0x2ac35c811d0726 0x185c50f8683081e) (w 0x34c17084210fd6 0x287c34180ee890b 0x1e448240ef81a6 0x1ab4262832f126e))) (q (q (w 0x2141f780ef11b6 0x233c170848508e2 0x7fc2328291076a 0x10403040798516) (w 0xcbc482898901ae 0x2a0c54b808511e6 0x10f403c88370f12 0x9d403cc06d013e)) (q (w 0x24d4086894a813f 0xfb404385da81af 0xb8425440ef876a 0x5320ffc28b119e) (w 0x35a0a6c0d30a0e 0x2a0c18c83ef010e 0x1a0c50f82590fc6 0x10842b283b5029a)))) (q (q (q (w 0x34c21d843d05c2 0x7fc07787e281af 0x233c1708a1f0d06 0x238a077c0d30516) (w 0x11940778529021a 0x1b42108b6501ae 0x27c03c828b119e 0x23f203cc0790ea6)) (q (w 0x158c220409f8b96 0x35e47e846306da 0x150a077c2ff15e5 0x4e42398479042e) (w 0x7920a6c6ad1506 0x1e020ffc0d30bca 0x1c44426429197a2 0x12162d9850688f3))) (q (q (w 0xfd450a8a570a25 0x5141cb87010946 0x1d943ae876d0ed2 0x1a2458a80b10ee2) (w 0x2244385868f0d7a 0x10bc06982e10b66 0xed41e8844106b2 0x3bc3568a2d11b6)) (q (w 0x108413a85e5013e 0x1b403c84c10b6a 0x96447e814c8163 0xbca0a6ca8308ee) (w 0x1d5c13344a983c2 0x1ff43fc84a31476 0x296422c88d30fea 0x236c38386e70b96))))))) (q (q (q (q (q (q (w 0xc0c21e82e103fe 0x1794145814d013e 0x16cc03680790162 0xcf427941ff81a6) (w 0x2854289844f034a 0x128c35e868907ea 0x224438583970e02 0x1df43fe88e30ff2)) (q (w 0x16cc17087f10fd2 0x11c3aa426781a6 0x1af428981d503c2 0x1e3c14888910946) (w 0x99c08687930a52 0x7fc5b28a6510ca 0x16d417084210b66 0x53404f83230982))) (q (q (w 0x1e405885e50516 0x1d4a023c0d300da 0x11c03cc9891642 0x1c3c41240478162) (w 0x1b42f18046813f 0x2c60c0829c808f 0x205c4b7822d1091 0x20dc4458788829b)) (q (w 0x8b608b876c83ff 0x99e4d087010ff2 0x99c1ba892304e9 0xa461f982e10b66) (w 0x1fdc14ec1170ed5 0x1d8415a87f88607 0x24dc01880ab0d36 0x60419f808701ee)))) (q (q (q (w 0x1d54181827501a6 0x99c1ba89a10522 0x11d41f982e10842 0x11c1eb80ef080e) (w 0x79446d42918b66 0xa4406b8267056b 0xfcc17084210b66 0x34c023806d08ea)) (q (w 0x1c0415d4267885e 0x53444582918c7e 0x49426a43f587e6 0x2dc34b85ef08be) (w 0x112417a80090cd2 0x24244bf88710626 0x1a6c22b868f12aa 0x197c23d833f072e))) (q (q (w 0x16cc46d84871242 0x25740f2400981a6 0x117432a40b781a6 0xc45128b7283cb) (w 0x1fdc3fc833f0d36 0xaec05b875503ca 0xc8c19a832b0012 0xfcc2908421080e)) (q (w 0xf8c136400987ae 0x222c239896f08f2 0xb8421083f50012 0x99c21e8475008e) (w 0xa42004c5b300da 0x1c0442540b787e6 0xfcc05b888b102e 0x101c31c82b4816f))))) (q (q (q (q (w 0x11e20f2c0d307ae 0x794445847711fa 0x10842d98009016e 0x10f423a804705c2) (w 0x10f40ff806d04ce 0x26023806d04ce 0x122c2308a7d0a81 0x22023c0d308ca)) (q (w 0x282a004c06d0bc6 0x854554406d838a 0x2f6439a40b79106 0x28e207dc0fb020a) (w 0x15245294105810a 0x287c37a8a0b13a2 0x66c26d41c5867e 0x71606981c483cb))) (q (q (w 0x7fe42f88c70f9d 0x101a133c04d0049 0xa4645383d70bce 0x47c3bd835b0e31) (w 0x243e8873b021a 0x5460a88888856b 0xb2c0a882590275 0x29940f982fd058e)) (q (w 0x54622182b5172a 0x1f4408688a50ef5 0xc4e042870e856b 0x2d92191cb2101e6) (w 0xa4401b4335913e 0x1fdc38d8085067e 0x2f4590832301e6 0x110c19a82c50842)))) (q (q (q (w 0xdfc00380b8806f 0xfac03d830b0492 0x34c3ba877f07da 0x22541ac8524800f) (w 0x1c400383f31116 0x19dc1da8449028a 0x282c341868f0bf6 0x287c44887070bc2)) (q (w 0x1de449a833f04d2 0x1e543c687930f0e 0x1e06987e3021a 0x25419082af1805) (w 0xfac1f883cb0aaa 0x1c41c8830b0776 0x5141bd837f0156 0x1a3c33b83b50892))) (q (q (w 0x17845058683125a 0x2dcc19f8a1f1122 0x1fc43fe87f71296 0x29943f180070ffe) (w 0x22342238755006e 0xcd406885210842 0x54400482c5056a 0x260a003c0d30886)) (q (w 0x8140b88a6502ee 0xb2c156813b0526 0x13b437c80d5058e 0x110c15a8007042a) (w 0x110c2f380790012 0xde0608480800f 0x13a4038ca0b0e41 0xdc5b288db119a)))))) (q (q (q (q (q (w 0x2421082b5172a 0x111426883b50886 0x1b201bc00708ca 0x1b63ea87df0d62) (w 0xed447d84710575 0x2d94038850880f3 0x1a0c20780ab00f2 0x2dc46d888d143e)) (q (w 0x13441da803700da 0x111416280090842 0xde069800708ca 0x1ab410a80890b2d) (w 0x1c8437887ba80db 0x28b41da88d7021a 0x258443287e3080a 0x286c2cb407196ca))) (q (q (w 0xde2f3803680f3 0x18d205ccb950ea5 0x170410684ab034e 0x152410e858b0dee) (w 0x7f403585430c0a 0x1b842fd86510492 0x1c1c1348147125a 0xb743e18a1f1122)) (q (w 0x15c405c87b3016e 0x111429084211082 0x1f6442187a1106a 0x1ae06988390fde) (w 0x1d4c05bc0bd11f5 0x1aa05cc7d90f12 0x1c23280370bce 0x1e16284430012)))) (q (q (q (w 0xde34389c902cd 0x17a2035c17314c9 0xe5c42c4151800e 0x1af417789d882e7) (w 0x60a0bbc39712fe 0x134c22f869f0c4e 0x13841618177141e 0x1f443f0833f08da)) (q (w 0x11ec3ea87df0fce 0x340544183836e 0x29943f18205850a 0x3641658ba9041b) (w 0xa465ca8ae105fa 0xbf4121c0d50485 0x60c14882938a7e 0x99a148c4210a42))) (q (q (w 0xa7c3f18267817a 0x164c1b7854505fa 0x11cc14884050802 0x108429081830526) (w 0xb2c0a0813a8523 0x2d1421f830705fa 0x10840c18291088a 0x123416280090a42)) (q (w 0x5062218151000e 0x7841cb81771335 0x1f443f0875502ce 0x59e3ea87df0fce) (w 0x14ec2cf828500ed 0x2ea406088a9002a 0x124455a818f15c2 0x50422c816707d6))))) (q (q (q (q (w 0x108400480070886 0x30403b417782a2 0xdf419f817280ef 0x29920b9c0d306fe) (w 0x2b8403b41839402 0x11cc200836f080a 0x50422c816702ee 0x24003844302a2)) (q (w 0x30415441778842 0x11640b381770a7e 0x2400384430282 0x2c845b241778842) (w 0x1ebc0f0899b073e 0x20843f5881b103a 0xbcc1a0871e850b 0x97c0b9867b0cb6))) (q (q (w 0x14ec1f5859f0616 0x2c8415687150a7e 0x1d5407a80310036 0xa1425c888d041a) (w 0x108422c800902ce 0x2f940a9825482e7 0x59c0b98153842a 0x5ce210800908b2)) (q (w 0xcfc12082f30fed 0x22440e0837b11ca 0x1a3c32d863312aa 0x1c541cf84570d2a) (w 0x34c07a80311642 0x101415d82af0fc6 0xabc162817307e6 0x22343aa80d901aa)))) (q (q (q (w 0xb2c1638ba902a6 0x110c22c816702ee 0x5442108009000e 0x10140b041538282) (w 0xe5c4ec86bd0e76 0x1f843aa833f03c2 0x1f543ef87e70fa2 0x59e4fd8b6482c3)) (q (w 0x10840b382af0509 0x14f4265859e82cf 0x60a0b9c4b91742 0x12e424c816902da) (w 0xaac00d818f0276 0x27ec5a283070182 0x1ffa0bbc42102c2 0x1c3c31f861f11de))) (q (q (w 0x1520c1c0b71642 0xab40128173040a 0x15400d806a80ab 0xabc0c18b450276) (w 0x290c09d40558596 0x3641658b4500aa 0xc1c0b3817701aa 0x10840b0836f06ce)) (q (w 0x10145a2807680ab 0x170438f406b86de 0x4f40e0862b125a 0x1c5425c85490936) (w 0x286c590813b0a82 0x3d4079803107ce 0x1f8c3aa8b45058a 0x281203bc405111a))))))))) (q (q (q (q (q (q (q (q (w 0xb2c03b821500f2 0x15403582af01aa 0x111421f830702c2 0x10840a8814102a6) (w 0x123416284430012 0x110c00480b9000e 0x282c546837e80ab 0x2d92035c0d3067e)) (q (w 0x18fa03bc2bb016e 0x6541334079838a 0x1bcc16082aa8173 0xcfc2bf85bd0156) (w 0x1a3c4fb40d989c2 0x15040238a1b1212 0x11e1f98465058a 0x23641da808b1165))) (q (q (w 0x11c2a480d9055e 0x2334162807904e6 0x366245812880f3 0x218c3e785790e01) (w 0x101406c807910ae 0x1e646682c507e6 0xde4286848310c9 0x13841cb89770cee)) (q (w 0x282c20682730d0e 0x1c8406988cd067e 0x28b40ff83b511ae 0x123405c88cd00f2) (w 0x10fc03b836f114e 0x2415a8465088a 0xb14003805502a2 0x187a03cc4210886)))) (q (q (q (w 0xed433280b99416 0x11c13940d9945a 0x164c2a083b50172 0x1c423280b701b2) (w 0x108403b8079111a 0x242218151056a 0x11e0038055114e 0x1c610a82430df1)) (q (w 0x2dec0ac806914c9 0x11940388b711586 0x54415a804700da 0xd9c45380090886) (w 0x1194222843f06de 0x129457b404780aa 0x287c38088b5125a 0x20145cd87c30af2))) (q (q (w 0x34c1cb84e1106a 0x1c4036875280e3 0x1084453843f06b2 0x20542be84450a42) (w 0x210c41c80090fb2 0x544023883b107a 0xb14003805508ca 0x244528442800f)) (q (w 0x11e00487d110d2 0x1561e883d71459 0xdb4036c36303c9 0x229c0238055087e) (w 0x1f42003c007041e 0x3fc3bd404790d2 0x1f4408b875880e3 0xad203cc00900ef))))) (q (q (q (q (w 0x20da05cc0790012 0x19dc03540d9829a 0x1794003406b8bc2 0x174427c80f28253) (w 0x287c34184490156 0x108450585af076a 0x506134829d01a6 0x13ba0a6c1170ee1)) (q (w 0x506003814d0282 0xfcc1fc8a810e79 0x282c2d783b50e02 0x1fbc3fb87fd0ff2) (w 0x26841ba84210282 0x2ca413a81290172 0x1a094c0b9170e 0x1b422040d781ae))) (q (q (w 0x172c06b80ef00aa 0x1b605c8129000e 0x1f8c274840311b9 0x2a0c2108573021a) (w 0x10f421088fd01b2 0x22042b985cb0876 0x2e416789fb164e 0x142206bc00700da)) (q (w 0x11942a083b5021a 0x27ec06b8ab70842 0x1b405c82cf0b8e 0x16bc03540d7800e) (w 0x2adc3fb406b81a6 0xbf43aa8b7300d6 0x2a0c4fd87e30806 0x1fcc3f787eb1296)))) (q (q (q (w 0x2e4167842101ae 0x2232035c00700da 0x1b4167806b05fa 0x1a8a035c0b9000e) (w 0x178c035406d81a6 0x2a6c39d406b800e 0x34c3f280630632 0x2e4201873a8173)) (q (w 0x243ed80791506 0x22a2004c06b000e 0x1c00482150b9e 0x17c532400980d6) (w 0x1c2f1800880d7 0x1c02a8bba800f 0x15606980ec8013 0x103a03cc0d30821))) (q (q (w 0x34c20640b981a6 0x366069845681af 0xdea076c0d30825 0x34c1be40ef81a6) (w 0x506069837e8253 0x19720a6c0d30c05 0x34c44a415181a6 0x566069861882a7)) (q (w 0x287a0b0c0d30e0d 0x34c385416781a6 0x5de06985e082e7 0x2a220c1c0d30eed) (w 0x34c16c41c581a6 0x7fe06988b483cb 0x2b5a102c0d309f9 0x34c483420d81a6)))))) (q (q (q (q (q (w 0x90606986f6841f 0x224a121c0d317a9 0x34c4c0425581a6 0x79e06981e684cf) (w 0x77a096c0d30259 0x34c05941df81a6 0x9ce0698ade8167 0x57a142c0d307f5)) (q (w 0x34c266415f81a6 0xa4e06986dc8523 0x1b52154c0d30de9 0x34c03142b581a6) (w 0xaee06983ce80c7 0x22da160c0d310fd 0x1a240b940d381a6 0xb6619f86ae8587))) (q (q (w 0x372177c1030e35 0xd7c60342fd804e 0xc1c08685b6860f 0x83a183c2390ff6) (w 0x1fea190c33f0302 0xc1e183874d023a 0x5c414787c108d1 0x259412e82891786)) (q (w 0xf4094425d82aa 0xfb4117856a8513 0x1d32117c5e304ae 0x43408e87910106) (w 0xc1e3fd83070f96 0x1cb2117c22f0b3d 0x47c3c8876f0a5a 0xc1c191c10d022e)))) (q (q (q (w 0x21441743078ff6 0x4743c8874d0646 0x21d40544323821a 0xc8c3fd40a981ba) (w 0x16e02d80e48647 0xcd602a860d02b1 0x2aea1a0c0c71661 0x564609865b0de6)) (q (w 0x13221acc2e1056e 0x24b40b3435b808a 0xd8e01384bc86bf 0xbc06e809b00d1) (w 0x8fe609823e86df 0xaaa1bac131097d 0x30417182cf0336 0x60a1bdcba70c8e))) (q (q (w 0xcac4ff437d8302 0x32c20e432b8662 0xe4621280d686ff 0xbba1cfc6db01dd) (w 0xeee4b0877d03de 0xeec0e4804305dd 0x96c043873d032a 0xb843e8814f0fda)) (q (w 0x53e46689610efa 0x2c7c12982d70395 0x1fcc15682cd1796 0xb843e88195119a) (w 0xb242a9425392c2 0x94c06080fa8593 0x2222129c2e10fa2 0x21c12943bb85ae))))) (q (q (q (q (w 0xf3e3f6814f119a 0x26fc06088271701 0x1c6a1ebc2e10fa2 0xb2415340fd81fa) (w 0x2842164c2e10fa2 0xed43684037806e 0x14dc34280ec87cf 0x1fdc22d833f07ce)) (q (w 0x33401087ef09ba 0xdcc2ee85d90156 0x7f44b284670fea 0x6543fd83cf04ae) (w 0x23344b082e10fa2 0xf9c5f78a1087eb 0xdcc3be85dd0bb2 0x25844b287f508b6))) (q (q (w 0x179c3fe43e7919a 0x10844ea89330ff2 0x1fdc15787ff083a 0xb5c5e181b31136) (w 0x2f2c3fd8257163e 0x1fcc46682cd032a 0x258417087d1029e 0x283c59d87f887f3)) (q (w 0x1bcc1fc833b003a 0x1ffc36786c91392 0x6cc44d87f708b6 0x95c58f82d71786) (w 0x1fcc16681951796 0x1fd417087d1029e 0x1fec466896112ca 0x22cc30a89ca87f3)))) (q (q (q (w 0x1fbc1fc8537076a 0x226c3fb845b07ce 0x1ffc3ad82d70366 0xfd41668bcb163e) (w 0x1fd41b985dd0bb2 0x95c5e181fd12ca 0x25840ca87fb079e 0x1f440a787f3119a)) (q (w 0x21c0ce42d785c2 0x334260825308ca 0x6544668215055a 0x67617087d112c2) (w 0x137c0ea8a2f0ff1 0x1fdc4a28b5b107e 0x10a40ef86bf033a 0x843ad87ff0fde))) (q (q (w 0xb240aa80ab019a 0xab4157825707ae 0xb5c37c82151586 0x258417087d1032a) (w 0x1ff20cec14f119a 0x178c2ab41df80c6 0x1fdc22d86a10ffe 0x6243fc84d90042)) (q (w 0x119c5e18b3b0362 0x4f446282570ff6 0x25cc02881d503a6 0x1f442ee87f3032a) (w 0x6743f5814f05c2 0x25841e789650fea 0x974031414f919a 0x233417087d10fe6))))))) (q (q (q (q (q (q (w 0x53c0d587fd12c2 0x2f2c12683ba833b 0x9fc16682ad163e 0x25840ca89fd033a) (w 0x643f988cd029e 0x1faa0cec2e10fa2 0x8422d80370d42 0x1fe45e782a50ff6)) (q (w 0x1df42ee8b3b1396 0x75409e895f0fea 0x1ffc1eb875b039e 0x23340e9824d0592) (w 0x6540a7819d13d6 0xde4b082e10fa2 0x1fbc01b861b0275 0x53c0ce89eb0fe6))) (q (q (w 0x258417087d1032a 0x23340e9824d0af6 0xb843e88195029e 0x2e0201bc19d12c2) (w 0x230430d824d00de 0x6744f580370fee 0x258417087d1032a 0x1d6a01bc14f119a)) (q (w 0x1df41eb804301fa 0x233401b824f12c2 0x25845eb81d3029e 0x53c466803704a2) (w 0x258417087d1032a 0x6244e6813a806f 0x19c4077406f832a 0x53e0aa849e81fb)))) (q (q (q (w 0x1f4401b89db0fd9 0x68c14d403785c2 0xa143dc4189834e 0xda0cec7830fba) (w 0x1b340b041a3980a 0x6ae4bb8176834f 0x1520e7cad302cd 0xeb40344215807a)) (q (w 0x4d40fc424d805e 0x27240bb41f98262 0x13846098704849f 0x87c2f942518b46) (w 0x7a60f483a0843f 0xe2a129c67902e5 0x168c609425d838e 0xa9619f80ec84ff))) (q (q (w 0x1ee2164c35f0b85 0x1fd2166c2e1170e 0x16ac3f742d79476 0x8c1c6435f8ff6) (w 0xb842d68c128743 0xadc2d382c8875b 0x16842a582408593 0xeee0d181668483)) (q (w 0x562127c24f09a9 0x66c55743cf8c66 0x28a40ac43d78682 0xfd60be81e487cf) (w 0x60e2bb82070305 0x202a1d9c3310765 0xfe617b82fb099e 0x982174c2e9129d))))) (q (q (q (q (w 0x3f42884261869e 0xfee1a7887681fb 0x1d8c203c2cf0d39 0x42608481130f0a) (w 0x6415582cf110d 0xd7c19185ab05c6 0x191c1e0819b0c8e 0x1040848722881b)) (q (w 0xc8c2d582e30c8e 0x191c0cd840d06be 0x21543b141098782 0xb3c4ab410f821e) (w 0xd7c087866e881b 0xb8c19185ab0c8e 0x191c1a083c0821f 0x3e404183d685c7))) (q (q (w 0xf0417182a1021e 0x288a041c6470212 0x191c1e080830336 0x42601e81408107) (w 0xc8c2d580830ea5 0x43e0f6813a8107 0xda0f6c36112e1 0xb760b982a185ba)) (q (w 0xf22171c4e5095d 0xd3426d435f87a6 0x299406082fc87a7 0x21c3f143d784ea) (w 0x104639b86e4881f 0xcd2209c39b0251 0x12174c0e705d2 0x7c5a0833593be)))) (q (q (q (w 0x253c02982391202 0x10ee11c8b868853 0x30244a786ab0851 0x2e1c3d444298472) (w 0xb8411c82e70852 0xb8406387a88853 0x2243d8443d929e 0x253c21e80f30f4e)) (q (w 0xb32079c2a10852 0x257c2f642cd8852 0x14c0448901003e 0x3cc4a7805301ee) (w 0x1f144094429859a 0x3cc16684290faa 0x68a079c2e1129e 0xe2a079c0f301ce))) (q (q (w 0x372166c38d06c2 0x124c1a2438b8156 0x96e208825a868b 0x1f5a10cc1350431) (w 0xe14167876b022e 0x104619185a90b92 0x10a619185a90e41 0x140c5c5802306fd)) (q (w 0x10442e483c10852 0xdfc21c829c86ff 0x16a41c287d70782 0x11dc0d6429d8646) (w 0x1f442d887f6835b 0x1ca21c2c10d06ff 0x17d43a187190b62 0x233c1bf8385023e)))))) (q (q (q (q (q (w 0xe161678aaa86ff 0x9d406589850559 0xc0a1c2c37f070a 0x219a181c42f0b5e) (w 0xc0c20687530b5e 0x1ca21c2c38506fe 0x1cc21e0c6090e86 0x44c3ca840d8e86)) (q (w 0x6c4cc441181fe 0x10a408686088853 0x10443b980c5055a 0xe14162837f0ffe) (w 0x10a439086088823 0xb141bf80c5055a 0xab620885a3070a 0x1dac07f81130781))) (q (q (w 0x10442d187f7055a 0x230a07fc385058a 0x16bc5b6411385ce 0xa4e2b88292855b) (w 0xc8215dc0370575 0x494563432185c2 0x9062b7824086ff 0x1ba164c2e10591)) (q (w 0x16bc236406f818e 0xd662d38358818f 0x18a1c2c57112c5 0xb9c0e140638afa) (w 0xf062bc85c48387 0x31a037c04d00dd 0xb943fb40c7884a 0x202c2d887d285cb)))) (q (q (q (w 0x10a636187788823 0x10be3c685af0f09 0x10f643b8b030711 0x30321cfc39f00f1) (w 0x110607680d70156 0xd5a196c32d0689 0x37c07d434586c2 0x33c00980e481f7)) (q (w 0x2d0c0ba8b468027 0xa9605a82a4819f 0x3ea1abc1691479 0xb403440fb8026) (w 0xce619c88be805b 0x9d2221c4250551 0x10a43c9444581c2 0x1e2c5e28792888f))) (q (q (w 0xc740c082ac8893 0xc763c087850ef6 0x43a009c01301bd 0x27ec21740df83e2) (w 0xb3c17288cf021a 0x43e16288cf0606 0xb9620e8b59083d 0x6b626b81ad09b9)) (q (w 0xa74041843906f5 0xe5c3f543038c3a 0x103425b437b8ff2 0x11ac3ff810d023e) (w 0x12dc3a18718881b 0x169c3e8810d023e 0x10362f1846b081a 0x196220ec3551155))))) (q (q (q (q (w 0xe9a20fc861023a 0x10be18a83a31172 0x115e0f581ef1705 0x299222ec07b02a1) (w 0x2c1c3fe445f808a 0x3ba230c7f90fea 0x8cc05140ef867e 0x2fd43ac446d814e)) (q (w 0x2b605687d9015e 0xdc2057c18102bd 0x275c0034471803a 0xa7410980fe88eb) (w 0xefc1ff83ec88ef 0x194c11d88ec88f3 0x8d460981e704e6 0x2d8a0f3c2b70302))) (q (q (w 0x45c39e423b823a 0x8ee11d84818e66 0x120e451832b0611 0x2e02243c9d70fd9) (w 0x118c4d8448b84f2 0x125c2cc826c891b 0xf6431c830884db 0x124605a80ec87b3)) (q (w 0x21920d5c1ab0a25 0x21f444081e101a6 0x28613c80a08927 0xf1a24dc3531639) (w 0x184401243c780a2 0x1144f083470052 0x127e02088968053 0x452255c0c904e9)))) (q (q (q (w 0x3d413a44af808a 0x12640bc8b5e896f 0xcdc0bd84be82f3 0xcde2d9876282f7) (w 0x12663ca81ff0f1d 0x15dc18380c913e5 0xfa42ed44bd800a 0x123418344bf9356)) (q (w 0x123611c88db0aee 0x3dc25f89ad1271 0xc1c46d8463091a 0xc1e11c80050aee) (w 0xc1e183848d1205 0x2c6411c811108f9 0x1407b80850e9e 0x101c15940f78ae6))) (q (q (w 0x274415687fd02fa 0x207c19f8b0d0ce6 0xc1c42e84bd0bd6 0x8e407b80310ae6) (w 0x1eda159c0f7009e 0x19cc4e882ad009a 0xcfc01882b3161a 0x217407b804f103e)) (q (w 0x12f42f58573060e 0x131c10742b38472 0x1d541cd81e301fa 0x1774020804d0e5e) (w 0x207c19f82b30062 0xc1c42e80f7009e 0x8e425e85eb0ae6 0x3f42f2865e81fb)))))))) (q (q (q (q (q (q (w 0x2ac47d40fd8472 0xe6408d839f0e9e 0xcfc01885d505d6 0x1407b804f103e) (w 0x17ac2b9830710ba 0x3f607e8239097a 0x3dc07e80410e5d 0x15cc3c980f78ae6)) (q (w 0x3de2f380f681fb 0x2ba44e3851d04b9 0x15cc110425d8636 0xc2207bc0f70bce) (w 0x45c3fa42b3859a 0x1c9a166c5790ed2 0x199408f80850a5a 0x1416687f510ca))) (q (q (w 0x1b7a166c5790472 0x38a175c473009e 0xaca071c21713d2 0x68a159c31b1696) (w 0x2342183cb8710b6 0xdc0d183070246 0x48c15087548247 0x68e3388b668247)) (q (w 0x2f8a150c4391791 0x72c5e982a7035e 0x2df45e142a782aa 0x5540e587f302e2) (w 0x96e0aa825b032e 0x96c59582a71359 0x145c0fd425b832e 0x5540e584db03b6)))) (q (q (q (w 0x740218bd30d1a 0x254a0edc19912be 0x5d42ca8b810362 0x1fcc5c68211031a) (w 0x1cf20edc1db02aa 0x1df4043804305de 0x76c0aa804d159e 0x1fb40cc895f04b6)) (q (w 0x271c3f641db8f56 0x27bc474840e84b7 0x76c234825b02aa 0x7c56787ab02aa) (w 0xa9e3d581550036 0xa9c14f82a3163d 0x40c3be42a38f56 0x96c39e89ef11d2))) (q (q (w 0x7cc00d82790e36 0x1fcc0bc88890b2a 0x11a41518bd3051e 0x40e3d5815503b6) (w 0x1fcc13d85951111 0xa8c5e9828f02aa 0x9ee3d581db08d2 0x40e13d801f0205)) (q (w 0x1344f780870d31 0x2d7c0f9895f00a2 0x72c0ed8469019e 0x9ee3d581550206) (w 0x1c6c0d1c1a30825 0x12c402880430fd6 0x11ec11c827b0afa 0x53c18588f70942))))) (q (q (q (q (w 0x257c01881db08d2 0x55408181cb03aa 0x96c3f5427b8f56 0x7ac3fc871b0346) (w 0x24ac1148b8101be 0xc40ea827b12ca 0x40c4af81cb019e 0x23dc0a784a10616)) (q (w 0x1eac0aa87f308d2 0x84406f410383b6 0x1df20a7cbd3031a 0x1c6c3d5804d0216) (w 0xab424387ee831b 0xc2c209867313a2 0x1fac18d87ec8347 0x257400f80230346))) (q (q (w 0x7ec384817508b2 0x40c0ed87f70ff2 0x257c0d4817d0e36 0x1eac0aa818d03a2) (w 0x8c4ef87ec8347 0x53c13c88248397 0x68c0f88b810fe6 0x6340e8895f0352)) (q (w 0x53e3d5810302aa 0x122a0c6c0350fd5 0xc6c0c641a382e2 0x5d4044895d0efa) (w 0x55401881d106ae 0x1fac01a877c831b 0x84449581cb0112 0x6a43f6818d1702)))) (q (q (q (w 0x53c018895f03a2 0x40c3d581550e36 0x277c23a80fa806b 0x257c00f802317d2) (w 0xac404486f90086 0x55411981a31256 0x2e04081821117a6 0xd43d581eb03de)) (q (w 0x1eac0aa88890fda 0x22605a8054806b 0x3ee2b7854b04a1 0x1512081c301085d) (w 0xde20a7c3db07a2 0x10240e7415584a6 0x152c10382430522 0xc8a0c6c5a70ae6))) (q (q (w 0x114c03c41a39712 0x2c8424041a990de 0xa620e5c70f0caa 0x2220e7c2b90406) (w 0x1bcc2954089807a 0x169c609825500da 0x72e0e5873c83a3 0x7ac0f7886d08ad)) (q (w 0x2d415b829883b7 0x7ee16b87f883e3 0x1062101c043142d 0xf9a114c351158a) (w 0x60c2bb82070376 0x254c191423385ce 0x96e1e1832284a3 0xc8a10dc5210435)))))) (q (q (q (q (q (w 0x84c19142118422 0x9e62b083228427 0xc8a13dc5430645 0x118c191428f8a8a) (w 0xa8e29085688533 0xc8a153c52108d1 0x14e419142b18a7e 0xb5e29083c88573)) (q (w 0xc8a177c3bf0645 0x14844a443078abe 0xe6629086ba86af 0x119a1cdc9d70645) (w 0x2864191439f8a42 0xf0e2908a90877f 0xc8a1e4c5630645 0x29cc19144079526))) (q (q (w 0x106657d83228827 0xc8a217ca950645 0x148455f44579532 0x119e58b832288c7) (w 0xc8a234cb0b0645 0x148446a447391c2 0x12062908ace88fb 0xc8a243cb450645)) (q (w 0x1814191448b8aba 0x12c65e38322891b 0xc8a25ec5db0645 0x2f7419144bf97d2) (w 0x131e4358322898b 0xc8a265cab30645 0x2cbc19144cd948a 0x134e29086b689a3)))) (q (q (q (w 0xc8a0b7c52102dd 0x1e7c19144d58bbe 0x13663a2832289af 0xc8a15dc5210575) (w 0x22ac1914007800e 0x139e4fe832289c3 0xc8a117c521045d 0x148455844e9971a)) (q (w 0x13be2908afc89db 0xa72041c5210105 0x14841af429d8a42 0x866290821886bf) (w 0xc8a172c52105c9 0x1074191431d863a 0x11d623a8322883b 0xc8a181c5210605))) (q (q (w 0xf6419144f18dd6 0x11e623c832287b3 0x184a0a7c14f0645 0xb6c01b432380a6) (w 0xab622d82ac806f 0x7ae0f781eb0275 0x13602681991681 0x14c4ef80231261)) (q (w 0x15bc2518b1283df 0x1f741e087b885b7 0x81c0a844f38fbe 0xdf6103837c89f3) (w 0x113227ec03b00a9 0x7143448691028a 0x113604d8060828b 0xec227fcb350ef1))))) (q (q (q (q (w 0x21400245038bca 0x2c9c05d80f10a0b 0x13fa05dcb290f76 0xb5205dc0bb0082) (w 0x8c414340f1835e 0x2ec5808716850f 0x13fe14c863a8177 0x141e430811f0cfd)) (q (w 0x202019c0330509 0xb44222418b8316 0x7d4016450984ea 0x51c553878a805b) (w 0x8cc17441f5827a 0x145608087628a17 0x702285c5770a15 0x3ac2f8813f03ba))) (q (q (w 0x175c2df40eb81d2 0x1d9c590869283bb 0x2e0408b811f04b2 0x47e09b81390266) (w 0x20a2019c1e30065 0x40e08f81031162 0x4ce1a8845f0719 0x29940138a7701b9)) (q (w 0x37209bc27508be 0x4da09cc0170042 0x4cc49f83c507aa 0x4de08f88ca8267) (w 0x12099c40f0265 0x4ce09981e387d2 0x1c5c39383c10e51 0xfa422f812a84b3)))) (w 0x12b800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652358),(2,214),(3,995415378846400626),(4,69521389070625237620080840),(9,66498963705999737104867476),(20,114363102503057),(22,8892267487368790024328),(25,36876406926307849530499089),(26,127005874454574),(27,516151),(31,193138595101796551330933891078),(35,12483543098),(38,1058472368484507807),(42,10551816850382935736334),(45,66498631664601462463430801),(49,15436537977),(53,792720405366407304),(54,36876591344228784283303962),(55,1026923531458699423),(56,837756396472057885),(59,12483526714),(60,12765696388745191309338),(64,113811266068650),(65,14630740083),(68,708129208448498569317777137686),(79,1245328),(80,6752323568832181616776),(84,4624906904185382819165433150668936),(86,8043618172539943247899),(87,36876591411765734720004122),(88,94905178327219974422519834),(89,170160791601811445524850553830746142031903),(91,968376734893449369),(92,12765696388745191374874),(93,12215066678),(99,69820078277728850099691580),(103,1040455770481967273),(105,36876702119275415650943024),(107,12765696388745191374922),(108,193520221225040),(111,1085492866602901679),(113,66497783087353573571510412),(117,3367566349224661098423857846117962797184966679),(118,12765696388194831515674),(119,12322906976431257542670),(120,1135011022429913265),(121,639039),(123,16174211127),(125,37783396492999086156791868),(126,136347428249630),(127,15704932475),(129,1085485721925050566),(130,118210050646169),(132,12322780866295170981919),(135,15705260155),(137,11142297321521979711530),(138,1278096),(143,229),(145,63),(147,247607957310063223078939590662),(148,1504246261309030414),(149,1058461924801626263),(150,37783285803524144297918512),(153,950373333110866071),(155,954876934013632657),(156,120959903441044),(160,1504245711217672206),(161,13208413748962376736809),(162,20106906160967089028359267044324229126),(164,132505849684113),(166,37782916774058281973399612),(167,121510330515570),(168,36876591209101552196665366),(169,36876702141800561150246968),(170,302093036845324521961742188606),(171,74962256293718160368320680),(172,237502699847742),(175,4501537011730468913178),(176,230905630081086),(179,228706606825534),(183,74962256293718162583183475),(185,235303676592190),(187,233104653336638),(188,9150666051479267647654),(189,136355549880457),(191,932341340804661275),(193,4501523500381562552346),(194,76171182131347189461901482),(195,1342130966965354539),(196,11585104777371481120794),(197,113811266068653),(198,309521584070549409865490980919),(206,6125867125761287662359525789655054),(209,1058472919313989746),(211,203967595200574),(212,856755456992836396753179164698),(213,36876591438811523149447216),(214,1058470170803470504),(218,9298240007368015487118),(225,4501469454986473979918),(226,1927607168686317630),(227,100067437764751),(229,1245208),(230,14020088508102268821564),(231,94905178363248771642662938),(232,2535593389065742077430088912560154),(235,931042135182654065331342344240),(237,810745251451093137),(238,68312241840523433579831411),(239,136354878382144),(241,14161600663),(242,4612217478921505357866),(243,2535603290167208466457010643533871),(244,13577366650333239451665),(245,1026919682966675601),(246,129206643695786),(247,8523364149784963571871),(248,777464128104497187087668625439),(250,68311725110943160459386910),(252,131953543487662),(253,108207716328559133046915136),(255,37783285803524145908678718),(257,7453272829182474403985),(258,4243233078742872473638),(261,96768768688143),(262,36876591452328370553634878),(263,198094285300995605387404460046),(264,100617462112370),(265,102816485367922),(266,86441110967258649601458198),(268,9334894774494520754291),(269,102266662445171),(271,2312442301262406305528384630046738),(272,16644292728),(274,264946977058590268120166260767),(276,8412701701392563765405),(278,131951865233473),(279,616564265231618840321659682931),(281,302092128379910232181659844623),(282,309520977762821076142776508458),(285,1278104),(287,36876591222615649949253680),(288,4612231017211466842174),(289,4612231017210392854588),(294,8892253978219175354504),(295,36876591411786626447687722),(296,1062978720179241074),(297,184176385900606),(298,4501537011730468978714),(300,7261682063565633461007351812579344),(301,120410953375858),(302,72846304045475188767637681),(304,1058471271926030543),(306,8855491084563197567006),(307,233104854663227),(310,1080990919330308294),(311,297135835857880420980431011864),(312,1085492868750647441),(313,36876591209097153613217830),(314,1294492),(315,2434136759790973803798492227059736),(316,136905640812658),(317,134155586650226),(318,7969817691493336531089),(319,1860055373500473406),(321,1121498024188821655),(322,4501469454986541129742),(323,1116996623853338792),(324,12322785372643577421855),(327,134154512908402),(328,517946946456313882),(329,36876702119275416187813944),(331,11585104750433446281258),(332,129208120270962),(333,11585104750433446215706),(334,15704481907),(336,1139531115805499549),(337,1117027411990839411),(338,856691383370994500845236084767),(339,15705333875),(340,309521886412797395996427124798),(342,109412029908202684592807978),(344,124808731189362),(345,69823399137573463825432678),(346,36876702141793964080480312),(348,134705409843314),(349,8634112117636982112294),(351,109411771653779054783848495),(352,856725237389638830773229846554),(353,190773455667262),(354,138554170359931),(356,4612217502563220070459),(358,15436013623),(363,119860996235379),(364,267427390608980068933149515790),(365,108203325485551235583762470),(366,235303676592175),(367,7674750842310646415500),(368,516155),(369,2292182188483658255549408515285032),(370,986405979695562867),(372,36876591177562608963338254),(373,69823841881953629843873951),(375,118211795902578),(382,990878240020267153),(385,102265118482547),(387,136905641074802),(392,1837511533753065478),(393,968361341193683009),(395,113811198918825),(398,60152252585690010455801581391065767966),(400,264946674421302480245042307086),(401,69823878766430177478303894),(405,1058466323519627465),(406,131957033328807),(410,127007486197902),(411,981870488928608284),(412,321265106610177820609422879338280969666696),(416,129205167079583),(417,986402131606118542),(418,1053962173599563979),(420,1085496717980950733),(427,136347428741184),(428,170161290427509616490580595336327041867810),(429,936862532483817608),(430,4237311749177358838688117838567301463753162818),(431,134704805863539),(433,8117526745474831425681),(439,4462667441652123926058495919726737),(442,1117024664621220021),(444,12322906976431257542726),(445,131955220422720),(446,302093037140544473188650049562),(447,32040223802814887383883816),(448,8412701705241055846598),(449,1121523865061097589),(450,13208413754460270542886),(453,990878239617548315),(456,12765709916036747903050),(457,968361341395083409),(460,129757607059571),(461,986406529451376754),(462,1657393389933232205),(463,15436898419),(464,113812742430862),(465,1085492868750647503),(467,1085485721589465289),(470,227057070923835),(471,4612217506961199448124),(473,1080983221607956624),(477,228709022777462),(479,1058448729051447410),(480,108203104088588605979025455),(481,8043753311868605218931),(483,1035941726299537583),(484,1139534964968824946),(487,166584199856190),(489,129758144340138),(491,120958829707412),(492,8671010171516301705330),(494,8154384211972057055372),(495,1058466322915647630),(496,73752592536779443454320793),(499,36876591209101002105208854),(506,6309349488037636562994),(508,1630431716156735555),(509,1058466322848489614),(512,1121521666105204940),(515,8892389116448459006066),(517,7504793646388258560818868507787291),(518,16711630971),(520,128655343706179),(521,9335020892325443477618),(523,968388282986971311),(524,1121520566459342962),(526,1058466873409724530),(527,119859250921595),(532,819742001720664094),(533,13577312604387052888111),(534,1135026963468754974),(535,9187537021627811831922),(538,9298240006267967209515),(541,12549873719),(542,8744783628215493673102),(544,856711332491913247970353102922),(545,309521886412797395996427116606),(546,990895282718982284),(547,1116992773749678110),(548,7626800098751577958477521500962846),(549,8412701699742960402574),(550,65591900248760962237186188),(551,12765561280205473407007),(554,119859250970747),(555,1062978720179503218),(558,45641451227465081124479026),(559,13892829327),(560,111230326070596803785916464),(561,8523377665534265466995),(562,15705358563),(563,614090803705735665615608791154),(564,8080646800015688802418),(565,138553096355963),(566,972877035583225992),(568,8707854109071897649292),(569,8338914727845095194738),(570,8154429267762761384050),(571,128655411290235),(572,968391028141899890),(574,8486340044054076768371),(575,9335043388333347782801),(576,837770147146154099),(577,8670996655769617293516),(578,12765561280206010277919),(579,1121520564580032626),(581,1139547610090455154),(582,9298276030114096889970),(584,104576584812092059776671775),(585,5030631862443535596122479029370927),(588,5111761479096001717688246861283358),(589,129758144356527),(590,127558852591655),(591,118208171548817),(596,96718234826099057001693231),(597,14698119323),(598,71334740861516988563038348),(599,13892812943),(600,1099002568590942322),(603,10470244494),(605,616567892894588971334980010152),(606,1017928976990388338),(607,120410953048178),(609,8080633257327412322444),(610,3610578430127336631192899599958042),(611,986406529921523826),(612,936835043887792264),(613,1139534963089514610),(614,1121520564311597170),(616,1058472919582457970),(617,136354877857907),(618,614090803558089643885612679282),(619,1099007517198532722),(620,986406526565662834),(624,990912328974811250),(627,842273747041992818),(628,1058473471284396146),(630,842273197286178931),(631,119861331779699),(632,1058466323385000050),(633,7261682063565781206096727329161263),(636,302093037140341811205485551638),(638,86441110967249853172858887),(639,76171182131349937167130738),(640,1135039063399415980),(641,1139525618515935432),(642,10671562903),(643,119859250856059),(644,9335043392731461402764),(645,302092128379910232181995421718),(650,119857237147679),(652,767579650770084912868771586086),(657,126458199982199),(660,1117019162029252638),(662,87421711728785),(663,916113412504594915006008279122),(675,7969822195093903450262),(683,136355549855927),(684,132506923425937),(685,7627107075843421453935468731891796),(706,102262836715584),(717,819742001586921502),(718,131957033476281),(735,126456051982451),(747,8523413693780991590574),(760,14315123789751604543522),(762,1053944577990287390),(763,1842008533760098310),(764,15089887040847405711394),(765,3449143),(766,10604478608),(767,3514655),(768,3547451),(771,8855148803289835233310),(773,7600896314764337471503),(774,3547423),(775,3318049),(777,8523422700980246069390),(784,3186987),(788,3383599),(792,1135026962529476624),(793,3547439),(797,9298240006267967332527),(798,3383607),(799,16107372656),(801,3547447),(805,32644945066126123295170586),(807,108203214751035348977377327),(808,11437526296992653131814),(813,3547457),(817,299617157098894249325358415920),(819,15052993570294320398402),(822,32040223946947669793529928),(826,1616854393935183942),(827,3481935),(828,3514703),(832,73752592532275843088703636),(833,3416411),(836,3514715),(840,3514721),(850,3481959),(858,930968692939112474409955729464),(866,1040450275608486038),(867,129207784521915),(868,3383667),(869,3416435),(870,3449203),(881,981886983817895994),(883,3449191),(884,13577348635934461386769),(886,103365569912980),(896,36876591438804926616690750),(897,120409073901718),(902,10671472667),(923,12282224791),(924,118209782210717),(925,12483493946),(929,14698143889),(931,11142315338119512449038),(937,14631026778),(938,1425454),(1009,1294488),(1041,139100771704989),(1044,8892357580805170086086),(1045,16912728188),(1046,129206576603281),(1049,16107421808),(1058,936845490053587086),(1065,14020088508102268903484),(1072,119859250683968),(1074,15436333158),(1075,15704768618),(1079,1504246261309063238),(1080,1504264403250921542),(1081,1612353544764842019),(1082,125359158403281),(1085,3383655),(1090,3449209),(1092,11812593830),(1093,1026940026482163865),(1094,12215238719),(1095,13872496542763753201752),(1100,1080950781651853342),(1102,118208171581593),(1107,138553297944777),(1110,1026940026280878283),(1113,1035946125889749142),(1118,1026937277300465809),(1132,309519165923766794971811274812),(1133,136354878374007),(1135,1040440377856114857),(1140,968374535870169230),(1141,10670530575),(1144,13577348635934796931113),(1145,118211527385238),(1149,118208171557017),(1159,3416379),(1162,1040449725382910154),(1163,76171182131344440615600298),(1166,93698576846899878155304982),(1174,3416445),(1175,14698537119),(1177,14020088512500852293692),(1181,1139539913509134509),(1183,121510666354899),(1189,136351656632384),(1194,3383631),(1196,13960339654),(1199,1040432130981970062),(1203,8633787858466026315806),(1211,3481969),(1213,1135039063399211180),(1214,131955691233424),(1215,3383659),(1217,96768500048008),(1221,103366643761203),(1225,2028466290842674116885172300431366),(1226,1044962121573064870),(1229,37783101309053563100954672),(1231,10671538203),(1233,13893157023),(1236,7969822201690302128264),(1238,15772434587),(1240,15772434575),(1242,11142603614676092059695),(1243,916112505662629218849355423799),(1245,9335079442422691348680),(1246,8707628864760642625600),(1248,7969930299079226622057),(1251,1040455773166624934),(1252,3481963),(1256,3416427),(1258,14020088508102268911676),(1260,13577366650333239574576),(1263,1040449725315760270),(1264,13960339611),(1266,8412710711340798935190),(1267,8412710711340798976150),(1277,12617998495),(1283,120407194837137),(1284,1040450275608510671),(1286,4612217493216700219454),(1287,13356005721448725102666),(1289,1558314196654440474),(1290,1657386792527921231),(1296,1040432130579177622),(1301,129207784571087),(1302,8486475169637500305608),(1309,13208413754460270772294),(1313,1121523315976364201),(1315,129758144053323),(1318,13208891138769618264134),(1320,74961333870937287085834423),(1324,15839617250),(1329,972895729294188627),(1330,1294480),(1339,113812742299790),(1340,10671472663),(1345,1139536064882999453),(1357,972895730301067417),(1358,1044962121573015718),(1359,118207567044679),(1366,1135043461982617789),(1378,1026942225773822109),(1381,120407194837142),(1382,8560329705972183711912),(1384,1121523315238314134),(1390,130306826453197),(1393,120960977551517),(1396,1044962122311327951),(1397,1040449725382910150),(1399,8412701696994047139994),(1402,1026942225639629000),(1416,12550791327),(1424,10671595665),(1426,1490998),(1429,1058448728716075162),(1432,129205167079578),(1435,1139531114798727325),(1438,113813011087535),(1439,8670996655768945770638),(1440,1035927981598785678),(1447,76171182131347188388020378),(1449,1040450275608436886),(1450,1139531115805253786),(1454,129207784546474),(1455,9150666051479267508390),(1456,1058472370632253582),(1458,13825720398),(1463,968375087236792473),(1465,927828388952268815),(1466,986391134678106271),(1480,127006881923171),(1481,1139513522210095274),(1484,1058470170803527855),(1491,129207382007965),(1502,8523233530552564129959),(1506,113643491687329515422146616),(1519,1040418382992457758),(1528,128655343706227),(1529,118761685925911),(1545,227057339383870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b43c985e30f29 0x2264303878b0dd2 0xf163c687130f1e 0x128410683830e5d) (w 0x1ca412c845b05b6 0xa740b086e70066 0x42c3954033828e 0x51c48e803284b3)) (q (w 0xce14e81590c86 0x2c92085c10b0e4d 0xf1412c810b0066 0x175c0ee8c130d7a) (w 0x20a409b8b3d0eaa 0xed403d837301e6 0xef41f483e50266 0x1412d82a7053a))) (q (q (w 0xce1a8811f0256 0x42e21682a90f29 0x122c3c984290891 0x42c60986e108ca) (w 0x1de43c585790f1e 0x42e1b980f30f1a 0x1d540eec3a103a5 0x7f4125813d028e)) (q (w 0xfa403d810b04b3 0x1e2c2bc81590c86 0x4ac019810f0ef2 0x14099837301e6) (w 0x3cc12c827a8217 0x1de42bc807b06e6 0x11941f4810b0a92 0x1e2c2bc81590c86)))) (q (q (q (w 0xcc08781330ef2 0x141b980f30256 0x1d5430382848217 0x9660188051008a) (w 0x97e12f859f0f25 0xf0412482db0942 0x1dec1e38755028e 0xd7c4b38537040e)) (q (w 0x1ec3c782590216 0x190c3c683e5076a 0x58436686e702b2 0x4cc3bc878b0af2) (w 0x4ac0028033021e 0x1e52085c37301e6 0x97a12cca0d0bca 0xf0412484a10b0e))) (q (q (w 0xe340288755028e 0x259c10682590676 0x1e143c683b506be 0x58437381590c86) (w 0xdcc079810f0af2 0x964177810284b3 0xf9403d878b0216 0xcc095800507d2)) (q (w 0x2992081c1330ef2 0x2bac08f82ef117a 0x42e002810307d2 0x3cc0b785e30931) (w 0xa9c1c7878d06e6 0x5bc12e808082df 0x12842eb80510742 0x42c153859b092e))))) (q (q (q (q (w 0xfa4099810315d6 0x202081c12b000a 0x175c12e80510742 0xe845a04081854e) (w 0x206040815d00a2 0xe3401082fd04e9 0x2564040897d008a 0xf441ea812b0266)) (q (w 0x141f283e90786 0x4e413a40218066 0x42e02881dc8103 0x37409c80110719) (w 0x2e411986e282bb 0x574056851500aa 0x2b61b980f3164a 0x1a24056801914ed))) (q (q (w 0x42c3aa81730bfe 0xed403d837301e6 0xf441ea8103021e 0xcc1f283e90786) (w 0x1401089c70b7e 0xf5c099812b054e 0xf941e183d507a2 0x86002803307d2)) (q (w 0xd1c00b82df0611 0x47c45e8045026e 0x4cc0458a65002f 0x1401082ef07d2) (w 0xce1f489a28043 0x232045c7370041 0x1414010808b0066 0xb5c00340218042)))) (q (q (q (w 0xac1ee80e08067 0x22e18184f88057 0x22b2046c11f0611 0x47c44540ad823e) (w 0x40e08f89e68173 0x1002085c11f0275 0x47c43a412b823e 0x4de08f8ac48267)) (q (w 0x2a0a09dc11f08cd 0x47c1c0415d823e 0x77608f861282df 0x26ea12cc11f0895) (w 0x47c1d1425d823e 0xaa608f8af484bf 0x2bba16dc11f13c9 0x47c13842df823e))) (q (q (w 0x2a608f80a884e3 0x22f2037c11f00dd 0x47c1304309823e 0xd1e08f843c84c3) (w 0x37a19cc11f0671 0x47c59f40df823e 0xe0608f83d886bf 0x8a21c1c11f0905)) (q (w 0x47c1914229823e 0x47e08f81ea8647 0x14ba0f5ca790491 0x93a1d0c2f905f6) (w 0xbec17b87550302 0x1f4c17084c10822 0x282401086c48747 0xf16080875c8783)))))) (q (q (q (q (q (w 0x19e40be820b0281 0xbdc17a8173049e 0x179c407420b85f6 0x179440843d58ae6) (w 0xf5410583d98b46 0x164437420b806e 0xbd40b986790282 0x37a1eec03705ee)) (q (w 0xf541ee841108ee 0x130410581f30e3a 0x203c13481ea8417 0x1dfc01881bb0bce) (w 0x19e432181090282 0xbd416e8159049e 0xdc3f482fb05ee 0x20041ea820b0eaa))) (q (q (w 0x265440141bb87b2 0x5643218651027a 0x203c0f5c0370fd2 0x6ec25a85e707aa) (w 0x62a105c1fd07b2 0x1ad417940df81be 0x9a40f581b90942 0x2744407865107f2)) (q (w 0x179c32986e10c86 0x9fc0ac8167049e 0x130417d82f707aa 0xf640dd80370fd2) (w 0xf04401418b8eaa 0x37c0c541eb87e6 0x1794408820b0216 0x37e0dd81fd0426)))) (q (q (q (w 0x1fa40c5c10d0efd 0x204450688048417 0x82c2f28b750427 0xbec17b824f02fa) (w 0xf541ec803705f2 0x7ac2c640df81be 0x152c1d086c90dc2 0x1794407881104d2)) (q (w 0xf541ec87e90bce 0x1fa206fc0df0376 0x7cc18941eb821a 0x7ac3bf81ef0646) (w 0x1fa406f83a31006 0x1cfa06fc1bb07aa 0x16b44db41bb820e 0x4220f7c2f905f6))) (q (q (w 0xbdc248425384a6 0xf6c20e427f85f2 0x101c1a484b1011a 0xbd412943138532) (w 0x2234109425385ee 0x2c4418985e507aa 0x8e417c82f71006 0x37c40581eb0efe)) (q (w 0x5f44cf829a8627 0x1a2c12880850c02 0x47406b84df0e7e 0x204415b8425029a) (w 0xbe417b85e50fd2 0x20142d981eb0efe 0x37c405829908e6 0x200c18987d30472))))) (q (q (q (q (w 0x16842a5820c81bf 0x179401b880f1022 0xbec06f85770bce 0xbdc1c840df85f2) (w 0x23ec39f414d85f2 0x4343bf811d017e 0xbe417b8a0d100a 0x1fa440881170eba)) (q (w 0x15e401b88030bca 0x9fa01bc0df1012 0x5fc3bf40df8b66 0xbe417b80df01da) (w 0x5fe4fd818a823b 0x78417981eb855e 0x200a106c80d0fd2 0xbd4438880109aa))) (q (q (w 0x91c03d880d05ee 0x7f401b863d12aa 0x9fc329820c84ff 0x1fa4173857d04d2) (w 0x178c407420d806e 0xa742ea820d04ff 0x194413f420d81fe 0x51c24786a90c86)) (q (w 0xbec17a820d1012 0x168c40885d50fd2 0x3fe26080ff03fa 0x193a106c6e702c1) (w 0x194213fc2fb05ea 0x7ac11f43139316 0x20442f1880f04d2 0xbdc0bb89c9141e)))) (q (q (q (w 0x3fc3f481e105f6 0x3fe01b880d05ce 0x20020f5c9fb0415 0x7344ec43238782) (w 0x283c4bf86bd0de6 0x7ac15785e31022 0xbdc07f8573101e 0x20343f481e105f6)) (q (w 0x178c40840ff806e 0x4241918802839b 0x20244aa82f705ea 0x1dfa084c87b04fe) (w 0x7f41f981090682 0xbe417d85350b1a 0x4262bb86c904d2 0x1ec0c587030105))) (q (q (w 0x22140848527048e 0xbcc32986570c7a 0x9a40bf82af047e 0x20340f082e7101e) (w 0xd7a084c577006e 0x20040658b75136a 0x20440a68871100a 0x1a2429b81fd0bc6)) (q (w 0x5cc36686330cee 0xbd40b0815902ee 0xb9c17c82fb05ee 0x5fe2bb8037101a) (w 0x82c0bf85a10399 0x20343f481e10212 0x1eb407f880b006e 0x2014065835e8213))))))) (q (q (q (q (q (q (w 0x21c440888010b4a 0x19e40e080310bc6 0x9fc35486a70c66 0xb9c17b82f5028e) (w 0x175401b880d0f5a 0x32c0cd8b4e82ff 0xa6440885a5100a 0xdc0bf88090bc6)) (q (w 0x3fc40581090416 0x20343d687e903c2 0xabc28c40cb806e 0x18cc32184a90226) (w 0x51c51d86a90cb6 0x78417382fb05ea 0x44e1348037101a 0x17c425082270cc5))) (q (q (w 0x201c09e813f09d2 0x4fe01b880d0f36 0x2b340b4816d00cd 0x164250871d09d2) (w 0x25dc288850f071e 0xc4c0e086410062 0x20340f082e70472 0x94426f8299006e)) (q (w 0x5fe3d681131012 0x1af412288f1043d 0x5fc31686290bf6 0x61c26f8621027e) (w 0x201c0be81a104a2 0xa2c17380010f36 0x9a401b880d03c2 0x1eb440581131012)))) (q (q (q (w 0x5ac2a34001855e 0x2442748acd0e7e 0x162c2c684a107e6 0x1ec0fe827b0a92) (w 0xb9c11c8249048a 0x17ec44282990f5a 0x13a425081d6827f 0x221435e813f027a)) (q (w 0xdc406862d0c52 0x91c048873e82d7 0x9ec0f181fd014e 0x163c2a483f309ae) (w 0xa6444285fb0b16 0x164033871c8123 0x2443608513071e 0x5e4250817b02ea))) (q (q (w 0xc40d184e916be 0x5ac0de81bf027a 0x20340f082e70002 0x202414c8269006e) (w 0x202c3d6880f0226 0x12840bd80908003 0x4f40d184e902f2 0x41798657027e)) (q (w 0xdc40681e105ce 0x44c404829904d2 0x640587ad101e 0x3fc3f485d50196) (w 0x202cc1090f5a 0x64408540018afa 0x12e428784df04a2 0x19e14c84870942))))) (q (q (q (q (w 0x4f4097843504e5 0x178c03384e9159a 0x304c35e8001101e 0x1eb417381e10472) (w 0x202c14c8037101a 0x2340cd8b5c8003 0x203c401842f0832 0x202c14c80010ae6)) (q (w 0x15e4106827e8003 0x42402c80011012 0x1fa43d682e701fe 0x50447580ec8003) (w 0x94c33b86890efe 0x73202cc17702e6 0x43e982e703ce 0xdc40687ad03c2))) (q (q (w 0x2340be8b5c80cf 0xa644088419046a 0x19c40585e3085e 0x15cc40787e903c2) (w 0x20342ea82cd0aee 0x43e987ad006e 0x20142d9805880cf 0x16617c82f705ea)) (q (w 0xa64404867504fd 0xbdc17a805908e6 0x20343d682e70472 0xe8c40587d3006e) (w 0x69a02cc00100ce 0x164048c1ef0b5a 0x1f4c3d682e700ce 0xb9c04840598002)))) (q (q (q (w 0x19e00087d30f5a 0x175a02cc0591005 0x98410940cb8532 0x9fc40482990bc6) (w 0xbdc20681610dce 0x20043d682e705f2 0xe8c405806700b2 0xfec12e40ff8002)) (q (w 0x2014024825b069e 0x1ba42d988110e3a 0x1a9435e817704ce 0x32c404827f10f6) (w 0x202c07f880f1006 0xb9c11c83a300ce 0x1f4c01b880d0f5a 0x12602c88010002))) (q (q (w 0xf041fe82eb0bad 0x12416680fd1006 0x164400823901ce 0xf0420281ba8093) (w 0xb342b9880f1006 0x1243bf80591002 0x974195846881cf 0x2044402825b069e)) (q (w 0x1a94344826701be 0x32c404827f0d4e 0xe8c033880b1006 0x2004024877f01ce) (w 0x1eb400087d300b2 0x4dc1e240018472 0x37a024c469083a 0x201402cc5b30586)))))) (q (q (q (q (q (w 0xdcc07987d30092 0x1260008239078e 0x19e0008239078d 0x5cc402868901bd) (w 0x32e3e9841108e6 0x8e4024846500ce 0x32a024c37301e6 0x411c8465078e)) (q (w 0x126a065c37301e6 0x20141c1825b15ba 0x32c03387d300b2 0xdcc07980010092) (w 0x93c026880a8093 0x5f425f88050b66 0x14c5888b410fa6 0xbec17b80490efe))) (q (q (w 0xdcc07980010472 0xd3c5cc40499006 0x18ea026c29d0106 0xb8c12740538bc6) (w 0x804029880b07f2 0x122429b880f094e 0x1b9c36689c91476 0xa2c026816102ee)) (q (w 0x201c17d82f705ea 0x203400081b705f2 0x1361b980f3006e 0xe7c02680910fa5) (w 0x20241b980f30092 0x13617080908093 0xbd40bb867710e1 0xb84024880105ee)))) (q (q (q (w 0x28ea029c037101a 0x14c206880f0cea 0xbec17b82f50fa6 0x200401b880d1012) (w 0x2c4410540498092 0x126024800100a7 0x1f4a02cc1170eb9 0x14e00085ad00a6)) (q (w 0x132c49d80cf0215 0x19e14c84ff032e 0x24640284731005 0xa6403387d30b66) (w 0x32e00080370472 0x4411806f04e9 0x104423b85a31022 0x12402980cb1016))) (q (q (w 0x1d7408b87e880a7 0x10ec127817d166e 0x1be02982fb05ee 0x20041e0831b02dd) (w 0x203417b82f510e2 0x200c12d8049006e 0x1f4c17081730cf2 0x1be405805300de)) (q (w 0x32e170843b0fa5 0x2012067c05302e6 0x2cac05580ed019a 0x42a073c2f905ee) (w 0x204418b82191726 0x5dc0be89c9141e 0xbdc073880b049e 0xdc406823905f6))))) (q (q (q (q (w 0x33c34480530196 0x69c29b40e78002 0xbe417d80e703fa 0x200a073c0530196) (w 0x124028835313be 0x1343e940f38002 0x21c4400404d81ce 0x203417b82f5009a)) (q (w 0x1360678679006e 0x37c076870d0efd 0x14c04882f905ee 0x1f4c14c80cf0d12) (w 0x4024804d00ce 0x5040188239006e 0xbdc17a80f31002 0x1172024c0cf0cf2))) (q (q (w 0x1fa414a811d04d2 0x20043ae88230fa6 0x178c4078871084e 0x1bc40280ed01ae) (w 0x5dc4e48a0f1022 0x134024880b049e 0x14c06786790d12 0xbe417d82f705ea)) (q (w 0x32c0008037101a 0xc6c14c826c8093 0x283c400880b0782 0x1a1c33b89c910e2) (w 0xbd42f18811029a 0xdc40682fb05ee 0x15cc40785770baa 0x1242bc88091006)))) (q (q (q (w 0xa640338472809b 0x12c1a1812a80a7 0x7a4400871d0782 0x25fc33c86bd10e2) (w 0x14c4058a0f0d66 0x20142f188110fd2 0xbec17b82f5009a 0x15dc01b880d0472)) (q (w 0x20244018573101e 0x600080490af2 0x200c00087390f79 0x2452000c7e900b2) (w 0x62a01bc3c10266 0x2b32000c7e90002 0x12614c81310422 0x13a40248bbd0359))) (q (q (w 0x178c4a540498532 0x1362d680768097 0xb6a029cb21013d 0x13a202cc43f07a2) (w 0x152c22140678972 0x1ff43f787ff0fee 0x4443b9406f858a 0x46402086308123)) (q (w 0x11ac05e87ff01ea 0x2f608387948083 0x1cc2020c0910082 0x44408d8773140e) (w 0x2d4a020c041017a 0x115a048c08d0702 0xf2404884fb069a 0xdd402440bd8532)))))))) (q (q (q (q (q (q (q (w 0x4c40ab4049842e 0xd940cc8049091a 0xbbc04882ff16ba 0xfb2024c299097a) (w 0x2461c0809105de 0x13dc1b286c70091 0x1112024c0910532 0x2ab422240cb85aa)) (q (w 0x23a4065821104f6 0x26c400a84750092 0x66c22b83691456 0xc1400f80230326) (w 0x12614c809116ba 0xa6452184cd0215 0x5b407c806a8197 0x26b4085806702d2))) (q (q (w 0x9d2033c2991362 0x9e413d80f901c6 0x77423a80cb00ce 0x541a681930336) (w 0x2445ae89ad1362 0x5605e80490532 0x1194024c4730009 0x246184882c80cf)) (q (w 0xe1c1f580450765 0x19e416e4045871a 0xa640c240bd8512 0x1e3a065c19b09a2) (w 0x1d1a067c76d0202 0x48c3aa8859079e 0xe3c0ea806881bf 0x39e09181c081c7)))) (q (q (q (w 0x92202ac12300a9 0x48c12240f38246 0x3e6091824a81eb 0x54207ec1231419) (w 0x48c60940ff8246 0x41e09181528203 0x562084c1230e01 0x48c0b041118246)) (q (w 0x46609181668227 0x5da08dc12302e5 0x4001411d8246 0x4ae00085f68007) (w 0x712097c0010ccd 0x48c0ff41318246 0x5060918204827f 0x90a0a6c123041d))) (q (q (w 0x48c26241518246 0x4b6091812c82a7 0x49a059c0010165 0x48c13941278002) (w 0x56609183ae82af 0xa4a0b0c00106b9 0x48c15a41678246 0x34e09180d282d3)) (q (w 0xd62036c12300d9 0x48c120416b8002 0x5be000826e82db 0x124a01fc001007d) (w 0x48c0d541738246 0x5e609181d082ef 0x632044c1230111 0x48c0aa417b8246))))) (q (q (q (q (w 0x3ee09180fa82ab 0x852045c1230115 0x48c27e417f8246 0x5160918144830b) (w 0x3aa0c5c12307cd 0x8fa000c0010246 0x48c03740eb8246 0x48e06084e680df)) (q (w 0x18fc08680b70f1d 0x2f120c6c7f9045a 0xcc49f41918ae2 0x64e2bb837c8067) (w 0x120cbc0c304e9 0x24bc0cb83510736 0x5240278a64832f 0xef41148114809f))) (q (q (w 0xe9c0a4838904be 0x13e0278351000a 0x11f20d1c4af096d 0x12ac0d141a78042) (w 0xd4402882588347 0x112028c1a30186 0xd4411482ff062a 0xb940cb81a7008b)) (q (w 0x69e061819706a2 0x95c070822b0435 0x841538ae90b3a 0xdc0228011174e) (w 0x69c00289df0782 0xd440d180c300a2 0x962008c04f032e 0x1161a8892f08be)))) (q (q (q (w 0x1eea008c011019a 0x17f20cbc7d10522 0x85c09a897b0292 0xd1c2708431029e) (w 0x136c1ef8b61073e 0x7c008835104c2 0x32406680190186 0x11cc2914135808a)) (q (w 0xc440a041498b7e 0x13cc0a3812b094a 0x64c3f087dd0f2e 0x64c024412b97e2) (w 0x1de43c6877b0bea 0x4d4033404988ca 0x19e0088045019a 0x51c095820901f1))) (q (q (w 0xba43ee87df0072 0x1b9c08886430a16 0x201ccbf10226 0x1f7c3b581d9039e) (w 0x4ac0ce87a5108e 0xe403e807f01d2 0x44c31986010dce 0x33c0338bf10222)) (q (w 0x13c0a48049164a 0x441b9813508ca 0x30c05580510eaa 0xcd402280c9019a) (w 0x61a880450032 0x402008c25b0835 0xe1201cc0830aea 0x36a022c167153e)))))) (q (q (q (q (q (w 0x170a024c11f00e6 0x12f2027c2bd0312 0xb4402d40518532 0x9d202dc27503b6) (w 0x9c45328043108a 0x1ec07c406794ca 0x20e193816e80ff 0x3363f780b50fa1)) (q (w 0x19a067c42502d9 0x15dc045406783e6 0x182c17440e98516 0x192095c5770a16) (w 0x1ec07941358032 0xb7a022c147008a 0x2b8c13a41418696 0x21942598a9c8293))) (q (q (w 0xc40ea81c7050a 0x19c03080690eaa 0x3c13a802704e2 0x19e11c8a650fc6) (w 0x4a4289830b1381 0x184034803103aa 0x39c24e8864829f 0x6260888633050a)) (q (w 0x2cc1f781b900fd 0x7843be87990fe2 0x2dcc1fa802480ff 0x9c03f81890062) (w 0x4443218a6504ea 0xa5c157804880ff 0x1d54101817d1306 0x53c199832900fe)))) (q (q (q (w 0x18040338833072e 0x46c08886bd0cf2 0x9c0238207075a 0x29943f1800f04ea) (w 0xb42ab404996ca 0x23cc08583190502 0x28413e83ef014e 0x10cc0248b25010e)) (q (w 0x4dc00784370172 0x423a8a650fc6 0xb613a80c30292 0x2194592808715a1) (w 0x15bc2ba85770442 0x40618475005a 0x52413a87e3026e 0x30c5aa882a805b))) (q (q (w 0x62a016c275005a 0xf42bb820703ea 0x1ec043814d164a 0x5c43aa80a70302) (w 0x17c1c781d5023e 0x234085800f00c2 0x11fc43382a70172 0x44039807516ca)) (q (w 0x30c1aa801d0696 0x10e401380810002 0x299413a87e31056 0x6016833b008e) (w 0xbf4070807301e1 0x10541f54049804e 0x18402f83290092 0x130c05c808d001e))))) (q (q (q (q (w 0x1f8c013801d0696 0x30c2da8a6504ea 0x613a802d0002 0x27a016c0851595) (w 0xb6000802d0e86 0xb411d83930229 0x600080c90002 0x18cc09480e301cd)) (q (w 0xb608d81110cf2 0x19e11d849f0229 0x227404f407f9642 0xa1a033c06700fe) (w 0x1fe05280a3001a 0x3a2038c0710eb1 0x35a04fc29105da 0x19cc34182a5085a))) (q (q (w 0xb5a050c379067e 0x1641b140a3860a 0x299413a80a3011a 0x10b2059c7e3010e) (w 0x8842b78151017a 0x257c1d887550bce 0xb5c00c801f060a 0x28443380150166)) (q (w 0x11c1c785b5056e 0xc2c5b280010ea6 0x1f8c0438329063e 0x140a059c3b500ce) (w 0x30e00a82d7060a 0x32616982d10215 0xcfc33986830882 0x9c061886706f2)))) (q (q (q (w 0xf8c13e80b31056 0x299413a838f076a 0xc2c5b280010ea6 0x1f8c0438329063e) (w 0x2c43aa40b380ce 0x2745b7895f03fa 0x4c0558019003e 0x451080c9088a)) (q (w 0xdac043804704ea 0x17a403387e30172 0xe3c1bc867b0c02 0xc2c5b280010ea6) (w 0x29941ff82710206 0xc7c05983ed080a 0x19c3f180870652 0x296424a8480813b))) (q (q (w 0xda404e8867002a 0x21c05983ed0172 0xca418f80670fc6 0x101413885e8813b) (w 0x2c653287e307fe 0x1bcc0f8842d1265 0x14cc36986c90c02 0x541da82070a96)) (q (w 0x2ce2b982b707da 0xfa402882b702f5 0x43a980470166 0x2ce033882b164a) (w 0x30e1b485e70761 0x12400d809300d5 0xec41b381ed05fa 0x1f8c52c83990bce))))))) (q (q (q (q (q (q (w 0x1445328275004e 0x2cc11080c307d2 0xca418f809d0162 0x28c1d8405180ce) (w 0x1441f680150bce 0xca418f80b30442 0x19c000809d0162 0x2c619f8a1280a3)) (q (w 0x2d420489d50f1d 0x3dc341892d0162 0xde40aa80a10ce6 0x20ac15b805110ce) (w 0x43a98047071e 0x2c94185806716ca 0x178c1104051813a 0x28c1f640a18ae6))) (q (q (w 0x17941d8808b00f6 0x219c0238a590532 0xc2c59280a102aa 0xc7c3a98b65071e) (w 0x403382750652 0xda427a83b08163 0x2c413482208167 0x55443380b30bc6)) (q (w 0xc2c04e8b250142 0x43a98b65071e 0x2c6194805100ce 0x19e4366840b10dd) (w 0x5f408d81130306 0x81c05880b903da 0x2cc52c84590532 0x144050815510ce)))) (q (q (q (w 0xca418f809d164a 0x11c3f1838f0616 0x19c5b280010ea6 0x1f8c20285e880a3) (w 0x136c0778866813b 0x75402f89830062 0xabc06480eb001a 0x46c2a486790ba6)) (q (w 0x1f8c1348573020e 0x174a058ca6504ea 0xac415c88df0192 0x10142ab40b384da) (w 0x2c459280b30fc6 0xe3c1f880a3013a 0x2b41f9875304ea 0x9c409984050442))) (q (q (w 0xda41b583ff14ca 0x1aa04ec7e30172 0xabc00c80eb03aa 0x4c06e82690ae6) (w 0x2640438095164a 0x2d9413a8001013a 0x4cc202822100a2 0x19c3f180b906d6)) (q (w 0x28e17783ea813b 0x1ec1e8838b013d 0x1d405183ef07d6 0x2a6c5928271013f) (w 0x299413a80270fc6 0x5cc2e684568163 0x3bc3aa844510ce 0xc400e80430032))))) (q (q (q (q (w 0x9d40138753071e 0xc72059c5e914ca 0x11c0b980891722 0x1422061cb650ea6) (w 0x22240e9811f003e 0x17a405980c30eaa 0x88413480f3027a 0x9c5928b65071e)) (q (w 0x17fc03d8a6504ea 0x444321811b0cf2 0x26a2059c11d1392 0x17608f805d0506) (w 0x56c061c25110cd 0x7c07681c9067e 0xec406e83690156 0x17c006800f0126))) (q (q (w 0x2d943f1804300ba 0x35e5328275004e 0x36427583cd0105 0x10ac0ac81e102ee) (w 0x2243c3878f085a 0x20ac15b80d70eaa 0x1a24059857d0bc6 0x46c34786bd0bfe)) (q (w 0x2d943a9838f0202 0x2c43f18a9b011e 0xed41f7807b008e 0x2741f580330786) (w 0x20e000805100ce 0x1e3c21688d917bd 0x28441582b7021a 0x1d4c1e18083059a)))) (q (q (q (w 0x2a6c5928b650002 0xed402380b10fc6 0x144033809d07d6 0x299413a8027013e) (w 0x27454d8b25008e 0x14603387e300a2 0x4c2e980730545 0x10940cb882b055e)) (q (w 0xd5c277810914a2 0x4066875304ea 0x101420183f30efa 0x2192041c0670fc6) (w 0x2dcc06983210186 0x1ac0ea811f0eaa 0x1cc04d8019003e 0x11c3f18013088a))) (q (q (w 0x9d40138b650ea6 0x60401a409d94ca 0x18041dd829b1296 0x219c160868b0d06) (w 0x614093409f8276 0x59411e85ff033e 0x46c12a815f02ee 0x236c2518167164a)) (q (w 0x2c611088650aae 0xc4415805b00d5 0x2bc17484250eaa 0x1ec04c80950212) (w 0x29441f88b251296 0x4ec04f8867076a 0x20c04e82af0162 0x1fc43a98047071e)))))) (q (q (q (q (q (w 0x1fe43be8001019a 0x9c5b2805104e2 0x100c1f98a6504ea 0xda420282210266) (w 0x16e03387e30172 0xd430081810535 0x5541bc894b0cf6 0x27422b82af10ce)) (q (w 0x3345b28753008e 0x7b201ac2210efa 0x2f443387550332 0xc7c01a835702aa) (w 0x4cc1b4805b0616 0x100c20280ad0172 0x43a987e3071e 0x9c43fc877d16ca))) (q (q (w 0xd6033805114ca 0x190c1bf816301f1 0x68408881550446 0x4ac0c185770116) (w 0x21c5928197040e 0x1fc416b83ed00f6 0x19c3be8001019a 0xb04531804a80b7)) (q (w 0x19cc21286831056 0x219c0aa8379044a 0xd841b4805b08ae 0xc2c194831f011a) (w 0x11c13a87e3071e 0x40668b650ea6 0xd403380510efa 0x115c46c88668097)))) (q (q (q (w 0x4e40098369055e 0x17c0078093011a 0x1543aa803100ba 0x1214345860d0112) (w 0x252c050882b084a 0x3345b28753008e 0x14413887f90efa 0x2c945328275004e)) (q (w 0x1c03387e31536 0xed41f7807b0002 0x16e025803507d6 0xa640cc833b09b9) (w 0x2dcc16080ed0eaa 0x16c08d82e90d12 0x1df400080cd0ea6 0x1f8c54d8b2500a2))) (q (q (w 0xed41f7807b00ce 0x16e025803507d6 0x1374110845903f5 0x66419d837701ae) (w 0x2dcc16080ed0eaa 0x44c17486890dce 0xed402d82cd0236 0x1c1f783eb00f6)) (q (w 0x1df400080cd0ea6 0x2d940288a6504e2 0xd40258a9b164a 0x12c1e180670fc6) (w 0x264a01ac001006a 0x1ec1dc83f7030a 0x121403c80d90442 0x10842f285e700b2))))) (q (q (q (q (w 0x12e34885ff0ea6 0xed41f68087032d 0x1df402387e3090a 0x340fb806a80b7) (w 0x16c212882b0192 0x4c06e82af0032 0x406687530fc6 0x299413a80270efa)) (q (w 0x4c4110405b80ce 0x11c02d85e70096 0x3343f887990ea6 0x12e033877d0002) (w 0x1a0c08c85e706ad 0xf2c1828b650096 0x9d43f1807507fe 0x252c0ac404b80ce))) (q (q (w 0x21c1578549060e 0x11e4009882b07c2 0x12c003841305de 0xc141ff80750762) (w 0x1d4c02880350602 0x19c00087e304ea 0xe743364035871e 0x12e25183f7027e)) (q (w 0x3e410e816304ed 0xa3c0fe821701fe 0x13c0258221060e 0x1af43218a1301b2) (w 0x1a24348890f125a 0x46c1dd81010222 0x21c2128b25059a 0xbbc23c882b00f6)))) (q (q (q (w 0x9d41b9838f0826 0xf2c0478753008e 0x1fc43cc88650612 0x1fe43be8001019a) (w 0x1f8c1d280b90782 0xd40338a650756 0x8cc0a5803e8097 0x137402a8b250576)) (q (w 0xfac03d80870616 0xed41dc86ed07da 0x5e4036833b055e 0x178c41584251426) (w 0x299402b8753008e 0x1e6413a87e300ea 0xe7c3be8001019a 0x15d408d86890bfe))) (q (q (w 0x284a01fc06710ca 0x1d4c415806f148e 0x4a027c8650aea 0x137c0be804f02ba) (w 0x65c2868183055e 0x8842ab84a3164a 0x46c35e8689007e 0x1fe402585750072)) (q (w 0xe3c000877d019a 0xea41d5804706e6 0x219413a830900ea 0x29941d280b90782) (w 0xfe03380350fc6 0x174c1f0802100fd 0x137c2a4882b02ba 0xfdc286819102d6))))))))) (q (q (q (q (q (q (q (w 0x5a435e86e108a2 0x14a422384a30202 0x1d453282210aae 0x1dd43c382750fc6) (w 0x864328833021a 0x12941928a4d14b1 0x99427580d902de 0xb2434886e709be)) (q (w 0x15f43c3811b0226 0x2ec04384788097 0x12a027c5790aea 0x842f1882b085a) (w 0xf2c047810d1066 0x1f8c1e08865009e 0xea418480b9007e 0x299402383a50756))) (q (q (w 0xe3c03380010fc6 0x15c40bc4021806a 0x9540fe8152806b 0x10842b880b5006a) (w 0x117c4224035856e 0x9d453280eb03aa 0xd40318447007f 0x8842b88753056e)) (q (w 0x9d40ae882b10ca 0xcec22f8388806b 0x12e08d8689089e 0x8421080350efa) (w 0x15c40008753008e 0xd603388650442 0xabc36c82910ab5 0x137c0d285d30bf2)))) (q (q (q (w 0x14342a4826304d6 0x1184251888f02ce 0x114441585e50ff2 0x1b8422984250846) (w 0x2c94080804b0d7a 0x1e643f880cd03be 0x1d4c02380210efa 0x219411085710002)) (q (w 0xfa01ac03500ce 0x1d5201fc82b056e 0x17944198045082e 0x18c5928447007e) (w 0x44c32186e7021a 0x15c402380210222 0xd403388650442 0xd4007835a806b))) (q (q (w 0x19c0108a6504ea 0x1f8a01ac0670fc6 0xe7c52c403f80ce 0x88441580cf09be) (w 0x11603380010ea6 0xab4298828d02b1 0x1b2c4e8886708b6 0x114110854b0776)) (q (w 0xd45b288651056 0x134c02380010ea6 0x17e4097404580ce 0x50c298854f0a9a) (w 0xc3454d8b25040e 0x138c2728a3b0616 0x1b9c251887308b6 0xcfc267846f0226))))) (q (q (q (q (w 0x137c50a404b88b6 0x128c025886714b2 0x1af41108753073e 0xeec36589d10072) (w 0x11c2698b6510ca 0x40338035007e 0x19201cc0671066 0xdc4168801d023e)) (q (w 0x60426f8755095a 0x116c19f82ad099e 0x2d943a9804710ce 0xbe13a8a65005e) (w 0x57401784fb14b1 0x179401c84030172 0x21941dd89d1008a 0x41cf84d304ea))) (q (q (w 0xfc01a802100ce 0x13ec27b85e8805f 0x3aa01cc34d06e2 0x18c1b7844703aa) (w 0x3b43be82af0156 0x219c19f82a50882 0x46c34480b90072 0x9c11088650ae2)) (q (w 0x11fc024403994ca 0x11b40b880190216 0xcbc053806900c2 0xed401c83ef063e) (w 0x11c00380211166 0x9c5b280010ea6 0xbc13a8035007e 0x1d5201cc06714ca)))) (q (q (q (w 0x75408f8031050a 0x1cc049806900c2 0x10940364045804e 0x21942b88753076a) (w 0x28b2025c82b0442 0x3c064804b0132 0x2ac00c8061001a 0x2c9402280dd01ca)) (q (w 0x21940138039010e 0x19c13a802114ca 0xfc0178001000e 0x3c409a402f806a) (w 0xd6013801305fa 0xe604380451649 0x1a403080190091 0xe41f7403f804e))) (q (q (w 0x117c00c831f01ba 0x3c013840510ca 0x1f8c13a85e3007e 0x19c010802f14ca) (w 0x74c0fc80348073 0x2a6c1f7815b0126 0x1244f0801f063e 0x34007803900ca)) (q (w 0x1f8c2028001007e 0x9d401385e30bce 0x19c010802f14ca 0xf6c04b84ba8073) (w 0xd6c0468059001a 0xe445380090052 0x101453282750002 0x179c03380210fc6)))))) (q (q (q (q (q (w 0x1b82004c02f0bc6 0x147c25085890202 0x17a40f9856f07e6 0xa6110882b0a96) (w 0x4c433c86890351 0x20ac0a88220805f 0x8bc19684808073 0x1160438a9b0502)) (q (w 0x179c148804b964a 0x57421080470072 0x41e0800708c6 0x2d403382750012) (w 0x20ac02382b70ea6 0xf04003846302ba 0x19c13a80090002 0xcec19288708073))) (q (q (w 0x19e42a884db02de 0x4240be84df09d6 0x794164811b02b2 0xadc0a882070aee) (w 0x20cc06388670096 0x1e1c0a882210bce 0x11c04782b70072 0x20ac2108b650ea6)) (q (w 0xf04003846302ba 0x19c13a80090002 0x137c193850c8073 0x1e419e89bd02de) (w 0x5f434486bd076e 0x46c080806d0212 0x11459285770306 0x17a4419837b0afa)))) (q (q (q (w 0x2d943a98047011e 0x1c231815d0842 0x406687f104ea 0xf0401c80670efa) (w 0x2fcc02a40458012 0x1b401d85ff076a 0x8841ab81450262 0xee3f887990efa)) (q (w 0x33401d85e70089 0x108400380390efa 0xf045b280010ea6 0xd201cc0670012) (w 0x29400982310192 0x9f41f682d700ea 0x9d40108001010e 0xd601c806714ca))) (q (q (w 0x4c05582af0521 0x1734070403b81ba 0xfc00e801906e2 0x2341f6809300c2) (w 0x9c010807505ae 0xe40338a6504ea 0xec004800108c6 0x11c0008035164a)) (q (w 0x19c5328275004e 0x1a0405140358072 0x192c0f987548077 0xdc426f81b5008b) (w 0x8c4052803b011a 0x324085833f046e 0x3400781af10ce 0xabc030806509a2))))) (q (q (q (q (w 0x4c0558019003e 0x11c01080dd0102 0xf045b280010ea6 0x299413a80270012) (w 0x4e01a803900ce 0x219c06f83970641 0x3243aa84d103ee 0xc400e801b0142)) (q (w 0x18401f81d5023e 0x21c0498b2500d2 0x43a980470042 0x9c00483c116ca) (w 0x1cc01a803914ca 0x7e03382750026 0x340348171014d 0x6cc2388064806b))) (q (q (w 0xd4064810b01e2 0x7c1f78319011a 0x299401380090042 0x4c03a80730072) (w 0x12b200fc06704ea 0x3c085808d0362 0x640308065001a 0x1cc03a801f088a)) (q (w 0x299401380390026 0x4e010806704ea 0x111407280190899 0x58200fca6504ea) (w 0x1df405e8397072a 0x11bc15b892d076e 0x5441dd806d067e 0x2ac3aa802f02da)))) (q (q (q (w 0xfc406d80290616 0x108453280990136 0x2d941ff808d06da 0x20ac2a582a9006e) (w 0x15bc13a840302ba 0xb2017c4050442 0x3340bf81450016 0xadc185877d0f32)) (q (w 0x5441f8846f0bfe 0x36c04a816d0262 0xc402180190eaa 0xcc2b7802f00c2) (w 0xdc4158b65000e 0x7c21082a902ba 0x100c1ff80090042 0x8840008753008e))) (q (q (w 0x299413a8027080a 0x20aa005c0670026 0x9d4210815d1266 0x13ec15f8866803f) (w 0xdc41b7804909be 0xeec4e8892d003e 0x9d401380470ade 0x75416c401f94ca)) (q (w 0xdc41b7886709be 0x1d5400f800709a2 0x6c021801916ca 0x84018845f003a) (w 0x43a980470012 0x8841ff8403011a 0x299413a8027080a 0x2c15780670026))))))) (q (q (q (q (q (q (w 0x137c02285008033 0x219c0558371067e 0x1c00a82fd0102 0x299413a80270ea6) (w 0x137c067401596ca 0x9c0408370805f 0x1d52019ca6504ea 0xaa406a8029003e)) (q (w 0x20ac00a802f0066 0x26404d81af0192 0x1840328b65001a 0x2c15780190566) (w 0x1d4c0468221004e 0x101413a8a65008e 0x400983ff0806 0x2423d802100ce))) (q (q (w 0x102000c0670fc6 0xc0c2d380110872 0x72c11d873b017e 0x2600087e3083e) (w 0x141c296833700ed 0x426c8861022e 0x132004c009010a 0x2600080090606)) (q (w 0xc0c2d680710b09 0x16c427888668017 0x2c13a804708aa 0x1322000c0010012) (w 0x4dc00784c7003a 0x1f8c06280110736 0x260008a6504ea 0x244013800701c1)))) (q (q (q (w 0x2cc2005c0010182 0x3e00082750182 0x183c178807d0241 0x189407a80f90006) (w 0x61c18786430c46 0xb4088819f024a 0x51c2bc82850386 0x13443aa803110ca)) (q (w 0x1f8c0478203004a 0x9d4013805701a2 0x3f2001c4c114ca 0xfac43283b50af2) (w 0x18413883290196 0xd3400e80b9011a 0x3c0fe80030676 0x20ac08585a5001a))) (q (q (w 0xb3c16582c716ca 0x1f8c145800b0122 0x299401380090ea6 0x3041df8b250336) (w 0x245a001c00104ea 0x1c16583530ab2 0x1d420983d701b6 0x243f1819b0006)) (q (w 0x9d401380010182 0xc64432400394ca 0x2e404682850672 0x1a41b881d502ea) (w 0x48c5928003021e 0x1d401882030eaa 0xb1c085800d07ae 0x117c00384450596))))) (q (q (q (q (w 0x9c0608009004a 0x29943f1800104ea 0x19cc49688528017 0x1404005838f01de) (w 0xc4338753031a 0xb2c1578b650062 0x1c22282cf1056 0x304004802508be)) (q (w 0x9d40008a65004e 0x9c40fb80688017 0x1d4085800d0016 0x11141eb82cb058e) (w 0x1f8c012845f000e 0x9c00080c10012 0x36a005ca6504ea 0x20aa007c073058e))) (q (q (w 0xabc167842d1336 0xcfc0a68445007a 0x1d41848b65000e 0x5c41c7818d0152) (w 0x260c03081d503ee 0x6c3aa810b001a 0x1d4c0be818f032a 0x3c00188670012)) (q (w 0x9d40608a65004e 0x2a2008c0010fc6 0xd140b8830900ea 0x4e006806100be) (w 0x1d400b83150119 0x38406d802b000e 0x74009810b0596 0xc00780110016)))) (q (q (q (w 0x400480c1004e 0xe53282750fc6 0xb2c060818f0555 0x2003c2750002) (w 0x7dc12640098556 0xf4c01787528017 0x63407d88670282 0x101405c82210016)) (q (w 0x3406080030806 0x29943f180070216 0x4167882b055e 0x13b4001400b84ea) (w 0x4600082750182 0x44009c08704f9 0x1f8c53280070216 0x30400780090016))) (q (q (w 0x2600087e304ea 0x20ac43282a108c5 0x15dc0ab812d028e 0x41988013164a) (w 0xc53282750fc6 0x15dc592400b871e 0xa7c4158b6f025a 0x2341b38445059e)) (q (w 0x2a40c680750016 0x7540fb8171071e 0x1d54433829d00c2 0x66c011801b1306) (w 0x34004817d032a 0x4060800f0216 0xc53282750fc6 0x9d45328027000e)))))) (w 0xc082823a8007 0x2dc02940078002 0x140008003000e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h48 h55 h67 h69 h95 h96 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1239,Z2257,Z3339⟩,⟨(R Z534 u43 43),Z1430,Z2598,Z3733⟩,⟨(R u48 (R u16 Z781 16) 48),(R u98 Z1736 98),Z2801,Z3880⟩,⟨Z1038,Z1985,Z3075,Z3969⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4113,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1297 18),Z2329,Z3517⟩,⟨(R Z612 u80 80),Z1479,Z2647,Z3784⟩,⟨(R u16 Z798 16),(R (R Z1796 u67 67) u97 97),Z2912,(R Z3907 u43 43)⟩,⟨(R u18 Z1081 18),(R u48 Z2031 48),(R u63 Z3125 63),Z3997⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4131,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1350,(R Z2377 u112 112),Z3577⟩,⟨(R u69 Z652 69),Z1513,Z2700,Z3828⟩,⟨Z924,(R Z1875 u5 5),(R (R Z2959 u123 123) u125 125),Z3928⟩,⟨(R Z1154 u55 55),Z2096,(R Z3200 u64 64),(R Z4039 u43 43)⟩⟩,⟨⟨⟨(R Z401 u80 80),Z4163,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1395,Z2513,Z3633⟩,⟨(R Z721 u80 80),(R u63 Z1566 63),Z2755,Z3858⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),Z2995,(R Z3950 u43 43)⟩,⟨Z1191,Z2166,(R (R u63 (R Z3247 u55 55) 63) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1251,Z2283,Z3445⟩,⟨Z557,(R Z1446 u96 96),(R Z2615 u55 55),Z3739⟩,⟨(R u16 Z785 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2875,Z3884⟩,⟨Z1051,(R (R Z2008 u111 111) u119 119),(R Z3092 u64 64),Z3974⟩⟩,⟨⟨⟨(R u69 Z277 69),(R Z4118 u43 43),(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1316 82),Z2339,Z3536⟩,⟨(R Z617 u80 80),(R (R Z1496 u95 95) u125 125),Z2655,Z3792⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2921,Z3913⟩,⟨(R u82 Z1103 82),Z2044,(R u63 Z3135 63),Z4018⟩⟩,⟨⟨⟨Z335,Z4144,Z335,Z335⟩,Z1366,(R u63 (R u48 Z2390 48) 63),Z3591⟩,⟨(R u69 Z659 69),Z1533,Z2708,Z3833⟩,⟨Z936,Z1886,Z2965,Z3935⟩,⟨(R Z1176 u95 95),(R (R Z2115 u73 73) u97 97),(R u128 Z3216 128),Z4046⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4167,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1401,(R (R Z2539 u81 81) u97 97),Z3644⟩,⟨(R u16 Z729 16),(R u63 Z1572 63),Z2762,Z3862⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3015,Z3955⟩,⟨Z1202,Z2211,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4101,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1265,Z2300,Z3488⟩,⟨(R u16 Z572 16),Z1455,Z2623,Z3762⟩,⟨(R u48 (R u16 Z790 16) 48),(R Z1768 u43 43),(R (R Z2883 u55 55) u64 64),Z3896⟩,⟨Z1058,(R u48 Z2013 48),(R u128 Z3108 128),Z3978⟩⟩,⟨⟨⟨Z300,(R Z4122 u43 43),Z300,Z300⟩,(R u82 Z1325 82),Z2361,Z3542⟩,⟨Z628,Z1501,Z2678,Z3806⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2934,Z3917⟩,⟨(R u82 Z1115 82),(R Z2058 u112 112),(R u63 Z3139 63),(R Z4023 u43 43)⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4154,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1375,(R u48 (R u16 Z2448 16) 48),Z3613⟩,⟨Z671,Z1545,(R Z2722 u55 55),Z3840⟩,⟨Z950,(R u69 Z1893 69),Z2971,Z3939⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3222,(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z424 1),Z1412,(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨(R (R Z772 u80 80) u111 111),(R u16 Z1623 16),Z2776,Z3868⟩,⟨(R u82 Z1007 82),Z1955,(R u63 Z3023 63),Z3959⟩,⟨Z1215,(R (R Z2222 u111 111) u123 123),Z3321,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4108,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1285 u73 73) u81 81),(R Z2324 u111 111),Z3495⟩,⟨Z600,Z1470,(R (R Z2642 u119 119) u123 123),Z3767⟩,⟨(R u16 Z794 16),Z1780,(R u128 Z2902 128),Z3902⟩,⟨(R u69 Z1065 69),(R u48 Z2020 48),(R u128 Z3114 128),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z317,Z4127,Z317,Z317⟩,Z1341,Z2365,Z3560⟩,⟨(R Z639 u5 5),Z1506,Z2682,Z3816⟩,⟨(R u82 Z914 82),Z1850,Z2946,Z3923⟩,⟨Z1130,Z2083,Z3194,Z4034⟩⟩,⟨⟨⟨(R u16 Z362 16),Z4158,(R u16 Z362 16),(R u16 Z362 16)⟩,(R Z1391 u123 123),Z2488,Z3617⟩,⟨Z716,(R u63 Z1557 63),(R (R Z2748 u119 119) u125 125),Z3849⟩,⟨(R (R Z966 u67 67) u81 81),Z1905,Z2989,Z3945⟩,⟨Z1186,(R u98 Z2157 98),(R u63 Z3240 63),Z4055⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1423,(R u98 (R u82 Z2587 82) 98),Z3686⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2783,Z3876⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),(R u63 Z3036 63),Z3964⟩,⟨(R Z1230 u96 96),(R u48 Z2242 48),Z3328,(R Z4075 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4081 u43 43),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1242,Z2258,Z3341⟩,⟨Z544,Z1436,Z2602,Z3735⟩,⟨(R u16 Z782 16),(R u98 Z1737 98),Z2805,Z3881⟩,⟨(R Z1044 u5 5),Z1991,Z3079,(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4114 u43 43),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1299 18),(R u48 Z2330 48),Z3521⟩,⟨(R Z613 u80 80),Z1490,Z2652,Z3787⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2914,Z3908⟩,⟨(R u18 Z1083 18),Z2040,(R u63 Z3126 63),Z4005⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4132,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1356,(R Z2378 u112 112),Z3579⟩,⟨(R u69 Z653 69),Z1515,Z2705,Z3829⟩,⟨Z926,Z1880,(R (R Z2960 u123 123) u125 125),(R Z3929 u43 43)⟩,⟨(R Z1155 u55 55),Z2102,(R Z3201 u64 64),Z4040⟩⟩,⟨⟨⟨Z402,Z4164,Z402,Z402⟩,Z1398,Z2525,Z3635⟩,⟨Z722,(R u63 Z1568 63),Z2756,Z3859⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2997,Z3951⟩,⟨Z1192,Z2198,(R u128 (R u127 Z3291 127) 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1259,Z2294,Z3465⟩,⟨(R (R Z559 u67 67) u73 73),Z1447,(R Z2616 u55 55),Z3741⟩,⟨(R u48 (R u16 Z786 16) 48),Z1746,Z2878,Z3885⟩,⟨(R u69 Z1052 69),(R (R Z2009 u111 111) u119 119),(R Z3093 u64 64),Z3975⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4119 u43 43),(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1319 82),(R u48 Z2341 48),Z3538⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2656,Z3800⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2922,Z3914⟩,⟨(R u82 Z1107 82),Z2047,(R u63 Z3136 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z336,Z4146,Z336,Z336⟩,Z1367,(R u63 (R u48 Z2392 48) 63),Z3594⟩,⟨Z660,Z1534,Z2709,Z3835⟩,⟨Z937,(R u69 Z1887 69),Z2966,Z3936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,(R u128 Z3217 128),Z4047⟩⟩,⟨⟨(R u1 Z420 1),Z1403,(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨Z735,(R u63 Z1573 63),Z2767,Z3863⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z3016,Z3956⟩,⟨Z1211,(R (R Z2217 u111 111) u123 123),Z3317,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4103 u43 43),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1268,Z2302,Z3489⟩,⟨Z593,Z1456,Z2630,Z3763⟩,⟨(R u16 Z791 16),(R Z1770 u43 43),(R (R Z2884 u55 55) u64 64),Z3897⟩,⟨(R u69 Z1059 69),Z2014,(R u128 Z3109 128),Z3979⟩⟩,⟨⟨⟨Z308,(R Z4123 u43 43),Z308,Z308⟩,(R u82 Z1328 82),Z2362,Z3543⟩,⟨Z630,Z1502,Z2679,Z3808⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2935,Z3918⟩,⟨(R u82 Z1120 82),(R Z2063 u112 112),(R u63 Z3140 63),Z4024⟩⟩,⟨⟨⟨Z346,Z4155,Z346,Z346⟩,Z1381,(R u48 (R u16 Z2450 16) 48),Z3614⟩,⟨Z704,Z1546,(R Z2724 u55 55),Z3841⟩,⟨Z952,(R u69 Z1894 69),Z2972,Z3940⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),(R Z3228 u125 125),Z4051⟩⟩,⟨⟨Z497,Z1413,(R u98 (R u82 Z2577 82) 98),Z3682⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1628 u64 64),Z2778,Z3873⟩,⟨(R u82 Z1008 82),Z1958,(R u63 Z3025 63),Z3960⟩,⟨Z1218,Z2223,Z3324,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4109,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z606,Z1471,(R Z2644 u123 123),Z3771⟩,⟨(R u48 (R u16 Z795 16) 48),Z1789,(R u128 Z2903 128),(R Z3903 u96 96)⟩,⟨(R u69 Z1069 69),Z2021,(R u128 Z3115 128),Z3989⟩⟩,⟨⟨⟨Z318,Z4128,Z318,Z318⟩,Z1343,Z2374,Z3561⟩,⟨(R u69 Z646 69),Z1507,Z2696,Z3823⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,Z2947,Z3924⟩,⟨Z1141,(R Z2088 u43 43),Z3195,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z395,Z4159,Z395,Z395⟩,(R (R Z1392 u95 95) u123 123),Z2499,Z3619⟩,⟨(R Z718 u80 80),(R u63 Z1560 63),(R (R Z2750 u119 119) u125 125),Z3852⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1906 34),Z2990,(R Z3946 u96 96)⟩,⟨Z1187,(R u98 Z2160 98),(R u63 Z3242 63),Z4058⟩⟩,⟨⟨Z512,Z1424,Z2594,Z3688⟩,⟨(R u16 Z778 16),(R u34 (R u1 Z1669 1) 34),Z2787,Z3877⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),(R Z3042 u43 43),Z3965⟩,⟨(R Z1234 u96 96),(R Z2247 u43 43),Z3333,(R Z4076 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1247,Z2259,Z3385⟩,⟨Z545,Z1440,Z2608,Z3737⟩,⟨(R u16 Z783 16),(R u98 Z1739 98),Z2859,Z3882⟩,⟨(R Z1046 u5 5),Z1997,Z3085,Z3971⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4116 u43 43),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1303 18),(R u48 Z2332 48),Z3524⟩,⟨(R Z614 u80 80),(R Z1494 u95 95),Z2653,Z3789⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2917,Z3911⟩,⟨(R u18 Z1089 18),Z2041,(R u63 Z3127 63),Z4007⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4142,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1363,(R Z2379 u112 112),Z3582⟩,⟨Z654,Z1516,Z2706,Z3830⟩,⟨Z934,Z1881,(R (R Z2961 u123 123) u125 125),Z3930⟩,⟨Z1156,(R (R Z2112 u73 73) u97 97),(R u128 Z3214 128),Z4044⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4165,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1399,(R (R Z2537 u81 81) u97 97),Z3639⟩,⟨(R Z723 u80 80),(R u63 Z1569 63),Z2757,Z3860⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z2998,Z3953⟩,⟨Z1197,Z2200,(R u128 (R u127 Z3292 127) 128),Z4063⟩⟩⟩,⟨⟨⟨⟨Z184,Z4095,Z184,Z184⟩,Z1260,Z2297,Z3467⟩,⟨(R (R Z562 u67 67) u73 73),Z1452,(R Z2619 u55 55),Z3756⟩,⟨(R u48 (R u16 Z787 16) 48),Z1752,(R (R Z2880 u55 55) u64 64),Z3886⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),(R Z3094 u64 64),Z3976⟩⟩,⟨⟨⟨Z287,(R Z4120 u43 43),Z287,Z287⟩,(R u82 Z1322 82),(R u48 Z2343 48),Z3539⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2665,Z3801⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2927,Z3915⟩,⟨(R u82 Z1109 82),Z2053,(R u63 Z3137 63),Z4020⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4150,(R u69 Z340 69),(R u69 Z340 69)⟩,Z1369,(R u63 Z2396 63),Z3595⟩,⟨(R u69 Z664 69),Z1535,Z2719,Z3837⟩,⟨Z941,(R u69 Z1888 69),Z2968,Z3937⟩,⟨(R Z1178 u119 119),(R u34 Z2131 34),(R u128 Z3218 128),Z4048⟩⟩,⟨⟨(R u1 Z421 1),Z1404,(R u34 (R u18 Z2557 18) 34),Z3661⟩,⟨Z750,(R u16 Z1618 16),Z2768,Z3864⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z3017,Z3957⟩,⟨Z1212,(R (R Z2219 u111 111) u123 123),Z3318,(R (R Z4068 u43 43) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4104,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1274,Z2307,Z3491⟩,⟨Z595,Z1464,Z2636,Z3764⟩,⟨(R u48 (R u16 Z792 16) 48),Z1777,(R u128 Z2896 128),Z3900⟩,⟨(R u69 Z1063 69),(R u48 Z2016 48),(R u128 Z3110 128),Z3980⟩⟩,⟨⟨⟨Z309,Z4125,Z309,Z309⟩,(R u82 Z1329 82),Z2363,Z3553⟩,⟨Z634,Z1503,Z2680,Z3810⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2936,Z3919⟩,⟨(R u82 Z1121 82),Z2064,Z3177,Z4030⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4156,(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R Z1389 u95 95) u123 123),(R u48 (R u16 Z2453 16) 48),Z3615⟩,⟨Z707,(R Z1548 u96 96),(R Z2726 u55 55),Z3847⟩,⟨Z961,(R u69 Z1898 69),Z2977,Z3943⟩,⟨Z1182,(R u98 Z2152 98),(R u63 Z3237 63),Z4053⟩⟩,⟨⟨Z498,Z1415,(R u98 (R u82 Z2583 82) 98),Z3683⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2781,Z3874⟩,⟨(R u82 Z1009 82),Z1959,(R u63 Z3029 63),Z3961⟩,⟨Z1224,(R u48 Z2235 48),Z3325,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4110,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1288,(R (R Z2326 u111 111) u125 125),Z3505⟩,⟨Z607,Z1473,(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨(R u48 (R u16 Z796 16) 48),(R (R Z1794 u67 67) u97 97),Z2904,Z3904⟩,⟨Z1076,(R u48 Z2025 48),Z3117,Z3993⟩⟩,⟨⟨⟨Z320,Z4129,Z320,Z320⟩,Z1344,Z2375,Z3572⟩,⟨Z647,Z1509,Z2697,Z3826⟩,⟨Z917,Z1854,Z2948,(R Z3925 u96 96)⟩,⟨(R Z1151 u55 55),Z2091,(R Z3198 u64 64),Z4036⟩⟩,⟨⟨⟨Z398,Z4160,Z398,Z398⟩,(R (R Z1393 u95 95) u123 123),Z2511,Z3620⟩,⟨(R Z719 u80 80),(R u63 Z1562 63),(R (R Z2752 u119 119) u125 125),Z3854⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1917 34),Z2992,Z3947⟩,⟨Z1189,(R u98 Z2161 98),(R u63 Z3243 63),Z4059⟩⟩,⟨⟨Z524,Z1428,Z2596,Z3697⟩,⟨(R u16 Z779 16),(R u34 (R Z1729 u2 2) 34),Z2788,Z3878⟩,⟨Z1023,(R Z1983 u55 55),Z3071,(R Z3966 u96 96)⟩,⟨Z1235,Z2252,Z3335,(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4087,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1248,(R Z2275 u112 112),Z3422⟩,⟨Z548,(R Z1442 u96 96),Z2609,Z3738⟩,⟨(R u48 (R u16 Z784 16) 48),(R u98 Z1740 98),Z2872,Z3883⟩,⟨(R Z1048 u5 5),(R (R Z2005 u111 111) u119 119),Z3086,Z3973⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4117 u43 43),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u18 Z1306 18),(R u48 Z2333 48),Z3525⟩,⟨(R Z616 u80 80),(R (R Z1495 u95 95) u125 125),Z2654,Z3791⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2919,Z3912⟩,⟨(R u18 Z1094 18),Z2043,(R u63 Z3128 63),Z4017⟩⟩,⟨⟨⟨Z334,Z4143,Z334,Z334⟩,Z1364,(R u63 (R u48 Z2385 48) 63),Z3589⟩,⟨(R u69 Z658 69),Z1532,Z2707,Z3832⟩,⟨Z935,(R u69 Z1882 69),(R (R Z2964 u123 123) u125 125),Z3934⟩,⟨Z1161,(R (R Z2114 u73 73) u97 97),(R u128 Z3215 128),Z4045⟩⟩,⟨⟨⟨(R Z404 u80 80),Z4166,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1400,(R (R Z2538 u81 81) u97 97),Z3641⟩,⟨Z724,(R u63 Z1571 63),Z2761,Z3861⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),Z3001,Z3954⟩,⟨Z1200,Z2205,(R u128 (R u127 Z3295 127) 128),Z4064⟩⟩⟩,⟨⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z1262,Z2299,Z3473⟩,⟨Z565,Z1454,(R Z2620 u55 55),Z3758⟩,⟨(R u16 Z789 16),Z1765,(R (R Z2881 u55 55) u64 64),Z3895⟩,⟨(R u69 Z1057 69),Z2011,(R Z3096 u64 64),Z3977⟩⟩,⟨⟨⟨Z288,(R Z4121 u43 43),Z288,Z288⟩,(R u82 Z1323 82),(R u48 Z2345 48),Z3540⟩,⟨Z622,Z1500,Z2671,Z3803⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2933,Z3916⟩,⟨(R u82 Z1113 82),Z2056,(R u63 Z3138 63),Z4022⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4153,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1370,(R u63 Z2398 63),Z3596⟩,⟨(R Z667 u73 73),Z1536,(R Z2721 u55 55),Z3839⟩,⟨Z948,Z1892,Z2969,Z3938⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),(R u128 Z3219 128),Z4049⟩⟩,⟨⟨(R u1 Z423 1),Z1407,(R u34 (R u18 Z2560 18) 34),Z3665⟩,⟨(R (R Z771 u80 80) u95 95),(R u16 Z1620 16),Z2773,Z3866⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u63 Z3019 63),Z3958⟩,⟨Z1214,(R (R Z2221 u111 111) u123 123),Z3319,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4107,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z599,Z1469,(R (R Z2641 u119 119) u123 123),Z3765⟩,⟨(R u48 (R u16 Z793 16) 48),Z1778,(R u128 Z2900 128),Z3901⟩,⟨Z1064,(R u48 Z2019 48),Z3113,Z3985⟩⟩,⟨⟨⟨Z310,Z4126,Z310,Z310⟩,(R u82 Z1332 82),Z2364,Z3559⟩,⟨Z637,Z1504,Z2681,Z3813⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2938,Z3922⟩,⟨Z1129,Z2070,Z3184,Z4032⟩⟩,⟨⟨⟨Z353,Z4157,Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),(R (R u48 Z2456 48) u64 64),Z3616⟩,⟨Z715,(R Z1552 u96 96),(R (R Z2747 u119 119) u125 125),Z3848⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1899 u97 97),Z2978,Z3944⟩,⟨Z1184,(R u98 Z2154 98),(R u63 Z3239 63),(R Z4054 u43 43)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1420,(R u98 (R u82 Z2586 82) 98),Z3684⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2782,Z3875⟩,⟨(R u82 Z1010 82),Z1971,(R u63 Z3031 63),Z3963⟩,⟨Z1227,(R u48 Z2240 48),Z3327,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4112,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨Z611,Z1478,(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨(R u48 (R u16 Z797 16) 48),(R (R Z1795 u67 67) u97 97),(R Z2908 u119 119),Z3906⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),(R Z3121 u123 123),(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4130,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1345,(R Z2376 u112 112),Z3575⟩,⟨Z648,Z1510,Z2699,Z3827⟩,⟨Z922,Z1866,Z2958,Z3926⟩,⟨(R Z1153 u55 55),Z2093,(R Z3199 u64 64),Z4038⟩⟩,⟨⟨⟨(R Z400 u80 80),Z4161,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1394,Z2512,Z3632⟩,⟨(R Z720 u80 80),(R u63 Z1563 63),Z2753,Z3857⟩,⟨Z970,(R u34 Z1922 34),Z2994,Z3949⟩,⟨Z1190,(R u98 Z2163 98),(R u63 Z3246 63),Z4060⟩⟩,⟨⟨Z529,Z1429,Z2597,Z3726⟩,⟨(R u16 Z780 16),(R u98 Z1735 98),Z2800,Z3879⟩,⟨Z1025,(R Z1984 u55 55),Z3074,Z3967⟩,⟨Z1236,Z2253,Z3337,(R Z4078 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
