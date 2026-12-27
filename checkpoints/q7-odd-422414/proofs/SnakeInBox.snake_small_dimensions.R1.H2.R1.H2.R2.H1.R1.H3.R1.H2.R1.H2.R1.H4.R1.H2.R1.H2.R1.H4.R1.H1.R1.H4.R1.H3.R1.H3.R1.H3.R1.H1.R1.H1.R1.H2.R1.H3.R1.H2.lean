import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2067731 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 868453) (lf 155659) (lf 155659)) (lf 11342766217) (lf 50033618231379) (lf 3277117)) (node (lf 25840603750411) (lf 4094107701) (lf 138553297895628) (lf 3506553)) (node (lf 48929945346069) (lf 1414163272303001642) (lf 1080994217999302828) (lf 136349911810076)) (node (lf 53328528793617) (lf 1679561) (lf 139104664527037) (lf 12214640694))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 14564368533) (lf 3211591)) (node (lf 720655664502898824) (lf 1396146674501828646) (lf 893029) (lf 95667175669776)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 62129722695729) (lf 16107044894)) (node (lf 105563922071696) (lf 7047094345) (lf 3547567) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 3154436111) (lf 48934106505241) (lf 3440987)) (node (lf 10403094675) (lf 66524816023607) (lf 127008761233574) (lf 10200793112)) (node (lf 102814874558603) (lf 139101174472891) (lf 8389566517) (lf 1335392)) (node (lf 1417385) (lf 6241755211) (lf 3391773) (lf 786499))) (node (node (lf 10403045515) (lf 62126769446929) (lf 1810525) (lf 3244397)) (node (lf 47830836387863) (lf 136901614297257) (lf 7315742819) (lf 10469228572)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1693419987324829752) (lf 11677646894)) (node (lf 100617059360903) (lf 14027382927) (lf 3457327) (lf 827482)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5839151123) (lf 3408193)) (node (lf 9731956875) (lf 7852171285) (lf 53332555800657) (lf 3375485)) (node (lf 119307280507029) (lf 103916399648939) (lf 925743) (lf 11677319198)) (node (lf 35736342732817) (lf 1876173) (lf 139104060407996) (lf 131953610063926))) (node (node (lf 10134610055) (lf 12684992683) (lf 1540279456911474758) (lf 3211601)) (node (lf 936836693155233928) (lf 101717107957927) (lf 1941733) (lf 9664225296)) (node (lf 17044376608779) (lf 68723570860061) (lf 16175169768) (lf 12214255651)) (node (lf 352291) (lf 14564270279) (lf 3244301) (lf 12885606464))) (node (node (lf 900812294652502150) (lf 11745443982) (lf 66526963769369) (lf 3318163)) (node (lf 12013756563) (lf 35737953443865) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 51131384569883) (lf 139100906021037) (lf 139104933028053) (lf 868387)) (node (lf 1876141) (lf 7315529805) (lf 3408159) (lf 16643981379))) (node (node (lf 13624500363) (lf 92484965266054652776169490) (lf 53332555816989) (lf 3482023)) (node (lf 47832446984211) (lf 136901614280857) (lf 7181459499) (lf 100066027552796)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 136905574121688) (lf 15369355310)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3359031) (lf 16107044954)))) (node (node (node (node (lf 89070240874630) (lf 15435907174) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 6241820755) (lf 3547567)) (node (lf 11745222795) (lf 16443154611) (lf 1585320401323032608) (lf 3506557)) (node (lf 101715631349909) (lf 846779546229620890) (lf 1648379043383132206) (lf 548894)) (node (lf 53330676293657) (lf 12027736542807803314182) (lf 3227907) (lf 12482797626))) (node (node (lf 13355901063) (lf 15906218125) (lf 1777753) (lf 3359063)) (node (lf 1812111379) (lf 101167352135846) (lf 6913024071) (lf 9664503824)) (node (lf 50031738724379) (lf 68723839311917) (lf 203417436569682) (lf 12885426211)) (node (lf 1400995) (lf 14027399305) (lf 3178773) (lf 15369502784))) (node (node (lf 2885787659) (lf 35737416622121) (lf 136354006204616) (lf 3490145)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 136904835915977) (lf 10201284632)) (node (lf 88521223397525) (lf 106115557073053) (lf 1135043461982748852) (lf 16643981347)) (node (lf 30239724199943) (lf 7315496973) (lf 3522847) (lf 827478))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 68725987057741) (lf 3506547)) (node (lf 47832446984199) (lf 136901614182553) (lf 68727060930637) (lf 10469687324)) (node (lf 18144022470681) (lf 12953551008) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 3288670247) (lf 12396716465226405969936) (lf 3522871) (lf 1876064)))) (node (node (node (node (lf 4764803079) (lf 16107044970) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 7852433429) (lf 3260741)) (node (lf 82208726765350394861289480) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 7584194609) (lf 827422)) (node (lf 106113677893777) (lf 1646665) (lf 3416479) (lf 12483076154))) (node (node (lf 40133852274697) (lf 3288719399) (lf 53332287348809) (lf 3539287)) (node (lf 3422773267) (lf 1515577) (lf 127558852821190) (lf 131951059927056)) (node (lf 50029859659787) (lf 95509714816837451367415836) (lf 2007157) (lf 1335382)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 3424537) (lf 136352327729216))) (node (node (lf 5033385995) (lf 35737416605713) (lf 1558296054712647754) (lf 3195235)) (node (lf 1237015) (lf 106115288719529) (lf 136904835670185) (lf 10201415704)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 66528305946681) (lf 100067235512366)) (node (lf 96218610196615) (lf 14027432077) (lf 3260709) (lf 16107044950))) (node (node (lf 1171471) (lf 3825639475) (lf 105181121517887267174711324) (lf 3375481)) (node (lf 100065759912082) (lf 9150449853405299277976) (lf 139104396091597) (lf 15369207836)) (node (lf 18144022437905) (lf 680003) (lf 1711436585663037500) (lf 12214362166)) (node (lf 7046832169) (lf 14027399313) (lf 3391803) (lf 16643981408))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876074) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 6107603027) (lf 3309885)) (node (lf 25840603750407) (lf 3825639445) (lf 121510263619740) (lf 3539321)) (node (lf 84628054252200188107210772) (lf 1414163272303001626) (lf 1135037413527748780) (lf 138548935098396)) (node (lf 53330676293663) (lf 1745097) (lf 139104597410012) (lf 15369420854))) (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (lf 4094009357) (lf 16443482325) (lf 3342663)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 958565) (lf 100065222246416)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 62129454063665) (lf 16643981342)) (node (lf 105563922038928) (lf 5436416009) (lf 3383707) (lf 136351925076026))) (node (node (lf 92919001391241) (lf 11142049619144025096206) (lf 66526426882073) (lf 3490139)) (node (lf 12013707411) (lf 66524279136281) (lf 1908841) (lf 10939990040)) (node (lf 85772310036618) (lf 103916399665309) (lf 68727597867093) (lf 1876131)) (node (lf 1482921) (lf 7315497035) (lf 3490077) (lf 15435874371))) (node (node (lf 11476787339) (lf 1466419) (lf 53332555817045) (lf 3309933)) (node (lf 47832447000599) (lf 136901614297241) (lf 7315742795) (lf 10469269532)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 136905641238745) (lf 11677679662)) (node (lf 127005875364007) (lf 1712271) (lf 3522863) (lf 1876058)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 102157552558725185994768402) (lf 3440961)) (node (lf 96216999387271) (lf 12416622771) (lf 53332555800609) (lf 3391869)) (node (lf 101715631349911) (lf 103916399648923) (lf 876647) (lf 12214255646)) (node (lf 53328528777233) (lf 1876181) (lf 1139544861982818492) (lf 136351656640566))) (node (node (lf 11208351879) (lf 11611234445) (lf 1540279456911474710) (lf 3244369)) (node (lf 936836693155217544) (lf 101717107957911) (lf 2007269) (lf 9664380944)) (node (lf 32437673631771) (lf 35738221977629) (lf 16175169744) (lf 12215148598)) (node (lf 417827) (lf 15638012103) (lf 3244303) (lf 12885639232))) (node (node (lf 1138699) (lf 11745411214) (lf 103972048106303450790821912) (lf 3375457)) (node (lf 7748434236364146507923) (lf 66524816023593) (lf 136905372803303) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 139104933028021) (lf 1335402)) (node (lf 1876149) (lf 5436448781) (lf 3440927) (lf 16912449603))) (node (node (lf 9887797121270329483274) (lf 102816619602099) (lf 68725718605901) (lf 3359091)) (node (lf 30238650327047) (lf 106115288604825) (lf 7181262891) (lf 102265050841116)) (node (lf 1288047087694561294) (lf 106115557171361) (lf 136905574121656) (lf 126455514972206)) (node (lf 8486285992611741450374) (lf 53331750395921) (lf 3408183) (lf 16643981402)))) (node (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 7852433491) (lf 3178821)) (node (lf 11745222791) (lf 12685090997) (lf 1585320401054597152) (lf 3539325)) (node (lf 119307817394325) (lf 103366643826858) (lf 1974385) (lf 704542)) (node (lf 53330676293649) (lf 15503794375) (lf 3293443) (lf 12482953274))) (node (node (lf 13356032135) (lf 1433647) (lf 53332287348821) (lf 3408215)) (node (lf 3422724115) (lf 101167352135830) (lf 6913024039) (lf 15369109520)) (node (lf 32437673615379) (lf 68723839311901) (lf 203417436569650) (lf 12886237248)) (node (lf 1466531) (lf 15638143177) (lf 3277077) (lf 126456722931776))) (node (node (lf 1812062219) (lf 35737416622097) (lf 119311240331416) (lf 3514795)) (node (lf 99516339658901) (lf 106115288719541) (lf 136904835915945) (lf 10201333784)) (node (lf 103914654638235) (lf 139101174472877) (lf 1117027413064843444) (lf 16644333688)) (node (lf 56628540203047) (lf 13758980237) (lf 3178789) (lf 1876054))) (node (node (lf 112710479126669) (lf 819754100241744018) (lf 68725987057693) (lf 3539315)) (node (lf 100615582834835) (lf 7084382990303170461848) (lf 68727060930605) (lf 10469720092)) (node (lf 18144022470673) (lf 12953518240) (lf 2072701) (lf 138550143057966)) (node (lf 3825541159) (lf 16174948557) (lf 3211577) (lf 15435874400)))) (node (node (node (node (lf 1543626759) (lf 16643981418) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 14564368595) (lf 3293509)) (node (lf 82209907429036952849072140) (lf 1499191) (lf 15302680738) (lf 9663922192)) (node (lf 7969714099905612644488) (lf 1548349) (lf 7584161873) (lf 1875998)) (node (lf 106113677861009) (lf 5436416071) (lf 3449251) (lf 15369453626))) (node (node (lf 9740205152083657170950) (lf 3288719375) (lf 66526963769431) (lf 3293529)) (node (lf 5570256915) (lf 35737953558581) (lf 127558852821158) (lf 136349106503696)) (node (lf 50031738740763) (lf 106115557187765) (lf 8389599349) (lf 737315)) (node (lf 1384611) (lf 13691871370) (lf 3490073) (lf 138551351017536))) (node (node (lf 10403029131) (lf 62126769446957) (lf 1558296054712647706) (lf 3309923)) (node (lf 17044108140563) (lf 106115288719513) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 127005338443943) (lf 15906611405) (lf 3309861) (lf 16643981398))) (node (node (lf 17043571204107) (lf 4094074931) (lf 105181121531399715324264476) (lf 3408249)) (node (lf 100065759912070) (lf 1531963) (lf 139104396091565) (lf 126454307012636)) (node (lf 35736342749209) (lf 811075) (lf 1711436585662906428) (lf 12214517814)) (node (lf 3825541129) (lf 16174948497) (lf 3440955) (lf 16912449632))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 6107619411) (lf 3350935)) (node (lf 9961448974183116652550) (lf 7852204085) (lf 138553297895580) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 1414163272302936090) (lf 925803) (lf 286750)) (node (lf 35736342732825) (lf 1876169) (lf 139104597409980) (lf 126456051843126))) (node (node (lf 10134560903) (lf 7315365933) (lf 16443416725) (lf 3162443)) (node (lf 936828446616682632) (lf 1396146674501730326) (lf 1876195) (lf 102264245534736)) (node (lf 1269787) (lf 68723570860085) (lf 132507057856721) (lf 16912449566)) (node (lf 1335331) (lf 5973286921) (lf 3178761) (lf 138550948364346))) (node (node (lf 110511187435657) (lf 96218744414351) (lf 66526963769429) (lf 3539291)) (node (lf 10403111059) (lf 35737953542169) (lf 66528037642313) (lf 95667712540696)) (node (lf 102264984453258) (lf 139100906021045) (lf 68727597867061) (lf 15435874339)) (node (lf 1876137) (lf 5167996941) (lf 3522845) (lf 868419))) (node (node (lf 11476885643) (lf 3959873587) (lf 53332555817037) (lf 3211631)) (node (lf 30238650327059) (lf 106115288703129) (lf 59930565173323) (lf 10940022812)) (node (lf 17044242358287) (lf 1441187618913452064) (lf 136905641238713) (lf 11677728814)) (node (lf 127005338427527) (lf 1630351) (lf 3162419) (lf 15435874394)))) (node (node (node (node (lf 1335435) (lf 16912449637) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 1736915) (lf 3506497)) (node (lf 9731956871) (lf 12685058227) (lf 1585320401323098192) (lf 3416479)) (node (lf 119307817394327) (lf 103916399583387) (lf 876591) (lf 12482723870)) (node (lf 53330676293661) (lf 125358554317000) (lf 3162371) (lf 138550679928886))) (node (node (lf 13355835527) (lf 15906218155) (lf 1540279456911376406) (lf 3162451)) (node (lf 1204243) (lf 101717107859607) (lf 1892455) (lf 9664413712)) (node (lf 50029859676187) (lf 68723839311925) (lf 16175136976) (lf 12482723875)) (node (lf 811043) (lf 14564335817) (lf 3375377) (lf 12885688384))) (node (node (lf 1006739467) (lf 96218677297294) (lf 136903762026649) (lf 3408225)) (node (lf 10182981059645284720658) (lf 66524816023577) (lf 132506789404873) (lf 10201096216)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 136905641074869) (lf 16107044899)) (node (lf 1026919682631073954) (lf 7315628109) (lf 3473695) (lf 737366))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 68725718605853) (lf 3391859)) (node (lf 47830836371463) (lf 136902151184553) (lf 1941613) (lf 105563585773596)) (node (lf 1288046537603203086) (lf 12953551032) (lf 136905573990584) (lf 11677810734)) (node (lf 8486322021408760414342) (lf 53331750363153) (lf 3424567) (lf 16912449626)))) (node (node (node (node (lf 1006706695) (lf 136354877866086) (lf 1006706695) (lf 1006706695)) (lf 783720904639398026) (lf 5704933397) (lf 3195205)) (node (lf 1187857) (lf 16443187381) (lf 1859683) (lf 3383707)) (node (lf 119307817394313) (lf 103366643826842) (lf 7584194665) (lf 737310)) (node (lf 88521223381137) (lf 15503777927) (lf 3326211) (lf 12482986042))) (node (node (lf 7305658333200028598407) (lf 3288719403) (lf 66526426882133) (lf 3424599)) (node (lf 1812127763) (lf 101167352037526) (lf 6912794663) (lf 126453501706256)) (node (lf 50029859659795) (lf 68723570810909) (lf 203417436438578) (lf 1335363)) (node (lf 1859747) (lf 14564270217) (lf 3293461) (lf 12885770304))) (node (node (lf 2885804043) (lf 62126769446959) (lf 51133398278171) (lf 3539297)) (node (lf 117108525703317) (lf 101717107974297) (lf 136905372803273) (lf 15369175064)) (node (lf 121506840682651) (lf 139101174472861) (lf 1135041811574325428) (lf 16912449571)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 3195173) (lf 15435874390))) (node (node (lf 918828891648401546) (lf 837768498751226002) (lf 68725718556701) (lf 3342709)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 68726792233005) (lf 10469769244)) (node (lf 35736342749213) (lf 581699) (lf 68727329235005) (lf 102266795671606)) (node (lf 3825606697) (lf 14027432081) (lf 3277113) (lf 868448)))) (node (node (node (node (lf 2617368583) (lf 16912449642) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 14832836821) (lf 3342661)) (node (lf 82209907429036952849072136) (lf 31339772796951) (lf 827491) (lf 9663963152)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 7584161841) (lf 15435874334)) (node (lf 88521156264080) (lf 7047028807) (lf 3482023) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 3154468903) (lf 53332287348761) (lf 3359067)) (node (lf 5570453523) (lf 35737953558569) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 85232590957988797898440714) (lf 106115557187757) (lf 8121131093) (lf 1335386)) (node (lf 1417379) (lf 1679437) (lf 3522841) (lf 704579))) (node (node (lf 11476770955) (lf 35737416572945) (lf 1558296054712582170) (lf 3178857)) (node (lf 17044108140551) (lf 136902151184567) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 1693419988130267192) (lf 105564793733166)) (node (lf 100616656707719) (lf 15906480269) (lf 3326245) (lf 16912449622))) (node (node (lf 17043571204103) (lf 3557187605) (lf 139103053717661) (lf 3424633)) (node (lf 100065692762246) (lf 33539064487979) (lf 132507057627309) (lf 10469851164)) (node (lf 53328528793625) (lf 630857) (lf 1711436585126035516) (lf 12214550582)) (node (lf 7046897705) (lf 132505178579089) (lf 3506491) (lf 15435874405))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 50033618214931) (lf 3375425)) (node (lf 96216999387275) (lf 4094074901) (lf 138553297830044) (lf 3219847)) (node (lf 88520954929301) (lf 1414162721943142426) (lf 925799) (lf 1335326)) (node (lf 53328528777241) (lf 1745101) (lf 139104597278908) (lf 12214681654))) (node (node (lf 11208302727) (lf 7315234829) (lf 48934106587159) (lf 3342667)) (node (lf 936836693155233932) (lf 1396146124410372118) (lf 1908965) (lf 105562780467216)) (node (lf 17044376608787) (lf 68723570860077) (lf 132506990739664) (lf 11678277678)) (node (lf 319523) (lf 7047028745) (lf 3293449) (lf 12885450816))) (node (node (lf 900812294115631238) (lf 11745444006) (lf 66526963769417) (lf 3244381)) (node (lf 12013723795) (lf 66524816023605) (lf 66528037642281) (lf 100065759117336)) (node (lf 1286173) (lf 103916399599773) (lf 112434676557187076642734132) (lf 15436374118)) (node (lf 1482925) (lf 6241787981) (lf 3359007) (lf 16107044931))) (node (node (lf 13624369291) (lf 3691405331) (lf 68725987057755) (lf 3285391)) (node (lf 47830836371475) (lf 136902151184565) (lf 7181459531) (lf 95667980976156)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 136904835801273) (lf 11677769774)) (node (lf 127005875298439) (lf 114362766901390) (lf 3326259) (lf 868442)))) (node (node (node (node (lf 1335443) (lf 16913309820) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 5973385299) (lf 3522881)) (node (lf 11745239183) (lf 12148170901) (lf 1585320401323098144) (lf 3441021)) (node (lf 119307280507017) (lf 102816351084699) (lf 843823) (lf 12885426206)) (node (lf 53328528744465) (lf 1630279) (lf 3187075) (lf 105565599039546))) (node (node (lf 11208417415) (lf 15906349229) (lf 1540278906820018198) (lf 3342675)) (node (lf 1543675923) (lf 100617327796375) (lf 7047274595) (lf 9664462864)) (node (lf 50029725442059) (lf 35738221912093) (lf 7852417075) (lf 12483584058)) (node (lf 1368227) (lf 15638077641) (lf 3457297) (lf 12885729344))) (node (node (lf 1812045835) (lf 35737416622125) (lf 136903761928345) (lf 3440993)) (node (lf 10182981059645553156114) (lf 66524279021593) (lf 132506789404841) (lf 10201251864)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 139104664330421) (lf 16107462768)) (node (lf 1368103) (lf 6241755149) (lf 3490079) (lf 786518))) (node (node (lf 112710479093899) (lf 102816485367955) (lf 68725987057749) (lf 3424627)) (node (lf 47832447049751) (lf 136902151184537) (lf 68727060930667) (lf 10469531676)) (node (lf 1318945) (lf 106115490054304) (lf 136904768684216) (lf 131953073193006)) (node (lf 1384489) (lf 62128917192721) (lf 3506487) (lf 827488)))) (node (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 837764100167843978) (lf 6241820693) (lf 3227973)) (node (lf 44533509398543) (lf 16443220149) (lf 7181492323) (lf 83572547584016)) (node (lf 119309428072601) (lf 103366643761306) (lf 7584194641) (lf 786462)) (node (lf 106113677893785) (lf 126457260597382) (lf 3350935) (lf 12483035194))) (node (node (lf 22541666230281) (lf 26941189316623) (lf 48934106603545) (lf 3490135)) (node (lf 3422740499) (lf 100617260679318) (lf 128108608413863) (lf 9664544784)) (node (lf 32437673615371) (lf 68723570745373) (lf 203416228479026) (lf 704547)) (node (lf 827437) (lf 15638012041) (lf 3375385) (lf 131954281152576))) (node (node (lf 5033287691) (lf 62125695688721) (lf 51133398212635) (lf 3162467)) (node (lf 954862087519248530) (lf 136901614297269) (lf 136905372803241) (lf 126454038577176)) (node (lf 121508719763613) (lf 139100905971869) (lf 2039929) (lf 16912769148)) (node (lf 100617059377319) (lf 15906513101) (lf 3227941) (lf 868438))) (node (node (lf 918828892453707914) (lf 1482805) (lf 68725718491165) (lf 3252619)) (node (lf 83573018345606) (lf 9150418326558640242840) (lf 110016382146554406048989228) (lf 10469810204)) (node (lf 53328528793629) (lf 614467) (lf 1711436585663037532) (lf 105565330604086)) (node (lf 3288670217) (lf 16174948553) (lf 3359035) (lf 16107044960)))) (node (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 16443449557) (lf 3162439)) (node (lf 82209907429036952849055752) (lf 11437233557518980268054) (lf 860261) (lf 10939924496)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 7583965233) (lf 868382)) (node (lf 105563922071704) (lf 5973352521) (lf 3514795) (lf 12483117114))) (node (node (lf 92919001325703) (lf 3154468879) (lf 66526426882121) (lf 3391835)) (node (lf 10134659219) (lf 35737953558553) (lf 127558852591782) (lf 85772107743256)) (node (lf 102814874558611) (lf 106115557187741) (lf 8389566549) (lf 786467)) (node (lf 1482915) (lf 5436448843) (lf 3244315) (lf 737347))) (node (node (lf 13624254603) (lf 62126769446953) (lf 1558295504352788506) (lf 3211625)) (node (lf 30238650343447) (lf 101717107875993) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 1693419988130136120) (lf 11677491246)) (node (lf 127005875314855) (lf 1712327) (lf 3309863) (lf 786522))) (node (node (lf 25840603766799) (lf 7852171315) (lf 139103053652125) (lf 3449251)) (node (lf 1253401) (lf 33539064487963) (lf 139104127393965) (lf 131951865233436)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 139104664527069) (lf 12214599734)) (node (lf 12416524455) (lf 132505178546321) (lf 3522875) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95e12b82610eb9 0x95c35082550d4d 0x20961d6838c84af 0x209e40985090ed5) (w 0x209c283850f0edd 0x171e34a85c6904f 0x20ae0b388298c0e 0x60c416c13b02cd)) (q (w 0x20be3f587230f46 0x1832307c5a10c1d 0x20c62e783690b3e 0x182c419c67f0cf9) (w 0x193a41bc55d106b 0x20ee33e88398cfe 0x192a41ec1830925 0x21060b5883f8b8e))) (q (q (w 0x192a421c6950cf1 0x1a542fb48458d2a 0x211e03f86b48bef 0xaca421c8430bd1) (w 0x20ec2af48498572 0x17462d085d09097 0x213607a81e10569 0x1bfa427c25506d1)) (q (w 0x1732428c7e908d2 0x20b2429c5e10cd2 0xc84379485581de 0x3cc159485786ca) (w 0x216e06c82b290b3 0x204e282850b1025 0x60c42ec13b02d1 0x60c0bf86ae90bf)))) (q (q (q (w 0x179634285e490c3 0x1372431c2c10541 0x14a2432c3ab096e 0x5aa433c52d07ae) (w 0x1612434c17d01be 0x181a435c229045a 0x78c25d486d8bee 0x1ddc3d984cb10df)) (q (w 0x21c63dc87b70eba 0x21ce1b3882902d5 0x186243ac2e50399 0x193243bc5b30cce) (w 0xc5243cc68b0d1a 0x1ce4008487b8696 0x21fe2d1868890fb 0x1834328c6530ca1))) (q (q (w 0x17b62cd85ec9103 0x1822441c83f0921 0x18f2442c68b0d1a 0x221e325863d8d2a) (w 0x17e2444c59f0bf9 0x22362e4888b8d1a 0x42444c8890c85 0x4fc0a0873d8e7a)) (q (w 0x18f4344488f8f2a 0x224e3ab80109123 0x42399c7330021 0x1cbc00847418e82) (w 0xdfc43b80cc8e5f 0xdfc2cb861c90ef 0xd4c1b848958bba 0x21d61758874912f))))) (q (q (q (q (w 0x178244cc88106cd 0x1d0c008459d8b3a 0x1d0e34a85e88bc3 0x157a44dc8430549) (w 0x1d0c303489d906a 0x22862cf85ee913f 0x160a451c5cf054a 0x18d2452c4a90956)) (q (w 0x22a62e588a78cfe 0x1a5431848ab885a 0x172a456c6790c63 0x1cac00848af8bda) (w 0x178e2d085e28e57 0x1ea43bd82c10fb5 0x22ce0f182b69163 0x1dfc3bd843b0f15))) (q (q (w 0x22de318864a916b 0x173a45cc68d0d15 0xb043fc459f8b3e 0x17522e7c77f0f5a) (w 0x17ce0dc85f30d0e 0xd04407875710e9 0x1ce40e648bb867a 0x184c1bf47398fa6)) (q (w 0x6c40d98312917b 0x12a42558584917f 0x22fe45f88751183 0x1d5e40787570399) (w 0x230e17282eb117e 0x165e0dc85970bb9 0x84c2eec0910499 0x16643368534918b)))) (q (q (q (w 0x2326030824c918f 0xc4c06482a90022 0xdb2465c20f062e 0x19418948cd867a) (w 0x84c3a048cf862a 0x222c2f548d18eca 0xc0a46ac30311a7 0x1a3431f48d784ca)) (q (w 0x116c46dc63311b3 0x205c265882091bb 0x2386202845a91bf 0x238e3ec84cb0fa9) (w 0x5aa472c4f90a55 0x141438f48e79156 0x10143f248e98e42 0x1c34462801091d7))) (q (q (w 0x23be286879e91db 0x8b412348f18eb6 0x20c6418816a91e7 0x232610988c9062d) (w 0x35a47ac7270021 0x4b43ef48f7851e 0x84c12448f98dea 0x7aa47ec09111f7)) (q (w 0x80c29641eb835e 0x14a41d784dc91ff 0x141c40c49018a56 0x75c12549038a16) (w 0xcec1358312920b 0x129c255856a920f 0x3cc13882b29213 0xeb41d9852c9217)))))) (q (q (q (q (q (w 0x2064286876e921b 0x1424282876c921f 0x10ec3b8490f921e 0x14343fa49118ec2) (w 0x11b43ef49138eca 0x157a48ac6f50ff6 0x245e2cd867d0a76 0xbda48cc20d0609)) (q (w 0xda248dc1c1038e 0x17e4180491d84a6 0x19be33f866e8bf3 0x1a54335491f8bf6) (w 0x14a41eb85028d2b 0x24860e282050a5a 0x248e0e081c705e9 0x1a2c492c53b0af5))) (q (q (w 0xd94304868b8b32 0x15ec4428364924f 0x19ae43f866a910b 0x1a3a43fc29306b9) (w 0x166e33e857b0b36 0xc5233ec4a90a05 0x19ea347c28b0526 0x83c124467b9172)) (q (w 0x24ae43683029253 0x174c496c6850b19 0x157a497c1b90006 0x11242af453d8a7a) (w 0x24ce29d87229263 0x19b249ac31b0629 0x24cc392466d8d1a 0x163c2c680029267)))) (q (q (q (w 0x168c2f482a28b1b 0xc0446982a68b1f 0x210e42185608b47 0x9941514937854a) (w 0x181c18d83649273 0xb0436e493b862a 0x21b4182493d857e 0x1d64160875c90db)) (q (w 0x25061fb838c927f 0x17fa4a1c265060d 0x13b42be45a18b42 0x24c616189308bff) (w 0xda24a2c4730aed 0xc6c2c349478582 0x234c15049498a72 0x252e160870e91a7))) (q (q (w 0x253623085390b0d 0x9224a7c22d0491 0xb641b649518452 0x2556276852692a7) (w 0x18b24abc4230b11 0x1892316c6130d0a 0x130c2b046258d0a 0x1ae24adc52d12b3)) (q (w 0x9543b7c76f04a6 0x95c3b7495d8466 0x257e277857c8edf 0x12e24b0c2c30f71) (w 0x226c2ae49638726 0x259620e838c9137 0x17ac10485990bf1 0x17ae0e082f88b33))))) (q (q (q (q (w 0x14ec2fcc4430abd 0x1b0e361801092cf 0x25a61b9829306e1 0xdfc001892d0c25) (w 0x6ee0dd8010925b 0x6e24b5c33d062d 0x107c2c14895912a 0x226644c848e92db)) (q (w 0x12162428387090d 0x15b2243c3ef0925 0x1a8a4b7c569040a 0x123a4b8c75900fe) (w 0x25d60b38973907e 0xc124bbc0e102cd 0x9b415949798652 0x25ee34685c884db))) (q (q (w 0xde01b82cf0209 0x5aa167c88d0609 0xd924bec2a3115e 0x22741b2497f8666) (w 0x140e1ed8502913b 0x124a4c0c4cb0a59 0xdba4c1c42d116e 0x25ec31f4985832e)) (q (w 0x4ec22e882d0c7f 0x101c200892c92f7 0x2626166895a930f 0x243429484fd0719) (w 0xa4414b83129317 0x263e41f8492931b 0x11724c8c12b02cd 0x221c247499388ce)))) (q (q (q (w 0x1814313499588b6 0x189e00183b90b2a 0xa8a450c8a10c6d 0x26660b38997915e) (w 0x18d631a8839091d 0x20e621588a902d5 0x59a4c7c98f02cd 0x266e07788ab9156)) (q (w 0x26760ef84cf0975 0xad24cfc34b0dcd 0x26124d0c1dd05be 0x18741bf49a3867e) (w 0x26961aa89848c3b 0xa8c24788450bd1 0x211603c816a8bd3 0x15a24d3c3e90921))) (q (q (w 0x194c31b49a98a4a 0x21d643a83728c6f 0x26ae32a860f12fd 0xc0a2f8c6110be1) (w 0x17c415349ad8652 0xe5e1cb83e6935f 0x7aa4d8c431091d 0x26ce15882b3005e)) (q (w 0x184a4dac0ef02cd 0x184e1bf86570d0a 0x5bc0c183710eb9 0x1d7443a86c4936f) (w 0x1c9c0b7818302fa 0x229c21547278ed2 0x12ec0ff856e90eb 0x77c25d49b989a6))))))) (q (q (q (q (q (q (w 0x185e30b837e9377 0x15a24dec3950981 0x80c26d49bf8996 0x270e29c857a9383) (w 0xdfa4e2c13b08b9 0x267c3ad461b8c36 0xdfa4cfc13b025a 0x194c321462d8c5a)) (q (w 0x271e07782a28c87 0xdb24d5c9ab091d 0xcfc18a49c98636 0x273626185289397) (w 0x149a4e7c4c30ab5 0xbc15849d18996 0xb742b649d38566 0x23de06188f693ab))) (q (q (w 0x7a213ac1b304e9 0x12ac2a941e9835e 0x155625585548aa7 0x9ca24dc1b50935) (w 0x6c410b42738366 0x8560d88214842f 0x21920f6c1af03d9 0x12ac2a84865894e)) (q (w 0x140625485008aa3 0x137a26dc4a709b5 0x129c26e44df894e 0x1dbe1b0876e89bb) (w 0xee2264c49f0991 0x128c2a343b986ee 0x9a60d582688a8f 0x102a27bc4a109ed)))) (q (q (q (w 0x69c0ea440b86f2 0xe461ba839083ab 0x26820d6c1ad0931 0x22ec461449981ea) (w 0x189e1bb86269177 0x261a461c70711d9 0x6f446548ed86f2 0x164e2c980029197)) (q (w 0xa2cac5950005 0x174c0dc40038b22 0x174e2ea81b88b23 0x6e22eac5d70371) (w 0x176c0dc45d78bb2 0x176630a837e8373 0x14421bfc61906fd 0x1a342e045118cca))) (q (q (w 0x16e633f85b88b83 0x16ea2d7c6690b5d 0x194c2e145bb8ca6 0x16f630885bc8b87) (w 0x195a2e2c6110b89 0x1a1430f45db8d0a 0x185634386588c23 0x17622e9c6870ba5)) (q (w 0x19dc00145d98d0e 0x175633b85d48007 0x175a30bc6770c2d 0x199c1bf45d78cce) (w 0x169e32485a686ff 0x18ea2dac6490b69 0x19242c946198c92 0x186e324861a8b27))))) (q (q (q (q (w 0x16522f3c6050bcd 0x6bc00845958c0a 0x6fe0df8010835f 0x420dac1b50021) (w 0x6c400841a5834a 0x6ce0d980108363 0x420dec1bd0021 0x1c1c00846058e6a)) (q (w 0x18ee3a380108c3f 0x42324c74f0021 0x1d4c00846538dca 0x19663a580108caf) (w 0x732008c69f0021 0x340e640098012 0x3e00781cc801b 0x6b624e837b0359))) (q (q (w 0x21920e6c4a50935 0xd0445f449b8406 0x10fc21a861a893b 0x199e44583028ccb) (w 0x6ca334c1311359 0x25da33bc00d0012 0xc841b2467f8276 0x1a1e03282148d0b)) (q (w 0xc6418a82290429 0x1a7e31f81688d1b 0x1b962af88ad0855 0x1722383c6650371) (w 0x20cc2b046678cce 0x1d1e09689b48e6b 0x165a3a5c0e70b29 0xd441b8474f8662)))) (q (q (q (w 0x219622189888ea7 0x22fe1b488350ac1 0x34007800911e9 0x2686165892e930f) (w 0x14aa4d6c12d12ed 0x98c42449d789da 0x172c22188749093 0x2766077883090eb)) (q (w 0x38422d88db0855 0x1b924edc4050886 0x142c3b646e581c6 0xb9c176898693bb) (w 0x18fc22d49df8ed2 0x278e4eb857c93c3 0x15da4eec9dd0ed5 0x22e422c853109ca))) (q (q (w 0x19a4297845a89cb 0x14bc2bd46698af6 0x279e132899893cb 0x21d24f4c34b0b0d) (w 0x38c215487581c2 0x27b601581ae93d7 0x1b9242dc26310b5 0x166c2af46e58586)) (q (w 0x27be29c85308b37 0x110c07081791071 0x27ce070842a93e3 0x19e41b289490abd) (w 0x252631c86310c1e 0x198e27b861b0cc5 0x12c429849f5844a 0x157a4fcc42913ef)))))) (q (q (q (q (q (w 0x22524fdc2a30a5e 0xdc2278c4f309e2 0x4940b344f3867a 0x27fe29c856c93fb) (w 0x19a623681310cd1 0x2806096846d08b5 0xdca501c2970aa5 0x13e44874a0585b6)) (q (w 0x160c5018588940f 0x261e3b489869407 0xe32264c1fd0991 0x162423ec47d08fe) (w 0x25b620e896c9413 0x13da505c35506e1 0x130c4aa44f78cc2 0xc52330c55b0aee))) (q (q (w 0xd443734a0d8522 0x184c0d64a0f8eba 0x28461aa875c8c27 0x14a2509c1cd0971) (w 0x6e21d7c52b075e 0x77c15a4a158662 0x1b140708708942f 0x13242af4a19930a)) (q (w 0xa7413444c98ab6 0x286e0cc8370853b 0x11e630b864708f1 0x102a50cc3551431) (w 0x28762998531017a 0xcc42bc822106cd 0x28860cc8372943f 0x15ec511c879091d)))) (q (q (q (w 0x2206440848e944b 0x752316c62d1439 0xeac25d41d58bbe 0x164c0ea43ab8982) (w 0x177e15c895883ab 0xc6418b828d04e5 0x289e4418166943b 0x12e2514c141062d)) (q (w 0x20cc3304a2b871e 0x6b429846619172 0x48c05f80d6945b 0x14e42b540bf8242) (w 0x22e41b2857b0572 0x124432a864d0c1e 0x28be265898107d2 0x15f2518c2dd06d9))) (q (q (w 0x7a2519c49110f2 0xce25d84b90066 0xe320f4c4310ad9 0x134425c4a3589aa) (w 0x113c226838c946f 0x28ee14885549473 0x209251ec2ef06e5 0x15b2412c41d07aa)) (q (w 0xbbc2b74a3f8aaa 0x290e19183649483 0x15aa522c32306cd 0x161a523c54b05ae) (w 0x9ca524c54b068a 0x293618b8a4b8192 0x9c415b4a4f8626 0xd0c135831494a3))))) (q (q (q (q (w 0xd5c1ac898694a7 0x14b252bc58b14ab 0x26e40194a5987d2 0x161c52a86e69373) (w 0x161a52dc46108d2 0x37c0b34a5d845e 0x15dc1f4895494bf 0x119c3258689091a)) (q (w 0x298627d858492ab 0x1daa334c3290cd1 0x1db4285890f0996 0x2996412858294c7) (w 0x189c311837d0721 0x8402c80b50b2a 0x10ac214845908b6 0xdf60f88894816b))) (q (q (w 0x188e046808911e9 0xee645e86250771 0x27aa312c5490719 0xb8c4dc49eb887a) (w 0x31c18a49b98ade 0x29a614b831494cf 0x841c84a6b8522 0x15da010c42b0852)) (q (w 0x145629d855b0a2a 0x255205ac4050169 0x19843274955939e 0x2552330c48f0c9a) (w 0x1a544fc49558cf2 0x101429d89550c62 0x1a5430a8a2c93f3 0x14ec4fc89550a22)))) (q (q (q (w 0x1452288c4050a26 0x193432788b91066 0x14741b44515891a 0x20ec247451d8ac2) (w 0x20ee285876a8c2b 0x120a4fcc5d90c41 0x66c1b94a2d8706 0x96c12f859694db)) (q (w 0x15dc33d855a84b7 0x14ec28a85170a36 0x29be29782a28a2b 0x1b9a538c0ef02d5) (w 0xfcc4a04a739422 0xfdc26a852c9283 0xe1c2284a75871a 0x133c2944a778702))) (q (q (w 0x258e266896294f3 0x2d253dc38f0859 0x123c32586310c7a 0x1a7e34f845a816b) (w 0x18c43b58a2b0851 0x123c325850b14c6 0x26e23b5c76d080a 0x10f4362883b0996)) (q (w 0x7343b584311457 0x1d843b187650eda 0x139c298476b921e 0x144431e869508b2) (w 0x1dc4488853b12aa 0x10143b987650ed6 0x144648787610ec6 0x1c9c0bb8a0f136d)))))))) (q (q (q (q (q (q (q (w 0x1c243b285110306 0x1c9e13185368a23 0x1d6c22c831509ce 0x267c09d863d0d2a) (w 0x123c4ca864b024a 0x10c451589108eb7 0x243c3b681cd0eb6 0x1d8c3848761080a)) (q (w 0x26da3adc5110eca 0x1d6c0c1817714e6 0x14463b287090a22 0x124a3adc5d11089) (w 0x119c3b1476b94b2 0x21163b285110ee6 0x12fa4aac1e71379 0x1844010499f872a))) (q (q (w 0x18dc33849bd917a 0x28ae29c8534941f 0x10a4453864f0ed5 0x1dae26584b9071e) (w 0x280e1c384f91405 0x295a531c4cf0a59 0x130425c81df0a4a 0xae429c8a19127e)) (q (w 0xe3c1ce85610ab6 0x20cc2158429137a 0x124c325864f0c62 0x12b43af876707d2) (w 0x261a1cec76b0ee2 0xe342c4854f09f6 0x133c2668a5514b6 0x11a437384610ed2)))) (q (q (q (w 0x1dac1ce8a030a5a 0x11944228461121e 0x144423486e708c6 0x1d8c3b084050eca) (w 0xe763b6883b039a 0x1d9e26982f10add 0x7344dc84cb121d 0x244421e86c513ba)) (q (w 0x1d943b0839d0862 0xe4e1c98a36873b 0x263a362c3870a01 0x1014215476b87d2) (w 0x60c50889b68edb 0x1014214483b8e12 0x11a441d86e6927f 0xe7428888450ec6))) (q (q (w 0x14ec44e439d8eca 0x38420288388a23 0x116446d842e8dcf 0x20ee44483048ec7) (w 0x15b2422c0e102d5 0x152c2c3489d8a96 0x26f606f897c936f 0x15ba4eec4cb0971)) (q (w 0x158c2934a0385da 0x26d2508c4f90b06 0x193250cc40513c2 0x1552345c48f0d16) (w 0x29562b58a37883e 0x295e239818b1449 0x11cc24789170c9d 0xf4e1e98074922f))))) (q (q (q (q (w 0x1ba252dc13108b5 0x119c234878d0696 0x26ae23989aa94e7 0x29f619984731131) (w 0x1e2a53fc4051329 0x9843c44a81859a 0x2a1610482489507 0x2a1e2c685b10199)) (q (w 0x131626284c709e1 0x1652263c53b0f15 0xd92544c133026e 0x15ea545c2c7065a) (w 0xcb41b28285850a 0x93c1288590951b 0xc8c4368a44951f 0x4d409c859290db))) (q (q (w 0xc7416283649523 0x2a4e1fe88e4858b 0x93e12782510371 0x94618b828d0631) (w 0x1caa54ac50b0f0d 0x2a5e3c1800f001a 0x1e1a54cc53b0a61 0x243454dc7890a0a)) (q (w 0x14142968788953b 0x85c1234a9f8f0e 0x29dc2658a9e9543 0x142c3c285050f12) (w 0x119c3304a778f0e 0x11a44ca46618a76 0x1dd4374813b153f 0x161c54b834506ae)))) (q (q (q (w 0x604330878d09f6 0x198604786a30a56 0xf9c1dd80690491 0x133c0f2878b0cc2) (w 0x101425c84c10996 0xe3420e841f039a 0x1dfc3bd877d14ee 0x1d643c487850e16)) (q (w 0x1e1c28685050a16 0x1a654e84310f06 0x92a330c009152d 0x14ec4e74a778116) (w 0x2a5e2848758939f 0x1e144b685251425 0x2a741f9838d0a16 0x14143c480690f06))) (q (q (w 0x14ec2ad496d8f0e 0x130c265878b153b 0x14143c481cd0972 0x2a8e3c3850b0f0a) (w 0x1e32552c4eb060d 0x193c419896d1546 0x1a8c0c083e90926 0x14143c4877f07f6)) (q (w 0x1c2c218878700d2 0x253e4a7852880d3 0x25b63258631127d 0x12363c68467091a) (w 0x1e1a551c28d0b0d 0x2aa63ac8aa78a1a 0x237649f840511b9 0x219a45bc8b71079)))))) (q (q (q (q (q (w 0x11461c684510996 0x92a432c67910c9 0x1e1429684b707ca 0x1d6428287890a16) (w 0x12de03487870a1a 0x1dec1c784310919 0x1dfc03483e90efa 0x1ddc50586e8891b)) (q (w 0x124c0b781930316 0x123449f86310c96 0xfa41fd877f0d46 0x14143c4838f0862) (w 0x1df403487870ef6 0x123607088e680d3 0xdc2034c069096d 0xc8c28844b782de))) (q (q (w 0x123c44384588eb3 0x117c46d842890cf 0x19863c18660910f 0xdba3c1c2eb06e5) (w 0x239e1a688db85ca 0x572505ca970f11 0xdba54bc34b027e 0x23c1254aab869a)) (q (w 0x2abe10181ec955b 0x1982558c1db048d 0xc4a559c33d0676 0x123a55ac3170192) (w 0x132c25f4ab78c96 0x192c318876c9573 0x2af609681689577 0x9ca55fc18b0dc1)))) (q (q (q (w 0x73c49b4ac18522 0x24de25c84c10986 0x6ca561c1c11201 0x20cc2ae4ac5818e) (w 0x28761098a1c958f 0x932564c1e30569 0xa82126c1b1035e 0x234c1814acb84ca)) (q (w 0x2b3613a82b291a7 0x14d2567c3db0905 0x24244054ad184ca 0xc2d4806a95a7) (w 0xac01684c095ab 0x20cc29d855c805b 0x19ee33d857895af 0x12ea56cc3330a21))) (q (q (w 0x11242cd4adb8996 0xcc444a459b8a76 0x13fe27f858895bb 0x149a56fc2730625) (w 0x3bc2154ae189aa 0x1c3c0c086a695c7 0x11cc2474ae58f5a 0x2ba6077897c95cf)) (q (w 0x1e6c00680090e5d 0x6c40d782468e5f 0x2652575c00d0012 0x1844f64aed8876) (w 0x1cba4f6c249048e 0x9cc18a472f801e 0x2bc610981b095df 0x2baa579cab513d9))))) (q (q (q (q (w 0x2bcc18b4aeb801e 0x2bac57ac20f15e7 0x3430f4af78e36 0x1c6c007871b0012) (w 0x1614211855295f3 0x19ec2ae4afb8b12 0x2bf600787328cf7 0x1ec410782130012)) (q (w 0x240068afc95ff 0xf5c33e4afd8f62 0x157a1ebc5290a5a 0x8a418a46158c2a) (w 0xaa417a4b018632 0xd2581c1ff0516 0xa4c1894b05872a 0x2c260ff8246960f))) (q (q (w 0x2bb2585c38f0981 0xd245274aed880a 0x255e4ab8552961b 0xc5a587c4fb1585) (w 0x2c1a588c20f12a2 0x255c2a84b078516 0x119c23487028aa3 0x2c4e46c88e092af)) (q (w 0x2bba58ac4690dd1 0x11cc3f64aef8d1e 0x1af258bc9570de6 0x18d43b64b198a76) (w 0x2c6e19d836e8c6b 0x161c2c283db0a01 0x2c760e684bc8a03 0x1a2a48acb171229)))) (q (q (q (w 0xbb41b94b1f8892 0x2c8e0f2824a9643 0x76453b402d805a 0x83c10981b115f2) (w 0x22c04381ae964b 0x22e5928249048e 0x2c96014802f0495 0xad41588b27958a)) (q (w 0x11f41ea84829653 0x162443583d58846 0x1c22435c229045a 0x79c0f0871d0a1e) (w 0xe740f1871c9657 0x2702596c50d0a16 0x2cbe2b5856d0766 0x107c1c189c10add))) (q (q (w 0xc52598cb2f0aaa 0xa4414b898d00ca 0x92c0318216931b 0x2cce0ff81c11612) (w 0x2de13c80b70539 0x162213cc34106d9 0x14a214ec58507aa 0xd142c243d58996)) (q (w 0x142c38e4b358a96 0x2ce6343868e966f 0x1c7a59dc4d70a59 0x9e259ec71d0a16) (w 0x12ec59b4b3f85da 0x15bc38f81cd03fe 0xb842b74b3789ae 0x152c4df8b3c9683))))))) (q (q (q (q (q (q (w 0x2cf259bcb3715f2 0x20942964b438996 0x2d165a18b370e36 0x1c245a3c50d0e3d) (w 0xd9415c856a9693 0x64424986550c1e 0x1c3c176856a9697 0x15242c3831b1696)) (q (w 0x28e41c686c10e2e 0x10c438d852909f2 0x2be429683ad07d2 0xeb65a28b43166e) (w 0x152c2c382930ad5 0xeb65a18b45075a 0x1c7259bc3ff0719 0x119c38a4b438996))) (q (q (w 0x12ea5a5c48f168b 0x110c3724b4d89a6 0x2d3e03381448dcb 0x10c421d856f0e45) (w 0x2d4e16e88cc96a3 0x162e23e83590b15 0x1d925aac2dd0561 0x110c36349119222)) (q (w 0x10ec5694b578f16 0x110c3694b598fe2 0x10f43fc4b5b8876 0x1b3a5aecb5b0dba) (w 0xdca5afc7cf0892 0x101422f4b6185b2 0x2d745af87da96c7 0x2d9614882b096bb)))) (q (q (q (w 0x1b62335c66b0af1 0xdb25b3c7f5087a 0x18c1234b6986a6 0xac4063827480c7) (w 0xd3457c4b6b856a 0x18c1254b6d86a2 0x2dbe1ee807480c7 0x5740b1858900b6)) (q (w 0xbb41738af896e3 0x1db4507853696e7 0x80c1254a0f880a 0x2dde26b83d696eb) (w 0x2d7252fc17114bd 0x15a25bcc4310ade 0x12ac1c584a708a6 0x84c5624b7b870a))) (q (q (w 0xdba5bec315062e 0x1c5a5bfc2ef067e 0x2186430869b0326 0x48a5c0c54d0719) (w 0x153c1c64b8381a6 0x28e41748b82970b 0x2e1e2188a7e9707 0x140a02fc05f07a5)) (q (w 0x129c4e043d38952 0x188e04786228a07 0x239a4e0c86115c9 0x66c3c148e7832e) (w 0x2d6e5ad8b5e95cb 0x19da5afc19716fd 0xfdc5704677801e 0x2c3e0e48b0e95c3))))) (q (q (q (q (w 0xee24d6c1711359 0x242459743b986ee 0x29f60c68a7c965f 0x2dda2c5c1c90b15) (w 0x72c5c14b7f8382 0x262e0e4898a9707 0x1312278c4a109e1 0x1c07d44c5893e)) (q (w 0x72456140f981f2 0x28760058a1c81f7 0x2b0e00185ab0109 0x2baa397c79b0e5d) (w 0xd3c1b6479b96ea 0x85a5c5c2d31713 0x2e361238063045a 0x2e3e57582d306d9))) (q (q (w 0x92a33ec3810cf9 0x261a5c8c079039e 0x25625c9c2d905a6 0x12a429449599066) (w 0x75c4804b95894e 0x19f426e4b9783c6 0x12ec1d584de89bb 0x137e0ef8b6a8757)) (q (w 0x93233ec1e1035d 0xa5c2b54b9983c2 0x24c048861e9737 0x15ac14882b2973b) (w 0x2e865b6836e973f 0x195a126c00f0499 0x2e8e004800d001e 0x1db43e74ba59016)))) (q (q (q (w 0x7341d54ba78fbe 0x2eae29d87dc9753 0x50a46ec46911b9 0x22442bd4bad818a) (w 0xedc02448919402 0x2ec61fd819c975f 0x2925d9c3dd00ed 0xcec5754bb5811e)) (q (w 0x8541884bb7867a 0xc52188c00b018a 0x71c48386878d0e 0x13ec2c449078676) (w 0x13ec2a88a609773 0x2ef611683129777 0x2efe405853b101d 0x3c32b853b1125))) (q (q (w 0x2f065df8009001a 0x24006800f0369 0x78c1d54bc3894a 0x2f1e1358676978b) (w 0x18025e4c00f035d 0xbb41b645d78bae 0xc5c03381428c03 0x3843b64067956a)) (q (w 0x4a409385949797 0x2f3e1f78490979b 0x634387816f06e5 0x242c426861e97a3) (w 0x2f564e1856c97a7 0xd1c5e34bd79172 0xaca5ecc319062e 0x77601781dd178e)))))) (q (q (q (q (q (w 0x187a5edc20f048d 0xc6c1894bdd964a 0x2f86221876c97bf 0x154a5f1cb07149d) (w 0xa542808afb0d8a 0xa415a45538a02 0x9ac2aa46c58056 0xc64030895097cb)) (q (w 0x2dd45e34be78626 0x2fa60f086c50562 0xac226ec4dd07ad 0x77c5e34beb83c6) (w 0xdb25f6c2b3056a 0x11cc38b4bef8612 0x2fce5d8852c97e3 0x61c5e882eb0d81))) (q (q (w 0xcec57c833f0dc2 0x133c59e4bd1867a 0x13b41f48a3297eb 0x23a45fa85290a5a) (w 0xcec57c831b17a2 0x1c9438b8473067a 0x28ce19f86e10682 0x17fe18d85ff0a51)) (q (w 0x15ac5e8ca370add 0x2fde17684d317eb 0x13c4262843f0ab5 0x13c63358532898b) (w 0x1b0a335c3450629 0x2436a800d001e 0x10cc44a46d58daa 0xf3c11181fb074a)))) (q (q (q (w 0xd9c1b4883d0922 0x181c325809b013a 0x2762e685c70b5e 0x3c00680090cb1) (w 0x75c15a41fb9006 0x83c55a43a585be 0x3c00481b097f3 0xacc14981ff17f7)) (q (w 0x14344084bfd856e 0x30061ce8bff8a1e 0x2174601c12b0de5 0x142c3ce4c0582d2) (w 0x14340fd4c078f3e 0xce26580329813 0x7ec2868247130d 0x3400481af0362))) (q (q (w 0xd4c2ab8ad3001e 0x15c2605c36d069e 0xfcc29485811472 0x7141aa819d0a5a) (w 0x302c26b836d1642 0x66c1aa8bf28ae3 0x302c26b8b210ae2 0x4ec601457186da)) (q (w 0x91c28689de97e7 0x240fd81af0362 0x12a427d800d001e 0x277e2b882ed05ce) (w 0x18ea601c3410625 0xd042c24c0b8a1e 0x303e28787fe981b 0xbb41738c0b0012))))) (q (q (q (q (w 0x303c0064c0b8ae2 0x15c417382ed1816 0x302c607800e9817 0xcc2b882e705da) (w 0xbb45e182dd0466 0x2baa605c57105ce 0x302c4c38c0f972a 0x261e2b882ed05ce)) (q (w 0x2982605c50b0fad 0xd4c2b885290aca 0x1dea4c3c9df130e 0x1b3a4efc6cf137a) (w 0x1b5a608c0ef01be 0x143c3f24c138a1e 0x14a42658bfe982b 0x306628687e6982f))) (q (q (w 0x3400780090e81 0x57402d80749837 0x85c124416382c6 0x1b8260ec0050056) (w 0x1baa60fc1310276 0x3843c94c21825a 0x1dea611c6c90e1a 0x304660886c701c2)) (q (w 0x5e60bc817d0d5d 0x306a612c00d0021 0x2431d4c1b8fe2 0x309e3ff800d001e) (w 0x14b2614c50d1035 0x94c1b34c2b87f6 0x30b63d686af1382 0x297a617c0ef0549)))) (q (q (q (w 0x9541b34c318256 0x171c3fb8c338c0e 0xafc0bd8364986b 0x30e60ee82b4986f) (w 0x1fda61dc4d31405 0x30fe3fa8c3d8a0a 0x71c4c68311035d 0xac4159802f052e)) (q (w 0x2802017c291052a 0x222c4a14c418c7e 0x94c03f88309287 0x2b462028ad09887) (w 0x123c0f4c53903d1 0x129c2b44c458af6 0x95c3db4c478956 0xaa4123425792ba))) (q (q (w 0x11b4448495d8626 0x71c2f5446d8666 0x20ee41d845c8bd7 0x22463bd8c1113cd) (w 0x279e3eb85050fb1 0x78c4794c4989f6 0x313611880a69897 0x5a20ecc1d90495)) (q (w 0x186a627c13b00fe 0xcb43a74c5188de 0x314e1178af28e9f 0x3156238846f0c39) (w 0xad2628c47118a1 0xc5262bc1e701ea 0x2dd41d54c5984de 0x84c5f34c5b8976))))))))) (q (q (q (q (q (q (q (q (w 0x317609f887c97cf 0x23ea62fc0f50239 0x119c24848fb810e 0x318e048824898c3) (w 0x92a632c0930495 0x18b2633c09303c2 0x111c23384710d2a 0x14444428607088a)) (q (w 0x884331462d86ca 0x15f420783bf073e 0x1a2422d8491091e 0x17f42fb86430ca2) (w 0x4ec43683051076 0x20ee0c1832308ce 0x2d32634c4cb0ad5 0x175427b4b4d83b6))) (q (q (w 0xf5411683d689ef 0x12b43ec88e318d7 0x31be0c187ce98db 0x102a638c50b0fa9) (w 0x14cc29b862f0a7e 0x3ac274813b1512 0x24e4180830301ca 0x181c3a185f70d2a)) (q (w 0xc06132832306ca 0x1f3c51784670f99 0x1f6463783011162 0xc8c39b87bd0a0a) (w 0x1f5c638877b0f52 0xa9a180c7130f26 0xd4439c440b839e 0xc1403c8a8489d3)))) (q (q (q (w 0xbac39c462f82d2 0x239c1b8837306a2 0x73c1234a85832e 0x17442d0862e98e3) (w 0x31d628287d698e7 0x92c10481cf0b45 0x2bc43b45a38492 0xe7c29f85410792)) (q (w 0x15ec2be814b02ce 0x170c2cf8491091e 0x31cc2fe86550d26 0x1bc409584730606) (w 0x1f443de80ff150a 0x13a61a684e88a7f 0xdcc3ed8b7f033a 0x25f415c82c306da))) (q (q (w 0x30442d18079011e 0x15cc3e7853f0d9e 0x1f643bd82650e26 0x14fe3c987d70a0a) (w 0x16443ed8b5d006d 0x16ec124858d18da 0x1e4029807d0266 0x277c44886ab0bde)) (q (w 0xdc415c81991272 0x141428587d506da 0x2a143678c110fae 0xca419383250de2) (w 0x1f443de853f0636 0x99438985730e6e 0x31c2099c7930ef6 0xae443f82a10452))))) (q (q (q (q (w 0xc02192c37106e6 0x2a1436741338266 0x14fe0bb817d0de2 0x5b6182888d02d9) (w 0x1bc4192812b11a9 0xdc418d87930ae6 0x2c242cc8938864b 0xc9454284e91822)) (q (w 0xc6c3c9877b04ca 0x1c4c1b982b906e2 0x4ce180813302de 0x24b2180c3ef18c1) (w 0x1064057801b073e 0x12442bd83cb009a 0x52c0b48167091e 0x167c3288689029a))) (q (q (w 0xc0c2fe85f70b86 0x2be194812b08e6 0xc96146828b06d9 0x15061ab83590e71) (w 0x16662e385f70c5d 0x168e2c483af08f9 0x76c3ea462f89f6 0x21de3eb8b8d0a16)) (q (w 0x13022d1c7d30b46 0x2aba43fc24b07ca 0x302c3ea48d58056 0x2a2557c1db13bf) (w 0x11a452d4b09808a 0x104e209854694b7 0x151e2cc813b0f99 0x161c2c188770a81)))) (q (q (q (w 0x160426b85288b33 0x168c39c45418a82 0x152c3e985410c5e 0x22c42cc8c750fb2) (w 0x1e4c2a3860706ca 0x15063d481330fba 0x1f5426683f70a59 0x1f5c2a7850b071a)) (q (w 0x1f4c43b84f90e72 0x4cc3ee8c4913ce 0x4cc3ee85870b12 0x150638985410636) (w 0x20f427c851f0fb1 0x15b43e784311472 0x4cc3ee87d30b06 0x8a411685888a8f))) (q (q (w 0x9242a3854b0e72 0x4cc3ee824b155e 0x153e27d87388a8f 0xae445880790a8d) (w 0x19441b2836702d2 0x17f42cf85f70c0e 0x4ac3bd82650606 0x1e4c3d486f10642)) (q (w 0x1e4a2a0c7130a82 0x1f322a3c77b04ca 0x17bc2cf8581905a 0x1b3c60882bf1272) (w 0x1ea43bd87930a82 0xefc49645418e26 0x3ac02b8599881e 0x116c247849101ca)))))) (q (q (q (q (q (w 0x1944416885d138a 0xc0c2fe859f0c86 0x1f341cc87cf0276 0x1f4c3e887bd08fa) (w 0x168e23087130e6e 0x1632495c12b1255 0x5a407280eb009a 0x87c2c8812b1322)) (q (w 0x17f42e1859f029a 0xd9415e82bb0606 0x1cdc3e887bd06ce 0x4ac23087a90ef6) (w 0x1dec2d186f11256 0x1542cc45a38e26 0x123c24880e501d6 0x5a418389c508b6))) (q (q (w 0x17dc31e865102ce 0x4ec303860d0b8e 0xc1c44489c48b33 0x3ac2c6805500ae) (w 0x4ec0b3816901ca 0x123c201844a80ab 0x171c46c864b08b6 0x6e430c80550b92)) (q (w 0x1ef416082bd0b22 0x3fc3bd87370fa2 0x15e3d4813b0732 0x1f640ca83ff1611) (w 0x164412e825f0d56 0x1ef40b4805500f2 0x15609d87370fa2 0x96c314825d07e1)))) (q (q (q (w 0x186c30e85d90372 0x123c248840f077e 0x236432589c508b6 0xda402a85c90b8e) (w 0x1f3c09d859900ae 0x1bc423e87cd0732 0x168c18f8321063a 0x1cdc3e987d10f7a)) (q (w 0x118438987a90ef6 0xc7c207837c80ab 0xefc22d829f091e 0x192c61b82c506d2) (w 0x166451388d90bda 0x25ec2e485cb0b8e 0xe643e7813b105a 0x1f443de847d0f9a))) (q (q (w 0xafc23087370fa6 0x4ac3338c3080af 0x304402b86f10642 0x151c2a080550d9e) (w 0x4cc3ee877b0f26 0x1c4c63787130f52 0x168446b40558f52 0xa542c340578caa)) (q (w 0x96c599873884b7 0xd54542836d1236 0x96e02a81330fba 0xdb415c82e51121) (w 0x269c295425f869e 0x11a463988770caa 0x153a14fc7930256 0x16244f3837d9666))))) (q (q (q (q (w 0x96c378812b04be 0x4cc3ee87cf0a7e 0x97e02a836d0f26 0xe6626188431595) (w 0x123c32a85d10b01 0x1f3c2308c1116ba 0x99455289c487ff 0x192c3eb85a10c7a)) (q (w 0xfa43e684910caa 0x279c23084fb0a56 0x1f6432a8bce8807 0x4ac234829f18e6) (w 0x66c35587cd0f26 0xc6c29f82eb06e6 0xa7e1a9834f0e72 0xb0c448444b8fba))) (q (q (w 0x1bc4095844b0d9e 0x1dec29f825b04be 0x1f3c3c9813300aa 0x1bc212dc7130fb6) (w 0x1ce212fca85053e 0xdb417282eb0806 0x2a14378812b04be 0x96c3bd853f07fe)) (q (w 0x1e4c09987dd00aa 0x279a12dc7130f9e 0x4cc3ee825b130e 0x14343eb405580aa) (w 0x14e421889be8267 0x13b41f48579107a 0x1f6447183d50a5a 0x107c4c5425b8faa)))) (q (q (q (w 0x238c63483d70ade 0x1d8212fc7d50fb2 0x15602a829f8266 0xe321ffc4c31855) (w 0x100e295890d07b6 0xdba225c265015d 0x119c2bd453f85ce 0x16442ed81ac8a83)) (q (w 0x14cc20985368a8f 0x165c2ed8675035a 0x104e15e82bb0b22 0x153e04180810b25) (w 0x100a2c0cc110e25 0x12bc0d64403883a 0x15740d6c65b09c2 0x22e44198c510af2))) (q (q (w 0x18b4304860b088e 0x60c1b288850a22 0x1e4c3e783230e26 0x1f745d587bd0fa2) (w 0x18c56245998fb6 0x78c56482b101ea 0x1b3c14f805513be 0x1f6c2cc82b9059a)) (q (w 0xb5c17087388b33 0x14b427e8a348b47 0xff459b45c38a56 0x142c12d45c38b86) (w 0x182430688b90ca2 0x97a12dc3230f9e 0x96c1b282b90a16 0x1e4c3ee83230fae))))))) (q (q (q (q (q (q (w 0x96e38985130b32 0x279a12fc071014d 0x18c593425b84b6 0x16660f18ac90562) (w 0x2cc212dc25b0f51 0x1c4a2edcb2f0522 0x1ea412d86198306 0xf8c125425b8f9e)) (q (w 0x14ac1f0824a8c53 0x1d6c125462d89f6 0x3642b086830cb7 0xa2c16a82b716ba) (w 0x1304261862d0e72 0x142c3ea81e310de 0xae43eb81cd1666 0x18b638987db00aa))) (q (q (w 0x17dc416885b0605 0x4ec1b386070b8e 0x142c2cc87d48ccf 0x15431686758fae) (w 0xa5414985848c5b 0x210e0318b288eb7 0x1f6242dc0631541 0x1f32316c25b0c5a)) (q (w 0x1834328849108d2 0x162c378832106ca 0x14ac1d7856507d2 0xb5c2d1837d0a52) (w 0xdf602a87930572 0x1f641be867500a9 0x96c3d487cf0c5a 0x26ea12dc76118ea)))) (q (q (q (w 0x4cc12d437d840a 0x1344227856e84b7 0x186412d456585c6 0x2daa12dc7a90f9e) (w 0xa4c158458b83ae 0x34c1ad45a3851a 0x119c4b98c4e8c5b 0x1441138ad48ceb)) (q (w 0x15f406d80dd07a2 0x22e44c8814d060a 0x19342e885c50b42 0x14609583290caa) (w 0x96c16c84e906e1 0x37612d837300aa 0x2042113c53b0e05 0xd921e8c8131206))) (q (q (w 0xb043c447618582 0x183c44c836504c2 0x1ba2409c48f0caa 0x1e6c1eb48778582) (w 0xc6c1a18813172a 0x1982444c249041e 0x7940ed872b04de 0x218c3c3850b0f0a)) (q (w 0x73c444831504c6 0x92410782130496 0x218e24786550be2 0x1ddc444c0ef0ed9) (w 0x192c318870f0f56 0x218e24788631123 0x1fac3c588890e45 0x123c325863110c6))))) (q (q (q (q (w 0x124c04b836890c7 0x167c328860714e2 0xb0461785ef0e86 0x240e3d5877d0e2a) (w 0x18dc4da845515c5 0xb0461785ef0b3e 0x119c3dd878d0e4a 0x119c3f5490d9206)) (q (w 0x24344c5c8231257 0x218e12581cf10c6 0x269e18a831b0a21 0x29fa013c027023d) (w 0x73c481c903121a 0x142c0f288149377 0x26ec40d89c58cae 0x5bc4318125027e))) (q (q (w 0x26ee12482130496 0x2e8c0ed850b1029 0x206c107824b0686 0x9bc33b49e78492) (w 0x20540f281db0cae 0x4fc4e24a358a16 0x206c4f38a35062a 0x83c4dd843b16b2)) (q (w 0x68412582490426 0x22e44f188129377 0x1982409c48f0c9a 0x2fe40dc826f03de) (w 0x204c18d8331062a 0x2b409c80ed0b26 0x1c2c395816902d6 0x1e0439487790efa)))) (q (q (q (w 0x19543078a8b0ba2 0x14b43904813891e 0xda42b082610986 0x1e440982c114e2) (w 0x183c04983e311fa 0x193c41986550ba2 0x29c43bb4813891e 0x19542e888130e1e)) (q (w 0x24ea409c079091e 0x29c457485c704c6 0x1df438a893b8582 0x1e440984670f56) (w 0x271610783d69027 0xc6c2618721062e 0xda41b2856104c2 0x24ec3924a358582))) (q (q (w 0x1e440987bb0f1a 0x192c495848e9027 0x1e2c3918a710b8e 0x119c4b9492b9046) (w 0x1cac550ca711277 0x24c5ce8893111e 0x24ac4098141027e 0x582409c07905f6)) (q (w 0x15f418d8bf916de 0x207c068852b09da 0x24c23383010cae 0x2a963f588fd07c6) (w 0xaec15e82590371 0x272557c36506ce 0xcc4196859704ba 0x124462a8c51155e)))))) (q (q (q (q (q (w 0x29c42e3864b0c0e 0x2a9409f86569597 0x22e432588fd0126 0x1c8c53885c90b8e) (w 0x204c21d88b51046 0x6840b789bb00f2 0x143428780b4954b 0x1df4584c46715ab)) (q (w 0x2d2a593c7290ef2 0x18342e3865114e2 0x94c4a34b298c0e 0x1c3c55087aa928f) (w 0x2c9c550cb29128e 0x251a593c70b00fe 0x1c5438784671102 0x2c9c440caa100fe))) (q (q (w 0xb0403f89d89543 0x1eec3c6872504a6 0x1fc49549d99542 0x2b724ecc9d90e46) (w 0x21cc1f582bb057a 0x2a860778acb1062 0x208c391825300fe 0x1f2440487510f72)) (q (w 0x10ec21c8433116a 0x5bc552839d13b2 0x2b762028534954b 0x2f1a593ca910371) (w 0x7842f08bd9041e 0x36415982b5074a 0x242c0b4816b024a 0x7844798be88bc3)))) (q (q (q (w 0x1f8c39e852b0a5a 0x124c23387e907d2 0x171c325848f090e 0x178648588fd0bc2) (w 0xad410481cf0485 0xc6c09280d9062e 0x17441b3816902d6 0x14b22f1c60f0bc6)) (q (w 0x119c3f483e9139e 0x1a0c24784870926 0xe7412985e30caa 0x23f45e948f38bc2) (w 0x2b5656a839c939f 0x1c4438a8467139e 0x142c32c49cf8e0a 0x19f41254b298c76))) (q (q (w 0x1e403f839d11fa 0x19f648589cf11e6 0x1e9c39885e115a9 0x1cca479c7ab08ce) (w 0x1d7447e824b03c2 0x242c479807900fe 0x178a33ec67d0e1e 0x17841ce88f384a6)) (q (w 0x92c0f086568bc3 0x1e403f877111fa 0x119c24786550bc2 0x1ee4391890b0fd6) (w 0x78442145e18cfa 0x18c0eb8bd88cfb 0x224c3b8c2130282 0x14da4e7c80f0cfa))))) (q (q (q (q (w 0x24fc05b80210962 0x18442f284050eda 0x1fb42b08463117a 0xfb41e3852d0986) (w 0x121c249882107d2 0x19543398683091e 0x1fc12985e30c72 0x208c39289cf073a)) (q (w 0x17843e5880d0f76 0x28a205bc90b05f6 0xb2c50a45e18426 0x1c1458487148bcb) (w 0x5045ec49cf8e22 0x210c32b81d70426 0x1641dc4a158cfa 0x101422c845b0a1a))) (q (q (w 0x1fac233849107d6 0x10ec40484330872 0x178c02cc6550c8a 0x28541ce825300fe) (w 0x285621d872316b2 0x2dc21d87b91046 0x5bc0d08aa51216 0xd942ba848e9453)) (q (w 0x181c3258aa58abe 0x2b562e585c71066 0x194430386791549 0x30ba552c5ef0e86) (w 0x269a59bca711722 0x26d4151812504c6 0x2b54552869b01de 0x1af40b786a30582)))) (q (q (q (w 0x425a5c43b0d4e 0x1dc6359867d0ee2 0x1a743548b090d59 0x1dc63b886a11613) (w 0x2d66485816f0342 0x2d2a5b7c3330d15 0x1af435d843b16b2 0x22bc6174a299452)) (q (w 0x240c3c58723136a 0x218c1258125039e 0xae44ec839d1026 0x186c54681b8915f) (w 0x96412e88b90c0e 0x2a842e485c707d6 0x240e2338a711596 0x4942f7859f1369))) (q (q (w 0x2c0c18a8a8d985e 0xae412589e7039e 0x240c3f549e79016 0x240e3a888090f92) (w 0x1e403f89e71221 0x10cc45a87231206 0x22be457843b0872 0x92c43181cf1519)) (q (w 0x10ec4ec87731026 0x22bc411878d0e4a 0x243424748638572 0x204c12581cf1122) (w 0x1ddc21d88810eba 0x68443187bb0f72 0x1aea409ca2902de 0x204e40988639696)))))))) (q (q (q (q (q (q (q (w 0x91c12580930361 0x269a448c8fd14a2 0x22be15c88910552 0x5a403c8b991121) (w 0x22bc0928141027e 0x2bda448c2b915aa 0x5bc457889102a6 0xfa4296890e9123)) (q (w 0x19442b084930986 0xda4305860d1066 0x5bc448839d04a6 0x2572448c1a10572) (w 0x2bac457c20f068e 0x340d782b6921b 0x24465e3800f0012 0x2082486c80f1219))) (q (q (w 0x121c24984c314b2 0x20cc32889d98ac2 0x94c1b4860b0c1a 0x10ec448890d073a) (w 0x22460d082b902de 0x2f64486c22b02c1 0x171c0b4812513cf 0x94c03f83690c0e)) (q (w 0x2e941a388af073a 0x5bc448880b0e46 0x279a405c1a10572 0x24ec3d549e7868e) (w 0x1fc4f3812502d2 0x2bf421d88af073a 0x1ec438787bb0f72 0x42c0b781a11016)))) (q (q (q (w 0x204c16a82df0222 0x22bc350480b9452 0x244421d81a11612 0x202c35986bd0d76) (w 0x42c40982df05aa 0x30aa350c16f1452 0x5241b2480b899e 0x194430389b5091e)) (q (w 0x5262f787430b3e 0x1ba4409c47316dd 0x1ba249dc43b0582 0x141437f4a2995b2) (w 0x2cdc5144a8d8dfa 0x1b8421d8aa515aa 0x24ee21d893b1356 0xc5418c822906bd))) (q (q (w 0x148c296882086bf 0x181c2b083690986 0x172c2e383e91066 0x1fb2291c167131e) (w 0xb040778523025a 0x28a63c687030e4a 0x1faa49dc43b1276 0x275c40f4acb8e8e)) (q (w 0xfa440d895f0afa 0x22e4325895f8922 0x5bc56585c90b8e 0x65438084730e46) (w 0x1e2c41183331046 0x1a840ca893b0e02 0x1d1c3d5493b82de 0x11cc24786550ba2))))) (q (q (q (q (w 0x1ee437687770876 0x2924ebc70f0f76 0xfec046852b1766 0x278e1fd89e295b3) (w 0x95432687891172 0x11cc1998a7d091e 0x4f259bc43b0dd2 0x5aa5a5c0030b7e)) (q (w 0x2b545528c2f0482 0x10ec59b82c101de 0x1b8416089aa954b 0x28a421d8aa50e16) (w 0x49c2a74a298876 0x93c2e88a71136a 0x26ac24782bb0caa 0x15f2552c47314fa))) (q (q (w 0xaec127861b0792 0x192c1b3849112fe 0x17242e388b90c0e 0x2a9421c84331596) (w 0x1e2c39184730666 0x20243a888230e02 0x24ec1ce8a290f92 0x1a840ca816f13ae)) (q (w 0x21e0438248849f 0x92249dc8fb0ca5 0x36403c82b3061e 0x275e092816702d2) (w 0x213448588131275 0x24ec47d88929277 0x24ee426890b0876 0x195a514c0d913f9)))) (q (q (q (w 0x242c426893b11f6 0x2b5628686fc9277 0x14cc2bb84e10df9 0xc6c18a8263044e) (w 0x193434a88b9124a 0x2cde48a848f0c96 0x49448a8a7f0de5 0x204c21d8b370876)) (q (w 0x8b418b48138876 0x20725b7c22f166f 0x2e661ce8b918a1a 0x1fb2409c8131276) (w 0x30a41ce4b9d94fe 0x654409893b179f 0x142c40d481382de 0x5a25e9c8151277))) (q (q (w 0xc6c4924be98476 0x30c63dd8c0b862a 0x13840fe84af0a8d 0x14cc2ad8337066a) (w 0x14ec49289450abe 0x1a5439887af04c6 0x20cc32688b90c96 0xcd6239848f0c9e)) (q (w 0xcd41598a291861 0x193445c86550ba2 0x1bb4239843b091e 0x1c3c19ac7b90f76) (w 0x6540b7824f1026 0x89c2af424f8d42 0x89e15c864f1066 0x89c19bc915091d)))))) (q (q (q (q (q (w 0x89e21d82b91356 0xae411389170dd9 0x1a3c1af42278876 0x148c151812504c6) (w 0x10ec15c80ef0292 0x2e622a3c7030f76 0xc6c18b8917841e 0xcdc32a860f06ca)) (q (w 0x24a43b949458f76 0x7e403c81b90a9e 0xda40b485610656 0x183c2e8883306ca) (w 0x20343e586550c9e 0x39c19b82190eaa 0x24444a281250a46 0x151c3c682df05aa))) (q (q (w 0x1eec40787030e4a 0x7e615c843b044e 0x183445c865112bd 0x11cc19982278c12) (w 0x1ee4411870112fe 0x93c15c810b03f2 0x93e0b786a1032a 0x2ec198825d125d)) (q (w 0x2b8c1b283691516 0x167c31b8607136a 0x17bc3a1807b00fa 0x269c13182a315d2) (w 0x3bc3e0873f0fde 0xc6c493432b8e2e 0x151e3fd87f9062a 0xcc412e8b270fbd)))) (q (q (q (w 0x26d41b283691516 0x1d0c03e859f0c0e 0x1fbc1518ae90bde 0x1c5c07787c10e7e) (w 0x187423587de8d43 0x1ec03e80b90b2a 0x181c2e38a71136a 0xc542a3831b06ca)) (q (w 0x1fbc1958435087e 0x98c38b87c10e7e 0xcae3fc87fb0d42 0x251c0e78c650739) (w 0x171c2f68607185e 0x4fc4da87410b96 0x173c19581250282 0x1eb438b87f90efe))) (q (q (w 0x23440ef8bfe8657 0xb7c24c890b0562 0xc541a183471836 0x10143ef45478632) (w 0x249e34a86a18a6a 0x26404d83a30075 0x3b40738593009e 0x13e2d3816902d6)) (q (w 0xe7404dc84d11a1 0xc5c0dc804f00fe 0x24a618d833106c6 0x249c2d68689124a) (w 0x1f0439f87ef01fe 0x151c29d827104c6 0x19e24a2c2cb058e 0x2e5c421495f924e))))) (q (q (q (q (w 0x13b4290839d0fee 0x1fc42bc8c2d06ce 0x24a434486070f5a 0x1fbc07f89270b5a) (w 0x9c413187c10e7e 0x1abc38b85470a76 0x1fe43d682cb058e 0x1fcc43789128a43)) (q (w 0x19b42998495095e 0x156c26185210b92 0x14ec131895f0abe 0x306a257c7f90a8e) (w 0x1fc408882df13ce 0xf3411087068a43 0x2a2c344857906ce 0xec04f43cd8c0e))) (q (q (w 0x13c1e383cf00fa 0xd8c0dc85a70cca 0xb2c4a283cd0662 0x1f0439f87ef01fe) (w 0x181c54585ad087e 0x151c131853b124e 0xe7404d8316809f 0x13c1b2891d0636)) (q (w 0x9c413189270c0e 0x1a82027c5470a76 0x12bc02785c90cda 0x98c135853b0a42) (w 0x1abc3fc816f0a8e 0x19ca04dc7ad0e2e 0x1fc04fc5350bc6 0x1d9429d840504a6)))) (q (q (q (w 0x3d4159884d04c6 0x24744148168879f 0x306c457876500fe 0x12641e782b905aa) (w 0x50409f87410fbe 0x1c5c195809b024a 0x1fec3fc87ad02de 0x26e0d0824f0d5e)) (q (w 0x10fc30e84771249 0x2f3413189a7086a 0x30bc151801d024a 0x1d0c45c8a71136a) (w 0x25fc30386090b8e 0x1fbc3bf85cf01de 0x1c5c3fc87c10e7e 0x1fec3d686f50666))) (q (q (w 0x6fc1098912879f 0xd7c18c82b301ea 0x27342ad44359216 0x13b426283cd0fee) (w 0x15ec2bc82cb08ea 0x19e4344897f1516 0x98c29d89270c0e 0x1cfc3f78435079b)) (q (w 0x1eb437a83330f82 0x19940d644358ff6 0x11dc29985790aba 0x20cc492853b0a22) (w 0x182c13186951172 0x25fc1af86070c12 0x1fbc21a82b905aa 0x1eb437a83330f82))))))) (q (q (q (q (q (q (w 0x245449241ad8ff6 0x3640b385c91172 0xf3409287fb0566 0xccc3e0873f0fde) (w 0x2a1a1e6c7fb0dea 0x52c2a28543009a 0x17041998885029a 0x3fc48a897f0c12)) (q (w 0x1fec09287c10e7e 0x5a407680e70dea 0x25fc30385c702ce 0x6b409283cd0572) (w 0x65437a8717079e 0x1eb43fc87fb0136 0xe72026c16f049e 0x26e11d80790f36))) (q (q (w 0x1a444c81ad94e2 0x24242b6856b0862 0x198426b8788849f 0x147c2b781ad079b) (w 0xd9c24784910862 0x1a4c348860f0ca2 0x242412785390af6 0x1a8c13083cc849f)) (q (w 0x172445c8c44879b 0x6e221ac5c70c96 0x8842958c510e9a 0x10fe2bc84ed0942) (w 0x11d61ba8379085d 0xc0d581a7054d 0x7c204813d0b7e 0x2b8c23a842d00a6)))) (q (q (q (w 0x1df40778a71136a 0x1ab223bc7430c62 0x124c3be8a71012e 0x11dc303864b06ce) (w 0x102405c853488ef 0x128430b85bf027a 0xd9c30488b90af2 0x26d423a80530136)) (q (w 0x1a543be80ef14e2 0xf3204dc9090c62 0x26c3038367035a 0x10e42b6856f0a72) (w 0x11bc23384770862 0x26e484824f08e2 0x184401184b50721 0x128c29788bd054e))) (q (q (w 0xfa428f839b087e 0x11c42498ae3085a 0x4f6077847508de 0x165c27081ab0a65) (w 0x88428c8c550cc6 0x15b429c85790942 0x11d409e84310872 0x1df40fa80ef0576)) (q (w 0x11c4237846706ce 0x17b445386070c96 0x171c21a866d1172 0x26e04d85c90b96) (w 0x69c00e80b91695 0x30bc151847500a6 0x1df40778a71136a 0x1d0c318824f08ce))))) (q (q (q (q (w 0x26c1b286070b8e 0x8dc125839c8137 0x1ab209ec079039e 0x94c1ce41ad80fe) (w 0xd0c1a3809a8443 0x51c17d83150636 0x243c0198bfe846f 0x44c06a8a3e879b)) (q (w 0xd1c18b822b02c2 0x6540a382fb0136 0x29ec1f3443f82de 0x181c03c863108e3) (w 0x2c8a23bc36710e6 0x1dbc26d85118126 0x3bc03444db8a56 0xf640df84db08ee))) (q (q (w 0x1d4218844f07ba 0x15b42b5805f00ba 0xa44137831702c2 0x70c0e3834301a6) (w 0x1340ca8237087e 0x135c1e8443f82de 0x174a23bc56f0ece 0x12d41c886210fc2)) (q (w 0x10b4249839b0046 0xa9c0d384770862 0x171c2f688a70c96 0x3bc0b78a710b96) (w 0x2dd45fa451983de 0x146403c81ad073a 0x242433b8263032a 0x171c2188ab68a33)))) (q (q (q (w 0x11c2290ca7108ee 0x17403a863107b2 0x123c0b0864b00be 0x1e423b84310226) (w 0x19dc28c84670a42 0x134484819502de 0x2a82238c0ef062e 0x11bc23386ad0fc2)) (q (w 0x123c24981a70736 0x192c1538475085a 0x172c2e385ed114e 0x14d2237c0ef14e2) (w 0x15d43df8b4b0812 0x123c02981a708ce 0x19b432589b5054e 0x18cc31885d10be2))) (q (q (w 0xf9c1c7842d0c72 0x4c26d846f00f2 0x113c1ee83d9037e 0x17c02e80750862) (w 0x9bc0b0856d0ad6 0x11c40e180d30522 0x51c026816f05f6 0xcb41988263032a)) (q (w 0x1026077831b062e 0x8ac0b080d104e5 0x65411b8409038e 0xc6c18b816f009a) (w 0x1a423b4409887e 0x136e1078aa888e3 0x1a42b682910cee 0xc6c18b840908e2)))))) (q (q (q (q (w 0x6540b78237087e 0xe7211bc04d1212 0x1872204c25313da 0x10fe21c843307d6) (w 0x88435645198922 0xd9c04d8467041e 0x171c30382fb086a 0x124c1f68c548137)) (q (w 0x165c2188221891e 0x1cec00481ef08ee 0xbec44786ad0fc2 0x119c47041ef9212) (w 0x243a0f7c12503de 0x83c116839d182e 0x26c198832d03de 0x172446c81470626))) (q (q (w 0x229c23a85c70c96 0x3bc09289b50b96 0x8e4123839c8137 0xf242bb41ef839e) (w 0x10cc62a861d0922 0x9cc04d45798872 0xd4447409b827e 0x11bc233838f00f2)) (q (w 0x43408a848f085a 0x15b40e781ef0862 0x98c1878291054e 0x17b4077819505f6) (w 0x171c32585cb114e 0xd60b78125136a 0x97615e825d06d1 0x9742cb85790441)))) (q (q (q (w 0x11be35687e10e76 0x128427185170cc5 0x15dc1df84390866 0x119c4c9848f0922) (w 0x14e4237ca1f08de 0x5440ca80350532 0x172445c88d902a6 0x11d42e3864b0c0e)) (q (w 0x4944da85cb114e 0x26c13b80ef02de 0xd60a9819502de 0x15dc20084e30cc5) (w 0x236445c899308b6 0x17241f583ed07de 0x26e2338167144e 0x59c04d83310869))) (q (q (w 0x136c189409b88ce 0x14d22d3c66104e6 0x187433785e704d2 0x116c21c84330c82) (w 0xe3420283bd132a 0xfc2d382770a9a 0x364073811f0082 0x1a42b685390136)) (q (w 0x1a8c395877d08ce 0x54c01a87810ef2 0x4940a0813f02a2 0x6540b782fb046e) (w 0x1ac04d1212 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,103375185313602399407587400),(19,65288783413194361027068039),(22,127008761045127),(23,1103484725325373614),(25,75264524642109965081100456),(26,188588885043621818878769916346013421983942316197945375),(27,693282995252667918627511648273),(38,623996741318079951933791215703),(39,14363155214931157197987150010833379458648181171029943685210129),(40,480499473145944359174848778923432426545168),(42,12483739734),(43,1589803657770491930),(44,8762615004819518103937222629916689),(47,111611974123661),(49,11745411211),(51,914334090999971996),(52,14564114486),(67,96218677125259),(69,6899893027717365506078),(78,214768032062890090241803503869556212477074084810858510),(79,2085370154293110440578486220909164768560144398),(87,20771215915279992755492794126762762269),(90,17614339990117884059277381985326350368),(91,23021416341734270991076299475017458599245469974545),(95,534854176828936409132123234440),(110,102265320087638),(124,12215058583),(125,1117025214578606253),(153,704559),(158,3288653839),(164,51675705947773902220299130318660821021),(177,544755279439118145865691332752),(182,18136064199188363872485390),(188,79167052046361),(210,80273610948643),(214,648567827518971919),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,227),(234,2068969201561778894192116961984518),(236,96218609991815),(238,68915671629080378624761991),(244,136901546647641),(245,1035923583082487942),(246,1035927981128999046),(247,11408908327),(252,343036531121473490003181599904081757528096),(253,98967590600810),(266,95669055742090),(267,102266125508746),(272,8276094665860160089353457924046865),(275,794832463234256747209230352416),(294,564555066033151200969620537478),(295,214033354428786052034121083618972214798670229481455647),(296,102816485294234),(299,8855301942176215605295),(301,12886425686),(302,11806208971389213605905),(303,7674624745370176069774),(310,828762948898046099),(313,100067639189650),(314,102266662445202),(316,139101174456504),(322,14020088496554242416693),(334,9335115476167445512380),(335,1425494),(354,11806208973589042167833),(359,1292566082363932698),(384,106390084321065885076029457),(392,56826413405907541311021203),(402,12953493683),(405,41875712380232054693710031546501824529),(410,2810231487028109251840368551113271888444653599),(411,12987642820766038949920),(431,76169411027718040785748122),(446,1040455771153162409),(447,14794739153262386675778),(456,1468229558448218118),(457,136904701657289),(459,8486439133692984148102),(460,70424393500967193698295846),(462,1425454),(466,824254950418882710),(469,9150666051479267508390),(470,1139547611097038878),(471,16175169737),(476,32040223946946570214768650),(486,9187496462290378883119),(487,5111781296415045738977725579452448),(488,1966310),(489,138554371711148),(490,136905372827879),(491,138554640236716),(511,16174424169),(513,1085492869354692816),(516,6272591123272201281553),(517,1396207697397170198),(521,4125806661722728191423704442908684158197137442),(538,710652844971044110869247524896),(543,1010189298781429888547734175761),(549,20771215915279992755515312124899614749),(552,8892371100400816390344),(566,37783211917454912755327005),(567,2329656651395778611888173214915486594109530391763197624346),(568,9187307311105693655094),(570,188022327369750),(571,1121515066820468889),(572,2515266406971510306941989988876316),(574,1139536064882999453),(578,16913244316),(579,12987016787981636993041),(582,26599578080260235488075790),(588,100616656593031),(589,136355079839911),(590,9334921798841869369497),(599,185593172006746854070791727199176780957585565444399136),(603,12953550881),(610,4192710258614144095408718211193115768867061794),(611,1116992771535577142),(612,931039717331005828323848421448),(621,842273197487644726),(622,76171477306280015704719528),(623,8523233532751855911081),(626,8458680984928513353349666960007250),(628,869298643206905942),(632,4612208495364367941682),(633,106115422855328),(635,2271899778577775211286597128749090),(639,1139531665762648237),(640,1139544862250991788),(641,1080992019110232231),(648,15503581319),(650,4612231016111217016920),(652,67797767440828522608886877006640447505),(654,931027628072796158036596424736),(656,338951813125263824663597242983358528741390),(657,343025231344652386375351458842202022821910),(670,1693419986251063352),(671,1121502422705283232),(672,14020088509750865256508),(675,56524034377041947284152416),(679,122406174417886809864421391),(680,1117027413601517748),(681,9335169525958634315948),(682,138554908508340),(690,1121523314298642585),(696,1139547611097211064),(700,555403968284489056433938178999252209385504),(704,100065759379479),(709,6863017558368784343209),(710,14351864145614343323654),(711,1860017436120989718),(712,14315123789751604543522),(713,14942159955973048975366),(714,15089733908562725388294),(715,15089887040847405711394),(716,127005942538415),(717,37783396411922744837865497),(718,3481903),(719,3514655),(720,3547451),(721,103916131229862),(727,3481873),(730,3318037),(732,3449113),(733,3514649),(734,3547417),(736,3416349),(737,9187564041576107057297),(738,3547421),(739,3383583),(743,1116998272918749241),(744,3547423),(746,14647165183078376472610),(747,11695686131284848214050),(748,14499591248083033849922),(749,623997044287575777866839122087),(750,96218677297291),(751,1693481565412073560),(752,846779546028187787),(753,71948258538071699694848073926311141390),(754,8194403001458791881268203455152162),(756,240188176162094098593387642902),(757,1116998273120706712),(758,3449143),(760,3547447),(761,11548112178695171801122),(763,3383611),(764,13872496542762007986201),(767,14020610991085488939100),(768,136902151209129),(770,80273610948675),(775,3547457),(776,3187015),(777,262474119626695508612178575426),(778,36574286124867380446691360),(779,14647165200672710262850),(780,53332085841953),(781,14942313105852063088706),(782,15052993570294320398402),(783,80273610948638),(785,80274080784430),(786,9335174032309725266120),(787,32039338462675541940060166),(788,14027186342),(790,623979815212880184710983262357),(791,9335137994164172857501),(792,3383639),(794,29319845736440270485192726),(795,3514711),(797,1035908187906162790),(798,3383643),(799,2842911),(801,3514715),(804,1080944184179867760),(808,3514721),(809,702641815480746012),(811,1116972981198831736),(812,80273610948714),(813,15975668589028874379286),(816,819754099772031030),(817,2271899778577775247328590166507564),(819,3732416480631746550397719739105311),(820,114860719424487787185266717),(821,1139513522210095258),(822,3416435),(823,3449203),(826,2535541388330389455694742132350993),(827,1026919683100868776),(829,37783396497499936803749944),(830,101167352111239),(831,86441553801713006451875865),(834,11806208973589243494429),(835,6936818042713322913963),(837,37783396411922746716946464),(838,842270998531358858),(839,102816753819802),(842,3383667),(847,27808651527870649867649038),(865,684627416971264024),(866,101167351849095),(874,810742502202212376),(882,4464634531228745654297),(883,27506309415020548453507086),(915,203421664428114),(917,819735405792378934),(919,837768498281513018),(921,864771402066083904),(922,1896081970556502072),(924,98967590600790),(926,80273610948698),(928,80273610948704),(929,3383607),(931,86441553801710807428620317),(933,1012661248707141040212998701062),(935,123617277192009961460531234),(937,106114483224733),(939,1135006073687965820),(940,37783396371375504717447200),(941,139104060121269),(944,11806461178467179749408),(945,27808651550416138681237526),(947,1121523315305160857),(949,63169953139549035506647062),(950,1540281106246066198),(951,1080959577744744497),(952,2085370154293942177852440020094920701004480528),(961,106114214789273),(973,8597209658031483486350),(1029,132506654679185),(1033,343045835717441516694757799620873225429057),(1042,125359158403281),(1043,16108011694),(1044,2629919),(1045,1445673074652561430),(1046,10551947470165694996502),(1047,86447346525242053827764246),(1048,19647110820264355939139598),(1049,3449209),(1050,3088705),(1051,1445722008624889912),(1052,26599578134303431016497166),(1053,170159794802593255868650828357602610855967),(1054,12986944725439260139551),(1055,2892063),(1056,1589788262728384526),(1057,101167352111270),(1058,10551929440923711381518),(1059,8486150848330982481935),(1060,100615380738099),(1061,1589837196700614712),(1062,828762948495417479),(1063,11806425149669892284448),(1064,1080949679992873053),(1065,2482463),(1066,86441553801713007995387935),(1067,96719821358681035907727392),(1068,828762948696744083),(1069,102266326843558),(1070,10551947470165694996494),(1071,86441775180659589822799886),(1072,9664208929),(1073,41875712380232054693728072333961912336),(1074,124528251687765581784162329),(1075,29319845736440270149992480),(1076,10551974489564368805902),(1077,9335079436924461883563),(1078,37781330205425513064038426),(1079,1044962122311065775),(1080,559606930624056423382736355374),(1081,19647258394216945615552526),(1082,10588976081698453446681),(1083,6715317470896962609180),(1084,3121505),(1085,1139513522008596634),(1086,80273610948694),(1087,127008761045158),(1088,31904007499649246613700844516400168977),(1089,1292586425543950368),(1090,37783211921949166198521888),(1091,27506309415048039130251290),(1092,12617982822367774564383),(1093,3416379),(1094,2580767),(1095,707150362641645626),(1096,1544899193733135600658080461423056843377945858897630208017),(1097,1134987379708313724),(1098,2028448957264014187371642338213922),(1099,139101174341792),(1100,29319845722916825407553568),(1101,36574286156372784414244886),(1102,1139547609419415733),(1103,2629943),(1104,2810167),(1105,1292563883072208918),(1106,16980418780),(1107,3449175),(1108,2810143),(1109,26599578080260235488083990),(1110,3088727),(1111,6899915550115495256221),(1112,1116998272918667321),(1113,1040432131183337622),(1114,136351656386614),(1115,12654903332112488210463),(1116,3416445),(1117,7121285487298574753916),(1118,14315123807345938333762),(1119,36573843362462369216593952),(1120,16980418748),(1121,6457108103609828458526),(1122,102816082608267),(1123,229255959691314),(1124,846779546028261515),(1125,56826413437437686706446470),(1126,106115422945453),(1127,103366643826827),(1128,6899852479376994861102),(1129,18136064262251954405949466),(1130,1049465169229701263),(1131,1414163272303042586),(1132,3416411),(1133,869298094323531929),(1134,29319808829440773287288858),(1135,9298280537558256320614),(1136,1558296054712688666),(1137,1121524407836917846),(1138,139104395854029),(1139,106115020071065),(1140,1966110),(1141,126450683011155),(1142,2028466291749516060052333485178886),(1143,12482723887),(1144,12483674170),(1145,71948258538071699694843562080279339022),(1146,783706608773414958),(1147,116560246309013),(1148,85768349671451),(1149,102816082436235),(1150,12550791307),(1151,132505111175335),(1152,9150670557827942875304),(1153,22654669338555558172380446664231545833190791979022),(1154,100617059377294),(1155,7121285486199667310766),(1156,16711983288),(1157,842274297670213779),(1158,66497856833793073716871316),(1159,1966254),(1160,68915671624575129729958038),(1161,1425504),(1162,16912711773),(1163,1135009922045796476),(1164,11585037196439035699226),(1165,1116994424628682904),(1166,11806208971939372072977),(1167,3039547),(1168,1135039609665061033),(1169,1116998273120780461),(1170,1711436585998450748),(1171,1860050424221589554),(1173,5111781293390258943391923236503566),(1174,2028448957264014187361744988487686),(1175,2028404384168011861222355525255174),(1176,13872496542762679066649),(1177,138555109056542),(1178,102816283836477),(1179,571996609764109550677930729494),(1180,1396148323836420118),(1181,16643981415),(1182,1116976274834137143),(1183,1540281106246066246),(1184,132506453704913),(1185,1878033483897847834),(1187,96718529974000387191210001),(1188,849303339624973870246088081440),(1189,864757652734271518),(1190,139100838338653),(1191,1085495065290580110),(1192,103915594293390),(1193,106115490046121),(1194,127008761110663),(1195,1134992874514653275),(1196,1896143544348508216),(1197,13873037025297109286968),(1198,6936818046562217615530),(1200,9150449786876590481433),(1201,132506655146185),(1202,1026942225639637192),(1203,13872514559909296537625),(1204,12953493664),(1205,869297544030929050),(1206,1589820702147141702),(1207,136905573990569),(1208,6715398548333900587023),(1209,1292586425544015904),(1210,29319845722898681519357974),(1211,10551929440923711389721),(1212,11585118260681431556122),(1213,27808651491856696322809878),(1214,16926990841650492131688462),(1215,11806479192865420607517),(1216,136905372786896),(1217,29319698144468883111936022),(1218,869298094524833945),(1219,139104932995265),(1220,113647919311233919278915609),(1221,1135043453593067613),(1222,134702725243019),(1223,29319698112917294823981078),(1224,10551803340134145040406),(1225,12765709902292852490266),(1226,29319845736440270149648410),(1227,1292563883072307222),(1228,16926990841650492131721238),(1229,26599578080272879938953242),(1230,1085494518957400233),(1231,127558852329607),(1232,164713282278481511039913544070692832624646),(1233,869297544769020057),(1234,1139516820946133145),(1236,9187577559523492823249),(1237,37782510927659966457446429),(1238,10551947485558790660121),(1239,1950088878576943126),(1240,1585386372356341792),(1241,8486331036855090659496),(1242,10551929453568162258970),(1243,1139547609687883957),(1244,75264192600716640590872729),(1245,23021416341734270991073829035400435708576282632209),(1246,16926990841650492131713038),(1247,1121530463808970968),(1248,12886081569),(1249,1711502556964552764),(1250,9298244508215709917355),(1251,11437373169657520209951),(1252,12953518141),(1253,869297544366366874),(1255,37782510927672060481372190),(1256,1121528814205984976),(1257,101167352135815),(1258,1121530462130938039),(1259,708158226542530575230809931807),(1260,62480855834030792379256836703039782929),(1261,36573400654127492019470361),(1262,1121528813870399686),(1263,1884246),(1264,1292583676697788442),(1265,14020610943252437893180),(1266,14020088496555785945139),(1267,4624934139773900778510925570457748),(1268,1139544860908806301),(1269,12618009843415447429145),(1270,96218677207186),(1271,203426093613138),(1272,36573216146123571549315086),(1273,12617969311018800898073),(1274,2271899778577775247328590166507581),(1275,1666395640714379335),(1276,12064621030353373036610),(1277,931024605758134528723592339478),(1278,1288114707726852118),(1279,136903694680181),(1280,12765709898993713274909),(1281,1121523865061171369),(1282,106115154313369),(1283,139104127393966),(1284,9335115476166841434269),(1285,131953610571830),(1286,1103485275349622938),(1287,3615971714397513334806),(1288,76473745654662473696542925),(1289,15571148998),(1290,22655360748783289174334961603691784858403392978961),(1291,1040432681274646678),(1292,27808651550401292455370778),(1293,106115489833105),(1294,842273197621723275),(1296,106115221397649),(1297,1715924790516842528),(1298,37783211944482009621430304),(1299,29319845686869884500394006),(1301,203426093482034),(1302,121509726724252),(1303,5050916748228279694518374927663136),(1304,136902151209143),(1305,106115557187614),(1306,34348856939543683587999685607762189860169599664145),(1307,138554908549300),(1308,1121521666105114777),(1309,138554908508339),(1310,136902150979737),(1312,1121523865061171353),(1313,11806479192865622130720),(1314,11806479192865622065184),(1315,1139547610493149365),(1316,1139547609687875765),(1317,100067639189659),(1318,6936818044912748880042),(1319,846779546498138282),(1320,842273746773524627),(1321,842273747780214938),(1322,9298280537014742220980),(1323,37783211944479808718872593),(1324,16175136849),(1325,12765583798204147130397),(1326,1139544862049927341),(1327,10551785325185745502233),(1328,1139544862318100653),(1329,132506654998697),(1330,9335151509363786195153),(1331,846779544618852499),(1332,1103484725191131290),(1333,134702725243034),(1334,106115221364881),(1335,11437508292489815449622),(1336,10551929453568162258958),(1337,57128644878783260614418486),(1338,1121528813668958412),(1339,96218408689799),(1340,132506990731433),(1342,4612122915974116933661),(1343,29319845736440270485192730),(1344,9150404751430072582169),(1345,8855256846250518388753),(1346,106113409425494),(1348,123615100291544634567647238),(1349,11806479223652350337056),(1350,16107405340),(1351,117269494144196338226946082),(1352,122407096840658888262115334),(1353,139104395829393),(1354,12214657078),(1355,76472675500278829288685715),(1356,1666400589724794962),(1357,16107618358),(1358,1693422187489067096),(1359,29319808829438021958082586),(1361,1139544860908757171),(1362,11419096710951787217634185689855802423732439605277),(1363,12214255663),(1364,12215238710),(1365,869295895300276381),(1366,11745411217),(1367,8194885791725961331992153062375441),(1368,127005338452137),(1369,7121294495598012334134),(1370,103366643761299),(1372,1121528813870170278),(1373,1589820702147141654),(1374,10551947455322220896270),(1375,702614870398582801),(1376,134702389682322),(1377,163421989087055435124835434502),(1378,98416425255046),(1379,1896081971361939512),(1380,1040432681274695830),(1381,708176660299664045347721961501),(1382,6863017558368784138386),(1383,130306960687260),(1384,13651113082135461191735),(1385,15369437304),(1386,10469367836),(1387,1896084170720739384),(1388,72844127014384029586751623),(1389,1121528813870399654),(1390,1666395639909113906),(1391,6936818044912748806290),(1392,136905372827849),(1393,12617969311018801094687),(1394,106114214731921),(1395,12987070831177165439005),(1396,26296202859679909463449614),(1397,1026919682832433320),(1398,36573585126074031523758106),(1399,6936818046562150334610),(1400,842269349062525062),(1401,103366643802282),(1402,103366643802285),(1403,6936818043812901617694),(1404,98967590600734),(1405,1139547061005811892),(1406,864790096045736000),(1407,58035339234529919429312576),(1408,102816283992218),(1409,1116998273120755879),(1410,8523143442064859005063),(1411,102816753819818),(1412,356564513825117191231429148688),(1413,127008760971335),(1414,9334894774494990540970),(1415,1139547061341700269),(1416,842269349196808334),(1417,1878051628255993882),(1418,6715317457704702402614),(1419,138548934877277),(1420,1134986279055695888),(1421,869297544769216672),(1422,127558852591782),(1423,37783396411922744837668889),(1424,136902151053472),(1426,11745288327),(1428,126453636219014),(1429,100616522227742),(1430,100616521998366),(1431,9187577558973266985127),(1432,623997044287575777866839130279),(1433,102266997956777),(1434,1139547610761617589),(1435,1067456478330593434),(1436,6899915549015916511403),(1437,136905372598441),(1438,1884190),(1439,1139547607875936425),(1440,1121523865061089449),(1441,1121528814003601438),(1442,68725987057694),(1443,385054),(1444,1425438),(1445,1825580289944514897476308764278790),(1446,1121523315976298665),(1447,111612913737874),(1448,8560117965864955469854),(1449,1121502422638190765),(1450,1121502422369714342),(1451,9150404799260976144438),(1452,2141126100845352666231572266573750998072483856),(1453,10201538649),(1454,16644243545),(1455,1121502422637977753),(1456,106115154387104),(1457,1558295504688332826),(1458,1103483076057931942),(1459,83569997979735),(1460,139101174431917),(1461,837770698043064486),(1462,869298643206905886),(1463,130304678666394),(1464,626464157735231702525732356240),(1465,1121502422503882782),(1466,128104850071694),(1467,1135044011469668521),(1468,127555698098265),(1469,16711983256),(1470,6936818041062713122950),(1471,138555177181353),(1472,9187582055974079889589),(1473,75263159357832243644145800),(1474,9335156008563756302517),(1475,65587804796825131716706330),(1476,139101174431925),(1477,139101174423733),(1478,130304611573926),(1479,68915893008023661850230952),(1480,16912449583),(1481,7121276478999942758446),(1482,1974501),(1483,74962293209725405503021223),(1485,1121523863249158325),(1486,623959260079322441903295954970),(1487,9187523484988258820246),(1488,7121271967153038532638),(1489,9150611980242568675448),(1490,1116991675178483832),(1491,188022931521558),(1492,1117024664486740134),(1493,138546586230870),(1494,85772310077578),(1495,1049431082355728518),(1496,1085482419967197336),(1497,1067447680156934282),(1498,936844939492425864),(1499,8412584596256037658792),(1500,1139543211641372845),(1501,9335169526508390088877),(1502,1067456478330634413),(1503,138555109974133),(1504,9298276004824792498293),(1505,124806650757288),(1506,74962256293718160435437736),(1507,8412557571359201657000),(1508,68915413320611904489603206),(1509,12617982822367774367769),(1511,16644423800),(1512,9298280544162574434484),(1513,16644882552),(1514,114857140314817161924935740),(1515,126039704146252481790967868),(1516,68915671624569631903293594),(1517,102816082665638),(1518,788212957716758558),(1519,102816283967549),(1520,12618117932005862875158),(1521,846779546699481258),(1522,9298262511619103187123),(1523,842270998598623371),(1524,10551758312384275669018),(1525,1040432681274720431),(1526,69823878640316744065187990),(1527,869297544769200299),(1528,68725718106141),(1529,85765866643483),(1530,1135044010865787060),(1531,9298280536463375761577),(1532,846779546028318867),(1533,8412526040113959207050),(1534,564557786411420262863350186122),(1535,1884207),(1536,1884334),(1537,1139516821147631786),(1538,10552240204141474078734),(1539,15436562490),(1540,98967590600751),(1541,114854852747398743426277468),(1542,1139544861982597307),(1543,1085466477988249768),(1544,100065758928919),(1545,126454038126616),(1546,15435776047),(1548,737327),(1549,98967590600800),(1550,837765749502435463),(1551,85768014356507),(1552,6862891406993494630427),(1553,102264782405655),(1554,564555065922452710034360025104),(1555,1035926881885814886),(1556,16643981359),(1557,16175136913),(1559,11437373169657520111647),(1561,15200626059232718217248),(1562,86749282426886326252331040),(1563,11806208974138932191257),(1564,68915671629080378624622727),(1565,1121523315305357481),(1566,16107004000),(1567,1966176),(1568,10588994098295986184221),(1569,19647110815760756311769105),(1571,16711983320),(1573,1067480117562171565),(1574,8744693534779314937998),(1575,86441553675605619815735313),(1577,1067455927769473194),(1578,123315045737123898500644930),(1579,1040432681274515591),(1580,846779546430816403),(1581,74962256293718159898493070),(1582,6899789433930282745942),(1583,65288783485255803557019783),(1585,11745443979),(1586,11745411207),(1587,12282355847),(1588,1121530463808970936),(1589,9298280541963551563947),(1594,925782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067731,get4 s2067731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76201fc20f1691 0x10c44e7839d0126 0x2b7c01f8af908ee 0xa445c3856c8083) (w 0x15ec3a785788137 0x183c325868904ba 0x265422d86450c7a 0x26c14c8539080a)) (q (w 0x187c38a84670082 0x50409f815102a6 0x1c44382816f024a 0x1c2c0ca869b0e32) (w 0x26e286839c8083 0x15542b584d711d1 0xfc03a8af9070e 0x47a0ecc31702c2))) (q (q (w 0x8de2188b51040e 0x91c390820307ad 0x273c44c839d04c2 0xd1c1848af9046e) (w 0x34406381d90636 0x1c5423382730016 0x2dfc47441d98d36 0xc6401f823795f2)) (q (w 0x142c5a141d983b2 0x9862b5871f11d2 0x7641a183150522 0x654026816f0082) (w 0x265c4da4035806a 0x109c247404181de 0x19440b381d988b6 0x181c30685c70c7a)))) (q (q (q (w 0x1df4233840906d2 0x98c18780410d46 0x2c4c2e44269824a 0x15362338a1884ef) (w 0x2baa26dc4db0cc1 0x14e41078569094e 0xcb411c846f073a 0x30bc23a836506d2)) (q (w 0x17b445386070c96 0x172c2e388d91172 0x136c07789b50b92 0x4941348313065b) (w 0x9a60b7813f02a6 0x198430380ef0b1d 0x11be18d834706ca 0x17433b838900e9))) (q (q (w 0x11bc18b81610456 0x128c30e458f84c6 0x221421c843307d6 0x119c042848f0922) (w 0x16540018b4b0b56 0xcb405c80530482 0x183432881ab05f6 0x30bc23a801d06ca)) (q (w 0x171c3a1863114e2 0xd94330860701de 0xc5418d834708de 0x5bc134858f0632) (w 0x7641514003828e 0x18343a1863d0ca2 0x102413183690c0e 0x1c54233803f0626))))) (q (q (q (q (w 0x2161a38125027e 0xd1c042890d062d 0xc34d870b15f2 0xba417881170222) (w 0x1340b780350572 0x175c19c4003832a 0x2164fc8390806b 0xef41f68463096a)) (q (w 0x28e44c7848f085a 0x2b042b640b98862 0x98c15380130172 0x3bc407880d0f96) (w 0x192c2e588a70bda 0x1e3409289b50b8e 0x9a6218876c83b3 0x203c48b800908ee))) (q (q (w 0x26d42e588a701de 0x12c42738612865b 0x10bc21c843308ca 0x1db422d845f0a62) (w 0xcb414c8539080a 0x20343e581d90626 0x172433688d901de 0x4944da85cb114e)) (q (w 0x9ec01a41d98f1a 0x1041b4836504b2 0x181c12e81d90572 0x26d444987ed0b8e) (w 0x50409f815102a6 0x51c0b782fb024a 0x65435e8755101a 0xd9a0ecc78d0e4a)))) (q (q (q (w 0x17b430382a703de 0x1dca0f7c5cb0b8e 0x96603c807f0492 0xc6c12c81ef14e1) (w 0x96613180ef062e 0x123c01184550171 0x192c1538ae3085a 0x172c2e385ed114e)) (q (w 0x2082011c43101de 0x2dd44c1852d07de 0x1fc1f38773071e 0xf640118a7100f2) (w 0x58402e805f00ea 0x19dc23b84310226 0x20343e5816f122e 0x3bc0ca86bd101e))) (q (q (w 0x96418482630e4a 0x1c940ca86bd02de 0x121c25988de8047 0x18c42f8864b054e) (w 0x10c45718a0f0c72 0xa442b6856b080a 0x1af40b782630046 0x8e39280ef032a)) (q (w 0x10041cd83eb0c35 0x2b8c2168aaf0926 0x171c45386070c96 0x123a05cc0ef0b96) (w 0x18c43288ae308aa 0x2a4455786070c1a 0x2e453889b500fa 0x96621884768173)))))) (q (q (q (q (q (w 0xd0c1a387570172 0x1fb401183150636 0x1d5440687cb02de 0x1e3439281950d7a) (w 0x8e026800303b2 0x163c3ab83470629 0xae417482f10222 0xc39281d90046)) (q (w 0xe0ca804d02de 0xad41ce81e71829 0x242c39e80f5109a 0x2e623382768047) (w 0x5a403f89d70739 0x2e40114111824a 0xb8c088812505c6 0x10c401382b48047))) (q (q (w 0x8c0088b5901ea 0x544171890b02de 0x2f1a008c1950282 0x44c15a820313ce) (w 0x24242b6856b021a 0x279c004402385c6 0x1740b040278932 0x22e42a0405d862e)) (q (w 0xd9c4398609035a 0x364123839d0ede 0x2f1c10184d7056a 0x17418d83470612) (w 0x3542b780270366 0x8c29c8be5146e 0x24240ca816f04d6 0x6c2089c2e31216)))) (q (q (q (w 0x3d42b78203001a 0xac41a18347021a 0x44c18c83150566 0xb8c48589090022) (w 0xad2008c003009a 0x50430f80f51656 0x91c41341139216 0x2be410184d309ae)) (q (w 0x187c02e83470612 0x28dc06a856f004e 0x2424135802317ca 0x15ba0a8c2e31216) (w 0x43457c81d98406 0xacc1588343068e 0x440898151062a 0x46026800305c6))) (q (q (w 0xe740f3850f102d 0x224c07a884d056a 0x44e171890b0282 0xe740a8c07f10e5) (w 0xad4123876f01b2 0xc245e3820309ae 0x224c02e831b068e 0x28dc06a856f004e)) (q (w 0x5bc135802317ca 0x1af4171890b1212 0x1d5a14cc725032a 0xd0c1a3810d03b2) (w 0xa6418a82b30562 0xc17180110226 0x7a44ca4003809a 0x1ba43be840508da))))) (q (q (q (q (w 0x1bca008c435136a 0x4419986e91432 0x494089c9150023 0x7a621a824e83b3) (w 0xc026816f03b1 0x245447087ec83b3 0x1e344da85c911b2 0x237c2b7424f824a)) (q (w 0x5bc0ec824e8533 0x109c50041d98006 0x181c2e3863d02ce 0x1ba43be89ab12fe) (w 0x25fc47086f2849f 0x17242e388d90c0e 0x49448a824f136a 0x20841ea8816865b))) (q (q (w 0x8b41ce825503a6 0xd9418d8313041e 0x17b43038c2f06d2 0x1042e585c704c6) (w 0xcb43c68757136a 0x76415c82e905e2 0xc092804d02de 0x10c43448bd483b3)) (q (w 0x101422d89950c7a 0x4941998bf10e2a 0x1026392832d8dc2 0x406682891109) (w 0xdfc2d485b300d6 0x53424883cb0c2e 0x8642e086510296 0x10e421986090c1a)))) (q (q (q (w 0xbc44d5897f15f2 0xccc20482b905d2 0x1c6439286e117e2 0x68404a81d90e22) (w 0x13407f816f024a 0x165c2bc40018006 0x10d42bb83310942 0x15b429c85c91172)) (q (w 0x171c325848f0862 0x766109865280d7 0xa26107809b0df9 0x221415e82bb0b21) (w 0x10c42c6856d0a72 0x2c441ce8aa50106 0x1bec51786fe8797 0x1d3a213c50f0a12))) (q (q (w 0xa8c2bd8579057a 0x1a542f886510d12 0x115629a86730ce2 0x11541318a6906bd) (w 0x18d4218856d0a72 0x1bdc37186f3080a 0x8641e5446f8dde 0xccc21a8a7100f2)) (q (w 0x195409e89ae8797 0x15b4218848f1132 0x2b8a258c2630522 0x18c445c82a713ca) (w 0x192c326813d0be2 0x10c424788990caa 0x12c418a82970ada 0x1efc53883cb03d2))))))) (q (q (q (q (q (q (w 0x4b421a87e10e76 0x11bc1998129024e 0x44e48a811301de 0x134001800102de) (w 0x1df40968010824f 0x49c008c6e908e6 0x49e001804d02de 0xc6c33b8289062d)) (q (w 0x181c4bf83650df2 0x98c07782a30e86 0x145c4f187888253 0x22e432884910afa) (w 0xccc4bf86090c1a 0xd7c09486e908e6 0x49c15c82e905e2 0xc026816f0342))) (q (q (w 0x10c452b41278002 0x4a62b5856f0a72 0x142438e8a2f0e41 0x2c4411b413d8a1e) (w 0x68409e839d011e 0x7a60b786e10666 0x6c408a8ad911d1 0x9bc50e83170ada)) (q (w 0x4560e3828d0522 0x45418a829704c1 0x7a40d0813d073a 0x4560b786e10666) (w 0x49c0008003009a 0xe740478b1083d3 0x1b8457c8333027a 0xba4178816f0342)))) (q (q (q (w 0x4001804d03d2 0x11cc3704001824e 0xc0938001027b 0x4b413b87468003) (w 0x8bc1ea41278fda 0x1c0c0b7812683d3 0x29c2093c9150e4a 0x49c3c6423792e6)) (q (w 0x28aa000c0030002 0x10c4320856d0cde 0x49e202899508b6 0xccc18986f304c6) (w 0x109c56142618636 0x18221e5c6ef0dc6 0x29f41b3843117ae 0xe741e5c3cb0476))) (q (q (w 0x5a407680e70492 0x194130843502ce 0x24540a1804b00c2 0xb8c4858095024a) (w 0x5bc0d0832d04c3 0x21340ec432d85c6 0x96405a41d99216 0xa24287850d178e)) (q (w 0xe7437186ef1212 0xc5437982e303b2 0x76618d8333062e 0x2f1c1d2810d08ed) (w 0x24241ce86231622 0x204212cc2e31216 0x14342848819145e 0x24540d082590a1e))))) (q (q (q (q (w 0x4342b6425982de 0xd7c18a82b3052e 0x76412c828985c6 0x766196816f122a) (w 0x15bc287850911bd 0x23ec4ca839d0862 0x4943f68143080a 0x68448a82e31216)) (q (w 0x49a12cc1d902de 0x1c0c3f68127825a 0x24541afc263065b 0xa24171816f0e4a) (w 0xc00081d904b2 0x2e43d54001809a 0x11a001c12502ce 0x1c063811f040e))) (q (q (w 0x1554139838301aa 0x10c42b6856f0522 0x1c3c07787ab0c6a 0x2c443ae40b98eee) (w 0x2ba457e807900fe 0x1ddc15c82e905e2 0x3bc00182630172 0x1c3c35387bb0eee)) (q (w 0x96623387aa8173 0x88205cc7bb0172 0x14e4218857b10f2 0x4d42b5856f0b2a) (w 0x1f43ae87ab16ea 0x26d403c807f00f6 0x1cc43d784350a42 0x96417887770f4e)))) (q (q (q (w 0xc6c1a1834715fa 0x3bc00180b9062a 0x1eec38786a70eee 0x684001c16f032a) (w 0x9662028a008173 0x11be3a385c911b2 0x1eec376816f0f56 0x1343bb80030e1e)) (q (w 0x278408840038002 0xc6c02e4111824a 0x9c34487330af6 0x2f9429a80d50d2a) (w 0x101408880230a72 0x1ec40b7826304d6 0x8e171890b0f76 0x5044c689e715f9))) (q (q (w 0x15bc2b687330406 0xac4086810701ea 0xb8c48587b10566 0x1eec2338022804f) (w 0x68438787ab004e 0x43538003009a 0x98c09387aa8047 0x11cc38782e302de)) (q (w 0x9e3dd81950dda 0x59c0328bdf0869 0x36407a81250e66 0x5bc01382b30512) (w 0x11cc38782e31216 0x9e3dd81950dda 0x13400080030046 0x23842ba8adc8003)))))) (q (q (q (q (q (w 0x17240f788d90cda 0x49418781670fbe 0xe131871701de 0x31a2011c5ed0815) (w 0x1fcc3fb85350a72 0xae428785090cda 0x1fc538897d0b92 0xe543f9405d81de)) (q (w 0xf643fa83e70a16 0x24c0b0805f00ea 0x1d040e3834301a6 0x1e4124405f84e6) (w 0xc6c0f78a7100cb 0x1fca083c0ef156a 0x142c1ee87f713a2 0x1fd403a83d90a0a))) (q (q (w 0x41c184820f02c2 0x98c3bf805f01a2 0x101402e839d143a 0x1c5c357816f0fbe) (w 0x5bc00182630efe 0xe5455c40038efe 0x90c3f987f7039e 0x94c03f850f0a12)) (q (w 0x132c0f2899e80bf 0x141428587f70fe6 0x167402f839d0fea 0x1d0418985cd0412) (w 0x50409f815302ce 0x54202fc16f024a 0x132c1eb407584a6 0x142c3fb87f3020f)))) (q (q (q (w 0xd1c088c7f50a0a 0xc38b805f062a 0x13438b81a101de 0x1abc3bf87fb0f5a) (w 0x11bc3ef40038002 0x5bc02fc6f50ff6 0xc0ca81518e2e 0x1fda001c0010efe)) (q (w 0x142429c87f318d2 0x98c20285350a1e 0x3d43a041538ce6 0x242c2a382b30282) (w 0x178c0a987de82c3 0x210a0f7c25300fe 0x5045ec83d983ae 0xe74426874111a2))) (q (q (w 0x5bc38b816103de 0x242c00087f10f5a 0x684001804d05c6 0x2af20b0c0010d5e) (w 0x183c2e883670476 0x102e3ef833302a6 0xe7442688fb0e81 0xb8c48587fb0816)) (q (w 0x22e448a857a8817 0x59c2b685c90a72 0xa2406c810d024a 0xb8c0b7840b0566) (w 0x65437a83330e2e 0x584144c7fb0f5a 0x6001804d0002 0xdb2001cc6917fd))))) (q (q (q (q (w 0x2fba026c2ef0616 0x2fdc423416185de 0xcec21a867702d6 0x24244b583170636) (w 0xe7428782ef02c2 0x1ba4093877c82c3 0x1340b080ef0817 0x245419682ef04c6)) (q (w 0x172a026c2ef04c6 0x50c0b388c90046 0x98c09280c90616 0x58628287e88047) (w 0x1e4237cbef0491 0x12ce4e484348963 0x5bc237807914e2 0x98c0cb816f0816))) (q (q (w 0x13448a835f05de 0xbbc0b781970336 0x102e1848246809b 0x134237ca3306d9) (w 0x10ec11b404d85de 0x1d1a28bc7eb035a 0x1c0229ac43b12e6 0x192c247843b04b2)) (q (w 0x151e2e485c711b2 0x1d1c538807f0d31 0x123c2e880588aeb 0x1aec41185c70c96) (w 0x171c325848f0876 0x145e48a85170aea 0x1df4247883f1579 0x15e645a86e912e2)))) (q (q (q (w 0x145e48a839d0a2e 0x195425885d114e1 0x5bc3f5843b091e 0x5bc2588a708b1f) (w 0x165621d848e8963 0x171c2a3864b1046 0x5bc48a858f0962 0x19442ca8ba48963)) (q (w 0xa8c18b85ef041e 0xae4175836b05ca 0x5bc07780230962 0x8e0cb891504c6) (w 0x1df4258c12d14fd 0x145c01188b50dd2 0x66c0cb816f122a 0x10ec35d4023809a))) (q (q (w 0x145628a87208b1f 0xdb419282eb15ed 0x169c4e787088b4f 0x1c9451987230876) (w 0x8e0b7804d0046 0x123c26584311481 0x142432587e50fd2 0x6b453885c70a1e)) (q (w 0x12ce17784b2809b 0x14242188a4111be 0x171c325848f0a1e 0x1361ce804d0aea) (w 0x25c43be84b31579 0x245402686e90f1a 0x2dfc0ed83d0809b 0x49418a8bb70496)))))))) (q (q (q (q (q (q (q (w 0x12cc53889b500f2 0xbbc2ab8ad302de 0x14b426b8bb68b4f 0xfa41f7882106da) (w 0x1af43f6812d144e 0x5bc07785a70e06 0x155c569819b032e 0x2acc1b645a785de)) (q (w 0x290455e807916ea 0x1e34034877d0966 0x65c0b785a70dd2 0x8c026891505de) (w 0x1360b781970336 0x11ba259c12d11c1 0x302a026c2ef009a 0x174445c89b5024a))) (q (q (w 0x10ec24786550c9a 0x10ec31a45a78fd6 0x169c2a387470e02 0x13da2d3c16f01de) (w 0x131411284e30786 0x15dc2bd828103fa 0x264c29d855f0ab6 0x18f445c88330802)) (q (w 0x192c326864f132a 0x1e2c3be848f025a 0x1ca43bc88b50dd2 0x24540b785a70f02) (w 0x1e3429a87ec83fb 0x24540fe88230e06 0x177c1eb41fd82de 0x193c01f883306da)))) (q (q (q (w 0xc4c21d848f0a2a 0x1c945198723027a 0x5bc011804d03fa 0x135c5e34023832e) (w 0x41a026ca4116a6 0x142c3f487e5119a 0x4f616d87e70a0a 0x1a620fec1270dfd)) (q (w 0x1340fe4127824e 0x242424783010862 0x28c2026c26305b6 0x275429c857b0636) (w 0x136026864d1172 0x15ac10188cd178d 0x1340868a37056a 0x98c135813d024e))) (q (q (w 0x24240cd819702de 0x2634006404d85b6 0x29044ea8203035e 0xac4466810d01ea) (w 0xb6c484890b0566 0x98c026832c824f 0x65c0b78915024e 0x136000802305b6)) (q (w 0x59c00d807b0e95 0x280432285d102d2 0x1fac30e812d080a 0x1f2440487510e02) (w 0xfac1f6843b0866 0x2baa00dc491091e 0x1fc1ce88cd120a 0x17fc413413d80f2))))) (q (q (q (q (w 0x2fb410181d706da 0x36415a88cd178e 0x174445c813d02d6 0x9ac00d86550c9a) (w 0x1ab421d84b08603 0x962196c6bb0d32 0x192c3f186f90c7a 0x2454196801b0602)) (q (w 0x245425887ec8037 0x208c21d83018e06 0x151c0b3401b8036 0x10ec38087eb025a) (w 0x2efc09e832c8787 0xc5418d833b0af6 0x22e40b58167024a 0x123c32a864d0ba2))) (q (q (w 0xf0e15980d90786 0x25d2262c01b122a 0x1fb421d84f7825a 0x245426287031046) (w 0x13400d82b301b2 0xb6c0cd819702de 0x1c82026c0010046 0x13423744c58a12)) (q (w 0x8e000802305b6 0x2f1c0eb840b0c01 0x1dfa026c8cd1212 0x65c011871700be) (w 0x244a02fc16f0002 0x17440a9440b841e 0x1fc409e87df157a 0x136026876504d6)))) (q (q (q (w 0x2af420288c70b91 0x1fe429d87df02a7 0xb6c3f8813d009a 0x1c5c3fd826b04c6) (w 0x306c0eb8912809b 0x3d43a088cf0676 0xac4466890b0566 0x1abc02f804d05b6)) (q (w 0x65c0cd80230dea 0xf32000c16f0002 0x1361ce8023839a 0x11c202fc1c1041e) (w 0x1a209ec07f0a42 0x15b411bc431046e 0x1fc09e86770522 0x12d40ea413d9212))) (q (q (w 0x1f403d80bb034e 0xa9c5718475085a 0x18c412e8a71136a 0x192c30785d10be2) (w 0x1a424780ef0caa 0x108c51d407b8862 0x4f403d807d8ada 0x17e230805f04c6)) (q (w 0x101421889ff08a9 0x1aa413186ad0c6a 0x1a8c07786b10d3a 0x1f202fc05f08c2) (w 0x1fb423086350862 0x2e402f878d01de 0x55c0aa831702de 0x24b202fc0010342)))))) (q (q (q (q (q (w 0x1e44dd407b87d6 0x10e4219890280fb 0x1f457482c11256 0x18d43d5407d82de) (w 0x146209ec7b90876 0x20243a8892b0e9e 0xb0415e864b0f92 0x1d45388ae90b8e)) (q (w 0x4f403e839d00fe 0x4230816f01de 0x15dc270878680fb 0x193434a88b90a66) (w 0x22d4263848f0c96 0x98c230816f00fa 0x17a203ec05f0002 0x208c077843b0582))) (q (q (w 0x1faa09ec7bb0f1a 0xf3624781d58876 0x98c02f807d0279 0x218c0b7800108c2) (w 0x654242405f80be 0x17e000805f00fb 0xf4c28583d50e39 0xc5c01f871f11d2)) (q (w 0x68409ec15702aa 0x654204811487a7 0x4230816f07a6 0x45602f870f0e4a) (w 0x1a6c4408a350739 0x183c419819502aa 0x26ac32a864f0dc2 0x1c8c21d82c1091e)))) (q (q (q (w 0x1c94387870b022a 0x4230816f00be 0x55c0aa831480bf 0x17c1e9c485022b) (w 0x14ac3b7405f8002 0x1acc33b820f045a 0x12441b483e9012e 0x17bc3a186510c0e)) (q (w 0x98c0778ae90546 0x55c0aa831709b6 0x11840b781a10172 0xbc417482b90002) (w 0xf4c000807d00be 0x1fc2c7407d8002 0x92c328839d091e 0x2ba415180790bde))) (q (q (w 0x2a0c1b440b981de 0x123c32a860f07ae 0x2e43bb86a3116a 0x4230816f032a) (w 0x2c0c13189230572 0x1f414582f5040a 0x1f6000848500be 0x193c30788331469)) (q (w 0x2204247839d0caa 0x2be417887230876 0x55418b869b007e 0x11840b78157032a) (w 0x1c2c242870f0e4a 0x17c1e9828b00fa 0x108c5f2403f8002 0x1fc47987b480bf))))) (q (q (q (q (w 0x123c32a87710a1a 0x2f1c107839d1722 0x10c408682b50406 0xb8c569856d0ad6) (w 0x9c4230816f0aae 0xc5c0ca803f00be 0x1f6000815502ae 0x1aea05cc43b016d)) (q (w 0x2d6217ac43b142a 0x65401f816f016e 0x10ec17a87b8816f 0x5bc01f8195016e) (w 0x1af405c882285eb 0x65401f816f05ea 0x2e944578bce8173 0x2c6442542f584d6))) (q (q (w 0xbd421d8891091e 0x654135846102de 0xb7c08582b90002 0xfc138807d0172) (w 0x102628687b485eb 0xbd457f8455873a 0x5540ab831704d6 0x1f405c82df0002)) (q (w 0x9a03ec03f04e2 0xd7c0d0803f03b2 0xfc171846102de 0xcd2013c00100fa) (w 0x68401f816f1026 0x25fa05cc02700fa 0x208c3808333044e 0xae408581f90f72)))) (q (q (q (w 0x1f4230816f0172 0x41e980270002 0x1c9409e81d8804f 0x9c000803f0e1e) (w 0xae405b86e0807f 0x20cc492855f0666 0x123c326864f1172 0xfc39189330876)) (q (w 0x1c3c392846102de 0x1212013c001004e 0x4013803f832e 0xc5c2058110804f) (w 0x4013815702aa 0x1f4013815080fb 0xe740f088d080fb 0x5540f782b5062e))) (q (q (w 0x684357810d02ae 0x17c17182890ada 0x5bc03e877f04e2 0x401387ad0e2e) (w 0xcac0ca86ae80bf 0x1f6013816f079e 0x19b429984e10fe9 0x13c34485c90aee)) (q (w 0x1eb438b84af124e 0x13e35787f90a76 0xb7c60d88af1225 0x5bc0ca8155009e) (w 0x1f4135848508c2 0x9c3fd826300be 0xfc00083d30002 0x134c41340018002))))))) (q (q (q (q (q (q (w 0xfe2b7802789ae 0x15ac20e83b308a5 0x119c31a404f8ada 0x1f61fd8b3a80bf) (w 0x2de49e8a810d8d 0x2e649e89610d95 0x42e60880e30d81 0x17441b4823b02d5)) (q (w 0x44624786550c1e 0x1f9409ec3fb1301 0x17a0a8c50f121e 0x2f920abc7ab01c2) (w 0x132c634856f083e 0x10ac20287ea83b3 0x7e611d836883c3 0x9ca113c00d17f5))) (q (q (w 0xa2609f81551492 0xbd61ce81c10045 0x19dc195c2f108ed 0xba42b6433585ea) (w 0x4525835f8a96 0xcd61af83348767 0x8b41e7c00b0429 0xcd21e9c58904e6)) (q (w 0x10c419ac34b1182 0x5460a8839c883f 0x9cc47b80c7023d 0x10c178896f0a92) (w 0x11c6026846f86be 0x10c4000841f0342 0x1df446e86e8883f 0x1b8446e871488ef)))) (q (q (q (w 0xf9c1c784771336 0x19c0448a3907ea 0xecc0a188c10342 0xc3c18580c90512) (w 0x19e000816f024a 0x2922144c47d07a5 0xa26227828908fa 0xd2c4608317066a)) (q (w 0xd7c23786768617 0xece1e78272866b 0xecc5248acf1669 0x11be03e890e8767) (w 0xeca0fec50903f9 0xc5c238844d05ea 0x311c19a43b38002 0x11de28486fe866b))) (q (q (w 0x19dc03e81fd08d2 0xd1419a81171212 0x6840a883b30692 0x98c000816f0616) (w 0x5461ce841f00ce 0x15bc26c82f50ced 0x1954307891d0572 0xf4c230847d091e)) (q (w 0xd2c18b839d06be 0x65418b869b0512 0x7f638d816f0696 0x3a4078812f0c4d) (w 0x18d4286899508b2 0x11c451c83bd080a 0x1c6c382870b073a 0x11a4247864b0c7a))))) (q (q (q (q (w 0x7f40d087150dc2 0x40b7806702a2 0x229c3b64067883e 0x29c4078c5cb01d3) (w 0x5bc0ca86a700fe 0x11a44b9412f81de 0x4bc37681518e8e 0x5bc38787770f56)) (q (w 0xe7420f8067025f 0x1abc202805c80cf 0x1dfc131816f032a 0x6e42a7815280bb) (w 0x9cc10c8539015a 0x98c1af83350ada 0x1bd43e0873f0fde 0x54c2188ba682a7))) (q (q (w 0xae415d82bd114e 0x23e43a380410b96 0x3bc02e81a10dea 0x1c5c3d687df0efe) (w 0xe740b7826300ce 0x8b410a405d8002 0x45418988cf0b12 0xbc408f40678696)) (q (w 0x31406080230086 0xe7418a88cf0286 0x340a140c18862 0x1d9c4134115801e) (w 0x311c1af811500fa 0x35c08f41538692 0x854002800b01fa 0x10c178896f0a92)))) (q (q (q (w 0xd240a98319044e 0x10c4623835f0182 0x11a409682768183 0x47e17a821481fb) (w 0x3c607780f11369 0x47e467811f0625 0x54c18c832b044d 0x54e1a28349188e)) (q (w 0x1c840fec2551131 0x1c5437083ad08d2 0x6840a9811e842b 0x54e000805d00ce) (w 0x1f42e38c330fd1 0x9ce0928115136a 0x9cc18c846f044d 0x7f2139c39d0efa))) (q (q (w 0x1f4078878914e6 0xc6c18c8125022a 0x7f648483450692 0x226407882550f11) (w 0x1f423b8469025a 0xe7413981fd044e 0x24241a283490636 0xe740b7812f042a)) (q (w 0x3c608b83490636 0x306c3a3807d1869 0x1eb43ef877f0dea 0xd140a980f10e2e) (w 0xe7408f831b0692 0x17403381a10182 0x243a02ec16f0002 0x1fa2060c58909f6)))))) (q (q (q (q (q (w 0xfa41f780f18a56 0x304230857f0922 0x306356834b02de 0x304013c027178d) (w 0x6b412985e30caa 0xe740b787ab0d5a 0x3062b7856d1212 0x1ae403f8405013d)) (q (w 0xe740b782570a12 0x27e2b6853904c6 0xd2c27d8ae11411 0x27c28487b6822f) (w 0x304484839d022e 0x15bc0ca8909004e 0x2d0c390402785c6 0x1aba04fc5090a1e))) (q (q (w 0x243a060c7ad03de 0x2ffa08bc909022e 0x9c086811717da 0x3041718909073a) (w 0x654171839d02de 0x15ba013c05d0002 0x281c2c4409f813e 0x27c2278a3908fa)) (q (w 0xb8c484839d004e 0x9e000834b00ba 0x274c18988cf0361 0x242c000834b004e) (w 0x14aa013c05d05c6 0x243c1fd809f89f6 0xb8c484846f178e 0x17401381a10002)))) (q (q (q (w 0x233c1a4800c804f 0xd7c2b78203035e 0xacc15889d3021a 0xb8c484890b004e) (w 0x306a013c00100ba 0xa7a02ec349068a 0x6543794027804e 0x2ba415181ad0292)) (q (w 0x1eac21d82c101de 0x5bc38a87eb0efa 0x45e160881a8183 0x1adc129807f1062) (w 0x47e55380ef0a1a 0x212097c39d02de 0x74c20083eb07da 0x10ac216849303a2))) (q (q (w 0x17b4453864b054e 0x3bc53885cb0b8e 0x1a9c3bb843b00fe 0x4bc3d787a70f72) (w 0x216131839d02de 0x4be2af894d091d 0x182c30688330ca2 0x10ec16089470293)) (q (w 0x1c3c38587230d36 0x5bc0ca834b010a 0x9c13180c10002 0xb043804085873a) (w 0x167c303874706d2 0x90415385ef0e86 0x12ca0a9c0ef0476 0x1c0446c81d388d2))))) (q (q (q (q (w 0x2ba453882c10b92 0x6e20a9c26302a6 0xd9c16582c7065e 0x1ba423484b083df) (w 0x5420a9c153116a 0x1bb43bb81fd8876 0x54e0a982158f72 0x213c2b083ff0e41)) (q (w 0x1954327860f1066 0x10ec1608469091e 0x1c3c38587230dc2 0x30404281a102a6) (w 0x98c013839d02de 0x178c15c891c810b 0xe72060c2530c1e 0xde401041539832))) (q (q (w 0x197432f86110bb2 0x14e42ad84c9093e 0x119423183ed0b0e 0x1a0c247883d08c2) (w 0x1fc06086390caa 0x1424287850d0d6e 0x54c61480218876 0x10245a3834b073a)) (q (w 0x9561ce816f032a 0x1f143a484690169 0x206c12bc43b0dfa 0x5bc0a9850f0a1a) (w 0x21412ac255073a 0x2b2a042c0270002 0x1e2c391870101fa 0xb04234811084e7)))) (q (q (q (w 0x10ec3c386fd01de 0xe74139850d168e 0x9cc10a870e84e7 0x5bc033839d1832) (w 0x19e0428001004e 0x21616f82d51221 0x2d1a10ac3491779 0x21415940218042)) (q (w 0x9ce23484f6810b 0x162429c84610c29 0x95403342898b0a 0x9e4898001004e) (w 0x4e4222844700f5 0x19440b4848f0922 0x183407580e50b8e 0x1fc4a38c430c0e))) (q (q (w 0xe74013813280cf 0x71c1168a4c804f 0x396343831280f7 0x2ee2075c349166d) (w 0x3ac57d42558692 0xbd6218856e81d7 0x34185c1af0561 0x3d461c432b8012)) (q (w 0x19da19ac2e31212 0x3ae460831501d6 0xe241c584831149 0x19dc0ee81ba8767) (w 0xef615982b504d6 0xf4e41084670fd1 0xffe35e84670d59 0x208420fc3330869))))))))) (q (q (q (q (q (q (q (q (w 0x2d14392444f957a 0x1bfc199882088e3 0x1216030814288ef 0x12be37f812d0fd1) (w 0xc62258c3431419 0x19a259c677044e 0x1f8423c40678582 0x14ac1fe848288f3)) (q (w 0x95453084fb0a92 0x89c08a831887fb 0xff61a483fc896b 0x132616f88ff0569) (w 0x1af2042cbc70109 0x1aa435886a51076 0x142403f81ad047e 0x3bc03a44e18a1a))) (q (q (w 0x1df435687ed0646 0x27445ff44f78f2a 0xfe178803e8a2b 0x208428cc13b0a99) (w 0x142427b87a10f12 0x310c15c856e8a43 0x1e7435280ef0996 0x278442e45358eea)) (q (w 0x143c11b85350276 0x19b418f84128a8f 0x172462180750827 0x1e3442e80ef04ca) (w 0x119c40687a50eaa 0x1014290854707fe 0x143c27b855709c2 0x172227bc39d0a1a)))) (q (q (q (w 0x1a94416813b1286 0x25c403f823f01de 0x172c21880e88a43 0x1e840778a710a6a) (w 0x8f418340e98eea 0x8f60778265054e 0x172c44585ed0f0e 0x3a409d885d0b92)) (q (w 0x143c2868c190a42 0x3a612d839d0a12 0x181c182823506cd 0x14862e485c71116) (w 0x172c44585ed0479 0x1e1c09d88550b92 0xe74286879f1832 0x5bc5a3823d84b6))) (q (q (w 0x2b4229ac027073a 0x273a2a3c8d7123e 0x15fe39187250876 0x1fac35682c11885) (w 0x169e2908be88b1f 0x4342268b9f0aa9 0x16ae01388f08b53 0x143c48784cb0fc9)) (q (w 0x4ec290885c8b5b 0x142446f83230b5a 0x16a42b545bf8a1e 0x5bc27085bf0ade) (w 0x2b722d4c39d05c6 0x19b42ce824305fa 0x199c0e785c90b9a 0x16b429c8b6b10ba))))) (q (q (q (q (w 0xb8c2b7856d06be 0x11845088a3885fb 0x192c41e848f07d2 0x243c60c885d0b8e) (w 0x94c03f82fd0862 0x5bc28685a90d6e 0x96c1718909073a 0xbf62d58535004e)) (q (w 0x1bf22cec52102d1 0x169c33343218642 0x143460c813b0642 0xbf40ca85a7873a) (w 0x16ac29a82e302de 0x16a61ac8bb885fb 0xbf61ce82fd168d 0x244a2d6c50f0fe5))) (q (q (w 0x118c44a42fd85fa 0xfac48e848f0596 0x274303864b07da 0x1af421d885d0b8e) (w 0x20343aa88230fda 0xc8c18e831f0f96 0x1af441d86ac8b7f 0x94c11a86a90d62)) (q (w 0x88211ac50d0a12 0x1efc3f68a890876 0x1fac35687e10e76 0x171c328885f02d2) (w 0xd9c07686070c1a 0x138411a85bf10e6 0x138645c8668846b 0x1f143a488011129)))) (q (q (q (w 0x20f4232846307da 0x30a421d82cb091e 0x171c303864b123a 0xc7418f86b7189e) (w 0x118e1ce850d0cce 0x171c2dfcc4f0d6d 0x118c15c83690c0e 0x1ada231c39d0a1a)) (q (w 0x306423185d384a6 0xbf42d5853502de 0x9c1ce850d04b6 0x17dc11f8304804f) (w 0x1484303885f05fb 0x306409d832106ce 0x148229ac39d0a1a 0x301460c813b0642))) (q (q (w 0x9c0ca85350476 0xe742d5816f0a1a 0x8ec11f886c804f 0xc8c09d852110ba) (w 0x9e0138912832b 0xc86251849f0ab5 0x9e22a80271691 0xa9c1b382631269)) (q (w 0x172c2e385ed0c0e 0x143403f86b68947 0x119c035455b873a 0x1db4244845a80d7) (w 0x1f1c077809d080a 0x14243ec874d100a 0x172c45385c911b2 0x60c0b4839d04a6)))))) (q (q (q (q (q (w 0x8dc2a682988913 0x9a42b742998306 0x3bc14c846711be 0x60c0b485cb114e) (w 0x15bc23389b084d3 0x192c13488e30fba 0x9a60c181690b8e 0xfc1af825503f5)) (q (w 0x1db422d843108c2 0x9a409980ef080a 0x143428785090912 0x172c45385c911b2) (w 0x171c303891d0572 0x9a60c1839d02d2 0x1e24244c4cb0add 0xa04134878500d2))) (q (q (w 0x143c284891d0572 0x5a42e38607073a 0xe7428686b70306 0xd9a134c55b02a6) (w 0x171c30382690ba6 0xe74286818302d2 0xfb401d42698ab6 0x6dc111809d0132)) (q (w 0x1ac30185a50672 0x74423a8a910b1a 0x128c45385af034e 0x3bc53885cb0b9a) (w 0x4d409c812505f6 0xa0415c825d04a6 0xe740998183123a 0x171c53887d68077)))) (q (q (q (w 0x60c07f803b0c0e 0x4ca01dc39d0a1a 0x60c01d887301de 0xc5a01dc39d04a6) (w 0xba426d8bc3068e 0x132c01f856f1372 0x14243c280690f12 0x1ada035c39d0a1e)) (q (w 0x9a4092806b0076 0xe7428681470ab6 0x296441e403b82a6 0x2044265856f0862) (w 0x30432a850d0a1e 0xb8c0c1807f121e 0x764408406b873a 0x143c4878099862a))) (q (q (w 0x69e171839d0a1a 0x143401d806b0d6d 0x3bc3be403b873a 0x1df42c7806b8f9a) (w 0x60c08f41b78306 0x123a08fc50d0fae 0x30432a846700b2 0x20740c1839d00fe)) (q (w 0x1661ce850d02a6 0xd2c60c80211035 0x60c1ce850d00b2 0xe7401d811f0266) (w 0x861ce850d0d6e 0x4414c81250225 0x2c5c11b856f11be 0x4b412740118306))))) (q (q (q (q (w 0x310c07786e90f1a 0x1fc0c180110572 0x472008c50f0a12 0x11c003802501ae) (w 0x15b42a480bf076e 0x9601f835f0ade 0x1a401dc1510df9 0x171c55e40598862)) (q (w 0x247407786070dd2 0x2fe03f81831886 0x2fc15c80590049 0x9c28681530022) (w 0x46010839d0306 0x1a8c34c80fd0ae9 0x60c1ce80110d5a 0x15e2008c29f0042))) (q (q (w 0x10fa02cc6e908d2 0xcbc04e81510b2e 0x1f2440487510e02 0xb0415e82bb00ea) (w 0x60c05f80ef0aea 0x19a03ac07f04a6 0x1cdc3ed86f108d2 0x60c03a87bd0fa2)) (q (w 0x1aec0fe869880cf 0x6dc02c80670d56 0x840c1839d0022 0xccc37786628023) (w 0x15dc2bd84a1044a 0x15bc2b688df0a72 0x10c421c843307d6 0x16658b848f0922)))) (q (q (q (w 0x10c424784690df9 0x143c2868059004a 0xb8c0c1839d0a12 0x304349865502a6) (w 0x1660c1839d00fe 0x107c21880250fb9 0x1bc42348abd091e 0x195417180590f9a)) (q (w 0x60c1ce807f0182 0x19140e98ad4804b 0xe740c1807f0182 0x7bc48e405982a6) (w 0x11141f586070c36 0x123c24885c7088e 0x1f6c3788469157a 0x1ef43e887370f9a))) (q (q (w 0x30432a802500b2 0x60c1ce825300fe 0x9428686b6804b 0x9c0108011073a) (w 0x15ec1e489f48023 0x222403440218aee 0xefc47640258862 0xa9c22d845d0356)) (q (w 0x128c46c85ed024a 0x13202cc5c90b96 0x60c2478431007e 0x8e01f8022809b) (w 0x1343258631004a 0x8541134025873a 0x1ec33b403f8626 0x162423788c1007e))))))) (q (q (q (q (q (q (w 0x119c40e834b1492 0x17b4617404d88c2 0x29c441885cb0472 0x8a033c18301de) (w 0x1340124023846e 0x961ce850d1832 0x18e2026c89f185d 0x12c42b64075935e)) (q (w 0xe74012813280f7 0x289c21c8058804b 0x166234874702a2 0x60c37d87fd025a) (w 0x201402c409d81de 0x3bc0c186ff095e 0x2fe0e6803280b3 0x54c04e805900fa))) (q (q (w 0x1424287823b0482 0x1661ce80810106 0x2aa204ec66b0969 0x11a4011405980b2) (w 0x60c1ce850d0dfa 0x44012805902a6 0xda2011c39d0266 0x90408b8183009a)) (q (w 0x961ce850d0476 0x19c026c2c11851 0x59a012c39d004a 0xcc42e881b91522) (w 0x226416582c70caa 0x60c2338111091e 0x22642f2836880b3 0x3b42c68593151e)))) (q (q (q (w 0x5a40b58139026a 0x195430785d11516 0x3060c18467091e 0x8c1ce8025154d) (w 0x965d580208047 0x8e1ce80230265 0x97c5e383350615 0x50448783fb00fa)) (q (w 0x35e17189091216 0x243c03e822717b1 0x35c0d38343068e 0x277207ec2e31212) (w 0xf9431d8649036a 0x2f1a088c0890d8a 0xc541fd807d04be 0x35c07e834b121e))) (q (q (w 0xe74284850f0222 0x35e17189091216 0x98446f82f51739 0x3f61718183024a) (w 0x10d41e580e702cd 0x60c25784771042 0x2040418b170a12 0x15b44e188de8227)) (q (w 0x182421888b90ade 0x26418d83671132 0x2540c1823b0226 0x2c5c286850f0a12) (w 0x60c22786fe8227 0x109c21a8abc822f 0xbd4180411f8306 0x26418d811f11be))))) (q (q (q (q (w 0x2c5c07e8113022e 0x143c28482e30306 0x43c1af40998a1a 0x1f40518085022a) (w 0x16c48783fb07fa 0x44448480270286 0x242c1ce85090a1e 0x2f1c04e40fd85c6)) (q (w 0x3f448783fd00fa 0xe7409981530132 0x8c06b82e31212 0xc5a04cc0270022) (w 0x315c3f2409d8422 0x10ec05a40d7911e 0x20543a287c301fb 0x18140d280fc821f))) (q (q (w 0x43c62b80fd8cae 0x205c62b88928223 0x35c089c11108ce 0x23412f8008822b) (w 0x1f8c487888f07f6 0x2340f38b04822f 0x3f401ec03d01ea 0xf4449408d821e)) (q (w 0x2360468467102e 0x45416f82d5022e 0x143c17d8141027e 0x10c0fd40fd8a1a) (w 0x243c1fd80a304be 0x1f9c089806d0112 0x7ea087ca531216 0x22448783fb04be)))) (q (q (q (w 0xb7c3f38a53011a 0xe2c5fe4089821e 0xc5418c840d068e 0x9c406880f30196) (w 0x143c07e80890016 0x50462e40898a1a 0x133c5b78738811b 0x2345298c2b0a56)) (q (w 0x1f643ea83fb007a 0xf6284850f0112 0x9541de80f50cb1 0x243c06b811108c2) (w 0x5041a588c105f6 0x2eec4874089827e 0xb54144803f178e 0x143c04482b905be))) (q (q (w 0x10ec1a588c10a1a 0x20440e6899c807f 0xfc52980eb121e 0xf41a581331036) (w 0x60c1ce850f0a1a 0x140038142807b 0x206c12b87e6807f 0x143c28681330113)) (q (w 0xf40c1839d01af 0x3ae33b84b4807b 0x4401380990079 0xd1c04e40118046) (w 0x240078c248047 0xd141a484b2807b 0x27614886768133 0x51207ac18309ed)))))) (q (q (q (q (q (w 0x97a07ec005000e 0x340a2410f87f6 0x26045ff4111801e 0x1145c0856c8227) (w 0x44a08acb831472 0xe74487811387f6 0x3d6008825b01ea 0xba40ac80730229)) (q (w 0x104c020411781a6 0x215413285c90a42 0x60c3c488050e9a 0x143c28485730aae) (w 0x3064089813b0a1a 0x96c0c180e90f3e 0x3d4008839d0a1a 0x45423f858681d3))) (q (q (w 0x3d6174854b06ae 0x28e41c684d50add 0x47e26b856e8227 0x4d60af862d02b5) (w 0x10c0398a390245 0x54e068800f02b6 0xe0c06a80470245 0x48e4848a390226)) (q (w 0xb8c4848a39023e 0x696064885882bf 0xfcc0d3c981072d 0x3f4487815f0702) (w 0x6940a28061169e 0x108c24041ab85c6 0x28c02281a6836b 0x1840d5890f07f6)))) (q (q (q (w 0x6940a28b4f00b6 0xb8c008802701fa 0x35462f405b81d2 0x242451c81130246) (w 0x13f428a40a385c6 0x243c1ce80a307e6 0x126405141138382 0xf7409a40a382be)) (q (w 0x28c1f9852b07b6 0x2aa051c90f0226 0x3541c683f9008a 0x15b40da807102b6) (w 0x243a022c9091472 0x242402283870b86 0x19dc4d9404585c6 0xb8c484856509b2))) (q (q (w 0x354211815c8157 0x15bc2b680ab071a 0x242408a8a3906b6 0xa3408b40d585c6) (w 0x1f44e889b30cee 0x1cc09a83db121e 0x28c02280d507ea 0x2424008802700b6)) (q (w 0x482022c0e905c6 0x15941db89b3055e 0x15bc2b68549071a 0x16e17189091472) (w 0x28e1ac847f09fd 0x704051805b16d5 0x189202dc2e3038e 0xd7c2b7856d0156))))) (q (q (q (q (w 0x28e17189091472 0x2ae2b7820316d5 0xacc1cb80d90ed5 0x10c45b5827503be) (w 0x49448481110156 0x5140308b4f01fa 0x2dc2030c2e3034a 0x6ba06ac0d306ae)) (q (w 0x2ac5b5800d0012 0x19dc19540ab9212 0x56c0848acc81fb 0x3f424c81bb00de) (w 0x11fc17189090156 0xad4100811880df 0x1bc06880f3001e 0xe0423f80d500c2))) (q (q (w 0x24240c1805b0146 0x54c03740ab85c6 0x28c1c0847f00c2 0x16c171890901ea) (w 0x9c02281830156 0x8f2022c0e90022 0x23ba02dc0110306 0xb8c0c1839d0b4e)) (q (w 0x116008804500b6 0x19a02dc1951045 0x171c303804d03f2 0x30643c3818310aa) (w 0xe7412d88ef0a1a 0x39c19889a0809b 0x16444c8a8b06d2 0x20c040823b0c1e)))) (q (q (q (w 0x10ec24780c10caa 0x1e943ca87a308ce 0x60c39687910f32 0x60c02d87ea80b3) (w 0xe6c23283f080b7 0x1754216848f0c56 0xb2c453864b063e 0x172c2e38521058e)) (q (w 0x263c3aa880d0a46 0x306409d8195105a 0x10ec04a85090306 0x8fc0b2886c80c3) (w 0x31541d08a9c80cf 0x20f403381691512 0x18342e388330ca2 0x291444c86070c16))) (q (q (w 0x1cec3df87ed0646 0x3b421d81830fc2 0x19c0ca881c80cf 0x16c286818300c2) (w 0x19e0c1859c80c3 0x19c2e583630e69 0x130c60c813b10be 0x10ec030823b1856)) (q (w 0x243c02c823500b6 0x306202cc183073a 0x16e0c1839d08c6 0xe6c16584651129) (w 0x10b41b4848f0822 0x192c18f831d0856 0x171c29088a70c0e 0x60c416898f0b96)))))))) (q (q (q (q (q (w 0x1d34402813b0876 0xda2030c5090f8e 0x214c121406f8292 0x16342a7820b10be) (w 0xad42c881b9039e 0xc7403782b90596 0x2060c1831b063e 0xd9c03382fd0c0d)) (q (w 0x39c04040838306 0x1f1c03080d901da 0x10ec28488050e9a 0xfc2030c13b0106) (w 0xe6c23286170c56 0x10ac216848f0822 0x229c325832108ea 0x263c2e585c71066))) (q (q (w 0x28e09d843b105a 0x1184452809d0b0d 0xc1c2fe8651091e 0x98c03c823f021e) (w 0xc841bc80808157 0x82c232862708be 0x192c183848f0352 0x171c44588d91066)) (q (w 0x2ac42f85c90b96 0x39c15984c904c6 0xfec05180d901da 0xc6c03782b900c2) (w 0x25460c813b0106 0x1434284818300b6 0x2f3c29a843b073a 0x143401380590f3e)))) (q (q (q (w 0x96c022804d073a 0x4ba013c1830022 0x20cc3258c290876 0x172c2e3831b06c6) (w 0x306409d885f00ce 0x1643cf80270476 0x96c0c1839d0a1a 0x464898011008a)) (q (w 0x9e0a0813f0e81 0x47a008c0111691 0x119c40b404585e2 0xb0421d8560809b) (w 0xd1c1a18af880b3 0x1861a1873880b7 0x194a033c8770e01 0x1be0068009001e))) (q (q (w 0x1922040c53915a1 0x20e0068009001e 0x2492040c0810ad9 0x256a055c5f70d12) (w 0x8bc1eb40c187d2 0x119c3f340d58a52 0xfec29540e7903a 0x108c23e848281d3)) (q (w 0x3b62c28589075e 0xb4207ac26511a5 0x4422a41098be6 0x43e0e78b0a8023) (w 0x1baa088c1770dd9 0xd4c5dd411382ee 0xc6419e8226822b 0x4ac0b44117862a))))) (q (q (q (w 0x20644c3881a823f 0x127413c4121903a 0x1e7c2df871e8247 0x11a44418abc825f) (w 0x5dc0c08698826b 0x1e9442e8724828b 0x54e19d88da8293 0x1a6a07ec00f01f9)) (q (w 0x26420adc145157e 0x5dc225415f82ee 0x133c52c813482cb 0x6960b986f4832b) (w 0x69e1a9834f1811 0x1d5c5d28bc10cf5 0x14ac15c84ed045e 0x29b451e89690986))) (w 0xc6c0cd8c2b07f6 0x353 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,1121530463808585775),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,12886327449),(13,23021416343095400458760059978073857048005549752351),(16,517249969260297448407461202620828797698114),(17,842268248611438731),(18,34713473950665249471651175985634715939464559525954),(19,842259452384034912),(22,127008761045127),(23,1103484725325373614),(25,75264524642109965081100456),(26,2515266397298923014271456770277404),(27,693282995252667918627511648273),(29,3164318370777797916194822095634463),(30,8412526040113757683728),(31,10470252679),(32,26296202859679909463449626),(34,1121528812863299737),(38,9298194897145512566875),(39,1121530462466408600),(40,480499473145944359174848778923432426545168),(42,12483739734),(43,1589803657770491930),(44,113643491624268673533354039),(45,851283145185796126),(46,1139514622124294240),(47,37782510941183411803652118),(48,6973711527561804357718),(49,11745411211),(50,11745443855),(51,9150404801458388541468),(52,14564114486),(53,100061598179351),(55,8412526040113757782044),(58,1544764912113598486),(61,75263602106724806187786394),(62,136905372278929),(64,916150892673274566299057872951),(65,8855464075063215849584),(66,68915671624570731414888598),(67,96218677125259),(68,74959156677695648316448800),(69,6899893027717365506078),(70,842259452384034902),(76,9335079425928473149594),(77,1425515),(78,1103507265045233832),(79,139104395853997),(81,20106845306310335458516768820782350352),(85,1418702610219368508),(87,20771215915279992755492794126762762269),(90,17614339990117884059277381985326350368),(91,1116992773347090489),(92,1116998270905163831),(95,9187564043223361241256),(96,13873036977466138828856),(106,138554640236733),(107,1116978476004794400),(110,102265320087638),(114,846779546229653676),(115,138545579434077),(116,16175169681),(117,8412557569709464420508),(118,9335137998564903977148),(120,129756331638874),(122,2213875032013177929754),(124,12215058583),(125,1117025214578606253),(126,8412544060560386654376),(131,1135044011470151852),(132,2434136759790973803798492227059736),(133,819738700904062999),(135,127008760193063),(136,7084252339176946802719),(137,6862891410292029530143),(138,9335169526508725633197),(139,68915893003518413156712602),(143,10551803340134145040398),(144,869262905857409130),(145,1139516821147582617),(147,75262753556496865591304345),(148,616564264050621847800773845009),(151,86445058939818032509607968),(153,704559),(154,29319808793381737081315342),(158,136905372786833),(162,702640713216827423),(164,86447494099196842124509198),(168,240187873930778806523334483997),(169,869297544567718041),(171,3894532158230640210926681496739865),(173,85771571437601),(175,10551974491763392094230),(176,16107003994),(177,544755279439118145865691332752),(178,2535548817783202240663490249613341),(182,18136064199188363872485390),(188,79167052046361),(202,4888632693858897374771833597042702),(210,702614320642777105),(211,1139516821281767471),(212,76171218835663809217241233),(214,648567827518971919),(216,94018043199622),(217,98416089710726),(220,14905419600110310195234),(222,95117554827398),(223,99515601338502),(230,227),(234,1116946039942357079),(238,68915671629080378624761991),(240,12618689905101525147670),(244,1121528813870096557),(245,1035923583082487942),(246,1035927981128999046),(253,98967590600810),(267,102266125508746),(272,8276094665860160089353457924046865),(275,1026919682631098536),(294,564555066033151200969620537478),(296,102816485294234),(300,12765709898994048819229),(301,12886425686),(310,828762948898046099),(313,29319808829410534100279318),(315,1292583676697829402),(316,139101174456504),(322,14020088496554242416693),(334,9335115476167445512380),(335,1425494),(354,11806208973589042167833),(359,1292566082363932698),(392,56826413405907541311021203),(402,12953493683),(406,5030423862522779892640633409757200),(411,12987642820766038949920),(431,1139547609419391129),(446,1040455771153162409),(447,14794739153262386675778),(456,1468229558448218118),(457,136904701657289),(460,70424393500967193698295846),(462,1425454),(466,824254950418882710),(469,9150666051479267508390),(470,1139547611097038878),(473,16980418716),(476,32040223946946570214768650),(481,1544941098456166568412466453417991851971438222741621440543),(486,106394622148047674742071328),(487,95669055742099),(488,1966310),(489,1135039055009685597),(490,136905372827879),(491,138554640236716),(492,101167352111273),(511,1134986277444886544),(513,1085492869354692816),(516,12885426223),(517,102815948431456),(538,710652844971044110869247524896),(552,8892371100400816390344),(566,37783211917454912755327005),(568,138544975421470),(570,188022327369750),(572,307037240588872625725987373084),(574,1139536064882999453),(578,85772310036623),(579,12987016787981636993041),(580,1121528813870317752),(582,26599578080260235488075790),(589,136355079839911),(590,9334921798841869369497),(600,1103484725190959258),(603,12953550881),(610,16106512414),(611,1116992771535577142),(622,76171477306280015704719528),(623,8523233532751855911081),(624,126043283255923107051298845),(626,8458680984928513353349666960007250),(628,869298643206905942),(632,4612208495364367941682),(633,106115422855328),(640,1139544862250991788),(641,1080992019110232231),(648,15503581319),(651,41875712355469323939799440425404858399),(652,309514329630169990504271577119),(654,931027628072796158036596424736),(670,1693419986251063352),(671,1121502422705283232),(672,14020088509750865256508),(675,35062206468091818094813210),(680,1117027413601517748),(681,9335169525958634315948),(682,138554908508340),(685,95667175546895),(696,1139547611097211064),(703,76171476657679193709215774),(704,100065759379479),(709,6863017558368784343209),(710,14351864145614343323654),(714,12987052816778924843040),(715,15089887040847405711394),(716,127005942538415),(717,37783396411922744837865497),(719,3514655),(720,3547451),(721,103916131229862),(724,1139543211641249949),(726,15435825199),(730,3318037),(732,3449113),(733,3514649),(734,3547417),(736,3416349),(738,3547421),(739,3383583),(743,1116998272918749241),(744,3547423),(749,623997044287575777866839122087),(750,96218677297291),(752,846779546028187787),(757,1116998273120706712),(758,3449143),(760,3547447),(763,3383611),(764,13872496542762007986201),(768,136902151209129),(775,3547457),(776,3187015),(778,36574286124867380446691360),(779,14647165200672710262850),(780,53332085841953),(782,15052993570294320398402),(783,80273610948638),(788,14027186342),(791,9335137994164172857501),(792,3383639),(794,29319845736440270485192726),(795,3514711),(798,3383643),(799,2842911),(801,3514715),(804,1080944184179867760),(808,3514721),(811,1116972981198831736),(813,15975668589028874379286),(816,819754099772031030),(820,114860719424487787185266717),(821,1139513522210095258),(822,3416435),(823,3449203),(826,2535541388330389455694742132350993),(827,1026919683100868776),(830,101167352111239),(831,86441553801713006451875865),(834,11806208973589243494429),(837,37783396411922746716946464),(838,842270998531358858),(839,102816753819802),(842,3383667),(847,27808651527870649867649038),(865,684627416971264024),(874,810742502202212376),(882,4464634531228745654297),(883,27506309415020548453507086),(915,203421664428114),(917,819735405792378934),(919,837768498281513018),(924,98967590600790),(926,80273610948698),(928,80273610948704),(929,3383607),(937,106114483224733),(939,1135006073687965820),(940,37783396371375504717447200),(941,139104060121269),(944,11806461178467179749408),(945,27808651550416138681237526),(950,1540281106246066198),(961,106114214789273),(973,8597209658031483486350),(1029,132506654679185),(1042,125359158403281),(1043,16108011694),(1044,2629919),(1045,1445673074652561430),(1046,10551947470165694996502),(1047,86447346525242053827764246),(1048,19647110820264355939139598),(1049,3449209),(1050,3088705),(1051,1445722008624889912),(1052,26599578134303431016497166),(1055,2892063),(1056,1589788262728384526),(1057,101167352111270),(1058,10551929440923711381518),(1060,100615380738099),(1062,828762948495417479),(1064,1080949679992873053),(1066,86441553801713007995387935),(1067,96719821358681035907727392),(1069,102266326843558),(1070,10551947470165694996494),(1072,9664208929),(1074,124528251687765581784162329),(1075,29319845736440270149992480),(1076,10551974489564368805902),(1077,9335079436924461883563),(1079,1044962122311065775),(1080,559606930624056423382736355374),(1082,10588976081698453446681),(1085,1139513522008596634),(1086,80273610948694),(1087,127008761045158),(1090,37783211921949166198521888),(1091,27506309415048039130251290),(1093,3416379),(1094,2580767),(1099,139101174341792),(1101,36574286156372784414244886),(1102,1139547609419415733),(1104,2810167),(1105,1292563883072208918),(1106,16980418780),(1107,3449175),(1108,2810143),(1109,26599578080260235488083990),(1110,3088727),(1112,1116998272918667321),(1113,1040432131183337622),(1114,136351656386614),(1115,12654903332112488210463),(1116,3416445),(1117,7121285487298574753916),(1118,14315123807345938333762),(1119,36573843362462369216593952),(1120,16980418748),(1121,6457108103609828458526),(1122,102816082608267),(1125,56826413437437686706446470),(1126,106115422945453),(1127,103366643826827),(1128,6899852479376994861102),(1130,1049465169229701263),(1131,1414163272303042586),(1132,3416411),(1135,9298280537558256320614),(1138,139104395854029),(1139,106115020071065),(1140,1966110),(1141,126450683011155),(1146,783706608773414958),(1148,85768349671451),(1150,12550791307),(1152,9150670557827942875304),(1155,7121285486199667310766),(1156,16711983288),(1159,1966254),(1160,68915671624575129729958038),(1161,1425504),(1162,16912711773),(1163,1135009922045796476),(1164,11585037196439035699226),(1165,1116994424628682904),(1168,1135039609665061033),(1174,2028448957264014187361744988487686),(1175,2028404384168011861222355525255174),(1176,13872496542762679066649),(1177,138555109056542),(1179,571996609764109550677930729494),(1180,1396148323836420118),(1181,16643981415),(1183,1540281106246066246),(1184,132506453704913),(1188,849303339624973870246088081440),(1189,864757652734271518),(1191,1085495065290580110),(1192,103915594293390),(1193,106115490046121),(1194,127008761110663),(1195,1134992874514653275),(1196,1896143544348508216),(1198,6936818046562217615530),(1201,132506655146185),(1202,1026942225639637192),(1203,13872514559909296537625),(1204,12953493664),(1206,1589820702147141702),(1207,136905573990569),(1208,6715398548333900587023),(1209,1292586425544015904),(1211,10551929440923711389721),(1212,11585118260681431556122),(1213,27808651491856696322809878),(1215,11806479192865420607517),(1216,136905372786896),(1218,869298094524833945),(1219,139104932995265),(1220,113647919311233919278915609),(1221,1135043453593067613),(1223,29319698112917294823981078),(1224,10551803340134145040406),(1226,29319845736440270149648410),(1228,16926990841650492131721238),(1230,1085494518957400233),(1233,869297544769020057),(1234,1139516820946133145),(1236,9187577559523492823249),(1237,37782510927659966457446429),(1238,10551947485558790660121),(1241,8486331036855090659496),(1242,10551929453568162258970),(1243,1139547609687883957),(1246,16926990841650492131713038),(1247,1121530463808970968),(1248,12886081569),(1250,9298244508215709917355),(1251,11437373169657520209951),(1253,869297544366366874),(1255,37782510927672060481372190),(1257,101167352135815),(1258,1121530462130938039),(1260,62480855834030792379256836703039782929),(1261,36573400654127492019470361),(1263,1884246),(1264,1292583676697788442),(1268,1139544860908806301),(1269,12618009843415447429145),(1270,96218677207186),(1271,203426093613138),(1272,36573216146123571549315086),(1273,12617969311018800898073),(1275,1666395640714379335),(1277,931024605758134528723592339478),(1278,1288114707726852118),(1280,12765709898993713274909),(1281,1121523865061171369),(1282,106115154313369),(1285,131953610571830),(1287,3615971714397513334806),(1289,15571148998),(1291,1040432681274646678),(1293,106115489833105),(1294,842273197621723275),(1296,106115221397649),(1297,1715924790516842528),(1298,37783211944482009621430304),(1299,29319845686869884500394006),(1302,121509726724252),(1304,136902151209143),(1305,106115557187614),(1307,138554908549300),(1308,1121521666105114777),(1312,1121523865061171353),(1313,11806479192865622130720),(1315,1139547610493149365),(1316,1139547609687875765),(1319,846779546498138282),(1320,842273746773524627),(1321,842273747780214938),(1322,9298280537014742220980),(1325,12765583798204147130397),(1326,1139544862049927341),(1327,10551785325185745502233),(1329,132506654998697),(1330,9335151509363786195153),(1331,846779544618852499),(1333,134702725243034),(1334,106115221364881),(1335,11437508292489815449622),(1336,10551929453568162258958),(1338,1121528813668958412),(1339,96218408689799),(1340,132506990731433),(1343,29319845736440270485192730),(1346,106113409425494),(1350,16107405340),(1353,139104395829393),(1354,12214657078),(1355,76472675500278829288685715),(1356,1666400589724794962),(1357,16107618358),(1359,29319808829438021958082586),(1361,1139544860908757171),(1365,869295895300276381),(1366,11745411217),(1368,127005338452137),(1370,103366643761299),(1373,1589820702147141654),(1374,10551947455322220896270),(1376,134702389682322),(1378,98416425255046),(1379,1896081971361939512),(1380,1040432681274695830),(1384,13651113082135461191735),(1385,15369437304),(1387,1896084170720739384),(1388,72844127014384029586751623),(1389,1121528813870399654),(1390,1666395639909113906),(1393,12617969311018801094687),(1394,106114214731921),(1395,12987070831177165439005),(1396,26296202859679909463449614),(1397,1026919682832433320),(1398,36573585126074031523758106),(1399,6936818046562150334610),(1400,842269349062525062),(1401,103366643802282),(1402,103366643802285),(1403,6936818043812901617694),(1404,98967590600734),(1405,1139547061005811892),(1406,864790096045736000),(1407,58035339234529919429312576),(1408,102816283992218),(1411,102816753819818),(1412,356564513825117191231429148688),(1414,9334894774494990540970),(1415,1139547061341700269),(1416,842269349196808334),(1417,1878051628255993882),(1418,6715317457704702402614),(1419,138548934877277),(1421,869297544769216672),(1422,127558852591782),(1423,37783396411922744837668889),(1424,136902151053472),(1426,11745288327),(1428,126453636219014),(1430,100616521998366),(1431,9187577558973266985127),(1432,623997044287575777866839130279),(1433,102266997956777),(1436,6899915549015916511403),(1437,136905372598441),(1438,1884190),(1439,1139547607875936425),(1440,1121523865061089449),(1443,385054),(1444,1425438),(1445,1825580289944514897476308764278790),(1446,1121523315976298665),(1449,1121502422638190765),(1450,1121502422369714342),(1451,9150404799260976144438),(1453,10201538649),(1454,16644243545),(1455,1121502422637977753),(1456,106115154387104),(1457,1558295504688332826),(1458,1103483076057931942),(1459,83569997979735),(1460,139101174431917),(1461,837770698043064486),(1462,869298643206905886),(1463,130304678666394),(1465,1121502422503882782),(1466,128104850071694),(1467,1135044011469668521),(1468,127555698098265),(1469,16711983256),(1470,6936818041062713122950),(1471,138555177181353),(1474,9335156008563756302517),(1476,139101174431925),(1477,139101174423733),(1478,130304611573926),(1479,68915893008023661850230952),(1481,7121276478999942758446),(1482,1974501),(1483,74962293209725405503021223),(1485,1121523863249158325),(1488,7121271967153038532638),(1489,9150611980242568675448),(1490,1116991675178483832),(1491,188022931521558),(1492,1117024664486740134),(1493,138546586230870),(1494,85772310077578),(1495,1049431082355728518),(1496,1085482419967197336),(1497,1067447680156934282),(1498,936844939492425864),(1499,8412584596256037658792),(1501,9335169526508390088877),(1504,9298276004824792498293),(1505,124806650757288),(1506,74962256293718160435437736),(1507,8412557571359201657000),(1508,68915413320611904489603206),(1509,12617982822367774367769),(1512,9298280544162574434484),(1513,16644882552),(1517,102816082665638),(1518,788212957716758558),(1520,12618117932005862875158),(1521,846779546699481258),(1523,842270998598623371),(1525,1040432681274720431),(1526,69823878640316744065187990),(1529,85765866643483),(1530,1135044010865787060),(1531,9298280536463375761577),(1532,846779546028318867),(1535,1884207),(1536,1884334),(1537,1139516821147631786),(1538,10552240204141474078734),(1539,15436562490),(1540,98967590600751),(1542,1139544861982597307),(1543,1085466477988249768),(1544,100065758928919),(1545,126454038126616),(1548,737327),(1549,98967590600800),(1550,837765749502435463),(1551,85768014356507),(1552,6862891406993494630427),(1553,102264782405655),(1555,1035926881885814886),(1557,16175136913),(1563,11806208974138932191257),(1565,1121523315305357481),(1566,16107004000),(1567,1966176),(1568,10588994098295986184221),(1569,19647110815760756311769105),(1571,16711983320),(1573,1067480117562171565),(1574,8744693534779314937998),(1575,86441553675605619815735313),(1577,1067455927769473194),(1580,846779546430816403),(1581,74962256293718159898493070),(1585,11745443979),(1586,11745411207),(1587,12282355847),(1588,1121530463808970936),(1589,9298280541963551563947),(1594,925782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae1ce85170afd 0xe741ae82970006 0x440cb816f00aa 0x174409787e68007) (w 0xfa424886550a1a 0x2454001822f0a56 0xe741b9816f032e 0xd4460440038022)) (q (w 0x4bc0ad81aa825f 0x15400182ef05ca 0x441ce81a70352 0x1fc09d816c8007) (w 0x1abc3ef80ef041a 0x1fd43bf87970e2e 0xc6c02a81a90006 0x243c008839d034e))) (q (q (w 0x5b61f9852a8007 0x2e545d184fb01da 0x1c7c01d878681db 0x3b421d850d0fce) (w 0xdc4172816f032e 0x1541ce898706da 0xee48980110006 0x1bf2076c19706e1)) (q (w 0x1e1c3cf881d02ca 0x1f1440087490e3e 0xec48980ed0a1a 0x243c0018011073a) (w 0xee0bb81508007 0x65c4d184f30939 0x1bf40bb808881db 0x3b44c387d70e3e)))) (q (q (q (w 0xe74286850f0006 0xe7428687f50022 0xcf46044089921e 0x13cc60440ed8676) (w 0x441ce88e7032e 0x409941518006 0x22407682ef06de 0x3b6008839d0006)) (q (w 0x206c0b2c43b0075 0x1c7c3f387870dfa 0x544076850d0fae 0x13cc07540ed873a) (w 0x1fc09a415182a6 0x1c4c3e687d907de 0x66c00086ab0de2 0x14243fb41a782de))) (q (q (w 0x54c2798c1a8353 0x22407687cf0002 0x1e1a001c0110006 0x1c7c37e87e702ca) (w 0xbac4d285730242 0xc1ce850d0a12 0x9e402a40898022 0x4400182eb0112)) (q (w 0x1e5c18d89188113 0x222c13c836d0fea 0x1dfc47c89b50b92 0x1bd457286af02e6) (w 0x1f3c38b82eb134a 0x44001839d0112 0x1f5403f81948113 0x28cc37887cd0d56))))) (q (q (q (q (w 0x5bc0cb835d0002 0x7040e1837306da 0x143c4878ae505d6 0x2240088003073a) (w 0x65c000835c81db 0x1f3c0a9c37306da 0x704175808901da 0xe00880030386)) (q (w 0x2261a9834f01f9 0x29b41ce815b01ad 0xc16d89a5130e 0x3012076c90f0022) (w 0x9dc55e4165907e 0x3b60768912832b 0x6ae0b78ba102b5 0x5420d7cb6d1309))) (q (q (w 0x15fc38941b58002 0x132c287871c836f 0x1c3419481b70252 0x29b434d81ab036a) (w 0x3b439287130e36 0xc16d81af0dc2 0x2612094c4c50022 0x4be16d88e7025e)) (q (w 0x1e4c62783290869 0x6ae37887dd0d56 0x237c29c87fd0041 0x10c4520856d0996) (w 0x116c24783770802 0x236445c864b08ba 0x2af41f685c90b8e 0x1fc37e812d026a)))) (q (q (q (w 0x6ac287850d0d6e 0xb6c536815b0a26 0xca421a8c048357 0x1e5437987ed035a) (w 0xb6c536815b0356 0x2d4c5e381268357 0xb6c48481ab02a2 0x10ec33a4127825e)) (q (w 0x54638186eb0e02 0x1fc0a8812d0329 0x22e40124195865a 0x4d42e48445088e) (w 0x1f6c03f8c4f0cea 0x1ef43e886ab0f26 0x14340ca86f10fba 0x6b40b283cc804b))) (q (q (w 0x56c01287950f9a 0x6c1e1880e804b 0x29b40ad8915036a 0x1434010401b85b6) (w 0x116c247840f1756 0xfb446c88b90c96 0x5a409a85c90b8e 0x1ef43ee86f1025a)) (q (w 0x1f3403f87db0fa2 0x9400d86ab0043 0x144c536815b024e 0x4bc48a812905b6) (w 0x243c07680110006 0xb6c0cb83728037 0xb6c0a98712804b 0x69a093c1c10386)))))) (q (q (q (q (q (w 0x28c41b9835d16ee 0x4a60e081c305b6 0x7040e182db02a5 0x4d41f78020825f) (w 0x1bc43e686ab00fe 0x56c0938129025e 0x6c5728025122a 0x6e07680110006)) (q (w 0x8644588d909c1 0x29b43578173189d 0xdca010c0210b92 0xb6c01087970002) (w 0x1fec01286f50f9e 0x6c00187170fbe 0x600880ed073a 0x152c001c04f0b0d))) (q (q (w 0x60c0be86ca8023 0x60c0c886c08037 0xf1c20884788043 0x192c249848f07da) (w 0x1ab44f8816b0b8e 0x963df80e1035a 0x3c00680090e79 0x1fac1398700809f)) (q (w 0x22650b808881db 0x49e0be81770d7d 0x49c36081870dc1 0x1b5c07087d4824f) (w 0x306413980d90112 0x143c11980010dfa 0x7ea044c3b30a1a 0xd4c1a7808905b2)))) (q (q (q (w 0x8cc48740898a1a 0x1be5dd806e8253 0x45ae82731831 0x2eec36a412f8466) (w 0x3845dd873882a7 0xb64037812f02a6 0x224094836d05a6 0x45a383b316ba)) (q (w 0x15c4094406f8466 0x4093806f05ba 0x1fc373406f8466 0x943f540898d6e) (w 0x45ae8088804b 0x2d742b980250466 0x436c82330002 0xdbc0cc81330466))) (q (q (w 0x961aa81470a1a 0x18ba041c8070105 0xd540fd80898392 0x9416982d90252) (w 0x482012c06f0a1a 0x142428685730aae 0x4840128b468243 0x10240378355096e)) (q (w 0x13e3f1804e804b 0x300a037c2d71139 0x63c3554121844e 0x14e456e412f8d9e) (w 0x59662786aa82a7 0x119c3ee4191836e 0x6442e3864b091e 0x1a5a0c8ca1b0f26))))) (q (q (q (q (w 0x4ec62789771436 0x123c28680e6832b 0x1a920d3c5c70c96 0x286c0d5c16b00fe) (w 0x6dc0d381951846 0x64611980010322 0x65636f84491045 0x8cc0008b5d0321)) (q (w 0x313c028419185ba 0x1f7439b87bd0de2 0x40db87930d9e 0x19542e889150466) (w 0x6be48a848f00a3 0x6d6119800116b9 0x8fc35f89790dbd 0x6ee60f885d12ee))) (q (q (w 0x6ec36489ad0dd5 0x19542e885a1036e 0x24540da848f035e 0xb7411980010322) (w 0x6d650d86ac8323 0xdc11085450b2d 0x20cc2dc864b0abe 0x1fc0b585cb0b8e)) (q (w 0x6d43e680e10432 0x1efc3f0804f0fd6 0x6dc3f6873b0da2 0xb4c15c82330002) (w 0x57a0e8c19105ba 0x1b443ca86f301c2 0x1f3432a85d10e2a 0xcdc0afc2330002)))) (q (q (q (w 0x6445ae81d103a7 0x12dc16e82330002 0x313c4bb86968323 0x308c0d541d18276) (w 0x3845f041ab83a2 0x1c4a0ecc82303a3 0x273a0b2c79302ca 0x6ac39286c1087a)) (q (w 0x6441b641e782ca 0xffc24383d28323 0x254c0c841ef891e 0x1b7c21e87dc8323) (w 0x172c4ac852c83f3 0x286c03f816b03de 0x6d43f587cd01c2 0x245424983e90da2))) (q (q (w 0x8cc0008b5d091e 0xc5c0d389fc836b 0x1f743ab80e1122e 0x123c0da84670dbe) (w 0xb4c16e81b716ba 0x8cc000836d0572 0x38436c41918322 0x6d60b5850d0fae)) (q (w 0x2d7435e8b090d55 0x7f450d80d683fb 0xb740db81b500fe 0x64432a85d106da) (w 0x12dc4a982330002 0x8cc634890e81af 0x54405186ea8323 0x57c284805104e6))))))) (q (q (q (q (q (q (w 0x6dc5ae80ed091e 0xacc4d980d90322 0xd341468297122a 0x14606b82330002) (w 0x1b82051cbb10a55 0x28c09440ed8cd2 0xd44051c22f06e6 0x8cc000890901fa)) (q (w 0x74a0a8c05101ae 0x20b20afc04f06a2 0x1b5439780e1034e 0x6465ae835109d2) (w 0x57c0c880a306b9 0x1440a881b716ba 0x14606b82330002 0x1be45698473163d))) (q (q (w 0xcf407e87570daa 0x4028833b067e 0x14606b831b0466 0x14342d081bb0f3d) (w 0x6bc2478655034e 0x2d740af819112ae 0x28e1198001036e 0x1b545d289150b35)) (q (w 0x28c19f833d0eae 0x14415c82d305ba 0x35c18d82330002 0xd440be86d480a3) (w 0x144093834d16da 0x14606b82330002 0x2cea051c1991641 0x54624981ef07d2)))) (q (q (q (w 0x10f4070884103dd 0x6b436887cd16ee 0x70411980010e2a 0x5960d5816482bf) (w 0x5440fc84670869 0x57c0f385c70c96 0x1f920a8c2330002 0x57e0e1850f09be)) (q (w 0x119c36f81d90fb9 0x171c453864b091e 0x2d740af81650b96 0xcfc5108151036e) (w 0x35c18d82330002 0x176a06bc05105b2 0x1456c415197da 0xad415880c701ee))) (q (q (w 0x6746158203040e 0x4a416c81c106e6 0x144119800101ae 0x6040c786c081af) (w 0x1a6c0be869682bf 0x49c510815f82be 0x402882d901ae 0x10f436b40518466)) (q (w 0x1ea421e815681af 0x1b2c3dd870f0036 0x9402882330002 0x1461a88a1a804b) (w 0x4520abcad30ced 0x22a44164115838e 0xd8401241658eda 0x3760cc80dc8323))))) (q (q (q (q (w 0x1fb20ccc35106d9 0x141440d41498292 0x208c0578700834f 0x1e8c3e487511012) (w 0x6b613589068357 0x6be00680091791 0xf5a0dac2d904f1 0xf20dbc1c1099e)) (q (w 0x6040a286b311ce 0x516079826c807b 0x6ee4c8882d0de5 0x1f620e9c13f0d85) (w 0x1f5a0ecc6db087a 0x10f43c941e796ce 0xec402441ef8d92 0x2eba050c0a1014e))) (q (q (w 0x8c45d941fd840e 0x42e14d810a8403 0x96a011c1410045 0x261c08a40dd81ba) (w 0x81e0e4886a822b 0x2fda105c0c70621 0x2e54480420d8386 0x8560e38bba8423)) (q (w 0x2ba110c2e109bd 0x242459840af82ee 0x8860e182208447 0x9ca112cb950805) (w 0x6344d5423182ee 0x4d60bb8134846b 0x89a044c3590111 0x19dc0904237845a)))) (q (q (q (w 0x8e60988a9e8243 0xdc211dc5a10605 0x19b4272423d8682 0x11d43de423f91b2) (w 0x6ce13881b28487 0x93e3c9843b0f2d 0x205a129c0c701ed 0x1c7a12ac81d0a16)) (q (w 0x13741084257965a 0x1abc0d2871684bb 0x25a460741a582b6 0x1f7212fcb61073a) (w 0x216a130c7fb0876 0x142c37e42698406 0x142c3f3426d8df6 0x5c437a42738fca))) (q (q (w 0x14ec24b84f084eb 0x6ac3fc427789de 0xa260e1858a8357 0x309a14cc507184d) (w 0xc0a15dc5070ea6 0x2aaa15ec3290256 0xb6414442c785a6 0x1f6421d87f68597)) (q (w 0x93c3d142f1903e 0xbd623487ea849f 0xbf660f8bf30e29 0x2df20c0c181090d) (w 0xc2e07b8301818a 0x83c11343118566 0x92411580a0863b 0x6c010870e8143)))))) (q (q (q (q (q (w 0x119c51185408457 0xcae23486348643 0xc5c18a82710361 0x446088870e865b) (w 0x193c30788330a39 0x146c45f432f8caa 0xcbe19784930a3e 0x4440c681830dc1)) (q (w 0x1ecc0c1871c8223 0xcb61a5832c831b 0xcc63d9850b0f69 0x1b62199c1a10235) (w 0xf8412443358a16 0xce60eb8246866f 0x9521adc50f0739 0xa44551435d8d16))) (q (q (w 0x58e0d181628523 0xc0a0d1c08f0151 0x18342fe83651092 0xdbe253852c86c7) (w 0xca085c10b0b01 0x201c1c6403396fe 0x2e605c8776871b 0x1a621cbcb8d0a55)) (q (w 0x116a0bfc17f02ea 0x20b431f83af8276 0x1b4c0bc87168763 0x60c3da415f82be) (w 0x60c3d541798fea 0x5e438f43b78e2a 0xef61a6853e82f3 0xf0e38a81750de5)))) (q (q (q (w 0x1bb436581710e1d 0xf260bd86be82e3 0xf2e61b80df1055 0x306a1dbc3b70fbd) (w 0x135c5a043cd92d2 0xf260ba83c887a7 0x1eb437a81750e2d 0x228c0b341118222)) (q (w 0xe061c08a2c82eb 0x1b8211dc23b0ca9 0x5c41e486c1030a 0xf260968a5e82e3) (w 0x27b21edc1e514ed 0xf760a0813f0362 0x2bca011c0230019 0x172a1f2c3650636))) (q (q (w 0x62434d43eb958e 0x60c39141898dc2 0x60c38543ed8ff2 0x5fc0c443ef8efe) (w 0x2ae055830282ff 0x2f420c4c1ab0e45 0xf5463484cb09f6 0x295426b8a028357)) (q (w 0x261c0e184d705da 0x3044085870a8607 0xfc6454842e8217 0x2baa015c02b03d9) (w 0x9221f9c2ed05ce 0x30821fac24711aa 0x293a1fcc167105a 0xff613c834105ce))))) (q (q (q (q (w 0xff417388c10639 0xc7613c8341167e 0xff616b8b650ad9 0x1c60528071033d) (w 0x29616b8b6518d1 0x2e002800b01ed 0x2ee20880bb1259 0x67e20b80b11259)) (q (w 0x26fa038c0710151 0x2c40b340a98a92 0x162058c0db0206 0x12206dc8330986) (w 0x11242474401876a 0x10263b687aa8807 0x104613880c50631 0x2f8429d88ad0bf1))) (q (q (w 0x105e0e684c08827 0x1eb220fc1e30981 0xb541594025804a 0xa9c087842e884f) (w 0x244a087c5ed114e 0x1fca21fc3e30492 0x4ac02044458a16 0xa4c2c3444784ca)) (q (w 0x96c52487388897 0x115631f845e889f 0x93600680090499 0x260205cc0b70171) (w 0x26fc05484ab1282 0x340048b288153 0x2cec2a58009801e 0xdbc293856909f6)))) (q (q (q (w 0xdbc27d8008801b 0x26295800d09ae 0x1e003803f15dd 0x17241398b1313bd) (w 0x5c4092807902d6 0xc5412583ad0216 0x11f400381ed01ca 0x13541b78a4908c2)) (q (w 0xd7c0e3800d09ae 0x15b416b82930516 0x3002003c0090a96 0x135c0f68007072e) (w 0x242a5856d05ae 0xfd4600436f801a 0x152c2b682d7001a 0x240e38007042e))) (q (q (w 0x1e054836f000a 0x124460d8207087d 0xfa41b2860d0ca2 0xe72004c31b07ee) (w 0x1a9c4a8813500fe 0x2bf43d586ed0f5a 0x27041f480090e1e 0x118423e83e307f6)) (q (w 0xae43ad829d0b06 0x15244b7856d1352 0x261fb8c471282 0x1fcc006c50b0fe9) (w 0x1e5c34286f48153 0xfe43ca41358f5a 0x2400342078376 0x1b4c47c83ca800f)))))))) (q (q (q (q (q (q (q (w 0x27ca004c7ad0efe 0xcec1b6436f8886 0xeb619f8a1a872f 0xf2e43e808d18b1) (w 0xfde1b88783176d 0x61e36781870f9d 0x374378837305b6 0x25a206ec16f00aa)) (q (w 0x61c37843f982de 0xdc41b9833f05d6 0x37427983f90e72 0x18643e740dd82de) (w 0x1bc206ec0dd0f52 0x64c3d4818b150a 0x3743e7812f0d56 0x4be233848e81bb))) (q (q (w 0x1852030c34700c1 0x61e3ee84671756 0x2bca0c5c2931735 0x1ce20c9c20f067a) (w 0x2bd21fcc33b067a 0xac123443f83d2 0x5a4389402b8492 0x117e2a5850082d3)) (q (w 0x5a606e812502d1 0x92c29683e10979 0x1ce4231c4cf03b6 0x11de3ad8afa88df) (w 0x11e624d83df0a59 0xa74124830d0131 0x2bca04cc52507c6 0xf9c1a2829d848a)))) (q (q (q (w 0x13e427d83bb08de 0x12e426680990a56 0x1f4c43f81db08f2 0x15463a87d911fa) (w 0x114a04cc9df0aae 0x26fc17483a9083a 0x113c39c854b0ad6 0x2d34265843f0972)) (q (w 0x2643ed898713be 0x26663a87d900aa 0xcda174c1c707ad 0x12e42378981041e) (w 0x132c17487db0996 0x1f6404c80550fb6 0x314c1eb42e998ea 0x17841e5430d8a52))) (q (q (w 0x20d41f2406180c2 0x130c3d488b10aba 0x2bcc558830d07f2 0x31d43ec805501ba) (w 0xf8425c43378aae 0x22c441b897e8753 0xeee2ab80dd0f52 0xc5415c83eb02d1)) (q (w 0x1e41dd83f906da 0x5d20b4c7dd00aa 0xdb415c82e50216 0x1c4c09683bb07f2) (w 0x5a412581cf0f9a 0x1dec06e80610de2 0x9bc26181b70fba 0x31d43ec851110fa))))) (q (q (q (q (w 0x1ce41eb821300aa 0x83c63a87d9036e 0xba45d5833700aa 0x1560e689df0132) (w 0x1866348a370911 0x2c1a02ac055053d 0x271418640999672 0xba6172836c82d3)) (q (w 0xc361a3834315d5 0x2b8c49c855915a1 0x229c32285f101de 0xcde20286410cde) (w 0x26221ddc8570f55 0x2aec24943cb8cf2 0xa1c49743e5887a 0x40c0fb8015043a))) (q (q (w 0x5ac08283690162 0xa1e0f183d083ef 0x50609f81410c91 0x19221f3c2871189) (w 0xa1c1f3827118ca 0xb5416f808287cf 0xf9c45983d087d7 0x7de0fb836487cf)) (q (w 0xe3c3ec84430919 0xf4412584bf00f2 0x8143db872102f6 0xf9c156808305b2) (w 0xfae40f83eb0db6 0xf9c1568ba907a1 0x20a1f5c3eb0386 0xfae1f582d705c2)))) (q (q (q (w 0x83c1f382ad048d 0x27b418c42ad87d6 0x91a1f5c3e70822 0xfae1f383eb055e) (w 0x9140148ac50561 0x92c1f38213055a 0x21d2014c28707d6 0xf0c3d542ad880a)) (q (w 0x10b403587148787 0xb043c743e7927e 0x4b437e43eb8f46 0x1e541e183ba87f3) (w 0x6e00d87ac8777 0x2e3a1e1cc410791 0xb4c1cb43c9976e 0x83c19e895c872f))) (q (q (w 0x228449c441d919a 0x299a237c42d089f 0x324242447f818a 0x4741da89648903) (w 0x209411241198232 0xaac33e81b2844b 0x1c5c0bd801a8557 0x300200dc22b0da6)) (q (w 0xc415784170556 0x10243d4422b8366 0x8ac4628c008557 0xabc0e68adb055e) (w 0x7660ec87f6876b 0x17721dac3b5121d 0x8ae1158213055e 0x3da157c4710e2d)))))) (q (q (q (q (q (w 0x8ac1da44098002 0xed647e890e8457 0x18615a806103d5 0x132c25f83df1301) (w 0x9ac03082a917fe 0x161ce80050456 0x18617084d717e9 0x9ac1da88fd000a)) (q (w 0x1840a882b4800b 0x8ac135867705c2 0x24241718b7a80c3 0x7ae0c8891282a3) (w 0x105e20e83b5873a 0xd0446081b50ced 0x6a20dac41704d6 0x276c3e741a98322))) (q (q (w 0x1fe43ef891511f2 0x6d40c886d30e2e 0x1216000839d067e 0x121419c8b95176d) (w 0x9dc0fd44858612 0x2f0c0ab8bc50ffe 0xce413186770eae 0xe720abc26b0052)) (q (w 0xc2424281570352 0x6d420b836d0636 0x14cc24b880282af 0x1ffc2af86790d2a) (w 0x1b5425384bb0892 0x2f0c60d8ba51782 0xaa416d82d90cee 0x9ac13181570572)))) (q (q (q (w 0x1820abc1b5082e 0x55c2ab82dd15a6 0x3f2030c417036a 0x3f20abc39703ae) (w 0x155c5698157035a 0x80c5fa41a985ba 0x2d5446681a90386 0x23d20d4c2dd00c2)) (q (w 0x233c10587410322 0x55c0d48341035b 0x2b4c46682b313a6 0x1842ab82dd16aa) (w 0xacc46681ac8353 0x16b20d6c06113a6 0x3f40ef839d0322 0x23340ab81ad0676))) (q (q (w 0xf420abc0610562 0x303446681c504ba 0x1da45f584ab0952 0x1840ab87f10322) (w 0x141c40340618352 0x2e4c43787ff172a 0x72425387f10322 0xf220abc061094a)) (q (w 0x7ac0c8c2d9083a 0x6441ce806102ae 0xdb2030c06102ae 0x55e2c285510eb6) (w 0x6460eb82d91085 0xd3c0c883b315d5 0x55e0ab835306aa 0xd4c1a782cb15d5))))) (q (q (q (q (w 0x55c1b681a98952 0x254c57582d300c2 0x55c03081a90952 0x312c27d83d08353) (w 0x1faa0abc1570352 0x2e920d4c7230cfe 0x6b61638b610ea6 0x1f6c5ae89730351)) (q (w 0x6b40b781970dba 0x1843d187eb08ce 0x28920d4c1571046 0xca423382390a5e) (w 0xb6c08086dc835b 0x3642e282b30296 0x4c452d83b10c8a 0x40420287da8203))) (q (q (w 0x119c391818904c6 0x1e8c38088230652 0x6b411d410180c2 0x208c194810115ce) (w 0x1843d187010262 0x4040bb87228203 0x55c3f581a90e02 0x49c0b78a048203)) (q (w 0x2d8416382ba8313 0x2f0c0418bc502de 0x624163875304be 0x6261ce816f16c2) (w 0x2f0c0418bc50531 0x2d84163875304be 0x25dc39c41a9873a 0x19542e88af90276)))) (q (q (q (w 0x6b636a8449091e 0x2e54403886f0531 0x6b416d80fd094e 0x1cbc3ab8bc308ce) (w 0x103c1dc41ad8596 0x8c4285839f077e 0x1f54513897b0762 0x98c1598beb01b2)) (q (w 0x1cdc378804b015e 0x21f438987d10f7a 0x307c5768c1f05a6 0x98453f87dc8097) (w 0x21340a28c1f0096 0xb4c0ab810111ce 0x174433f87248097 0x6543ee848f0caa))) (q (q (w 0xc9415940af8dbe 0xb4c41680d9028b 0x6d624786550ba2 0x12c0808b5b0e26) (w 0x19542d080ec838b 0x193445c864b0c7a 0xd341b640ed891e 0x10ec0da80ed03d7)) (q (w 0xb4c02580af038a 0x55c0808189035a 0x2452025c061073a 0x6b4169804b03d6) (w 0xe740ab81010312 0x7443c9404b80c2 0x18c40d688e70d92 0x1e94233848f0c96))))))) (q (q (q (q (q (q (w 0x55c08081890096 0x1e4a057c061073a 0x2bc3758a01080a 0x119c247864b0c7a) (w 0x55c0c4804b0f4a 0x12c3868061073a 0x184025824f00c2 0x40421d87928097)) (q (w 0x16d406740af80c2 0x150c2a284070372 0x17e41b780370206 0xae435286c91846) (w 0x6a40cc8051032e 0x1cb43cc8219028e 0x20cc31886550b7a 0x123c32587930c9e))) (q (q (w 0xde0c487a508ce 0x1e4c01b82590dd5 0x2bc247864b0c7a 0x62402587a508ce) (w 0x1841ce81570202 0xf4201bc0610e1a 0x9240f1822d172e 0x25ca057c1c90496)) (q (w 0x23a416d885d16b6 0xa1c123822906da 0x312c59e40ed80f2 0x277a0d4c3e30a56) (w 0xfa421d852b1896 0x171c3258491091e 0x3b403c81a910ba 0x2762076c0af0202)))) (q (q (q (w 0xffc0ca88330c96 0x65c2e585c70572 0x24540a4819900a2 0x55c03080ed08ce) (w 0x2be05780790202 0x2bc3a98b1701d9 0x55c0c4804b006e 0xf8c0784037873a)) (q (w 0x78c12587e70a0a 0x8cc01b82731896 0xf8c29582228097 0x2da44a8822f038e) (w 0x8a412381e305ba 0x12e02580af9462 0x1c543e688450da1 0x9241168b9681db))) (q (q (w 0x12c61f40f18496 0x3c60e480f08293 0x3c40abc3e30a55 0x2a2057c0af0292) (w 0x12e02580af1896 0x97c295810d1761 0x12c1198b2f13aa 0xa345f580a8815f)) (q (w 0x12c0c88c1b05a6 0x64460d82d306da 0xb4c0a240f18096 0x101423383b0828b) (w 0x62621d8ae68293 0x171c3258ae70de5 0x1fb421d87150376 0xdc0b787950f9a))))) (q (q (q (q (w 0x3c411980610202 0x3645c5836d069a 0x2ed2080c2d3028a 0x1dc59780af0a4a) (w 0x114c0ce800b070e 0x275426a810d0802 0x12c080818b165e 0xd3433e81450386)) (q (w 0xb4c1b682970b46 0xb4c1b982d30b32 0xb740a880fc80ef 0x13a057c0770096) (w 0x8cc03080370596 0xde03b80f10096 0xed401b8191015d 0x83c1f9836c806f))) (q (q (w 0x18611582b48097 0x1de208822908fd 0x162057c1c71619 0x18415840599066) (w 0x3c6254823680c3 0x1bb438781730d4d 0x261c003410182fe 0x5165ca8224821b)) (q (w 0x2ea04cc1c70131 0x70405040bb86f2 0x5460e381aa8143 0x10aa0b9c9b500a9) (w 0x10ec30a417f9292 0x6464a5870a8317 0x9ec10e81f10069 0x65609886f4806b)))) (q (q (q (w 0x4861a088c10241 0x1b42083c1e9020d 0x124421e81f908ce 0x9d436941a98926) (w 0xa4433b41ab824e 0x6d60cb8752835b 0x1ee20dcca5d0b05 0x64439141bb87da)) (q (w 0x7161f587748323 0x1d4a0e8c3e91301 0xb0452141e982de 0x1b7c1e5882083d7) (w 0x1e14077871c83e3 0x8661738b888417 0x87612d803700a9 0x165c066821f029d))) (q (q (w 0x3361bf861d0b66 0x53e1a0834b02e1 0x53c0b8c3710035 0x20940d1414f82de) (w 0x34423f8a970236 0x444045834b0e36 0x48c0b7814f0086 0x1c82021c1c1029e)) (q (w 0x76c0b4871d0a0e 0x10c047824b16ea 0x6c19f81268087 0x5bc0b8408b8e2e) (w 0xcf457c408b8116 0x4443c183710676 0x10a068c16f0116 0xf6c59e40438386)))))) (q (q (q (q (q (w 0x2f7408c411b87ba 0x1a3c0ae807304de 0x34c08d8159062a 0x1784045871b02de) (w 0x2bdc02180d100b6 0x10e068804300b6 0x1b5a039c4050dc9 0x14143cf408b866a)) (q (w 0x120418940d18f42 0x307c37540d3862e 0x4665f98795025a 0x101408dc9e102cd) (w 0x56616f8288829f 0x57636882bf0f55 0x16c20b8c1df00c1 0xe406783910c22))) (q (q (w 0x40c082841504fa 0x27c42e580bd0b72 0x41201cc44302d6 0xe42e580190b72) (w 0x110c06f89bd02d6 0xa5422540198586 0x2161d280848073 0x10aa05ec2e71635)) (q (w 0x68e318874314de 0x77e149822f1835 0x87e3bf80410e2d 0x67a111c02b0001) (w 0x25545ff42258746 0x8ae633839d039a 0x10a2116c8a50359 0x8145e342378876)))) (q (q (q (w 0x8ee25382b5056e 0x1fac36e8bcb0e45 0x10c40b242598fb6 0x12ec10283aa84b7) (w 0x6bc5e18ada84bf 0x35e06b87f284eb 0x704107843f0055 0x246c0cb80d284ef)) (q (w 0x233419e824904ee 0xdc1eb820f09e6 0x2edc1748aea84ef 0x34c124427b972a) (w 0xfdc0cb820f067a 0x12443fa40d3972a 0x14ac22e83e909c6 0x15f413684ed025a))) (q (q (w 0x171c46c88b90c96 0x9f62b989150b92 0x28cc13e8abd04d9 0x2dd41b680790636) (w 0x34c13d81b7040a 0x2e541fb816f032e 0x59a069c57304ee 0xa9213ec1250216)) (q (w 0x794361872b01be 0x100c32b4287839e 0x24c09f80270d86 0x17b432582870496) (w 0x4fc13e85cb0b8e 0xa1e288861e84fb 0x4fc14382b904f9 0x9f6102891b04ba))))) (q (q (q (q (w 0x9f4233851111a1 0x272c18985e1027e 0xc9448d825d0466 0x81401b80d305ee) (w 0x15cc13b833f06da 0x14ec0c5805484fb 0x9f40ce418b88ce 0xaa069c16f01a6)) (q (w 0x2dfc2658bb70096 0x9dc5ca803701a6 0x814575404b8ae6 0x2e541b9896909e6) (w 0x297c56b85ca81a7 0x1dfc36987f911f2 0x15213ec7170dea 0x1c0439183c3080a))) (q (q (w 0x9f40c586dd0f16 0x130c5ca803707e6 0x12c0cd83ad02de 0x15cc13b80d30572) (w 0x246c26583f48317 0x66c01b818b041e 0x15cc13b80d30096 0x2edc0478b748317)) (q (w 0x34c025818b06da 0x12e5ca857304ee 0x142c12381e31029 0xaf4446811e8317) (w 0x9a60e08268823f 0x31aa13bc28b1165 0x65c3c1427d8996 0xa260f18a50850f)))) (q (q (q (w 0xa2e4c084cb0751 0x78c4378bdb0475 0x107c1f0852a851b 0x7342cc81e304be) (w 0x21c212fc0370eba 0x97c149c5570a0a 0x7343da84ad0536 0x1d740f18b8d006e)) (q (w 0xa6c149425f806e 0xdc0e687b5095a 0x78c12f824a8527 0x2df212fc0370eba) (w 0xc24187823b164a 0x21bc0f1825f041e 0x8ee01b875d039a 0x2bfc0df85a30601))) (q (q (w 0x17aa12fc0370426 0xdc10b81bd01e6 0xc41be825f00c6 0x107c11d88b317d6) (w 0xdc3ae81e3039a 0x1d740f182470526 0x4c43764031806e 0x8ee134852c80c7)) (q (w 0x97e36d85050db1 0x11fa134c1e300c1 0x8436942938686 0x1441de86d48043) (w 0x1245da42958146 0x7fc314852c8093 0x2ec40244299840a 0xe04100819d007e))))))))) (q (q (q (q (q (q (q (q (w 0x484347803902aa 0xdb445d83710532 0x84c23b85730682 0xdc18e8be30aa6) (w 0x2ba01cc34106da 0xdc01c803f841e 0xe408a890e8073 0x261c1a085008093)) (q (w 0x3941e78ac082ab 0xdc0aa854b149e 0x55602480390682 0x1e12100c039104d) (w 0xe41ad42138a1e 0x81404c81208533 0xaa61a08c2b06da 0xe415482990d69))) (q (q (w 0x1232100c2010092 0x1c7440a807f0032 0x2540ce81470a1e 0x8f41ce816f0402) (w 0xdc02a815516ba 0xe41ce8c130072 0xe4109839c8033 0x39200cc019006e)) (q (w 0x11841f48a63035a 0x121c24784930f12 0x25c40b585c70c96 0x2304351818f0e16) (w 0x6402480390682 0xdc363805516ae 0xaa4505407f82aa 0xdc01c804900fe)))) (q (q (q (w 0xdc08580370efe 0x10b41c78b1c80ff 0x98c15185ef0c6e 0xae40ff820501ca) (w 0xdb204ac34106da 0x42c04a81210132 0xe41a0805516ba 0x6401b81550092)) (q (w 0x110c3f5401980fe 0x10b421784050da2 0x1b4c0718ba680ff 0x1240918018812b) (w 0xdc0e680328033 0x126255809c8067 0x35204cc8a302d5 0x1faa04ec37101a6))) (q (q (w 0x206c282881f0096 0x1fe2069c0191046 0x332072c70102ee 0xd941e2828303ea) (w 0x5340a5845d06ce 0x170446c86070f72 0x10cc2e485c701a6 0xec4da843d0872)) (q (w 0x24ec40a88b30f16 0x4943a888090f92 0x39406480c5015a 0x2ad418d87db0e46) (w 0x4fc38087f908d2 0x5ac39140ad8fd6 0x98c18c40c980f2 0x17b412381cf054e))))) (q (q (q (q (w 0x32432b85cb015a 0x1e2c12480910126 0x2440c5881a8123 0x91c0ed8bd28123) (w 0x24407787da8193 0x1e2c1a3872301ca 0xc641288271174a 0x24606480ad156a)) (q (w 0x254463180930379 0x3241288317174a 0x24604889ed0122 0x914285887f1029) (w 0x24e048881b039a 0x2e82056c0210d95 0x28c14a817d16e6 0x5bc093815f03d2))) (q (q (w 0xf601e8af88147 0xd9a064c08f0001 0x129c25d40cd8436 0xdb2069c6771786) (w 0x1fe2072c987020e 0x704490410785ea 0x85c14883148243 0x13e45c24123838e)) (q (w 0x51e0e585890b0e 0x16520a5c1d50fbd 0x536234843b12da 0x1e220aac1610fcd) (w 0x5dc38f41618a0a 0xab44bb418b8dfa 0xfe01f8660831f 0x1dfa0cec0190f19)))) (q (q (q (w 0x5de374870b02ee 0x239c3a987830cc1 0x5bc1f78777035b 0x5bc0d641bd82ee) (w 0x5f4385417782ee 0x6b60de86c70efe 0x72e29485630219 0x2bea0eac0e90201)) (q (w 0x7520fac1c70692 0x13ec44b821506b2 0x13ec0ea41ff82de 0x7560ff8359130e) (w 0x2240808a930905 0x13ec2c485850a92 0x4060ea81ff130e 0xaa083c1070e01))) (q (q (w 0x4320eac1c1041e 0x3ec0e5852b14ca 0x1eaa07dc4fb0392 0x13ec1ea406380c6) (w 0x118424887968393 0x19442ae85390b06 0xd94305860d1066 0x130c3d181c50f1e)) (q (w 0x6543ef41cb8a52 0x17dc32888d70922 0x15a0cac6070c1a 0x1eac37684910262) (w 0x15e0ca8365026a 0x19c16081310fd5 0x19542d088d700c6 0xa6c02b85cf0922)))))) (q (q (q (q (q (w 0x27c1f481cb08c2 0x7240fa82150636 0x40408a80fb0112 0x1f7a02bc29b09f6) (w 0x17ec3f587ab00b2 0x15417e88d70a8e 0x72c02b81b90a72 0x27c29483e90986)) (q (w 0x72410a81f50636 0x40427d829b01f6 0x15f202bc1150112 0x6343f9405989ea) (w 0x28e44a088e480c7 0x205436b810d089a 0x27e3ff82c1057e 0x5b2031c36100c5))) (q (q (w 0xd5c37d40fb89f2 0x6e43f2832b035e 0x51421888430b0e 0x29d42a4856b09ae) (w 0x1ffc07d87d501c2 0x1c3f981018e3a 0x18c1b082cd102a 0x27e04f87850572)) (q (w 0x159c61384fb0a51 0x1b5c08082e105ae 0x1ffc07d87f31472 0x4c61f287e48203) (w 0x111c37d8357136d 0x309c524879d0e3a 0x38c09883e91676 0x27c080878500ae)))) (q (q (q (w 0x28e436b87d50fe6 0x18c3ff80fb028a 0x1ecc408810d0136 0x92a031c3d1130e) (w 0x2be204fc0010192 0x49c38b40c98f06 0x49e20d840c8203 0xe2a5834f0005)) (q (w 0x24e2098c53b0dc9 0x4d63bf879701c6 0x1a541b282ff0a6d 0x195432584e70c1e) (w 0x16544ca80b510ce 0xc20a2c43b080a 0x11840bf4025804a 0x17c409a40318c6a))) (q (q (w 0x19442478094826b 0x262c3fc416d8c6e 0x65621e891282ff 0xe145ca85050719) (w 0x6bc0fd838b0712 0x79c28281d8835f 0x201c28288028373 0x22b42b041c9972a)) (q (w 0x4ec22a41cb8856 0x60c3db41f5905a 0x806130882283ff 0x10aa102c82f0f71) (w 0x5746214213916e 0x5763be86ad0f56 0x1dd210ac53b1135 0x2baa10dc77d03ea))))) (q (q (q (q (w 0x80211ec1c9036a 0x9162ae85610a76 0x28e2007c1c9001d 0x72423e42618392) (w 0xa0e0e4867684e3 0x772148c1c915d5 0x7245db41dd8392 0xa660e48bec852b)) (q (w 0x3aa14dc1c91221 0x72411340eb8392 0x3f60e480fc844f 0x8a08bc1c9022d) (w 0x72412640238392 0xaa60e4830c849b 0xfda042c1c90109 0x72413a42ad8392))) (q (q (w 0xac60e4879a84eb 0x7b20e4c1c908a1 0xdc4c38b7f04fa 0xdc41a0809c83db) (w 0x1bd409580f4813b 0xdc3bf82f7047a 0x1e5c15c831b0e2e 0x306c1148247039e)) (q (w 0x25a41b9809d1666 0xfd215acc3f06e2 0x14a411482b507aa 0x27459981df1836) (w 0x30fc1b8896906e6 0x73c04c409d806e 0x9f4124824700f2 0xbbc36980df088a)))) (q (q (q (w 0xdc3bf87f50572 0x261c04e816f0e2e 0x35426584448133 0x1fd44c3809906da) (w 0x1e4132811e8133 0x1fec3cb86f501ab 0x454466819912a2 0x5bc38b80370efe)) (q (w 0x92208fc36d013a 0x167c0b940d581aa 0x35410483050bfa 0x1e5c1a686f50256) (w 0x1fec0db82951836 0x2740b787170efe 0x2a41b6831b006e 0x76c5c640d5823e))) (q (q (w 0xd3c13c8c1b14f2 0xdb4054811f01aa 0x5d409d87de81ab 0x1b4c06f885b039e) (w 0x1e5c5998c1b05d2 0xdac15c816f0e2e 0x1dfc02b809d01aa 0x1f7a01cc039006e)) (q (w 0x12e01c87fb0096 0x73c36980df0429 0x306c42d84c305d2 0xdc38b877f07ae) (w 0xdac15c80990ff2 0xe409087fb013a 0x15201cc04b01aa 0x6d437a877f088e))))))) (q (q (q (q (q (q (w 0x12c3cb80391236 0x26404e816f0e2e 0x30f406a82b9006e 0x89408240398fea) (w 0x322025c3c70206 0x15e0cb81b511ce 0x28cc0c98b7306d9 0x10c43040998e1a)) (q (w 0xb5c0ee80608087 0xdec54c409d838e 0x8cc04d40c986f2 0x130c15c824481ab) (w 0xa5433c816906da 0x3240db875f0d2a 0x3262ab857301aa 0x32606480190f95))) (q (q (w 0x261c26581690065 0x221a064c0c90f92 0x4ec0fa87630916 0x1f043df87bd01de) (w 0xde41bb83750e22 0x27a2064c0c90f22 0x1f2c377866d13de 0x119c23486330f22)) (q (w 0x60c23a81f508c2 0x1f043de80ef0ec6 0x3243d387110f7e 0xde41bd837706ea) (w 0x239c11e40c98f8a 0x30424940d5850e 0x10a4318864b0cf2 0x3061bc83750876)))) (q (q (q (w 0x47e3e1850b0f89 0x14243af40c98192 0xdd411b412b8f8e 0x14143e2416986f2) (w 0x1f12064c0c90f8e 0x122409541738136 0x1f2436682e31592 0x5a406c8431087a)) (q (w 0xdd43de82430852 0x4ae064877906f2 0x2faa0b4c23302e5 0x18cc15c866d0e4e) (w 0x1f243de812b0182 0x21bc28287c70996 0x60c1bc837b039a 0x1f0401b87a70e22))) (q (q (w 0x1de408f81690ebe 0x1eb2060c7c50192 0xaaa064c7fb0032 0x172c45387a9087a) (w 0x316208fc7ab105a 0xb3c0b3412b8686 0x61434241698276 0x2bc4095828282e7)) (q (w 0x5d618a83171622 0x124a06bc0d70fa9 0x80c0304185887a 0x243a0cbc2e11682) (w 0x20a453840298052 0x30430b41998ec2 0x6de060837e836b 0x18720eec0c11179))))) (q (q (q (q (w 0x3042c641df8182 0x2d606080b48407 0x67a10ac0c11695 0x3040fb419f8182) (w 0x516060814483ef 0x872025c0c10095 0x23410e40c185f6 0x9601b8024811b)) (q (w 0x34a080c1ab0201 0x307442d40d3835e 0x260d58008844b 0x26d204ac0950f9d) (w 0x2a6a0d5c0ef07e2 0x79a119c8e901de 0x80c0ee42378a0a 0x8f6151853d04ce))) (q (q (w 0x53a052c1e30149 0x1c0c3f68915025a 0x90e16089fa829f 0x852122c1e31559) (w 0x14c08280b1002a 0x54232819e8163 0x40c24784930746 0x17bc2dd8651020a)) (q (w 0x26f4151899900a6 0x12a0cfc0df02fa 0x123c24980150272 0x1944082816710d2) (w 0x37c0be85bb0b3e 0x11942978994802b 0x16cc10181b70272 0x2cc20c80cf0b62)))) (q (q (q (w 0x41408183a7002e 0x8f200bc27f02fa 0x4e400e84650742 0x59c434848f0926) (w 0x16dc2de85c70caa 0x24c42b082a5002e 0x67c00a86810bde 0x56224817d01be)) (q (w 0x76c05089690521 0x2cf404780ff03ca 0x5bc00d815f155a 0x5f45a4817d01fe) (w 0x239c3c1803c802f 0x56c0af816f0ea6 0x7fc390401d9382 0x1e3c0c1870c807b))) (q (q (w 0x286147811c8097 0xa82059c2771591 0xdb412382b9039e 0x235c183831b0412) (w 0x33e13285ef0bfa 0x37e1ab8271028d 0x40e11082e102e1 0x794154829d02e9)) (q (w 0x44c386410583b6 0x44c17e80f48227 0xd441148247039e 0x25a41b982910572) (w 0x5bc3c1831b055a 0x3d6000803702ee 0x4ec13284670155 0xcfc1aa86c90dbe)))))) (q (q (q (q (q (w 0x1441e640ab8636 0x12e02587968227 0x7ea01ec03d0fed 0x5e41a8834d15ca) (w 0x1b6208ec179096e 0x62c00e811d002e 0x206c5af86fc803b 0x18d408d843b025a)) (q (w 0x3bc00e801901ce 0x101438f80370f0e 0x1bf208ec7d70fce 0x39c23482b9134a) (w 0x99409d83b10082 0x1f9c202811d0f3e 0x1e1c3eb80ef003a 0x6da08ec71f006e))) (q (q (w 0x4242fa832700b2 0xa04142405985a2 0x7cc219843900b2 0x24e41538595091e) (w 0x171c45c85ed0c96 0x16613285c90b96 0x124c1cd801f0175 0x14c077846f15c6)) (q (w 0x194431b804115d2 0x7e13289c70bde 0x1b7c3ee80e1029d 0x2cc08540418e4a) (w 0x139c0f3405381b2 0x1b4420284590a62 0x192c34a863d0d9e 0x2d9a05dc6d30922)))) (q (q (q (w 0x2d72084c6cf0a0a 0x4240ec8431021a 0xd8a084c6d303f2 0xc8c1d8864301b2) (w 0x6ca0a7c13b075e 0x1c434b4005800a 0xda40d4809707d2 0x191431e860f0c96)) (q (w 0x49434f845b00f2 0xae416b86d51602 0x15a42b6896f03fa 0x1b0436886d30d9e) (w 0x1401b86cb015a 0xc4401740718456 0x2c02017c29705ae 0x25e36a802303a6))) (q (q (w 0x2d04170850300c1 0xe0c04b810307a6 0x11b435f802f0aaa 0x7bc00280710a72) (w 0x8ac05686cb029e 0x15cc5ae8431006e 0x101408486d308ce 0x1c636086d10d9e)) (q (w 0xbcc0c9809b16cd 0x15b44b7868f0daa 0x25e3678b5d0862 0x8dc5b7852b03b1) (w 0x14e405d86d507d2 0x7bc09280970962 0x46c09686bf0762 0x1b4c23386cf080a))))) (q (q (q (q (w 0x1b44038810b0212 0xae444240bb8d82 0x135c0b18b790636 0x6e40e08b5d00fa) (w 0x10941c385390d96 0x25c25885550846 0x46c092812d0d7e 0x42c1d881ef0ae6)) (q (w 0x1b3c202810908ce 0x1c436986c10da2 0xcfc300407d8176 0x4b435f80bb00fa) (w 0x2d741d8811b03de 0x101408486d308ce 0x42c36086d10d9e 0x28c056407180e2))) (q (q (w 0x1c63698b5d00e2 0x15b203dc68f00f5 0xb5c04e826b005e 0x9a2017c21d00aa) (w 0x1f610e80551196 0x15404680230659 0x2c840894023843a 0x306a04bc10102be)) (q (w 0x277a04ecb2103d2 0x4cc1a4839d00fa 0x1f602a822b043a 0x50c5d6828913bd) (w 0x1ce4580805517ce 0x2c04046829f043a 0x1ce4115807d000a 0x15410e802f032e)))) (q (q (q (w 0x1c45ae8431087a 0x6540f180a8805f 0x1c45ae843107fa 0x5cc23d40ad8f9e) (w 0x165c32382c91486 0x181c0ef81b5058a 0x20b41d885c70782 0x5a205dc0e103ea)) (q (w 0x171c18f8607019a 0x1eb400d882d0176 0x1c5c07087ef0e7e 0xae433680808177) (w 0x1f3c416821f0b92 0x1dfc13287170276 0x2040b780968103 0x2d7421880bb006e))) (q (q (w 0x1f7c20284370882 0x1f3c038871701c2 0xc2c5644081805e 0x141c1ce80d71196) (w 0x17408687f70a12 0x2ee2188b5d032e 0x49401389150235 0x306c05d80051602)) (q (w 0x65c056822b0036 0x10145ae8431006e 0x1c438b80e10fbe 0xbc04087970f9e) (w 0x174086845e815b 0xe4205dc1c70386 0x11ac0ee8611001a 0x9c08d81ab0026)))))))) (q (q (q (q (q (q (w 0xf0c37a807b024a 0x2d7421880bb0ff6 0x101421b84410fde 0x1c438b80e10fbe) (w 0x1dfc04087970f9e 0x22006c02f015a 0x293c18d8347067a 0x1fda004c7170816)) (q (w 0x4845bc4013846e 0x10c4009810d09ae 0x2b40048c1b16ba 0x3401780810f2e) (w 0x40405e809c801b 0x1e5c006816f0036 0x365ae802f0102 0x4e3478a6b0ad9))) (q (q (w 0x26744ef402f824a 0x2345298023039a 0x8ac11886f1043a 0x8e3e687cf0e26) (w 0x7343eb828d0135 0x61c01180d913be 0xcbc3ec821d0f9a 0x1f3c01b87a9059a)) (q (w 0x98c0a940238fb6 0x5fc380887b13d2 0xcac102812508c2 0x17444bb866d0c6a) (w 0x1c8c31c863301c2 0xdc3fc87eb04b2 0xc2038c00d0046 0x16f40fb4031880a)))) (q (q (q (w 0x4dc03dc60f0ba2 0x2060c2898f0caa 0x1f9c1c7841f0135 0x2194318842d039a) (w 0x1e543f4808107d2 0xc439d87e10e2a 0x20601282cd065e 0x276387811f0f1d)) (q (w 0x274166803104e5 0x7c2040c0370102 0xf94209863107d2 0x2b6166800d0eda) (w 0x2b43ca87590fd9 0x2ee00682cd065e 0xdc0068081013a 0x73412b84c08103))) (q (q (w 0x11844a48429071e 0x1c3c38284ad028a 0x2cf438a8405006e 0x2743ac8724813b) (w 0xdc611870f059a 0x8c038808101c2 0x18e403f4081801a 0x78c20f865b071e)) (q (w 0x9cc0e687e70136 0x3416680310e2a 0x1fc012833080ff 0x1c40068023006e) (w 0x3b4058897680ff 0x8d434185d10b7a 0x1cec38a87ed12ce 0x34166832f015a))))) (q (q (q (q (w 0x1eac02f87ba813b 0x8c01b807f013a 0x20417d8071001a 0x26c52888c280ff) (w 0x8ac17d871f04ae 0x1fc06c80e1015b 0x1fe040800d0046 0x10ac09c807b0c71)) (q (w 0x1014070818f059a 0x1fbc3ef87170f5a 0xdc038807f0e7e 0x67a011c00d0046) (w 0x21ec00c82630172 0x26d441681250f46 0x18d42e8870102fe 0x1c8c07186390076))) (q (q (w 0x20243a8878b04b2 0x8c02a800d0fd6 0xf9c318886480e3 0x9cc49b838f07be) (w 0xc43be87e9039a 0x27203dc32f00aa 0x2dc03d80bb05f6 0x1ee0858055001a)) (q (w 0x4ec233819d0ee9 0x1c2c3be818f0c6a 0x42c02a82c30172 0x86c396801480ff) (w 0x72c22b813b093e 0x101431a832b031e 0x6141e3801e8103 0x24e42f7865102da)))) (q (q (q (w 0x1cec3f0877d0f2a 0x113c3b6401f8102 0x7c38587150e1a 0x1ebc1958014803f) (w 0x1c3c3d587310eee 0x1d5440680148103 0x5619584130f1a 0x11cc4da80b114e1)) (q (w 0x1a0c30a85d10b7a 0x1df43f689670a76 0x1ca00ac0150e76 0x5438587151266) (w 0x7c17d80810032 0x34085807b00fe 0x56038802300aa 0x16dc2e881f70191))) (q (q (w 0x68c31c87970c0e 0x254098813b0272 0x63c039810b0586 0x1c5c3fc877f080a) (w 0x5439f87ef0fbe 0x560118055001a 0x104c31c80c90269 0x6b416187df174e)) (q (w 0x6c0bd80e1006e 0x37400b87170ff2 0x24fa00ac00d002a 0x101429d80b513ee) (w 0x192c34a863108ce 0x90c2154017825e 0x7e41985ed114e 0xf645f585a90459)))))) (q (q (q (q (q (w 0x142c04d86db0dae 0x2dc35f84610a0a 0xc411886350572 0x1b6436786dd001a) (w 0x1b4401086d30d82 0xbe45644023802a 0x1b6c36b846300a6 0x42c282850b0136)) (q (w 0x1b2c36c802301b2 0x1932011c015039a 0x14e233812f047e 0x1b3c00686d1080a) (w 0x5436e853b0db2 0x8c36f86d30042 0xdb2010c0150d96 0x24dc35f82b90156))) (q (q (w 0x1b4436984790076 0x26c36d86d710fe 0x1b3c00685050a16 0x73436386d90dba) (w 0xdc00a810b0d82 0x8d437840158042 0x2c04159808d0572 0x3411587cf000a)) (q (w 0x1f7410e8055002a 0x1e5402f87a4800b 0x2cc1298bea8043 0x1e840e883e48047) (w 0x1f9c0b287970f2a 0x17e1ce809b0a12 0x38400a800d0b32 0x5946034071843a)))) (q (q (q (w 0x34038807384e6 0x1fa2038c21d01c2 0x124c41889810a3e 0x1e41f1876d174e) (w 0x196c12586390caa 0xae400a800d03c6 0x3402f807b804a 0x1cc10e80e1002a)) (q (w 0x874070800d00e2 0x25dc09c81f680bf 0x183c2e885bd057e 0x1dd43c7872d0f32) (w 0x3843b681650c72 0x167c30381f680e3 0x17bc3a181370b76 0xafc13289391332))) (q (q (w 0x1f843d5877d0f2a 0x17c07080710e76 0x1a3202fc00d043a 0xa64204800b018a) (w 0x8ac16b826b0046 0x3dc14d400b802a 0x2c081800f801e 0x3da005c0150456)) (q (w 0x1f4002402380ee 0x1ec2cc4005802a 0x132c1ef8a1280e3 0x142401480739302) (w 0x140708071073a 0x8ac012800b0046 0xcac054400b802a 0x3dc149826d04e6))))) (q (q (q (q (w 0x3416b826b0566 0x3f2012c0150456 0x3a014c06103ae 0x8ac012802905c2) (w 0x18d2007c01513be 0x3c6004025809a 0x3e00589df01c2 0x1b9a002c0050f51)) (q (w 0x3004107827300ca 0x2c0078023000a 0x1602f800d0456 0x114c210826f0195) (w 0x4c50e81b1024e 0x552005c01504a2 0x284c45384cb0eda 0x22ac4bb838f0b96))) (q (q (w 0x7341c9800b024a 0x304402a8015001a 0x17c288800501f2 0x93403c86e6801f) (w 0x3c0e68b4d009e 0x1402a8015001a 0x540e180be801f 0x8e002839d0252)) (q (w 0x202c0ae855b0dcd 0xe74094802304ea 0x15400a800d001e 0x952007c0051822) (w 0x18d423084671492 0x5400682730152 0x14608805500be 0xfa459d824c8047)))) (w 0xf4437383e500f2 0x3401182730152 0x146088055002a 0x3e0078c01001e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,9335174003719469965464),(2,7084373966601308069913),(3,1139547611097399488),(4,6899902037667211313248),(5,4056944965317830119047180223430790),(6,1245273),(7,7084324427005406994457),(8,9335174000970690896024),(9,1121515067021893786),(10,2031768),(11,2535600813986079163033855222628384),(12,16980123835),(13,12886147105),(14,7114334241),(15,127243907022870158676254742),(16,623977998429508453705292447766),(18,5111736703369479700160454970310678),(19,842259452384034912),(21,1035927981598785704),(22,127008761045127),(23,1121515067021893659),(24,42039289778447880263483007921274748950),(25,9298280541963484143790),(26,2515266397298923009770605854867484),(27,1581239),(28,12953444448),(29,29319808829440772280672285),(30,131954281152545),(31,76471457992662962645827638),(32,1134992878205894688),(33,842269341948059678),(34,1121528812863299737),(36,134702188298408),(37,105565598990369),(40,106114483200145),(41,309520072618154023942231834656),(42,1491030),(43,106113409425438),(44,26217079552327044783246324607328581343403036573718),(45,851283145185796126),(46,1139514622124294240),(47,7084387477400190181401),(48,1121499123901980838),(49,139104932905062),(51,9150404801458388541468),(52,14564114486),(53,100061598179351),(55,1139547609419407541),(57,16712081639),(58,1544764912113598486),(65,1080962878159519856),(66,6899906538517992513686),(67,96218677125259),(68,139104395567261),(69,15436283928),(72,1116995523670524024),(73,1116995523670302840),(75,9187347831406570766369),(76,1121502421831860254),(79,11141324945),(80,65288783476259050132545686),(81,1121502420288675873),(82,9187564043223428407471),(84,1884256),(86,102816619347998),(87,1139513522277163178),(96,704571),(103,15791282218034685992986),(104,16107651130),(105,1040430481982980264),(106,106114617417881),(109,127248039242166956353658935),(110,704545),(111,1139543210299138205),(114,1121528813870129336),(115,138545579434077),(116,16175169681),(117,842272097908883612),(120,130304208887976),(122,869298642199781409),(124,12215058583),(125,16980517069),(130,8523238031402607026330),(131,136349911810141),(133,12215058455),(134,139104932995288),(135,1042415336882693115867868577814),(136,12886179873),(138,139104395731117),(139,7121285484550198460570),(140,102265050619931),(141,27808651527870649867649046),(142,106113140605025),(145,76472675504793974727721098),(148,1966127),(149,842272646657949843),(158,136905372786833),(160,8855279414832968810608),(163,9335137989766931775669),(164,309514329630169990502728065046),(165,136345482371159),(166,36573585121568231732281373),(167,3711990470286728560539865455001631),(168,1121528813870055597),(170,1966170),(171,16175169679),(172,837770147750289561),(176,131953610022966),(178,27506309415035391927640086),(180,27505276271257128777539606),(182,129662902378246936759558176),(186,465521978510487084133728239750),(188,12885770273),(192,12987016787981636984849),(196,106390084357094681826557981),(198,1035933474257379361),(200,1116998272918429726),(201,106115422871725),(204,299607786041985620508739362830),(210,10470162465),(211,16643981425),(215,98967590600871),(216,94018043199622),(221,136352327729185),(222,100065826226209),(223,99515601338502),(226,9150449853955188408377),(228,1085494518353658056),(230,227),(234,1035930730847658157),(240,12618689905101525147670),(245,96718677800160054364004384),(246,9187564022331902058630),(253,98967590600810),(256,138555109113945),(259,10552375365456609140758),(261,1035927976699158551),(262,1135044010798751913),(264,1117025214578606248),(265,240186967199498103152007438358),(267,102266125508746),(268,139104932602037),(270,1523798),(273,1035927981263224985),(274,102266326843527),(275,98967590625448),(278,1139531664017686696),(280,3579078226246335963158),(281,131953609859095),(284,29319808829438023770046493),(285,1085481871889260713),(287,126035128903319905672847442),(290,127005875363985),(294,810744151738220686),(295,136351924822074),(296,102816485294234),(298,16913318012),(299,12282290206),(301,65587583413360653188194326),(302,9298276038363789492392),(303,16107372568),(304,136903761952921),(313,1884250),(314,9187564043223227007144),(317,72844901917263208792785049),(325,1121528813870399631),(328,98967791960232),(330,869298644482121896),(341,1540336631583080470),(343,16912195614),(344,1049437680969285774),(372,106115490029721),(376,136355548889177),(382,10469466139),(385,136905372475561),(400,37783211944481459865616416),(405,29319808829440770737152022),(408,15436611648),(409,534848131166699065170480726152),(411,104878779373510317423648799),(430,623991297499008465311711592480),(431,1139547609419391129),(457,136904701657289),(460,70424393500967193698295846),(462,1425454),(475,12885639201),(477,11806781000567619272760),(488,1966310),(491,138554640236716),(494,842269348123074694),(499,1540331134025130054),(508,702619822093230107),(510,1121515066753458342),(531,824258249557745814),(538,710652844971044110869247524896),(543,9187564043223696793773),(561,1085494518957334697),(566,37783211917454912755327005),(568,138544975421470),(572,136355616710823),(603,12953550881),(611,1116992771535577142),(652,309514329630169990504271577119),(714,12987052816778924843040),(744,3547423),(752,846779546028187787),(760,3547447),(775,3547457),(792,3383639),(794,29319845736440270485192726),(801,3514715),(804,1080944184179867760),(816,819754099772031030),(821,1139513522210095258),(822,3416435),(883,27506309415020548453507086),(917,819735405792378934),(919,837768498281513018),(950,1540281106246066198),(961,106114214789273),(1052,26599578134303431016497166),(1064,1080949679992873053),(1066,86441553801713007995387935),(1069,102266326843558),(1087,127008761045158),(1107,3449175),(1114,136351656386614),(1121,6457108103609828458526),(1127,103366643826827),(1135,9298280537558256320614),(1139,106115020071065),(1140,1966110),(1141,126450683011155),(1148,85768349671451),(1150,12550791307),(1159,1966254),(1162,16912711773),(1177,138555109056542),(1179,571996609764109550677930729494),(1180,1396148323836420118),(1191,1085495065290580110),(1192,103915594293390),(1201,132506655146185),(1204,12953493664),(1211,10551929440923711389721),(1216,136905372786896),(1219,139104932995265),(1221,1135043453593067613),(1226,29319845736440270149648410),(1233,869297544769020057),(1242,10551929453568162258970),(1248,12886081569),(1269,12618009843415447429145),(1278,1288114707726852118),(1287,3615971714397513334806),(1294,842273197621723275),(1315,1139547610493149365),(1319,846779546498138282),(1325,12765583798204147130397),(1336,10551929453568162258958),(1350,16107405340),(1354,12214657078),(1357,16107618358),(1380,1040432681274695830),(1389,1121528813870399654),(1394,106114214731921),(1400,842269349062525062),(1402,103366643802285),(1404,98967590600734),(1408,102816283992218),(1411,102816753819818),(1415,1139547061341700269),(1416,842269349196808334),(1418,6715317457704702402614),(1428,126453636219014),(1438,1884190),(1444,1425438),(1446,1121523315976298665),(1457,1558295504688332826),(1461,837770698043064486),(1490,1116991675178483832),(1513,16644882552),(1521,846779546699481258),(1532,846779546028318867),(1535,1884207),(1539,15436562490),(1544,100065758928919),(1549,98967590600800),(1555,1035926881885814886),(1565,1121523315305357481),(1574,8744693534779314937998),(1581,74962256293718159898493070),(1587,12282355847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2067731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10403c843502d5 0xc6c1a38951122a 0x5410780af149e 0x4a2011c1c71822) (w 0x704179801502a2 0x8c1ce8bff038e 0x71c0e0800905e6 0x16002805f001e)) (q (w 0x92c1f1898111d1 0x2600a8b4903c6 0x24e415180350549 0x183c2f8836506d2) (w 0x18d4195863908ce 0x1c2c08582bf13d6 0x1c5438b84050012 0x1c4c38c87050e1e))) (q (q (w 0x1459e8005001a 0xb9c00840058036 0x594103872f06aa 0x18e42e88019002a) (w 0xdc02a800d0eda 0x2410c8af88013 0x2600a80370216 0x14c422984950725)) (q (w 0x134c2b585390a92 0x19b40048c3b05da 0x34202876d0c66 0xdc0858055002a) (w 0x5417380028013 0x1440c086a48007 0x59410387970f42 0x18c432586390ba2)))) (q (q (q (w 0x23a401b80550eda 0xdc085800d0012 0x55400c8015130e 0x1dd2004c015130e) (w 0x1e5a007c0690026 0xe5400540118042 0x90426884c1073a 0xa9c2b58495039e)) (q (w 0xc541318049141e 0x54173800f0676 0x1db431c85f101f2 0xdc02a810b001a) (w 0x2c06981168017 0x5944bb81250022 0x54004820d0dce 0x343b686390ba2))) (q (q (w 0x1401b80550216 0x1c5c23886348017 0x2c44019890e801f 0x2c03c8011024a) (w 0x3c373816512ee 0x343b686390ba2 0xdc0858055002a 0x552004c0050012)) (q (w 0x2600a800900e6 0x2e3f980250fc9 0xbf4034816d019d 0xa5c48a80110ada) (w 0x341b6834d0676 0xc00a82e700aa 0x143c1ce80370216 0x154006810b0016))))) (q (q (q (q (w 0x240028003006e 0x9cc0b2800e8007 0xac148820f180e 0xc0c005850f073a) (w 0x15400a800d130e 0xc1e880370216 0x25a001c009000a 0x5bc00280150146)) (q (w 0x1cc00a40038006 0xc045800304be 0x16588824c8007 0x253c1eb40098026) (w 0xf5a005c4cb021a 0x36265810d087e 0x40f181cd10fd 0xc4008400f8006))) (q (q (w 0x1e3c0e2877501de 0x1543ca824f0f46 0x4fc083811a8023 0x4b408d4015824a) (w 0x4ac33587011316 0x2bc45d2826f002a 0x3bc2028091041e 0x445a814b0876)) (q (w 0x5d200ac0550006 0x19c03c85d113fa 0xc411888390c72 0x6e02a84050eda) (w 0x49409f8b151329 0x282010c26f0cd6 0x233c2f08b070342 0x843958af1010e)))) (q (q (q (w 0x541a2801b01b2 0x734016801108c6 0x1ddc3c580030002 0x1543be840500d2) (w 0x131c029401b801e 0x1e3400d803e8043 0x1df43c384050042 0x44231801500aa)) (q (w 0xc00081cd005a 0x7c0f0401b801e 0x48c128401f914e 0x123c0928461143a) (w 0xd142e5864f02ce 0x229c00f82aa8047 0x94409581b0803f 0x123c0118915004b))) (q (q (w 0x59c0928a1d0c9e 0xa600180010b96 0x49403c8005800a 0x7c2e5816714e2) (w 0x118c00a801b01de 0x40e6802d00aa 0x6e00780110006 0xae178843b034d)) (q (w 0x4940ed8b11035d 0xa403c816718b6 0xac00f88390b96 0x55454d8233080a) (w 0x73401680110036 0xc000800f00aa 0x215408785ca8023 0x3bc00dc265080a)))))) (q (q (q (q (q (w 0xc606088b50296 0x8437480df0f19 0x1df43c384050472 0xeec06f87ec8067) (w 0x1eac30582c103d6 0x3bc0b2801f0fd6 0x7e06082fb0066 0x8437480890f19)) (q (w 0x1e1c33084050472 0x21fa010c0c10efa 0x1eac160893708f2 0x8407781650fd6) (w 0x118c0188963003e 0x3040018001039a 0x55200fc011001e 0x7c015823302ca))) (q (q (w 0x4600880c1001e 0x51c47c84610235 0x7e3ef805d01be 0x1bd40138a1d0049) (w 0x7c3fd853b08da 0x1f7c20280030002 0x7e3e7877f01de 0x92418d80790331)) (q (w 0x7c60d820f15ea 0x1dfc3e780030002 0x1e5c0188164803f 0x1fdc2318963003e) (w 0x7343fa802d0a0a 0x1eb4007877f01de 0x443e787f90fbe 0x342007c0030002)))) (q (q (q (w 0x2941fe815504b6 0x1845b580d9043a 0xc17181e31592 0x1a40068a9a8023) (w 0xa2c005401f8eea 0x494073811a8017 0x86001801306be 0x39c1a383f90235)) (q (w 0x7ec10780af149e 0x8602a84050042 0x4940a088510235 0x31c0618332804b) (w 0x2fe45808047068e 0x243248083011e 0x14140128a1d0026 0xe4c00580d10042))) (q (q (w 0x3bc0e68b4d005a 0x4402a8405003e 0x260018001001e 0xfa44c0800501a1) (w 0x192c0b38493024a 0x18c445380790ba2 0x10c43b688390c72 0x2d3401684050012)) (q (w 0x15400f80ef039a 0xc000800f0022 0xe3c45383e6800b 0x9d425c84310052) (w 0x55421f84cb001a 0x2d3401680050f2a 0x15400f80ef039a 0xc000800f0022))))) (q (q (q (q (w 0x2622681c8800b 0x1fd428287f7001a 0x7341c980050f2e 0x1600780030002) (w 0x2a6c119801b02a9 0xf9a006c1cd00aa 0xe3c077826500ea 0x12e40e7843100d2)) (q (w 0x342658adb0016 0x4402a81cd000a 0x160018001001e 0x78c05680f31185) (w 0x193a007c70d0006 0xe3c2ca84b901b6 0x4aa008c14d08d2 0x178457c81bf027e))) (q (q (w 0x44370805b15ea 0x1c4c386800f0e16 0x23a4231802d0e2a 0xe64385400f839a) (w 0x73c12b84b90322 0x23a4007887f08f2 0x4391843b039a 0x1c4c38b870f0006)) (q (w 0x24005400f800a 0x3c0e688e90726 0x160018001000a 0x412004c5fb060d) (w 0xc000809f07ba 0x43c27580088017 0x4ec19b826516c6 0x1014077800b0096)))) (q (q (q (w 0x91401683b7037a 0x40dd8179039a 0x270408880dd0006 0x4f401e4009800a) (w 0x270400481790a0a 0x1b410b4009800a 0x23c12480a7189a 0x10c47483fb01d2)) (q (w 0x4444e080090e1e 0xc000800502de 0xc841918730800b 0x2621d853b002e) (w 0x10ec10085190e45 0x564001400b916a 0x461168426801f 0x119c213822d102d))) (q (q (w 0x5944ca80d908c2 0x6e09d8c270006 0x237c00fc467029d 0x10ec40a856f00de) (w 0x309c16a801b0862 0x1ecc3f288eb0f3a 0x6e10e80030e3a 0x95423080d90021)) (q (w 0x10ec004899502ca 0x4ec20281fb0006 0x954073814e8013 0x8e437e401184e6) (w 0x1c26a843101be 0x2440d8011148e 0x301c13981fb080a 0x6c2858331167a))))))) (q (q (q (q (q (w 0x3c10e8513000a 0x2c3a004c0030002 0x1e7400f881700c6 0x1c743d987e511d6) (w 0x3e004821d000a 0x2c3c00380fb04c1 0xcc459e84050022 0x3c2858c0704e6)) (q (w 0x87400280030012 0x55a004c0050152 0x83c57a8249045e 0x3cc47e8b28801f) (w 0xc0008c67010a 0x240018001001e 0x3bc54a4009800a 0x2f4a007cb3d0416))) (q (q (w 0x10c421d8255000e 0x2cf400781650292 0x1402a8c0704e6 0x4600280a90012) (w 0x119c613802f0235 0x1c01082550a16 0x10c421d8bd3008a 0x44001800103aa)) (q (w 0x10140078b3d0152 0x2402a800504e6 0x8c158852c800f 0x229c03c83e904aa) (w 0x1db441c821308ce 0x3c20280070c6a 0x2a41988273167a 0x2402a801103aa)))) (q (q (q (w 0xf4400280030002 0x142c00e4007800a 0x2a40038005031a 0x2c1274005800a) (w 0x1e02a8405132a 0x1e543f680591369 0x1cec3f0877d00d6 0xd3c003c915000e)) (q (w 0x3fc17282e901ca 0xe401b805506c2 0x1400180d50232 0x1cc08a80068013) (w 0x3fc08c80090522 0xe401b805506c2 0x118c002800301aa 0x83c5274007839a))) (q (q (w 0x1c14a827b05d2 0x1401b800308c6 0x340684007839a 0x260038005006e) (w 0x2a3400a803b1535 0x2e002803700aa 0x4a006c03702c1 0x46c31a81250862)) (q (w 0x1014005800d01de 0xc08e803700aa 0x6448a8155000a 0x64c002400b800a) (w 0x2e00580ea801b 0x268c19f822717c5 0xdc001800b11ce 0x76c43f400b800a))))) (q (q (q (q (w 0x1c004800d0016 0x1401c81cd005a 0x2607a84b6800f 0x140018039000e) (w 0x972003c0030002 0x88c112885b03da 0x70c0e382e9069e 0x2e0018001006e)) (q (w 0x8a410882ef06d9 0xdc111829101e2 0x5a2008c0030002 0x301c00782730412) (w 0xdb41f1831b0492 0x2c00882eb0476 0x14003803700aa 0x42005c0030002))) (q (q (w 0xc572819b12d2 0x3c0d2800a801f 0x4003800501aa 0x1c1e8400b8006) (w 0x8a4148400b8016 0x1e0c1b889690446 0xc000803702de 0x24c21d835c801f)) (q (w 0xe41eb831b0562 0x70c18182eb06da 0x15406a891504f6 0x340028019006e) (w 0x2c1e880030002 0x1e0028007001e 0xbf452d8643019d 0x15c38686e1080a)))) (q (q (w 0x15438b87150e16 0x40038005006e 0x2438b400b8006 0x260018007000a) (w 0x10ec326823f002d 0x101439189330312 0x1b8404c8725055e 0x1c5c382871500ae)) (q (w 0x4003803700aa 0x2c00c82fb0006 0x9000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h88 h95 h97 h103 h111 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2067731 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4143 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z999 82),Z2065,Z3602⟩,⟨Z314,(R u18 Z1299 18),(R (R Z2376 u109 109) u112 112),Z3863⟩,⟨Z569,(R (R Z1469 u31 31) u61 61),(R Z2802 u117 117),Z3959⟩,⟨Z786,(R u98 Z1735 98),Z3221,Z4042⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u98 Z2158 98),Z3644⟩,⟨(R Z400 u88 88),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z616,Z1503,Z2872,(R Z3977 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1811 34),Z3339,Z4061⟩⟩,⟨⟨Z176,(R u55 Z1148 55),Z2232,Z3737⟩,⟨(R u65 Z437 65),Z1401,(R (R Z2646 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨Z652,Z1530,(R u57 Z2972 57),(R Z4000 u112 112)⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3452,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1202,Z2329,Z3813⟩,⟨Z519,Z1429,(R u55 Z2701 55),(R Z3940 u79 79)⟩,⟨Z722,Z1606,(R (R Z3096 u59 59) u64 64),(R Z4023 u107 107)⟩,⟨Z960,(R u103 Z1991 103),Z3540,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u57 Z2080 57),Z3615⟩,⟨(R u103 Z330 103),(R u18 Z1308 18),Z2446,Z3873⟩,⟨Z595,Z1478,(R u63 (R u55 Z2815 55) 63),(R Z3963 u79 79)⟩,⟨Z791,(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),Z3690⟩,⟨(R Z404 u88 88),Z1369,(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨Z620,Z1510,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z3375,(R Z4068 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2242,Z3756⟩,⟨(R u65 Z449 65),Z1411,Z2670,Z3924⟩,⟨Z681,Z1535,Z3003,(R Z4007 u117 117)⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),Z3462,Z4099⟩⟩,⟨⟨(R u65 Z239 65),Z1256,Z2333,Z3830⟩,⟨Z528,Z1436,(R u55 Z2713 55),Z3944⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z3118 u123 123) u128 128),Z4027⟩,⟨Z964,Z2011,Z3572,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4153 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,(R u34 Z2122 34),Z3620⟩,⟨(R u103 Z342 103),(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨Z603,(R Z1494 u95 95),(R u55 (R Z2829 u39 39) 55),(R Z3967 u79 79)⟩,⟨Z796,(R Z1769 u39 39),Z3321,Z4051⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),Z2223,Z3716⟩,⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),(R u55 Z2606 55),Z3910⟩,⟨Z628,Z1515,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3987⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z3412,Z4072⟩⟩,⟨⟨(R u1 Z200 1),Z1187,(R (R Z2270 u107 107) u112 112),Z3762⟩,⟨Z486,Z1420,Z2681,(R Z3930 u109 109)⟩,⟨Z698,Z1540,(R Z3013 u121 121),Z4013⟩,⟨Z934,(R u34 Z1924 34),Z3467,(R Z4116 u107 107)⟩⟩,⟨⟨Z287,Z1273,Z2343,Z3840⟩,⟨Z532,Z1440,Z2767,(R Z3950 u107 107)⟩,⟨Z778,(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z3123 u128 128),Z4032⟩,⟨(R u18 Z971 18),(R Z2034 u39 39),Z3579,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4158 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u34 Z2137 34),Z3637⟩,⟨Z374,Z1337,Z2511,Z3896⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R u55 Z2863 55),(R Z3973 u79 79)⟩,⟨Z817,Z1799,Z3331,Z4057⟩⟩,⟨⟨Z159,(R u55 Z1136 55),Z2228,Z3724⟩,⟨(R u1 Z423 1),Z1394,(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨Z633,Z1525,Z2965,(R Z3996 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u39 39),Z3434,Z4077⟩⟩,⟨⟨(R u1 Z212 1),Z1196,(R (R Z2297 u47 47) u61 61),Z3767⟩,⟨Z512,Z1425,Z2693,(R Z3935 u117 117)⟩,⟨Z718,Z1546,Z3087,Z4017⟩,⟨Z949,(R u98 Z1944 98),Z3493,(R Z4120 u107 107)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),Z2354,Z3858⟩,⟨(R (R Z561 u79 79) u107 107),Z1446,Z2793,Z3954⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),(R (R Z3199 u61 61) u64 64),Z4036⟩,⟨(R u18 Z983 18),(R u103 Z2044 103),Z3591,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4144 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u57 Z2070 57),Z3603⟩,⟨Z317,(R u18 Z1302 18),(R (R Z2377 u109 109) u112 112),Z3864⟩,⟨Z588,(R (R Z1470 u31 31) u61 61),(R Z2804 u117 117),Z3960⟩,⟨Z787,(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1093 18),(R u98 Z2160 98),Z3651⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z617,Z1504,Z2878,(R Z3979 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1812 34),Z3341,Z4063⟩⟩,⟨⟨Z184,(R Z1150 u31 31),Z2233,Z3739⟩,⟨(R u65 Z440 65),Z1404,Z2647,Z3921⟩,⟨(R (R Z666 u79 79) u109 109),Z1532,Z2977,Z4004⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3456,Z4091⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2330,Z3816⟩,⟨Z522,Z1430,(R u55 Z2703 55),Z3941⟩,⟨Z723,Z1617,Z3111,(R Z4024 u109 109)⟩,⟨Z961,(R u111 (R u103 Z1993 103) 111),Z3543,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z2086,Z3616⟩,⟨Z332,(R u82 Z1316 82),Z2448,Z3874⟩,⟨Z597,Z1479,(R u63 (R u55 Z2817 55) 63),(R Z3964 u79 79)⟩,⟨Z792,(R u98 Z1742 98),(R Z3229 u128 128),Z4048⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1108 82),(R (R Z2193 u47 47) u59 59),Z3691⟩,⟨(R Z405 u88 88),Z1370,(R u98 (R u82 Z2587 82) 98),(R Z3907 u107 107)⟩,⟨Z621,Z1512,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z3385,(R Z4069 u109 109)⟩⟩,⟨⟨Z194,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2247,Z3758⟩,⟨Z455,Z1412,Z2678,Z3925⟩,⟨Z694,Z1536,Z3004,(R Z4008 u117 117)⟩,⟨(R u82 Z914 82),(R u34 Z1918 34),Z3463,Z4101⟩⟩,⟨⟨(R Z270 u2 2),Z1262,Z2337,Z3833⟩,⟨Z529,Z1437,(R u55 Z2716 55),Z3945⟩,⟨(R (R Z749 u31 31) u47 47),Z1644,(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨Z966,Z2026,Z3574,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4154,Z88,Z88⟩,Z1063,(R u34 Z2125 34),Z3632⟩,⟨(R u103 Z345 103),(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z604,(R (R Z1495 u95 95) u125 125),Z2859,(R (R Z3970 u79 79) u107 107)⟩,⟨Z797,(R u103 Z1778 103),Z3325,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),Z1129,Z2224,Z3718⟩,⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),(R u55 Z2607 55),Z3911⟩,⟨Z630,Z1516,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3417,Z4073⟩⟩,⟨⟨(R u1 Z205 1),Z1190,(R (R Z2271 u107 107) u112 112),Z3763⟩,⟨Z497,Z1421,Z2682,(R Z3931 u112 112)⟩,⟨Z700,Z1541,(R Z3015 u121 121),Z4014⟩,⟨Z935,(R u98 Z1938 98),Z3488,(R Z4117 u107 107)⟩⟩,⟨⟨Z288,(R Z1285 u121 121),Z2345,Z3841⟩,⟨Z541,Z1441,Z2768,(R Z3951 u109 109)⟩,⟨Z779,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3177,Z4033⟩,⟨(R u18 Z972 18),(R u103 Z2040 103),Z3582,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4160 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u98 Z2145 98),Z3639⟩,⟨Z377,Z1341,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z3897 u79 79)⟩,⟨Z613,Z1500,(R u55 Z2865 55),(R Z3974 u79 79)⟩,⟨Z820,(R u34 Z1800 34),Z3333,Z4058⟩⟩,⟨⟨(R Z165 u2 2),(R u55 Z1139 55),Z2229,Z3730⟩,⟨(R u1 Z424 1),Z1395,(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨Z634,Z1527,(R u57 Z2966 57),(R Z3997 u109 109)⟩,⟨(R u82 Z901 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3437,Z4078⟩⟩,⟨⟨(R u65 Z225 65),Z1197,(R (R Z2299 u47 47) u61 61),Z3773⟩,⟨Z513,Z1426,Z2696,Z3936⟩,⟨Z719,Z1548,(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨Z950,(R u98 Z1948 98),Z3495,(R Z4122 u107 107)⟩⟩,⟨⟨Z302,(R u18 Z1293 18),Z2355,Z3859⟩,⟨(R (R Z563 u79 79) u107 107),Z1447,Z2794,Z3955⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),(R (R Z3200 u61 61) u64 64),(R Z4039 u107 107)⟩,⟨(R u18 Z984 18),(R u103 Z2047 103),Z3593,(R Z4140 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u57 Z2076 57),Z3613⟩,⟨(R Z323 u39 39),(R u18 Z1303 18),(R (R Z2378 u109 109) u112 112),Z3866⟩,⟨Z590,(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),(R Z3961 u79 79)⟩,⟨Z789,(R u98 Z1737 98),(R (R Z3225 u125 125) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1094 18),(R u98 Z2163 98),Z3661⟩,⟨(R Z402 u88 88),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z618,Z1507,Z2897,(R Z3980 u79 79)⟩,⟨Z830,(R u34 Z1814 34),Z3351,Z4064⟩⟩,⟨⟨Z185,Z1167,Z2235,Z3741⟩,⟨(R u65 Z443 65),Z1406,Z2664,Z3922⟩,⟨(R (R Z670 u79 79) u109 109),Z1533,Z2978,Z4005⟩,⟨(R u82 Z909 82),(R u34 Z1912 34),Z3458,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1248 57),Z2331,Z3820⟩,⟨Z524,Z1432,Z2706,Z3942⟩,⟨Z735,(R (R Z1629 u31 31) u64 64),Z3112,(R Z4025 u112 112)⟩,⟨Z962,(R u111 (R u103 Z2002 103) 111),Z3553,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4151,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3618⟩,⟨(R u103 Z333 103),(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z598,Z1481,(R u63 (R u55 Z2821 55) 63),(R Z3965 u79 79)⟩,⟨Z793,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3317,Z4049⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3697⟩,⟨Z406,Z1375,Z2594,(R Z3908 u109 109)⟩,⟨Z622,Z1513,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z3392,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1181 u95 95) u119 119),Z2265,Z3759⟩,⟨(R Z483 u2 2),Z1413,Z2679,Z3926⟩,⟨Z695,Z1538,Z3007,Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z3464,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z275,Z1264,Z2339,Z3835⟩,⟨Z530,Z1438,Z2753,Z3946⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4029 u117 117)⟩,⟨Z967,Z2029,Z3575,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4156,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1072 u117 117),(R u34 Z2126 34),Z3633⟩,⟨Z353,(R u82 Z1329 82),Z2488,Z3881⟩,⟨Z609,(R (R Z1496 u95 95) u125 125),(R u55 Z2860 55),(R (R Z3971 u79 79) u109 109)⟩,⟨Z814,(R u103 Z1791 103),Z3327,(R Z4055 u109 109)⟩⟩,⟨⟨Z139,(R u55 Z1133 55),Z2226,Z3719⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R u55 Z2613 55),Z3912⟩,⟨Z631,Z1519,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3991⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z3418,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1191,Z2283,Z3764⟩,⟨Z498,Z1423,Z2690,Z3933⟩,⟨Z701,Z1542,(R Z3016 u121 121),Z4015⟩,⟨Z940,(R u98 Z1942 98),Z3489,(R Z4118 u107 107)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1286 u121 121),Z2348,Z3849⟩,⟨Z546,Z1442,Z2773,(R Z3952 u112 112)⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),Z3196,Z4034⟩,⟨(R u18 Z981 18),(R u103 Z2041 103),Z3585,(R (R Z4136 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4161 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R u98 Z2154 98),Z3641⟩,⟨Z378,Z1344,(R u34 (R u18 Z2551 18) 34),Z3898⟩,⟨Z614,Z1501,(R u55 Z2866 55),(R Z3975 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1802 34),Z3335,Z4059⟩⟩,⟨⟨Z172,(R u55 Z1142 55),Z2230,Z3733⟩,⟨(R u1 Z426 1),Z1399,(R Z2643 u119 119),Z3917⟩,⟨Z643,Z1528,(R u57 Z2968 57),(R Z3998 u109 109)⟩,⟨(R u82 Z902 82),Z1905,Z3439,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),Z1199,(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨Z517,Z1427,Z2697,Z3938⟩,⟨Z720,Z1551,(R (R Z3093 u59 59) u64 64),Z4019⟩,⟨Z951,(R u98 Z1950 98),Z3496,(R Z4123 u107 107)⟩⟩,⟨⟨Z305,(R u18 Z1296 18),Z2374,Z3860⟩,⟨(R (R Z564 u79 79) u107 107),Z1452,Z2795,(R Z3956 u117 117)⟩,⟨Z784,(R u34 Z1719 34),(R (R Z3201 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨(R u18 Z985 18),Z2053,Z3595,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),Z2077,Z3614⟩,⟨Z329,(R u18 Z1305 18),(R (R Z2379 u109 109) u112 112),Z3868⟩,⟨Z592,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),(R Z3962 u79 79)⟩,⟨Z790,(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1095 18),Z2174,Z3670⟩,⟨(R Z403 u88 88),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨Z619,Z1509,(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z3357,Z4065⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2240,Z3745⟩,⟨(R u65 Z446 65),Z1407,Z2665,Z3923⟩,⟨Z671,Z1534,Z2991,Z4006⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z3460,Z4095⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1251 57),Z2332,Z3823⟩,⟨Z525,Z1433,(R u55 Z2712 55),Z3943⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z3117,Z4026⟩,⟨Z963,(R (R u103 Z2007 103) u119 119),Z3561,(R (R Z4128 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u34 Z2119 34),Z3619⟩,⟨(R u103 Z336 103),(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3876⟩,⟨Z600,Z1490,(R u63 (R u55 Z2824 55) 63),(R Z3966 u79 79)⟩,⟨Z795,Z1746,Z3318,Z4050⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨(R u1 Z408 1),Z1381,(R u55 Z2595 55),(R Z3909 u112 112)⟩,⟨Z627,Z1514,(R u57 Z2922 57),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3395,Z4071⟩⟩,⟨⟨(R u1 Z199 1),Z1184,Z2269,Z3760⟩,⟨(R Z484 u2 2),Z1414,Z2680,(R Z3929 u107 107)⟩,⟨Z697,Z1539,Z3010,Z4010⟩,⟨Z917,(R u34 Z1923 34),Z3465,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z282,Z1267,Z2341,Z3837⟩,⟨Z531,Z1439,Z2755,Z3947⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4030⟩,⟨Z970,Z2031,Z3578,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4157,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1074 u117 117),(R u34 Z2135 34),Z3635⟩,⟨Z363,(R u82 Z1332 82),(R u57 Z2499 57),Z3895⟩,⟨Z610,(R (R Z1497 u95 95) u125 125),(R u55 Z2862 55),(R (R Z3972 u79 79) u112 112)⟩,⟨Z815,(R (R Z1796 u97 97) u107 107),Z3328,(R Z4056 u112 112)⟩⟩,⟨⟨Z158,Z1135,Z2227,Z3722⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2630,(R Z3913 u117 117)⟩,⟨Z632,Z1520,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3995 u107 107)⟩,⟨(R u18 Z896 18),(R u98 Z1841 98),Z3432,Z4075⟩⟩,⟨⟨(R u1 Z207 1),Z1192,Z2285,Z3765⟩,⟨(R Z510 u66 66),Z1424,Z2691,Z3934⟩,⟨Z713,Z1545,Z3071,Z4016⟩,⟨Z948,(R u98 Z1943 98),Z3491,(R (R Z4119 u107 107) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,Z2349,Z3854⟩,⟨(R (R Z560 u79 79) u107 107),Z1444,Z2776,Z3953⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R (R Z3198 u61 61) u64 64),Z4035⟩,⟨(R u18 Z982 18),(R u103 Z2043 103),Z3589,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),(R u98 Z2157 98),Z3642⟩,⟨Z379,(R Z1362 u31 31),(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z615,Z1502,(R u55 Z2869 55),(R (R Z3976 u79 79) u117 117)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),Z3337,(R Z4060 u117 117)⟩⟩,⟨⟨Z175,(R u55 Z1145 55),Z2231,Z3735⟩,⟨(R u65 Z434 65),Z1400,(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨Z650,Z1529,(R u57 Z2971 57),(R Z3999 u112 112)⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3445,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1200,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨Z518,Z1428,Z2699,Z3939⟩,⟨Z721,Z1552,(R (R Z3094 u59 59) u64 64),Z4020⟩,⟨Z952,(R u111 (R u103 Z1989 103) 111),Z3505,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),Z2375,Z3861⟩,⟨Z565,Z1453,Z2799,Z3957⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),Z3220,(R Z4041 u112 112)⟩,⟨(R u82 Z998 82),Z2056,Z3596,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
