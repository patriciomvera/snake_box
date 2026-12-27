import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2381385 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001462) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 1008921229187940496) (lf 136905574121656)) (node (node (lf 43433863536651) (lf 16913309820) (lf 43433863536651) (lf 43433863536651)) (lf 16443187381) (lf 66526963769369) (lf 3473719)) (node (lf 14429642887) (lf 3825606689) (lf 53332555735073) (lf 3539307)) (node (lf 6509830169) (lf 129206509478091) (lf 129758144512202) (lf 119856968712216))) (node (node (node (lf 9597689991) (lf 15435874362) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 1744981) (lf 3162371)) (node (lf 82209907429036952849055752) (lf 3825655833) (lf 120960977617098) (lf 3195205)) (node (lf 828750302635262088) (lf 1876173) (lf 128658163130530) (lf 3277173)) (node (lf 811043) (lf 6241787981) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 126457662455886) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899384334) (lf 48934106587207) (lf 3457297)) (node (lf 10134659219) (lf 33539064487979) (lf 68725987057693) (lf 3342675)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 1612345848116068390) (lf 3539325)) (node (lf 1368103) (lf 43435743043599) (lf 203417436569682) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 3959857203) (lf 14430027926) (lf 3162411)) (node (lf 954862087250813074) (lf 4094074909) (lf 139103322218653) (lf 3490145)) (node (lf 1319063) (lf 15638012103) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 3825606697) (lf 5436465225) (lf 1135043461982748884) (lf 442414)))) (node (node (node (node (lf 1335431) (lf 1876022) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 6107619411) (lf 1711436585663037532)) (node (node (lf 113809185431691) (lf 136355146301546) (lf 113809185431691) (lf 113809185431691)) (lf 9002857885867424759956) (lf 51133398278219) (lf 3440955)) (node (lf 48932092911641) (lf 175925618933792) (lf 12986944728738600452128) (lf 3342701)) (node (lf 15100813469) (lf 129207314800843) (lf 1062978719843958954) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 7852466261) (lf 3293443)) (node (lf 114908697059465) (lf 66524279136281) (lf 120410617757850) (lf 3342661)) (node (lf 50031738707987) (lf 47834058006599) (lf 893029) (lf 3375481)) (node (lf 1859747) (lf 14832738507) (lf 1135037413527748780) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 52232641470487) (lf 3424537)) (node (lf 14161207443) (lf 1414163272303001642) (lf 123709890977997) (lf 3424599)) (node (lf 103914386186389) (lf 127007486173319) (lf 127558852821158) (lf 3441023)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 2007157) (lf 15033720928))) (node (node (node (lf 1155085) (lf 15369764960) (lf 1155085) (lf 1155085)) (lf 3959840787) (lf 48934106603545) (lf 3326251)) (node (lf 30238247673863) (lf 8389107741) (lf 8265136760400524181660) (lf 3309923)) (node (lf 1269903) (lf 1044949476249747592) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 89464347826477860678582280) (lf 5436448785) (lf 66528306077785) (lf 14362001454)))) (node (node (node (node (lf 89070240874630) (lf 16912449590) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 102157552558725185994768402) (lf 139104664527069)) (node (lf 13892706443) (lf 1396146674501828646) (lf 50033349713947) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 680003) (lf 123709823778976) (lf 3457393)) (node (lf 88521223381137) (lf 981897982156300426) (lf 7315742797) (lf 10469269532))) (node (node (node (lf 1122313) (lf 1876035) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 16443416787) (lf 3449251)) (node (lf 7674638256168252833928) (lf 8120639513) (lf 68725987057755) (lf 3342663)) (node (lf 10537361547) (lf 56630151012359) (lf 1941733) (lf 3473785)) (node (lf 1482915) (lf 15906513101) (lf 7047094321) (lf 1335342))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 401453) (lf 12617996333166656897046) (lf 3195173)) (node (lf 29139004497941) (lf 1548349) (lf 121510733455517) (lf 3391835)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 127008761233574) (lf 83572547584016)) (node (lf 88858040197222780681601030) (lf 113813078204559) (lf 8389566549) (lf 15435874339))) (node (node (node (lf 112709673787531) (lf 138553498501216) (lf 112709673787531) (lf 112709673787531)) (lf 4094074931) (lf 66526426882121) (lf 3440943)) (node (lf 47832446984199) (lf 139100905906333) (lf 6510338127) (lf 3457383)) (node (lf 18143888220177) (lf 58829979623499) (lf 59930565173291) (lf 10200834072)) (node (lf 12416589993) (lf 123709085573325) (lf 1693419988130267224) (lf 1876014)))) (node (node (node (node (lf 4764852231) (lf 14630469690) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 120410953375891) (lf 139104597278908)) (node (lf 44531361898509) (lf 1515577) (lf 12765561280206010400794) (lf 3473729)) (node (lf 6789122479188201341064) (lf 1679561) (lf 1859683) (lf 3391859)) (node (lf 1335331) (lf 1679437) (lf 8389500973) (lf 10469457948))) (node (node (node (lf 84122371432583) (lf 117661569302606) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349415) (lf 16443416725) (lf 3162383)) (node (lf 5570224147) (lf 101716906541208) (lf 68725718605853) (lf 3457359)) (node (lf 14698111123) (lf 98531217821732469624815622) (lf 57731273482279) (lf 3375485)) (node (lf 1482925) (lf 8707854109071898132620) (lf 202317119488048) (lf 1335354))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 11879678096) (lf 118211661586583) (lf 3326245)) (node (lf 117108525670547) (lf 8389107771) (lf 139103322218709) (lf 3318163)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 7047274537) (lf 9664118800)) (node (lf 1384489) (lf 114363102445710) (lf 68727597867061) (lf 16643981347))) (node (node (node (lf 918828891648401546) (lf 15705350250) (lf 918828891648401546) (lf 918828891648401546)) (lf 93091568025198314593337364) (lf 53332287332377) (lf 3391797)) (node (lf 10268893319) (lf 138551150084252) (lf 12913153249393756520526) (lf 3359083)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 1630362445917274154) (lf 10201022488)) (node (lf 15637881001) (lf 123709085573265) (lf 16712106216) (lf 16912449582))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 1728595) (lf 2072701)) (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 12685058197) (lf 66526426767385) (lf 3522871)) (node (lf 963853893275631750) (lf 175925887434800) (lf 53332287299617) (lf 3178861)) (node (lf 6509830161) (lf 113813212455051) (lf 129758144512170) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 15704342586) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 6241820755) (lf 3187075)) (node (lf 79724190736521) (lf 8120639543) (lf 990912328639266970) (lf 3227973)) (node (lf 1269787) (lf 1876181) (lf 1876069) (lf 3309941)) (node (lf 1368227) (lf 7315529805) (lf 130307900154029) (lf 10469810204))) (node (node (node (lf 900812294115631238) (lf 128656685744206) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 48934106587159) (lf 3490065)) (node (lf 10403094675) (lf 33539064487963) (lf 68725718556701) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 1612345298024710182) (lf 3359103)) (node (lf 30239724216359) (lf 12322848423588720623686) (lf 203417436569650) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 136354072559706) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 118211594469526) (lf 3195179)) (node (lf 954862087519248530) (lf 8389107765) (lf 139103053717661) (lf 3514795)) (node (lf 1319055) (lf 13490512009) (lf 136904835915977) (lf 123154966773776)) (node (lf 7046832169) (lf 6510223439) (lf 1117027413064843444) (lf 475182)))) (node (node (node (node (lf 1204363) (lf 15435874358) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 50033618214931) (lf 1711436585663037500)) (node (node (lf 9731956871) (lf 138554169589866) (lf 9731956871) (lf 9731956871)) (lf 31339772796967) (lf 51133398278171) (lf 3473723)) (node (lf 84626873552489231146975240) (lf 1441184869865881632) (lf 12986944728738332016672) (lf 3285391)) (node (lf 10805780625) (lf 120410416439435) (lf 129207784521898) (lf 128653061865496))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 7852499029) (lf 3326211)) (node (lf 6493974569610265067656) (lf 3825639449) (lf 1810525) (lf 3162439)) (node (lf 50031738707979) (lf 56630151028807) (lf 958565) (lf 3408249)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 7315726417) (lf 136349911810076))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 47834326425623) (lf 3326235)) (node (lf 14161240211) (lf 1414163272303001626) (lf 139103322218715) (lf 3490135)) (node (lf 121506572230805) (lf 127008023044231) (lf 1044962122311188646) (lf 3473791)) (node (lf 56628540203047) (lf 114912858300615) (lf 8389599349) (lf 1876003))) (node (node (node (lf 24740957921293) (lf 126458870415456) (lf 24740957921293) (lf 24740957921293)) (lf 12081062050) (lf 53332287348809) (lf 3391789)) (node (lf 47830433718279) (lf 68723570745373) (lf 9298154428528259072156) (lf 3342691)) (node (lf 1237135) (lf 1663051) (lf 1117020815994978472) (lf 136349106503696)) (node (lf 11879653543) (lf 6510223433) (lf 66528306077753) (lf 14630469678)))) (node (node (node (node (lf 1105927) (lf 548922) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 120410953392339) (lf 139104664395965)) (node (lf 13892706439) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3375425)) (node (lf 84122774184073) (lf 811075) (lf 15101296800) (lf 3482023)) (node (lf 123705863938201) (lf 1053955576194228362) (lf 7315742765) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 15704342595) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 14295916693) (lf 3482023)) (node (lf 1204243) (lf 66524279021593) (lf 53332555816989) (lf 3162443)) (node (lf 14698127515) (lf 56630687883271) (lf 2007269) (lf 3539321)) (node (lf 1417385) (lf 14027432077) (lf 202317388120144) (lf 442403))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 401449) (lf 12617969311018801217558) (lf 3227941)) (node (lf 46731190542357) (lf 4094124085) (lf 139103053766861) (lf 3490139)) (node (lf 8117414157133615939732) (lf 1646665) (lf 1908841) (lf 85771570872336)) (node (lf 88859811084653856798556166) (lf 114363102478534) (lf 8389566517) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 15435874405) (lf 95118293082253) (lf 95118293082253)) (lf 7852171315) (lf 48934106505241) (lf 3457327)) (node (lf 10256777027746147745798) (lf 103915929829532) (lf 6376087639) (lf 3211625)) (node (lf 2214830105) (lf 58829979639883) (lf 58830516477995) (lf 10939990040)) (node (lf 11879653513) (lf 114912858316945) (lf 1693419988130267192) (lf 15435874350)))) (node (node (node (node (lf 2617434119) (lf 15033172026) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 117661972979858) (lf 139104060407996)) (node (lf 44531361882121) (lf 3825655861) (lf 12765570287405265141786) (lf 3522881)) (node (lf 720660063086346376) (lf 1745097) (lf 7181492323) (lf 3424627)) (node (lf 319523) (lf 5436448843) (lf 7315497005) (lf 113260167282716))) (node (node (node (lf 92919001391241) (lf 119860592590926) (lf 92919001391241) (lf 92919001391241)) (lf 25841409253391) (lf 1098999269653364884) (lf 3211535)) (node (lf 3422773267) (lf 136351858458792) (lf 68725987057749) (lf 3490127)) (node (lf 14698111115) (lf 118211393167559) (lf 57731273252903) (lf 3391869)) (node (lf 1876141) (lf 1695823) (lf 7852548179) (lf 13825064995))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 11879645328) (lf 14430126278) (lf 3162407)) (node (lf 99516339658901) (lf 68723570860085) (lf 123709890928797) (lf 3342687)) (node (lf 10805797015) (lf 7047094345) (lf 8121032777) (lf 9664151568)) (node (lf 3288670247) (lf 113813011087502) (lf 112434676557187076642734132) (lf 16644333688))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 12685058227) (lf 66526426865689) (lf 3359031)) (node (lf 14429659287) (lf 4094107697) (lf 1843297) (lf 3391851)) (node (lf 6509830173) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 10201096216)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 136905574121656) (lf 475190))))) (node (node (node (node (node (lf 1138823) (lf 15033172022) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 50033618231379) (lf 68727329366109)) (node (node (lf 9961593089371192508422) (lf 136354877866086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 1253401) (lf 175925887434784) (lf 12986944728738600517712) (lf 3244397)) (node (lf 10805813401) (lf 129207314784459) (lf 1062978719843958954) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 16643981370) (lf 10134610055) (lf 10134610055)) (lf 90673421238059478307651596) (lf 7852433491) (lf 3195139)) (node (lf 114908697059469) (lf 31339772715033) (lf 120960977617050) (lf 3260741)) (node (lf 32437539397643) (lf 125358554317000) (lf 827491) (lf 3342709)) (node (lf 1400995) (lf 7315628109) (lf 139104127393965) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 136353267253326) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 52232775721031) (lf 3211543)) (node (lf 14161191059) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 103914654638235) (lf 127008023109831) (lf 128108608643271) (lf 3383707)) (node (lf 56628003282983) (lf 12322848423588720623630) (lf 203417436438578) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 3959873587) (lf 53332287348821) (lf 3244331)) (node (lf 1237015) (lf 4094009373) (lf 139103053652125) (lf 3539297)) (node (lf 10403111055) (lf 15638077641) (lf 136904835915945) (lf 15369109520)) (node (lf 7046897705) (lf 5436465169) (lf 1135041811574325428) (lf 548910)))) (node (node (node (node (lf 1335435) (lf 15704342582) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 5839151123) (lf 1711436585662906428)) (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 31339772796951) (lf 51133398212635) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 581699) (lf 123709890896033) (lf 3375473)) (node (lf 15100813465) (lf 129206509461643) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 14630469699) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 102762974726248130400632852) (lf 3350935)) (node (lf 7674566190327676371080) (lf 8120639541) (lf 53332555817045) (lf 3211591)) (node (lf 10404224881745549475850) (lf 56630687948871) (lf 1876195) (lf 3424633)) (node (lf 1384611) (lf 13758980237) (lf 7315726385) (lf 138548935098396))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 401455) (lf 52232641372183) (lf 3391773)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 123709890977949) (lf 3178841)) (node (lf 121508719730829) (lf 963883583378350214) (lf 1044962122311188646) (lf 3506559)) (node (lf 56628003266567) (lf 114912858300559) (lf 8121131093) (lf 1335397))) (node (node (node (lf 42333143965709) (lf 128657893703776) (lf 42333143965709) (lf 42333143965709)) (lf 12013813906) (lf 66526963769431) (lf 3359023)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 6510338139) (lf 3359079)) (node (lf 87971266216078) (lf 50033081294923) (lf 1925227) (lf 138548129792016)) (node (lf 12416524455) (lf 5436416017) (lf 66528305946681) (lf 15033172014)))) (node (node (node (node (lf 1543626759) (lf 13825065018) (lf 1543626759) (lf 1543626759)) (lf 94569476931722) (lf 118211795902611) (lf 139104597410012)) (node (lf 927820697673220230) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3408193)) (node (lf 101715094462613) (lf 630857) (lf 15101198496) (lf 3539313)) (node (lf 123705863938193) (lf 1053962173263995018) (lf 59930564993069) (lf 10469359644))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 16443482325) (lf 3547567)) (node (lf 1812127763) (lf 136901614280857) (lf 68725718605909) (lf 3244363)) (node (lf 120407060603027) (lf 98530627489893313900199942) (lf 1892455) (lf 3187075)) (node (lf 1482921) (lf 15906611405) (lf 202317388120112) (lf 1335350))) (node (node (node (lf 9597722763) (lf 136353804124246) (lf 9597722763) (lf 9597722763)) (lf 401425) (lf 12617996333166656798742) (lf 3260709)) (node (lf 86321931657363) (lf 4094124077) (lf 121510733389981) (lf 3244381)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 8121032807) (lf 10939924496)) (node (lf 88859811120682653817520134) (lf 936862535504150670) (lf 7852433461) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 15436914790) (lf 112710479126669) (lf 112710479126669)) (lf 4094107701) (lf 66526426882073) (lf 3506479)) (node (lf 10268893331) (lf 138551150149804) (lf 6376087631) (lf 3309929)) (node (lf 53328528777241) (lf 50033081278475) (lf 1630362445917470794) (lf 10200924184)) (node (lf 15637815465) (lf 123709085573321) (lf 1693419988130136120) (lf 15704342574)))) (node (node (node (node (lf 4764917767) (lf 827450) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 119860996235410) (lf 1139544861982818492)) (node (lf 82209907429036952849072140) (lf 31339772813337) (lf 121510733439179) (lf 3547567)) (node (lf 828750302635278484) (lf 1876169) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 352291) (lf 6241755211) (lf 110016824868412175078228012) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 123159127523406) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417126) (lf 1761367) (lf 3244303)) (node (lf 5570256915) (lf 136351858458776) (lf 68725987057741) (lf 3162451)) (node (lf 981870491076804746) (lf 127007486189767) (lf 1612345848116297798) (lf 3416479)) (node (lf 1876149) (lf 44535523139655) (lf 7852548147) (lf 13825761358))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 118211594469526) (lf 3309863)) (node (lf 117108525703317) (lf 68723570860077) (lf 139103322218701) (lf 3375457)) (node (lf 1319067) (lf 7047159881) (lf 8121032745) (lf 113259361976336)) (node (lf 3825541159) (lf 1712209) (lf 139104933028053) (lf 16912449571))) (node (node (node (lf 25839664226311) (lf 16644874360) (lf 25839664226311) (lf 25839664226311)) (lf 12685090997) (lf 66526963769417) (lf 3408183)) (node (lf 118207768879239) (lf 4094107681) (lf 53332555800657) (lf 3441003)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 130307900334283) (lf 113259898847256)) (node (lf 1400875) (lf 123709085524113) (lf 16712106168) (lf 548918))))) (node (node (node (node (node (lf 1204359) (lf 827446) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 5839167571) (lf 68727329366077)) (node (node (lf 9731956875) (lf 138553901154406) (lf 9731956875) (lf 9731956875)) (lf 16443154581) (lf 1794139) (lf 3391803)) (node (lf 48929945329673) (lf 175925887369248) (lf 12986944728738600517664) (lf 3309933)) (node (lf 10805813393) (lf 120410282221707) (lf 129758144315562) (lf 15369175064))) (node (node (node (lf 11208351879) (lf 16912449594) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 6241853525) (lf 3227907)) (node (lf 97316511015049) (lf 66524279136297) (lf 120960977551514) (lf 3293509)) (node (lf 50031738724379) (lf 1630279) (lf 860261) (lf 3252619)) (node (lf 1466531) (lf 14027432139) (lf 1067481769849749676) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (lf 3288719405) (lf 52232775720983) (lf 3293463)) (node (lf 10403111059) (lf 32439015923739) (lf 123709890978005) (lf 3408215)) (node (lf 86322065875085) (lf 118211393151111) (lf 127558852821190) (lf 3408255)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 203416228479026) (lf 15033172003))) (node (node (node (lf 7453250302387237781643) (lf 15033213024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3691405331) (lf 66526426882133) (lf 3309867)) (node (lf 30238247673875) (lf 8389107757) (lf 9298167940976811344076) (lf 3162467)) (node (lf 1269911) (lf 14027399305) (lf 136904835670185) (lf 126453501706256)) (node (lf 7046766601) (lf 6510223437) (lf 2039929) (lf 13825065006)))) (node (node (node (node (lf 1335443) (lf 16643981366) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 6107586579) (lf 1711436585126035516)) (node (lf 13892722831) (lf 30239992635415) (lf 52232909905947) (lf 3277117)) (node (lf 84628054252200188107210760) (lf 614467) (lf 15101296848) (lf 3408241)) (node (lf 15100813457) (lf 129207314768011) (lf 8389501035) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14832804051) (lf 3416479)) (node (lf 7674638256168252850316) (lf 8120639529) (lf 53332555817037) (lf 3293511)) (node (lf 10537361555) (lf 47834057990151) (lf 1908965) (lf 3449251)) (node (lf 1417379) (lf 14832771277) (lf 7315529777) (lf 376867))) (node (node (node (lf 2885902347) (lf 15369683030) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 12617996333166656897094) (lf 3178789)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 139103053766869) (lf 3359067)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 127558852591782) (lf 3539327)) (node (lf 56628540137479) (lf 114912858267791) (lf 8121131061) (lf 1876131))) (node (node (node (lf 86321394720907) (lf 136354475212896) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 53332287348761) (lf 3408175)) (node (lf 47832446984211) (lf 139100905971869) (lf 6510338135) (lf 3424615)) (node (lf 1318945) (lf 58829174317131) (lf 59930565173323) (lf 85772107743256)) (node (lf 15637749927) (lf 6510223377) (lf 66527500640313) (lf 827438)))) (node (node (node (node (lf 2617368583) (lf 14362001466) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 120410819158163) (lf 139104597409980)) (node (lf 1187857) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3440961)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 123709823778976) (lf 3359091)) (node (lf 123705863905425) (lf 1053962173398212746) (lf 8389501005) (lf 10469425180))) (node (node (node (lf 40133852274697) (lf 16912449603) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 14832803989) (lf 3383707)) (node (lf 3422740499) (lf 136901614182553) (lf 68725718605901) (lf 3342667)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 57731273482311) (lf 3219847)) (node (lf 1876137) (lf 15906480269) (lf 202317387923504) (lf 475171))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (lf 11879678120) (lf 12617996332616565440534) (lf 3309861)) (node (lf 117108257235091) (lf 4094124061) (lf 139103053766813) (lf 3342685)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 7047274569) (lf 9664053264)) (node (lf 92370185240710) (lf 114363102478478) (lf 68727597867093) (lf 15704809578))) (node (node (node (lf 112711552966797) (lf 15704342629) (lf 112711552966797) (lf 112711552966797)) (lf 7852236853) (lf 66526963769429) (lf 3522863)) (node (lf 118207768879251) (lf 138551150149788) (lf 6376054863) (lf 3342697)) (node (lf 2214830097) (lf 58829979607051) (lf 1630362445917470762) (lf 10200989720)) (node (lf 12416524425) (lf 114912858284177) (lf 1693419987324829752) (lf 16643981358)))) (node (node (node (node (lf 4765048839) (lf 1876026) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 119861130453138) (lf 3129438)) (node (lf 82209907429036952849072136) (lf 3825655849) (lf 120410684874907) (lf 3178821)) (node (lf 828750302635278472) (lf 1745101) (lf 126459139874978) (lf 3539315)) (node (lf 417827) (lf 7315497035) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 110512261177481) (lf 15369617486) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417102) (lf 52232775721043) (lf 3293455)) (node (lf 5570453523) (lf 136351858360472) (lf 53332555702301) (lf 3293523)) (node (lf 33537319477275) (lf 113812943986823) (lf 1612345848116297766) (lf 3473789)) (node (lf 1026919682631073954) (lf 52232238784527) (lf 7852417075) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 3691421747) (lf 14430126230) (lf 3457321)) (node (lf 954848893111279762) (lf 68723570860061) (lf 123709890863261) (lf 3408225)) (node (lf 10805764239) (lf 14027399367) (lf 7047028777) (lf 117657408552976)) (node (lf 7046766631) (lf 5436465229) (lf 139104933028021) (lf 16912769148))) (node (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 12416622741) (lf 53332287234073) (lf 3424567)) (node (lf 14429642899) (lf 4094042145) (lf 53332555800609) (lf 3457387)) (node (lf 53328528744465) (lf 120410416455883) (lf 129207851638955) (lf 117657945423896)) (node (lf 32438747504683) (lf 941365585509941392) (lf 16712007864) (lf 13825065014))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a447c5290b39 0xf0a448c255049a 0xf5a449c3e309e2 0x16e244ac3db06be) (w 0x1d1437648979122 0x226e39786709133 0x2276435855510dd 0xf5a44fc7450d25)) (q (w 0x18d434d48a187e6 0x1cb6397872c8d37 0x95418448a38d2e 0x229e3a2866c914b) (w 0x187a454c5550be1 0x1ca2455c6370e86 0x1d1436e48ad8e8a 0x22c63a28742915f))) (q (q (w 0x142c459c61f0dba 0x22de3a28684916b 0x150c45cc6330de1 0x22c645887289177) (w 0x227c33648bd8c3e 0x22b6456867a8cdb 0x15aa45fc3890941 0x941ec48c183de)) (q (w 0x23163a2870c9187 0xfdc19248c78e86 0x7f42c148c987e6 0x233639387049197) (w 0x1a8a467c59d0ca6 0x167618b859d119a 0x8f2321c6e30c85 0x229c38648cd8396)))) (q (q (q (w 0x234e126830891a3 0xf6a46ac74d0c3d 0x3f423048d7864e 0x13b4277884891b3) (w 0x212c279885891b7 0x155444b48db91b6 0x2376103823e912f 0x142c2f7c5ef0b71)) (q (w 0x1a4c36e870d0612 0x2386151829091bf 0x1182471c2d90605 0x231437648e586be) (w 0x8a411586168ddb 0x239e45b8692918b 0x1ce2474c7c10021 0x3ec08d48eb8c6e))) (q (q (w 0x1b8637186e091db 0x1aea35cc7130d71 0x18c433f46bb8dc6 0x1cec39e86948c63) (w 0x1b3a478c30711df 0x23ce36e86cf8e8a 0x4247ac73d0d0d 0x1b3c39c47c58f8a)) (q (w 0x2194279885691ef 0x23ee3ef801091f3 0x423e4c7c90021 0x4bc09887b98f72) (w 0xc5c31686a891fb 0xfd419248ff8cb2 0x145426e84d91203 0xd141e949038a26))))) (q (q (q (q (w 0x24062648900920b 0xc923a4c7490c3d 0x129a483c4dd09b2 0x2122484c4d306fe) (w 0x20ea485c4f509ee 0x19ca486c7c50122 0x1a64120890f8c66 0x244e17986169223)) (q (w 0x6ec0de85310a66 0x1f24048883c922b 0x20e40488010922f 0x1f0648b84ef0f82) (w 0x246627884f71095 0x229c39c47c18f82 0x1fb427787e89237 0x247e1f88324923b))) (q (q (w 0x248640084f31005 0x248e42784f310b9 0x21723e7c7cf0021 0x19ea492c86909da) (w 0x228c2fa49278e8a 0x24ae49386929253 0x14cc30a492d852a 0x1cbc364492f8a62)) (q (w 0x1b163a286c48d93 0x1d2a3dac7b50021 0x187c33989318e26 0x19da499c2410ce7) (w 0xa8c42a46778c6a 0x134c19249359002 0x24e61328296926f 0x2014400846d101d)))) (q (q (q (w 0x24f636286dc9277 0x21ba49fc73d0e75 0x250e40289418546 0x185a4a2c69f062d) (w 0x6fa4a3c5310a66 0x19623efc8810fbe 0x1712316c1ab0c5a 0x129a32cc62f0e32)) (q (w 0x32425249498716 0x253622c83da9297 0x253e3e484ed0f89 0x254640d84ef102d) (w 0x6aa4a9c41908bd 0x99416548cf919e 0x18bc368849492ab 0x2566277850892af))) (q (q (w 0x19fa368c73d0da1 0xe2c250467f9136 0xb6416b87ac9137 0xc1c44f874292b7) (w 0x2576174889f8c3e 0x257e41082d70f4d 0x25863ca82e90ff1 0x424b1c6ed0b71)) (q (w 0x52c07149658f62 0x424b3c0c3086e 0x105422f47bd8f7a 0x1d36371874c92d3) (w 0x25ae29785330bf5 0x1fda4b6c6330e21 0x21624b7c7e908da 0x25c63d088710972)))))) (q (q (q (q (q (w 0x25ce11482330b0d 0x25d629883b10b51 0x25de18d831f0801 0xf6237cc7450df1) (w 0x6d415e49798692 0x92c18442bd857e 0x92c4888308857f 0x25ee397871a9223)) (q (w 0xe9c1ca497d8d12 0x15c02e80aa92ff 0x1d163a2871680af 0x18324c0c34707b1) (w 0x23bc18249838b96 0x217a4c3c60d130b 0x24424c4c8030396 0x1cf433e498b8396))) (q (q (w 0x23ac38b498d8e32 0x1ca42fb48eb8c1a 0x40407f8010931f 0x182449f872a9323) (w 0x239c16549938be6 0x60c4884995860a 0x20f427a88589223 0x266639a8620932f)) (q (w 0x266e0d580030c9e 0x17d2104c2010412 0x23c3ad499d8b9a 0x1cf438c499f902a) (w 0x17d422382929343 0x18dc31787290cfa 0x17d2317c7170e32 0x112421f8293115a)))) (q (q (q (w 0x2222317c62f0b8a 0xba418347178546 0x8fc33683068e33 0x268e12582d9115b) (w 0x188631186210005 0x1c3a311c35f06a1 0xb41ec49a5927e 0x26a62e585c4934f)) (q (w 0x1f224d5c2650591 0x188c1eb49ad8272 0x1a144aa462387b6 0x1a1618386930c6e) (w 0x1a1c4d7c73d0cdd 0x26c613282928d0f 0xc1434986370cf6 0x26ce16883048cf7))) (q (q (w 0x26d615082a30f19 0x1fda473c8e70599 0x1f824dbc825040e 0x13c43ff49b98546) (w 0x13c442249bb900a 0x13c443849bd90de 0x13c441d49bf908e 0x1a324cbc99709da)) (q (w 0xa843bf46358c6a 0x27060e585428d1b 0x147e0d4852d0a3d 0x270e03080630b15) (w 0xf6a4e2c5390521 0x17c2c549c78712 0x172c31749c980ba 0x20f427788388c5f))))) (q (q (q (q (w 0x246446d83891397 0x273e1518308939b 0x1a624e8c5550bed 0x172430a46338c66) (w 0x265616b899493a7 0xc24319c6330e21 0x275613289948e23 0x24da4ebc2650b8d)) (q (w 0x24644e544cf899e 0x24de49582929233 0x16344e949cb860a 0x172430c49d38b82) (w 0x1bfe38986fe93b3 0x19f44edc73d0df5 0x13c43de49dd8af6 0x10c420d49df8f92))) (q (q (w 0x278e2c6861a93c3 0x1cbc37e49e585a2 0x18d416446fd8e36 0x2346468823e8e37) (w 0x1bea2a5c1c10a95 0x13b448646fb935e 0x265c1dd8093122e 0x21ac276885e921b)) (q (w 0x21ac2788840935f 0x26f615189bc93cf 0x1aca35ec7350d79 0xde434f86b38e6a) (w 0x172c4234379862e 0x2406263890093d3 0x25924f5c5130a2a 0xe2425449ed8126)))) (q (q (q (w 0x27c62ee861893df 0x14524f9c58f0c1d 0xcec23049f582c6 0x143c1e5846093ef) (w 0x27dc22f8325085e 0x27ee2c785b693f3 0xf6a377c72f0ddd 0x132425349fd868a)) (q (w 0x280602d83d693ff 0x1282501c4c90649 0xd1c2314a058992 0xe9c1af8324940f) (w 0x8f2504c50f08c2 0x282e14a867f8cfe 0x1792506c42f0649 0x283e2fc85ff0502))) (q (q (w 0xf5a501c4c71405 0x11d42fa4a1182c6 0x96c0d982589427 0xebc506845e84b3) (w 0x171212dc33b094e 0x23ae13282df11d6 0x15d250ac3cb08b5 0x58428949d393a6)) (q (w 0x2866493870c942f 0x17fa50dc5c90bf1 0x287e14c8a1d8aa6 0x17e42fe81f90ad1) (w 0x288e2178a169443 0x1bb62dc86ed0a81 0x247a512c6ff0af1 0x246c307491f87ea))))))) (q (q (q (q (q (q (w 0x246e103858f047e 0x289e3e284f311d1 0x21723b9c7730021 0x183a42ec83f09ea) (w 0x1a7a31bc6370e72 0x1a7e18b80031332 0x34c06780370066 0x26660b8810d021e)) (q (w 0x28a612e82631335 0x15540e589630a7d 0x211427a886292c7 0x117c21785129457) (w 0x6b60d68010945b 0x28be2fc8533141d 0x28c640184f50ffd 0x28ce3be84f50f01))) (q (q (w 0x28d628a83af0a25 0x242c41d84f31071 0x213c27b883e9077 0x23fe47f81aa9217) (w 0x186a51bc4cb0a25 0x13dc4294a3985a2 0x13dc3ae4a3b9086 0x13dc3f44a3d8ebe)) (q (w 0x13cc40c4a3f8fce 0x49c3ce4a41902e 0x19fc14b4a439092 0x2144279885e8cff) (w 0x19fe0e5867e948b 0x291e3f484f30fd5 0x29263bf84f30f01 0x292e3f082a10ee9)))) (q (q (q (w 0x29362c784b90c1d 0x1fb4402824d0cfd 0x210c278886c8cff 0x1f9c27887ec949f) (w 0x294e1f7850a94a3 0x2440b6806307b5 0x134c1c284a694ab 0x29661c483d294af)) (q (w 0x17e252dc4cb0c31 0x7e42fe4a5d8ace 0x24ac18441f98bf2 0x22c42fa492b8526) (w 0x297e2e588b18c3e 0x1d1a530c8b30a0d 0x187c2498a638da2 0x299e27684b114cb))) (q (q (w 0xace01a82b3021d 0x29a61b683750d3d 0x29ae1b2835f0a9d 0xe4a536c2330c29) (w 0x29be25284a100c6 0xc12538c2e90609 0xb1c2e349299252 0x163c2ba42c78af6)) (q (w 0x8c1b1804494e7 0x102c202869e94eb 0xc942098390880b 0x28060318a008817) (w 0x23ce24a88f30a0d 0x1b4c2e086e30e39 0x7de0fb80428e3b 0x1ada53bc8910611))))) (q (q (q (q (w 0xc1bd862b0d22 0x29e62cf85808d6f 0xfac2d94a7b8702 0x1d343654a7d8aae) (w 0x1d1c30f474d8c3e 0x1cec39e874694ff 0x18243a3c61f0e77 0x1aa635483169503)) (q (w 0x162a541c7390c15 0x24c43784a858a32 0x1bc62aa853d0c3e 0x1f8a498c8ef0c1d) (w 0x35c08e4a8785b2 0x1d0c457850481af 0x1b2e37186ca915f 0x1f8c3a182d90c6d))) (q (q (w 0x1cec30746378c3e 0x18d43a7473b8c3e 0x2a2630f82cf0e87 0x1d3c341c69d0d05) (w 0x117a34ec61f0526 0xf4a545c45b005a 0xb2a546c3d70052 0x6343ba4a8f85be)) (q (w 0x2a2c1a7845a9523 0x2a5604787569527 0x2a5e1e98a8d06a1 0x22a254cc3e30b6d) (w 0xec428748bd917a 0x231c30f4a9b876a 0x2a760cb8774918f 0x1d5a54fc5550a79)))) (q (q (q (w 0x7b42ff4aa1832e 0xc5a551c5650a92 0x269430446a38d46 0xbc1a64aa58b66) (w 0x2a9e2a985470a92 0x23062a388c10aa1 0x2642554c9610609 0x60c3ab47b18f62)) (q (w 0x28161c28a049323 0xf9428b81950ead 0x1a9c18b4aab87ba 0xac40b983048d4f) (w 0x1676110859c955b 0x1dd254ac1831529 0x2abe240845f01ee 0x1b4a457c8af0c3d))) (q (q (w 0x1d0c30f46d38dc6 0x1bc637887f28dc7 0x1f8a3a1c8bd0fe5 0x2a4c51f48bd824e) (w 0x160403283909563 0x1b8c1654ab38b06 0xf9455085108dc7 0x18543fc451187ba)) (q (w 0x2ad61ee85b89543 0x298e30f8a630929 0x116a55bc32d1125 0xac44944ab9868a) (w 0x2af64b0860c9577 0x1e5255fc2a10611 0x225a560c495117a 0x75a44bc3dd07f2)))))) (q (q (q (q (q (w 0x14cc2f041d78346 0x178e29985e28bc3 0x14822f2c5330bc9 0x69410a45218352) (w 0x9b60d3826c842b 0x169a0d3c1a704d5 0x14bc2b4426b8a62 0x15ae297856a8ad3)) (q (w 0x27b22d3c5310b51 0x67410745a98122 0xce61868338841f 0xdea1bec30f06f9) (w 0x674108437b861e 0x158629385608423 0x7422edc52b0bb5 0xc4420841d18336))) (q (q (w 0x8360ce820c8823 0x74a0eac19b03a9 0xc3419b41d38336 0xcd61868334866f) (w 0x25a228ec1a10a39 0xc3c35b49ed81ee 0x8260ce82088d6f 0x1012187c30f14d1)) (q (w 0x13b447944058622 0x18a6314800291e7 0xa315c62b0005 0x189c00146258c4a) (w 0x189e32781aa8007 0x6aa327c6510355 0x19540d546518ca6 0x6ae32b81aa8ca7)))) (q (q (q (w 0x8920f4c65f03d1 0x19e413c42258cd6 0x1956350831684f3 0x10b218bc6a5062d) (w 0x1b6c27c442d8d86 0x195e3a7861e89f3 0x193230fc74b0c3d 0x1cf4112464d8e7a)) (q (w 0x9e639e8278844b 0x1922216c73d0859 0x1c4c32046498e5e 0x7a638981e88c83) (w 0x1aaa32fc7350dcd 0x1cd431c466b8e6a 0x196e39a865a8c73 0x198a330c7350cc1))) (q (q (w 0x1cdc31246638e6e 0x193e39b864e8c4b 0xa32ac7370ca9 0x1c9c32840038e4e) (w 0x19e639386a28ca3 0xc5a329c70b0ca5 0x1b6431f43178e16 0x191e36c86468c7f)) (q (w 0x1afa350c6d90d5d 0x1b6431446a38db2 0x1a9636c86a68c53 0x19a2325c6910c95) (w 0x1a4431546698d22 0x68e0d180108c57 0x420d8c1b10021 0x66400841a98352))))) (q (q (q (q (w 0x6960d280108333 0x420d7c1af0021 0x1f4c00846918f9a 0x1aae3c980108d4f) (w 0x42357c7db0021 0x1d5400846bf8fae 0x2600481be8023 0x6fa006c00d037d)) (q (w 0xc4c28e400f801e 0x14b429041bf8a4a 0x11c423386a48a3b 0x148619383d288e3) (w 0x29c2361c127151d 0xac418446d98562 0x1b9e45586928db7 0xa4a385c8c70b6d))) (q (q (w 0x17c1ca47138d06 0x1cbe55c87e68e4f 0x1fd453986ff0c3d 0x1864119826a8e6b) (w 0x291c0ae84a48e6f 0x16da39ec5131572 0xf741fc874b9122 0x1d56173862c8e9f)) (q (w 0x1e4e4488961060d 0x1f3619783290d3d 0x1f4e16c8633060d 0xc1a3ebc96d0b6d) (w 0x2aac3ca47db9262 0x29a628c8aa69263 0x182a547c62b0dd5 0x1b9c1844aa7934a)))) (q (q (q (w 0xc2445185f69587 0x2b1631586c09147 0x34007800912c9 0x2b26072816c958f) (w 0x1cea101c20311fd 0x1c2a39dc7f50b1e 0x224444f470b8b1e 0x2b3654383049597)) (q (w 0x5cc567c1330f29 0x2b361588acd15a3 0x63c0c489611595 0x100c2524ad382de) (w 0x128256bc12315ab 0x22f45314ad9874e 0x2ac44554adb8812 0x1ce439f896d112e))) (q (q (w 0x136c25589610c1a 0x13643fc85cb085e 0x1cfe3f987f1064a 0x2584558c7470c19) (w 0x1cfe39f87f695bb 0x136c56fc4ab15b9 0x13643fc8ae18b96 0x2aa2571c7f1064a)) (q (w 0x17cc0b787330d36 0x1dd43f082a90a2a 0x2b8c523845f01f6 0x172c263842f09b6) (w 0x1fc419284d90ff2 0x1252399c7f30aaa 0x23bc53848f791ee 0x1fdc39f87329553)))))))) (q (q (q (q (q (q (q (w 0x1cfe56f87f88e67 0x13643fc8ae10fed 0x1cba56fc7f1064a 0x1cbe3f58a4709ea) (w 0x131c217873315be 0x2b6a399c7f1064a 0x255a56fc7950956 0x1a7439f8a7f0b7e)) (q (w 0x117c07288bd0fc2 0x1e542558adf0fd2 0x10bc26c85fd0532 0x131c3f584db086a) (w 0x1cfe39987f1064a 0x131c39f872f1441 0x1fc41928435085e 0x1b9c182472f8e66))) (q (q (w 0x49c47b860c8e67 0x1a6c185473f85be 0x1634552430b8e82 0x255e0c783fe91ef) (w 0x160256fc2650fc1 0x255c2874ae18b1a 0x18324abc72f0a26 0x172c25c82e911e2)) (q (w 0x2b9650b845e95c7 0x162c573c22b0b4d 0xd144604ae98b02 0x1a6c36c877495d7) (w 0x18344488741032e 0x172c25c82e915c6 0x39423046d982de 0xc1c4f2874e8e83)))) (q (q (q (w 0x224445586930e1a 0x3b422849e587f2 0x18542c685b295c7 0xf14024849a95db) (w 0x2bc62e485c095df 0x1a9437a4af38a32 0x170453485f095eb 0x1c1e352870694d3)) (q (w 0x2592547ca8f037d 0xba45654af780be 0x2b363738acc9597 0x117c54580c712c9) (w 0x1284252806315f3 0x27945694afb8826 0x144c287895702de 0x2a344b249578e5e))) (q (q (w 0x1cca4f2c49f1402 0x1fe452d82d115a2 0x1cce25282b1159a 0x225c44882b10e21) (w 0x5bc0c6818f0eea 0x13d43f385130a1e 0xd1450b84608e23 0x1f9c52387110fe6)) (q (w 0x28fa388c7eb09ea 0x1cf43f94a5b95f6 0x229434c896d112e 0x1d5c0c687750562) (w 0x5bc3888a5b07f2 0x2a8239ec50f0a26 0x17d43a785cb0b1a 0x1a5c34c872d12da))))) (q (q (q (q (w 0x1d5c1588475114a 0x28fc0c6818f0eea 0x1cf421884130fd2 0x1c44289850f02de) (w 0x1cbc3f8832512ae 0x12e439f47118fee 0x16642cb88fe8e7b 0x4ec09c89648e7f)) (q (w 0xac416c8928912f 0x2aee1748aba94b7 0x1b0a566c4090fd1 0xc141328693116e) (w 0x1e543f187e11496 0x5bc0c4818d150e 0x168413e8ac695a3 0x7e42fe86150c32))) (q (q (w 0x1852569c7f10bba 0x2bf62ee87378e6e 0x5742534aff8ff2 0x2c0e2ee86149603) (w 0xf0c201836b0941 0x235436486bb08ae 0xe245744b058e92 0x2c1e201845e95d3)) (q (w 0xa64584c5c90bf9 0x2c3631985b89617 0x2bec3f54b0f8612 0xc943f38a3f09ea) (w 0x2b443fc4a3f8fe2 0x23c45264ad195a6 0x1fd457f88f185d2 0x6243ca816f15a2)))) (q (q (q (w 0xfe428987eb1122 0x2c341834a4d8a1e 0x99449b88a495a3 0x1f8c3f08a4b01da) (w 0x2bec3f4818d0eea 0xfe43ab851302de 0x1fc4192850f147e 0x1c444ab8a3f149a)) (q (w 0x1cbe3f883250e5e 0x24de2e485cb1541 0x64c44886db0ee9 0xa142f1419382de) (w 0x64e0ca81928db7 0x29a238ec71d0925 0x1d0c3a4897b0e5a 0x185436d861a92af))) (q (q (w 0x2b1a51fc3b10db7 0x24dc4ab4a4b8fe2 0x293605a862a92af 0xdcc2bc849b009e) (w 0xc3c577862a94d3 0x29a40df85c7016e 0x1aa437489570b1a 0x12ac25784ad0d4a)) (q (w 0x14141968329065e 0x1aec370844f08a2 0x1b244bd86d113b6 0xf8c3a48a7f11aa) (w 0x1f9c3d787e50fde 0x29924abc7e90812 0xef42824a6586e6 0x1b44370844f0926)))))) (q (q (q (q (q (w 0x1d2453f88d50d92 0x1fdc4ab87ec94d3 0x2a8600c833892af 0x2b1e1f183c51126) (w 0x1f8c16882190599 0x17242e786190356 0x2bbe25587af0fde 0x6fc57784890b81)) (q (w 0x1ba45638373091a 0x156c32a86a50d5a 0x16cc2db85550aba 0x12b425787e50fde) (w 0x25ec32b863507c6 0x1c3446a86bb0e92 0x26e44584aef9156 0x1fdc577858d126e))) (q (q (w 0x1f9c3f684ab087a 0xf8c457495792ae 0x2c3656f87e295ff 0x1f9c3f6895715fd) (w 0x102453449578ff2 0x255e4ab87ea94d3 0x186c16889b90609 0x2bba588c4ab0fee)) (q (w 0x195c34d8b110b1a 0x1fdc23684ff0fee 0x6431586b095df 0x2b1c207804f1623) (w 0x15e424b8893078a 0x276c368837314ca 0xf8c46a86bb14fe 0x103c0248b109627)))) (q (q (q (w 0x125c44983c5158e 0x117a588c3e30926 0x2c5e2018b1581f6 0x1ba40df8b198b82) (w 0x2c4c588836d0d4a 0x1fbc2d985e90aaa 0x11b423e87af0fca 0x25ec240877508ee)) (q (w 0x1aec53f86d10e92 0xf8c455870d11aa 0x138c27283249627 0x48c03d816c9637) (w 0x100c1938495078e 0x2c7607d8b1508c2 0x1b44240877507c6 0x2c7e46a86bb14fe))) (q (q (w 0x1f9a58ec5031639 0x13945594b1f963e 0x2c8e28c85c69643 0x1fac3f38aef163d) (w 0x299258fc7f712de 0x2c742844b25962e 0x235436886bb0dc2 0x14dc2d94b1d94fe)) (q (w 0x1c342ba8ac71126 0x235445589db0d76 0x2c7c4ab453794fe 0x126a4abc7f90fda) (w 0x1ab455042c7858e 0x13f432a83c50786 0x6043ba4b1f88fa 0x2ca60c08304964f))))) (q (q (q (q (w 0x2cae2c685cb1501 0x15742dc81e10be5 0x17cc2aa81be965b 0x6ac13882750b86) (w 0x165c35286e9165a 0x11dc304860d0b32 0x1cb449f896d08fa 0x29fc30f8aff12f6)) (q (w 0x2cbe1f185cb0e92 0x2cbc598c58f0c11 0x29fc49f84b10b96 0x10242448b1e9667) (w 0x173c15685c11162 0x1a9437481ab037e 0x15542ae855b04a2 0x1aec1f185b30b6e))) (q (q (w 0x25b43a4897b11aa 0x2cd625684af0c3e 0x121c27d83bb12ad 0x1f943d787f71666) (w 0x224446f49578fde 0x12043ca87750322 0x5bc284850b0966 0x2ce6201845a966f)) (q (w 0x1fcc0df83410b82 0x8842dc85550bd2 0x1a9438286e9111e 0xd4c3f287ef0cf2) (w 0x124c1938b389677 0x2cec1b68b3d9126 0x1fdc4b7847707c6 0x25ec36986bb164a)))) (q (q (q (w 0x1f943d78b330e92 0x22ac59b89570fde 0x1dd41f188d50dc2 0x2bfc4b78b130902) (w 0x2c4e3fb861f12da 0x1ebc5998aef0ff1 0x2c4c3fb87ef0fca 0x1b6c2c68b3495df)) (q (w 0x1b8459b89570636 0x12ac1f188ab11aa 0x1fdc59987f91626 0x2c963f787e50f5e) (w 0x173c599c1db0355 0x146c454853f0b72 0x14dc56385930aaa 0x1d2439686ef07c6))) (q (q (w 0x293229bc61f12da 0x1024228849b0092 0x224c1e280190a6e 0x1ab45778b2506e6) (w 0x12b432a86a50d52 0x255c1a98b13095e 0x1b2c36986e1166e 0xf8c46a88ab0d76)) (q (w 0x1fdc3d787e50fde 0x116c064841c8a6f 0x29361a0895788c2 0x2b1e18d8ab30a3e) (w 0x2932577ca870c19 0xac0eb4a4d8636 0x2c960b0845e9627 0x118259ac3410a8d))))))) (q (q (q (q (q (q (w 0x2a841e14b3781f6 0xd2c46c4aa1878a 0x113c24488929677 0xe841ce83c2967f) (w 0x13400a862a9683 0x10345a1c3c70786 0x19e4194844f08aa 0x1b5e26286d50dae)) (q (w 0x5bc03d813302d9 0x4cc2534b4581ca 0x2d260648964968f 0x16642db821f0c15) (w 0x6fc2e1826f0356 0x17c42ad86a50dd2 0x25ec2e58a5f165a 0x29fc49f87490e5a))) (q (q (w 0x17c2137c61f12da 0x9ba5a5c5b30c0a 0x1ebc3f287ef0ada 0x16dc1808a5e969b) (w 0x2d343fa8b4f8b1e 0x2d2c2aa861f12da 0x1d2439684bd0976 0x1b84285861f12da)) (q (w 0x16da5a5c3e311aa 0x2d4e1d28b518602 0x1f943f7817b0dae 0x1b5a5aac3e30f5e) (w 0x1ebc3f287ef02f6 0x2d5e1778a4a8daf 0x11442df82930fc1 0xe743ca83c5168a)))) (q (q (q (w 0x2d5445886d7097e 0x1b2432b86830fd6 0x187c4b686bb0e92 0xf8c46a86e10a16) (w 0x1fdc3f4896f1696 0x1b5426246d78a6e 0x14642a344c58cf2 0xc9c2a986d58b82)) (q (w 0x2d1622787430be2 0x1cb436b84230856 0x25bc3a486c912f6 0x1042211c7f70fd2) (w 0x1b5e2e185c1017e 0x2be25a5c6e9037d 0x2d5625084a5071e 0x129c20c813712c9))) (q (q (w 0x1341be4b598942 0x2b25adc3c70786 0x2d3c1374b5d875a 0x172c1f1850b1152) (w 0x1f943f784bd0976 0x1d2439687f70f5e 0x187c4b688d50dc2 0x5ec5a984c484df)) (q (w 0x1fbc45885f10ab6 0x25b43a4872d0fca 0x2354370850b0c3e 0x15543508aa0969f) (w 0x13141ce82510356 0x16dc2ae855b02f6 0x173c49b858d0b66 0x1ebc3f287ef169e))))) (q (q (q (q (w 0x187c4b686bb0956 0x235437083e30a16 0x1b6c2c68b50969f 0x142c5a78421133a) (w 0x10f425587f707c6 0x1b843a4872d0846 0x1fe430f896d11aa 0x2362137c53704de)) (q (w 0xe3c19289650682 0x2d625a7c7f1070a 0x1fcc58f836b1676 0x11dc21e87e50fde) (w 0x2cee25584810eea 0x23645a8c41912c9 0x2d625a9c38f16aa 0xc9c2308b5301fa))) (q (q (w 0x2cec28d87f516b6 0x1fbc33c86b509fa 0x1dd423e84770fca 0x12f43f584ab0902) (w 0x1aec36b84c10f2a 0x1af43a488d512f6 0x1fbc25e85cb128a 0x11dc23e843d0fca)) (q (w 0x2d6c00083389677 0x2c7c35686b506fa 0x11dc23e86550cf2 0x23645ac400189fa) (w 0x12fc5a08795064e 0x2d5420c8b4f0002 0x10f43f287ef0ada 0x1fcc57d84810eea)))) (q (q (q (w 0x225a000c4ab0fd6 0x129c07d84610696 0x1f943f78b1f06d6 0x1dd423b843d0956) (w 0x1fcc46a86bb0902 0x6ac130820c8673 0x12c10c85c50cc6 0x17a42ae86ad0d42)) (q (w 0xf1455085790806 0xe7453785b30b6e 0x1fd419c8399074a 0xeec3d787ef0002) (w 0x25ec27e847d087a 0x1aec53f89db0e92 0x9bc30f896d11aa 0x1fac25584230fee))) (q (q (w 0xe942ce40018a6e 0x1554106c5b30b72 0x1f943f7856d0673 0xc9c230437d8fee) (w 0xe941ce85748b3b 0x16e42c98b328cc7 0x173c2f4853f0b66 0x1a944a286bd0dae)) (q (w 0xdf43fa851b0cc6 0x25ec4ed896d0002 0x1d2453f861f0dde 0x1ebc3f287ef1676) (w 0x11f429b8423087a 0x1fdc13784fd08ee 0x1e52137caff0003 0x18b437b437d82f6)))))) (q (q (q (q (q (w 0x19e611482148847 0x170c36b80bf1589 0x11c2f481cf0b82 0x25943f0853d0a86) (w 0x2abc22d8a8b064e 0x11dc23687af0fca 0xdbc2ca85748d43 0x18ac31086a90c4e)) (q (w 0x259413381c7008e 0xcc423080fd0fc2 0x173c29e853f064e 0x10642e085c70bd2) (w 0x1f943f786a10806 0x1fac23b847d0f5e 0x1fcc28d84810eea 0x2d541a084ce86df))) (q (q (w 0x2cd22cac7f108b6 0x167c2d983250aa6 0x2cda37bc5810b1a 0x163436d84cf0682) (w 0x14642e085e90b66 0x10642098b4f0dee 0x1dd43f885950806 0x16564b787f70902)) (q (w 0xe3c44987b10b39 0x16cc2c6858106d6 0x16543f9851f0aaa 0x1fbc2b68b2f0ff2) (w 0x1fac4b787af0fca 0x25ec3fb826f0a6e 0x187c4b686bb0e92 0x16561f1800111aa)))) (q (q (q (w 0xdf237bc5cb1661 0x224c267836b16b2 0x1fc4193834b0682 0x14dc3f5896f166e) (w 0x1aec13784810eea 0xf8c46a86e10a12 0x16543fa86f70ff2 0x1fdc0008a7f127e)) (q (w 0x25bc2ca87f506de 0x1bbc3fb826f0a6e 0x29fc4ed874912f6 0x9be1c784a68003) (w 0x3e4099808b02d9 0x60c3ba87950eae 0xdbe0b7818102f6 0x14de2a883610a91))) (q (q (w 0x11822cac34b08c1 0xd0c1924aa18686 0x2b163498308955f 0x3f607e80f712c9) (w 0x2c7e25380cb0835 0xc7c2648385140a 0xff42cb874a940b 0x1dd4288850f169a)) (q (w 0x22a430f896d0e66 0x1c443a4872d0b96 0x101c3fb80010fda 0x1d0c2f885530daa) (w 0x1d24396897b0b96 0x182a36ac7f70fd2 0x11c4316859705ba 0x6fc13086e90dd6))))) (q (q (q (q (w 0xcb422085c10b8a 0x1dd428883c3165a 0x1ebc3f287ef08ea 0xd7c28742dd8b96) (w 0x1aec4b682dd0daa 0x187c4bd872d127e 0xdac3a48a7f11aa 0x15b43fb87e90942)) (q (w 0x144600087ed0e22 0x13343ca82df1561 0x1fb43fb85cb0956 0xb745a246d58002) (w 0x1cb449f86bb12da 0x235430f86c912f6 0x129c1b5874914fe 0x1444201841b0196))) (q (q (w 0x1c4418d85e10daa 0x1fa400087ed140a 0x15b43fb87f90b96 0x14460c4851285bb) (w 0x1cf43ca80010fda 0x1fac20487f90b96 0x183236ac7f70fd2 0x24fc2e284950586)) (q (w 0x1d2453f897b0da2 0x1fac20486d50956 0x1fe42e587e905ba 0xb6430542c38fee) (w 0x24fc3fb85cb0b1e 0x1fe416187f514fe 0x15c416442c38fc6 0x15c616c889e85bb)))) (q (q (q (w 0x1b5625584cd15b9 0x143c25584cd1579 0x1fe42e58a7f127e 0x1cf656587948e67) (w 0x22a63ca89611559 0x1d5c3ca81770f25 0x1e4c4548a9c8f27 0x165c2d941938326)) (q (w 0x64c289479387be 0x43f686570d36 0x1fb436a81938fee 0x1fdc3fc85cb0002) (w 0xc6c1af89568dab 0x137c56387109153 0x18243fa89610b1a 0x29fc49f86f70c1a))) (q (q (w 0x172c36a81930956 0xb0c3fc87f70776 0x14520c9c0010fda 0xc7c36d42c39152) (w 0xb0c3f446d58762 0x132c3ca87eb15b6 0x144c255890709c2 0x43f681930fe2)) (q (w 0x187c4b6874a8327 0x32c1c984a68587 0xe4e537841b0016 0x224418482b11521) (w 0x5bc00087ed031e 0x63fb86570d36 0xf94388c2550b71 0x600081928e97))))))))) (q (q (q (q (q (q (q (q (w 0x47c09080c101c5 0x64e37089588183 0x1ec2608acf02d9 0x1b8407283c70a12) (w 0x187c46a8b050d72 0x78c2b04959865a 0x170430285b30b6e 0x256425281bf0806)) (q (w 0x614099865f0dea 0x1dd43ca89450d4a 0x119423584c1097a 0x1b84285850908de) (w 0x187c46a897b12da 0x1f943f783e30e92 0x15b43f680010bce 0x3e45a449598ff2))) (q (q (w 0xe3c1e2807b02da 0x4cc25284a706d6 0x5ec0c087950eea 0xf8c30f86b902de) (w 0x25663f689591523 0x17f454382990609 0xf8c0c988d4953b 0x160c0fe82c88327)) (q (w 0x1f8c3f0858d04ca 0x29fc47a8a870c6e 0x135426883248c6f 0x2ac628f8636955b) (w 0x2ab455ec563141d 0x1fc40bd879509a2 0x162c1da8ae6958f 0x2adc1b58acb8b02)))) (q (q (q (w 0x1ae456387f30a3e 0x256425581930c3e 0x17ea0c9c7ed0002 0x199410749598b92) (w 0xa6c10c86658ca2 0xc14183804f03c2 0x23d434d82c90596 0x1f841328a7f0cae)) (q (w 0x1ebc3f78a870fc6 0x1652567c7f90ada 0x4042304add8202 0x102c4b2834315cf) (w 0xd845074b05871e 0x11841c2838f0816 0x3ec5aa84a715f6 0x6041b78775112e))) (q (q (w 0x41dd8acf0fe2 0x22ce45985088817 0x1fa420584ab07c6 0x2ac2567c7ed0326) (w 0x102c2558acf158e 0x43fc81930fd2 0x158c50d41938fda 0x295c20183250b8a)) (q (w 0xb5c3ca440b894a 0x102c09181330596 0x29fc4bd88f515a6 0x1f8c3f082650e92) (w 0x2512205c0010fe2 0xcb41ce8b5b0d66 0x109c1f18ab708d6 0x295c20c8b04873b))))) (q (q (q (q (w 0x2b3e3f884a5094e 0x1f8413282d70595 0x9a42e24b058fc6 0x13435a85c90006) (w 0x224c1e38b5b1442 0x118420183270686 0x40454584bf0fc6 0x225c09980130f2a)) (q (w 0x142c1ce87e9159e 0x1ae437083e30a12 0x1d2430f88d512f6 0x1fbc3f8840b0fe6) (w 0x1fac1dd87af0fca 0x1fac54880010ada 0xf8c0bd8508873b 0x1e54205c8d50dc2))) (q (q (w 0x64c1ce84ab09ae 0x15820c9c7eb0fda 0x12ec25e839d95ea 0x142428581e306ba) (w 0x25b437085b30b6e 0x163c25fc61f11aa 0x1fbc29a83e30d6b 0x1fd400085e70fca)) (q (w 0x2b5c2e34a918ff2 0x1f8c3f082650596 0x18142ba4ad7950e 0x129c201836b0b82) (w 0x13043ca8133094a 0x25ec47a8ad695eb 0x1fcc28d874914fe 0x1fd43f58a91165b)))) (q (q (q (w 0x2a460c987ed0ff2 0x16f40e083010521 0x2b5c2a4860b0fc2 0x16cc2db8553150e) (w 0x25ec47a893f12da 0x1d2453f861f0c62 0x1fe43fa8ad78b1e 0x1fe43fa8b2d07c6)) (q (w 0x14743f687eb1522 0xbc0eb4a918326 0x100c1b589d2805f 0x151a4e9c4a5094e) (w 0x170a017c549005e 0x186c2e482d105ba 0x154c2d9858d0c2a 0x2c3455187e3005e))) (q (q (w 0x187c4bd88f512da 0xb76000874914fe 0x48c0998b050f29 0x25ec47a89db13a6) (w 0x1fcc28d874914fe 0x1fd428e83e305ba 0x64c3f68a910fd6 0x12ac543873a85bb)) (q (w 0x1a6c54e4a918ff2 0x2a1c30685c90cae 0xba543ca7f127e 0x2cbe2b18b2d9546) (w 0x2599c34108c1 0xa642fe4b2f965e 0x5ec59dc5c9060a 0x2c343f185c305ae)))))) (q (q (q (q (q (w 0x195c34d874912f6 0x2d161f185089683 0x2cbc3f9851b1681 0x2a4426784d70f2a) (w 0x64c3fa851d05ba 0x1fac3f680010fe2 0xb7614c85fa8327 0x168c548c0610429)) (q (w 0x151a2d1c5810b16 0x158c59a4b2f8ac6 0x12ec2328504966b 0x2d2621a8a0e9683) (w 0x2cee16c8b3b0c19 0x1282579caf30bf1 0x25cc30d4b1f963e 0xadc5254b4d8b42))) (q (q (w 0x154c2fc85ff0bbe 0x11bc2358775041a 0x1fbc284850b084e 0xc925a7c6030fca) (w 0x2a442c54b538b3e 0x116a548c4a7169a 0xb641824b5196a2 0x78e0f1839c96ab)) (q (w 0x2d6e2d985b706ba 0x259420c81350949 0xc1a5afcb59070e 0x10c45374b6185b2) (w 0x28e651c830496c7 0xac5b2c1ed03ad 0x2be25b3c4610a9a 0x2da625084a5070e)))) (q (q (q (w 0x7460e886290cb9 0x2c7a32ec38514f1 0x154c2d94b6b86d6 0x6240c7873c96db) (w 0xd94507473d82de 0x1cf42894b6f8636 0x2daa39ec1930ff2 0xcb439783c30636)) (q (w 0x1fe25b5c7e9140a 0x2af428f84ab0c6e 0x1cf426384c90e5e 0x1fc400081930fd6) (w 0x25742d7860e96e3 0x5bc455873905d2 0x2dce2a98a0e92bb 0x25745b6c58f16d9))) (q (q (w 0x1fd45b78a0f0a2a 0x13343ca84ab0ff2 0x132439788ab0e1a 0x64c3f5873d098e) (w 0x1cf65b887f10002 0x8a45b8c51f0b11 0x225c0ad82f30b2a 0x177c0a28385140a)) (q (w 0x167c52b86150c36 0x1cf426580010a26 0xae20a2c1930fd6 0x29ac2ff818d03da) (w 0x2dac30a87f30bbe 0x235416186bb0b1a 0xff41b283dd0a26 0x132c28781450e5e))))) (q (q (q (q (w 0x64c3f580010e7a 0x23940ad8ace8587 0xeec0a2872f0586 0x1cf4265850f0a26) (w 0x2c020a2c1930fd6 0x143c161c513074e 0x64c3f5873d0996 0x1d244bd85c0912f)) (q (w 0x2d9c3f9851b140b 0xe4c2fc85ff0b92 0xc6c1b2835f0806 0x147444b872f14de) (w 0x132c28781450fea 0x64c00083bb0e7a 0x2c342e341458fd6 0x15b429a81bf0327))) (q (q (w 0x1a943748ab10727 0x1d24533897b06da 0x11ac20487e50fde 0x5142588a6908ca) (w 0x1dd239ec7ed0ff2 0x14640c085c7162e 0x25ec31b8b0d150e 0x51425888978e92)) (q (w 0x1fa43fc87ed0002 0x2d0c22b473d8e7a 0x2ec187832f07c6 0x1ebc29a81bf0b8e) (w 0x1a9437486a90812 0x295e3f287ef06da 0x186a558c2850bc9 0x2bc2567c5a105e2)))) (q (q (q (w 0x154c37485f9037e 0x2cfc194820d0d4a 0x1e545678b4f09fe 0x12ac25784ad0966) (w 0x180c2b687e50fde 0x2bc61f184090a6a 0x124c235846514ad 0x25ec5788a69092a)) (q (w 0x1c3435d86cb0da6 0x22ac46a87490dba 0x15b40a280010812 0x2a8a52bc73d0fda) (w 0x177c2e08a4b0a32 0x7e45ab4af18b92 0x167c51c4b178c32 0xd0445583250d26))) (q (q (w 0x7b43ba854f0302 0x15942ff8299056e 0x2b3c58b85df1496 0x12ac2598ad30f2a) (w 0x2c743ba4a398fe2 0x14240b78aff0302 0x1fa451c88ab0dba 0xf8c000814514ae)) (q (w 0x2c5a51cc7ed0e7a 0x2d0c05b85c50b92 0x115c27e846b0d52 0x1fbc204832d089e) (w 0x12bc25587af0fca 0x295e2598795095a 0x6ac13889c50b85 0x1dd40c08251060a))))))) (q (q (q (q (q (q (w 0x154c2ff8299056e 0x16dc2d987e10d4a 0x1f943f7858d14fa 0xb320ecc1d90f5e) (w 0xdd42468661041e 0xcac44788930e06 0x17fc2a9820d0b66 0xc14183829904a2)) (q (w 0x12b425787e50fde 0xec08f420d87c6 0x1dd43ab80fb056e 0x8340b781810306) (w 0x76430d87e305a2 0x17242ef8a4b07c6 0x2b3c52b87e9162e 0x12bc25684b30f2a))) (q (q (w 0x180c3f6856d0956 0x1c34349873d0002 0x235436586bb1156 0x23d43a4897b0c62) (w 0x28e43f9814514fe 0x1aa41f18b4283b3 0x11ac23280b506da 0x29a424a849308ae)) (q (w 0x1f943f78409065a 0x1b4c36586bb0f5e 0x292a106c14511aa 0xadc593420f8bbe) (w 0x17fc2ef8a4b091b 0x16842d985530bf2 0x11fc38347038b1a 0x1dd41cc888f08f2)))) (q (q (q (w 0x16cc58e83250442 0x1fc42a985670b72 0x1c3430187e50fde 0x14240b78aff0002) (w 0x51445586dd07c6 0x11e424685fe88f3 0x1b741f185091496 0x42ef85dd1156)) (q (w 0x15a418c8ab288f3 0x2c84567447f8a3e 0x15b423c840b0f2a 0xf8c36e85090e06) (w 0x1fa41dd84870a3e 0x22ac38681d9041a 0x1cf451c87f3028a 0x11fa106c0010fda))) (q (q (w 0x1c0c10685f903f2 0x1c340ec83e30a12 0x1cf451c88ab0dba 0x121c00083bb0fda) (w 0xc7c39741d9828a 0x2dc5a1420d8636 0x1bac352832908ae 0xdd40e8440b8dd2)) (q (w 0x2dc0ed801b051e 0xcb422b85410786 0x17042e2840b037e 0x2aac2dc85b30c0a) (w 0x12ac25a84b90f2a 0x10243d787e50fde 0x25743ca41d18f26 0xec42d985171556))))) (q (q (q (q (w 0x22ac386858d076a 0x1a9437483928817 0x10243f287ef07c2 0x115c00a83c68727) (w 0x189c39f86210652 0x16e42d9825304a2 0x17442e980bb0726 0x160428c85c10b8e)) (q (w 0x1e4c3d787e50fde 0x124c1b5849500a2 0x2af4397840b0812 0x1bbc4bd81d10da6) (w 0x235435d86cb0e92 0x283c2a988ab0e1a 0x43fc820d0fe2 0xe4e0a2856d03b2))) (q (q (w 0x16cc2e883e1061d 0x2d400d8ae10c12 0x147c19684570a82 0x124c1b583930fe6) (w 0x1bbc4bd81d1092a 0x1ce435d86cb0da6 0x22ac46a87490e1a 0x1fbc3f88a0f0aa6)) (q (w 0x834000856d0f5e 0x51420487f903b2 0xe9c1d4850e83a3 0x102e3e985b88727) (w 0xe4c23cc5450b01 0x255c1b0872f1536 0x1fc45078145090e 0x40e887e9041a)))) (q (q (q (w 0x6d42f2447f83b2 0x11fc246ca210ad2 0x1fa4507895706c2 0x51424387f103a2) (w 0x7460ec820d0002 0x170411485190b05 0x186c30a85c915e2 0x1fc439789070b3e)) (q (w 0x168428c8ab288ff 0x17e42e48af10b82 0x25ec23f83190ac6 0x76424383bb0e92) (w 0x51420481d10002 0x1dd407687e088ff 0x177c2fe82b5096b 0x1cbc2b38a4a8a2f))) (q (q (w 0x1f822f2c59f0b42 0x18162e485c5051e 0x2314383c36b0b11 0x7e42558a4b0926) (w 0x145c2f286050c2a 0x17962a985410812 0x126a25ac2b70969 0x1f8c2c4812706d6)) (q (w 0x186c56782290f2a 0x138456045898b42 0x12d452585890956 0x179420485170bfe) (w 0x1b4c377897b08ae 0xcb446a87490d96 0x102423f87f30a3e 0x74400081d9028a)))))) (q (q (q (q (q (w 0x12d6386871088ff 0xf741fd87571156 0xd8439789070a1e 0x255c0e887f10aa6) (w 0x7641068145090e 0x26ca28bc47f0fd2 0x167c51a861b02de 0xa643f8872f120e)) (q (w 0x5bc0c78a768b13 0x1a4c2c488a90a2a 0xa640a284871156 0x423f87e90bfe) (w 0x7460ec81d10a2e 0xf8c2c785bb1549 0x12c453283730e6a 0x7662a987f5028a))) (q (q (w 0x11fe2fc85c91661 0x1fd400088ab0e72 0x1fe40ec81450962 0x292a0ecc1d10fda) (w 0x186c28bc2ef05e2 0x162625584b30f2a 0x2bfc20483571621 0x16cc2c6858914ca)) (q (w 0x14d42b283e31126 0xdcc00087af0fca 0x1c342a981d90fda 0x235436986bb1156) (w 0x17960a281d10fea 0xb1c105840f0c55 0x12bc25686a90fc6 0x15ec3d787e50fde)))) (q (q (q (w 0x82c59c8a648417 0xcb4198832b0fd2 0x1fcc28d853d064e 0x1bbc4bd89db0bca) (w 0x23543a48a7f0da6 0x5140e887f506e6 0x78a163c5530fda 0x224c2db85b306b2)) (q (w 0x1f943f7858d07c6 0x15320f1c5350bce 0x224c193858903da 0x12b425785ff03c6) (w 0x172456f85c283c7 0x146c195c7e30bf2 0x1aec4bd81e30fe6 0x22ac46a87490e1a))) (q (q (w 0x7443fa83730a3a 0x40ec87ed028a 0x2cf43f441d9858e 0x299435d86d30812) (w 0x7443fa837311aa 0x7660ec87ed028a 0x78e25584b91261 0x78c53285bb0c11)) (q (w 0x1cd438687390b66 0x7640a283731156 0x154c0e887f50b1e 0x83400087f1141e) (w 0x1fa20f1c7f903b2 0xb1e193832d12ae 0x22422c4c3dd0a1d 0x16242dc850f07f6))))) (q (q (q (q (w 0x1fc40f189070e5e 0x158c455870d03b2 0x147459680010aa6 0x15d2000c00103a2) (w 0x276c1e1853d0b56 0x1d2453f86bb0dde 0x1fcc28d82c711aa 0xdcc0ec820d0002)) (q (w 0x51424381d10fea 0x1e5428b86188003 0x1e520a2c4ab0966 0x74625584b3159e) (w 0xdf20ecc58d0c2d 0xeac25041e38a2e 0xebc19242c7876a 0x292c15a8b268b77))) (q (q (w 0x16cc0f181d88bcb 0x76636e870d0a12 0x2c7a290c36b0a41 0x18165748acb063e) (w 0xe2454b83d30a8a 0x100c0b484a88e23 0x141c36e86c5089e 0xf4c1eb8327152a)) (q (w 0x151a283c0010fce 0x14c1bc473d868a 0x124c1ee852086f3 0x1b2c3698505089e) (w 0x1f9c45588d50dba 0x2c7a290c4090002 0xc5419b479386fe 0x2d431586b70d62)))) (q (q (q (w 0x124c24a801d00a2 0x1b143678451089e 0x85218ac5050dba 0x2a541eb46b78456) (w 0x24c63d88b068fa7 0x1f4c1b5838d14ce 0x1fcc28d853c92bb 0xf4c48289b3864e)) (q (w 0x2ae44d9845a938b 0xdac53389b38806 0x25745434a39938a 0x43f38a390fea) (w 0x25763a486ef0aa6 0x230e1a388c308c1 0x1fd24aec95d0ff1 0x2ae428f858f0c6e))) (q (q (w 0x283c21880010fce 0x22ac39c86090fe2 0x1fe44ae85f90b92 0x25762ee8a208c6f) (w 0x147c2c0859f064a 0x28e61e989050676 0xc94525c4e315a5 0x22f422d87950676)) (q (w 0xe0424984970806 0x125e3f88a3906d6 0x27141b589b30925 0x26ce58685c2917b) (w 0x1cf42e487f30a36 0x147445e85530bf2 0x43f384970fea 0x1bbc46a86d30c6e)))))))) (q (q (q (q (q (q (q (w 0x257224bc74912f6 0x73c3f046378636 0xdac04483da92bb 0x11844bb8a6701fa) (w 0x2ae41a2840312ae 0x1fb252bc4870fda 0x121244bc7f9112e 0xcd4210866b0d9a)) (q (w 0x7c193835712ae 0x146c242c53f0a7a 0x1f9c2a98a570fe6 0x1dd421e84870bce) (w 0x295e2e48aee8d9b 0x1b343fa4a698bf2 0x14143a486ef112e 0x14240c087f914d2))) (q (q (w 0x1ce424b83dd0dba 0x1b363f680011156 0xd144ab842f15a5 0xf2c53c48979572) (w 0x29a64548957064a 0x1fc444b851f0c6e 0x11845898550912f 0x29de1a2873d0aca)) (q (w 0x26ca242c43d0909 0x154c19549b38b92 0x1fcc28d848514f3 0x225c3fa851d14ee) (w 0x1b343f381810bce 0x1bbc4bd85050a12 0xf7445587490dba 0x1fb40008487092e)))) (q (q (q (w 0x2340448964890b 0x2514359837a892f 0x60c039875686f7 0x1e542f280dd029e) (w 0xb4409f85fd03f2 0x182430783250b92 0x48c3f887f916de 0x154c579413f82de)) (q (w 0x4fc38185b30b02 0xe7c1cd85090fa6 0x1fbc2b6837b0732 0xdac20487e70fca) (w 0x3c43f0413f80a2 0xc9c22b80b50c42 0x1f9c3d787e507a6 0x2db4596437b8002))) (q (q (w 0x154c199853c8737 0x172405d85f90c42 0xe7e28d85c10b8e 0x17042e382730bb5) (w 0x17942b78b5a8bcb 0xf741cf87f30736 0x251418b872106f6 0x4fc3fa851d06e2)) (q (w 0x43d787e50fde 0x1b74232846b0bce 0x1b2c45587390e1a 0x1dd43a4897b0dde) (w 0x1441b5852108de 0x23543698493092a 0x1fb424287e90812 0xe240b583da827f))))) (q (q (q (q (w 0x29da18bc0010fce 0xd1423083170a3a 0xdc600087e70fd2 0x1fc42678ad3163d) (w 0x10d421888be86f7 0x1c442fc8a0f073f 0x1fc41e9833d06f6 0x11bc57144858712)) (q (w 0x1a6c52b8a9c8adf 0x1ace36f893f0dca 0x17e424b854507b5 0x10c420b897715d2) (w 0x2b1c45f8b1f063e 0x12143fc86b30d9b 0x1f9c1b88389087a 0x4fc3f587ed0002))) (q (q (w 0x17fc0138b648d67 0xcf4535856307b6 0x1acc36685088dbf 0x12141ee86df06f6) (w 0x10f400087e70712 0x1fb409f87eb06e2 0x1ace129862c890b 0x1824354821f0ba6)) (q (w 0x1cec2c783e70b6a 0x11ac2328b2d0aa6 0x1ce43d787e50fde 0x1fd4455870d0736) (w 0x163c17f85b4843f 0x298459685530e76 0x1fd4455870d043e 0xe6e57e8324843f)))) (q (q (q (w 0xe6c304c31f0f25 0x14745968563099e 0x1b3410f87f88d9b 0xdc421e84850a3a) (w 0x1fb400087e70fe2 0x85210fc13f0fd6 0x17e21b8c3d700ba 0x133c242c61106ca)) (q (w 0x8ac1b889751522 0x1fc41c485810b16 0x1fe423f87f486e3 0xe2c1938b5088ff) (w 0x230c28d89c50a7a 0x133c5b483248dbf 0x1704201845b0676 0x17e423f85c90bba))) (q (q (w 0x146c3f886df0aa6 0x99c31546e58fea 0x1ac42e387e1008e 0x118419a84030f62) (w 0xc9c1ab801f08b6 0x1ebc3f2853d0a7e 0x172458c46b18fd2 0x1dd435885530bf2)) (q (w 0x1fa428485050302 0x1c0c1ee86e48e07 0x1b7439c86ef12f6 0x1fd428d88ab0e92) (w 0x43f387e906e2 0x184450743718fd6 0xc6c1b08b1f0bf2 0xe242c08a9707a6)))))) (q (q (q (q (q (w 0x12141bd46e58a3e 0x8ac37289751522 0x1fc41c485810b16 0xdac39a437b8a3e) (w 0x154c29e832707a6 0x43f387f908fe 0x1bbc45587390a36 0xc9223fc7f50e92)) (q (w 0xc1a242c4cf1606 0x185c2d782d103c6 0x26cc2c6869303b2 0x15d42c684850ace) (w 0xc9c1e9836b06fe 0x1f9c3f885530a7a 0x25ec377851b0002 0x22ac53f89db0e92))) (q (q (w 0x25ec28d847f0656 0x10f41bd87f50e92 0x1fac3f9851f06e2 0x14f20ecc0010fce) (w 0x14140c9844114f2 0x1bbc4bd81d907ba 0x146c45587490dba 0xdc421e837b0fea)) (q (w 0x1fac10f87f30a3e 0x1fb400087e7027e 0x230c57b83d8827f 0x10640c9c345120a) (w 0xe2430241d99572 0x87e55684a683c7 0x1144227801d066d 0x64c06484608657)))) (q (q (q (w 0x14820c9cab9068a 0x64c19bc7e912de 0x43f3813f0fda 0x15f449b871c86e3) (w 0x146424b83db06d6 0x23044bb842f082a 0xd14526840312ae 0x1fac3fb87f11572)) (q (w 0x25bc204831486f7 0xdc41ee837b0fd2 0x1f9c3d787e50a6a 0x15b409f87ed0002) (w 0x10545a943158fd6 0x2cac4b2845f0ff2 0x162c19d805d02d6 0x1fc41e983d70b02))) (q (q (w 0xdc600087e71186 0xdac1c689310925 0x1b4c00087e706e2 0x1ec4230437191aa) (w 0x16342c083cb071a 0x1f9c1b883dd0b66 0xcdc30f896d0002 0xc543f9851f0aaa)) (q (w 0x1fac09f87f70fda 0xcde1ee88ae862b 0xdc618d833b12ad 0x16021bdc05d07ad) (w 0xe240ec851f1656 0x11820ecc0010fce 0x43f38345062e 0x155447b858088ff))))) (q (q (q (q (w 0xf7423f87f30a3e 0xe243fb85cb03b2 0x2a420ecc0010fce 0xf4c28f833b099e) (w 0x23922bec389120a 0x2a44267833b062e 0x1fe42be847f0a3e 0x1f9c1c487f103b2)) (q (w 0x141c3f441d98002 0xe244b78337062f 0x1fb409f80010fce 0x76618a813f03b2) (w 0x255c20a849712ed 0x1dd218ac3451572 0x3f6240846101fa 0x129c23fc0cb13c9))) (q (q (w 0x235a283c389117e 0x100c065844f0b52 0x15f61c488bf094e 0x181600081930fcd) (w 0x18141b2813f15d5 0x1f9c0ec851d0e7a 0x1faa302c7f10002 0x1fa418b85218a42)) (q (w 0x1b9654a83d8862f 0x100c252813506f9 0xcf42278965099e 0x1fe437283270692) (w 0x235439c86cb0dee 0x1fd43f88a611156 0xe2c29080010fce 0x148400087e7062e)))) (q (q (q (w 0x18144b783370fd2 0x76409f87f70fda 0x7c3568334826b 0xf9c2e6853f0caa) (w 0x1bc43a1855507d6 0x1fcc00087e50fde 0x146c28287490dde 0x1fdc3f988ab0dba)) (q (w 0x155445e4317887a 0x235436980010fce 0x1fac3f987490dde 0x17a436f43378fee) (w 0xc5c35084030b82 0x43f38337090e 0x1d244bd86ef0a36 0x1ac218bc7f70fe6))) (q (q (w 0xc5c1ee85050aaa 0x1b7428d8001087a 0x1d244bd86ef1156 0x15da18bc7f70fe6) (w 0x6ac2c985b50432 0x17dc29f86a503ba 0xfac1f385cd0b9e 0x1f943f787430aaa)) (q (w 0x1ca4386851b0f5e 0x276c3a486ef1156 0x141419bc7f314fe 0x22ac36e831712de) (w 0x1ab218bc7f50fee 0x4d418b437d8caa 0x4d609f87ed03b2 0xa4a09fc2510d65))))))) (q (q (q (q (w 0xa6414841d98b7e 0x14861c683d6862f 0xcfc302c49712ca 0xcfe24b83f707b2) (w 0xc94350c3811141 0xcfe3f8833f092e 0xd14482872707b1 0x1ac61d48a0c8d5b)) (q (w 0x25b42bb8a7d06f1 0x29fc30f873513b6 0x43f287ef0a36 0x2ba21bcc7f50b1e) (w 0x942ca851f0b46 0x129c5ac834707b6 0x2d7c19246b38712 0x11842a883650056))) (q (q (w 0xd1439e8afb0326 0x1acc28e83790fe6 0x12f425d84ab0fe2 0x12c43f584c10f2a) (w 0x1f9c3f681350ff2 0xd241ed46df8002 0x25dc4b284970dcb 0x2c7c28f80cb026e)) (q (w 0x22fc1c481e3094e 0x1b142be47038a0e 0xf743f6850b0dba 0x1f9c09a84ab0a0e) (w 0x11b425f45078002 0x22ac36e83ef14a6 0x1f943f783790b1e 0x2b2422844bf8fea)))) (q (w 0x1d5c365808f030e 0x43f384bf11aa 0x1b7c3f487eb0266 0x129c1c484a50806) (w 0x1f9c3f584ab0266 0x12f426087950002 0x1fe409a84b10976 0x4bf8fda))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308880430),(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(23,127558852821160),(43,6494024117452704669832),(96,64079857652130375701569672),(107,7859141725702904266899),(126,64987068336502782663794734),(154,123151611297838),(159,1842027226665984034),(162,76473560858391335515414574),(201,1040449725382909998),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,1474739),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194620672491619),(232,76473228839516006880337966),(233,10847144907794660253702),(234,10847144912192706764806),(235,11275657350),(236,11437508292489815449622),(241,9298217483321558614223),(244,128452205509049651562856456),(251,900821639964467334),(252,16712106153),(257,145657470096019569166547312004427082432546),(260,2170465435547780508135207559380998),(261,33801262269126640257187616343355269817883968258054),(262,15101239342),(263,9335174032305966874670),(264,10994736881380184383498),(266,11544125578),(271,8412701696994047139994),(274,126034501461787381667807244),(300,1450128),(301,4624931672357262328885694738677910),(309,130307833036972),(310,1466514),(311,1058466873409224843),(316,126034796609696959604080660),(345,693282995252667918627511648273),(350,16644513944),(351,1441182670238515217),(353,1013430877135970509),(355,130306826453197),(366,136905574121529),(389,1715904447135481888),(391,2028466290842674116885172300431366),(394,571996006039492911207285907502),(395,1396217593001820198),(405,6937391252185562137352696987500616),(410,12027664488512367419398),(411,569488992025358401606783737902),(412,500916249595990120877827675837286534676546),(415,8670924591573744361518),(439,986362541938950177),(440,119861197529289),(444,4746393363397731171087231117525038),(445,936862535503929483),(446,12064621030353373036610),(457,15101173963),(461,76473745623141674552754376),(462,2434149150677748508063339809095720),(463,1103511116020621519),(514,2028466291749516060052333485178886),(517,4612154436773059362848),(520,12470404365078758055954),(529,13318999609771288756258),(534,126034796753829742013726740),(568,122408203798455938494070850),(572,8707921676811948867783),(575,8080624278169260875822),(578,76473745632148873740386504),(582,76171514163735517680271560),(587,932325396946477102),(602,226506375299089),(607,9298167871149097467936),(610,2515266406971510306941989988876316),(615,1139536064883155144),(636,15052975561944064507982),(643,581899526390124439470478835744),(648,15101296797),(651,1139514620849135662),(654,1917155),(655,1884387),(656,1058460275534053515),(667,127008761258150),(677,1044962122311188519),(688,13282196222757367775272),(692,128108541313192),(693,136355079848104),(695,103366736668787293322403865),(696,563001634427633696),(708,15101296721),(714,127008022642823),(718,14429634631),(721,1058470171004977307),(723,138554371571884),(724,113809252540462),(733,1026942225304133832),(749,13724936103172250435636),(752,138555110105300),(753,136355885252788),(754,112443752373287389384835154),(759,13577348622738778431536),(770,71032066680219524133863470),(772,990912328907743437),(783,3473502),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,37783396402912796535611442),(792,3449143),(793,3023169),(794,3547451),(795,1139547610359300309),(796,3186959),(799,3318031),(800,3481873),(801,3514641),(803,3318039),(804,3449113),(805,3350811),(806,3416349),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3539038),(812,229255959691314),(813,3186983),(814,1139539913509396685),(815,3187043),(816,3186987),(817,1630361895557636173),(818,2150183021712667094620374800023562),(820,3350827),(821,3187015),(822,2629935),(825,2482270),(827,3547439),(828,12684976266),(829,2213875032013177880598),(831,8264605268563412205590),(833,3547447),(834,2213875031462952304666),(835,2580783),(838,963853888912826423),(840,80273610948709),(845,3547457),(846,423369154989801494),(847,2028448957264014187361744988487686),(848,1058459725644046478),(849,3318099),(850,14942313105852063088706),(851,1035908187906162790),(852,15052993570294320398402),(853,702641815480746012),(854,70730683825120790760251596),(855,1116972981198831736),(856,1026942225236975816),(857,623992812309287816975162253358),(858,20771621588241748419830126447583313952),(859,15906201738),(860,3481935),(861,3514703),(862,3187027),(863,1053922586415644778),(865,11585118278274758623261),(866,3383639),(868,3449175),(869,3514711),(870,626472924144790113134099218639),(871,3383643),(872,3416411),(873,3514715),(874,1139547059932242125),(875,111838108835818465202454612),(876,68008017767931105534918685),(877,1139547061006074068),(879,1135030265828851758),(880,3514721),(881,423371354281492506),(882,1040445326933213319),(883,2629726),(886,3837386682078369021990),(887,3449191),(888,8486047263343684141102),(891,1711436585998573660),(892,3383659),(893,2973999),(894,3039595),(895,3481963),(897,5111749119646648527781555929849902),(899,1062978719843696715),(901,563008783602286640),(905,1950089428668399638),(907,1117021357562339383),(908,1441220603456782365),(909,1950091627960090666),(918,3449209),(919,123708749971502),(921,76170628656957483029086254),(923,1139544861848600780),(925,8633639228132712480814),(926,1044962122311327951),(927,2535571101611267883558907536539682),(928,14430027799),(929,8486047273239288938542),(930,3383667),(931,3121246),(932,3440734),(933,202317119479825),(934,2809950),(935,1657448371957915756),(938,123617277192007761833295906),(953,684627416971264024),(986,80273610948662),(988,80273610948666),(990,927821796849270862),(992,8265105195616082903135),(994,981864992377716826),(996,1008886590141939808),(998,16617114724944771795730637837180223498),(999,125903880405126),(1003,233653469315120),(1005,4612172457768705720352),(1007,1135006073687965820),(1053,119861130412127),(1070,125908712800351),(1095,13429788191944845393964),(1096,1179697),(1097,1504255607157899334),(1098,113813011112078),(1100,3383655),(1101,990912328639307915),(1102,1117019166458323040),(1103,51681073430560),(1105,4464580488581228134432),(1106,175925618802705),(1107,3383599),(1108,119861197545673),(1109,3383390),(1110,2213825487468602064910),(1112,544999332895195192),(1113,436900847076114464),(1114,436900846807679008),(1115,3383611),(1116,3481959),(1117,1914086473058533414),(1119,1058466873409683663),(1120,9150625517433353994438),(1121,118211460325511),(1122,139104596893867),(1123,3022942),(1124,1026937277300465809),(1125,129758144512043),(1126,11142297321521979711530),(1127,2515288693821595256373964144181282),(1128,1661854653933240334),(1129,175925618925600),(1130,3506270),(1132,118210788794503),(1133,123159933796447),(1134,11142315338119512449038),(1135,124523823969273488976773152),(1136,1396182408629731366),(1137,1441220604195176496),(1138,118211527385238),(1139,1445688469694529562),(1140,963850593868234838),(1141,37783211921958511980240925),(1142,968361891083747464),(1143,3121473),(1144,4612167953618517098525),(1145,29319845736440270149648410),(1146,3416379),(1148,1135026967227105375),(1149,1134987379708313724),(1150,86322065752122),(1151,2028448957264014187371642338213922),(1152,8412728729038447321295),(1153,1139536065151492256),(1154,1040449725382910154),(1155,1139536065151606984),(1156,1139531116141191322),(1157,125908444364895),(1158,1008926173097484383),(1159,3481903),(1160,3578920577719859290126),(1161,9335151509360564600988),(1162,16980418716),(1163,8264798949191549976654),(1164,123159665295455),(1165,309517351981490918034218803214),(1166,123159664386094),(1167,1026944424327389391),(1168,119861129502774),(1169,125908712865887),(1170,125909115551839),(1171,3383607),(1172,4464634531777025081376),(1173,2066283061725987340310),(1174,1445686270402805782),(1175,16980418780),(1177,423364756406321166),(1178,136353803845689),(1180,1396148323769171990),(1181,1117015867252219958),(1182,2892119),(1183,3416445),(1184,1117015859333111863),(1185,136354475016249),(1186,14315123807345938333762),(1187,16980418748),(1188,990912328437547147),(1189,990912324880752787),(1190,7933050325029493072014),(1191,8265123210014256840799),(1192,123159664386106),(1193,120410952876179),(1194,1414163272303042586),(1195,119861197570246),(1196,136904768422005),(1197,138548934582331),(1198,56627936157703),(1199,126454307012669),(1200,138548934582318),(1201,36573806514018464341295151),(1202,80273610948654),(1203,121508115734677),(1204,118211795402899),(1205,16711983288),(1206,3481969),(1207,1117010361842343982),(1208,9298167939323382202461),(1209,129206173802669),(1210,138554371612844),(1212,1040445877024571527),(1213,3449203),(1214,3039547),(1215,1053962173599539338),(1216,968388282986643591),(1217,1711436585998450748),(1218,209460992081952),(1219,4612208486565724749856),(1220,1035947767102824487),(1221,31131906138136776894717966),(1222,3039543),(1223,1855549573910167608),(1224,79171347136545),(1225,37783396497499936804012088),(1226,2176968029766798254106),(1227,123159933730911),(1228,3122240455364105195389349438561857214248787978),(1229,2028404384168011861222355525255174),(1230,1693419986251063352),(1231,78620316352528),(1232,3416435),(1233,37781108790450133814878222),(1234,3121521),(1235,936862532081139847),(1236,1666400589724663858),(1237,1414163272303042602),(1238,8265127718561686536288),(1239,1035951074228093023),(1240,1396148323836420118),(1242,136349642858551),(1243,136347495784491),(1244,8120639534),(1245,123159127515190),(1246,9150593980132542062647),(1247,1135030265225117791),(1248,13208332681418425950255),(1249,129207784136843),(1250,886430055565914453989808472110),(1251,1058466322848465038),(1252,129207784038539),(1253,2213861520664204410902),(1254,1058469072097337439),(1255,1441218404903419936),(1256,1693419987257720888),(1257,916185046192899940987576344674),(1258,2176968032515577323546),(1259,1666385743700254775),(1260,139102986403957),(1261,3416427),(1262,1400678314561585194),(1263,8265069166818728394847),(1264,134704537428114),(1265,139102986403949),(1267,1035951073422786655),(1268,1135020363916157006),(1269,1026944424797135008),(1270,118211795427475),(1271,1058466323049865370),(1272,1139547609688088764),(1273,1711436585058926652),(1274,15101198479),(1275,118211393167510),(1276,68917073721254765286482070),(1277,1657393389530382384),(1278,1040449725315760270),(1279,1013430326440575130),(1280,114363102093451),(1281,1026944424931451080),(1282,63778251849810),(1283,968389382498336903),(1284,68917073743777162006716566),(1285,16926990832651539952484374),(1287,1135044010866147540),(1288,114363102478497),(1289,13872496542762007986201),(1290,968389382633021643),(1291,15101296791),(1292,3023159),(1293,16712007797),(1294,16711614569),(1295,16710967353),(1296,1121530463070748872),(1297,123709354041495),(1298,1914089222441615402),(1299,8043744266731232739423),(1300,16616688732438838669006218255830958086),(1301,1117012568180719711),(1302,1013428127953846422),(1303,138555177107668),(1304,119860592631862),(1305,981897978665754648),(1306,15101173920),(1307,139103322202272),(1308,626472924181670083335072374986),(1309,1053959974374162527),(1310,963883579619401744),(1311,9335169514965128847565),(1312,119861129502778),(1313,8043744272225300602907),(1314,1035947775424774239),(1315,119861129502766),(1316,981902376712265752),(1317,9335174026811160109102),(1318,127008224501961),(1319,1053965471932301407),(1320,123159127515182),(1321,12986944728738331623441),(1322,932353985255489675),(1324,1058466322915647686),(1325,37783396497488938667343897),(1326,136905573867689),(1327,563016480183746616),(1328,436900847076180000),(1329,423388948615282714),(1330,3948026620722459328591),(1331,563003285842837578),(1332,5132031530459447374245967334875343),(1333,127007620407462),(1334,1139544860908822701),(1335,8634067138824709456076),(1336,1441220603993653277),(1337,1630371791766306890),(1338,109412682498185),(1341,1139539913509298381),(1343,3407966),(1344,563013732344250460),(1345,1855551773738893372),(1346,129206173646947),(1348,423370803921633306),(1349,14430126215),(1350,114363102478471),(1351,262474119589653374185372729350),(1352,9335110971469044867274),(1353,1035946125889749192),(1354,932323744457015329),(1355,8486466158589753508040),(1356,1657384043010449456),(1357,15906644173),(1359,1612355193965133894),(1360,118210990096519),(1361,136904701657257),(1362,4612208495364770857040),(1363,1661896989761962044),(1364,1715940181263253533),(1366,1026942225773822109),(1367,8412683688093364576391),(1368,138554908508349),(1370,202324166115376),(1371,12322888965331752706122),(1372,127008023134415),(1373,37783396497488936855379993),(1374,9298280536465724833993),(1375,1441182120549810201),(1377,51680804995104),(1378,226503153811488),(1380,87971266150423),(1381,1135036313882042570),(1382,117653851758638),(1384,468418345738567712),(1385,9335174026811630329902),(1386,120960977158227),(1387,38386042747619681693972418117247549473),(1388,990912328639324365),(1389,3468402267056731701277),(1390,15503908999),(1392,129207784521837),(1394,123709823836370),(1395,14430027911),(1396,9298217483321558556876),(1398,13577943183111138115664),(1402,61484137582088691612853724815957925934),(1404,968389379008577582),(1405,990912328974901294),(1408,120960977551521),(1410,172626412806170),(1412,16711614581),(1413,16711065657),(1415,468418345470132256),(1417,11275657367),(1418,14430126233),(1421,1139536064882999453),(1423,990912328907784394),(1425,203424885522482),(1426,14430126241),(1428,1441205211099496473),(1430,136904768807138),(1431,1121523315976511686),(1433,127008023060630),(1434,1121523315976626377),(1435,14430027929),(1436,14430027859),(1437,114859759901061978576609312),(1440,106390084249006641502658640),(1441,67963555842068352477073370509482319890),(1442,12986944728738600443936),(1443,120960977551517),(1444,9298280544162574794973),(1445,222108463186019),(1446,1139539913106604205),(1447,4103816276144145451971815967615362330857422880),(1450,1441220604195176480),(1454,62871706699349633019265160),(1456,1441220604195110944),(1457,74055340518534861861535948),(1463,1135044010597556425),(1464,1062978720112394410),(1465,1135044010597580905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2381385,get4 s2381385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2381385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fc4ed89a115e9 0x129c1c487f50a36 0x12ac26087950266 0x1fb409a84b10fd6) (w 0x1ad22bec0010fce 0x15f425f84fd08da 0xe243fa86df0fd2 0x1f943f78133094e)) (q (w 0x1fac26087950956 0x1fb409a87f90962 0x259225fc0010fce 0x16a41ed838d15ba) (w 0x15f600087e7068a 0xd1423080c91571 0x1f9c3f4857d0d6b 0xeac30d457d8002))) (q (q (w 0x142c1ee89050d5a 0x22ac0f786dd0a2e 0x15f428e85510a8e 0x1fb43f584b30f2a) (w 0xd1409a84ab097e 0x15f63f480010fce 0x125e30284971301 0x1d0c302c5c90875)) (q (w 0x105406c8a4b0fee 0xf641c0833b064a 0x1fc424b808f07ae 0x12cc3ca84bf0956) (w 0xf7400087e7026a 0x1b7452987570a16 0x14f206cc7ed1156 0x82c2d5853f003e)))) (q (q (q (w 0xcdc2f284890aea 0x1b4c3f986030a36 0x29fc4d089db11aa 0x1a9439187490dde) (w 0x12b43f287ef07d6 0xcde09a87ed095e 0x142c19b80d90fe9 0x1fb425f88ab0dba)) (q (w 0x3663f5857d0fd2 0xf6c3fb838d01f9 0x64c4ab83151496 0xce207ec7ed068a) (w 0x28e218ac4fd08fa 0xdc41928a690702 0x1c3418a87f71496 0x3f43f9851f1156))) (q (q (w 0x1f943f787f10ada 0x12cc3ca84ad0c06 0x1f9c09a87ed0fd6 0x7bc58940fd8002) (w 0xd142a8854708c2 0x12244ae820a862b 0xd742fc85c90b82 0x14f42a187f70aa6)) (q (w 0x146c09a87ed0de2 0x26844ed88d50da6 0x1fcc3a486ef14fe 0x155459c85e48417) (w 0x1c8c19a801f0a7e 0xd5c4a286a50cd6 0x1f943f7820b064e 0x12b425784bf0c06))))) (q (q (q (q (w 0x43f487ed026a 0x1bbc53f89a10a36 0x147418a87f30e92 0x1fa406c80fd0fea) (w 0x1fac25f80010fce 0x2514335832a803f 0xc9c3a6844e81b3 0x82e2e485c481fb)) (q (w 0xc9c19bc08f07b1 0x294c22783dd0eae 0x235436e86cb0a16 0x1fb400087e71156) (w 0xd5e3f5801f0812 0x125e2b282b70bfd 0x5160e8820f0289 0x22ac38689e30b65))) (q (q (w 0x2cb42a981350956 0x125c28b81450a3a 0x1fb409a84b30f2a 0x1b743868b4e828b) (w 0x12fc2b681d11156 0x17920e8c1350fda 0x1fd428d8a7f1342 0x1c8c0a287f303a2)) (q (w 0x11ac23786a50eea 0xd5c27e846d12de 0x12b400f843d0812 0x1f943f787eb095e) (w 0x12fc30181350fda 0x25940128594803f 0x106425383db00b6 0x4d425588bf0712)))) (q (q (q (w 0x51600087e7068a 0x24244b2805b07b5 0x1184192802b06fe 0x64c1b28afb0d6a) (w 0x51428e873d0aa2 0x4d425587f1068a 0x43f384bf003e 0x2c7c569896e80b7)) (q (w 0x12ac3f683890a0e 0x7c00087e7026a 0x51602d87e9097e 0xe6c0c9c33d165d) (w 0x83e58284c483a3 0x23d428583a107d6 0x1fbc4558a7f0dba 0x121c30187ed0fca))) (q (q (w 0x48c02d87e9080e 0x4d42558403094a 0x16a21abc4bf003e 0x8cc4ec44c58272) (w 0x1ca436d85f104d6 0x154c46088ab0636 0x1fc40e887f70a8e 0x147425f81350956)) (q (w 0x1f9c1e9837f028a 0x1fa407e801f0002 0x22d207ec35700b6 0x3f63f680fd07ba) (w 0x51407e86cd12dd 0x12fc3f687f100b6 0x16e00087e7003e 0xf6419385ab0a79)))))) (q (q (q (q (q (w 0x142c262857507ba 0x1d2436e89db0dde 0x1fd428d88ab14fe 0x128425288bf06d6) (w 0x1f9c09a84ab0fda 0x16c3f9801f0002 0x5161c48a9081fb 0x142c4e983dd08fd)) (q (w 0x29fc36e89db1342 0x5143fa851b1156 0x12fc09a84ab0fda 0x147c00087e7003e) (w 0x3f607e805b0fe6 0x43f384ab0289 0x16c28f84bf003e 0x11ac1074145826a))) (q (q (w 0x280457c81d18fd2 0x180c3f287ef08fe 0x146c3318427090e 0x226c57c420f8246) (w 0x18541d8832486af 0x17041ed85c906be 0x2bec1ab8403093e 0x1fbc10781d10fe2)) (q (w 0x121c30187ed0fca 0x198c47a80fd084e 0x276c4e984c50246 0x29fc4d084bf0a36) (w 0x5143fa81350956 0x1f9c00f805b0fe6 0x16c4184401f8002 0x1cb4349850b0bee)))) (q (q (q (w 0x23543a488ab0dc2 0x3f6359870280b7 0x3f43fa851d15ad 0x1e5400f85010956) (w 0x4d425887eb0982 0x1fe400087e70fda 0x1fcc07e8378828b 0x12ac00087e7028a)) (q (w 0x12c43f584bd0976 0x4d43fc84c10f2a 0x102422840fd8fda 0xd14566849a828b) (w 0x7461eb83d906d6 0xd14245844f0fd1 0x1b2c1ec81d1064e 0x13fc46a8a950da6))) (q (q (w 0x1f9c3f6801f026a 0x2cda0e8c7eb0002 0x18142e2420f868a 0x83c3f4841f0812) (w 0x1dd43f1826501ba 0x1d244bd81810fc2 0xfcc1fb83250956 0x1fac259879503a2)) (q (w 0x1fb400f87f1026a 0xc5a107c0010fce 0x172457643178d06 0x113c06c85c506b2) (w 0x22ac365897b0e1a 0x5b206cc8d50e92 0x102406c4357825e 0x1f8c4f682650fd2))))) (q (q (q (q (w 0x83c0c087e10eea 0x140427f87e50fde 0x14d425584ad095e 0x7441f983f7064a) (w 0x7c07e81350fd6 0x1fc400087e70fda 0x3663f6801f1322 0x2bc05681f30a2d)) (q (w 0x2804037815503a3 0xd66204844e841f 0xeac1d681d10c35 0xd1c4b289ed064a) (w 0x83c1ac87e90676 0x1fc41eb83d9064e 0x12ac0c08775152a 0x12cc3ca84ff02de))) (q (q (w 0x1fb400f80fd026a 0x235436580010fce 0x1fdc4dc89d083a3 0x13fc3f987f10c6e) (w 0xc943a4872d003e 0x3640e883f307ee 0x1fac09a80fd0fda 0x26443f880010fce)) (q (w 0x259206cc7ed003e 0x129c07a80fd8716 0x5bc099816d06de 0x43f381810eea) (w 0x7c09a84ab01b2 0x1fb400f8a950fda 0x5ec3ca80010fce 0x145200fc7ed003e)))) (q (q (q (w 0x1f9c10680d9923e 0x24a209ac7f10002 0x4d400f41d18b96 0x83e00f8189026b) (w 0x1bdc4e28b730fed 0x1bbc49f85810fea 0x1fac25c874914fe 0x147c54d87950ff2)) (q (w 0x83c27583a9120a 0x1fc4106891f0a1e 0xdbe00087e7003e 0x1b643fb8479141d) (w 0x2a5c1e98a9b0e76 0x143c27583a90632 0x1f9c3f8820d123e 0x12e409a89610002))) (q (q (w 0xdbc3ca87f90fd6 0x1fda09ac20f003e 0x127422d436f8e66 0x83448f833b07a6) (w 0x1cbc3f880010fce 0x1cea1bcc01f0992 0x1e5428f81e305d2 0x143c1bc84ab041e)) (q (w 0x1f9c3f8820d123e 0x1fe409a801f0002 0x78c55e836e83c7 0x247c28784c90e5e) (w 0x43f387f1041a 0x1fa209ac01f026a 0x12ac3f5837115b6 0x143c2708795120e))))))) (q (q (q (q (q (q (w 0x1f9c3f8820d123e 0x78e09a801f0002 0x78c107c4cb0a1d 0x1fc4106891f026a) (w 0x600087e7003e 0xc9200fc5df0bf9 0x18d41664135886a 0x17642eb873e83c7)) (q (w 0x25b42a985b8841b 0xac06481a286df 0x11e61a3846086f3 0x11fe31386610421) (w 0x2032245c12f0f69 0xf4425444bb8b1e 0x203a25fc41908c6 0x3ec3bb44c58562))) (q (q (w 0x13ec407893b0902 0x141e37388e289fb 0xe5228bc2e91021 0xf6a2bac3db07e6) (w 0x15f65038347093e 0x16ae2ad855d0e7d 0x16aa245c1310915 0x18cc4fd45b18bb2)) (q (w 0xab417183048baf 0x91c12486268bb3 0xb644738b608bcb 0x137c26d83248be3) (w 0xc12331c50f0c0b 0x27c2155c2d30556 0x9240d546b389c6 0x343da4247848e)))) (q (q (q (w 0x1e5a366c809001e 0x137e26f84dd0a2e 0x128228bc0090d99 0x1862366c4a70196) (w 0x202428b46d985de 0x2bc0f98a748a2f 0x155445146df815a 0x55406181588dcf)) (q (w 0x8b4117861a8de3 0x54c11880788def 0xcf4192407982a2 0x1c4a381c9090463) (w 0x14742a8471181ca 0x1c7628f8aca8e27 0x1c8e1a3808d07b1 0x17e2393c4cf0949))) (q (q (w 0x9942e147339692 0x12362468a0e8e6b 0x16342db473b8676 0x17044c682948e87) (w 0x17e42ff85c90532 0x116c1bc84608e9b 0x27ec10388d08f27 0x1e8416f89be8f5f)) (q (w 0x265c4348aad099e 0x1f4e15089ca8f63 0x1f4a3f2c5cb11d5 0xa8449547ef85ae) (w 0x225e49683088fe7 0x16ea450c1010f91 0x16ee25484a7085e 0xc12451c97f07b1))))) (q (q (q (q (w 0xb5c15088af925a 0x234610d899a917b 0x277a46bc58f137d 0x239e4cb813b0272) (w 0x23de12a85d716c1 0x22ba495c2650fe5 0xa8444b48af936a 0x40407f87c4912f)) (q (w 0x15440f781d6925b 0xd1423049318a8e 0x257646d8997126f 0x91c13181c90c51) (w 0xc241558293052a 0x15ec380869b0d06 0xdac1c68861040e 0xf6c28c81810542))) (q (q (w 0x5ac4988781008e 0x39408080fb125a 0xd14401881912ba 0x1fac42c88db132e) (w 0x91e41687c310b6 0x1a4c49387410529 0x1e040c082a10612 0x200c0e5824d166e)) (q (w 0x1c0613282908557 0x1d061848693124e 0x25be126895d8396 0x1f14071813102d9) (w 0x10c40628287121a 0x1e0407d8b15023a 0x200c14c82a10bfa 0x91c4d782ab068e)))) (q (q (q (w 0x265c46d88590fd6 0x32c09887c492ef 0x23c07d8b1502da 0x5ec3b087810f3e) (w 0x218a4bfc1830302 0x25fc4b782a312ee 0x200c40c82ab068e 0x1fac42c88db132e)) (q (w 0x1e02123c247135e 0x81c11e496f8302 0x8f434382cc92ef 0xb5c0bb83068d0f) (w 0x260606a811c92ff 0x201414c82a10f06 0x1a4c4bf87a10e02 0x90433888a70c62))) (q (q (w 0x236c07f881b100a 0x23c3b1824b00f6 0x91c27687ed132e 0x72c35a886a8ce3) (w 0x20143f689970ce2 0x19c646d824709da 0x19c40b680cb08bd 0x1f22338c8db01fe)) (q (w 0x26361ec8a01068e 0xc940bb83f30ec5 0x288414c843112ba 0x1bb444e85530bfe) (w 0x1fb40e583dd064e 0x4c43d0845f0a6a 0x93440d892514aa 0x24340b6898d11ca)))))) (q (q (q (q (q (w 0x1fb446d89970ce2 0x263612384ed100a 0x29544c6834510d5 0x236c4cb84790f92) (w 0x2636338824709da 0x1d8c4c8c17d1149 0xc941c183d707e6 0x238c31b88709367)) (q (w 0x257244ec24d113a 0x26e6150824b02fa 0x1a4c2a0889d1365 0xa5434089271172) (w 0xd1419d89af0396 0x1fb44cb8925064e 0x1f24072890d1036 0x1e0c15086710202))) (q (q (w 0x201446d898d01f6 0x16e244ec24709da 0x154c2bd89db0e1e 0x21ac498854f0a32) (w 0x93450581c10396 0xdac1c6886d040e 0x22741ec83db07ba 0x3ec3e487830542)) (q (w 0x24344c680e50202 0x1fb4402881b0ce2 0x265c46d824709da 0x1f2404986e4848f) (w 0xe242dd813b0272 0x4ec4d6467190d2 0xd241e585bb0dcb 0x1f2244ec869048e)))) (q (q (q (w 0xf340b680f901ea 0x21a412385bb0716 0x19c444e8712921b 0x91c0e5886b14d6) (w 0x1c4e40287ed0382 0xcf41da84170649 0x29642c384a70952 0x7f4103886d0712)) (q (w 0x14dc267489d90d2 0xb6428c815310e2 0x99416485c705a2 0x21a41238403018a) (w 0x263628c857a924b 0xe241e8886d0aa2 0x1e8449284a906d6 0x276c4d0869312fe))) (q (q (w 0x8fc33788a711ea 0x245c125881b113a 0x1ec04780930ec6 0x21ac0e083bb048e) (w 0x1c4c3f688050396 0x249613287d2913b 0x2ab43d0895b02e6 0x3243c184a50e4e)) (q (w 0xe2c40d87c901ea 0xf5c0728349067a 0x91c44e816d07b2 0x20140e5886b10d2) (w 0x25e244ec7130fda 0x227437289ad8126 0x91c0e5886b0e26 0x8f2389c8050fda))))) (q (q (q (q (w 0x1a2c487889d849a 0xe244368207059a 0x48c38987ed151a 0x206c09987a105ae) (w 0x21ba345c2470dca 0x14644358a2112c6 0xe242c58671073e 0x21a40fe820710da)) (q (w 0xc9434383dd0fda 0x5dc3b183f307ee 0xb5c345824d0d0a 0x48c099881b0f42) (w 0x20143f68869048e 0xd942ff439f8e26 0xa843c1890d0ce3 0xe7c40282991286))) (q (q (w 0xa5403d8ac88d0f 0x1a2e45389270482 0x5b43e480f901c1 0xf340628433050e) (w 0x129c0a986190716 0x21c43d084d7094a 0xc0c47182d105ae 0x934343868b0d26)) (q (w 0x1c4c40287ed048e 0x8d413543cd873e 0x129c0aa861b0712 0x21c43d0890909ae) (w 0xc0c47182d105ae 0x1f22343c39f048e 0xf5c07c80f50716 0x1e82484c24702da)))) (q (q (q (w 0x1d8c48b897f1302 0x2424047809302d6 0x1a1c14c82a10f06 0xf341cf88050776) (w 0x1ec48487828d0f 0x229c34582410542 0x20143f686870d26 0x9341e6839f0e26)) (q (w 0x1f221cfc81b0fda 0x2464045808712a6 0x14644eb43cd82d6 0x1a1e254858b0806) (w 0x1a1c02f85950129 0x8fc0fe820710da 0x1a4c43588a70e8a 0xa840be83091316))) (q (q (w 0x1ec40d89bb1232 0xf343b1824b02d6 0x27644df468b8fda 0x246401488d88e27) (w 0x91c1cf868b0f06 0xd8450789429213 0x135c4df8b3711c6 0x21a44bf87a1155a)) (q (w 0x1fb4125881b1232 0x1a1c1038a4e921b 0x229c3a2823f1303 0x12a4217890d0d26) (w 0x25402f805d094e 0x92c34587831212 0x91c03d83cd0ec6 0x206c1cf89bb0fda)))))))) (q (q (q (q (q (q (q (w 0x1a1c0fe867e879b 0x279c28d886d071e 0x26842e385191262 0x116413282930cfa) (w 0x277c072881b0806 0x1e0c150810101fe 0x19fe4dd891901f6 0x1ec443583411261)) (q (w 0x23d42bd82c90a36 0xa4c340867d0dfe 0x26ec48c851d04ca 0x206c3f68a4f040e) (w 0x12a4252836b071e 0x1e0c4ef82a10cfe 0x39408080fb01fe 0x246412383cd02da))) (q (q (w 0x24621e6c39f1376 0xd2c2a8467d88be 0x19fe0e081cb10d6 0xa4414c85fd1285) (w 0x171428c85c90cfe 0x1a24318897b0b8e 0x19f420182650596 0x239c0b387a105ae)) (q (w 0x206c1e681230266 0x24643f682471376 0x1adc2c0439f873e 0x1bec2bc43cd8b16) (w 0x81c16b88ac8cfb 0x20e401484608d03 0x1a1e1cf84f109de 0x211c16b84d70f35)))) (q (q (q (w 0x1a2612589a3115a 0xed428f8b330649 0x81c52785870b16 0x1d7425381830d12) (w 0x1ef4043805f00ba 0x1ec12384130832 0x1f9c2778839107e 0xe7c2788169102a)) (q (w 0x13c441c845f0d0e 0x1fca0b4c39f09de 0x5ac0b446878496 0x1dfc07f877282d3) (w 0x1a2e1a285508d13 0x440d1898b0d4e 0x1ec2d487c10352 0x16a6049808f0122))) (q (q (w 0x118408f833b0085 0xe7c0c185a90532 0x1f040d6808f0022 0x2443da80910126) (w 0x1dcc0b581690126 0x1ade0b480930122 0x1d144298a850b8d 0x268c34981fd040e)) (q (w 0x46a37dc24b16c2 0x1bec42b84cf06c6 0x12a420180c504ca 0x213c03d83d10d9a) (w 0xd9c08d43639002 0x1a043ce43d187a6 0x12741c4807910a6 0x92c427832507a2))))) (q (q (q (q (w 0xf4620b80c50ebe 0xc641bf85bb07a5 0xb5c26b879c8d03 0x81c4d188ad10ae) (w 0x12a4252838910a6 0x1a041e846fb8496 0x60c37d877f06c6 0x2474427875f12a2)) (q (w 0x91c35b8139097e 0x24403d839f09de 0xd8e0b58169011e 0x171c1038205151d) (w 0x229c3a28265047e 0xc2420181c90d26 0x1a3437d89111316 0x20044a8817f0496))) (q (q (w 0x24743df882b0ebe 0x91c0598139097e 0x23c03d839f09de 0xd8c082816b02d2) (w 0x1ed415085a887a3 0x440bf80930122 0x23c049836307a2 0x5a61cf81690122)) (q (w 0x2c5408e841301c5 0x5fe14c82a10ee6 0x6c40bf817b13a9 0x5fe3da87b90d56) (w 0x47a1b1c9d51375 0xa843be84610046 0x1e6c0bd83630532 0x5fc2be89bb102a)))) (q (q (q (w 0x4cc091839f09e2 0x5a4123816d0276 0x10e414380e282ff 0x24d4346811d0bfa) (w 0x91c0b681330532 0x27541cf84ef1002 0x20044a8879d02f6 0x5b4091813302fe)) (q (w 0x5a41cf84ef048e 0x154437c898c82ff 0x72c18288510d26 0x254410388bd05ae) (w 0x214c1b581750fd2 0x246412383db0712 0xd8e0b4839f09de 0xf461cf84ef0d19))) (q (q (w 0x214444881cb1415 0x12fe3f483f714d6 0x10cc0a982d11249 0x12fc5568325094a) (w 0xe240c08853040e 0xf641ed868112a2 0xf441b1879d0266 0x3e4015802d0efe)) (q (w 0x24640728169048e 0xe7c27787e9109e 0xf5c1af85ba86c7 0xe2c09d83d187b6) (w 0x23a41b18800897f 0x91c48c884f097e 0x5fc0b4839f09de 0xa5428d89dc86c7)))))) (q (q (q (q (q (w 0x72c3dc82a1040e 0xe2435386bf0f6a 0x6a41ed855106d6 0x1aaa2bec4bf0346) (w 0x12940c088bd155a 0x1a9c0e581670f72 0x15f41a2833b08b2 0x13bc07d868901ca)) (q (w 0x259408084bf0f6a 0x12a225fc101097e 0x15f61c5813b129a 0x4042be87cf097d) (w 0x211c26b8154897f 0xb4416c875d00de 0x1fbc3e986870f36 0x1df440a818104ca))) (q (q (w 0x1f9c3de88e71376 0xd8c07d8101097e 0x13c4123817f01ca 0x215a0bfc169073e) (w 0x1f4c3ce82d909ae 0x12940c082650fde 0x3244a888010efe 0x5b407280ff01ea)) (q (w 0x91c0b4817f0272 0x24c20b4c39f09de 0x9343f6417f868a 0x7340e2899a848f) (w 0xe7e0ae816886c7 0x171225fc51b0b81 0x16342c3457d92fa 0x1264307836b0b53)))) (q (q (q (w 0x17c4367893f03fa 0x49c43686930d2a 0x206c4ad88f116c2 0x21c4123816902de) (w 0x100c4b888590f42 0x17c60b081688933 0x118224cc49908be 0x21a422f84130e76)) (q (w 0x172455385b48d03 0x16642ff85fd0aa6 0xa9414e862d05d6 0x250434080fb0f06) (w 0x91c3e388670532 0xeec24384f910e2 0x257440d429d887a 0xa743f6816902de))) (q (q (w 0x12643d082470a6a 0x1e0c4dc8762853b 0xa7440d8185030e 0xa760b487ed100a) (w 0x206441284130919 0x15042aa895d103e 0x117c23083270676 0xa7427685350396)) (q (w 0xc24349889902c2 0xa960b4816f1122 0xe2c28f8ae10fe9 0xfbc4b288f70b6e) (w 0x1d5c23c845f0832 0xa943fc87eb0fc6 0x2244184869912da 0xa74276853502de))))) (q (q (q (q (w 0x1fd2152c16902c2 0x104c20c89f3067e 0x1fac4b084c108be 0x150a175c7950ff2) (w 0x18f4001830d0626 0x12c05b8015010a 0x90414a8291033a 0x24fc17581cb047a)) (q (w 0x1a5445389271132 0x25c1dd83090d26 0x1fe455482ea8007 0x61c001824d0f2a) (w 0xa74276816f054a 0xf6a001c16902c2 0xe2c04bc3d704b6 0x117c20c84790ee6))) (q (q (w 0x2cda12dc7810f0e 0x25c1bf83250676 0xbae4b5887c854b 0xa9622f84130549) (w 0x218c1f78a1d0815 0xa9443288190ec2 0x96c0c5889105d6 0xc14c82a10546)) (q (w 0xe7c0b4816f02c2 0xcd2001c29d09da 0x225a175c30d06fa 0xe2c3da4335849a) (w 0x117c23c80970832 0x202440185f1067f 0xe7c14e84ed0006 0x584404833e8007)))) (q (q (q (w 0x5a440284ed1006 0x93c4b1429d873e 0xdf633b823c867f 0x12663b184ed0ec1) (w 0x13e63c184ed0f01 0x11e422f84190f71 0x5bc15087408c7b 0x2454152463d8c7a)) (q (w 0x1c0440f42a5830a 0xe2c3498097124e 0x96c150863d0612 0x96e0b78487054a) (w 0x5a40b7895d1031 0x156401a81e8854b 0x97431d8627010a 0x206c312862103fe))) (q (q (w 0xa94276882f10ce 0x904148819d0096 0x1a644538927047a 0xc2407380e90d26) (w 0x5a40b782a1066a 0xd612681cb0776 0x191414f80f30529 0x97431286290356)) (q (w 0x7fc102807d04c6 0x22dc11e82410596 0x49c34988a7124e 0x206c3d082d712fe) (w 0x13b441788670f8e 0x218c50e86ec83d3 0xfbc14c82a3064e 0x7a442c82a50556))))))) (q (q (q (q (q (q (w 0x13e40c2818b0932 0x72c126825b006a 0xa74001843d02d2 0x3f2001c39f0be2) (w 0x1fac22f80970832 0x1fb43f884ed08f2 0xe1cf85f10006 0xc9435381a30a6d)) (q (w 0xe241bf838b0a3a 0x117c04b84130832 0x1cf443a403588f2 0xd204bc52d0a5e) (w 0xe7c0b4809702c2 0x93455f40358006 0x253c1c6851c81fb 0xd14080893101fe))) (q (q (w 0xc01a89af13fa 0xd44d7834508c2 0x19b411e40038006 0xc4c292899a806b) (w 0x20fc278886883d3 0xa761b0846084b7 0xa9614c85ff1379 0xaae34989270521)) (q (w 0x1d1411e81fd1301 0x5745288997114e 0x26ea1cfc9bb02d2 0x15244f342a5854a) (w 0x171c0e081cb0a32 0x1a4c49387450522 0x5a40b782a50612 0x26ec40d826514a2)))) (q (q (q (w 0x2d841688712854b 0x268434982c90b8a 0x8f433788a711ea 0x1474527867f040e) (w 0xc941c3838513be 0x29440b782a5053a 0x99424e84130806 0x5a412d845f1036)) (q (w 0xb2224cc9bb132e 0x22dc276c2910472 0xb5c1828693124e 0x61c3c187a10542) (w 0x126412587630316 0x29440b7881b04ca 0x1e6a24cc1691376 0xc1c16b877d030a))) (q (q (w 0x13e6126816f01fa 0x81c2c68583149d 0xfbc16485b703fa 0x62c3cd875d05ae) (w 0x29441268169030a 0x235c527463d89e2 0x16342538581099e 0xc942da87bd070e)) (q (w 0x154429b85530696 0x7040e589e70a92 0x18f43be82a10522 0x1d144b685c70a32) (w 0x1a4c34c8927116e 0x13c440a826509f2 0x117c20984031376 0x265c0b4815d04b6))))) (q (q (q (q (w 0x13e60018a51049a 0x197c2e381cb037d 0x25143a2839f1236 0x174434983bf07c2) (w 0x1e841cc840b11d6 0x2ab419289bf060e 0xa7425584cf0f62 0xa9413284a70aa6)) (q (w 0x219c40d883d0932 0x104c12684f9105e 0x5744dd845f0806 0x29444cb816902de) (w 0x265c4a9800304b6 0x2ac2001c5f10006 0x172c2f9425b8c26 0xe7e1258b60854b))) (q (q (w 0xe0b481630005 0x16a42db43bf923a 0x214c4b689cd0933 0x268c47b869903fa) (w 0xc0b4816f073e 0xfbc27783bf049e 0x31414380e0873f 0x1bec30e81570862)) (q (w 0x61426b858d00d2 0x1e742bc809d0266 0xb4416b89db0c86 0x8fc456866f0cea) (w 0xdac1c48853040e 0x135c253406982de 0x1264429409d8266 0x1a640fe820712da)))) (q (q (q (w 0x1e7416b897f115a 0xe7c42b8069013a 0x24640b4816f12a2 0x93c277800311b6) (w 0x106a034c3ef077e 0x16da0abc4a7085e 0xf5c1cfc58d07ba 0x25b442989cd0b0e)) (q (w 0x22b434c81fd040e 0x5a40b782d7060e 0xefc12680031232 0x23c0c3879d102e) (w 0x24640b480690ebe 0x40a034c4ef0006 0x2a3224cc0050016 0x214c4e68587073e))) (q (q (w 0x25b416681fd040e 0xc1c3498699116e 0x4e43ce88e905ae 0x5bc09181330276) (w 0x9344a888db1232 0xc0b483bf09de 0x24644e683d0873f 0x214227cc00311b6)) (q (w 0x146429c85530a9a 0x8f42bd85b90382 0x1a6445386f912da 0x17fc42a454d8d26) (w 0x1dfc20082b106ca 0xa643ce8185030e 0x1534183830905ae 0x81c0b783dd0796)))))) (q (q (q (q (q (w 0x1ec1cf84f910a6 0x9344a8884f00d2 0xdac0b483bf09de 0xc46d891906fe) (w 0x1c0c20b88e88803 0x12944dc885112f2 0x61c26b877f0ebe 0xb643ce8857030a)) (q (w 0x105e400884f05ae 0x2ec12e859303d1 0x5c0e181e98092 0xb3416485790af6) (w 0x229c45b86f9047a 0x200420b83070d26 0xdac1c5840107b2 0x236c48c816f07a2))) (q (q (w 0x13e442982070f7e 0x213c034807b073e 0xefc277824d12a2 0x2012034c00302d2) (w 0xefc0b4816f01fa 0x278c2bc439f80d2 0x81c1cf86930df2 0x1e0c1b5838910da)) (q (w 0x21c40c284d7013a 0x5a416b82d90f42 0x1a41df88db1232 0x12a21cfc2d10006) (w 0x994317415782ae 0x13e409186848803 0x904103807b10da 0x229c43483bf047a)))) (q (q (q (w 0x1a412383070d26 0x105e1cf816902de 0xb342bd81e90af1 0x22dc37c823f0592) (w 0x7240e18207114e 0x105c1b5886d0d26 0x5741e884f9060e 0x5a40b7880502c6)) (q (w 0xefc00188db1232 0x1a412387c710d2 0xe0018951073e 0x742034c1cb10d5) (w 0xb6c164416985d2 0x3b444b41e984ba 0x1d84524824b048f 0xc0b7818f031a))) (q (q (w 0x5f4123425d89e6 0xb3626d891e848f 0xc16dc5130a2a 0x3d407c87c4873f) (w 0x47406e80d8877f 0x290220bc3bf0006 0x1ec0b6812312aa 0x1a4c45388b70482)) (q (w 0x1e7c0bb82e9060e 0x240c43283bf082e 0x248c00182470f02 0x13e612e84f31076) (w 0xc2a6c3f90a29 0x13e42a687608b53 0x974279883b0006 0x92c2d4876089f3))))) (q (q (q (q (w 0x974279883b09f2 0x29240be80fc84bb 0x248c4bf879f082e 0x47220bc24f1076) (w 0x3b40b687810186 0x35a061c4f301ca 0xa4c1508781077e 0xd2451382650186)) (q (w 0x16e42a9854f079e 0x1a4c34c892712da 0x1d841278a41082e 0xc1ee83f9123e) (w 0x29140e084f31246 0x30e41d825d0396 0x17d417184670b55 0x35e2ad820d0c1a))) (q (q (w 0x30e00180c30a29 0x1cfa106c47503a1 0xde261810f006e 0x216c01b84730e7d) (w 0x130c279882d0f86 0x16d201bcb090c1a 0x17242fd83bf8aa6 0x218c12f80370c16)) (q (w 0x1fcc27982e9041a 0x192434a893f01da 0xc2434c896d0d2e 0x114a01bc24b0542) (w 0x154c2a783270b7e 0x83623a85f50bee 0x158c48385890b71 0x83443185ff0aa6)))) (q (q (q (w 0x3b43f984f31246 0x1a5c39686930d8a 0xa84184869912da 0x5bc001818d1492) (w 0x83401b8864841b 0x1e7c3b08a490496 0x5bc0c4818f031a 0x72c0e18a450186)) (q (w 0x13cc001825d0382 0xa01bc4f31006 0x172c43240c39206 0x16e42ae80d6841b) (w 0x144c1ee84ab0c1e 0x24fc396896d0a2a 0xc0c34a86970d32 0x21943b082d90496))) (q (q (w 0xc43189030b52 0x1f0c42d883b1246 0xdc14c84f3105a 0x144c00140d79482) (w 0x17e41b7869884bb 0x247c126843511c6 0x219412e851507ba 0xc52080d70186)) (q (w 0xa64279883b1246 0x9943f74037806e 0x248452080ed0187 0x13cc0c4879f02de) (w 0xdc001818d1492 0x35e0768802806f 0x16dc310859b0c4d 0xfa401980d1019e))))))))) (q (q (q (q (q (q (q (q (w 0xce4cc810f021a 0x436001818d0579 0x1f0c42d80d70065 0xa6402384f3105a) (w 0x1b41f480a086df 0x3ac20bc62b0d52 0x44408780d3019e 0x216c1b781e70abe)) (q (w 0x11c279882d0f86 0x1f420b40eb8532 0x77c0858241019e 0xb840a140cf83ce) (w 0xe942cd81070c9e 0x1b41f485b70142 0x33c2b086f30caa 0x3ac2348473088e))) (q (q (w 0x216c29a810d0bce 0xdc023882d0f86 0x63452481890f3e 0x1a543268693114e) (w 0x19044b686970c92 0x5bc14c83090d32 0x13cc0c787610496 0xfd41a8406d8006)) (q (w 0xe3400183d707b6 0x164c11240a1800a 0x92c172820100d6 0x90400d810a80d7) (w 0x2ec04c809b0c56 0xb8413c81430282 0x1a4c453862d01a2 0x1a5c32486950c9a)))) (q (q (q (w 0xca04cc24b0612 0x34c234842d0892 0x172425580990d52 0x1d3c1f485f90a1e) (w 0x20b43e1885b0b6e 0x19240c68a49008e 0x1ac34c896d0d2e 0xdc04880a110c2)) (q (w 0x5bc18486951076 0x1e7c0c787610496 0x1ae27980030312 0x266224843f1331) (w 0x164404c8a1b097d 0x218c050886100d6 0x29142aa85590aae 0x20b43e1885b00da))) (q (q (w 0x1e7c01b8091008e 0x1d140c68a490312 0xc2434b86490d26 0x1d84125816f0532) (w 0xc41d818f09e6 0x1134222899880d7 0x28428d886080db 0x20ec04885350a7a)) (q (w 0x26e483850e8133 0xe34430858f11f2 0xc1ec83d7067a 0x33e41d80911246) (w 0x1b406780991489 0x16d42dc83dd07d2 0x20b43e1885b00d6 0x6243cf8037008e))))) (q (q (q (q (w 0x1a4c44c818d1492 0x1a644b686970c92 0x92c0b782990612 0xc279818f0ec2) (w 0x1644036809880d7 0x20b43e1885b0b6a 0x6243cf804700db 0x1a4c44c818d1492)) (q (w 0x1a644b686970c92 0x92c0b782990612 0x154c001818f0ec2 0x284279886100d6) (w 0x14d441d80370122 0xefc55a80ce8133 0x154c04c8a45019f 0xc2434c896d00d6))) (q (q (w 0x92c0b780370532 0xc279818f0ec2 0x2662a980ce80d7 0x218402384f300d9) (w 0x25b404c8a450142 0x1a5c34c88990c92 0xdc04883090d26 0x6243cf816f1076)) (q (w 0x1d84125818d1492 0x154c00184f3031e 0x2661b0835080db 0x184c2ef82370019) (w 0xc9427585670c22 0xf541c1806500b2 0x248c28785fd086a 0x264001883b0122)))) (q (q (q (w 0x163c3054099800a 0x21942e4893f05d2 0x16e431b8a210e1e 0x2641ee891f07ea) (w 0x248c050886104b2 0x1e7c0c7883b0122 0x26600185530312 0x177434d871910c9)) (q (w 0x247c2dc85fd0e2a 0x286001816f07ba 0xc942fe84350a1d 0x158c05083d70706) (w 0x1b415888630132 0xdc04889230aa6 0x29240c4879f1076 0x63c3b0824b031a))) (q (q (w 0x1b6035800309e6 0x1ae036806b0bfd 0x216c06b82b30065 0x11c279882d0f86) (w 0x6243cf803708ea 0x1a5c34c896d0c92 0x1d84125816f0612 0x1ac43182b1031e)) (q (w 0xc0c68a4909e6 0x1ae2d4883a8067 0x29041ee817711ed 0x21941c688610a2a) (w 0x20ec00189231206 0x218a036c06b0ec2 0x17e4307860d0b62 0x102c34a8553127e)))))) (q (q (q (q (q (w 0x290416f817712fe 0x10d441687c310b6 0x240c43285130956 0xf740358761049e) (w 0x20ec001891f0842 0x13cc03683d71246 0xcc41d80370122 0x14541668a1680d7)) (q (w 0x1ac3cf813102da 0xc01b80910066 0xce279883b1246 0xde15884750dcd) (w 0x162a019c033148d 0x16e2035c5830756 0x1a4402406d87ca 0x2661c289fe80d3))) (q (q (w 0x16d2050c3e30789 0x1c6c32b40cf849a 0x1ee206bc2d901a7 0x3c40f800d0012) (w 0x12e418589f281d7 0xd32083c2e902ee 0xc6c20e410b8a6e 0xf0a086c461069e)) (q (w 0x1054192410f86e6 0x5062e5876c8223 0x50e2898a3509d5 0x10120efc51b1015) (w 0x144a0f3c37506da 0xaac18142018956 0xfec1fe8324844b 0x241c26784e88557)))) (q (q (q (w 0xace21a8b1b075e 0xb361c78137094d 0x16d216fc2f10c2d 0xc2e12682e58aaa) (w 0x186a1a6c03d0235 0x171a159c6170566 0x17740fc435192f6 0xefe2ef861486df)) (q (w 0xd3a1fdc93f0d8d 0xd3e20e8957000e 0xf5a202c2070aed 0x6e417c440b8712) (w 0xa8456142f785ee 0x22ec30f42f98302 0x11d43bc44178a36 0x11d43bb442d904a))) (q (q (w 0xd942b5443f901e 0x11b423a8782888b 0x1e34237886e8893 0x12043bf44498892) (w 0xd9409a444d9096 0x4d628a8a350a26 0x114e18d831f07fd 0x119e3998a0f0a1e)) (q (w 0x1126224844d10a9 0x10a226c4310839 0xd842ff446986ce 0x17fc224446f88b6) (w 0x14cc29785f888e7 0xc34194839c8903 0x167c30d439d8a4e 0x13a61f187fe8973))))) (q (q (q (q (w 0x144a27cc1fd0b0d 0x36c090455f899a 0x17f421a85128acf 0x9f40b3814e8b13) (w 0x159e06d85670236 0x166e07a80f90f69 0x96a019c43d0065 0x13cc0a2425b886a)) (q (w 0x16a62778b40828b 0x30a2d5c3230c6d 0x14bc09a40c382e6 0xe76196839c826b) (w 0x1cfa2b3c1850acd 0x66c1b145b18a52 0x13be277856e86c7 0x2821acc4f306b1))) (q (q (w 0x13c45a240a189e2 0x13ce27a8a6489e3 0x227a083c255020d 0x207c075456f85ae) (w 0x17c6174898681d7 0x146c29f4611904e 0x18be1c483d08c3b 0x18de2c9859111fd)) (q (w 0xe4231ec32d0a81 0x24fc4f94643874e 0x152429b856a8c8b 0x221c2aa888c8ad7) (w 0x160403282148c93 0x108c2b0464d8b06 0x1d8c1f2883c8847 0x160c03585a68c9f)))) (q (q (q (w 0x42e08585508cab 0x188e002838d0c45 0x1702336c5cb10ad 0x11ec17545c18812) (w 0x21f42e5888085d7 0x3400781a88cdf 0x68a33ac52d0012 0x194c347467f801e)) (q (w 0x1a162a986008d03 0x17ca21fc43f1001 0x26944fd46878aaa 0x4fc354468d93e6) (w 0x1a3e3a38982827f 0x292235bc16f0a29 0x247c480842f1572 0x1dca362c0030f0e))) (q (q (w 0xd141ec80910d6a 0xf62367c6c5135a 0xc9419e86e793ea 0x1b3c52484c70992) (w 0x1b1600187870d8a 0x163c17482550fb5 0x14540b7818f0ea2 0x1dbc25583890f16)) (q (w 0xc265878f099a 0x2dc42c7878a8d9f 0x1a5449f860f0b1a 0x92c456830703fa) (w 0x1d4428a816f05d2 0xf5c3ba807b011e 0x1dbc36284ab0d9e 0xc265878f099a))))))) (q (q (q (q (q (q (w 0xf5c1d489f88d9f 0x1454001816302c2 0x1b3c52480030f0e 0xba412a8ad08d9f) (w 0x1e342aa86ed82ee 0x1d443c78a210ede 0xfe4483843509b6 0x1b3c1ee83f5123e)) (q (w 0xc3c386c50f12 0x100c3f2878c8d8b 0x116c23387770ef2 0x12ac1af83650556) (w 0x131c19284cd0ede 0x13dc3bf87870992 0x28cc265878f0efa 0x1e2a233c0030d8a))) (q (q (w 0x7f4103851f0b16 0x1fc4d18341093a 0x5843a8846108be 0x1dd43bc816f031e) (w 0x132426383250a2a 0x1df427b877f0f0e 0x1b1451984cb0f1e 0x1a22233c4670006)) (q (w 0x1dca362c43d0202 0x243c3800d001e 0x29b430c46cf8f0e 0x100c2be82ce8de7) (w 0x15f625384a10246 0x1be600780090349 0x19f6103867d11b9 0x146c20286fd0b85)))) (q (q (q (w 0x1bee4838512880b 0x203237ec2651045 0x1f12381c7fb040e 0x1c4e35587c90966) (w 0x3400780090f91 0x1c6e00680108e33 0x1c0238cc8690e31 0xdf432b473b8396)) (q (w 0x203c0e5888486fb 0x8f402588d08e7f 0x93418347418482 0x1d3e13182968e8f) (w 0xedc2d34757816a 0x1e563188938876f 0x18623d8c26501ad 0x215c424879d09ae))) (q (q (w 0x17f409a85fe8f83 0x10a3e7c18d026b 0x222a021c3670152 0x7c412b47d391c6) (w 0x1f8e1518ac28fb7 0x14523f2c32d078d 0x88430547ed831a 0x176418281ab0bda)) (q (w 0x260c25e84ff0d4a 0x195c53f869b127e 0x1d52110c47d08ee 0x12c10842e385c6) (w 0x75225ec23d0482 0x75611e823f002e 0x53a00dc01b03a5 0x196c0ea41d380de))))) (q (q (q (q (w 0x19b439a41d58c4e 0x23604689788bb3 0x1b322f6c6ff0aed 0xe2c1bc47358712) (w 0x1fbe1c583d68eab 0x187a3fac2b50bf9 0x195a3fcc58f0bda 0x10442e341e383c6)) (q (w 0x136e26d82aa907f 0x1b8a428c5150a26 0xf9c09f48699486 0x109621285da827f) (w 0x6fa32dc65b0c4d 0x99440b48ad8dd6 0x4ac54448bb9002 0x234613286e2917b))) (q (q (w 0x2134415822114bd 0x141c42582d90f7e 0x1ec2110c00310ae 0x8823d8c853040e) (w 0xc42b85070492 0x205c3f48855126a 0x1e741c48b468443 0x12ac25884c11092)) (q (w 0x235e12685708493 0x1a0c13187570dc5 0x20c4cd47578cae 0xa7c14d820503fe) (w 0x19dc283823d0482 0xb640e587570cae 0xa6412688e291b7 0x92430685c90bfa)))) (q (q (q (w 0x28742dc424985b2 0x1c34283829907c6 0x92441c824d1156 0x22ac39c86570d36) (w 0xa2c11e424990ae 0x35c32b86770a0e 0x215c12487b08a0f 0x205c001884b0442)) (q (w 0x892110c7e91002 0x9260e582d904ca 0x2d437582050c55 0x25540df82c90392) (w 0x176413287011362 0x22dc3a287bf1056 0x238c1248693124e 0x1fa4400856d049a))) (q (q (w 0x215440b885705b2 0x22dc4d545d9926a 0x81c16c88e30d26 0x1764429824d0f63) (w 0x215c3f48801126a 0x1f43af45d9902e 0x9040d5854d0c52 0x19dc10281ff1072)) (q (w 0x195c3ab850711b6 0xb643df884d1056 0x1a14376407d8396 0x247c3af879d086a) (w 0xf74427854d073e 0x131c3388324873f 0x144c03e839f1076 0x1dfc0c68a350a2a)))))) (q (q (q (q (q (w 0xa6414f829b0542 0x93442b884f0492 0xb644d5880080fb 0x9264718693116e) (w 0x6ac0df85d30b85 0x2d431586290dd6 0x1c044d881c90386 0x8140ff895504ca)) (q (w 0x249c45b87450492 0x213441588e30d26 0x15b416c88010f7e 0xa843e7877e8493) (w 0x1f4124839f8532 0x1f642b8801049a 0x214c126839f0f61 0x200411085d900fa))) (q (q (w 0x1f640b88570fd2 0x88615381c30521 0x1cea069c20701a5 0x902124c6570d06) (w 0x18a400a82a7849a 0xa5c10281ff0356 0xa7c14d82650592 0x23d433b86830e76)) (q (w 0x20ac53f86570eae 0x72c00187bf109a 0xe7e3f488171002 0x205c38086830cad) (w 0xc0a283c0031002 0x1a6c16482398472 0x99453f865711ea 0x1fa440088170a0e)))) (q (q (q (w 0x171a283c9350006 0x6fc212c5c3084a 0x189c316865f0e4a 0xa7c342c29b0bb3) (w 0x1cec11c82908e77 0x1a6c34182c903fe 0x29fc32b88f51342 0x1efc426826501a6)) (q (w 0x180c3f48801102e 0x141c2f3800300fa 0x81445e4239873e 0x173405c84110c52) (w 0x29fc4d085c30b8e 0x60407e439f8d46 0x81c54480b501e6 0x191c32f839f037e))) (q (q (w 0x8840e481ab0c4e 0x1a7434d86830e02 0x20ac12482650cae 0x1fa440087bf109a) (w 0xb4c16a884b0006 0x24d442a88170472 0xc2c50c88e081e7 0x10ac47942218396)) (q (w 0x17242ed87c10852 0x5431480b90b8a 0x9043928205058a 0xbec0d5862d047a) (w 0x1c0414b829f05fa 0x268433b868304ca 0x20ac0e58a7f0cae 0xc30187bf109a))))) (q (q (q (q (w 0xb4c16a82d11096 0x1cea05cc5e705ae 0xb5414882fb12ee 0x135c4f1424984ca) (w 0x4ac02888490af2 0x2f410587c080a3 0x2a2402886290252 0x1c9421281bf040e)) (q (w 0x6ac313862d0cbe 0x1a0c12481c90386 0x195c4ed89a10cee 0x20ac05c826514fe) (w 0xc30187bf109a 0x1e7416982d505a2 0x8e407985e705ae 0x1f43f48801102e))) (q (q (w 0x6fc2e785c280a3 0x8f205cc6e90356 0x93411240f383fe 0x8e60e582650417) (w 0x99430d858d0441 0xb4416b879d09c2 0x18a405c42218472 0xb2405a820503fe)) (q (w 0x22dc3a282930596 0x9341818693124e 0x8843df884d1056 0x2e610581c30392) (w 0x1a4c105c24d0605 0x2e410382c9116e 0x14442a89351176 0x205c40087e900fa)))) (q (q (q (w 0x88627085108173 0x2e411cc2d70f3a 0x2e6028807d102e 0x171c2ea848f0821) (w 0x1ba436081bf0b86 0x7fc314862b0bb2 0xb2405a8207040a 0x1d1445589b112aa)) (q (w 0x7240e18927116e 0xc0c11286930396 0x1efc426882b04ca 0x1fa412685e70c06) (w 0x21a2112c2391002 0x144c27084cb1076 0xa843bf818d1206 0x213c1328239044a))) (q (q (w 0x14403e8801102e 0x1841e840518172 0x161a030c58b1392 0xb2203ec227045e) (w 0x9f430b40b9840e 0x28742da42258502 0x93444f42278b1a 0x8e614c85fe845f)) (q (w 0x146c53f89db0af5 0xc2e0cb85148493 0x1e5a0cbc1970a25 0xc9c2a7439f8546) (w 0x10a62e589868823 0xc36186831108ad 0x1d72176c68105d9 0x1dda247c3ef07c6)))))))) (q (q (q (q (q (w 0x1042262c9b5098a 0x3437c45078382 0x17562ef87f48b9b 0x24ca2edc8c70b71) (w 0x19b44c346478396 0xa8c3ac466d85d2 0x93454c46818ed6 0x1be603981548d47)) (q (w 0x1c6e004800f0e35 0x54237cc2f10df1 0x54a268c4d101ba 0x2222392c0db05de) (w 0xb5c3a9473b936e 0x1d7e12687e28eaf 0x1ec60bd81830ea5 0x17da31ec1cb0c79))) (q (q (w 0x46a3dfc2a308da 0x163c42147c1886e 0xe7e1cf87aa8f9f 0x1fa63ff82a31089) (w 0x1aaa3fac68d1019 0x21260068009001e 0x212e15b85650bf5 0x214e17882ef01d5)) (q (w 0x171a434c4d70c35 0x15ba45dc2650812 0x4ac314456f82f6 0x101c34f48bd8252) (w 0x1a7e2c78aa4880f 0x2092463c1cb0c39 0x1932343c8210d0e 0x1d9438d48db8a62)))) (q (q (q (w 0x55421b80e08e37 0xe241e64437829e 0x23a61f188b491cf 0x2ae452687551209) (w 0x25c39e88c1088a 0x11162b58535068a 0x15ae00680090cfd 0x155433fc8ab131d)) (q (w 0x178c2d28b628eab 0x1df22d2c6190c36 0x15542ed48c187c6 0x23ae0d2858a8bb7) (w 0x10a424c7a51091 0x8d41db40218042 0x8d607d86c48087 0x43a1dbc4f70fc9))) (q (q (w 0xc745b7410f89ea 0x108e29384228d8b 0x28a23f2c19110a1 0x8ac2e648f1833e) (w 0xda619383688457 0x1922479c42d102d 0xeda47cc67f14be 0xf943d748ff87ca)) (q (w 0xc36186882a8f5f 0x205e40b846d1035 0x11a628a84690241 0x1f3c1ee87ef0d7d) (w 0xb9403685b90b1e 0x7bc222406d8aaa 0x7be39e868b126e 0xaaa127c24f0f5d))))) (q (q (q (q (w 0xb944314445945a 0x205c41247af90be 0x34606882788fdf 0x1de213cc1a50ca9) (w 0x6440e946558302 0xd601a830683a7 0x1be40a982ef001d 0x35401d803d1636)) (q (w 0x205e0c8814e801f 0x171a415c4d70949 0xdea0cfc19f0342 0x43422f406580ca) (w 0xdee13e82f2821b 0x24260c181810ea1 0x101a486c17b0d55 0x27ac0014407881a))) (q (q (w 0x123454d82b29223 0x1e3a246c003064a 0x147a48ac88d006e 0xe244e383cd0692) (w 0x104c5574919800a 0x17da48dca8b08c2 0x2264396853d05d6 0xfa41f686930d2e)) (q (w 0x155412a8b0f114a 0x13d442042eb8562 0x13d43b043e990be 0x27a427a820c87db) (w 0x14b40dd88da841b 0x17de4ad80b88a7b 0x129a308c6110f31 0x256c4c34761870e)))) (q (q (q (w 0xac458748db8c22 0x26c001491d8aaa 0x22943ab875a8137 0x44422f4757860a) (w 0x2854250411193ee 0xc287891f0826 0x6e411985a49243 0x29bc20986db04d6)) (q (w 0x9ae36a80030996 0x236a25fc403097d 0x5f40a045a58562 0x1554158891d0be6) (w 0x1b6e219811a8dab 0x1b542f982550281 0x2522158c5550562 0xeac58f45f38276))) (q (q (w 0x13dc3be43ab863e 0x236e27b88448dab 0x1b141ff492590aa 0x1d8609d87609267) (w 0x1df43cd85cb1575 0x14427b8847108a 0xc0b7818d0312 0x14423a88da926b)) (w 0x63402886d5126a 0x143c00146d58006 0x11b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(1,1835103),(4,1026919682631073927),(6,1026919682631073931),(7,5132014178744612506526785484234889),(8,657604719695413264),(13,10847144907794660253719),(15,139104932528309),(16,114910240563337),(23,127558852821160),(25,14630510679),(26,2213825487468602114080),(27,4464575984431307948057),(33,16913375373),(40,1753174),(43,6494024117452704669832),(45,4464548966684518973472),(48,71032804635591001771688075),(50,114363102224523),(52,1035951066040360999),(53,129207784546474),(54,500934528468707351620367899128365232554001),(60,544755278406032920444406988938),(62,129206173704365),(70,1040445877024596103),(75,125908511481958),(76,1058469622188712090),(77,1139536064010584159),(78,139102919409821),(80,1504255607157899278),(92,11585037196439035723823),(96,64079857652130375701569672),(97,265742616530984982),(103,202317388120111),(104,1032477053826637493076628840473),(105,3948026603128125538351),(107,563001634427650090),(108,1026944424327372960),(117,98967590600762),(121,11142099159290017587238),(126,1441182120482701337),(131,4612167953619053944849),(133,8523413693231168536710),(134,69521278376644494559953030),(135,12322906976431257542726),(136,8412683685344585105555),(154,136904298660000),(159,2028481146123219314910669719347234),(160,1134986279055695888),(161,9298172442926768193692),(162,1540281106246066198),(171,986405979695562898),(180,4612231002364569714717),(191,1040455773166624902),(201,1121523315976560841),(203,123709823328401),(204,80273610948643),(207,24830951459),(209,91819019944070),(210,94018043199622),(211,1474739),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194620672491619),(232,4612231002364838346784),(233,56825306493165181198278795),(234,411078048925814595148352666896638757109794),(235,11275657350),(236,11437508292489815449622),(239,126451018653750),(241,423371354281426970),(243,2028466291749516073564784185065478),(244,11585118260682304167978),(247,1117019716349255887),(251,900821639964467334),(252,16712106153),(256,15100805213),(257,145657470096019569166547312004427082432546),(260,2170465435547780508135207559380998),(261,175925887434799),(262,9298140911126199574623),(263,139103322202320),(264,10994736881380184383498),(266,11544125578),(271,8412701696994047139994),(272,16980385949),(274,139104060121269),(275,1657461567976308784),(277,1067478468093370536),(279,51681073422368),(280,8523422699330979070151),(282,118207634554904),(284,16712007737),(291,3209981193195796766737),(292,481941791286313002),(295,37782879822005744863158286),(300,1450128),(301,16443482301),(302,14765260895),(309,5132063718713636167129773385564255),(310,1466514),(311,1058466873409224843),(316,76170997623344365080494214),(334,128107534688406),(338,1693422187489067064),(339,166029410222094),(341,1026944424327389329),(344,113648324851373165744095257),(345,9335115476167445512380),(350,16644513944),(351,1441182670238515217),(353,1013430877135970509),(355,130306826453197),(358,1058466873409249419),(365,1026944423991443613),(366,136905574121529),(367,1139544861982433437),(369,15089999657227509891106),(370,1657391190574424112),(373,20106662772053658412571640791069499398),(374,2515266397298923014271456770277404),(379,16912982172),(380,436900844592824345),(389,123709018022033),(390,1540348726613663766),(391,2028466290842674116885172300431366),(394,127008761372879),(395,1950160347168391206),(405,6937391252185562137352696987500616),(410,2029353538183405707286),(411,114363102445713),(412,500916249595990120877827675837286534676546),(415,36573806514018464341286929),(422,7416311777694326096017),(423,69521278376647797188968648),(424,231453774987314),(427,720662262109593742),(428,1540281106246066246),(433,2089335797133173826439968242941962),(436,1044949476249239623),(439,139104932765865),(440,119861197529289),(444,116009685147786),(445,103916265373852),(446,423364756406353958),(457,15101173963),(461,76473745623141674552754376),(462,297137346941367964621597106216),(463,136349911293980),(469,1067474072664457421),(475,12322888959833724805134),(479,1139547610761887925),(486,129207784521866),(488,8412701699742960402574),(500,1035947774887903327),(502,981863889979957264),(509,3121495),(512,37783396402912796736946231),(514,35062833747485956266934319),(515,2028456387020017684960776139390982),(517,1058466322915647630),(520,127558852329543),(523,481941791286280230),(529,297137347494716228791800496162),(530,112443752373287389384572978),(532,4612231004563861602336),(534,1116976276444995642),(539,465519862336850895076083253388),(543,1117010365533331510),(546,68917073721255861844885649),(548,1117015867252736089),(550,134704805863570),(553,117112015798416),(563,121506236194840),(564,557128634464950065476003823750),(567,1121514518809747640),(568,122408203798455938494070850),(569,8560298174177856389209),(572,118211392749703),(575,2150183023526277184971203076702218),(576,2040037),(578,76473745632148873740386504),(581,86322065752118),(582,616563661211417393722255966303),(583,113259362132049),(587,136904701190297),(588,117657945956491),(602,226506375299089),(604,1139539913106628796),(605,128651249950774),(606,747805852612901954708832616486),(607,1666447868389318759),(610,16644243513),(615,1139536064883155144),(616,66196547657538609962229900),(621,8412728729037775806609),(623,1013431425951047734),(628,113256207884342),(630,6369444156507045711141828766867503),(631,12618009843415447429145),(632,1585320401323024416),(633,481935743771099215),(636,129758144315435),(638,1116975727226069046),(643,127558851551271),(648,15101296797),(651,98967590600758),(654,1917155),(655,1884387),(656,1058460275534053515),(667,127008761258150),(670,1925349),(677,1044962122311188519),(678,123708950970513),(687,123709756276893),(688,13282196222757367775272),(691,815237854485643400),(692,128108541313192),(693,1026919682631073959),(695,436900844861259805),(696,563001634427633696),(698,579421832554398342737652990090),(702,66499000662499789755531306),(708,1121520016569073824),(714,127008022642823),(717,84122774093878),(718,14429634631),(721,1058470171004977307),(722,623968932519027646847120572441),(723,138554371571884),(724,12987070831177098764368),(725,139104932905173),(728,309517956149306867213540851746),(733,8412701700842472407194),(736,1666395640378908759),(742,1026919682631098536),(746,139104932503705),(747,1445724207043969072),(748,503638508511075218679651362702857299361826),(749,544992186069549104),(752,138555110105300),(753,136355885252788),(754,14315123789751940145186),(758,1914089222441812010),(759,13577348622738778431536),(760,4612208486565456117789),(761,120960977592459),(763,94909974701381909530165295),(770,1026944424931295389),(772,990912328907743437),(776,76168082542340773589221408),(782,1612347497450889254),(783,3473502),(784,14351864145614343323654),(785,8671005660219421343883),(786,14499438098204019736582),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,8670996655768945770638),(792,3449143),(793,3023169),(794,3547451),(795,2211047596192684015254651919466530),(796,3186959),(798,108202698242195238399959087),(799,3318031),(800,3481873),(801,981899631557959818),(802,1878069771271635004),(803,3800452647788931833870),(804,1135043460975263849),(805,3350811),(806,129758144512172),(807,1008919575893114961),(808,14647165183078376472610),(809,14794739135668052885538),(810,83569393745953),(811,3539038),(812,229255959691314),(813,10884029392041627942946),(814,1139539913509396685),(815,3187043),(816,3186987),(817,1026944424058880157),(818,2150183021712667094620374800023562),(820,3350827),(821,3187015),(822,5111697096240431478993812046741533),(823,138555109974133),(824,136903225057464),(825,2482270),(826,124806650757288),(827,3547439),(828,12684976266),(829,2213875032013177880598),(830,32644945066125572801159182),(831,544992735825428536),(832,136349105987600),(833,3547447),(834,4125806661722728191423704147751769030407815202),(835,13873068562588792995896),(836,5608490317826732245016),(837,1040455773166624934),(838,4612167954170420625456),(839,563016480183779388),(840,80273610948709),(845,3547457),(846,423369154989801494),(847,4612208494815015043152),(848,1058459725644046478),(849,1657384043010449455),(850,14942313105852063088706),(851,1035908187906162790),(852,15052993570294320398402),(853,702641815480746012),(854,70730683825120790760251596),(855,1116972981198831736),(856,1026942225236975816),(857,1139547609218121885),(858,127008023109779),(859,15101198369),(860,3481935),(861,3514703),(862,3187027),(863,1053922586415644778),(865,11585118278274758623261),(866,138555176919241),(868,3449175),(869,3514711),(870,120960977551507),(871,810742502202212376),(872,3416411),(873,3514715),(874,9298276023518771814495),(875,111838108835818465202454612),(876,1139544860908757149),(877,7859263322892843270280),(879,62871485144761566481203340),(880,3514721),(881,423371354281492506),(882,1008926723457204320),(883,123709018464454),(886,563007133394903057),(887,3449191),(888,8117414157133615882380),(889,139104597278893),(891,139102986313901),(892,76472675437228434505547921),(893,1139536065151434912),(894,128649974439987),(895,3481963),(896,1396148323836420134),(897,128646484713515),(899,1062978719843696715),(901,563008783602286640),(904,1950141655537868850),(905,67707889381477186628796509),(907,1117021357562339383),(908,1008905284121591904),(909,810742502202146832),(910,1135036314150478026),(913,968388282986668167),(914,76472675473257231524511897),(915,9335079442422691332250),(918,3449209),(919,123708749971502),(921,1135044010866147549),(922,1058466873409659027),(923,1139544861848600780),(925,136355146301483),(926,1044962122311327951),(927,1117019159478525991),(928,3367548648892260790728930442054176270729756678),(929,202326044966960),(930,3383667),(931,175925887361056),(932,3440734),(933,202317119479825),(934,75264192001658714507755542),(935,11437247068317056942099),(938,544992186069614648),(939,1441237652329660448),(943,544987235649708064),(944,120960977576075),(953,684627416971264024),(969,118210788909194),(970,1896047882407297046),(983,111230326025554212321706032),(984,85771571437601),(986,80273610948662),(988,80273610948666),(990,927821796849270862),(991,13872496536165609562167),(992,8154420235271450837128),(994,981864992377716826),(996,1008886590141939808),(998,16617114724944771795730637837180223498),(999,1053955570891857998),(1001,96723363782084074471358512),(1003,233653469315120),(1005,12416589996),(1007,1135006073687965820),(1009,544987235649716256),(1010,1026944420635943057),(1012,136353266909241),(1014,15101198489),(1015,1117015867252219962),(1017,2029367054479845957654),(1018,70726772547849384318386224),(1020,563008783870836778),(1035,56825306493165181198278796),(1045,1139531116342124698),(1053,119861130412127),(1055,916177786918906049288787607570),(1060,810742502202245148),(1061,1121530463137374361),(1064,1026944420837302417),(1065,1139514620849135674),(1070,125908712800351),(1076,1139540462795194525),(1095,13429788191944845393964),(1096,1179697),(1097,1504255607157899334),(1098,113813011112078),(1099,2029358041783033077782),(1100,3383655),(1101,990912328639307915),(1102,166029410254886),(1103,51681073430560),(1104,8265109701964690702432),(1105,70730204160228680669446282),(1106,175925618802705),(1107,3383599),(1108,119861197545673),(1109,3383390),(1110,224307486441571),(1111,74959008896551633297866774),(1112,544999332895195192),(1113,436900847076114464),(1114,436900846807679008),(1115,3383611),(1116,3481959),(1117,13651032017342168522807),(1118,122407096840672632358789126),(1119,1058466873409683663),(1120,927825092632256536),(1121,118211460325511),(1122,139104596893867),(1123,13208350699117684908079),(1124,1026937277300465809),(1125,129758144512043),(1126,11142297321521979711530),(1127,2515288693821595256373964144181282),(1128,423371354281533466),(1129,175925618925600),(1130,3506270),(1131,563001634427625504),(1132,118210788794503),(1133,14765654111),(1134,11142315338119512449038),(1135,124523823969273488976773152),(1136,1396182408629731366),(1137,1441220604195176496),(1138,118211527385238),(1139,1058470171944542346),(1140,436900846807670816),(1141,8670987639219748421766),(1142,968361891083747464),(1143,3121473),(1144,2028404386284037923462673126735878),(1145,1117010365533331514),(1146,3416379),(1147,4612167947571941343249),(1148,76171477256676639001739320),(1149,1134987379708313724),(1150,86322065752122),(1151,12322888959833657188366),(1152,8412728729038447321295),(1153,1139536065151492256),(1154,1040449725382910154),(1155,1139536065151606984),(1156,83572548182049),(1157,125908444364895),(1158,5756041752418271895585),(1159,3481903),(1160,1026941125456560223),(1161,9335151509360564600988),(1162,623996738809016466950175719456),(1163,8264798949191549976654),(1164,1058466322848006279),(1165,8412701704141141098631),(1166,4464575980583017250841),(1167,1026944424327389391),(1168,8412706209940530389087),(1169,125908712865887),(1170,1117010369157464159),(1171,3383607),(1172,4464634531777025081376),(1173,2176963525067659223062),(1174,981902926401323098),(1175,16980418780),(1176,127008761233542),(1177,9298280524369620467856),(1179,127008023109782),(1180,1396148323769171990),(1181,1117015867252219958),(1182,2892119),(1183,3416445),(1185,136354475016249),(1186,14315123807345938333762),(1187,16980418748),(1189,990912324880752787),(1193,120410952876179),(1194,1414163272303042586),(1195,119861197570246),(1196,136904768422005),(1197,138548934582331),(1199,126454307012669),(1203,121508115734677),(1204,118211795402899),(1205,16711983288),(1206,3481969),(1207,981868288160776225),(1209,129206173802669),(1210,138554371612844),(1213,3449203),(1217,1711436585998450748),(1218,209460992081952),(1219,4612208486565724749856),(1220,1035947767102824487),(1221,31131906138136776894717966),(1224,175925618745361),(1225,37783396497499936804012088),(1226,2176968029766798254106),(1230,1693419986251063352),(1231,78620316352528),(1235,936862532081139847),(1236,1666400589724663858),(1238,127007553347719),(1240,1396148323836420118),(1242,136349642858551),(1244,3800295021801906577425),(1248,13208332681418425950255),(1249,129207784136843),(1251,1058466322848465038),(1255,1441218404903419936),(1258,2176968032515577323546),(1259,1666385743700254775),(1261,3416427),(1264,134704537428114),(1268,1135020363916157006),(1271,1058466323049865370),(1273,1711436585058926652),(1275,118211393167510),(1276,68917073721254765286482070),(1277,1657393389530382384),(1280,114363102093451),(1281,1026944424931451080),(1282,63778251849810),(1284,68917073743777162006716566),(1288,114363102478497),(1289,13872496542762007986201),(1291,15101296791),(1295,16710967353),(1296,1121530463070748872),(1297,123709354041495),(1298,1914089222441615402),(1301,1117012568180719711),(1303,138555177107668),(1304,119860592631862),(1305,981897978665754648),(1306,15101173920),(1307,139103322202272),(1309,1053959974374162527),(1310,963883579619401744),(1311,9335169514965128847565),(1318,127008224501961),(1325,37783396497488938667343897),(1326,136905573867689),(1327,563016480183746616),(1328,436900847076180000),(1329,423388948615282714),(1331,563003285842837578),(1333,127007620407462),(1335,8634067138824709456076),(1336,1441220603993653277),(1337,1630371791766306890),(1341,1139539913509298381),(1343,3407966),(1344,563013732344250460),(1345,1855551773738893372),(1348,423370803921633306),(1349,14430126215),(1351,262474119589653374185372729350),(1353,1035946125889749192),(1357,15906644173),(1359,1612355193965133894),(1360,118210990096519),(1361,136904701657257),(1366,1026942225773822109),(1371,12322888965331752706122),(1372,127008023134415),(1378,226503153811488),(1381,1135036313882042570),(1386,120960977158227),(1388,990912328639324365),(1390,15503908999),(1394,123709823836370),(1395,14430027911),(1396,9298217483321558556876),(1408,120960977551521),(1413,16711065657),(1415,468418345470132256),(1418,14430126233),(1421,1139536064882999453),(1423,990912328907784394),(1425,203424885522482),(1426,14430126241),(1428,1441205211099496473),(1434,1121523315976626377),(1435,14430027929),(1437,114859759901061978576609312),(1441,67963555842068352477073370509482319890),(1445,222108463186019),(1446,1139539913106604205),(1450,1441220604195176480),(1454,62871706699349633019265160),(1456,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2381385 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d640a84f51031 0x250643284f5108d 0x1a2a290c0910a41 0xd1435a87930352) (w 0x1f9c27a87ea8d6b 0xfb61f6875c8f27 0x1f9e3cd84f50f3d 0x1286537838f0941)) (q (w 0x182a3f5c413123d 0x2b645374949930a 0x2a6c27c857c929b 0x239227cc003074e) (w 0x26a4192871f0e22 0x13e62e5826509f2 0x24141c688c30d69 0x147c24e8aca8afb))) (q (q (w 0x21e42aa869e8e23 0x220443e866f10ea 0x10d455c8a208d3f 0xf9447b471f885e) (w 0x1ffc40687590ff6 0x1fc12748c39022 0x1dac3fb8825049f 0x1fde422888d1112)) (q (w 0x253e3d589d51049 0x254612a83e51239 0x203c40587590eee 0xc0c7816f0ffe) (w 0x1e9c4ea882092bb 0x2586001818902de 0x256c4b1c2e9104d 0xf9412a87d692cb)))) (q (q (q (w 0xc144f481410d32 0x5dc3a847d79252 0xba40b9892892e3 0x24a6440866f0f4a) (w 0x163c27ac4f510c1 0x13d442147cf8f9e 0xc3f684c489eb 0x5a60b7816892ef)) (q (w 0x26742db85cf0c6d 0x25b42ae855b0bea 0x1a5c34c8b0f0e5a 0x211c12a899107ca) (w 0x1f7441b887f0eda 0x63c0b781691116 0x6fc36b46378006 0x252432f86bd0b1e))) (q (q (w 0x149c2f48555128a 0xf942eb45279066 0x1dbc3d482551322 0x20ce3d6879b0ea6) (w 0x261a4bcc15b0949 0xba4337897d8d6e 0x133419288810f4a 0x236c25584c9098e)) (q (w 0x26a264c9770006 0xc26484cb125e 0x27a43a581408993 0x5bc3eb89490bd2) (w 0x117a3ebc003031e 0x83c001497992f2 0xba4106897c841f 0x236c25586050fce))))) (q (q (q (q (w 0x28ac151809b1282 0xc2648a3110ba 0xde12a803691b7 0x1d4a4bec4f7108d) (w 0x5b24bfc17302fa 0x131453849818122 0x2616001816f031a 0x1e9c2c785551325)) (q (w 0x172c4c382e90f52 0x22640e7853e931b 0x192428d869305d6 0x222c3b68887114a) (w 0x7bc4c6887f1022 0x10f41dd84ab08ce 0x63c0c4816f0a3a 0x143c001818d098a))) (q (q (w 0xc28a88db0006 0x1dac4da8106931f 0x6240c6818f0f56 0x223440788630006) (w 0xc28a898f1112 0x3a444b41078136 0x1d9412a82eb039e 0x5bc0c6818f0f0e)) (q (w 0x145440485230006 0x21e435688750a36 0xc083832110fa 0x41e46d843d0776) (w 0x14520e7c9710edd 0x1d4a175c003164a 0x5060a0876d0be2 0x143c17586b11595)))) (q (q (q (w 0x26c2be851f0006 0x13aa083c8db020e 0xc8419185311226 0x41c0de85330376) (w 0xc28785150312 0x44607f8110820f 0x41a13cc1af04f1 0x19b442b41078992)) (q (w 0x248c3ce88550136 0x5bc25581070066 0x14540c684c50312 0x24a204dc0030a1e) (w 0x280c427887d08ea 0x1314233809b041e 0x143c28a8189031a 0x14204dc1070006))) (q (q (w 0x58423041078066 0x26e440a44758682 0x28c43c9898b00fe 0xc0c783ed02de) (w 0x14ce23a83e90993 0x25dc3f685151466 0x15f6001809b1076 0x1b9a336c16307b1)) (q (w 0x26c001857d0676 0x1a322bec03300a2 0x257c1f2868d84aa 0x21043b388871106) (w 0x1b43a588468d5b 0xc2434c896d0aaa 0x1b9e0a0876a80db 0x1b214ec1610539)))))) (q (q (q (q (q (w 0x117c48d81410832 0x58c35687f71122 0x5bc18e831902c2 0x634262818f0312) (w 0x11d4255820f0006 0x26c2be80030a1e 0x584388845e80db 0xc2878475041e)) (q (w 0x1b62be806d0136 0x27a2356c2551239 0x6a413c471192a2 0x9be09d826e84f3) (w 0x1b6001806d0a29 0x1e6a3fbc97d10ad 0x1b52427c79d09ee 0x1b62be820f00da))) (q (q (w 0x2052107c6450d29 0x145400146458802 0x57c4fb406d80da 0x26c036833b07b2) (w 0x1e9a36ac0030a2a 0x5bc174879d006e 0xba43a980030312 0xde001818f0312)) (q (w 0x1e7644382551229 0x19b242ac2e913e5 0x26e036809b067a 0x13140b780370851) (w 0x102a01bc003031a 0x1e7442b416382c6 0x6240b78141006e 0xc0c684c5031e)))) (q (q (q (w 0xba41078984806f 0xdc44687ab1112 0x132c233809b02c6 0x1b54036857d0956) (w 0x143c001818d0312 0x3b43f940378006 0xc01b851480db 0x200427b87fe806f)) (q (w 0x1df427b877e8137 0x83e1a38ae68283 0x6f40db82b912d5 0x10a63e789408817) (w 0xfa4326854508c1 0xa8441d84c902c2 0xc0c684671462 0xae42c681b90852))) (q (q (w 0x24fc2fe81f90c1e 0x29c44c386950b92 0x5bc4a0873305d2 0x6243f3885d0956) (w 0x6342338a310542 0x14cc48344298006 0x28c441d82a10852 0xc0c6846710ba)) (q (w 0x1ccc14e8a028853 0x63421484cb0816 0x1d2c3ac429d8006 0x71c12345338ffe) (w 0x1eec42088390b62 0x24fc1f2860f1052 0x174c34a82550dda 0x158c4c383050ba2))))) (q (q (q (q (w 0x280c17482a106a6 0x213c51e87f70136 0x102c3998553053a 0x12ac0c7818902de) (w 0x10a4265818d08ce 0x20520e3c0370006 0x14427b80ed0186 0x213c0a082478136)) (q (w 0xc0e3850e853b 0xbac3588a10838f 0x63420581c706e2 0xcc0288003006e) (w 0x280c1b0866c85d7 0x132c0c6840b0e66 0xdc0e3800305d6 0x1b60b7806c806f))) (q (q (w 0x145400180370a1d 0x8342d240378006 0x10bc58a8a3302e6 0x181419289410fce) (w 0x12ac42e883b120e 0x28ac01b83af0006 0x71e01b883b1152 0xbae01b83dd0d59)) (q (w 0x16cc387893f10a9 0x10d42fc85530f9e 0x181419289410fce 0x217427a83dd120e) (w 0xdc1d780030956 0x20ec01b88a9038e 0x9542eb8990838f 0x28cc1f689b506c3)))) (q (q (q (w 0xf74001818d031e 0xd82214ca31006e 0x144a1b0c03707ba 0x71c00189410852) (w 0x28fc1ff442989ea 0xc01b818f08a6 0xc21481c70a26 0x114e0c685128853)) (q (w 0x1d1441f457d8006 0x1f0c31586930d82 0x49c0928305105a 0x275416b80e701d2) (w 0x16ce01982650186 0x63c1f6836109e9 0x15f451985130542 0x174e51881c70006))) (q (q (w 0xefc15c851d1545 0x154c2ff83ff0762 0x63c1f68255161e 0xa8401b83dd02de) (w 0x174c4a08a311466 0x71c21485130afa 0x12fc54943bf8006 0x17e42e483bf07d2)) (q (w 0x2c3c34985530e8a 0xfb415082551322 0x144c519816f031e 0xf7400184290afa) (w 0x28c427a883b006e 0x22a441d41c7838e 0x220a0e3c037038e 0x263444443bf85d6))))))) (q (q (q (q (q (q (w 0x954587864906c2 0xf74262897f0dce 0xdc00181c707f2 0x7bc34f8605020a) (w 0x12ac1fa83dd0a3a 0xfa60e380370006 0x6dc0a582bb08d1 0x247c275816d037a)) (q (w 0x2c54230842f079e 0xfc41f4846701f6 0xc107850d07f2 0x12d21e7c1c7006e) (w 0x146c1938a9f1132 0x21e43b2855512ae 0x240c26c887d012e 0xfe41ee850d079e))) (q (q (w 0xf3e0e380370006 0x19241b083bf1111 0xdc1ee8255161e 0x4160be8105098a) (w 0x25821dfc51b0b65 0x217c3d38821024e 0x20921f4c0030312 0x155444487ab077e)) (q (w 0xfa4001818902de 0x1d4c1df875a8853 0x10a458782550ed2 0x71c1fc83dd07d2) (w 0xc0c4816f006e 0x202c1758758877f 0x71c1fc83bf101e 0xefe0b780370006)))) (q (q (q (w 0x1ddc3b7812713a9 0x10841df87790f02 0x13140e3851d03de 0x6240b783cf0afa) (w 0xbac3c341ef8006 0x247c43e80970eca 0xdc1fc816f03de 0xf3c001857d038e)) (q (w 0x41c1e780030a26 0x7be3028512812f 0xcfe01b83dd067d 0x5fa1dfc4810e3d) (w 0xf3e0e3820f0a3a 0xc1c15082e90edd 0x27ec38a869b114a 0x10a612a803707ba))) (q (q (w 0x288421883bf15c9 0x120448f83f5079e 0xdc0e380970006 0xd7c22d4097820e) (w 0x163c2618526820f 0x1f5c4c1855b0b2e 0x25c24382a502d2 0x62441982e902de)) (q (w 0x5a6001818f031a 0x5a444484290ed5 0x1a4c3a2816f1186 0x1a5c3968695127e) (w 0x20cc4c2869912da 0x63c0c68189098a 0x1d6a0b4c43d0006 0x182c4fd82d904aa))))) (q (q (q (q (w 0x1cac398893f12da 0xdc1ee85cb0bea 0xd843c641c78b1e 0x71e26281c70ed6) (w 0x17c41b085cb1111 0x13144bf88330dce 0xaac1af8b3708ce 0x12ac26384cd1406)) (q (w 0x97404b80370006 0x152c082416982d2 0x2cdc0728467115e 0x23943b6817712ca) (w 0xaac3d6836506be 0xc26384cd1406 0x4164088097006e 0x18b412f82e101a1))) (q (q (w 0x16dc2c985910d52 0x2c3c4b6855d0bd2 0x95423d86950d32 0x1db431b89910906) (w 0x6340c787ad0f1e 0xf74001816f0312 0x20dc3ee888b006e 0x34640882a310fe)) (q (w 0x34428e810504b9 0x21d2068c169111a 0x1cbc1328405005e 0x22042e5858f103e) (w 0x14bc43e880910f2 0x14b418e81b70642 0x9aa068c00301a2 0xdc00180d10996)))) (q (q (q (w 0x240400140d1812e 0x25c082c921006e 0xcfc3f8416981a2 0x1d9439e88750a36) (w 0x14bc43e880910f2 0x3441fc81690a5a 0x280a068c0370006 0x120401b84cb0d8a)) (q (w 0xe4c1ff41698006 0xdc22f815b0946 0x144c0c78481020a 0x19ea0adc00302d2) (w 0x1d443ad82a105b2 0xa96580851284d7 0x104c24082c30649 0x5a401b86c502b6))) (q (q (w 0x56e00180d1012e 0x3440b48a170005 0x15a42ff42c3812e 0x6cc0d782b915ba) (w 0xacc30a828505e6 0x23941cd83b10ec2 0x56c4a684190586 0x5a42be85130312)) (q (w 0xc0688481020a 0x1a32068c097006e 0xaac51e810585d2 0x213c51d890b0fee) (w 0xdc25580d107ba 0xc26684c70996 0x4143d2415b812e 0x41643c87651102)))))) (q (q (q (q (q (w 0x132c25583dd1202 0x25c0ad83f9099a 0xa720adc0370006 0xc2898189031a) (w 0x208a159c0d102b6 0xacc1fc81c70802 0x34402880370006 0x5dc21442c38546)) (q (w 0xc0a170c7510ede 0x26d41b0431d8c66 0x1314200842c8643 0xb0e06880510586) (w 0xb0c21f81c71019 0xc15983f901a2 0x56c0018453006e 0x203c190878c838f))) (q (q (w 0xfe40e3876b1112 0x114c01b80030566 0x24aa0e3c15b0006 0xfe43b6825502fa) (w 0xacc01b8003104e 0x2044068805101da 0x114c0e3878f038e 0x26c20e3c15b0006)) (q (w 0x17d43bb8779088e 0x253c40742c39426 0x1a5c493872d0586 0x13143ab80510d26) (w 0x5bc0c4818d0246 0x172421885130e4e 0x71c4978737123e 0xacc1f883f907ea)))) (q (q (q (w 0x25c01b800302b6 0xb843c5415b81a2 0x10a437e806c838f 0x71c076826b04aa) (w 0x6240b780d100a2 0x23dc3fd406d8006 0xf74036880d0eb2 0x30a036c16f006e)) (q (w 0x1e3c41387ad01da 0x1440c4806d1022 0x972036c3f901a2 0x19ec3cd816f099a) (w 0x3b415082d9048e 0x26c0a087f7102a 0x14427b80970006 0x1b400141c781a2))) (q (q (w 0x247a036c1c7006e 0x56c04b84c70816 0x9740e380370006 0x91c427406d80da) (w 0xc123c189038f 0x132c28980d10282 0x34604b800300da 0xdc1f883f50735)) (q (w 0xc265815b125e 0x1b603680d1012e 0xacc1fc81051221 0x144c25584cb099a) (w 0xc04b806d031a 0xfb2036c03707ba 0x5cc0be87e709b6 0xc16c820d130e))))) (q (q (q (q (w 0x21744a084ab006e 0x28ac51882a9126a 0x225c11e87e0812f 0x173412c81fb0382) (w 0x7f40d282890426 0x4042c3826d01be 0x239424e841901ca 0xd7c1b2806d08b6)) (q (w 0xaac4bf8a0306ce 0xc2668037098e 0x229c4b6874308ce 0x1b9c349869904aa) (w 0xf74155897f0eae 0x131423384ab006e 0x178426682f7057a 0x1692068c003098e))) (q (q (w 0x220433787a502e6 0x12ac0e380d110fa 0xc2338097099a 0x13dc1548644812f) (w 0x26c3fb8051124a 0x117c07280c281a3 0x181419287e7085e 0x217451889351152)) (q (w 0xdc1d780031076 0x25e233809702d2 0x171c0df81cb0f25 0x117c31584030dd6) (w 0x3a4092819b105a 0x1c0436180e501ce 0x1d14132867b13aa 0x1f9c3498927116e)))) (q (q (q (w 0x62415082d9060a 0x28c449a851302de 0xc4a08a331076 0x37e04b806d0ada) (w 0x11d40ae80990649 0x416209806d0006 0x25e4209840309f1 0x171a0adc06d006e)) (q (w 0x1bb413287010a72 0x56c442876b0f56 0x25e4201810512ba 0x34404b80df07ba) (w 0xc01b818f0312 0xc143498745124e 0x56e262816f05b2 0x1af436b82b1037d))) (q (q (w 0x1cb41d289450cbe 0x252423d84830e8a 0x74434986970c22 0x1e641748a710b96) (w 0x56c412881d1026 0x1b42b6803707ba 0x34421e80df090e 0x63c0c4816f098a)) (q (w 0x1c440df40d18006 0x100c37585c50b8e 0x1a4c252862b0e8a 0x39c0748123024a) (w 0x99433d89d5060a 0x1db43d6882705ae 0x223440887dd106e 0x5bc0c4818f01a2)))))))) (q (q (q (q (q (q (q (w 0x37c036856d0006 0xc28984c5012e 0x49431540d1812e 0x39c07489950d52) (w 0x1e9423d8483074a 0x296c4c389490cf6 0x148c001816f0312 0x99416c88310f96)) (q (w 0x19bc40f85131012 0x1314068887d1102 0x26a2068c0970006 0x26543a2812315aa) (w 0x624182876f0d26 0x131416c851302de 0x1ddc132878d0006 0x37c068878f0ef2))) (q (q (w 0x104c24640d1812e 0x6244bc810505ee 0xc01b85130d8a 0x4141238512820b) (w 0x120408281410006 0x25e04b80df01a2 0x162c2c0821312e9 0xd141e5851f079a)) (q (w 0xdc036816108c2 0x3460198051012e 0x9e455c838d0e39 0x444289820f085e) (w 0xc1f8806d123e 0x37e036853d006e 0xcc028809701a2 0x4160e583e881a3)))) (q (q (q (w 0x9e40498349138d 0x147c50185f30d9a 0x3441c48ae90a5a 0x25c1fa83f100da) (w 0x2c5204bc0370006 0xffa068c513085e 0x3ec4548a35088a 0x63401b883b10ba)) (q (w 0x25a088c003012e 0x14c42c041418afa 0x239424e8a030a5a 0xc07d8141162a) (w 0x5060368097006e 0x38a01ac1fd0069 0x56e08d811f04fe 0x1b1449287e90801))) (q (q (w 0x13dc40a85131406 0x25c0c6803700a2 0x1fdc485809b0006 0x14204dc1110282) (w 0x26c04b818d01be 0x240428940df8006 0x37c0198ae90a5a 0x25c0c6809b07e2)) (q (w 0x25e03680370006 0x66c04dc313151d 0x171c07380e9024a 0x30c13289d50e02) (w 0x100c34989270e8a 0x24d43c9845f057e 0xfb415081610992 0x5bc0c4818f0fce))))) (q (q (q (q (w 0x20ec03680030ada 0x241a061ca331462 0x30c12e80df9152 0x20ec04b80370006) (w 0x37c2be40c390ba 0xdc41d885d0186 0x2822061c003012e 0x5844bc84a70826)) (q (w 0x132c497825d02ba 0x144206fc003012e 0x39e00180970996 0x30c07380df0539) (w 0x39e0c68a3681bf 0x25c00180c301be 0x16041e589568187 0x1364481852d0a62))) (q (q (w 0x25c00180370a1a 0x1dda06fc06d0186 0x203c3ac880b05d6 0xdc00180c307f2) (w 0x414168803481d3 0x3a430c858b098a 0x24dc218851f0b56 0x285c0b789f908be)) (q (w 0x1cbc481891f1122 0x25c06f892f0afa 0xfd41fc83f100da 0x14401b80030186) (w 0x132c15240338066 0x25c06180330712 0x73a001c00300da 0x5cc3cc403392fe)))) (q (q (q (w 0x81c3c540358ef2 0xa40128460806f 0x20f40c1875c80db 0x30e0c18768812f) (w 0x1e2a06fc24d0cf9 0xc6c27340e98302 0x30c43641058632 0x1e0c0be87628187)) (q (w 0x19cc12141119212 0x2882092c0030396 0xff418541418902 0x5861a188d882bb) (w 0x46a074c0e910d9 0x1e7a0b4c0d501ee 0x1bc36f41c782f6 0x7461228302839f))) (q (q (w 0x1d1a0fdc4c50611 0xf8c1e3420d91de 0x8344f9420f8006 0x84e2178a92841b) (w 0x1452121c115029d 0x298a123c3fd031e 0x84c1a742598006 0xc22742139526)) (q (w 0x9ae001850a84bb 0x124a136c0030929 0xc28442798006 0xa7600185048513) (w 0x115a152c00308a9 0xc22842b18006 0xaf6001849a8567 0xf1215fc00311bd)))))) (q (q (q (q (q (w 0xc1e342c38006 0xbae00183c285c3 0x298217bc0030791 0xc52f430b8006) (w 0xcfe001869c8643 0x22c21a7c0031155 0xc32b43618006 0xefe00187488737)) (q (w 0x23521e1c00314fd 0xc30f43c58006 0xf260018b42878f 0x21e7c0031511) (w 0xc19540018006 0xfa600185708657 0x35a1f6c0031169 0xc20b40d78006))) (q (q (w 0xfe60018a0487e3 0x22ca17cc00305f1 0xc54044018006 0x102e001868e880b) (w 0x1f8a20bc0030dc5 0xc3fc44298006 0x34e00180d2885b 0x235a21ec0030e15)) (q (w 0xc44f443f8006 0x9260018248888f 0x191a1bec00306f9 0xc0f1444f8006) (w 0x1146001856e83c7 0x8ba22ac0030ebd 0xc468422f8006 0x119e00188f888af)))) (q (q (q (w 0x19fa23ac0030ea9 0xc186447b8006 0x120e00188e8861b 0x176a02dc00300b5) (w 0x280c10940038006 0x123636582a48427 0x542249c37f1209 0x132c454449580de)) (q (w 0xae614082b88937 0x1c3414483a50b6d 0x8f2144c3e70dba 0x2d84447423d83ba) (w 0x79421143e7840e 0x8f611e81d483cb 0x6ac14d82d30605 0x7240ff82050c52))) (q (q (w 0x19dc120823f0386 0x1b8414e44238d36 0x46a24ec46d078a 0xf0a251c51312ce) (w 0x4c40a844b5927e 0x167c2c344bf80de 0x132610383ce8987 0x130a26dc2e90e8d)) (q (w 0x1b4413c43818702 0x102412c44c38d8e 0xaf620482bc89d7 0x177c2fe827d0c31) (w 0x13de1d4839089eb 0x144a27cc2b50c01 0xac2282c4e1032a 0x91c37d45098812))))) (q (q (q (q (w 0x72c000450b831e 0x25604a816c8a1b 0x2b12071c0e30235 0x10241364511869e) (w 0x149e26786188a47 0xc14297c34f0d25 0x152e4b683c68a73 0x16da195c4090655)) (q (w 0x25b42f7455b84aa 0xac22b4c3c70a22 0x19641e1456f8d96 0x15f651283c68ae3) (w 0x38a2c8c0d502a1 0x15142fc40e38636 0x6d40dc82568b4b 0x17e415c85fe8b67))) (q (q (w 0x171637f83c68573 0x17362c7834f1505 0x8c22e9c18d1205 0x23241eb83d906fe) (w 0x65c0ae89068463 0x175e126851086ff 0xf122edc3e304d5 0xdcc2be45e18d76)) (q (w 0x12d625a860e8afb 0x17a6232846b0d51 0x17be1f083df0d51 0x111a260c4c10801) (w 0x17ce0bb85f185ae 0x1236196848d0789 0x12d2300c40b101d 0x102426144b585b2)))) (q (q (q (w 0x17142bd44c386b2 0x184615188248b8b 0xf3a30cc2d10815 0x8a42c1461f84ca) (w 0xe2403042298c36 0x18ae1d38b5c80c3 0xd32319c0c71295 0x9342dc434d8322)) (q (w 0x19161c488948c6f 0x27ea323c3e30879 0xcb42844649849a 0x195e0c088c08a13) (w 0x193a226c44d0bf9 0xf94170448f891e 0x19661ad81e48c9f 0xf62336c21701d5))) (q (q (w 0x1822337c3db074e 0x1774293460989a6 0x104c39345278636 0x14c411546738636) (w 0x12fe0c384be8457 0xeaa293c3230a4d 0x226c25043ab876a 0xc8e19186728943)) (q (w 0x1992240c4810e65 0xd9c0714665833a 0x101e188840681c7 0x119a1f3c21d07cd) (w 0x234c00044678bce 0x49e09387a08ce7 0x206a33dc5e111fd 0xaa41b046558caa))))))) (q (q (q (q (q (q (w 0x184630887fa8cfb 0x5a233fc2a316a9 0x3dc066468d8322 0x256c4b18798819b) (w 0x1a3e196825c81ef 0x8ae2c0822b0b15 0xf641b583270985 0x40420f44c387ae)) (q (w 0x19e633c85868d2b 0x1d8a34bc3e30539 0x1a763d887a102ee 0x1a7e01c818b0235) (w 0x1ab640582e5101d 0xb2402782190cc9 0x273c44442198596 0xc41b44665901a))) (q (q (w 0x1d2c04f864f0aa6 0xf944b686410d72 0x9fc08d403184aa 0xa843c0409f823e) (w 0x1906064841e86d3 0x156a18ec31d0b6d 0x9342db46bd87ca 0x2114241886e8d83)) (q (w 0x1dac1bf886e8d87 0x5cc0bb817b0f1a 0x60c3b546c790fa 0x3cc31346d190de) (w 0x3ce14d829f0bca 0x49610280810249 0x8a22f2c0ef0e9d 0x26d459442298b42)))) (q (q (q (w 0x238c32a46d58f1a 0xa2c47146d78612 0xd3c069837d0d26 0xdf2371c2d9040e) (w 0x1a4c47180d70516 0x5ec3c146e7869e 0x5cc3d046ed8ede 0x208237dc6ed0302)) (q (w 0x203237ec8230a36 0x81c46641df83be 0x1c3e0ae8a028e17 0x1c4603f82470ecd) (w 0x1c44018818f0ecd 0x58c420403182de 0x1a6444185150062 0x14540b784db041a))) (q (q (w 0xc63d3888705d2 0x12ac0188365145d 0x280c26684cb098e 0x3e40b6403190ea) (w 0xa0c0aa41638116 0x386005806f01c2 0x2132106c54b0b71 0x14ac292885b0b82)) (q (w 0x17f421c832489b7 0x10fc43844398ce2 0x1b2c159454b9036 0x1a662a9820c8b83) (w 0x269a0cac19510a1 0xed40aa4711804a 0x27ba03bc077046e 0x1452063c0c9018e))))) (q (q (q (q (w 0x1940334237888a 0x224500838300e2 0x10042d784b480cb 0x15a41f6407187d2) (w 0x21c0b64089849a 0x41c54943838262 0x15a60c38382820f 0xfe22d2c5a508b5)) (q (w 0xc3c37485d1037e 0x16be1ba83730c52 0x163c2bb85bd01ad 0xb642e683c70dfe) (w 0x15dc1ad82028aef 0x10f42da829f0742 0x1a6c1e3896d11c6 0xb642e6842b0736))) (q (q (w 0x2101c58f096a 0x1f64101835b849a 0x2094444887b106a 0x80c39d81e88407) (w 0x7a6412839b0c6a 0x233a030c06111cd 0xf8c26042038746 0x10ae24482ea8743)) (q (w 0x22e430e85ad06f9 0x16043c5443d878e 0x15de22787768983 0x1d42087c5e1021d) (w 0x884285876f0be6 0x1dd421f824d0f1e 0x13122d6c7790f0e 0xcfc2a982990bfe)))) (q (q (q (w 0x9341ee8265041a 0x5b43ba80e50a2a 0x1ddc3bc85ad02de 0x16f616b84568b5b) (w 0x16b409181310ede 0x193a2d6c7790eee 0x1ae42a982410a0e 0x1e241e3820d121e)) (q (w 0x22441f28777089e 0x2443a8877d0eea 0x141e2d6807b010e 0x2b7421180b30ee5) (w 0x1dc422787890736 0x1de43bb87850ef6 0x16b6000807b0a0e 0x5b40c485f30edd))) (q (q (w 0x8d43bc82550b5a 0x9342d645cd8a0e 0x1d440c7877502da 0x16b628382350b9a) (w 0x8d43c3818f046d 0x1fc2bb42378a0e 0x2b741a387890efa 0x118422f80cb0ee6)) (q (w 0x9542d68507046a 0x8de00082370ea2 0xffa1a3c4310e6d 0x126e1d789330936) (w 0x11ac28181e705d5 0x1aec196848d0562 0x18da0f3c3c50d96 0x1e242a785530cae)))))) (q (q (q (q (q (w 0x141e1a781e70e1a 0x9b627f844304d9 0x15de0f182ff06f9 0xc3c041832f05c1) (w 0x140c23284ff04f2 0x12bc4a2430f88d6 0x2d41364465895a 0xcb4347830f0562)) (q (w 0xedc04181e684db 0x1b4c13685030886 0x79e1e286bb0d96 0x1882136c42b0539) (w 0xa5414b80f3017e 0x1ddc07281cb024a 0x1dec3b8845f0caa 0x1a0c33b84030f0a))) (q (q (w 0x2fe204877f0736 0xcc417b84890d2d 0x1aec37080bf0106 0x2fe3ba8783078a) (w 0x41c11a816b039d 0x79c3bf845f08b6 0x1dc429a80bf0eea 0x4443c186ed0f0a)) (q (w 0x2fe1dd840302de 0xf3c0e182d511e1 0x19c0fe857703c6 0xb841b584910106) (w 0x11c1e286bb05d6 0x38607084be820f 0xc9c36f83dd020d 0x1dd432a87850ef6)))) (q (q (q (w 0x21c098816f0eee 0x116c376811100de 0x124420b41078806 0x1aec21182f705fe) (w 0x1ec13283c50736 0x1dcc059812f02da 0x8d423183270696 0x19543ba8777020e)) (q (w 0x1bb43c2877b0ee2 0x2fc3c4840302de 0x41e24c8568817f 0x4ac21182ff03c5) (w 0x1dfa092c081040a 0xa7205fc0bf0812 0x18842328279077a 0xacc12e801d0652))) (q (q (w 0x1aec36586d3061e 0xd3c1e281250dba 0x934211401d8736 0x1e143bd87710736) (w 0x74344816d00f6 0x1dec3b887730166 0x1dfa092c16f0f0a 0x8d4016802b0a0e)) (q (w 0x4c045816d01ca 0x1ddc3c28771024a 0x4960b787750776 0x11bc13289b5067d) (w 0x2c6c271827f083a 0x3940aa8437029e 0x2c2b4806f020e 0x5bc3bb8787024a))))) (q (q (q (q (w 0x16343514125890e 0x1c34255861b0eea 0x494091834f04b2 0x4ae1328570824b) (w 0x1a8c2c686150b92 0x73e3bb834f0e1a 0x297405889b503a1 0x96c0a688a9007e)) (q (w 0x1ddc3c381cf1636 0xbbc36782d1090e 0xfe1cd869b05e2 0x741318129082d) (w 0x1dc43ba803f0efe 0x5bc3bb87850ef6 0x2fc32a812505a2 0xfe08887830dda))) (q (q (w 0x161c0fe824d0dcd 0x12d41b5878b0b1a 0x1dd42588a6709e6 0x2fc01f878f0caa) (w 0x1b7a01fc7830eee 0xfcc33780b180ea 0xd144e08788817f 0xcec19b4125864e)) (q (w 0x1dca0a6c8c9064a 0x1b7c037823506ae 0x73e04783370e46 0x1e2428f851b0981) (w 0x4961a281250796 0x1c2c46688cb0f15 0x24da0e8c73d0f12 0x147428f838d046a)))) (q (q (q (w 0x163409283db03a2 0x93410686c10aa6 0x19dc3bb81cf07ba 0x22e41a7870d0736) (w 0x4960478775078e 0x25ec0e7c5191175 0x140c26141d1877e 0x163436083dd0a02)) (q (w 0x1c2c0fe878b0b06 0x72c047824d113a 0x140c15241e38eee 0x16340b686c101ca) (w 0x1dcc039864d025e 0x23419386df072a 0x2fc3ba833707ae 0xda0f3c16f011e))) (q (q (w 0x7041e5889d0b02 0x154c2c685490a8e 0x79c1ee820d0d82 0x74412681e30f12) (w 0x1dd4092877f020e 0xe6c33b87770caa 0xf14365834f0e1a 0x444376803f0efa)) (q (w 0xde243878302de 0x135c41583470461 0x163c385878f0f12 0x1e1c317878b049a) (w 0xf1c33b86ff0af2 0x1954103836b0736 0x18bc3c583d1017e 0x4cc3ba8787011e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb43bb80370f02 0x13b201fc16f0222 0xbfc18080bf84ca 0xb44434878e820f) (w 0x4aa092c3030dae 0x172425584a50806 0x131423985fb0d2e 0x1a8c2c681250532)) (q (w 0x1a6c36e870d0aa6 0x1e0c1cd834f041a 0x195432b824d0eee 0xdc3c081330eea) (w 0xfc3be87830dda 0x10640458772807f 0x49611a845f02da 0x7f43c7826501ad))) (q (q (w 0xb341c7806709ae 0x1e3c12686e280cf 0xc8c070412b8f16 0x1bc033812b09ae) (w 0xfc32a8125010e 0xdc3c081330eea 0x5bc08886ed0eee 0x19e07c80e2807f)) (q (w 0x1762092c4cb0949 0x3b401f412b92f6 0x79e0c1801083c7 0x209c41186471029) (w 0x10242e583f88463 0x12dc2cb840484b3 0x99414d821884bb 0x1c3c0cb41e183c2)))) (q (q (q (w 0x158410e88cc8433 0xd7435286f50356 0x243c36085b9074a 0x21ec41a87d912da) (w 0x1e541df421d849a 0xf1c28d85ec84c7 0x208c1f8882084f3 0x2e413b857084ff)) (q (w 0x2e61cd863504c2 0xb362db86590b69 0x208c41088c70ff5 0x4fe1f5813e861f) (w 0x1092198c181006d 0x99419f43378e42 0x13221a3c2a1068b 0x134c58f434b84ca))) (q (q (w 0x1d621c6c31f070a 0x1b241df439586fe 0x3140ad43a5828a 0xd7c1b388ed08ba) (w 0x3ec110890709b2 0xef607d88e4876f 0x241c3cb81751009 0x1d621e7c8091636)) (q (w 0x13843cb8171048e 0x1ddc1e78181100a 0x5dc1ca8804848f 0x91c1cac80902f6) (w 0xfae0c18804879f 0xfce1e7879709c2 0x1a341c181610f69 0x1ed2202c03d01f6))))) (q (q (q (q (w 0x10661c1834d01aa 0x17e433886130485 0xf741b2849d101e 0x166c043806f015a) (w 0x2014255848b0832 0x1014028803d09c2 0xd32121c8091636 0x90c0b180f90296)) (q (w 0x166a121c8091636 0xd360b680ad00de 0x1e5c1f982430eb1 0x90e0b78247079e) (w 0x22c24585910f69 0xa92052c0a5010e 0x1234365880b0822 0x17fc028893b078a))) (q (q (w 0x39407d81f503d6 0x1be40b682570fb6 0x23243ff80a506fe 0x47a0f5c80901ba) (w 0x4c42cd86f70fb6 0x7c408c41eb83d6 0xbbc178859b0a2e 0x2ac0f58159097e)) (q (w 0x51c34f4159814a 0x1bc2cd816d0916 0x1a7a052c0a502b2 0x1bc24581470b36) (w 0x29605280ad069a 0x166c3da80d50235 0x29605280870116 0x122c37c87250a2d)))) (q (q (q (w 0x5bc05280390076 0xe543cb40a58486 0x142c40240a5814a 0x1ddc404879702ea) (w 0x14144024159814a 0x56405287770302 0x60c1108804814b 0x20120acc0a50eb2)) (q (w 0x5e43bb817588a6 0x1d640ac879702e2 0xc0a052c243014a 0xa6412281598a5e) (w 0x1e5c052881105d2 0x9342c387f482f3 0x2ac02180590fc2 0x1f042cd808700ae))) (q (q (w 0xf740a181970956 0x1ddc40482190a2a 0x29440882e902e6 0x20140bb875902de) (w 0x10e0bc879702f6 0x5b4028812309d5 0xec0108117162a 0x14540a1842f0086)) (q (w 0x86440181970956 0x5bc05281730eee 0x5ec40281770eb2 0x1802010c8090f2e) (w 0x204417481430b12 0x1ddc10c81970956 0x1d640b780a502e6 0x1e5c0bd880502ee)))))) (q (q (q (q (q (w 0x462010c0211012 0x15e0b780438b36 0x1bc02b81470699 0x15e010816f015a) (w 0x51c06a81630f69 0x84037816f0233 0x84037816f0086 0x50e0b781208087)) (q (w 0x203a0bcc22d05e9 0x3ec21c8051093a 0x5540b684ab075e 0xf74010816f1012) (w 0x4c42cd811e83d7 0x50c06d817903d6 0x10c05587e5100a 0x2940b7880900ae))) (q (q (w 0x22c3da40438042 0x50c06a8057810e 0x2aa021c0430042 0x46408d41438fb6) (w 0x84037816f0b36 0x159c0bc88168233 0x166c04381310156 0x46401080a502de)) (q (w 0x18020f5c043022a 0x1f425d41f58956 0x4cc16c8643063a 0x145c1c1816d0ff6) (w 0x9140f883dd1192 0x204440480ab015a 0x4640218299014a 0x7ac08d80dd013e)))) (q (q (q (w 0x35402b802102de 0x840b781eb0236 0x1ed41c383b88087 0x37406a8233064a) (w 0x12c40a881551006 0x20440b788090956 0x204208cc021014a 0x1da0f5c0a50c32)) (q (w 0x35419287b500ba 0x5bc404814f01ba 0x201408c81eb0042 0x12ac0f54077901e) (w 0x145c06d881702a2 0x203c010816f00ee 0xe401e80210916 0x28c05380a90076))) (q (q (w 0xdcc06f40778086 0x29e4b9880d0b1e 0x145c15a82850bf9 0x2ab427b8803014e) (w 0x1fec3ff881702a2 0x23c24580d50fc2 0x202403b8057010e 0x84052881102de)) (q (w 0x1ec01d8039007a 0x20243f280430146 0x9f415d40578042 0x20243f2802080ef) (w 0x260c1fd8144814f 0x96c2fe880f09fa 0x12fc2558aad1006 0x44c07d859b00a2))))) (q (q (q (q (w 0x122c0b680e5022e 0x20440b7880905a2 0xe401e8021014a 0x29c40280570086) (w 0x44c0e9859a814f 0x840b7848b02da 0x29c02b80430072 0x15e0c181748087)) (q (w 0x1fea053c0430eb2 0xa641a7869311c6 0x1fb41b382550242 0x20240c188050c0a) (w 0x84052881102de 0x29e05380430eb2 0x19ec40586990a9d 0x92c230805107ca))) (q (q (w 0x1fc2cd8029004e 0x1ed43f080430eb2 0x1ffc01080a701aa 0x5b40a58056804f) (w 0x1d640b7859b004e 0x9e01080a70086 0xd3c2c6870d0d79 0xa602e805f0b0e)) (q (w 0x145451a843903e9 0xa40b681150a26 0x203409882d9014e 0x20240c18805049e) (w 0x1fec0b780210fc2 0x10c3ac80a51022 0x362013c7ff004e 0x29c06e816f1012)))) (q (q (q (w 0x1d641f580270042 0x1b140f740278086 0xff40be87588053 0x202428985150c0a) (w 0x9c3bb802102de 0x840c088048043 0x652010c0270eee 0x9540fd40439012)) (q (w 0x1d64010834f0d26 0x1fc3f040578086 0x26a405d85ae80bb 0x19ec197840909d6) (w 0x14402e82c305c2 0x15c35d897b077a 0x200c3ff83c5077e 0x13341ee835307ea))) (q (q (w 0x145440884ab0c0a 0x1ecc40382210a26 0x1d640c488090ffa 0xa2021c80f0086) (w 0x62402185150442 0x12c420040299012 0x15e14585c28087 0x113a02ec6c70f55)) (q (w 0x137419240a780f6 0x1e640bd881a8153 0x36609388588177 0x6e149801b0521) (w 0xe9206dc46d08e9 0x37e4d883690212 0x78c06f86830735 0xfc32a802100a2))))))) (q (q (q (q (q (q (w 0xcfa06fc4e109ae 0x2282084c38301ca 0x107422f411781fe 0x2fa090c1170233) (w 0x1a0c31a842305fe 0x5b4000807b0736 0x45c09080b3025e 0x5bc15082650212)) (q (w 0x60441788670f8e 0xfc08886550042 0x138427184d701be 0x1e1c0b987a481bf) (w 0x37c37d80330a16 0x1c6c0bb884881bf 0xd3c38685b68213 0x185c2c68001049a))) (q (q (w 0x49e17983dd0243 0x52e07a84a30129 0x30415b85e3024d 0x6dc05487ed0082) (w 0x136406f816f0212 0x1dc09040418d3a 0xa0c0904077836a 0x1de0da807708d2)) (q (w 0x6d4140828708d1 0x4241ee80768213 0x1fb41b3809f01f2 0x10426c81bd0152) (w 0x13e40b780df0d3a 0xd9c04f80f90212 0x2a43f6836502de 0x1a7402084d9037a)))) (q (q (q (w 0x52c0d7404181be 0x1c03340778372 0x136c1b1882080cf 0x9941338295061a) (w 0x1a0c365897b04be 0xe6c1e283bf067e 0x29400081d70a9e 0x2c02380e301ca)) (q (w 0x30414c806700ee 0xd941db835f06ce 0x85c05487ed1206 0x1040dc81b30376) (w 0x132c26c80df02de 0xb444a340418d3a 0x19e0e48296808f 0x1de435817b0f4d))) (q (q (w 0xefa04fc27b034d 0x60c3e440a592f6 0xb542ec40a98022 0x38e49e826a8183) (w 0xc12084c039023d 0x10242b841218546 0x4e409d87b8824f 0x34c13288088297)) (q (w 0x4fc200414f8002 0x21e4023814e827f 0x6ec298852d0c9a 0x9342274047903e) (w 0x14f40a7887882eb 0x6dc02387df05b2 0x11e40f81bb037a 0xdfa0a7c3ef0ab5))))) (q (q (q (q (w 0x271c28e417d808e 0x107c012c0250aa2 0x1640318150832b 0x18e2b783c480b3) (w 0x107a0c8c1910929 0xc6c0a041a788b2 0xd420a0c41b13c2 0x1ee428d83bf04ca)) (q (w 0xf620dac6bf0d4e 0x6d20dbc0470fd6 0x288c48f41bb9262 0x1fb408141bd808e) (w 0x6dc20e41d38192 0x1454287815f085e 0x6de0de80c908b2 0x6f40db871103a5))) (q (q (w 0x1b2c29d82b0836f 0x81c1e2837d041a 0x21b440d886b049a 0xa842978672837b) (w 0x74e0db88050f06 0x1c4415983dd01c5 0x39402881030892 0x38e0db80c90806)) (q (w 0xcd20ebc3890c81 0x1ed435380010396 0x32407286b5046a 0x32422641e38202) (w 0x42eb8299098a 0x228a0f1c1e30716 0xb4049802b004a 0x78c06481030932)))) (q (q (q (w 0x74c0a080e2804b 0x960f180250192 0x78c0128389083d 0x3ec0eb40258192) (w 0x3ec20f402b804a 0x1ed2071c0c9004a 0x18c19381a90376 0x3e4071838b0192)) (q (w 0x9407d80510056 0xf42012c0e50806 0xae023816702d6 0x3240d340e3804a) (w 0x1c4c200410381c6 0x57c48b83dd00f2 0xf4c04781650122 0xc7c219842f07b6))) (q (q (w 0x40c20f841d0202 0x3241dd802501c6 0x98c3dc4025836e 0x9401081cb01ca) (w 0x18a03cc0c90002 0x1444988063864e 0x39403c86a702fe 0x1e606481a90806)) (q (w 0x4041bc80c90329 0x1a52071c079005a 0x13bc0de40c98192 0x401f83c50d96) (w 0x38c064849f0c5e 0x1c441ed805107ba 0x24c016810101f2 0x6dc20180e500f2)))))) (q (q (q (q (q (w 0xb602380250042 0x534358843300b1 0x19bc08886fb07ee 0x126422c83db07b2) (w 0x244012816f036e 0x1902012c047005a 0xaa012c02501f6 0x9601680250716)) (q (w 0x1072015c6770735 0xc92016c31f09aa 0x11c4814059808e 0x326023890680f3) (w 0x32071c047099d 0x11c004400d808e 0x40e02384848013 0x2c6a0a0c0471559))) (q (q (w 0x11c2dd415f808e 0x59e02383d082cb 0x24020b5c0470555 0x11c222417f808e) (w 0x69e023821e832b 0x142a0dbc0470c09 0x11c10941bb808e 0x74e02385d2837b)) (q (w 0x15aa0ebc0471191 0x11c42841e3808e 0x7be023866283d7 0x862030c04700c1) (w 0x11c0a641f1808e 0x3e023800e829b 0x24da023c04705b5 0x2d82012cab9004a)))) (q (q (q (w 0x7d616c8b5503c2 0x294188831313ad 0x86c23f40a59026 0x29605287fc8427) (w 0xcfa10cc5630571 0x117a10fc5711616 0x4fa116c4e7085e 0xbb425980a505fe)) (q (w 0x175a09fc25104a6 0x137c02c42438fd2 0x1a40aec15d032e 0x17bc1f185330842) (w 0x202c31680030aaa 0x1cfc10d8429100e 0x90411f819b03ba 0x9d41e3890f12da))) (q (q (w 0x1314121824d045e 0x5720cbc0a50bae 0xf8435288050842 0xc0d583df07c6) (w 0x203c4058223055e 0x25b43d988070d5a 0x131413a824d078e 0x10fc4124003814a)) (q (w 0x576262817d111a 0xf8c27884270439 0xa7c0ae89430d86 0x1fc340800308aa) (w 0xf1c2eb8275032e 0x90c11783c50dc2 0x20c04086208007 0x61c1ab407f814a))))) (q (q (q (q (w 0x61e05287cc82bb 0x108a015c02b11b9 0x5b403d8001020e 0x5b20cbc0a502de) (w 0x2c8a0c5c18b011e 0x65428a41dd8806 0x8260528208832b 0x18a210ec0a508e1)) (q (w 0x29419c4241814a 0x93e05286a4848f 0x1882128c0a50d51 0x2943124257814a) (w 0x98e05283c884b7 0xd8a135c0a50b61 0x2943a0427b814a 0xa0605288bc84fb))) (q (q (w 0x17a2142c0a50845 0x29400e4287814a 0x2960528464803b 0x1322149c4fb0661) (w 0xb1411f426984d2 0x3dc11742ab860e 0x59e1c581668563 0x10cc36d81f70239)) (q (w 0x208c33f888883ef 0x59a15ac88b101a 0x23aa0b3c13b0122 0x59c0d481670e6a) (w 0x5bc51a42b78d9a 0x4de09b81a68587 0xcfc1e285bf0b81 0x3b615480ed0cfa)))) (q (q (q (w 0x76615181d90be9 0x13e164804f0595 0x572154c2570c4d 0xbf416440f581ea) (w 0xe6c31886351362 0x9e2165c265077e 0xd740f242db887a 0xc1c18485db04ea)) (q (w 0x88c0f2c6930dba 0x189a174c5b90b6e 0x8142e182570a56 0xbbe0ce826503fe) (w 0xbc63ad81710f31 0xc0e3b681710f59 0xc163d581710ed5 0x5c63b481710f51))) (q (q (w 0x117a186c8a9036d 0x206a0adc15b0db6 0x1072015c86d0056 0x60c43843118db6) (w 0xc4454543138eda 0x4cc00384610046 0x404036816d0d3a 0x60c435402382de)) (q (w 0x2b740de43118ece 0x9f20dec16108a6 0x14942ac8271016e 0x150414882950342) (w 0x220a138c1cb0a86 0x9c4420885f021e 0x19dc34186ef02b2 0x91403e839b077e)))))))) (q (q (q (q (q (q (w 0x2b4055862b07ba 0xa6409980590286 0x56c36d8327028e 0x2c54230869f023e) (w 0x5840b68013000e 0x40de80230072 0x404036802108f2 0x1e080859502de)) (q (w 0x5bc08881b70a25 0x19541a580e88047 0x5c41a582f08073 0x1f4550802280fb) (w 0x1c01c8237032a 0x40b681230042 0x8e0b7810100da 0x1184321834303dd))) (q (q (w 0xcc08080050266 0x11e40b680070222 0x147c0028023079a 0x5bc080806d15ba) (w 0x190c05883908073 0x65437d813308c2 0x11e401183cd0072 0x5bc28f806d02da)) (q (w 0x2b740038101000a 0x8e07f8952800f 0xc1201cc4cd0949 0x5ac24d83030816) (w 0x145425584c702fe 0x49411b816f0a26 0x3dc22f80fb0072 0x8da01cc1250072)))) (q (q (q (w 0x4cc3558173162a 0x8c00380390276 0x1aac2de80208073 0x48c09d81330296) (w 0x1c6a036c023000e 0x5dc0b986cf03e2 0x1aac0d881af035a 0x59203ec023000e)) (q (w 0x17c230851506be 0x1452058c0fb02da 0x1f4058803302d6 0x104c036855f02de) (w 0x2cda01cc16f0072 0x6d2036c2f7064e 0xdac0d383cd0a6e 0x68c1e286bb00da))) (q (q (w 0x117c3de807b0806 0xfc11a818b02da 0x60c0c080210022 0x8c00387c90352) (w 0xb82008c03902de 0x2cdc35d8327091e 0x15a403d8097078a 0x5bc0b380fb02da)) (q (w 0x15a4072834680db 0x1954010803f0222 0x4601c801100da 0x5b4043890d0f91) (w 0x4437d869d01f6 0xe40b78023000e 0x4cc48686e48023 0x8c01c80110276))))) (q (q (q (q (w 0x2c5437d4011800e 0x8e008813d0196 0xe63d080d90b79 0x5ec3c887a3032d) (w 0x2cc1cd86350d06 0x8c0108039121a 0x3ec05d8011000e 0x103c2e340238df6)) (q (w 0x70c0e4851905de 0xbf43d487011386 0x1a0c4bd817b05a6 0x115c30f839b077e) (w 0x71c091834b04ca 0x8400080bb0022 0x1a74011808702da 0xe60b786fb01f6))) (q (q (w 0x5b409184570041 0x3ec34e8023010e 0x1e8416b816f0df6 0xda011c0bb0072) (w 0x15a407280fb068e 0xde42c881b0042 0xdc08b89690f91 0xde0118011000e)) (q (w 0x65a01cc29312dd 0x1ee435f834b0252 0x10543e286910332 0xe6c341863508be) (w 0x1b60008011000e 0x4bc47e834b0d7d 0x1c000806d0246 0x24b2036c0230042)))) (q (q (q (w 0x33a03ec0fb0526 0x17e41a785530e1a 0x6c42c282bb0b1a 0x105421881a9034a) (w 0x4740008b150076 0x1c0b780dd0236 0xe403e831f0722 0x8c008807d00da)) (q (w 0x3ec01c403b806e 0x4401d856900db 0x1b201dc0370046 0xc5a036c0370022) (w 0xe6c06e811d04ca 0x1f1400081cb0526 0x5b40ae86a711fa 0x23c0368569126e))) (q (q (w 0x1c0b780370076 0xde01180210022 0x53410386a10d7d 0x23f400081cb0aee) (w 0x5b40ae86a70246 0x1c0b78569126e 0x53201dc08f0042 0xec03e81d700ca)) (q (w 0x7cc022403b8022 0x382022c0ad015e 0xebc02240658262 0x19406f84e7020a) (w 0x3ec03e808700de 0xe2022c00702de 0x4bc2c840398022 0x81c2c6857c80cb)))))) (q (q (q (q (q (w 0x1ac1cb86bf0772 0x6a40d287b90f7a 0x1c0b780650f8a 0x1d42b4803b0022) (w 0x34c35f406b8002 0x23ec2c2826505b2 0x1b60d481a50f72 0xe6c3418635032d)) (q (w 0x34c3ea887700fb 0x13cc41140af84ca 0x19e405788151032 0xb4404f80cd0806) (w 0x2cc09780d5102e 0x13dc27283b500da 0xe4000806b0956 0x1142b48021000e))) (q (q (w 0x1d400880370076 0x19432a40398046 0x2035c16f0f72 0x1bc41688679015e) (w 0x1b60b780b3025e 0x1f1420e8b150525 0x84008800700da 0xe9c1d8806b0ad2)) (q (w 0x1c03a8039075e 0x4401b80450ad2 0x14641a840398046 0xb4405783cd077e) (w 0x100c062826502a6 0x2cc097845f0002 0x441c8802102de 0x4408c406d8ad2)))) (q (q (q (w 0xee01d806d00eb 0x1ac0ae80a302d1 0x5bc01d87b90caa 0xdc0228569000e) (w 0xee01c80230022 0x1d4097800f02d1 0xe401d84e701be 0x8c008816f008a)) (q (w 0x4bc03e400f806e 0x1c2b487c90166 0x206c43387c70042 0xfa01bc023001e) (w 0xdc07280fb068e 0x3e010800f1036 0xc4201bc1311301 0xe6000844f004a))) (q (q (w 0x4bc0b6807b004e 0x1c3b1824b0f92 0x44407d80370002 0x93401c402782de) (w 0x79c097816d00f6 0x401b80270042 0x44407d800702de 0x5bc0978094804f)) (q (w 0x3ec00380a9000e 0xb458a40398222 0x11841a0815f045a 0x9c01c800b021a) (w 0x9e08880fb000e 0xf1401586bb041d 0x167c1268461064e 0x25c000823305ea))))) (w 0x5440aa828300f6 0x44407d816d00aa 0xe40988011004e 0xb6011816f001e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,1117019165249888288),(3,14429511713),(4,98967590600839),(6,98967590600843),(7,123159731904545),(8,14698602529),(13,767611684168065468537604784168),(14,1115169304606629705935590357291068850610380818),(15,139104932528309),(16,442401),(17,123159731994657),(18,15503909071),(19,67708000341202740209385505),(20,15100780598),(21,8634085085592380891150),(22,8744765615466184548385),(23,127558852821160),(24,75264118786715999410110511),(25,85772108693537),(26,85772107989025),(27,932333094333235339),(28,67707778926198773456650273),(31,123155503128600),(32,1139532212229767201),(33,563003285842821152),(35,123708950970525),(39,1414163272303001611),(40,1753174),(43,13651113085981738590247),(44,14228750536),(45,544988887131815968),(46,1139547055636545569),(48,129207784661199),(49,109407246106646),(50,8117288054694513631372),(51,11437229051170372370439),(52,1035951066040360999),(53,554663634312837386727342948385),(56,563003285909757984),(59,1035951070067343393),(60,139103322103968),(62,381330870507747230621758660626),(63,14351922699557398528015),(68,544988886594871328),(70,1040445877024596103),(75,1008919575892967457),(76,1058469622188712090),(77,32040297801453765893636102),(78,139102919409821),(80,1504255607157899278),(82,14315123814493904920648),(83,644071375254192175),(84,8264798949741574537249),(92,481930244065239087),(93,123155771768865),(95,777520038636113978410867761199),(96,4125806661722728191423704295343737118507991074),(97,1053965467771551777),(99,1058466322848080019),(100,139103322218696),(103,202317388120111),(104,1013428127953846425),(105,481918149437308975),(107,68723436568618),(109,544992186270933048),(111,139103053217825),(113,139103053766856),(115,139103322202265),(116,1053965468308422689),(117,98967590600762),(118,544983939262373913),(121,7870322672225898957079418149060642),(122,707149264002883726),(123,16912711741),(126,1441182120482701337),(129,9335174027361318961352),(131,94912114086816708009779233),(132,6789122479188201316487),(133,8523413693231168536710),(136,123155504037921),(144,1441218405239021600),(147,63777782030386),(149,573056111362946665226179782618938014498850),(154,136904298660000),(155,986399382491603083),(159,20605062415814434980139166153430147106),(160,121510733349021),(162,1540281106246066198),(167,202317388062737),(171,986405979695562898),(172,4026990640),(175,139103053611165),(177,720660613043462279),(179,14698537099),(181,123709286916241),(186,56628540203022),(188,138551150149809),(190,139103321661585),(195,2028456387322359838346022978994186),(200,66496713050082214595928203),(201,1121523315976560841),(203,589421237993828284669101873153208203091986),(207,24830951459),(209,91819019944070),(211,986399382491603098),(212,124804368777350),(213,14905419600110310195234),(215,95117554827398),(221,16980385937),(223,194620672491619),(227,981870487184031777),(231,13651612981694099316791),(232,1022367149031120951),(233,139103322103961),(234,411078048925814595148352666896638757109794),(236,113650464570084781338320918),(238,203424886579250),(239,128658296299574),(240,6368939089060312379136007819632686),(241,98967590600871),(242,68457675932073845092351129108810580000),(244,1117021358837923895),(245,123705796829329),(250,6491148537296048777568947217481760),(251,527426234951974958342899630214),(252,16712106153),(253,1441288230401343520),(256,15100805213),(257,2515288693821595278891962281033762),(260,264949393471234821048244518918),(261,175925887434799),(262,6979977264),(264,10994736881380184383498),(265,2150183024433192946639856491315210),(266,11544125578),(268,1121523314298519704),(270,14942407690241203429452),(271,1121441390883389462),(272,16980385949),(274,139104060121269),(275,1657461567976308784),(276,1139539913509404845),(277,1058470170803470504),(279,4026916896),(280,9298212968718626406448),(283,123709487775768),(284,16712007737),(286,411078048925822023393198867443441444667426),(288,1823976541990764550),(289,1117005962520420384),(291,61147003124510512802469198710606266440),(292,58830784905258),(295,1824012830304206920),(296,1837523629186318408),(299,1751918947952836614),(300,563016480452206679),(301,1769933346462318598),(302,68727262109773),(305,1012735900393213761052850970642),(308,481917598875992083),(309,37782953631507184999530530),(310,7140235153751439452691640003190854),(311,129207382007947),(316,59380809392170),(317,255045873156951779398740230154),(318,411077715827796721407849408258558233034758),(319,1053968761339985958),(320,14942272559708702466054),(322,8782530964222715566986650928168974),(323,15052993577442018517068),(324,1855536377958367264),(334,1585320401323098192),(338,1540279456911376406),(339,166029410222094),(340,247603725516224686323537100806),(341,792372901218956279758641651726),(344,138548934467616),(345,1540279456911474710),(346,11807051250635356586016),(347,8670960626971927199878),(348,136904768290968),(350,1558295504688332826),(351,15200662105623265411104),(353,15101173793),(355,130306826453197),(357,265742617403465750),(358,7464223872398003729398358012690466),(365,481941788131934246),(366,136905574121529),(367,1139544861982433437),(368,1504246261309030414),(369,15089999657227509891106),(370,1657391190574424112),(372,560846487607654415443412557146536387297312),(373,1504246261309063238),(374,2515266397298923014271456770277404),(375,61478782627287066269870273448305115142),(380,53330005327897),(389,53332488683552),(390,8302030248548144652445),(391,13208922725539660644399),(392,1035951069262037025),(393,1135030261064368161),(394,127008761372879),(400,68727597629496),(401,1139531116678127770),(405,846849518089044367295929499720),(411,120906233110589793607516210),(415,30790016974870),(418,32439351566358),(421,481917599413035034),(423,413),(428,1540281106246066246),(429,49),(432,66528238829624),(439,139104932765865),(440,119861197529289),(445,103916265373852),(446,26391433527334),(448,1139539912234213546),(454,1139539913039593677),(457,15101173963),(461,432),(462,297137346941367964621597106216),(463,136349911293980),(464,563003285037121565),(469,130306826485965),(479,420),(481,416),(482,428),(486,129207784521866),(499,7383589410300383433029353218596896),(500,68723436552224),(502,53332220182560),(504,58830784872486),(508,7785431122),(512,53332488618016),(515,247614305056154502556540813318),(523,32989308665882),(532,66524144861216),(534,68726658187306),(543,68723436544032),(547,4026925088),(551,463901001410535438),(552,53330273763357),(553,15101296793),(554,66524144853024),(555,32989308706842),(563,1135033558055452728),(573,66527433523256),(576,138555177107677),(577,53332220174368),(585,8523382168583667310797),(587,136904701190297),(590,544988887400505424),(592,990912328639283339),(604,1139539913106628796),(606,747805852612901954708832616486),(610,16644243513),(616,66196547657538609962229900),(621,203424282624101),(628,113256207884342),(629,50583642497050),(633,481935743771099215),(634,139104932823221),(644,12618036867212570648598),(646,6912663591),(648,3758489632),(654,1917155),(655,1884387),(656,129206576603275),(657,1558296054712688666),(659,1139547609620979900),(667,127008761258150),(668,4026990624),(677,1135030257842511904),(678,123708950970513),(687,123709756276893),(688,13282196222757367775272),(692,86321730297995),(696,7785300018),(698,579421832554398342737652990090),(718,14429634631),(721,1058470171004977307),(722,9187577554025263587538),(723,138554371571884),(724,12987070831177098764368),(725,139104932905173),(729,1482929),(738,58830449360938),(746,139104932503705),(747,3758481440),(748,503638508511075218679651362702857299361826),(749,1585320401054588960),(754,11437373171306787553299),(760,32438814507037),(761,32438814482449),(763,94909974701381909530165295),(772,1139531116610969805),(776,16643473465),(783,32439284351002),(785,8671005660219421343883),(787,14315123789751604543522),(790,15089887040847405711394),(792,3449143),(793,120960977133715),(794,3547451),(795,202317119488047),(796,3186959),(798,108202698242195238399959087),(799,3318031),(802,1058466322848489614),(804,1657393389530382383),(805,3350811),(806,129758144512172),(808,14647165183078376472610),(809,14794739135668052885538),(810,123155503333409),(813,10884029392041627942946),(814,1139539913509396685),(815,3187043),(816,3186987),(818,11807033228531675299872),(820,3350827),(821,3187015),(822,98967321264173),(824,136903225057464),(826,124806650757288),(827,3547439),(828,1062978718233239690),(833,3547447),(834,4125806661722728191423704147751769030407815202),(835,13873068562588792995896),(837,1040455773166624934),(839,12618036865563303231567),(845,3547457),(849,1657384043010449455),(855,1116972981198831736),(857,1139547609218121885),(859,15101198369),(861,3514703),(862,202317387915281),(863,1053922586415644778),(864,202317387923503),(866,138555176919241),(868,3449175),(869,3514711),(872,1117015862554853409),(873,3514715),(874,96723215838844014482128951),(876,1139544860908757149),(887,3449191),(889,139104597278893),(892,76472675437228434505547921),(893,123155772538913),(894,128658296299578),(896,1396148323836420134),(897,128646484713515),(899,1062978719843696715),(901,91277847448039477437923375),(907,1117021357562339383),(908,1008905284121591904),(918,3449209),(927,1117019159478525991),(931,175925887361056),(934,75264192001658714507755542),(983,111230326025554212321706032),(988,80273610948666),(991,13872496536165609562167),(1001,96723363782084074471358512),(1015,1117015867252219962),(1035,56825306493165181198278796),(1045,1139531116342124698),(1061,1121530463137374361),(1065,1139514620849135674),(1076,1139540462795194525),(1095,13429788191944845393964),(1097,1504255607157899334),(1102,166029410254886),(1110,224307486441571),(1117,13651032017342168522807),(1119,1058466873409683663),(1122,139104596893867),(1126,11142297321521979711530),(1129,175925618925600),(1134,11142315338119512449038),(1136,1396182408629731366),(1137,1441220604195176496),(1138,118211527385238),(1145,1117010365533331514),(1146,3416379),(1150,86322065752122),(1154,1040449725382910154),(1164,1058466322848006279),(1176,127008761233542),(1180,1396148323769171990),(1185,136354475016249),(1194,1414163272303042586),(1195,119861197570246),(1196,136904768422005),(1199,126454307012669),(1210,138554371612844),(1213,3449203),(1220,1035947767102824487),(1231,78620316352528),(1236,1666400589724663858),(1238,127007553347719),(1240,1396148323836420118),(1248,13208332681418425950255),(1261,3416427),(1295,16710967353),(1303,138555177107668),(1306,15101173920),(1307,139103322202272),(1318,127008224501961),(1331,563003285842837578),(1333,127007620407462),(1337,1630371791766306890),(1341,1139539913509298381),(1349,14430126215),(1361,136904701657257),(1371,12322888965331752706122),(1381,1135036313882042570),(1418,14430126233),(1434,1121523315976626377),(1435,14430027929),(1437,114859759901061978576609312),(1445,222108463186019),(1446,1139539913106604205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2381385 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf1435d859d05c1 0x1ec04b811101f6 0x17c01683b907ba 0x5bc098816d00aa) (w 0x9c01c811101f6 0xb600780110046 0x2cdc1a081750621 0x54406e802d00b2)) (q (w 0x5b4010807b00aa 0x5bc01c81310002 0x3c013811101f6 0x162016c0110046) (w 0x2cdc22f833b03ee 0xe607d800702de 0xc4412680a707ad 0x1941d683b3120a))) (q (q (w 0x401080390152 0x3ec013802d006e 0x5bc011800f0222 0xb0c003c011000e) (w 0x8e1868512801f 0x2c54472842f00b1 0x144c011803301f6 0x5bc007851502de)) (q (w 0x562007c0070022 0x8dc01082a1049a 0x6ec0b781eb01ee 0x344003800f0002) (w 0x3c003816f02d6 0x2232003c0070d6e 0xbf41a2400f83d2 0x18b4128401188ae)))) (q (q (q (w 0xaac024827a8047 0x19dc1a7869306fa 0xd242ba40278736 0x1c02002c005011a) (w 0xe6c22b868305fa 0x72016c8830396 0x14421801101de 0x4cc4308409005a)) (q (w 0x1f5404581630246 0x208c000880d10ee 0x3a4061817b0f52 0x13ec0b7800700a2) (w 0x7fc14582c8803b 0xa1403f862701e6 0xc0414f829b05fa 0x87c38b402d8cee))) (q (q (w 0x21842048265068a 0x15a40728823101a 0x1c028801d0d7e 0x13ec061817b0f52) (w 0x2ac2d981788067 0xde26b8141007a 0x2b423686711111 0x44c08a82b300b2)) (q (w 0x129c0c88403070e 0x15a40728087094a 0x1b2c098806f09a2 0x7435f8033078a) (w 0x3a4061817b0f52 0x1c27d816f00a2 0x19c424e88888073 0x205c056811507ba))))) (q (q (q (q (w 0x12ac0a08037007a 0x21c2b480330072 0x7435f813100de 0x3a4061817b0f52) (w 0x13ec0b7800700a2 0xe6c1268284803b 0x7405980f500f6 0x1ea440680011046)) (q (w 0x1f5407480c302f6 0xfc200ec4fb10ee 0x8f200bc0170032 0xb54183401985aa) (w 0x1b240ec82b28067 0x29201bc72d0c62 0xd641aa832b0cd6 0xf1418583ed0d96))) (q (q (w 0x99420488188073 0xf617d81e08077 0x23d41a7869303e9 0x15621f80458786) (w 0x9b2004c0090215 0x22141f1868f065a 0x6a02fc84510c6 0x324287401b8cb6)) (q (w 0x9541f782be80cb 0x184402d881a80db 0x7942dc405b904a 0x904333406f87c6) (w 0x1fe022884680eb 0x6a043c70d00dd 0x23616a82d304a6 0xce3498033010d)))) (q (q (q (w 0x21e19e83f707a5 0x48204ac141056d 0x66c44e408d811a 0x27e21f8846812f) (w 0x4fa007c2a3001d 0x48434384770b9e 0x1fec308805b0852 0x11dc23e824680b7)) (q (w 0x16c40c40a38e1a 0x1a4c40e87b7104a 0x23202dc34f0e52 0x99421482a308aa) (w 0x1a4c43987d11016 0x2361df8631069e 0xb942dc82230405 0x155415682af05f6))) (q (q (w 0x1e240be8766814b 0x14a430540a790d6 0x28c20040a98a56 0x218a051c34f0906) (w 0x162055c8850a12 0x94c18440ad8bba 0x20640218826815f 0x30e1f188148163)) (q (w 0x129a057c29f015d 0x35c44340c59596 0x1c3417484468197 0x5241bd40cd869e) (w 0x104c21d85a10bfa 0x40c2ee85270646 0x197459a80e300b2 0x1c0450f853e81a3)))))) (q (q (q (q (q (w 0x18c40cd81a10fa2 0x6a206cc3bf0dde 0x2a2c21a86330942 0x37620985a508be) (w 0x28bc070c56300b1 0x7401540dd81ba 0x17242b8402b91ba 0x3a6076877881c7)) (q (w 0x204200ec01d10d9 0x77c4068703085a 0xb6c199820881db 0x9fc2ac826704be) (w 0x20740e5830f052e 0x18c441187fb1042 0x18ea07dc3bf0dde 0x3fe00a808504b6))) (q (q (w 0x26e078809b1175 0x2d602480b501fd 0x2d2a080c40914cd 0xb3a082c8bb0502) (w 0x18d413080b90922 0xa0413440b98736 0xddc05c81ab04f6 0x77c13c857b0b26)) (q (w 0xf0c4ed87b3100e 0x2e640581cd038a 0x55a058c0c30161 0x2e005813b071e) (w 0x18f2085c1bf0b8d 0x208441288150aaa 0x43e2c68706821b 0x14447980e91049)))) (q (q (q (w 0xc84146814481d3 0x49c0df86e9043a 0x20642e5825904ba 0xf143658827104a) (w 0x44e00380508223 0x22fa048c0910c45 0x17f208ac06103ba 0x50208bc563015a)) (q (w 0x45608a8389010e 0x3fa004c6750011 0xbbc1644119809a 0x36c08980a28237) (w 0x47628f80608147 0x238202dc05b1035 0xe6c04686830a1a 0x16e02d811f84ca))) (q (q (w 0x36e40d80db1041 0x16341b582bd0f5d 0x7f417f85830b16 0x65c091861f12aa) (w 0x3bc47084db0336 0x1a0c31a897b01ca 0xefc19f870d0da6 0x147c1a783c50736)) (q (w 0x99408980070546 0x16c08980db0243 0x16e08e86030546 0x160c042858d029d) (w 0x5402581fd0c72 0x113c466829701e6 0x412688d30396 0x1c3434982650776))))) (q (q (q (q (w 0xe6c3418677069e 0x179402580fe823b 0x72c22788cd052e 0x44c0c18001049a) (w 0xe6c33b8683023a 0x1f6443d888504ca 0xeec02d882510de 0x28c40a405b8a3e)) (q (w 0x207440d88210186 0xc00040a38546 0x1dc099807c81ff 0x3bc00081cb10e6) (w 0xcfc07280ff0226 0x1a0c470819b0546 0x3fa03bc2650736 0x15b405180770242))) (q (q (w 0x98a03bc05b0c06 0x2ac1b6828701de 0xdac04e886300be 0x44c02e8ab7065a) (w 0x1b7435d86cb01fe 0x22141a783e3078a 0x21bc3ec887b108a 0x202dc05b00ee)) (q (w 0x36c089805f88aa 0x47c03bc611104a 0x44c236846680fb 0x1a438040a38546) (w 0xe6c34180010146 0x1f402d80770546 0x21ec2b6805480d3 0x4c12b4077911a)))) (q (q (q (w 0x227407986af040a 0x72c10580f50bca 0x1f640488001011e 0xb2009c88510f6) (w 0x40e5820b0bca 0x5ec3d58013108a 0x1dc00381130da2 0x19dc34186350daa)) (q (w 0xd3c1cd82d90d26 0x1f6443d888d110a 0x16c034882510de 0x5dc0b980a68027) (w 0x3a40e9810c805b 0xa441df86ef04ca 0x17c08980070396 0x4151839b0d06))) (q (q (w 0x8843d3405b8026 0x17c27d805b005a 0x172c343402d8026 0x26a4443405b904e) (w 0x9944d881cb0886 0x1ca4233805b0e02 0x25ec1cd8683069e 0xb400082a3077e)) (q (w 0x7ea016c05f0226 0x172001c00303a6 0x412680030442 0xb41a786930026) (w 0x95c07889388007 0x81408980f30bca 0x1cfc44e843f0416 0xc44682d90002))))))) (q (q (q (q (q (q (w 0xe6c34986770d06 0x21ec3ec8825069e 0x3c413e4003805a 0x233414b85e5033a) (w 0x16ac02c40138396 0x12c109402d86e2 0x1edc410844f119a 0x4c3e885d880b7)) (q (w 0x9d402d826505aa 0x93411780af0bae 0x1a0c33b834f0d26 0x4e1df897b0736) (w 0x17629585250b85 0x16c38280d90ca1 0x14a411183a3111e 0x8e42a9820d0b6a))) (q (q (w 0x19dc1a7870d0c06 0x175c13a824d0736 0xd3c349822f015e 0x1de078825680d3) (w 0xc000856d00d1 0x84405b807480d3 0x12c00a819d0436 0x23343808291052a)) (q (w 0x176203ac1cb089e 0xb5438082d30386 0x1d441087d104ca 0x160a03ec24d0416) (w 0x93446681fd044e 0xb240ff85d88147 0x20843e88265014f 0xbf414f829b0146)))) (q (q (q (w 0x180c2b6807d0532 0x19dc1a7870d0d26 0x136c1cd86350d06 0x1a400383bf12f6) (w 0x179c000851f00c2 0x1d410540a38006 0x43c55b4075849a 0x2ae40d88150d46)) (q (w 0x17414b80770c4d 0x2ac13285e503fe 0x7f403a829f0536 0x113c466804b033a) (w 0x93428f856d0396 0xa7c14d80a68097 0x21cc132807d05fa 0x15b402588210fa2))) (q (q (w 0x44c30180030bce 0x19dc1a7870d0d26 0x1aec1cd86350d06 0x41df897b078a) (w 0x1d6a025c0a300d2 0x16042c686bd0376 0x205419682eb06d6 0xf7403c81131042)) (q (w 0x16a03bc16f0a2a 0x93411780af0536 0xd3c349881d0bae 0x12a02dc39b0cee) (w 0x1aec1a7870d00ee 0x12e034851f078a 0x179414b801504ad 0x176431381cb089e))))) (q (q (q (q (w 0x13c164819d03fe 0x1f417e829f0536 0x99402e8113049a 0x15b4034804b002b) (w 0xd3c34986030bce 0xe6c31a86830cee 0xc00083bf12f6 0x15c42a989588097)) (q (w 0x117c19384030a82 0x1a0c14b80e508c2 0x1a61df86ef0736 0x14203bc3890129) (w 0x4c0e5806980d2 0x175c21f8299110e 0xefc4bd805d0bce 0x402d809584ca))) (q (q (w 0x16e02580030ada 0x2443dc80f90211 0x16a42ab826a8147 0x2054061863d0d46) (w 0x113c03d80f50146 0x1d6c14c829f0536 0x2ec0c18075049a 0x206c41088270caa)) (q (w 0x5bc025856d0f6e 0x1a4c02d8113000e 0x19dc1a7870d0dba 0xefc377839b0d06) (w 0x1a4c00a40a38002 0x18d43418677069e 0x29e1df897b0736 0x44c07280ef032d)))) (q (q (q (w 0x42a055c6350d06 0x189c12b86eb081a 0x72c0e480b78c5a 0xcfc14b829f0536) (w 0x6740ff81230156 0xb6406b8457009e 0x28c132805d014e 0xefc341863512f6)) (q (w 0x16c08980010736 0x28e00185e70ada 0x95a023c189008d 0xa5c2f280f1009e) (w 0x155c01140d981e6 0x16e42cc85970ba2 0x12ac1ee860f0c1a 0xa6c3bc84530a2a))) (q (q (w 0x93415082fd053e 0x2074410882700ea 0x1ce438686930f6e 0xe6c3418677069e) (w 0xc44c4402382de 0x6ac3c4828108a6 0xa7c14d81cb0392 0x2ac19f82970542)) (q (w 0x115c0ce81ff0246 0x17405382d901ae 0x25ec02d802304ca 0x41cd83bf0d06) (w 0xc2f3856d0146 0x15343ad40038096 0x8e0b7879902ee 0x1ce434984b11675)))))) (q (q (q (q (q (w 0x40440c4031869e 0x1fa025c81b104e 0x9941df897b00ba 0xfa417c878e80b7) (w 0x76c0cd801a80ff 0x144438082d505a6 0x1741cd86830a72 0x6e13283bf12f6)) (q (w 0x1060be804108a5 0x28e00084551049 0xa7c14d82d50255 0x10fc053c22f077e) (w 0x17c3ec887b0bae 0x400185350ada 0x10202fc0a304ca 0x13ac40c40418442))) (q (q (w 0x205428080b5022a 0xa3c35186c1047e 0xbb413e82230436 0x9dc2ae80f101de) (w 0x1c3433b897b006e 0x5643ad836108f6 0x5ec1a7839b077e 0x2ec12683210306)) (q (w 0x1edc40e87ef1036 0x44c00380010006 0xa12051c2a300be 0x105c30f82ff0476) (w 0x1740cd81970246 0x25ec07280ef0e02 0xefc19f86830c6a 0x2d613281130736)))) (q (q (q (w 0xa8c02f80010146 0x3dc2af81108147 0x15b407481590082 0x1c0b780030a6a) (w 0x28c151805f0226 0x106000824d103a 0x1a0c31a80bf11c5 0x102051c2d90d36)) (q (w 0x17c00082a3016a 0x90420685c68083 0xa5c32f81c9037e 0x7fc05581ab0c4e) (w 0x105c164804f0246 0xa6c341863512f6 0xe6c1df82fd053e 0x1f6443d8265016a))) (q (q (w 0x17c0898041104a 0x400185350ada 0x17e09981a68083 0x19a049c0931231) (w 0x7fc05b406781e2 0xa941938930817f 0x255a06dc0e501f2 0x17f42ff85dd0a8a)) (q (w 0x1bcc21785a481d3 0x3ce52680590bba 0x17fa07cc36f00b1 0x9bc33c40ff822e) (w 0x167c26983850c36 0xbc2a980ce8203 0x4262c6834f0e1a 0x175c085c29901fd))))) (q (q (q (q (w 0x4086c0030082 0x4080810c821f 0x193455181088203 0x2312084c0030082) (w 0x160c1d48563015a 0x1684114822b005e 0x408481b90366 0x7a056c0410006)) (q (w 0x293407c401f844a 0x175c14c80e881f3 0x3a600080410006 0x102414c895907f1) (w 0x175a084c8190bae 0x9942e185c905ba 0x7c33a85650212 0xefc4bd810f0b3e))) (q (q (w 0x407480510a32 0x40405680410006 0x175c0578684803f 0x15b413281cf0f86) (w 0xa1c01c41098a6a 0xe64037829b0c5a 0x43412685d7015e 0x136c08487b71032)) (q (w 0xefc349870d12f6 0x179c0018535069e 0x85c02886030082 0x40405680e9003e) (w 0x29c2eb40e98002 0x206c3e3886704ca 0x179c29a856d01d2 0x10400180010c06)))) (q (q (q (w 0x1bec06f86d8814f 0xfa06fc5df0baa 0xc0208181092e 0x4cc41540e9814e) (w 0xfe413284030176 0x158c2fc85c90b86 0x3a433a85a10206 0x1464003838d01be)) (q (w 0x29c05683bf12f6 0x71a074c0410006 0x40608980bb039e 0x25ec2e1803b07f1) (w 0x168416f403b877e 0xec2e4884b0cea 0x40406f8181007e 0x14641df897b01d2))) (q (q (w 0x44c0018041015a 0x42c05a403f814e 0x411483a9015b 0x37c551822b0e32) (w 0x206c05380030082 0x2b400040df807e 0x1c0018041071a 0x2b601f881b014e)) (q (w 0x37c05681d110b1 0x29c089803f1036 0x8ac1c48008807f 0x8a455184f503c6) (w 0x192004c4cb01a2 0x154429b83910796 0x3600681e30456 0x17e4032c5630191)))))))) (q (q (q (q (q (q (q (w 0x2a8c00685df09ea 0x342cf864c801b 0x19401740098012 0x2600481b30452) (w 0x7b42ee8a6b00b1 0x15942ff81f90a1e 0x12e409982f2801b 0x2433a800d0132)) (q (w 0xc01f84cb09ea 0x39c15c400d8082 0x17741c280590ac6 0x340d986f3169a) (w 0xc020803f0996 0x3242ea8218801b 0xea02cc67509ea 0x7e402880658b92))) (q (q (w 0xfc004851901f2 0x2660018041001a 0x3428c803b00a1 0x13742cf86150b92) (w 0x10400480590132 0x7a01dc03f0006 0x1bca00fc03b000e 0x3cc028851900ca)) (q (w 0xfc004800d003e 0x17e201dc0030082 0xec064856300ca 0x2428c80f300a2) (w 0x340018041007e 0xe4c5a64009803e 0xfc00f800909ba 0x242d3864c8013)))) (q (q (q (w 0xe142d180c4801b 0x12a2006c009001a 0x187c2e381230806 0x7e1df897b04ca) (w 0x30c01dc24d0199 0x7a01fc7b7102a 0x16628c81fd0afe 0x59c1c482150b0d)) (q (w 0x224c22085da80cb 0xd3c36e854b013e 0x9942e383c50d76 0x46a04cc3bf12f6) (w 0x2d417e829b053e 0xefc4bd839b0c6a 0x3bc3a6409f84ca 0xe740c384070386))) (q (q (w 0x20404183290aa6 0x224c2d4820d0b2e 0x30c12686a30142 0x207440d8827102a) (w 0x2402085e70f6e 0x103404f408180a2 0x99404c80670b8e 0x8542c3836b0102)) (q (w 0x25ec00080650016 0x1b7438686830d76 0xd3c1cd83c5077e 0x37402885a70a32) (w 0xc0208009001a 0xe8402f87988103 0x16440d8827102a 0x7c09b80bb0012))))) (q (q (q (q (w 0x161c03281fd042a 0xe1418c800d0a32 0x1a8c40a401f8102 0x1c344bd85c704ca) (w 0x100c2a5834f077e 0x25d416380070926 0x400f858d0756 0x3428c80090006)) (q (w 0x2c440d400d8102 0x1f740198870803f 0x25ec02e8045007a 0xefc02d801b0c6a) (w 0x6e132834f0736 0x1d6c4cf80f50f71 0xfbc3bc8521135a 0x10c15080f707ba))) (q (q (w 0x209c40c85d7045e 0xce1dd80090006 0x25ec02e805510c9 0x30201ec265077e) (w 0x175c11780af0536 0x99402e87dd0087 0x25ec01e8031008b 0x15b41a783bf0d26)) (q (w 0x152c01985e70a6a 0xc600480410006 0x5b41ed80e500c5 0x13ac025812306d6) (w 0x60c2588409133e 0xeec40d88271032 0x2fa019c11302de 0xa7c164804f033a)))) (q (q (q (w 0x17405a82fd0536 0x1a0c31a897b00ce 0x994089839b077e 0x15b40188033007b) (w 0xc600480030a6a 0x7c022c43f0089 0x179c00185350ada 0x25ec1a786930012)) (q (w 0x7e0208031077e 0x1bd425e81c30ac1 0x11ac143824f0cd2 0xa74106836d0b32) (w 0x93425886a30b52 0x206440a80c30096 0x136c01e881b104e 0x25ec00f80070226))) (q (q (w 0xefc36e870d0cee 0x4018834f0736 0x179c00185350ada 0x3600680090082) (w 0xb3425e860700ad 0x1c3433b897b0cc2 0xd3c1cd83bf0c4e 0x934117829b053e)) (q (w 0x1edc40e88270bae 0x179c00185350ada 0x11200fc0090082 0xd3c1df869312f6) (w 0x18428c801f008b 0x14d42b680010062 0x2400180410bce 0x33202bc00d042e)))))) (q (q (q (q (q (w 0x206c40a80c306b6 0xec00d405b8f6e 0xee3ee884707c6 0x21c200dc56d0035) (w 0x16a02fc86700aa 0x15c29a85e70036 0x10fc00180410012 0x15b402d805f0076)) (q (w 0xc02085e70a6a 0x191200dc0570012 0x60c0498077133e 0xee1dd881b0176) (w 0x1eb4049808700ed 0x65a02bc3890626 0x1a0c31a819d0152 0x2cc06381390e72))) (q (q (w 0x6bc1a7839b01ae 0x5ec02b82d90126 0x6c01d826502ce 0x15e0018009001a) (w 0x161c14d858d0599 0xd3c02c80b50e1a 0x402b87c7049a 0x14d41c4822b0076)) (q (w 0x6e402085e70006 0x6c00682170366 0x1ac2a984808077 0x1d6c0b1820d00e6) (w 0x60c0058133049a 0x30c32a80bb0002 0x2e003816f1036 0x174164819d016d)))) (q (q (q (w 0xa6c14f8067009e 0x1a0c31a897b05fa 0x41cd83bf016a 0x2c13281130ada) (w 0x85c00480410a6a 0xec001801b001a 0x2c01880008017 0x4b413385c68063)) (q (w 0xa1c017864b0a32 0xdb41ba85230aa6 0x12c4204829d0b72 0x30c025824d02f6) (w 0x206c4138819102a 0x1b4c4bd803d09b6 0xf141df86dd0e1a 0x14d42b68001069e))) (q (q (w 0x340d980090006 0x2c00d8113000e 0x11c158400b8062 0x3600580090002) (w 0x200dc0470045 0x3400d8023807a 0xc00585350ada 0xb8c456801e801b)) (q (w 0x2bc000822f05ce 0x2074413834f0d26 0xc29a856d0f6e 0x114000401b8012) (w 0x179c29a856d0036 0x6e02080090006 0x7ac3628a3507fd 0x18da00fc16f0a2a))))) (q (q (q (q (w 0x120400083dd0aa6 0x7c01a84530a2a 0x8c0b7834f0e1a 0x2400185350ada) (w 0x6c00680410016 0x260b780788007 0x8243298267066d 0xa9c44e821b002e)) (q (w 0x15542ac87470536 0xc3c41185d70396 0x1edc40e88210dfa 0xe6c33b834f0d26) (w 0xc1df897b0dde 0xa64034400b8002 0x220c03e80130396 0x174341834f0d26))) (q (q (w 0x4005897b04ca 0xc1cd8677077e 0x422a88890bce 0xbec380400d8006) (w 0x99406981cb0e16 0xa0443489888027 0xb340d581c90b1a 0x9342eb80af113a)) (q (w 0xb54009808d12be 0x34c04b82d105a6 0x17400682070696 0x1c34349800b04ca) (w 0xe6c3418677069e 0x180c00083bf12f6 0x171c13983f88017 0x3bc44e844b0412)))) (q (q (q (w 0x72c4e0855901e2 0x1bf4187882301f6 0xe6c33b881d1042 0xc1df897b0dde) (w 0xa8c03a400d8002 0xd3c3498883002a 0xe6c31a86830cee 0x400183bf12f6)) (q (w 0x2c089800d0c06 0x5e09180aa802b 0x81c1a582cb012e 0x34132805d002a) (w 0xe6c33b800b0226 0x2e00083bf12f6 0xf7403d83d51029 0xa9c193836b0782))) (q (q (w 0x72c4e08a730c92 0x208437e8823104e 0xe6c33b834f0e1a 0xf0c4ed83bf0dde) (w 0x3600580010006 0xd3c34980950569 0x3400580010006 0x81c00980ca802b)) (q (w 0x364089401384ca 0x5405182d90396 0x4c3ea888b1106 0x2c006826500ba) (w 0x1a0c31a897b0002 0xc1cd83bf0cee 0x3bc2b9809a8017 0x187c00882bd00a6))))))) (q (q (q (q (q (q (w 0x67c45d83c50da6 0xefc4bd81130812 0x460ce8096801b 0x175424b866d0c59) (w 0x182440c8039050e 0xfc1dd831500a2 0xe6440e87b70a6a 0x234c308829901fe)) (q (w 0x28d2009c34f0d26 0x3fc009881b031a 0x1a4c46986110532 0xb9c1664013869e) (w 0x1de400988270b1e 0x8bc22a80fd0536 0x208c12680af11a6 0x2c29a851d0f6e))) (q (q (w 0x41a7870d0d26 0x93433240138006 0x14414380da802b 0x90c345801b82da) (w 0x70403d81850512 0x18b44a1839f00de 0x115444e88dd03f6 0x14d412680af11a6)) (q (w 0x1b2c1a7870d0d26 0xe6c33b8011078a 0x8bc16a82d305ae 0x541a58123040e) (w 0x1741a786930a3a 0x7e1df897b04ca 0x1741a786930085 0x441df897b04ca)))) (q (q (q (w 0x185a011c39b0cee 0x163412b80bd01c6 0x189c16681c90092 0x2bc469889d11ba) (w 0xd3c3868693049a 0x441df897b00ba 0xd2c103839b0cee 0x34c16a82d305a2)) (q (w 0x179c011802f84ca 0x5422a802e8047 0x180c011834f0d26 0xc000800b0a6a) (w 0x15444540158026 0xefc4bd826500ba 0x614012801a8047 0x1bc144807f108e))) (q (q (w 0x14742a5801f0bce 0x1b2c386800b0a6a 0x48c31a85f7078a 0x1a4c057862d0696) (w 0xefc4bd805d069e 0x4406982d505a6 0x35c12688dd00f6 0x540118265040e)) (q (w 0xc1cd86770026 0x1334229401b8002 0xa04432801b0f1e 0x3f444e81ab0392) (w 0x35c16982d5015e 0x81c1a580d30bee 0x17400a80110046 0xd3c349801304ca))))) (q (q (q (q (w 0x25ec1cd86350cee 0x4e0018001077e 0x54c21980d50835 0x46200ac4d71056) (w 0x164c11f85790d46 0x3c407782ed0412 0x17d401b855d0b9e 0x18443f787bf0416)) (q (w 0x1c3434983bf104a 0xe6c33b834f0e52 0x208c40e83c313b6 0x6e40d824d0006) (w 0xaf400283731029 0x23f4099808b1032 0x2052002c8230246 0x57c20484f30326))) (q (q (w 0x5437c88190956 0x175424b885301d6 0x60c3ad801b000a 0x206c32a80bb02f6) (w 0x5bc1e286d30a3a 0x208c3018113000e 0x80427940058006 0x2440c88150812)) (q (w 0x2c4118005146e 0x44009811302de 0x4001839b0cee 0x3bc0e182a8800b) (w 0xb2c44e82d305aa 0xd2c06980078092 0x19dc00e802b040e 0x19c1df897b00ba)))) (q (q (q (w 0xc1cd868304ca 0x32004c24d0226 0xefc4bd8861020a 0x1c46e400d8226) (w 0x34103834b01a6 0x19dc1268009146e 0xefc4bd805d02de 0xe6c341826500ce)) (q (w 0x4400281130006 0xe6c33b800b0a6a 0x68a002c0130002 0xcc2a480f502ce) (w 0x8c43ad808f135a 0x206c32a80bb0306 0xf74009800b0a3a 0x9342da85530c92))) (q (q (w 0x208c00288270b1e 0xc000834f0e1a 0x209c32483dd0d6e 0x4c1a7870d1046) (w 0x1e0008003000a 0x19dc00880090025 0x2600380010736 0x1f4c14c8135001d)) (q (w 0x5bc001834f0d26 0x2400380050026 0xd2c00b82ca8007 0x440098003040e) (w 0x99402e839b0cee 0x41df897b000e 0x18d40098007020e 0xe000839b0d06)))))) (q (q (q (q (q (w 0x204440184b100e1 0x1600187fb100a 0x8bc2eb870d0149 0x203c40387b3069e) (w 0xc3fd8021087e 0x15b400080031016 0x2140268248800f 0x237431f880500da)) (q (w 0x131433b81ab03a6 0x71416982d51022 0xdf41a7839b039a 0x8bc21f824d0bae) (w 0x1c0c407880b101a 0x1fec3d988070042 0x1c00083bb0006 0x260018020800f))) (q (q (w 0x33c10683a307cd 0x1c240df85c30bd6 0x75431682c10dd6 0x1a4c386867712f6) (w 0xefc16982d5055e 0x8bc2eb834f0736 0xb4c00c400b849a 0xe6c11785d70cee)) (q (w 0x3e29a800d849a 0x201c3d9800b0ff5 0x42b685350006 0x2e0038003101e) (w 0x201c3d9800f0ff5 0x1c0c0008003000e 0x1e00580010006 0xa43cb82d7045d)))) (q (q (q (w 0x1a005c0030ff6 0x1fea003c0030042 0x4a4013400f8006 0xf341b582bd058a) (w 0xb5401680510122 0x111c53d86d305a6 0x200c1268005078a 0x1c00188071016)) (q (w 0x147c0008061001e 0xdac04e8802800b 0xdf42e287970172 0x1c0c406824d0be2) (w 0x400181df01da 0x2042002c00f000a 0x3e00187fb087e 0xe042ff86b301c1))) (q (q (w 0x7f414c82d10f2e 0x342eb822f08a2 0x1fec0038535001e 0xc12688070f66) (w 0x1400188050002 0x201c381800c800f 0x14d400187fb0f66 0x160008007000a)) (q (w 0x1d6412685f30ff5 0x1e40c4818f0f2e 0x1400780010006 0x1600180210002) (w 0x9342eb8a1f0419 0x42748089101e 0xc4028003000a 0x480010016))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2381385 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4039 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,(R Z2063 u120 120),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z316,Z4152,Z316,Z316⟩,(R u82 Z1329 82),Z2242,Z3577⟩,⟨(R u79 Z556 79),(R u32 Z1623 32),Z2450,Z3809⟩,⟨(R u32 Z796 32),Z1881,(R (R Z2747 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4059 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z2117,Z3317⟩,⟨Z379,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨(R Z617 u108 108),(R u98 Z1740 98),(R (R Z2539 u97 97) u121 121),Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z2788,Z3952⟩⟩,⟨⟨⟨Z187,Z4108,Z187,Z187⟩,(R (R Z1154 u31 31) u55 55),Z2172,Z3395⟩,⟨(R u65 Z434 65),Z1452,Z2345,Z3706⟩,⟨Z694,Z1780,(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨Z917,Z1971,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u57 Z1242 57),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨(R Z509 u66 66),(R u32 Z1512 32),Z2371,Z3762⟩,⟨(R u95 (R u79 Z756 79) 95),(R u98 Z1828 98),Z2671,Z3908⟩,⟨(R u18 Z981 18),(R u56 Z2017 56),(R Z3012 u121 121),(R (R Z4017 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4043 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u57 Z2076 57),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z330,Z4160,Z330,Z330⟩,Z1337,Z2281,Z3593⟩,⟨Z584,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2459 u64 64),Z3817⟩,⟨(R u79 Z807 79),Z1892,(R Z2751 u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3325⟩,⟨Z386,Z1404,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z637,Z1751,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R Z2805 u120 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1187 32),Z2183,Z3434⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),Z2357,Z3719⟩,⟨Z703,Z1791,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨Z934,(R Z1984 u55 55),Z2965,Z4000⟩⟩,⟨⟨⟨Z247,Z4134,Z247,Z247⟩,(R u57 Z1254 57),Z2227,Z3525⟩,⟨Z520,(R u32 Z1516 32),Z2377,Z3773⟩,⟨(R u95 (R u79 Z764 79) 95),(R Z1850 u108 108),(R Z2696 u120 120),Z3913⟩,⟨Z995,(R u56 Z2027 56),Z3085,(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4049 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,Z2086,Z3220⟩,⟨(R u79 Z341 79),(R (R Z1363 u31 31) u59 59),Z2294,Z3613⟩,⟨Z591,(R u34 (R u1 Z1668 1) 34),(R (R Z2483 u108 108) u111 111),Z3829⟩,⟨Z814,(R Z1900 u97 97),(R u56 Z2756 56),Z3941⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3333⟩,⟨Z405,(R u32 Z1413 32),Z2332,Z3651⟩,⟨(R u79 Z646 79),Z1765,(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u56 Z2878 56),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2193 u59 59),Z3489⟩,⟨Z471,Z1500,Z2362,Z3735⟩,⟨Z719,(R Z1796 u97 97),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨Z938,Z1997,(R u57 Z2971 57),Z4005⟩⟩,⟨⟨⟨Z277,Z4140,Z277,Z277⟩,(R u18 Z1293 18),Z2231,Z3539⟩,⟨Z532,Z1546,(R u63 Z2390 63),Z3789⟩,⟨Z788,Z1860,Z2707,Z3920⟩,⟨(R u82 Z1007 82),Z2039,(R (R Z3092 u59 59) u64 64),(R Z4027 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4055 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨Z357,Z1394,(R Z2301 u61 61),Z3617⟩,⟨Z612,(R u98 Z1735 98),Z2488,Z3835⟩,⟨Z830,Z1905,(R u56 Z2768 56),(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z172,Z4103,Z172,Z172⟩,Z1130,(R u98 Z2163 98),Z3382⟩,⟨(R u1 Z421 1),(R (R Z1441 u91 91) u96 96),Z2339,Z3684⟩,⟨(R u79 Z657 79),Z1770,Z2598,Z3873⟩,⟨(R u82 Z910 82),Z1955,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1232 u87 87) u96 96) u120 120),Z2211,Z3496⟩,⟨Z492,(R u32 Z1504 32),Z2367,Z3756⟩,⟨Z723,(R u34 Z1802 34),(R u56 Z2654 56),(R Z3901 u91 91)⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z2978,Z4013⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4144,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1311,Z2236,Z3564⟩,⟨(R u79 Z543 79),(R (R Z1550 u93 93) u96 96),(R Z2404 u15 15),Z3801⟩,⟨Z792,Z1874,(R (R Z2724 u55 55) u61 61),(R Z3924 u93 93)⟩,⟨(R u82 Z1011 82),Z2046,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4033 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4040 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z2064,Z3177⟩,⟨⟨Z319,Z4153,Z319,Z319⟩,(R u82 Z1331 82),Z2243,Z3579⟩,⟨(R Z562 u91 91),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2453,Z3810⟩,⟨(R u32 Z797 32),Z1882,(R (R Z2748 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4060 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u34 Z2122 34),Z3318⟩,⟨Z380,(R u32 Z1401 32),(R Z2324 u111 111),Z3635⟩,⟨Z618,(R u98 Z1742 98),Z2541,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2789,Z3953⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4109,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2174,Z3397⟩,⟨(R u65 Z437 65),Z1453,Z2348,Z3708⟩,⟨Z697,Z1781,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z922,(R Z1979 u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4131,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨(R Z510 u66 66),(R u32 Z1513 32),Z2374,Z3763⟩,⟨(R u95 (R u79 Z758 79) 95),(R u98 Z1829 98),Z2681,Z3909⟩,⟨(R u18 Z983 18),(R u56 Z2019 56),(R Z3015 u121 121),(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z2077,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4161,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1343,Z2283,Z3594⟩,⟨Z586,(R (R u32 Z1632 32) u64 64),(R Z2460 u64 64),Z3823⟩,⟨(R u79 Z808 79),Z1893,(R (R Z2752 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3327⟩,⟨Z400,(R u32 Z1406 32),Z2329,Z3642⟩,⟨Z638,Z1752,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u56 Z2871 56),Z3959⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),Z2185,Z3449⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2358,Z3722⟩,⟨Z704,Z1792,(R Z2643 u119 119),Z3884⟩,⟨Z935,Z1985,(R u57 Z2966 57),Z4002⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,(R (R (R Z1283 u91 91) u93 93) u121 121),Z2228,Z3528⟩,⟨Z521,Z1520,Z2380,Z3774⟩,⟨(R u95 (R u79 Z767 79) 95),Z1852,(R Z2699 u120 120),Z3916⟩,⟨(R u82 Z997 82),(R u56 Z2028 56),Z3086,(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4051 u93 93),Z88,Z88⟩,Z1059,Z2091,Z3222⟩,⟨(R u79 Z344 79),(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3614⟩,⟨Z593,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3830⟩,⟨Z816,(R Z1901 u97 97),(R u56 Z2757 56),Z3942⟩⟩,⟨⟨⟨Z146,Z4093,Z146,Z146⟩,(R u82 Z1120 82),(R u98 Z2152 98),Z3335⟩,⟨Z406,Z1414,Z2333,Z3661⟩,⟨(R u79 Z648 79),Z1766,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2194 u59 59),Z3491⟩,⟨Z472,(R u32 Z1501 32),Z2363,Z3739⟩,⟨Z720,Z1799,Z2647,Z3896⟩,⟨Z940,(R (R Z2005 u111 111) u119 119),(R u57 Z2972 57),Z4006⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R u18 Z1297 18),Z2232,Z3540⟩,⟨(R Z534 u15 15),(R (R Z1547 u93 93) u96 96),(R u63 Z2394 63),Z3794⟩,⟨(R u32 Z789 32),Z1866,Z2719,Z3921⟩,⟨(R u82 Z1008 82),Z2041,(R (R Z3093 u59 59) u64 64),(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4056 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R (R Z2114 u97 97) u121 121),(R (R Z3227 u125 125) u128 128)⟩,⟨Z366,(R u32 Z1395 32),(R Z2302 u61 61),Z3619⟩,⟨(R Z613 u108 108),(R u98 Z1736 98),(R u57 Z2499 57),Z3837⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R u56 Z2769 56),Z3949⟩⟩,⟨⟨⟨Z184,Z4104,Z184,Z184⟩,Z1141,(R Z2166 u108 108),Z3384⟩,⟨(R u1 Z423 1),(R (R Z1442 u91 91) u96 96),Z2341,Z3686⟩,⟨(R u79 Z659 79),Z1777,Z2604,Z3874⟩,⟨(R u82 Z912 82),Z1958,(R u57 Z2920 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498⟩,⟨Z497,Z1507,Z2368,Z3757⟩,⟨(R u79 Z751 79),(R u34 Z1811 34),(R u56 Z2664 56),(R Z3902 u93 93)⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z2991,Z4014⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,(R u82 Z1319 82),Z2239,Z3572⟩,⟨(R u79 Z545 79),(R u32 Z1617 32),Z2435,Z3803⟩,⟨(R u32 Z793 32),Z1875,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z1021,Z2052,(R (R Z3119 u123 123) u128 128),(R (R Z4034 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4041 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z2065,Z3194⟩,⟨⟨(R Z322 u15 15),Z4156,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1332 82),Z2247,Z3589⟩,⟨Z565,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2456 u64 64),Z3813⟩,⟨(R u79 Z804 79),Z1886,(R Z2749 u119 119),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4063 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1100,(R u34 Z2125 34),Z3319⟩,⟨Z383,Z1402,(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z626,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2799,Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4112,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2175,Z3424⟩,⟨(R u65 Z441 65),Z1455,Z2354,Z3716⟩,⟨Z700,Z1789,Z2623,Z3881⟩,⟨Z924,(R Z1982 u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u57 Z1248 57),Z2224,Z3521⟩,⟨Z512,(R u32 Z1514 32),Z2375,Z3764⟩,⟨(R u79 Z761 79),(R u98 Z1837 98),Z2682,Z3911⟩,⟨(R u18 Z985 18),(R u56 Z2021 56),(R Z3016 u121 121),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4045 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R u57 Z2080 57),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,Z1344,Z2285,Z3596⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),Z2476,Z3826⟩,⟨(R u79 Z810 79),Z1894,Z2753,Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2140,Z3328⟩,⟨Z401,(R u32 Z1407 32),Z2330,Z3644⟩,⟨(R Z639 u15 15),Z1763,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u56 Z2872 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2188,Z3452⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),Z2359,Z3725⟩,⟨Z717,(R Z1794 u97 97),(R Z2644 u123 123),Z3885⟩,⟨Z936,Z1988,(R u57 Z2968 57),Z4003⟩⟩,⟨⟨⟨Z262,Z4136,Z262,Z262⟩,(R (R (R Z1287 u91 91) u93 93) u121 121),Z2229,Z3536⟩,⟨Z522,Z1525,(R u63 Z2385 63),Z3784⟩,⟨(R (R u79 Z772 79) u111 111),Z1854,Z2700,Z3917⟩,⟨(R u82 Z998 82),(R u56 Z2030 56),Z3087,(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4053 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1070 u87 87) u93 93),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z349 u87 87),(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3615⟩,⟨Z594,(R u34 Z1719 34),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3832⟩,⟨Z818,(R Z1903 u97 97),Z2763,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R u82 Z1121 82),(R u98 Z2160 98),Z3339⟩,⟨(R u1 Z417 1),Z1436,Z2335,Z3665⟩,⟨Z651,Z1768,Z2594,Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4122,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u56 (R u32 Z1202 32) 56),(R Z2195 u59 59),Z3493⟩,⟨Z486,(R u32 Z1502 32),Z2364,Z3745⟩,⟨Z721,(R u34 Z1800 34),(R u56 Z2652 56),Z3899⟩,⟨Z941,(R Z2006 u111 111),(R u57 Z2975 57),Z4007⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,(R u18 Z1299 18),Z2233,Z3542⟩,⟨(R u79 Z539 79),(R (R Z1548 u93 93) u96 96),(R u63 Z2396 63),Z3799⟩,⟨Z790,Z1867,(R (R Z2721 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨(R u82 Z1009 82),Z2042,(R (R Z3094 u59 59) u64 64),(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4057 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R (R Z2115 u97 97) u121 121),(R Z3228 u125 125)⟩,⟨Z377,Z1397,Z2307,Z3620⟩,⟨(R Z614 u108 108),(R u98 Z1737 98),Z2511,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2778,Z3950⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,(R (R Z1151 u31 31) u55 55),Z2170,Z3385⟩,⟨(R u1 Z424 1),(R (R Z1443 u91 91) u96 96),Z2343,Z3697⟩,⟨(R Z669 u93 93),Z1778,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u82 Z914 82),Z1959,(R u57 Z2921 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,(R (R Z2218 u108 108) u111 111),Z3505⟩,⟨Z498,Z1509,Z2369,Z3758⟩,⟨(R u95 (R u79 Z753 79) 95),(R u34 Z1813 34),(R u56 Z2665 56),Z3906⟩,⟨(R u18 Z972 18),Z2011,Z3003,Z4015⟩⟩,⟨⟨⟨Z306,Z4150,Z306,Z306⟩,(R u82 Z1325 82),Z2240,Z3574⟩,⟨Z547,(R u32 Z1618 32),Z2446,Z3805⟩,⟨(R u32 Z794 32),Z1877,Z2732,Z3928⟩,⟨Z1023,Z2055,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4036 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u57 Z2067 57),Z3195⟩,⟨⟨(R u79 Z328 79),Z4157,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1334 82),Z2276,Z3591⟩,⟨Z580,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2458 u64 64),Z3816⟩,⟨(R u79 Z805 79),Z1887,(R (R Z2750 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3321⟩,⟨Z385,Z1403,(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z628,Z1746,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R Z2802 u120 120),Z3955⟩⟩,⟨⟨⟨Z194,Z4113,Z194,Z194⟩,(R u32 Z1184 32),Z2177,Z3428⟩,⟨(R u65 Z443 65),Z1464,Z2356,Z3718⟩,⟨Z702,Z1790,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨Z926,(R Z1983 u55 55),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨Z244,Z4133,Z244,Z244⟩,(R u57 Z1251 57),Z2226,Z3524⟩,⟨Z515,(R u32 Z1515 32),Z2376,Z3765⟩,⟨(R u95 (R u79 Z762 79) 95),(R u98 Z1838 98),Z2693,Z3912⟩,⟨(R u18 Z986 18),(R u56 Z2025 56),Z3071,(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4048 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,(R u57 Z2083 57),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u79 Z335 79),Z1355,Z2289,Z3602⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3827⟩,⟨(R u79 Z812 79),Z1898,(R u56 Z2755 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3331⟩,⟨Z403,(R u32 Z1412 32),Z2331,Z3649⟩,⟨(R u79 Z645 79),Z1764,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R u56 Z2875 56),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4117,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 Z1192 56),(R Z2191 u59 59),Z3488⟩,⟨Z460,(R (R Z1473 u31 31) u61 61),Z2361,Z3733⟩,⟨Z718,(R Z1795 u97 97),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z937,Z1991,(R u57 Z2969 57),Z4004⟩⟩,⟨⟨⟨Z275,Z4139,Z275,Z275⟩,(R u18 Z1290 18),Z2230,Z3538⟩,⟨Z528,Z1545,(R u63 Z2388 63),Z3787⟩,⟨Z777,Z1855,Z2706,Z3918⟩,⟨(R u82 Z1000 82),(R u56 Z2031 56),Z3091,(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4054 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2097,(R (R Z3225 u125 125) u128 128)⟩,⟨Z353,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3616⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),(R (R Z2487 u108 108) u128 128),Z3833⟩,⟨Z821,(R Z1904 u97 97),(R u56 Z2767 56),(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z159,Z4101,Z159,Z159⟩,Z1126,(R u98 Z2161 98),Z3341⟩,⟨(R u1 Z420 1),Z1440,Z2337,Z3670⟩,⟨Z653,Z1769,Z2597,Z3868⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z2196 u59 59),Z3495⟩,⟨Z489,(R u32 Z1503 32),Z2365,Z3749⟩,⟨Z722,(R u34 Z1801 34),(R u56 Z2653 56),(R Z3900 u87 87)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2008 u111 111) u119 119),Z2977,Z4008⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,(R u18 Z1306 18),Z2235,Z3543⟩,⟨Z542,(R (R Z1549 u93 93) u96 96),(R u63 Z2399 63),Z3800⟩,⟨(R u32 Z791 32),Z1872,(R (R Z2722 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨(R u82 Z1010 82),Z2044,(R (R Z3096 u59 59) u64 64),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4058 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R (R Z2116 u97 97) u121 121),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z378,(R u32 Z1399 32),Z2320,Z3632⟩,⟨(R Z616 u108 108),(R u98 Z1739 98),(R (R Z2538 u97 97) u121 121),Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2787,Z3951⟩⟩,⟨⟨⟨Z186,Z4107,Z186,Z186⟩,(R (R Z1153 u31 31) u55 55),Z2171,Z3388⟩,⟨(R u1 Z426 1),(R (R Z1445 u91 91) u96 96),Z2344,Z3704⟩,⟨Z674,Z1779,(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨(R u82 (R Z916 u66 66) 82),Z1967,(R u57 Z2922 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u57 Z1239 57),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3512⟩,⟨(R Z507 u66 66),Z1510,Z2370,Z3759⟩,⟨(R u79 Z755 79),(R u98 Z1826 98),(R u56 Z2666 56),Z3907⟩,⟨(R u18 Z974 18),(R u56 Z2014 56),Z3004,Z4016⟩⟩,⟨⟨⟨Z310,Z4151,Z310,Z310⟩,(R u82 Z1328 82),Z2241,Z3575⟩,⟨(R u79 Z551 79),(R u32 Z1620 32),Z2448,Z3806⟩,⟨Z795,Z1880,Z2745,Z3929⟩,⟨Z1025,(R Z2060 u120 120),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4038 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
