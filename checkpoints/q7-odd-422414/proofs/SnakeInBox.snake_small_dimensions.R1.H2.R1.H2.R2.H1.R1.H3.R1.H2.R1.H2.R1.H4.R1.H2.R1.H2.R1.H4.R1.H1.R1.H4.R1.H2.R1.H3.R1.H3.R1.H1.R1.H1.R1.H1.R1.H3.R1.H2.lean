import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539307) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 58829174300683) (lf 136904835670185)) (node (node (lf 3154239499) (lf 100066027552796) (lf 3154239499) (lf 3154239499)) (lf 11142112670088899674150) (lf 132505178595533) (lf 16309313715)) (node (node (lf 954848893111279762) (lf 126458870415456) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685090997) (lf 15101255893) (lf 8657969249)) (node (lf 51131384569883) (lf 68723570860061) (lf 9298167940976811344076) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 8855446076609772716176) (lf 139104933028021)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 1117015867253227720) (lf 3244303)) (node (lf 10551960966120767406094) (lf 516143) (lf 12987084341976450695248) (lf 3440975))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 15906480269) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 133605361377491) (lf 2072811)) (node (lf 10805780631) (lf 11511308765289616048152) (lf 990912328639266970) (lf 3260709)) (node (lf 88521223381137) (lf 12027736550504451858438) (lf 16242262243) (lf 3440987))) (node (node (node (lf 95117487743115) (lf 128652524994576) (lf 95117487743115) (lf 95117487743115)) (lf 7315365933) (lf 113813011087502) (lf 132507057660081)) (node (node (lf 12013707411) (lf 128656685744206) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 14295916693) (lf 14020102025498824900700)) (node (lf 6107389979) (lf 33539064422427) (lf 105181121531399715324264476) (lf 3162419)) (node (lf 56628540153895) (lf 14027399367) (lf 66528037642343) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 120410416455883) (lf 1925227)) (node (node (lf 5301985295) (lf 117658213859356) (lf 5301985295) (lf 5301985295)) (lf 97318524510375) (lf 114912858284177) (lf 68727597867123)) (node (node (lf 1677910035) (lf 136354475212896) (lf 1677910035) (lf 1677910035)) (lf 16443220149) (lf 16711950551) (lf 3227907)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 6510338135) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 7315529805) (lf 62129722712109)) (node (node (lf 44533509529617) (lf 131953610063926) (lf 44533509529617) (lf 44533509529617)) (lf 11216124826914660876304) (lf 63228026200147) (lf 1135041812513849524)) (node (lf 118209782145171) (lf 101167352135846) (lf 1794139) (lf 3522841)) (node (lf 10551960982613441822734) (lf 1745101) (lf 12987084341976450596896) (lf 3244369))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 43435743043599) (lf 1080994218401956012)) (node (node (lf 7674638256168252833928) (lf 1785946) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284424723) (lf 1089990970954121427) (lf 1990875)) (node (lf 10805780617) (lf 136901614297257) (lf 68725987057755) (lf 3211559)) (node (lf 88521156264080) (lf 127008023109831) (lf 1612345848116297798) (lf 3178845))) (node (node (node (lf 112711552835723) (lf 138548129792016) (lf 112711552835723) (lf 112711552835723)) (lf 15906218155) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 1089973376486105234) (lf 14832803989) (lf 16980484317)) (node (lf 102814874558611) (lf 11584834534455803985946) (lf 123709890977949) (lf 3359031)) (node (lf 56628540137479) (lf 1712329) (lf 66527500754985) (lf 3424615)))) (node (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 129206375243915) (lf 1630362445917470762)) (node (node (lf 96216999387271) (lf 128653330300956) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 132506252353741) (lf 68727329415221)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796951) (lf 16711868569) (lf 3350935)) (node (lf 2214813719) (lf 139100905971869) (lf 6376087631) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (lf 58827831894059) (lf 14832738507) (lf 68727060930605)) (node (node (lf 97316511015053) (lf 113262180548666) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849705) (lf 63227757748243) (lf 13872528070710125199416)) (node (lf 963870386017198226) (lf 100617260679318) (lf 50033349713947) (lf 3440927)) (node (lf 6509830173) (lf 56630151028807) (lf 1859683) (lf 3359063))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 1053937981860438154) (lf 12322848423038629232654) (lf 70926084186217)) (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (lf 11289668611578937106450) (lf 1089990970954113170) (lf 1794235)) (node (lf 1269787) (lf 833265998702641304) (lf 68725718605853) (lf 3309867)) (node (lf 160532187676712) (lf 963883583378350214) (lf 128108608413863) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 1245208) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 53331750412305) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171315) (lf 1540282755446358038) (lf 1056831)) (node (lf 120409073885339) (lf 12550824107) (lf 121510733389981) (lf 3506487)) (node (lf 127005338443943) (lf 1646729) (lf 136905372803303) (lf 3178857)))) (node (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 1053955576194228362) (lf 15906726059)) (node (node (lf 113811198697607) (lf 102266795671606) (lf 113811198697607) (lf 113811198697607)) (lf 96218677297294) (lf 123709085524113) (lf 13724936103172250435636)) (node (node (lf 5838659591) (lf 136355146301546) (lf 5838659591) (lf 5838659591)) (lf 11437260579666835947542) (lf 16711950537) (lf 3514795)) (node (lf 4228079639) (lf 4228341807) (lf 778319) (lf 3342663))) (node (node (node (lf 900812294652502150) (lf 3391869) (lf 900812294652502150) (lf 900812294652502150)) (lf 10994736874783114616842) (lf 15906513101) (lf 139104396091627)) (node (node (lf 97317584773263) (lf 126456320278586) (lf 97317584773263) (lf 97317584773263)) (lf 797232803100295312) (lf 120410953392339) (lf 16712114361)) (node (lf 10330428900450345598996) (lf 66524279136297) (lf 12765570287405265141786) (lf 3277089)) (node (lf 53328528777241) (lf 56630151012359) (lf 194621209395299) (lf 3490135))) (node (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 114363102478534) (lf 13577380161132188794928)) (node (node (lf 5570256915) (lf 117661569302606) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 7852499029) (lf 68727329366109)) (node (lf 3959644179) (lf 1116994424494424216) (lf 53332555702301) (lf 3457327)) (node (lf 12081004712) (lf 5436416071) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 53331750363153) (lf 1666395641519816754)) (node (node (lf 117108525670547) (lf 128657491050586) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 14430134423) (lf 8658067569)) (node (lf 981886983818403986) (lf 1548349) (lf 123709890863261) (lf 3309881)) (node (lf 127005875364007) (lf 58829174317131) (lf 136904835915945) (lf 3391851))))) (node (node (node (node (node (lf 141838208024582) (lf 3178861) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981128999046) (lf 58829979607051) (lf 1080992019110232232)) (node (node (lf 5301723147) (lf 102265050841116) (lf 5301723147) (lf 5301723147)) (lf 11142112670088899674126) (lf 114912858316945) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 16711868629) (lf 3162371)) (node (lf 121508719730843) (lf 68723570745373) (lf 9298167940976811344028) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 6241755211) (lf 1941613)) (node (node (lf 26940249612303) (lf 123157516910646) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688745) (lf 1728595) (lf 136905641074869)) (node (node (lf 100615582834823) (lf 136355683172466) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 1008923978503880856) (lf 3375377)) (node (lf 10551960982613844508694) (lf 178126521466952) (lf 12986944728738600452128) (lf 3457359))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 8707854109071898132620) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 138550948364346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 120410953375891) (lf 2072795)) (node (lf 10268893321) (lf 101717107974297) (lf 1810525) (lf 3309861)) (node (lf 123705863938201) (lf 118211393167559) (lf 1892455) (lf 3473755))) (node (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 1712209) (lf 132506789224625)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 1810645) (lf 14020102025498824900668)) (node (lf 50031738707987) (lf 32439015923739) (lf 123709890978005) (lf 3277107)) (node (lf 30239724199943) (lf 1646791) (lf 62129454243913) (lf 3342691)))) (node (node (node (node (lf 9799024774) (lf 3285391) (lf 9799024774) (lf 9799024774)) (lf 7046766631) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 81605370723237347941498886) (lf 119857237147676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 132506252353743) (lf 66528306159701)) (node (node (lf 1677910023) (lf 138553498501216) (lf 1677910023) (lf 1677910023)) (lf 16443154581) (lf 15101255833) (lf 3260675)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 6510338127) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026571307) (lf 7315628109) (lf 68726792478797)) (node (node (lf 82209907429036952849072140) (lf 136351656640566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524526737) (lf 63227623530515) (lf 1135043461982617780)) (node (lf 118209782145159) (lf 101167352135830) (lf 51133398278219) (lf 3244315)) (node (lf 1318945) (lf 14228750536) (lf 15101305041) (lf 3277139))) (node (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 12322848423588720623686) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 981902380739747986) (lf 1990843)) (node (lf 12416458905) (lf 136901614297241) (lf 53332555816989) (lf 3309863)) (node (lf 123156108116120) (lf 118211393151111) (lf 1612345848116297766) (lf 3244381))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 62127843434569) (lf 132506990543024)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 1761367) (lf 16980484285)) (node (lf 120407060603027) (lf 11584834533905444192282) (lf 139103053766869) (lf 3408183)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 66528037642313) (lf 3457383)))) (node (node (node (node (lf 4764852231) (lf 3506545) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 129207314800843) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 136349911810076) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688294) (lf 123709085556881) (lf 68727597867093)) (node (node (lf 3691175955) (lf 136354877866086) (lf 3691175955) (lf 3691175955)) (lf 31339772698647) (lf 16711950549) (lf 3416479)) (node (lf 2214813711) (lf 139100905906333) (lf 778331) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 58827026554891) (lf 15906480331) (lf 13429734148749316948012)) (node (node (lf 114908697059469) (lf 117660227125306) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849681) (lf 63228026183699) (lf 1693423836756607032)) (node (lf 963870386017198214) (lf 1515577) (lf 12765570287955625001034) (lf 3473695)) (node (lf 2214797329) (lf 56630687899719) (lf 63229100089443) (lf 3408215))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 1053944578930204810) (lf 114912858300615) (lf 62129722695729)) (node (node (lf 3422740499) (lf 1982578) (lf 3422740499) (lf 3422740499)) (lf 11289920813158069854226) (lf 1744981) (lf 1135040162709586106)) (node (lf 3959660571) (lf 1116994424628740264) (lf 68725987057749) (lf 3326251)) (node (lf 1417385) (lf 1035941177416278150) (lf 127558852821190) (lf 3408225))) (node (node (node (lf 774704907479523466) (lf 113259898847256) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906349229) (lf 62127843434513) (lf 64329148424243)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 1540282755446259734) (lf 778303)) (node (lf 120409073868947) (lf 12550824091) (lf 139103322218709) (lf 3522871)) (node (lf 100616656707719) (lf 15638012041) (lf 132506789404873) (lf 3309929)))) (node (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 1053962173263995018) (lf 130307900137643)) (node (node (lf 783705509597364358) (lf 1490998) (lf 783705509597364358) (lf 783705509597364358)) (lf 1450033) (lf 132505178546321) (lf 136905641320661)) (node (node (lf 5838921751) (lf 138554169589866) (lf 5838921751) (lf 5838921751)) (lf 11437260579666835849238) (lf 15101141145) (lf 3547567)) (node (lf 4228079631) (lf 516155) (lf 1843297) (lf 3342667))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (lf 10994736881380184383498) (lf 14027432077) (lf 132507057873101)) (node (node (lf 114910844559501) (lf 128655343566906) (lf 114910844559501) (lf 114910844559501)) (lf 1080961229026328744) (lf 118211795902611) (lf 16712016057)) (node (lf 10330428900450345598984) (lf 66524279136281) (lf 14832853195) (lf 3178789)) (node (lf 53328528777233) (lf 56630687883271) (lf 133606435250403) (lf 3539287))) (node (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 936862535504150670) (lf 13577380161131920359472)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 6241820693) (lf 68727329366077)) (node (lf 6107127827) (lf 1531963) (lf 68725987057693) (lf 3506479)) (node (lf 1368103) (lf 7047028807) (lf 127558852591782) (lf 3539297))) (node (node (node (lf 3154255887) (lf 126454038577176) (lf 3154255887) (lf 3154255887)) (lf 26941189349415) (lf 62128917192721) (lf 1666395641519685682)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 14430036119) (lf 8658067553)) (node (lf 981886983818403978) (lf 33539064504349) (lf 139103322218653) (lf 3359035)) (node (lf 127005338427527) (lf 58829979623499) (lf 136905372803273) (lf 3441003))))) (node (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (lf 1035927981531652230) (lf 12175256455500821782538) (lf 1117020816129196200)) (node (node (lf 3154239495) (lf 1277980) (lf 3154239495) (lf 3154239495)) (lf 11142112670088899641358) (lf 123709085573321) (lf 1099011914909499570)) (node (node (lf 954862087519273109) (lf 131956428636256) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443187381) (lf 14430150809) (lf 3187075)) (node (lf 6936696433977169445004) (lf 11658900734476825231388) (lf 9298167940976811278492) (lf 3178813))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 7315497035) (lf 68727060930667)) (node (node (lf 44532435656719) (lf 126456051843126) (lf 44532435656719) (lf 44532435656719)) (lf 62125695688721) (lf 50033618231379) (lf 1135043461982863572)) (node (node (lf 118207768879239) (lf 138554706460786) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 1117010369560772760) (lf 3490065)) (node (lf 10551960982613844508686) (lf 1679561) (lf 12987084341976450695200) (lf 3490127))) (node (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 1695823) (lf 132507057627309)) (node (node (lf 7674638256168252850316) (lf 1687630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 133605092909203) (lf 2072763)) (node (lf 10805780629) (lf 136901614297269) (lf 53332555817045) (lf 3326245)) (node (lf 123705863938193) (lf 127007486189767) (lf 57731273482279) (lf 3490139))) (node (node (node (lf 95118293049483) (lf 133050571571216) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 53331750412365) (lf 132506990739664)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 837769598330101906) (lf 2007253) (lf 14020102025498824769596)) (node (lf 50031738707979) (lf 11584834534455804051498) (lf 123709890977997) (lf 3309875)) (node (lf 56628540203047) (lf 15638012103) (lf 62129454243881) (lf 3359079)))) (node (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 113813212455051) (lf 59930564976683)) (node (node (lf 96216999387275) (lf 123155772080156) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 123709085573265) (lf 66528306159669)) (node (node (lf 3691192343) (lf 128658296356966) (lf 3691192343) (lf 3691192343)) (lf 9002857885867424759956) (lf 16711868617) (lf 3293443)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 794719) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 7315496973) (lf 68726792478765)) (node (node (lf 82209907429036952849072136) (lf 138550679928886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849709) (lf 63228026216531) (lf 2039929)) (node (lf 819738705199775878) (lf 828762948696850582) (lf 51133398278171) (lf 3359007)) (node (lf 2214830105) (lf 1630279) (lf 15101206689) (lf 3293523))) (node (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (lf 129205167022219) (lf 12322848423588720623630) (lf 1135039063399170220)) (node (node (lf 1812111379) (lf 1884262) (lf 1812111379) (lf 1812111379)) (lf 63225610002451) (lf 1089988771796639890) (lf 1925339)) (node (lf 12416393353) (lf 136901614280857) (lf 68725718605909) (lf 3326247)) (node (lf 123156108083344) (lf 127007486173319) (lf 1612345848116068390) (lf 3342685))) (node (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 44535523123217) (lf 132506722107568)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 3825639475) (lf 47834326425623) (lf 1139544861982818492)) (node (lf 102814874558603) (lf 12685107379) (lf 121510733455517) (lf 3424567)) (node (lf 10847144912192706764806) (lf 14027399305) (lf 13282196222757367775272) (lf 3506535)))) (node (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 120410416439435) (lf 1630361895557480490)) (node (node (lf 113811198713999) (lf 138548935098396) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688270) (lf 132505178579089) (lf 68727597867061)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 30239992635415) (lf 15101239449) (lf 3449251)) (node (lf 2214780943) (lf 1135011022429913260) (lf 6376054863) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 13758980237) (lf 13429788191944845393964)) (node (node (lf 97316511015049) (lf 119859250413626) (lf 97316511015049) (lf 97316511015049)) (lf 132503030833297) (lf 12470404365078758055954) (lf 1693423836756508728)) (node (lf 963870385950048390) (lf 66524279136309) (lf 12765570287955625000986) (lf 3490079)) (node (lf 6509830169) (lf 56630687948871) (lf 194620672491619) (lf 3424599))) (node (node (node (lf 13624270987) (lf 1179664) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 114912858267791) (lf 13577380161132188991568)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 6241820755) (lf 2072701)) (node (lf 6107144219) (lf 1116994424628740248) (lf 53332555767837) (lf 3408175)) (node (lf 1482921) (lf 1035945575462789254) (lf 127558852821158) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 62128917192781) (lf 63228563054643)) (node (node (lf 99516071190675) (lf 123159932829786) (lf 99516071190675) (lf 99516071190675)) (lf 7852204085) (lf 12617996332616565440534) (lf 210015311609918)) (node (lf 120409073868939) (lf 12550758555) (lf 123709890928797) (lf 3211577)) (node (lf 127005875314855) (lf 1663051) (lf 132506789404841) (lf 3342697)))) (node (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 1053962173398212746) (lf 15772442795)) (node (node (lf 927820697673220230) (lf 113261912113206) (lf 927820697673220230) (lf 927820697673220230)) (lf 26941189365777) (lf 132506252353681) (lf 136905641320629)) (node (node (lf 47832446984199) (lf 133057014022256) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 16711950489) (lf 3383707)) (node (lf 4228046863) (lf 4228309039) (lf 70925010313297) (lf 3359055))) (node (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 15906611405) (lf 132507057873069)) (node (node (lf 114910844690577) (lf 131953878499386) (lf 114910844690577) (lf 114910844690577)) (lf 1080961228892078224) (lf 120410819158163) (lf 136905574121656)) (node (lf 84122774184073) (lf 66524279021593) (lf 14698569931) (lf 3195173)) (node (lf 53328528744465) (lf 12027664488512367419398) (lf 15705358563) (lf 3359067))) (node (node (node (lf 7453250302387237781643) (lf 123154966773776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 114363102478478) (lf 132507057856721)) (node (node (lf 10134659219) (lf 123159127523406) (lf 10134659219) (lf 10134659219)) (lf 133602810945683) (lf 1745107) (lf 68727329235005)) (node (lf 3959644171) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 30239724216359) (lf 7047094345) (lf 127008761233574) (lf 3162467))) (node (node (node (lf 5301739535) (lf 136349643374616) (lf 5301739535) (lf 5301739535)) (lf 26941189349391) (lf 101553310987325458780586000) (lf 1666395090623021106)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 118211661586583) (lf 8658034801)) (node (lf 981886983751221386) (lf 68723570860085) (lf 139103053717661) (lf 3391803)) (node (lf 127005875298439) (lf 58829979639883) (lf 136905372803241) (lf 3457387))))) (node (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 12175328513094859710474) (lf 1117024664621220008)) (node (node (lf 5301723143) (lf 113260167282716) (lf 5301723143) (lf 5301723143)) (lf 11142112669538808283150) (lf 132505178595529) (lf 2007157)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 15101255881) (lf 3195139)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 6510338139) (lf 3244349))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 6241787981) (lf 62129722712141)) (node (node (lf 44533509398543) (lf 128655075131446) (lf 44533509398543) (lf 44533509398543)) (lf 11215841098488869093392) (lf 63227757764691) (lf 1117027414004367540)) (node (node (lf 118209782161559) (lf 138555109113976) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 1117015867118911640) (lf 3522833)) (node (lf 10551960982613844475918) (lf 1745097) (lf 106390194929471084095471648) (lf 3539279))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (lf 102816082649227) (lf 44535523139599) (lf 1135039063399415980)) (node (node (lf 7674638256168252850312) (lf 1753174) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225475784723) (lf 133605361344659) (lf 1990891)) (node (lf 10268876937) (lf 101717107875993) (lf 53332555817037) (lf 3162407)) (node (lf 123705863905425) (lf 113812943986823) (lf 57731273252903) (lf 3539291))) (node (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (lf 11611234445) (lf 62127843434573) (lf 132506990739632)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 1089971177462849682) (lf 1745045) (lf 14020102025498287898684)) (node (lf 85232590957988797898440714) (lf 11584834534455804051482) (lf 139103322218715) (lf 3326259)) (node (lf 56628003266567) (lf 13490512009) (lf 66527500755017) (lf 3408231)))) (node (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 120410282221707) (lf 1630362445917470794)) (node (node (lf 113809185431691) (lf 126454307012636) (lf 113809185431691) (lf 113809185431691)) (lf 96218744414351) (lf 132505178595473) (lf 68727329415253)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 1499191) (lf 14430052505) (lf 3326211)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 6376087639) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 32438747488267) (lf 14027432139) (lf 68727060930637)) (node (node (lf 79724190736521) (lf 1523770) (lf 79724190736521) (lf 79724190736521)) (lf 97318524493969) (lf 50033618214931) (lf 1693423836756607080)) (node (lf 963853893275631750) (lf 101167352037526) (lf 51133398212635) (lf 3408159)) (node (lf 2214830097) (lf 47834058006599) (lf 123709823778976) (lf 3342675))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 1053944579064430763) (lf 12322848423588720590862) (lf 1974385)) (node (node (lf 3422724115) (lf 1917034) (lf 3422724115) (lf 3422724115)) (lf 63225878437907) (lf 1089990970819895442) (lf 1925307)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 68725718605901) (lf 3162411)) (node (lf 1008894837687255184) (lf 127008023044231) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 62128917192783) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 1540282755446358086) (lf 1056863)) (node (lf 120407060603019) (lf 12685107371) (lf 139103053766861) (lf 3473719)) (node (lf 100617059377319) (lf 1908937) (lf 13282196226605859799080) (lf 3539303)))) (node (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 129206509461643) (lf 15906726091)) (node (node (lf 113811198697611) (lf 1425454) (lf 113811198697611) (lf 113811198697611)) (lf 96768768655502) (lf 132506252353737) (lf 13724936101522781667380)) (node (node (lf 3691175943) (lf 131957099724906) (lf 3691175943) (lf 3691175943)) (lf 11437260579666835947558) (lf 16711852185) (lf 3482023)) (node (lf 1812127759) (lf 4228341815) (lf 778327) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833034) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 114908697059465) (lf 123157785346106) (lf 114908697059465) (lf 114908697059465)) (lf 132503030800529) (lf 12470512451469814947858) (lf 16712114409)) (node (lf 1253401) (lf 31339772715033) (lf 12765570287955624935450) (lf 3522847)) (node (lf 6509830161) (lf 47834057990151) (lf 194621209362531) (lf 3473751))) (node (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 113813078204559) (lf 13577380161132188991536)) (node (node (lf 3422773267) (lf 2064508) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 7852433491) (lf 70926889361469)) (node (lf 50031738724379) (lf 1116994424628641944) (lf 68725987057741) (lf 3440943)) (node (lf 1482925) (lf 1646665) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 918828892453732493) (lf 119856968712216) (lf 918828892453732493) (lf 918828892453732493)) (lf 8707709976289488486540) (lf 62128917192777) (lf 1666395641519816786)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 7852236853) (lf 14430134471) (lf 8658067577)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 139103322218701) (lf 3277113)) (node (lf 100617059360903) (lf 50033081294923) (lf 136904835915977) (lf 3359083)))) (node (node (node (node (lf 10134610055) (lf 3228021) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 1679437) (lf 15772246187)) (node (node (lf 927837190347636870) (lf 117659958689846) (lf 927837190347636870) (lf 927837190347636870)) (lf 62125695688749) (lf 8265082710607389065360) (lf 139104933028053)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 16711753881) (lf 3162383)) (node (lf 10551816850932691550222) (lf 516151) (lf 53332555735073) (lf 3408207))) (node (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 14832738445) (lf 139104127639757)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 133604958691475) (lf 2072819)) (node (lf 10268893333) (lf 11511025036863824265240) (lf 14698569883) (lf 3227941)) (node (lf 10625756950164750401552) (lf 12027736546106405347334) (lf 16242229475) (lf 3391835))) (node (node (node (lf 86321394720907) (lf 126453501706256) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 114363102445710) (lf 132507057856689)) (node (node (lf 10403094675) (lf 126457662455886) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 14832804051) (lf 68726792364093)) (node (lf 6107127819) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 56628003282983) (lf 5436416009) (lf 1908841) (lf 3228003))) (node (node (node (lf 43433863553039) (lf 138548666662936) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 123709085573325) (lf 16443662563)) (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 16443154611) (lf 118211594469526) (lf 8658034785)) (node (lf 1286173) (lf 68723570860077) (lf 139103053652125) (lf 3473723)) (node (lf 819750800968704134) (lf 50033081278475) (lf 132506789159081) (lf 3506539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a642a82a5112d 0x1172495c3e90755 0x1722496c46107c2 0x1ec141492f875a) (w 0x24ce42187e49263 0x1d5a396c8430e59 0x120c22e4757905e 0x20b249bc095126b)) (q (w 0x58445b4939905e 0x24f62dd85d29277 0x1f5249fc50f0755 0x20b64168941905e) (w 0x1aba4a1c6b30b52 0x1cb43e849458bc2 0x252642586f4928f 0x253639a894b8e32))) (q (q (w 0x210437a494f834e 0x254e41489518e3a 0x1f424aac8431051 0x210c42049579086) (w 0x256e37a89598fa2 0x24cc414495d8b52 0x17844a285c912bf 0x1e4c3e7874292c3)) (q (w 0x1aca4b1c3a303a2 0x1c5c3f5496592a6 0xcaa4b3c5cf0fd7 0x254c4a24969842a) (w 0x1da64aa876892d7 0x24aa4aac2190c0d 0x25b622f892b885e 0x21044b7c8431019)))) (q (q (q (w 0x178437a865b12e3 0x120c24483aa92e7 0x20c638c883092eb 0x69439bc71b0e6d) (w 0x25de37a884d02c2 0x18d43c788271009 0x1f6439246358746 0x25e612482988e4b)) (q (w 0x21324bdc1e50501 0x1cca4bec6f50e36 0x117a4bfc7591022 0x41c1954981875a) (w 0x26161cc88969307 0x6924c3c39f1135 0x25b4230498982c2 0x262e118828292db))) (q (q (w 0x263647583c911ed 0x1d824c7c48d08bd 0x744169873b1066 0x264620684588ec3) (w 0x1b8a182c3050d55 0x1aae37b869506fa 0x264e33684390ccd 0xeaa3f2c96f0fc9)) (q (w 0x26561f083d30902 0x69a4cbc97f0349 0x26661cf81b5021a 0x232a4cdc2f905c9) (w 0x159c46b499d8386 0x19924cfc8c91196 0x137449549a18c72 0x2696413878e9347))))) (q (q (q (q (w 0x269e2ae83a30f96 0x17c44d4c1f90ba9 0x234444b889b119a 0x20ec3e949ab91aa) (w 0xd1c0a749ad9072 0x26c63ec87d6935f 0x1e924d9c8110f45 0x26d63ad87a58fb2)) (q (w 0x169a38ac7150ed9 0x16340d089b7928e 0x5bc00549b99196 0x210c3de49bb82d6) (w 0x1e024dec7d10f7b 0x20ec3be47818e32 0x1f124e0c72f137f 0x5b400547818f02))) (q (q (w 0x1ef441b49c382d2 0x271e24283aa938b 0x271a4e4c3c908b1 0x211c37a49c78aca) (w 0x15dc23f85ae908f 0x272e28d85150756 0xeaa4bec97d0ee5 0x24fa2b9c5770ae6)) (q (w 0x1c5c3ac493f8a0a 0x5ec0048178939b 0x5ee23f83aa82f3 0x165c46349cf918a) (w 0x20c641886b293a3 0x1ed24e9c7190ee1 0x275e39889d5905e 0x210c3d849d989e6)))) (q (q (q (w 0x1cc24edc8290f63 0x204442449dd8e2a 0xa143acc6f50eb2 0x1d7638d875c93bf) (w 0x1e82418c8310f71 0x7e419849e193aa 0x15be2b783aa93c7 0x20e24f2c7b10fa1)) (q (w 0x1c6439a49e79076 0x1dd441a873c8e33 0xd2c195473583a2 0x27ae3c683a293d3) (w 0x1c460e887110e89 0x1daa3a2c2490525 0x27b618e8367137e 0x1f444f7c8430f39))) (q (q (w 0x27ce24b857293e3 0x1ecc4fac83b0f7d 0x67a4fcc53513ef 0x1bdc46a419f93ba) (w 0x27f633a85ce93f7 0x1cca4ffc6fd11a9 0x1bfc46a4a019366 0x1fac3db4a039196)) (q (w 0x1d5c3b64a058b9a 0x116402a809a8eaf 0x27640d3476d88be 0x282641787a0940f) (w 0xa62505c1f90bb5 0xf5402d8a0d83f2 0x283e04b845f08ba 0x284648884ad11ed)))))) (q (q (q (q (q (w 0x284e46484ad11a5 0x225a50ac6d10d96 0x1b1c5094a178742 0x17842e64a198d9a) (w 0x28762d989029437 0xa5250fc571030d 0x288e04b8a21848e 0x1992512c2ad1325)) (q (w 0xfac3024a278c8a 0x212a514c66b0cce 0xb7c195484b8fb2 0xfbc3364a2b823e) (w 0x1c5c4074a2d87d2 0x242c2a888f4901f 0x10e43264a2f911a 0xe9c1d484a08c9b))) (q (q (w 0x20a442187f69463 0x28ce1e6845e8fef 0x28d61c0823106d1 0xd561ab81d506a9) (w 0x106a1abc82f1031 0x28de22f8461085e 0x28e60268053017d 0xae2421c8431029)) (q (w 0x210c4064a3b8436 0x28fe41486b4947b 0xa1a415c9e71055 0x20cc38147578eae) (w 0x744001873b1483 0x291611582331487 0x205a345c68b0d65 0x210c4144a479076)))) (q (q (q (w 0x292e14d866a9493 0x1f9a526c231050d 0x19f42e788171076 0x1c143818002902f) (w 0x1c161f083d48e07 0x1ad2527c6890cf5 0x1172528c31b0ed2 0x94a382c4610e0a)) (q (w 0x20ec3aa4a5384c6 0xa64529829694ab 0x296624383aa94af 0x7c52dc0e50015) (w 0x1c6e38d878294bb 0x173a3c1c6890dc9 0x104c2304a5f83ca 0x28fe2f08a3e94c3))) (q (q (w 0x298e23d82a50cb5 0x15ba3cec96f0f39 0x1394353456b8ad6 0x4340cf83188adf) (w 0x1ff20cfc2cb0676 0x29963bf896f9022 0x299e132826b0529 0xd9a534c2130529)) (q (w 0x8c43094a6b8596 0x184c532836894db 0x20ec3fc4a658462 0x73a538c76b14df) (w 0x198432441cf891e 0x206441787fa94e7 0xd9240cc6770c1e 0x17cc3324a758e36))))) (q (q (q (q (w 0x1fe652a87f894ef 0x271a52ac68911d1 0x189437349c78ac6 0x29ee36688c894f3) (w 0xeaa53ec33b11a9 0x29fe27f83c30a02 0x1054204800b0986 0x2322540c5931192)) (q (w 0x4a40058593082a 0x2a162c988c89507 0x2a064e88a831501 0x2a0e27f83e307a5) (w 0x2a04543c5991189 0x117a540c58d1196 0x13744958a898042 0x944e8802909fe))) (q (q (w 0x2a062cc88c51502 0x2a1c014802108c2 0x2a3631286589517 0x1fa2547c6d1115d) (w 0x25a4100482f905e 0x2a46174832a92d3 0x273a549c3c908c1 0x116254ac8c5090a)) (q (w 0x14422e4a9789ee 0x2a5e54a8a969533 0xeaa54dc8c50972 0x15941d54a9d8786) (w 0x1441e18541153f 0x802550c45d08b2 0xcac0e48215012a 0x26ec07585af08ba)))) (q (q (q (w 0xf2428585650a82 0x2c09484ff14fe 0x2a52550c5011542 0x232454d8aa10a02) (w 0x23142c685931196 0x27445408a8b0b32 0x2a2e1c088849503 0x9416589ed1376)) (q (w 0x235c45788d3020e 0x1b44364815114fe 0x1bcc2b185410d86 0x2a0444d89d103b6) (w 0x11fc2228a95150a 0x9401484fe93db 0x2a8627183aa9537 0x232a551c43707d2))) (q (q (w 0x27b64f68aa58b1a 0x15042b28a9d08b1 0x264c3234a9d8a02 0x1cc22186c30d9a) (w 0x2a741d589bb0aca 0xf0c2c988c90a02 0x117422c8097012a 0x80c0e982130432)) (q (w 0x27245528a81040a 0x116a102c9d113da 0x27b410280210052 0xf0c22c4205950e) (w 0x166454b88c493db 0x2a12540c20513a2 0x8144e88a810972 0x10241d54205954a))))))) (q (q (q (q (q (q (w 0x166446588c50a02 0x2a1410289d10b1a 0x8142838aa4840b 0x75c15e420593a2) (w 0x2a5e14c88969503 0x1994335821f0c09 0x231a553c8d1153b 0x141c1d54aa989fe)) (q (w 0x8c454b4aab8a02 0xcbc44d4aad844e 0x13fa557c3330676 0x14641d54ab18796) (w 0x19dc52486b29567 0x292e3118a4a9493 0x2a142048aab13a1 0x74c1ac4ab5954a))) (q (q (w 0x2ad655a8a86956f 0x16cc38e88150ced 0x177435988cd1052 0x235c46785c10d12) (w 0x1bbc55786c30d9a 0x22ba40ac8d3040a 0x128c40a4aaf8462 0x142c28488d510e2)) (q (w 0x2a944e884ff0982 0x137c1d544c1950a 0x2ae628389d0902b 0x195c14085c50c21) (w 0x1c5c40687550ffa 0x1df43bf871d0e26 0xe0431283690ef6 0x171611886f30dde)))) (q (q (q (w 0xcc4469819f1135 0x21c446a81ad0d92 0x3ac457850b0a12 0x2c4e8888502e6) (w 0x1e401180511376 0x2ad410286f308ba 0x67e0a888c90982 0x2a1a389c563153d)) (q (w 0x2ae41d5419f833e 0x1c5e46485630aca 0x1c5c2a084f713a1 0x130455a88c9033e) (w 0x24a42e2419f8b26 0x1b0446b44c1912e 0x29fa38bc8cf0b8b 0x231454a847f0972))) (q (q (w 0x27442c985991192 0x2aaa0cfcaa5033e 0x1dee552871d8aca 0x1dfe46685b3119d) (w 0x2aac4e7840908b5 0x2c01385070a02 0x273e4628a5d01ca 0x273c2a084091555)) (q (w 0x2a940cf8599118a 0x105454349cf8ef6 0x1dee4e7877b0a82 0xf2446884c11199) (w 0x1174230848d0916 0xa6446b88cf118a 0x221436186cd0b32 0x5bc02b8051115e))))) (q (q (q (q (w 0x1dec0a8805902ea 0x8165528205139e 0x67e10284f9033d 0x2a12102c6cb11a5) (w 0x25bc309419f833e 0x67e0cf89d08983 0x11620bdc48502f5 0x854100477b8916)) (q (w 0x25a64b48330939f 0x29043c649d181d6 0x290a3c6c3a30006 0xeaa520c2c10592) (w 0xea42924497892e 0x1bec46b4a5d874a 0x2a161f183d094ff 0x160e2c183a90b09))) (q (q (w 0x204a2c2c47b0b51 0x104c22c4a878fb2 0x2a964a385a4953f 0x2ad62cb810f0345) (w 0x1cba55cc2d70655 0x1a244b24abb9076 0x2afe4ad85a4957b 0x14cc560c9f51089)) (q (w 0x1bec2a48ac38dea 0xffc3c64ac58b0e 0x10f43254ac787ee 0x18541b1867c9593) (w 0x2b36312860e9597 0xf9e00e83e70071 0x68a567c5f10cd9 0x1efa568c1610736)))) (q (q (q (w 0x26943d447bf9576 0x1e3223ec47d0746 0xeaa3d4c4af094a 0x2aca4d2c51b0a2a) (w 0x124424b4ab38a26 0xff40aa8536892f 0x19941378ac89577 0x20443e14ad38cda)) (q (w 0xff430a85330ffa 0x2c11f81d88ffb 0x2b5e0fd81f115ab 0x28b433386450755) (w 0x2b6e4a385a895b3 0x2b761cd81530345 0x14da56fc3c909fd 0x29a414c4ae18a92))) (q (q (w 0x117c010876c94d3 0x2a6602c8a9895c7 0x1692422c8450de9 0x1f12572c535137a) (w 0x1e243cd494b9296 0x2b9e00184070e1e 0x1952543ca870fad 0xc62574c5e308ee)) (q (w 0x274c3dc497d92fa 0x1bd2575c31913a7 0x1e8c40888499092 0x68a408c4510f47) (w 0x277418c4aed929a 0x1ed44a085a493bb 0x13c44eb81a68f6b 0x275e56d81a29283)))))) (q (q (q (q (q (w 0x46c4ecc9d90345 0x17c02e4adb873e 0x7d42fa85d495df 0x2bce23485a895e3) (w 0x1ee257ac2130401 0x13cc425c6f51096 0x25364a68ad095ef 0x20e441dc83b1089)) (q (w 0x2afa57cc6e11073 0x1e541d14afb8a92 0x2bf6018814e8f2b 0x210642089570b41) (w 0x2bda3dcc7d90f71 0x21324abc11b073e 0x2bde37a836b0e36 0x26a3b9c78b0ee5))) (q (q (w 0x118c22c4aff838e 0x117401184589603 0x1f6441f86e69607 0x20fe2d287d78fae) (w 0x2c0a582c38106cd 0x6ac2d74b078916 0x2c2e3b9831c9613 0x2c3622c8b0307a9)) (q (w 0xca419580250401 0x2c460b08af6961f 0x1bd2589c11b0345 0x17842e4497192e2) (w 0x2c5e10d832e962b 0x175258cc0e90655 0x2c762fc8b1b83ea 0xf423c7c78f0745)))) (q (q (q (w 0x174c58fc5d50052 0x2c8e1e685dc9643 0x25562e989550bb9 0xda43bec83b0ef9) (w 0x2c960b0836a9077 0x5ec593c40b1619 0x8643014b298756 0x2cb60b085369657)) (q (w 0x2cbe27f81270a4d 0x1bd23c9c7930745 0x97c31a4b318b26 0x20b641686ae8c6b) (w 0x17242e7820b0bdd 0x210642086f49667 0x1f422689f10b4d 0x1f163ec87c493e3))) (q (q (w 0xd9a3ecc11b0631 0x28243f4477d8efa 0x2cc44ac85a68fd3 0x256c2d349598a92) (w 0x1bd456085349413 0x2cc627185ae9583 0x69259ac5f10cc9 0x1bf44a24b3780fa)) (q (w 0x26662c68998928b 0x2b82568c59315a1 0x1bf44b04ae18b0e 0x1616380858492c3) (w 0x2bea589c39f1625 0x16344eb4afb8b0e 0x2b962c38ae493af 0xa4acc58d12b1))))) (q (q (q (q (w 0x1c3c001470d8e1a 0x1c1e38380028e1f 0xa384c7090005 0x1cec0e840038e16) (w 0x1cee39e81d08e17 0x74239ec73f03a1 0x1d0c0e8473f8e82 0xe8e3c883a283a3)) (q (w 0x1c9a37ac84d0de9 0x1e2c39447278f16 0x1d0641987dc8e53 0x1c7a3a1c8330f2d) (w 0x20cc3a3471f9066 0x1d3e419874e8e8f 0x1cea383c8350e0d 0x209c3ef473b906a))) (q (q (w 0x1e46413881e8f17 0x1cf2384c8270e11 0x209c3c7473d904e 0xe40580028f1f) (w 0xe8a39fc80b0e7d 0x1f3c3d643a39016 0x1c363e7870c8f2f 0x1d323c9c7cf0f25)) (q (w 0x1e243a9474d8f12 0x1d9e3c487668ea7 0x29ca387c7890e1d 0x165c58947898872) (w 0xe661cc8a348f5b 0x2bea3e7c005141d 0x165c4ab47dd8df6 0x202e37d89588fbf)))) (q (q (q (w 0x114240fc3ad08b1 0x26cc29c84f5032e 0x211c42489f513aa 0x27d43cf4827908a) (w 0x74c302866c9067 0x2a7441ac64b04de 0x255e0ab8b04909b 0x8024acc3211335)) (q (w 0x10f4335401b8036 0x179c2f489629337 0x273e4e78330941f 0x28d600380e912d1) (w 0x2c32539c9710cb1 0x27842284afb8812 0x2c4e0aa87ac960b 0x69259cc6411539))) (q (q (w 0x106a500c4511402 0x117c22c8b3b80aa 0x19b4137864a967b 0x4543874b3f8cca) (w 0x14da5a0c1a70232 0x55c37389c5938a 0x19525a1c3810aa2 0x154455d497192e2)) (q (w 0x2d1e07484ca968b 0x16ba3d1c7a30899 0x15e42498b49838a 0x2d360ed85da9697) (w 0x29ca5a7c1551569 0x9ac15c4a738c4a 0x2d4e023840496a3 0x2b1a5aac3cf09fd)))))))) (q (q (q (q (q (q (q (w 0x279c3f34b578966 0x14d44fb84f096b3 0x2d76256810f16b7 0x19aa5afc8390dc9) (w 0x182c3704b618c46 0x182e4f385330cee 0x15400283d508bd 0x2c345b2c41b16c7)) (q (w 0x255c339853496cf 0x19cc37249578dca 0x2da6010800a8ce7 0x2b1e1db83af158d) (w 0x201a5b5c7930fe5 0x201e13086330f26 0x13bc307896f0f6d 0x12b41fe83b50b66))) (q (q (w 0x25143fb8acc96db 0x258a3fbc6890b66 0x19e24b1c6310c5e 0x189432a4b6f857e) (w 0x2dce2f88b2096e3 0x255e2a8815712ad 0x2dd60aa85510a69 0x1f0251ac0ef1469)) (q (w 0x37c0814b7786ae 0x13fa5bcc18f0316 0x8c27f4b7b875a 0x2dfe2ef866496fb) (w 0x2102561c3fd1585 0x1c3c3cc484188de 0x15f42bf83aa9703 0x202638888089707)))) (q (q (q (w 0x174a5c2c6250dc1 0x21c3874b878be6 0xf941f086649713 0x19ac1f586669717) (w 0x12dc3cb87e0971b 0xbd434b4b8f8b6e 0x112a34bc6af0d6a 0x10625c8c4270846)) (q (w 0x1f2c2af44198866 0x49427f4b938f1e 0x2e5e21a80c0972b 0x18d25ccc12b16a9) (w 0x178432a865b0856 0x10ac211860e8c6b 0x26b64d685a49737 0x8925c2c6891709))) (q (q (w 0xf942ea4b9d806a 0x2dfc2e44b9f8bba 0x26de4db81a296ff 0x2e861f483ef1341) (w 0x2e8e09281210015 0x16ba5d2c0f301e1 0x188c3374ba7892e 0x2eae1da84ee9753)) (q (w 0x2e9a317c62f0ca9 0x177c5d44bad8a02 0xe942f98b3e9753 0x2ec61708328975f) (w 0xeaa5d9c7111049 0x17b25dac5710ada 0x1f5c2d345ed96d6 0x7fa3ebc55b0702))))) (q (q (q (q (w 0x2ede2ea85d30052 0xcc419782f905d1 0x12c408a84f49773 0x2ef62fd83aa9777) (w 0x2efe28685030755 0x16825e0c5f70ba5 0xf8c5904bc38aa6 0x145c1d54bc58ba6)) (q (w 0x18ec3324bc78a3e 0x1a841a286bc9793 0x1d2e386874a9797 0x2f3642383570ced) (w 0x17325e7c2df0661 0xfd429c4bd18bbe 0xe441c981d897a7 0x2d5e2548b5697ab))) (q (q (w 0x2f225d5c4ad1755 0x212c5d54bc9892e 0x2f5e231866a9097 0x2eba5ecc2b50cdd) (w 0x4340d14bdb87d2 0x2dc62378b7097bb 0x207a5efc06b017d 0xe044ab481f87ea)) (q (w 0x13bc40f853292af 0xeaa40fc7b10f7a 0xf242e94be18c76 0x11641f18b0c97c7) (w 0x2f9e2d985c897cb 0x23c0054be9875a 0x19f4178869897d7 0x5c1df4bed8cee)))) (q (q (q (w 0x11721dfc4f109de 0x7842e54bef80a6 0x46c0d341e18bd2 0x207e256881e97e3) (w 0x7fa5f9c3f508b9 0x10c45504bf58042 0x2fde39b8ad09543 0x11725fcc07908b9)) (q (w 0x102c49a4bfb882e 0x2ff62198664926b 0x2ffe24085f11392 0x2962600c40b08b1) (w 0x17ec59f4a598902 0x27b2601c3ab090e 0xe9459349ed890e 0x3016364841a964f))) (q (q (w 0xf244e48b3b08bd 0xe941d485209677 0x302608d8ad0980f 0x20d2605c3ef0a41) (w 0x2ff459f48358866 0x20d641a8a9c97fb 0x1ad240ac4311029 0x1d8c168495392a6)) (q (w 0x30363c988228ec7 0x303e32a8a870b51 0x1724608c5df167d 0x117c22e83ad0812) (w 0x13fc22b85409827 0x305e11a8614982b 0x176a60cc1fd1645 0x133a60dc1fd079a)))))) (q (q (q (q (q (w 0x39456f4c1d89ba 0x1b0420d4c1f81da 0x174c1f789549843 0x20b641685a89847) (w 0x2f02612c7b91035 0x84c0ff4bc1878a 0x30a621c83aa984f 0x30ae2fc83490d79)) (q (w 0x13ba616c4ad09e1 0x178432d4c2f895a 0x43c25689409863 0x28fe4a88a3e9283) (w 0x11623c0c78106d1 0xf8c59e453b8a76 0xf8c5d08b3c9867 0x1d9c3ca4ba1874a))) (q (q (w 0x1d9e17882d185a2 0x30d62d785190ae5 0x199261bc7a50ffd 0x174a61cc3ab087a) (w 0x11fc5594c3b8be2 0x30fe3868822987b 0x20fa620c6b70cc9 0x1394354483f8ab6)) (q (w 0x258a621c6bd0d53 0x14d24b1c6950d26 0x16ec4aa4c4582ae 0x312602b800a988f) (w 0x312e23084830835 0x25b2626c3810dcd 0x313e55883cb09ba 0x3146047848f08b9)))) (q (q (q (w 0x314e0ac815d0e1d 0x31560ad815f0e19 0x15d62bc85750755 0x309a62bc40b126d) (w 0x2b92613c021051a 0x24414b4c598a96 0x3176156829498b7 0x132a62fc09708c1)) (q (w 0x80c14c4c6189ba 0x12b44fc4c6394d2 0xa414c49f9985e 0x319e16e868498cb) (w 0x2aca503c10f140d 0x17525e4c5131792 0x13745a34c6983e2 0x16944de8532968f))) (q (q (w 0xed45828baa937b 0x14e44fb84ee960b 0x3036606869693ef 0x2692635c48d0b5d) (w 0x5a40c44c6d9696 0x257c2e64c6f81ee 0x37c0c7495f8d6a 0x8641014c718316)) (q (w 0x31d60f8829298e7 0x1d263bc26b0cd5 0x31e60c3818904e2 0x6921ccc1570731) (w 0xeaa63dc1550b26 0x24c22d4c7d878a 0x1fac5bf4c7f8796 0xf2c049845e96ff))))) (q (q (q (q (w 0x320e0ed85dc9903 0x32163fd882f0b95 0xb9a039c26d00e5 0x1b342e04c8785fe) (w 0x322e1568a289913 0x198c14a4c8d83a6 0x32460ed8298991f 0x2ac2642c1db1909)) (q (w 0x39c0054c93983a 0x268e4d1845e992b 0x2a0a64bc62d0dc5 0x24e43584c998986) (w 0x327612c8a429937 0x7fa64fc1f9065d 0x32862e985dd0432 0x2172651c4dd1561))) (q (q (w 0x1fe43094ca5891e 0x329e1e485dc8ff3 0x2a42654c3c91941 0x2ee410081d5042a) (w 0x32ae60e84fe9523 0x32b60f381df1485 0x1282657c2a510a5 0x291c33d4cb1886e)) (q (w 0x32ce3ae82808cf7 0x2b7a65ac2cb062d 0x268e1e48a931346 0x32de26e84f712d9) (w 0x2ee265cc40d08b9 0x177265dca910042 0x1b8a65ec0210046 0x17042ee482b9056)))) (q (q (q (w 0x2cfc1f2845e997f 0x17c42ea4b3f890e 0x330e27286bc9983 0xe5c160837d06c9) (w 0x331655085ae872f 0x1842663c6c10b81 0x30d2664c2310b66 0x28b45f04ccb987a)) (q (w 0x3336218841a97c3 0xf52667c3e507a9 0x17ec3324cd187c6 0x22403d885699a7) (w 0x335e1da844e99ab 0xa1a66cc4730cb5 0x11bc60747598eb2 0x2244a74c0f8e02))) (q (q (w 0x33763ee88c899b7 0x215266fc11b09e1 0x1952670c8cb036e 0x11bc2264ce38df2) (w 0x339e23788c499cb 0x231253aca750de9 0x1c343a84ce98112 0x2da2676c23719d7)) (q (w 0x2da614a829300a2 0x33be1cf839b1131 0x33c61bb86cb05cd 0xff4546879d0899) (w 0x271453c4cf388e6 0x271637986f107fa 0x20ae378882b0d61 0x2da267ac23d03b1))))))) (q (q (q (q (q (q (w 0x1b144574cf7855a 0xcc267dc39b19f3 0x326a67ec1f70246 0x1b84466883d0bc2) (w 0x221414c855103f2 0x33f4005816d00a2 0x1b4446486f106e6 0x189436588d30d12)) (q (w 0x33ca41ec6cf119e 0x2a64dc6f30de2 0x33f604c8cf3812e 0x1e442a8c9b118a) (w 0xa4c14c829b0556 0xccc41e8377063e 0x285c67a834b11aa 0x261c1a1834703b2))) (q (q (w 0x1b3c4678cfb11ae 0xe6c45786d11192 0xa4c18f8376907b 0x20f446882ad19ee) (w 0x285c1cd88af19ea 0x261c1a1834703b2 0x12b41d68aa8907b 0x1ef44998b750b9e)) (q (w 0x188c6454aa98de6 0x20dc5c286e111a2 0x154446685b31552 0x22140ed81f90d12) (w 0xcc446788d31192 0x1b2c36880ed02d2 0x47c16f83770d9e 0xd2c46a86f1107a)))) (q (q (q (w 0x285c1cd88af19ea 0x261c1a1834703b2 0x20aa41eccfb11ae 0x28a446886250bc2) (w 0x234c0fc8689119a 0x1b3c3658293119e 0xde4135827311aa 0x76467d88d7107a)) (q (w 0xd2c1a388af19ea 0xe6c50b89870686 0xa4c44b482b8666 0x2aa621c864a907b) (w 0x2322645c6670cda 0xff44644cff8da2 0x340e1348a289a03 0x225a682c6cb115d))) (q (q (w 0xff467f4d0783ee 0x26164c288ae9a13 0xf42685c3cd0055 0x1b3c4574d0d973e) (w 0x344636388d29a1f 0x344e46683b5118d 0x345610d82150525 0x132a68bc3ad0bb9)) (q (w 0x90452b4d1989be 0x8541484d1b8532 0x11ec4714d1d8436 0x152c44a48e388e2) (w 0x7dc14c4d1f8a92 0x2d0e1fe8b429a43 0x76262cc6f118b1 0xfbc3024d23868a))))) (q (q (q (q (w 0x349e24b866c9a4b 0x220a694c6c1119d 0x199a695c8b70a96 0xff42254d2d8c72) (w 0x34c62628a829a5f 0xcc2699c38b03b1 0xdc41984d3583ee 0x222c2ad88fe9a6f)) (q (w 0x29544724d1f9a3e 0x32ae3658caa94ab 0x33c25adc6f316b5 0x30b269cc37701ce) (w 0x16cc45247b58f6a 0x113c1ed865a9a77 0x1c8c39289ef1026 0x1bcc378802f015a))) (q (q (w 0xfdc3d4472388e6 0x10fc03a472587fe 0x34f636288d69027 0xa5a517cd1f145d) (w 0x175269fccbd03f6 0x1b3c3658d418b82 0x124c24c83aa9a87 0x7c01282968927)) (q (w 0x351615681d88933 0x1b1c2df4d478562 0xfbc59545bf8c42 0x35263548b2b8d7a) (w 0x94a6a5c46f0b4d 0x74c68a829700a6 0x195a6a6c21b042a 0xadc0ec4d4f8bc2)))) (q (q (q (w 0x27842254d51856a 0x125c5d74d5389de 0x17c43334baf874e 0x16441fe87a29aab) (w 0x1bb418086bc8f47 0xff429b4d578d42 0x356e24d83aa9ab3 0x25c637c862512e1)) (q (w 0x8846aec3ef0c0d 0x8c43084d5f8d76 0xfbc1f1893c9ac3 0x35962fc85d49ac7) (w 0xf461e880070995 0x11726b3c05902f9 0x25422e4d698826 0x29fc4654d6b891a))) (q (q (w 0x2d3c4a385a294ff 0x168e37886ef0a96 0x1bbe5c183930dd9 0x259e2d989671091) (w 0xa626b6c3eb0c0d 0x323c3014d6f864a 0xff448d43eb87d6 0x35c617f8328991f)) (q (w 0x2a6b9c80d0ca9 0x2d642e54d758252 0x35de029829296b3 0xcbc19480e705d1) (w 0x35de6bb82969af3 0x33526bdc3a51349 0x2f826bec48b093a 0x2f8664586bd09ca)))))) (q (q (q (q (q (w 0x35fe6bc836d0651 0x12b46168c250cf9 0x87c10c8296984b 0x333c1f5845e9b03) (w 0x2cfe1d28b3e87d7 0x360e1d2841b1259 0x2f726c2c5fd1915 0x1d4c3cd4bdd835a)) (q (w 0x17b61d785ec8ea7 0x361e454846f1139 0x1e226c4c0891139 0x13e45a3478984de) (w 0x2cb62c98b2c968f 0x31ba546c6f91519 0x121c6694c6f870e 0x1e0e37b8782890f))) (q (q (w 0x337a53cc6f914f1 0x163c6164cdf8b2e 0x36361208c5c9b17 0x2aea69ac12b1a69) (w 0x164c5ba4abb8b22 0x2cde2cc8b3696eb 0x2f0a5a2c5911689 0x164c4c445898b12)) (q (w 0x2eae2c88baa9313 0x2d3a5ddc5971775 0xfa45d04b4f835a 0x2f0e2cb8bf09743) (w 0x352a5f8c58b181d 0x163c5ae4c0f8e02 0x2dc63808b7096bb 0x168a425c5911095)))) (q (q (q (w 0x74c6c245a3835a 0x17b61da85ec9a97 0x2af24b5c6fd12d5 0x16443fe4abd8dee) (w 0x2bee1d28afa8ffb 0x27da420c7011081 0x164c4a049f78b1e 0x281e2cb8a069283)) (q (w 0x20b26a9c5951aa5 0x165c5a0482d8dfe 0x209e2cc88269683 0x4c609880070265) (w 0x1622099c70115d1 0xe6c4c445898df6 0x2ba62c78c2e9313 0x33925e1c39f1785))) (q (q (w 0x1b446554c2f8b16 0x303e2c58c0e9957 0x21025c2c6fd1709 0x164456148418b16) (w 0x1f5e37d87d69587 0x2c124fcc58f13f1 0x16545b64b058b2a 0xfae53483ea96db)) (q (w 0x18d240fc58f103d 0x9a432446358dfa 0x1c24390808a8c93 0x2df600f8b7c99cb) (w 0x349a6c2c1f71771 0x1a244184d8f8566 0x31626c8cae91063 0x16ec58f4c59895a))))) (q (q (q (q (w 0x16cc2e5493d927a 0xa42e88c72963f 0x1bcc378883e9b27 0x23a423888688de7) (w 0x213c2388886907f 0x365e13482529b2b 0x365a6ccc61b00b6 0x192a6cbc2931aee)) (q (w 0x2db44634d9b874a 0x1b0c4644d9d91a6 0x1e40ed82969b3f 0x16e63f185b89b43) (w 0x17726d1c2fb0655 0x7bc5144da588aa 0x366c3024da783f2 0xb641718ad49b37))) (q (q (w 0x235c312861095ab 0x36ae12081d89b53 0x1c126d6cd8307a9 0x31245b44daf80b6) (w 0xeb41fa89f69893 0x27545744db188ba 0x36d630e85c09b67 0x36de2ea8b9f0c0d)) (q (w 0x36e62ef83ad1415 0x36ee39d8775067d 0x36f648a85e1124d 0x27e26dfc3b30f51) (w 0xc2435e49f9945e 0x217423988dc9b83 0x371664a83289b87 0x371e35e82ff0655)))) (q (q (q (w 0x248a6e4c2d90b81 0x1772491c9110bc2 0x105c3824d0d9a1a 0x2f2c0ec4dcb800a) (w 0x23d46c588ec9b9b 0xff429c4dcf920e 0x374e34288d29ba3 0x18526eac68911e5)) (q (w 0x1b0c46b4dd787fa 0x376e231884c9bb3 0xe26eec54911ad 0x25406143f387e6) (w 0x39410083269bbf 0x49c1954327800e 0x378e2bc8aaa9bc3 0x18942d98b590dc5))) (q (q (w 0x15445ae4b598de2 0xb540ec4de582aa 0x19e451e86569bcf 0x28f637885b30bc2) (w 0x22aa080c1010619 0x17843584de98d12 0x37b6085870e9bd7 0xdda6f7c2b30529)) (q (w 0xdda6f8c38705aa 0x9c1974df382d2 0x7cc6f3832a9beb 0x1b3c2e04df7804a) (w 0x2c16f83289bf3 0x37f668a8a169bf7 0x27126ffc4731519 0x34d46ba49c58aa2))))))))) (q (q (q (q (q (q (q (q (w 0x8400f832e9aeb 0x142428e812e9c03 0x38160b68df09c07 0xb7c1bb80e50655) (w 0x1a242f08b589c0f 0x366e6cd8c8a96b3 0xca2704c1290655 0x7d46f34e0b83f2)) (q (w 0x1e0a706c32b065e 0x2da241cc6f71072 0x4445284e0f82e6 0xb2c18c4a518676) (w 0xd141a481d89c23 0x25de03e89769c27 0x222a70ac2d70651 0x6944c48e1782a6))) (q (q (w 0x8c43fc898a9c33 0x17c45db47f98736 0x19e41ab87309c37 0x29961cd8a649c3b) (w 0x387e46e83fd11e9 0x38861cd839d1131 0x385a711c4950755 0x29c418b4e1782c2)) (q (w 0xe742d981e51ac2 0x135c5b54a718596 0xf6c10785ef084a 0x173c30a867d0cf2) (w 0x8c453882810b96 0x25bc3f589cd0b66 0xc5c3b58a470ede 0x1dbe1ce81e50596)))) (q (q (q (w 0x21d608d810d10e9 0x29c644c8231114d 0x67c45b86ff157d 0x389637f895c96d7) (w 0x220a65ac39b1969 0x43c4594e2782aa 0x43c44f48b390de 0x2622436c87510da)) (q (w 0x21d61cd828312fe 0x227e14189b50899 0x21d24bfc3f50c25 0x32cc37a487580f6) (w 0x38a6247866c9967 0x2122500c5991401 0x1142715c39b0df2 0xc6a716c3b50112))) (q (q (w 0xe6c3be4e2f8236 0x38c627283048efb 0x38ce53f86a11405 0x2dd271ac08911b9) (w 0x13943524e378f7e 0x61403685809c73 0x1ee46e74e3b8312 0x38fe49488d09c7b)) (q (w 0x262c45381e51219 0x18946b04e41850a 0x39162bc89a49c87 0x314060821d0575) (w 0x2ade0eb8ab68577 0x3123c0c7810a6d 0x62a723c27504de 0x1ec0d24e498a86))))) (q (q (q (q (w 0x8c443a4e4b82c2 0x18be23a862e90eb 0x39362ab85530f29 0x393e0fe8123065d) (w 0x16da728c6711af1 0x7ec5914e538fc2 0x395600a81ea9647 0x395e2ea8d811b6d)) (q (w 0x1c4619c83350e21 0x76272cc05f0309 0x1e422f4e5b868e 0x397e0498a329cbb) (w 0xa525f9c07917e5 0x2345104e618496 0x398e4b786109443 0xa52732c5490b4d))) (q (q (w 0x32f46864e67812e 0xf063cc83c09cd3 0x105422e4e6b8e1e 0x6e43794e6d811e) (w 0x1bce0ae87028373 0x1af2737c39b12a1 0x7c46b24e718be2 0x35541348c8a9acb)) (q (w 0x1b9c30685369ce7 0x39de28984969ceb 0xa4273cc47f15f5 0x11ec7324e7b83b6) (w 0x45c3814e658df2 0x39fe23f89a49cfb 0x3112639c02118e5 0x135c34c4c458a96)))) (q (q (q (w 0x3a0e3a3870a9d03 0x63a742c513174d 0xe6c5354e8789ce 0x16bc28a849294d7) (w 0x3a2e165877c9d13 0x32c64968cb108b9 0x34b61108d2d1a99 0x28226f5c6fd1bd5)) (q (w 0x17ba746c39b0a96 0x3a3e2e585cf07b6 0x19ac516843d0755 0xa1c0cb831c9d23) (w 0x1bce0ac86f29d27 0x78c0ee8e958e16 0xd941cb8e9306fe 0x1c6c3b9875d15ee))) (q (q (w 0x39f21cbc39b0dea 0x8c453a4e7d8226 0x15e45594a758736 0x2962749c5af0af3) (w 0x3a0433e4e978d3e 0x20942da8e818cf2 0x214040870c9d33 0x3a663f18e989d37)) (q (w 0x16ba74ec6390cd5 0x12745a44e9f893a 0x3a462718e909d43 0x19ac33686451779) (w 0x356e24a8d5a977b 0x8c41b24ea3977a 0x3a9e03580c49d4b 0xca46bb84991929)))))) (q (q (q (q (q (w 0x3522754c1f9193e 0x34b2755cb2b05fe 0x16cc33e4d2d8562 0x35dc12982929d5b) (w 0x150c1bc86ec9d5f 0x3ace35f85c09d63 0x2f2c301c3ef0c05 0x2c6e1108b1a9d6b)) (q (w 0x19b2404c8090c6d 0x116a2f9c5f30936 0x29bc30a4eb787ea 0x3a3a75cc5b3108a) (w 0xc041944ebb8fea 0x15a45a44ebd85f6 0x3afe04489889693 0x3b0624681c51d25))) (q (q (w 0x35e2536c3fd14d9 0x41c1974ec383de 0x3a260e38e889d8b 0xe6c2a48aa51c95) (w 0x2f843334aa58df6 0x3b1e66e88d697c3 0x3b26493854911f9 0x176a699c3871a65)) (q (w 0x17d47144ecb875a 0x2d865b0891e9d9b 0x59e384872b02cd 0x116a395c297112d) (w 0x25c5344ecf875a 0x3b4e2a486e49da3 0x355276ac1db12f1 0x253a76bc27304d6)))) (q (q (q (w 0xa6276cc89719d2 0x11bc4314edb8132 0x2dd242bc8e310ae 0x51418648e3895a) (w 0x3b7e2fc85da9dbb 0x236a770c6f91209 0x16a42a48ee388e2 0x15245af4ee58b4a)) (q (w 0x17f415b866c96bf 0xaac14a4ee7891e 0x21c2775c23d1dd3 0x76c7654a7d94fa) (w 0x3bb604481a69d97 0x7bc14b4eef821e 0x108c5734ef1855e 0x277e0f289de95cf))) (q (q (w 0x2ba2779c213176d 0x11bc4ae4ef5875a 0x16c30d84189def 0x21a42a4885a8833) (w 0x3be62a1818c8c37 0x1e5277dc7031005 0x31ea2aac5590aaa 0x7d46bc45598e6e)) (q (w 0x3bfe10986669dfb 0x3c06475811b1141 0x31ea781c15b0f19 0x10a44034f058e32) (w 0x3a9a372c6e10dca 0x108429b4807856a 0x211450489f51d4f 0x7f46854f078a8e))))) (q (q (q (q (w 0x342e01881230126 0x5da784c06b0315 0x5f20bbc005000e 0x22b2785c005000e) (w 0xe4c7844f0d8fba 0x3c3e07e81869e13 0x3ec0a7456d8ada 0x3c4e08a8aec9e23)) (q (w 0x37861a182d91bc1 0x3c4a766c2b71d99 0x31560428e9b18aa 0x2e0a3abc7570639) (w 0x9da789c14f07e2 0x91603582450c7a 0x3c562de81fd0015 0x14d278bc4690b41))) (q (q (w 0x7625abc53716ae 0xe440ec4f19869a 0x3c7631d8b349e37 0x19f278fc46912b9) (w 0x312790c2cb095a 0x1e52791c29b00f2 0x85c00d4f258a8a 0x199c1398c8a8037)) (q (w 0x246c2a488f89e4f 0xe5413881869e53 0x2f1c03180be84e3 0x16cc40b4f2b8286) (w 0x1a245e64817876a 0xe361c681d89e5b 0x1e321a0c7350681 0x8c45884735894e)))) (q (q (q (w 0x2c4615f82e1115e 0x36fe2788dbf09e5 0x208c3ca85e70d2d 0x2afc62a870f0a8a) (w 0x36fc0ca81150fba 0x254441480850102 0x3a9a34bc84713aa 0x151c55f85a10326)) (q (w 0x21143e889f50d2e 0x6c4442419392a2 0x208e1188b248d2f 0x2cd2592c54b1109) (w 0x296478e4c558c82 0x14d2753c517178e 0x3c762568d8b0322 0x57c797c4030a71))) (q (q (w 0x3cce13181d89e63 0x243279ac1e5163d 0x19f279bc8e11756 0x15643e345318a62) (w 0x6c40db884e8ab3 0x1c0437d8920909f 0x22f411889169e73 0x3cf64c488c29e77)) (q (w 0x22f22acc5591689 0x6bc4464caf995e 0x2a960db8aa4911b 0x20fa0dac1b510e1) (w 0x20fe2d485a50a92 0x233a79fcebd1af1 0x1efc6ac4f418d8e 0x13a40814f43834a))))))) (q (q (q (q (q (q (w 0x3032274c1850316 0x1ec4a04f4589b2 0x13fc0148a829e8f 0x3b9447f4f49865e) (w 0x3d2e218805c9dcb 0x23fa79ecf3d11fd 0x214a7a6c8c302c2 0x68c03d885b02c2)) (q (w 0xea42934f4f834e 0x3d4e095800a9ea3 0x5bc2a04f558252 0x114e22985409eaf) (w 0x24764908abd1239 0x3bf27acc3c91845 0x247448f4efd83aa 0x13fc1f18526923b))) (q (q (w 0x3d761e4896c9eb7 0x35ca695cd2b1169 0x25ac42089510db2 0x322a6b9c46f0bc2) (w 0x10cc59e4f5f8bea 0x3d861e489c90cd6 0x20a423a84771e89 0x25447128abf12d6)) (q (w 0x13ec5424f458bc2 0x55445a4a85804e 0x8446dd4f639106 0x2ae608f8ab89ecb) (w 0x802531c5e114c5 0x18c40994f678052 0xcfc3bb873f0746 0x25144a986930d2a)))) (q (q (q (w 0x20342f0862f1052 0x189457c43a392a2 0x7d410f85d48c63 0x265e4cb82828eef) (w 0x6e27b4c4150015 0x1a244b541b98c4a 0x3141f680389ed7 0x88c1f943ed817e)) (q (w 0x38fe13c8e3e87e7 0xda21b3c39b06cd 0xe6c1b543698736 0xd961cd836486d7) (w 0x335a4c5c39b1315 0x16446974cd78b2a 0x31162c38c449a5f 0x371a798c5931e61))) (q (q (w 0xe7c5ee4dc7868a 0x38b62ca8e2c97bb 0x2bca317c6f90c5d 0x1bf46a74af38b16) (w 0x39962c38e649a9f 0x91278bc6ff1e2d 0x1bf45314245856a 0x368e1808da294c7)) (q (w 0x3862193c0eb064d 0xe6c3c04e198736 0x392e1d08e4a8f03 0x3bba552c5871549) (w 0x165c56d45958b2a 0x277e1ce89de8b2f 0x250a56dc39b15ed 0x16344db49438dfe))))) (q (q (q (q (w 0x26de1cd8e408b1b 0x336a57bc6fb16bd 0xe6c41d45998b32 0x1ed62c387b49077) (w 0x255a3abc39d0ead 0x164440849578736 0x2d7e2c78f1c9023 0x304a66dc58f1b7d)) (q (w 0xe7c7174c139ad2 0x38461cd8e109b7f 0x3c5a579c6ff15e5 0xe7c3ec458b8b16) (w 0x38be37d8ed28fb3 0x3562122c38b0489 0xe6c7524d598b22 0x392e2c98e4a9c83))) (q (q (w 0x208a2cac3a10b29 0x1bdc6c848238736 0x163e2c78c249b23 0x3a8a539c6f914e5) (w 0x161c57b4c25856a 0x16661d085988b0f 0x2d5a0a0c1411e55 0x16444bb4af78b22)) (q (w 0x164e2c98b108b23 0x25de32b862510c1 0x762588cc1d16f9 0x18944814b5784d2) (w 0x27d4523860a9d47 0x2b760878adc8c17 0x8c479d82a510c1 0x2cc659885249d4b)))) (q (q (q (w 0x1502769c80f1a9d 0x2af46de4eef89ba 0x14545d34dbd92a6 0x362c1da88f69e2f) (w 0x30cc5984f1d89e6 0x3cae2398cd69867 0x23da52eca5d1865 0x16ba619c88f02ae)) (q (w 0x7bc3a24f6d8ace 0x3dbe16f800a8e8b 0x1d8a7b8c1f91b6d 0x36f449147638006) (w 0x366c514492392a6 0x36f6667866c9b37 0x213e427888d10b9 0x2472446c0971b95))) (q (q (w 0x3d1448a491d9246 0x2a343f285ce9247 0x11742308463075a 0x3dce3cc83bc8fcb) (w 0x3dd62df828b08b9 0x172761c1d51d85 0x54c1b34f7787ea 0x1d744c54f798702)) (q (w 0x15945d783aa9ef7 0x1ec63d45658ac6 0x3df645a888310a6 0x1d843a4800103d9) (w 0x97417782070e76 0x262c4118369050e 0x26fc4e680018462 0x1cee0b0872f0e66)))))) (q (q (q (q (q (w 0x295a3b0c0690885 0xb7c7044f7f83b6 0x3e0e0db85849f03 0x38227c2c1ef1aed) (w 0x2347304f8785c6 0x3e262378cd69cc3 0x72a7c5ca2f157d 0x72e06380c300be)) (q (w 0x234a7c6c2170401 0xcba7b5c8d71ed6 0x33a41434f8f9f1a 0x23347b588d09f23) (w 0x3e4e1c583769ed7 0x22ba7c5c59b1f15 0xe6c7b54f958736 0x33744914f97915e))) (q (q (w 0x3e5433888d10d92 0x2546d6845e9247 0x3b3e2318ece99bb 0x2fc44168b011189) (w 0xfd41d681b5105b 0x1a243fb85b312c2 0x234c46785e10c4a 0x1b3c46688d111ae)) (q (w 0xb7c09489689603 0x2c063658b0097e3 0x16fc22e826f0c99 0x92c20b8097052a) (w 0x161e34485868c9b 0x6d458089231f2d 0xfd41d6882c9247 0x1fdc2d9862512c2)))) (q (q (q (w 0x234c46785e10d12 0x234436788cd11ae 0x1fdc02f8f76905b 0x2214123816d011a) (w 0x235c469800b119e 0x1b3c67081b1119a 0x20b4415859b1456 0x3dac4918a1711a2)) (q (w 0x25867cb882d8d96 0x26b62a489ad1c5d 0x2c0619880ef1771 0x3b4a6e5c08f1b95) (w 0x28fc7158625041a 0x235c45788cf0746 0x4dc18786c7119a 0x248c41689611f2a))) (q (q (w 0x20b636283a391a2 0x2212491c39b115e 0x367a4b0c1b11386 0xe8c08388af129a) (w 0x3c92717c82d1246 0x19c45484ed388ee 0x3dae35f8a909e4b 0x3c225fdc08f17f5)) (q (w 0xaec01b8f779706 0x38bc7b54f978182 0x38be004882d0746 0x6a44638c2d0325) (w 0xeaa616c107024e 0x12242418b831e1e 0x3c3e02f808f1f2e 0xff42d085450c69))))) (q (q (q (q (w 0x11bc2278c2f0762 0x22147878ce9118a 0x298c42a81b50362 0x25243e8880d0f4a) (w 0x1b5446688c912a2 0x38bc36181ab112e 0x16a231ac9230746 0x2043878abf1da6)) (q (w 0x1f4438c8989010a 0x5844a889491e0e 0x22bc44b8d9f1c5f 0x622769c00b0196) (w 0xdc5c18f091e36 0xe4c0c24f09806a 0xd0c1a381d900d6 0x22140798f09029e))) (q (q (w 0x6d4670811f0362 0x166c0058ed30356 0x18d441689230746 0x3cc0e0814e8c6b) (w 0x116c5f488ce9da7 0x3bdc23188c517f6 0x20bc2f08e251e8a 0x20345318855108e)) (q (w 0x233444b86d512a2 0x38ba5f4c05900a2 0x2fa40058d9f0196 0x3daa5f4c8af112e) (w 0x25243dc8719185a 0x5bc46488cd112e 0x240da81b1110a 0xc9a616cbe902a2)))) (q (q (q (w 0x6d40bc8ed3006a 0x5ac34b432781ca 0x298c19388549c5f 0x25444a9880d0666) (w 0x2fa4616800b1c5e 0xc9e44b88cd0bc2 0x298e57a8f8d0185 0x248c41683270c69)) (q (w 0x27aa193c8d10746 0x22c23b85450e3e 0x3bdc7128abf0b0a 0x3c78389510fa2) (w 0x22bc4a6898902c2 0xec6cf89490e32 0x248c1d186c504f2 0x38540ec4635864e))) (q (q (w 0xeb450d81db1a36 0x215404a8ef108be 0x16141998463118a 0x1f4451f8e251dee) (w 0x2c423882f12a2 0x20b60e081848e3f 0xe8c362871f1199 0x18d631a83271246)) (q (w 0x1a5a38fcb251191 0xbec17e81ab1cb2 0x284c2784b2585d2 0x1b0c592898317d3) (w 0x231c51f83330d7e 0x166c4a487b919c2 0x38be1998a3e985b 0x3c1e5928e598656)))))))) (q (q (q (q (q (q (q (w 0x3c3e2878f7703b1 0x166c67081ab03de 0xcba78dc1b50d2e 0x3c1c6f08f1b1c5e) (w 0x6d43628c2d024e 0x2c466859b19c2 0xccc7848ed2985b 0x166c67080f3147e)) (q (w 0x6ac0da811f0d2e 0x248c1d18c2d119a 0x1a5a193c635064e 0x1afc5f44c2d82da) (w 0x231c4a487b9020e 0xbf4789818e97d3 0x6ac19582e905f6 0x1afc34b81b50012))) (q (q (w 0x2fa651f833317d2 0x233c4648dd11189 0x118436084a31ba3 0x76c2e683ad09fe) (w 0x6d40938333065e 0x1f144178be9147e 0x23342f08949108e 0x144616869702de)) (q (w 0x2fa60a880590096 0x3ac0728e591199 0xe8c1938be90016 0x22a193c6351246) (w 0x1e543908f1f08f2 0x3c08a870f0e12 0xc9e19388d08747 0x11e634286bf1c61)))) (q (q (q (w 0x3162193c32711a9 0x234c463888502aa 0x4541d9878c8c6b 0x248e6c58ae90232) (w 0x2fba03bc48100ed 0x1f7469e4be980b6 0x2dbc1bb4bef942e 0x26b43e883791086)) (q (w 0x235c34485490b4a 0x234c46786c50b66 0x2346f74843919a 0x2fbc1238842935b) (w 0x210e46486cb0d9e 0x1a242d2860b0fa5 0x231c46788d7095a 0x1a34168460b91a6))) (q (q (w 0x32c5e6867d07b2 0x2c2d984ad09de 0x3ca44798925122a 0x38943ee85450a8e) (w 0xd5c4a487b9157e 0x12b475642d1908e 0x235c2a4860a924b 0xa246cd460b8d8a)) (q (w 0x764362830106ee 0x3e040f7882b156e 0x2c0948bcf05be 0xc9c5f788430c16) (w 0xd6c36282d08c17 0x210c367860b061e 0x234c55e88d696df 0x234c4b388ce97df))))) (q (q (q (q (w 0x31661d68c2d919a 0x1b147c0833317dd 0x1b3c3058b6f0016 0x182e46486cb1086) (w 0x237a421c1931311 0x1f7446b4b6f9d7e 0x41c4a688ae97df 0x18545f988c49a7b)) (q (w 0x8c42d98ebf1312 0x2a425f9c8af119e 0x2152717c0091a7a 0x234c5f98e4b091e) (w 0x3e547174bf3915e 0xf643d44e2f8c16 0x244427984f10776 0x30745414e319b16))) (q (q (w 0x39661d189889c97 0x1ee438c8923117e 0x2afc2a385451292 0x3c1e13c803b1d5b) (w 0x38c47838e591171 0x1c643dc85450a8e 0xec4a48abf1c4a 0x117a72cc8c704f2)) (q (w 0x2ee404b81db18b2 0x38942318d3d1c96 0x182c7ca8e590012 0xd0c0ec4c599c5e) (w 0x20fe4ad883e9c4b 0x3e5462c86c117dd 0x64c79e495b8c16 0x38be35f88d698b3)))) (q (q (q (w 0xeaa72cc9850fba 0xe6c3ee4b399672 0x1afc783c8af11ae 0x256e4ad860b1e27) (w 0x1d9a78dc2b11f09 0x2ba433e8bcd07b2 0xd5c4a487b9095a 0x100c75c4767908e)) (q (w 0x27ac46787030462 0x362c574801707b2 0x3cdc79889229e3f 0x3afc4724f3d895a) (w 0x3c7c4214f459e7a 0x25340838a910196 0x151c2a285a90e32 0x231c4a887d10b4a))) (q (q (w 0x261444b89490f72 0x1c1403c89889087 0x182c42188ae9e3f 0x59420085389087) (w 0x27ac3a18703077e 0x362c574801707b2 0x2444508890d0196 0x1ee446388430016)) (q (w 0x256c45789490f8a 0x16942a385450b52 0x182c4c289510fa2 0x2a0c5f988cc9087) (w 0x210c0058129146a 0x211453789490e32 0x225c4c2832712b6 0x3d145b748438c16)))))) (q (q (q (q (q (w 0x2dbe4638f1f1423 0x210e3058e591085 0x182c360898517dd 0x16cc3b348439086) (w 0x2c45f88bb0196 0x10cc54e47679172 0x2fce59e8459074a 0xeb45f98f3d1199)) (q (w 0x151c469846315d2 0x25743dc87c50a8a 0x3e541938949157e 0x3c1a79ec60b118e) (w 0x3cf679e86c10c16 0x26244b380791efd 0x233c1cd8bf3075a 0xff45658dd09e8b))) (q (q (w 0x3d1454188c50946 0x1c6409488cf0b66 0x211c1ab89490f8a 0x234c1cd884514de) (w 0x1b044ae8463119a 0x2c78388af0736 0x256c4218f3d064e 0x120459c48438c16)) (q (w 0x3c4c421495b8752 0xbec376460b8c16 0xa4a421c2e905fe 0x3232783c2b103de) (w 0x182c4644c8d8c7a 0x1502789c6d10c17 0x128c79ec5df17fa 0x150c2318bcd0d5e)))) (q (q (q (w 0x2afc4ae85b31052 0x233436688cf12a2 0x235c34488af0736 0x3bc58c4f4591a6) (w 0x182c7898f449633 0x28d45484f13864e 0x3c4c361860a946b 0x3c4e68988c49523)) (q (w 0x182e30586c91521 0x3e2a548ca5908b1 0x3dae0b68f45942e 0x182c00581691e89) (w 0x3b1a7a2c60b1ed6 0x23227a2cf45130a 0xfec50746358c6a 0xbac35783830952))) (q (q (w 0x1a243c18ae50a6e 0x235c46781d9110a 0x1ef446688d31192 0x24e43e989e70fa2) (w 0xe0e68f85a50faa 0x15c0b68f1b19ee 0x3d1430581510012 0x5a431a47d3864e)) (q (w 0xb4446446358016 0xe0a168c35b0c6a 0x7bc55f882b156e 0x5a47c083311a3e) (w 0xb4400580eb01ca 0x182c0a8830f0fa6 0x2a168c6d31e8a 0x22121c1c17302ea))))) (q (q (q (q (w 0x2afc31ac8d70ab6 0x1f560b78f950fa7 0x3e54005816b0fa5 0x182c16883830faa) (w 0x3b1a1c1c6cf05a3 0xb4436683831f2a 0x237a1c1c6c505a3 0x3cdc491853907fa)) (q (w 0x284475647d3895a 0x1c143e98911117e 0x231c4648e310a8a 0x14401d8d6702a2) (w 0x1ee438c860b02fa 0x257421389490f8a 0x1f561c18f95157e 0x359c22e8d3d1c95))) (q (q (w 0x118c305817d00a2 0x23241c18f9512ba 0xe4437647d58faa 0x2446771885a917f) (w 0x106c5c98b6f0ecd 0x13bc1d283d709aa 0x1c6446383ad07aa 0x3e544a487c50f72)) (q (w 0x15145084923884e 0x1ee438c88c7115e 0x2fcc21389490f8a 0x5fc55f88971246) (w 0xc3c36a800902f2 0x1f544ae846305a2 0xc9c1c18f950c16 0x106c78f49239192)))) (q (q (q (w 0x28465f983d5074a 0x2334469884b1189 0x3cdc79787d296df 0x20c1d147d3895a) (w 0x28443e988e51312 0x1c642a28767129a 0x118c4a487c50f72 0x232455f895d084e)) (q (w 0x544187892304f2 0x182c3ea8f950012 0xe8e1c188c7064e 0xeb419881db1859) (w 0x13fc1c18f9501d6 0x1f5407683a301ca 0xe0e16886c10c16 0xe8e02c80510e09))) (q (q (w 0x23344578cc911a5 0x1b0c1c14767919e 0xe0e36582d185a2 0x19c435f8c591229) (w 0x232437a87370fba 0x1f4e4638985112e 0x15c4d683a3107d 0x376a3eacf950016)) (q (w 0xc144a183a70752 0x1a1419586870666 0x1f5407580e501da 0xc9c46487d30d7e) (w 0xe0c2de82d10c16 0xe0c72c88c8860b 0x2a6477247d385a2 0x1f44231861b17de))))))) (q (q (q (q (q (q (w 0x3e544a8895d157e 0x182c0058057135a 0xc9c16887d30d7e 0x11e470443838706) (w 0xe0c07580ed08f3 0x16f4168860b060a 0xb4436382d10d92 0xc165b788c885a3)) (q (w 0x232446b854916bd 0x33445f9438391a6 0x231c182848f0c17 0xc9c2cd8ce1142e) (w 0x27d41c147d385a2 0xe0e423884513aa 0x285c3e988c70d82 0x354467047d385a2))) (q (q (w 0x2c9419647d58b36 0x298c3ea8e050686 0x123c5f4808f018a 0x6ac0058e4b00be) (w 0x49c34b859b19c2 0x161c46b47d5836a 0x38ec1bc88d31192 0x1a5c2cd8ce10356)) (q (w 0xd0c1a38f0e8b0f 0x3cc0938f091da6 0x3cc2828587107f 0x338434b87d30faa) (w 0xc9c2cd8a17036a 0x182a3e9c2d10356 0xc141c1848f0d82 0x285c2cd8ce1118e)))) (q (q (q (w 0x392c2478a988707 0x49c2cd8ce10016 0xe0c09389d1036a 0xb4419387d3036a) (w 0xbd40ef833e8707 0x179c4a986af0b9a 0x14d421084ed0f52 0x1f442a48ae10b42)) (q (w 0x21144fa8847105e 0x1de471789511052 0x6a408a81190e1a 0x22bc464819302c2) (w 0x1bd439b8671061e 0x6d409b88c70076 0x31445414193919a 0x2b8429a83f50946))) (q (q (w 0x123c5fd47798a92 0x1de63bc8e2e8fa7 0x27d445788c902c2 0x2c0c98127108a) (w 0x166c67081b5064e 0x2f4c22c47d585a2 0x23247898161091e 0x231c27783ad115e)) (q (w 0x3cc07884a3098a 0x27d43ea82e3023e 0x1b2c423884513aa 0x225c0da8ce10d2e) (w 0xb44193859b142e 0x1de446447d58706 0x2c0c98127064e 0x166c67081b502a2))))) (q (q (q (q (w 0xb444b0884513ea 0xcb47c6814e8327 0x3ac07280df139e 0x6d450b88970326) (w 0xb440d583830faa 0x123c20a845881bf 0x20e20c9c3ad1e26 0x179c19f8e4d06fa)) (q (w 0x1a2455e86af0422 0x1dd46ec8e6f1052 0x2eec08c87070e1e 0xec463819309e6) (w 0x22bc469884713aa 0x64c09389688327 0x233409b8327061e 0x1b4459281b5142e))) (q (q (w 0x166c06f8ce10016 0x3e3c769419385a2 0x1b0c46b8abd0666 0x285c2cd8ce111a6) (w 0x64c34b81b5023e 0x37c36482d101be 0xb4406f86971376 0x64e2d98dd681bf)) (q (w 0x2324467833f918a 0x1afc645438391a6 0x18144228a6f0706 0x31401b8f95091e) (w 0x28e4113823f048e 0x26b402f808d1cc2 0x1a5c0da81ab1e36 0x166c67082b3119a)))) (q (q (q (w 0x1dd64158a2a8707 0x233c46b85b31e59 0x3c4251877511a6 0x233436782df0d8a) (w 0x6d400580f3023e 0x283c35747758d2e 0x2be41be837f084a 0x1524344883915c2)) (q (w 0x234c2c388d709a6 0x20a446488af02c2 0x3e5442289f512a2 0x1b042478cdc89a7) (w 0x6ac41f88c7060a 0x6d4005859b19c2 0x3cc2698f950d2e 0x1dd434b81b50016))) (q (q (w 0xb4406f88cd0706 0x123c4c044d3864e 0x10dc30286688b0f 0x9cc0c38581074a) (w 0xd0c71d839500d6 0xcc419584bf03de 0x1afc36582e301e2 0x2c08f80f309a6)) (q (w 0x338434b82b30706 0xb440d5859b036a 0x31a1c1c32701be 0x14144ca814d012a) (w 0xacc70484ff1506 0x31c01b83d489a7 0xc1404a848f08be 0xacc0da81ab118e)))))) (q (q (q (q (q (w 0xc167ca859b19c2 0x16845708421141d 0x1f444fa86950d26 0x2544422896512a6) (w 0x235c0ec82550a92 0x7bc19983431192 0xc1435f83310656 0x3ac07280ed09a6)) (q (w 0x25841598f951892 0x5440da8ce1119a 0xb440d5859b0706 0x388a182c32701be) (w 0x28e42b680c5006e 0xacc4d6805f011a 0xe0c36587748707 0x6d42cd8ce10d2e))) (q (q (w 0xb440d580df060a 0x32340ec44d3864e 0x16cc76988cf006a 0x1a2455e86790666) (w 0x3c416b8dd9057e 0x117a334c0f3023e 0xeb47898095091e 0x128c26188c709de)) (q (w 0x211c4ea83570cd2 0x6ac1c1800b11a6 0x166c6708697119a 0x3e5419380df036a) (w 0x134e168830509a6 0x134c26382e301e1 0xe0c005811f01e6 0x6d406f81ab064e)))) (q (q (q (w 0xc1434b859b19c2 0xc1434b89bb05a2 0xb4646a80df85a2 0x39b2182c4b10e69) (w 0x7c52b44d3891e 0x1b2436886cd1772 0x19a60fb8007000a 0x295a34ac4091565)) (q (w 0x33d239ac1f70132 0x1dd614b82990436 0x2c423bcc0071925 0x357c19647d5800e) (w 0x20fe65386830bb6 0x2ce2491c295112d 0x122c28485010a0e 0x25860c681c89287))) (q (q (w 0x3bf24b2c1291931 0x102c55549819636 0x2a7431d8aaa930b 0x265628389851392) (w 0x2cea4e7c10715bd 0x2a724e8c9c90862 0x2846218843d1392 0x2f12531c0050835)) (q (w 0x84c6a54b118be2 0x386c2f885d5164b 0x2e4e1238c6296df 0x226a4a8c19f12a1) (w 0x1bdc4904bbb94fa 0x252c6ac4bd38dfa 0x2fee13682bc97df 0x235c31286f91685))))) (q (q (q (q (w 0x221446488cf118a 0x14d25a1c19f11a2 0x1efc624c19f02c2 0xe6c5f74c5195a2) (w 0x233c464819f02c2 0x231435f8a7f0d8e 0x31660da88ca97df 0x2cdc44b82b310a9)) (q (w 0x5841cd88850732 0x1f1c39b871b11ae 0x232446781611ab2 0x16ac2838e910aea) (w 0x1b1c46288cb0a86 0x15d45a143998d7e 0x232c36386bf0a0e 0x67c4a543998732))) (q (q (w 0x21c25a1cd591297 0x15d4646c885035a 0xe64465850b0a0e 0x55c1c087808733) (w 0x324e1fe8781833e 0xe642a1859b17dd 0x1d621ccc6cb115e 0x266a3acc19f03ca)) (q (w 0x399442a499b886e 0x2566073895897df 0x241264cc6f911a1 0x189453649059d46) (w 0x236c23788fa9993 0x33de1fe8acc99bb 0x39ba4ffc9ff11a1 0x25f444d4d1f833e)))) (q (q (q (w 0x232a69ec19f1776 0xacc14b4d4b8d2e 0x17ce15985f29aa3 0x15ca6b3c70111a1) (w 0x27ec46b4ddb8a0e 0x225455d891a93f7 0x1fc228489591d2 0x2314467885507fa)) (q (w 0x38dc7be4abb833e 0x388e45a88c31106 0x2142443cb75110d 0x226a717c85f03ca) (w 0xe8467488cd0eb2 0x27c623889f09c63 0x27c271bc1d31ebd 0x7ec62d49f1833e))) (q (q (w 0x39660cf8f4298b7 0x398602f806b04a1 0x39b63e1896f19ed 0x3b7a737c46f122d) (w 0x7ec2ee4ea383e2 0xff47374ead879e 0x39be0cf8451089e 0x27c2482c9051215)) (q (w 0x326446b41b7836e 0x3266123800a93e3 0x3b7e48781e51151 0x242e79c8ee11215) (w 0x211a770c3fb0f19 0x1e2c4024847833e 0x2b060cf8ac08f17 0x239a5a3cb470655)))))))))) (q (q (q (q (q (q (w 0x35d41984a5594aa 0x68e0cf81a29aeb 0x13ba0d3c19f034d 0x67c2d444ef833e) (w 0x16960cf85a48b53 0x6820d2c19f0349 0x67c0d441a1833e 0x14de0cf85368353)) (q (w 0x14ca29ac19f0a69 0x67c2d34533833e 0x16860cf85a08b4f 0x13d2279c19f09e5) (w 0x67c27844f5833e 0x14e60cf853889e3 0x113a226c19f0899 0x67c225444f833e))) (q (q (w 0x11460cf84508897 0x2afa4a7c19f129d 0x67c2c24abf833e 0x2af60cf8abc8b0b) (w 0x1bd24bec19f12f9 0x67c42246f5833e 0x25260cf8948908b 0x2b6a424c19f1091)) (q (w 0x67c5764adb833e 0x255e0cf895695db 0x1f5a5c8c19f1721 0x67c1df47d7833e) (w 0x25760cf895c877f 0x259a4b8c19f12e1 0x67c5e64967833e 0x28260cf8a08979b)))) (q (q (q (w 0x2f724b5c19f12d5 0x67c44f4bdd833e 0x2be60cf8af8913f 0x20e270cc19f1c31) (w 0x67c3be4839833e 0x38ae0cf8e2a8efb 0x29d273ac19f1ce9 0x67c5394a75833e)) (q (w 0xe5e0cf839694e7 0x3ae2746c19f1d19 0x67c6594eb9833e 0x277e0cf89de9967) (w 0x20ea76cc19f1db1 0x67c745483b833e 0x265e0cf89969d17 0x28fa48ec19f1239))) (q (q (w 0x67c3184a3f833e 0x35ce0cf8d728c63 0x3d3a771c19f1e39 0x67c56e4ee5833e) (w 0x254e0cf895295bb 0x30b206fc19f01bd 0x67c6e84c2d833e 0xc9e0cf83269ba3)) (q (w 0x25ca77bc19f1ded 0x67c4ec4973833e 0x25360cf894c93b3 0x3e0a776c19f1dd9) (w 0x67c4de4f09833e 0x67e0cf82d0937b 0x355473886430d51 0x348600f8d2085a3))))) (q (q (q (q (w 0x2d92782cf051291 0x122c3358b0d0866 0x1bc408789d89e1f 0x3c7e3dc84f29e3b) (w 0x1424245869517c9 0x1bc457584f08d2b 0x2bac088887095d7 0x13ba796c8c71136)) (q (w 0x2d1c3424a05940a 0x1edc1b184c0968f 0x128c27789f71e5a 0x76417c83450d0a) (w 0x1994137821b0c46 0x147419986bb1a4e 0x3cb624b8509118e 0x30223c0c5510f01))) (q (q (w 0x13cc797c7bb0e6e 0x1e9a79bc1ab0222 0x225c55d807f1ef6 0x2ef442a829b055a) (w 0x2d1c16c81d9184a 0x1af42fe8f371136 0x231478983fd1e5a 0x125c4648509118e)) (q (w 0x16f4467851d10e2 0x117c0148df49577 0x2d1c171800b1c02 0x1d74118897a9e5b) (w 0x13cc76d87bb112e 0x1bc41d683d50052 0xb940eb82b89e6f 0x1d5a172c0070132)))) (q (q (q (w 0xab444b823103ca 0xb9400582dd03b2 0x1e444d88af057e 0x128c79784f085bb) (w 0x117c05c82dd0d0a 0x3cb444d81111e6e 0xa6c52985fd0d76 0x2f947878b6317fa)) (q (w 0x14642de88cd1576 0x125c4648509118e 0x233c28e88710356 0x1e450342dd915e) (w 0x1164172c45d075a 0x294e0d586f10eaf 0x275418d8ecb09e5 0x183c40087fb0ee6))) (q (q (w 0x231458883fd0b62 0xd1444d811114a6 0x86c311864503b2 0x2cd46938bfd0666) (w 0x233c16e85f11ce2 0x1b1c28e86f110e2 0x232428488c70d96 0x2e9c55984970d92)) (q (w 0x1fc3fc42dd8d7e 0x2f9431188c507fa 0x2ff4332889710aa 0x76424b82b1056e) (w 0xa6c46488cf115e 0x289c559407f9916 0x84c0ec4a27892e 0x289c645807f0baa)))))) (q (q (q (q (q (w 0x1b2436386cb0cfe 0x1adc34e86bf0a12 0xff43fc407f85ba 0x234c289807e85bb) (w 0x1fe636488c880ff 0x2312513c1b310a9 0x1e0464983f5161a 0x173403c8c908f03)) (q (w 0x1f0c4d987eb08a2 0x225c78983fd1ab2 0x55c3c082270462 0x235c4678885115e) (w 0x1b1c36588c5119a 0x2f9433285df1192 0x2a8446985430aea 0x2acc21e8b350a32))) (q (q (w 0x1fc2d5850900fe 0x294e28c87128f03 0x2baa03fc07f0f02 0x8410147818222) (w 0x1cbc4fa85349577 0xa4c639829495d7 0x236c256888698e7 0x389a443c8d911d2)) (q (w 0x2162649c1a315a2 0x1f40d3485980f6 0x389e20489c89a4f 0x61a765c23d04ed) (w 0xeb42274f2d80be 0xff4118889e9e5f 0x1b3c5928d42913f 0x124462a4b258be2)))) (q (q (q (w 0x34846fc8d0c98ab 0x327c7548d7904c6 0x1d142e04f3783f2 0x2adc6f3821b1636) (w 0x3ce60fc8c9f0662 0x38227a1c08f08bd 0x2242274e0985ae 0x1d8632287609e8b)) (q (w 0x3d3e23285470b4d 0x3b2e1c5806b1d95 0xaf253cc54314f1 0x54c0d24f5f8176) (w 0x37ce16f8df29ed7 0x39c27bbc21b1d85 0x4ba6b8c3451ae2 0x16a27bdc0050012))) (q (q (w 0x1e32396c72d0fa2 0x1e327bec4d501b2 0x3272066c4db019a 0x34402180150412) (w 0x69c0d282850506 0x136e17987370eba 0x31da64ec4c315bd 0xd1c5ce4f838c86)) (q (w 0x2b3a5cec1f50bea 0x35527c2cb3504de 0x25443e8463d8c7a 0x3e3637f85a11f17) (w 0x3227c7caa3030d 0x2ec0c74f959546 0x3e6639b86f49f2f 0x279c4224f9b8352))))) (q (q (q (w 0x3e7e3b98dbe9f3b 0x1b40c381470191 0xfc61f880389f43 0xeaa7d1c23115b5) (w 0x2f0410a8cc39986 0x24c27d2c5f90baa 0x1142152c3a1054a 0x6640ce8dd11066)) (q (w 0x66c6e84199888a 0x1ecc4d989f508a2 0x11140cc84f50f6e 0xed4304819987fa) (w 0xe6c687419b8a52 0x20ce36788ce833b 0x2322498c39b151d 0x1ec44988a8f9b16))) (q (q (w 0x23442f086b51052 0x21c408783330de2 0x33c7704d0f9056 0x3cc4345802f005a) (w 0x20a409d81390c2a 0x1ec4394896f13ea 0x163c3dd87b70f66 0x43c37884ad1b16)) (q (w 0xacc42a8cff0366 0x343c14c8297044e 0x235436588d30b66 0xccc4678987068a) (w 0x22bc50b8979119a 0x1dd441588710736 0xbe50b839b115e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3501628076212217737214886807221999398434324494),(1,220453289410566),(13,126455515504777),(23,8486335531106452561983),(57,797222905616375946),(59,72845492303143909704466573),(63,9298280541963080966258),(102,28110329535413350150782982),(111,74961887142613322904313953),(128,4949432886693967323635782427803794),(152,117659959230615),(153,13577312604388663763017),(160,75262126214058377735159947),(179,27202970889757340920266758),(187,119857237680263),(188,119859250954395),(189,123709286916303),(201,109412029908202684592807978),(204,4746623621453742678974511241019455),(205,32342566113845914941120575),(206,1925183),(207,9150620989088540393569),(208,1288047087359016974),(209,1288063580436119574),(210,1288063580436119566),(211,1288063580436086798),(212,1288063580033433614),(218,10201341985),(219,4722803382616337235985),(220,309519165923789297575308533785),(229,554660008236408864685138469000),(231,72846045714492562034884760),(232,222104838832168),(240,13208413748962376736809),(258,1532018),(290,8892389092256384262289),(312,5111711970866114490478215791067284),(338,1360149213027319825),(349,594274089419844137426158207116),(360,616567288468577138173910843565),(366,267427390608980068933149515790),(370,515045625707264121355249123353),(386,34759827421229969580310534),(403,74962256289190918019350625),(415,109415387251655096578826282),(416,4427475311459307946008),(426,136351858475160),(427,3449203),(434,1414163272303001642),(435,1414163272303001626),(436,1414163272302936090),(437,1414162721943142426),(449,4888602985113667842125120987603083),(454,1139514622124392616),(459,38690238179429178918953002),(460,1094496220117393614),(465,8486466158036507517062),(479,103375185313601849316196424),(480,15053002578592818323462),(488,65894353330339971014918343),(499,109412682498185),(501,576949579437753854169768378502),(502,435805674616520401644369838214),(504,92369178402950),(505,128103306305670),(524,130305953980587),(549,1504246261309063238),(550,1504246261309063182),(551,1504246261309030414),(552,1504245711217672206),(553,66499000698579723998519450),(572,614091710067986915769934299283),(574,29017319088589939268976656),(579,1121528814205788361),(585,123709286916241),(587,132506252378321),(588,96768768532615),(608,1914089222441615402),(617,1085487920612253835),(621,1072074814622102853377608384526),(628,465519862336850895076083253388),(631,188022327492678),(632,188022327492630),(633,188022327394326),(634,1540278906820018198),(664,111829881506892948152139803),(665,1558296054712647754),(666,1558296054712647706),(667,1558296054712582170),(668,1558295504352788506),(669,995415928132460742),(682,1837521980522823709),(684,309517351944682999927913291790),(690,76171219020334487509377243),(693,139103053766856),(694,66196547657538609962229900),(695,136355885498548),(697,139103322218696),(698,123709890822301),(700,136904298963101),(705,1135030266232520860),(706,1585329197751205905),(707,1085481319381712967),(708,12987070831177098764368),(709,12987052816778924777545),(710,316941969902744236751417720854),(712,38688983890908008111407121),(713,601694174053453080856019583023),(714,10551929466763308433433),(715,391851654179455002),(716,576504186167099414),(720,1585337444088905808),(721,38991436760797490752757785),(722,1585337444088905760),(723,12987084341976316379168),(724,1585337444088807456),(732,224308023345251),(735,1062978720112394410),(738,1925244),(758,297137346941367964621597106216),(761,1085494517279613073),(769,131957033582760),(773,5030634339535196750063513282142342),(781,9298140877039728304144),(791,13577366650333038387277),(792,38690238436166247341850686),(794,138548934877277),(798,9187564045425672847533),(804,1080994218401956011),(806,76171182131349388753494155),(820,120408805597319),(825,940873120095320660024565923891),(829,1878064824006098994),(842,9187564042676491477199),(843,10469777441),(852,138554908754100),(853,14020088512500382261301),(882,63140926257732844179407098236942032968),(887,9335151509361906786461),(889,213858971246598),(890,28992077886),(897,213856219643910),(898,8486466158039661658246),(899,216055242899462),(900,218254266155014),(901,213308745809960),(902,222652312666118),(903,224851335921670),(904,1842038771873669164),(905,123709890977992),(906,3449143),(907,1015914),(908,3514655),(909,3547451),(910,123709890978007),(911,119857237205085),(913,2292107901804066561900119276527630),(914,27506272503543844001349638),(915,3547409),(916,3547417),(917,96768164479022),(918,1292603468309725216),(922,70729798237272470224715911),(923,3547423),(925,47688366808428672603910637177824206862),(926,218256548134952),(927,220455571390504),(928,3187043),(929,3187015),(930,8670811988390934077609),(931,3186983),(933,162179173138438),(934,3350823),(935,3186987),(937,2711851),(939,62871780481782190484750361),(940,38689426536200734379425806),(942,3547439),(944,72845898136035275971076235),(945,17531416866987303042629638),(947,109416715953224384858914863),(948,3088695),(950,7674777888649368436870),(951,2434173912501107104681488659439663),(953,3547447),(954,6899915548466227757198),(955,1040455771018895529),(956,8929206034605582499975),(957,1085491219147604166),(958,576493741612089370),(959,128658296430691),(960,38991067785366575807610905),(961,14020088512500852293692),(964,130307833077937),(965,2990435),(966,3099395317538511470598),(967,218258695880776),(968,3252597),(969,222656742391880),(970,224306009833544),(971,3318099),(974,3023183),(977,38689574240771459292577806),(978,3514703),(980,27506272503542194532073478),(982,1288077325875019802),(984,3383639),(986,316947410253454002461937500182),(988,3514711),(990,3383643),(991,2842911),(994,3514715),(999,64685206127272410331078795),(1001,1085496716705276043),(1002,1089990971020664967),(1003,37782916796570231252451357),(1004,1396163716999209010),(1006,563003285842673696),(1007,70374583222327),(1010,34397871789287390107168702712487739430),(1012,2941263),(1013,3481959),(1019,37783396492999086157127754),(1020,1990746),(1022,32342381650910976496230442),(1027,72845455256526777952116878),(1028,37480832969660159670714408),(1029,4612122917624391122976),(1031,3481969),(1032,38688983890914605919617038),(1033,995390085313699978),(1034,121510196502728),(1035,284758551601733291994249576486),(1036,35063092006408789468790858),(1039,124829265653053476420935767),(1041,11585037213481465954351),(1043,316940156329556390618482655294),(1045,12416393279),(1046,56825306493165181198278796),(1047,3449191),(1048,12655042964044653682744),(1049,1532010),(1050,623996742093032377856596467912),(1052,4612231017210392854588),(1053,576493741612023834),(1054,96768433111086),(1055,40380168722264981738463213210089865366),(1056,508960090381475902),(1057,76473487377727441545355410),(1058,27918336062),(1059,28186771518),(1060,28455206974),(1061,38689869442725882024812606),(1062,623996742093032377856596476104),(1063,123155772473377),(1067,1080977169931051089),(1068,963849490866233359),(1078,117659959230487),(1082,32342123247851515010088977),(1091,856730677555863171585989828686),(1094,8671005660219421614219),(1098,856730678146122925657738149979),(1103,2170443156859309931684232843091982),(1113,963872585039691799),(1119,9335151509363249029277),(1137,12765709912188457246749),(1154,9298240005718076661856),(1157,138554573062273),(1160,8043708236831950323793),(1166,5111781311528574055189794104262712),(1169,96768432914478),(1170,111829881547431942942285874),(1172,95667176218673),(1173,14228791499),(1174,113813011112078),(1175,1612398074985767010),(1176,1794111),(1177,3383655),(1178,1058459725644046478),(1179,932357836364963985),(1180,3449209),(1181,1008908577555570715),(1182,73450914556265487358607560),(1183,14430077081),(1184,34759975013189258500579342),(1185,9335137995266167857359),(1186,1693419988130340967),(1187,2892063),(1188,28723642430),(1189,23287824446),(1190,4722776344524556075030),(1191,576494839311548430),(1192,27717009470),(1193,576527279736733752),(1194,9150666051479267770566),(1195,7708172398800220013494626989596701),(1196,102266997989527),(1197,76473708761179823164465352),(1198,576514083986587680),(1199,38690090808164962095530022),(1200,544750442739634438176733528204),(1201,37783396502006285545832488),(1202,69521315270132644193656966),(1203,38689869460746876463071270),(1204,8486326530506415587462),(1205,544999334170386494),(1206,116562125701262),(1207,3481963),(1208,4612194984016132833342),(1209,38690090848697359413002288),(1210,116562259992721),(1211,7464506133608252709602844006023184),(1212,1058448728514674830),(1213,91277699689437103546294314),(1214,4722645736836559159318),(1215,1630414672786972714),(1216,8929264587446643253417),(1217,101167352135703),(1218,1058469621920293067),(1219,1491007),(1220,1288079525166710798),(1221,11142315338119512449038),(1222,8043712770668483002454),(1223,1013423728900579470),(1224,936862535705477259),(1225,132506722082992),(1226,74962293205220158755963087),(1227,18740121303150102703194126),(1228,1288082823433101326),(1229,132505983885488),(1230,88521223381088),(1231,121504357154906),(1232,1139543212648366288),(1233,1040449725315334286),(1234,15101165721),(1235,29017651170518961222123548),(1236,1044962122311065775),(1237,8338468814851498491950),(1238,1085463728873414795),(1239,55314591967526261657600136),(1240,3514721),(1241,3481935),(1242,2744623),(1243,747786514375139103323181146126),(1244,554635826620639246415076442126),(1245,120407060603014),(1246,38689205310399632244293664),(1247,3416379),(1248,2580767),(1249,102814874558598),(1250,2535581007247460636867288379924506),(1251,1013431426891784399),(1252,1040449725382910154),(1253,1139534414675706009),(1254,3481903),(1255,1040449725517127703),(1256,70730683838633239379574991),(1257,2810167),(1258,3449175),(1259,38689205256340490441408534),(1260,3210048754886386073622),(1261,3088727),(1262,10588710352276196573206),(1263,4722830383871055749134),(1264,2810191),(1265,1040432131183337622),(1266,2892119),(1267,3416445),(1268,1121496924475826326),(1269,213310893555784),(1270,1085485721589465289),(1271,3383631),(1272,16913399937),(1273,1139543211977187537),(1274,3416411),(1275,3357699279667662995482),(1276,5111721883150033868310140299034650),(1277,16913465473),(1278,108203104070562660382826534),(1279,16644964481),(1280,23879015370797896138178574),(1281,16644833409),(1282,3837386685927465205798),(1283,3210048754886386065422),(1284,4722803382616404246560),(1285,1044962120432017583),(1286,1040432130981970062),(1287,36573880323514957748928556),(1288,614091105420609666620350636232),(1289,133055537406035),(1290,12550070355),(1291,1425471),(1292,15771295827),(1293,13208413754460270542886),(1294,8634085096041432768608),(1295,66196252509633430609363084),(1296,842269899086766219),(1297,932347939015483531),(1298,1085495067303862445),(1299,9663946777),(1300,9150670557827942449320),(1301,842274297670213779),(1302,16174882992),(1303,1135030266030686301),(1304,1080987070167130256),(1305,1040445877024571527),(1306,599232500034115663481835536518),(1307,8634058125027579117706),(1308,6494024117452704669832),(1309,833263249520951440),(1310,20106926480521241346459497879342301232),(1311,4722911480553876734008),(1312,17833685210871661313736710),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,3416435),(1316,38690090862214756573003832),(1317,132505110683697),(1318,91277847263391892178780174),(1319,13651153631026661179442),(1320,316949223900415307494430392345),(1321,136904298963163),(1322,9298276038911934242894),(1323,8633913992245169733770),(1324,132505379938511),(1325,85222285721734),(1326,5030617005654120920731282910216344),(1327,13208332681418425950255),(1328,1058466322848465038),(1329,1053962173263995015),(1330,32644945066126123295170586),(1331,103915594293390),(1332,96218677321870),(1333,11585073225236054728730),(1334,109411771653779054783848495),(1335,3416427),(1336,8633913996085943459883),(1337,4612194984014522073136),(1338,4722848401019082522671),(1339,1085497268072218825),(1340,14020520860263969022012),(1341,1925210),(1342,136349642858551),(1343,16913268865),(1344,1080963428250878096),(1345,8486470663288824971398),(1346,13826056343),(1347,3023201),(1348,936862535235461255),(1349,85770296074299),(1350,13577366650333239574576),(1351,1540350927046369302),(1352,1085484072322023622),(1353,1040449725315760270),(1354,123709286916174),(1355,93469629595694),(1356,114363102093451),(1357,118211594215559),(1358,9150670557827942711496),(1359,1058466322915647686),(1360,14832722120),(1361,1810641),(1362,4612122917622981713937),(1363,9150648036529794515056),(1364,1135037413930442924),(1365,15101255884),(1366,747675610650206251),(1367,102261762416683),(1368,968389382498336903),(1369,16711950540),(1370,10551929457416452915225),(1371,136351858401432),(1372,828762948898070675),(1373,1035927981128999055),(1374,563016481592819768),(1375,576514084791894048),(1376,4722780864068645797914),(1377,38689574245281106435366974),(1378,4612122917624525439038),(1379,27506272508047443628711954),(1380,1135037413930541228),(1381,7505387856700126030729720984199195),(1382,13356005721448725102666),(1383,1121528813870252208),(1384,1288079525166710806),(1385,9298244509318241820880),(1386,73448995856160252103032966),(1387,8523206506205483950226),(1388,1085495067773632685),(1389,576493191252230170),(1390,10551929455767185498137),(1391,1040449725517127830),(1392,12765709902292852490266),(1393,7674777888649368625296),(1394,38689205310399632243949594),(1395,32039965665507386935296006),(1396,1540294300586926150),(1397,1292583676697788442),(1398,576494839311581206),(1399,61057026490673648194666635),(1400,1085494518957400233),(1401,12987052816778052313120),(1402,1035925232752582790),(1403,856689267197407851383156326406),(1404,4722929496601989447742),(1405,8486488679886492393677),(1406,55616491349509745386070151),(1407,68008497545424204245057670),(1408,8929174493463661822102),(1409,114363102478471),(1410,34760417753075173089165326),(1411,1085491219147604103),(1412,123709823778849),(1413,15975159621249294188566),(1414,8486466158589753508040),(1415,8486331036855090659496),(1416,9187564043226314358990),(1417,10551947485560401297437),(1418,13208413754460270772294),(1419,824256049930616982),(1420,116010826260627),(1421,1040455771153162409),(1422,1121523315976364201),(1423,13208386729564038815782),(1424,8560329705974331457736),(1425,1040455772629491847),(1426,9298280541963484094633),(1427,8671005660219488985293),(1428,71032878418060948539039944),(1429,9187577558973266985127),(1430,1558296054712582203),(1431,614085967264501865862003212471),(1432,74961702814824861019668632),(1433,891425031574052344718489616454),(1434,1121528814205984976),(1435,10551893428619433951249),(1436,76473708761179823500034248),(1437,70730683825120790760251596),(1438,8634058125577939419334),(1439,9298244509316563935374),(1440,123623216985053249566523402),(1441,38689574245281106233901082),(1442,12765709907790410670109),(1443,73753441132045577401852082),(1444,1013430326641533073),(1445,123708816728209),(1446,127558852591655),(1447,10551947485560871034905),(1448,851277648030400656),(1449,12175256455500821782571),(1450,1040449725516660871),(1451,130304208887976),(1452,2535600816706752625042968336105510),(1453,27808651550416137942679574),(1454,4243165518152532705305),(1455,104584701487576381735493665),(1456,9150521906047507890285),(1457,69521130771167260804972683),(1458,4746653365566915466453483746058440),(1459,579425459663930110651060027592),(1460,792729753094414482),(1461,67706708632200790344679456),(1462,34760602292582301121044559),(1463,623997044324487282064853745838),(1464,111225787599529900205940815),(1465,75264524642109967228846280),(1466,1558314196654506013),(1467,3039579),(1468,544757697290793403921059741836),(1469,118211594076231),(1470,118211594018951),(1471,128457260727661745998151750),(1472,179771359182854),(1473,139103053611165),(1474,114852565094406983399596124),(1475,1085494518957547718),(1476,1842015679511912458),(1477,132506990485703),(1478,132506990485680),(1479,34458149440711615975153682),(1480,1504253408134668358),(1481,69520134529876093897367686),(1482,968389381894381703),(1483,62871706699349633019265160),(1484,1040449725516931207),(1485,1630361895557636173),(1486,72846303851798961763590289),(1487,127008761258150),(1488,1139543211507310793),(1489,118207768879242),(1490,63475173277808086433841299),(1491,1085491220020101280),(1492,1085481871217631337),(1493,12618090917005437362255),(1494,1085491220020125856),(1495,9298244509318174744777),(1496,1094477526137757862),(1497,205062408601640),(1498,121510733349021),(1499,8560329705972183711912),(1500,8929061901822569136274),(1501,136351656902713),(1502,9187564032779745624237),(1503,16711868620),(1504,1121523315976560841),(1505,1288077325875019790),(1506,1044962122311319758),(1507,16711778457),(1508,1121528814138884321),(1509,1139547610493149365),(1510,4722888963654916128830),(1511,842273746773524627),(1512,1612416766616059942),(1513,138554572284025),(1514,139100905865373),(1515,132506990280785),(1516,8892393620597372199057),(1517,1135039612953878729),(1518,1288059731944095769),(1519,53199119357155448965939336),(1520,76171514199765411257778348),(1521,1044962122311327951),(1522,1035945575999725770),(1523,13208386729564038815814),(1524,114363102224523),(1525,932325396946477190),(1526,921139219441970303187357958226),(1527,106390785351392678063595552),(1528,69521167570066619963170950),(1529,614091105900292572028834799814),(1530,819750800968704143),(1531,1950108670390173718),(1532,114363102478351),(1533,1080961228623446157),(1534,9298244509318241714379),(1535,9187564043225576104141),(1536,1058460275534569670),(1537,76171514199766512648708300),(1538,1094503366003351690),(1539,136354475983053),(1540,10551947485560669921312),(1541,1117020815726657748),(1542,7626502961104250170341420549374024),(1543,12987016787981905813536),(1544,9298244509316631068777),(1545,7261726632732959085979889155498082),(1546,544759813907237043329574289551),(1547,13355924648406880313355),(1548,1040455772629557383),(1549,1044962121035997319),(1550,133055538421906),(1551,1040449725315375251),(1552,1139530566184034442),(1553,1117024664487215302),(1554,1121528812594897041),(1555,100067437764751),(1556,130306356682952),(1557,1121530463137489065),(1558,73148646198809848877400102),(1559,12322934001327489499150),(1560,111225898316026437949849648),(1561,8486484144393913065499),(1562,1139547610023592096),(1563,2974031),(1564,8892375600151817486536),(1565,1121528813870399686),(1566,136904298864847),(1567,205060126621702),(1568,1121531013564825808),(1569,9298280542513306992820),(1570,12765583798204147130397),(1571,74962367014719950362837190),(1572,1558296054712647739),(1573,579421832554398342737652990090),(1574,114852675792881974466011165),(1575,968387729405624455),(1576,3394610782212584636438),(1577,224854087524358),(1578,9335174030110903509197),(1579,1058459725644292241),(1580,15033630753),(1581,1040428282691068039),(1582,1085463729074946190),(1583,932356186829086859),(1584,119861130453138),(1585,8486322025257252274310),(1586,896312544523829383),(1587,9003105606938620502163),(1588,1044962122311000233),(1589,1013430876330262673),(1590,123705595469969),(1591,8117409665079062012051),(1592,8117414157133615882380),(1593,8597218666330316988586),(1594,1040428282691272873),(1595,1085497266528559277),(1596,544755278406032920444406988938),(1597,10551947471814962421774),(1598,1040448076048335047),(1599,7933036814230610911367),(1600,968388282986668167),(1601,127008761233447),(1602,1634898480936575074),(1603,1103514961828012178),(1604,16242204891),(1605,9298244509318241452204),(1606,10470228001),(1607,9298212923638247186507),(1608,96218677100583),(1609,86445058993852979754565654),(1610,98416425255046),(1611,114852675792886373519163437),(1612,842269349062525062),(1613,2535581007247460636867287574519822),(1614,8523382168583599734931),(1615,1040432681274695830),(1616,8523413684433464967302),(1617,968391031765778567),(1618,8892339564757392293904),(1619,1040455773166624934),(1620,69823804979453883109982342),(1621,968382784086392978),(1622,31131758528153741401669642),(1623,8855274904080005603375),(1624,72543814313632103021019278),(1625,4722645732437975711782),(1626,11437499272096421175334),(1627,118211661652110),(1628,936862535705018507),(1629,599232499111764944048062873743),(1630,127008760782983),(1631,1089999768187879590),(1632,1121528813870399654),(1633,1121523864255922360),(1634,1013424278992388256),(1635,16980525283),(1636,896306371543924372040243961903),(1637,1139547610023583904),(1638,1053963823470960778),(1639,1049465171377447046),(1640,126458200121478),(1641,1121528814205796553),(1642,113259361722383),(1643,12322888959833724805134),(1644,111225898279992691517685777),(1645,846782120068754461097887612934),(1646,8855419053355559501905),(1647,188022327492663),(1648,15033565217),(1649,13577366650333306880080),(1650,23575750664013640577925126),(1651,113257281757265),(1652,13824811023),(1653,164378196393990),(1654,17531121683048928624328710),(1655,12483739711),(1656,56826413423925238221193362),(1657,932341339932188806),(1658,842272098110234792),(1659,109412398870107956041179215),(1660,2072634),(1661,2072639),(1662,113811198722191),(1663,1531994),(1664,119853948723275),(1665,74962293182675219765354664),(1666,1990714),(1667,100616522227758),(1668,102811518492747),(1669,8523328107792261324935),(1670,8523413693231168536710),(1672,1925234),(1673,126458199138375),(1674,101716571013289),(1675,127008760971335),(1676,995415378779332754),(1677,6862977020473640075402),(1678,833262149740863630),(1679,27717009467),(1680,824254950485975175),(1681,1121498024323154088),(1682,136355080093864),(1683,10551893428619433918481),(1684,2072682),(1685,8265123232005697019962),(1686,9335137971074227364009),(1687,12322906976431257542726),(1688,73450730012249808406995078),(1689,103916399558813),(1690,968374537145409671),(1691,842273747109200022),(1692,56826413423925238221193367),(1693,8486321992267675230262),(1694,74960116115567355374223382),(1695,1040455770549117063),(1696,1089999768255258790),(1697,127558852501670),(1698,1085466478122492072),(1699,132503232192687),(1700,623997044361407791257462669479),(1701,15033663521),(1702,1053944579802652841),(1703,13577348635934797389872),(1704,1085463728604979342),(1705,3210102807980673679430),(1706,1121528814205984944),(1707,9335174027362191507637),(1708,12765628834750780792858),(1709,132505379938449),(1710,136355549880488),(1711,16108036281),(1712,13355929156955920621615),(1713,133606435250377),(1714,1121523315976298665),(1715,16107184225),(1716,1058466322915647630),(1717,1013423729169260689),(1718,1117024664621293736),(1719,6752314571529672384654),(1720,9187564043223428407462),(1721,316950433453541336762848763966),(1722,7932924208295196278922),(1723,96768768655499),(1724,8929061902373466046630),(1725,15101141145),(1726,1085491219280551951),(1727,8929075413172348158118),(1728,128104850071694),(1729,8634058125027780444298),(1730,73146875099735434166681735),(1731,8855364996965891448886),(1732,927841582420713487),(1733,1540294300586926102),(1734,1085496714558021774),(1735,8892375602350840471697),(1736,37783396492986990186774584),(1737,128106460790951),(1738,7600761199081552486428),(1739,8744810635517526139046),(1740,130305752514731),(1741,623996742093032377854448730280),(1742,73147907779596203298873423),(1743,2072666),(1744,96768767614991),(1745,103916131229846),(1746,8523413690482456576143),(1747,74962293209700666021634215),(1748,13356577678601401155626),(1749,1058444880224018600),(1750,4746653365566915461945481910894726),(1751,69521130766643865874161798),(1752,515045625596326953934933082138),(1753,1896078671149195334),(1754,16242204843),(1755,9150666051479267508390),(1756,1040432130981437511),(1757,2103172047373022330904),(1758,72846267097939996992471174),(1759,1396163716999208998),(1760,1121523863249158325),(1761,8265069165717538734161),(1762,6789226069126523469958),(1763,1121523862846480534),(1764,1053967119656853683),(1765,8671005660219421368459),(1766,9335174025159879524520),(1767,103372086810108647520862230),(1768,12766200861180406939674),(1769,1099002567986659442),(1770,9298122849998177460310),(1771,13355924648408021327914),(1772,1794172),(1773,139103322218711),(1774,138544975421531),(1775,62871780364736984255660168),(1776,1094492919233421465),(1777,123709890945181),(1778,4612203982418153283609),(1779,842273747646120104),(1780,9150404784419448447030),(1781,13872496542763753201720),(1782,1841985993033531402),(1783,1085463728873414798),(1784,6899906541816393212058),(1785,6936818045461833425043),(1786,896317493198766215),(1787,6899911046515666509959),(1788,16242204859),(1789,6899911046515263619206),(1790,101716235460671),(1791,111225787599529898527817745),(1792,101167351849095),(1793,1121520012408012934),(1794,6899906541816393212043),(1795,6936818046012461760659),(1796,968375087236817043),(1797,1040432681274720431),(1798,8523238036351483216022),(1799,8080516174183870578843),(1800,11437499272096421175318),(1801,136901614297260),(1802,828762948898177171),(1803,119857236893723),(1804,10552519480646496944142),(1805,75264524642109965081100456),(1806,1292596872448065586),(1807,8265123242997524987979),(1808,102266795712559),(1809,41875103893079294094780398186447364128),(1810,833266547921584281),(1811,8523382168583667310797),(1812,1085495067438088337),(1813,233104854622267),(1814,12322888959833657655343),(1815,8486322008206566809616),(1816,8486430115493780512810),(1817,134705208270977),(1818,1008919572671488015),(1819,9298244509318174343337),(1820,138555110105330),(1821,41875225666782005104206695762565955729),(1822,129666223386726832070721558),(1823,131951059410991),(1824,11585037196439035723823),(1825,109412398870107956040917039),(1826,123709890470041),(1827,8744693534779314937998),(1828,6936696433977169379421),(1829,599232500292500697545736077446),(1830,1837537373954220104),(1831,1040432681274515591),(1832,6863017558368784269427),(1833,222109000056931),(1834,10847144907794660253719),(1835,74962256293718159898493070),(1836,264946977058585755172139646990),(1837,833266548458487961),(1838,114363102445583),(1839,1040445877024596103),(1840,8633859946850014077069),(1841,1914089222441812010),(1842,106390084321065885076029457),(1843,932341891634380939),(1844,8523413693231168536719),(1845,30830781564451929039388678),(1846,104878927046553096636031055),(1847,827016490425324027076103684110),(1848,1121530463808970936),(1849,623997044324487282614945054891),(1850,63145347830456800377835441619514777626),(1851,136905372737745),(1852,8486515704233438339277),(1853,792729753094307879),(1854,213858702778378),(1855,123709085573273),(1856,921139219441970303187357696050),(1857,162181455118376),(1858,1121528813467697312),(1859,8117526762517664342156),(1860,123709823328401),(1861,4722884429816101527578),(1862,38689205305889983759122461),(1863,891425031574052344718489354278),(1864,132505983910064),(1865,1121520016233332893),(1866,2176950012070290743302),(1867,9335174032310597722319),(1868,8276139231400080858977336694308914),(1869,222654258888719),(1870,1139543212648169648),(1871,1085491220019675281),(1872,1085491220019650705),(1873,1121523314097250473),(1874,594281947880267333963476230187),(1875,9187564045425673101465),(1876,1040432681274704047),(1877,623997044361407791257462661287),(1878,1040455773166362759),(1879,8633913992795529773222),(1880,1139544861981777981),(1881,16980459747),(1882,76473745650164369345388712),(1883,936862535235256395),(1884,38689869460746876731506730),(1885,1010267275345448851108805279782),(1886,103916131229862),(1887,10551947481162623344672),(1888,1121520016166199441),(1889,8929061902373466005673),(1890,101167352037399),(1891,1135026959374860320),(1892,9298276025712023183453),(1893,71333523232276441975726225),(1894,1085494517682217105),(1895,932356183070220359),(1896,932341341543014539),(1897,55616380669045303061651592),(1898,1058448728514478119),(1899,1121528813870096557),(1900,7600842255076402921494),(1901,932341341542989959),(1902,73751411801025943633666201),(1903,8855473083357954695207),(1905,103371644061172647355605014),(1906,708167595791243862386629935126),(1907,1121528812259319953),(1908,788225053955334286),(1909,842269349196734606),(1910,10551893428620440633366),(1911,990912328840593562),(1912,824254950418817166),(1913,70126220951324129169359015),(1914,1540340481685938263),(1915,4722875442959154135072),(1916,6936682921528617173085),(1917,200662080110598),(1918,8929264565456276480169),(1919,1085497268139008167),(1920,981902378725490711),(1921,27506161791550352840015878),(1922,4722776344522744111118),(1923,1085468127255675049),(1924,193521630584849),(1925,119859250946183),(1926,76169041687463664078471200),(1927,4888640139939974774716667598012592),(1928,55617266144289887205113992),(1929,126458200178759),(1930,8634098644228005576842),(1931,1085491220019675289),(1932,1121498023584923801),(1933,1085468127255666827),(1934,4759651822669700218905),(1935,235851083202582),(1936,111829881506892948957519927),(1937,7674566190327541407759),(1938,569508639874179046496250413171),(1939,9298244509318241558704),(1940,9298212975316300472413),(1941,100949475365900790123339790),(1942,66496823744058005491163275),(1943,1504311682318065678),(1944,1558304301049856011),(1945,98967926169768),(1946,108203104088588605979025455),(1947,4908915117066986324986216219795629),(1948,614091408020873337216225706134),(1949,8855491099955487432747),(1950,5111763977949434501379228699934825),(1951,8929075414271926919334),(1952,1990762),(1953,936862535235281035),(1954,1504246261309030447),(1955,284753715308046413883553030161),(1956,69521167673662056447795350),(1957,66800715464475091397607563),(1958,1135026965348057115),(1959,106390194929469433955590176),(1960,1117015866649149592),(1961,968374535333232778),(1962,118209782145162),(1963,8117553796212875042955),(1964,9150666051479267893455),(1965,74961665925842512922214550),(1966,1040449725651345550),(1967,8855378505021028368525),(1968,596757829619378413292138127536),(1969,981886983817609243),(1970,3874072990348069928984),(1971,1035937327380496551),(1972,986402131471908998),(1973,10551816865776501235726),(1974,1139534415481405600),(1975,842273747645841542),(1976,74962256293718160435437736),(1977,15052930516600733884422),(1978,584378731421040985658298343599),(1979,8929061901823307538601),(1980,1414199006430904349),(1981,117657945956491),(1982,28110587807869520008265734),(1983,8633913992243559088167),(1984,968376736571383955),(1985,1139543210836074669),(1986,1121528813870252205),(1987,1094492919300546707),(1988,100949475365906288218857486),(1989,23690477630),(1990,544988887400448062),(1991,7711459685072970612876),(1992,11142761196131822420006),(1993,6899884019420209848474),(1994,8154253602084701175944),(1995,544756790596415182150296567953),(1996,19261292606),(1997,576494838908895246),(1998,25569525822),(1999,1950106471165780006),(2000,4462645157823652441288706662539409),(2001,4722848400468722704410),(2002,9187519004479986434217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c34485b31491 0x3c436788d30946 0xd1418188d50d96 0x22bc4c382df0de2) (w 0x233a067c3330736 0x1b3c46888850372 0x289446583790716 0x2efc28486bb06ee)) (q (w 0x33c0ec835919ea 0x23340f786c511ae 0x20ac43882df03f2 0x285c0fb800b1f02) (w 0x6e61cd88af130e 0x233c2d98b7b0b9d 0x16943e886cf1266 0x1b2c46588d30a96))) (q (q (w 0x76c3788ab70a12 0x5cc46481f9119a 0x20ac0b48c8d110a 0x3b41cd88af1f02) (w 0x261c0fb800b0372 0x7245d3458f942e 0x14040bd8a111b1e 0x178446885071556)) (q (w 0x2a0c27f83ad12be 0x23340ed86f11a4a 0x20ac199816903f2 0xd1446a81b901da) (w 0x3e040f7858f03b2 0x261c50b81f70016 0x232a0dcc39b115e 0xd1446a81b901be)))) (q (q (q (w 0x2c7c0858f03b2 0x7dc1cd88af0de2 0x261c50b81ef03f2 0x163e76d8cf28373) (w 0x344a345c7370341 0x21c2499c3ad1416 0x27d429c495f8366 0x234423988549423)) (q (w 0x9243a28f07055e 0x114422783fd119e 0x261c50b839b115e 0x275476284f48e8b) (w 0x234c25687450f42 0x261c50b81ef1762 0x3aa23a2c39b115e 0x1e866898933043e))) (q (q (w 0x1e44bc8199119d 0x12b429487a10e8a 0x7bc5d888d3118e 0xe6c4578987142e) (w 0x2c6bf8e068333 0x2ec40ea8edb1da2 0x22bc4c38a1703de 0x2646fd47458736)) (q (w 0x22bc50b8247130e 0x37d41ea47a18736 0x36046c18a371352 0x91c12485c10f42) (w 0x14a40cc88c50e8a 0x261c50b81ef1762 0x23220ccc39b115e 0x6660cc87459262))))) (q (q (q (q (w 0xb406c84d70f19 0x19f433c8659085a 0x20340d080ab015a 0x27bc39b8727148e) (w 0x6cc37887a70f3e 0xb4684844c805b 0x11cc0d985b30e46 0x1ddc03c8855119a)) (q (w 0xa4c14c829b055e 0x3b44462803b03de 0x22bc1238f0711a2 0x17044c38a170736) (w 0x2c438819d119e 0xafc083812b024e 0x6647c08329065e 0x22bc0f78bb111a6))) (q (q (w 0xb64c38a170736 0x684055c07d10a9 0x1f1c4688737135a 0x22bc1238b45138a) (w 0xe32056ca170736 0xde405688d70712 0x33b2056c39b115e 0x19f41dc825b0966)) (q (w 0xd5c2e78dd70c1e 0x1f0c3e087eb12de 0x221446681db168a 0x1440b68a0d0532) (w 0x91c01d89870742 0xff450b839b115e 0x23444d6885481b3 0x55405689c5035e)))) (q (q (q (w 0x299c0ec8e05110a 0xa64192837706f2 0xe6c4578247130e 0x1f1a056c107142e) (w 0x5545a281af0d16 0x68664d88d08333 0xa4c1c4c29b055a 0x7641c58377064a)) (q (w 0x21540cc88851c0a 0x3640568079011a 0x1b1436888d71192 0x22bc123802d130e) (w 0x41c4698a170736 0x5b47c981d8815b 0x3661cd88af1c0a 0x26b442a807d0331))) (q (q (w 0x1f0c4b78cf711a2 0x33ec46b8cff168a 0x2b415f80d9110a 0x22bc123802d130e) (w 0x2b60838a170736 0xab446b81a11191 0x379c36286d110aa 0xca414d8079011a)) (q (w 0x23340fc8ea9141a 0xb44c380ad0b66 0x285c1cd88af048e 0xe6c457883311a6) (w 0x6867368b44815b 0x128c2568f49118d 0x19f45bb8538871b 0x231c1c68816885b)))))) (q (q (q (q (q (w 0x392c46488cf03b6 0xafc36886cf065e 0x2b464f88cd0656 0x14222898711a6) (w 0x285c1cd88af0012 0x2b61cd88af0d96 0x233c1c6c4ad0335 0x23347c086cf118e)) (q (w 0x22bc0fb81f90016 0x2b44c38a170736 0x3e047a945cf91a6 0x2332345c39b115e) (w 0x233c2e0838d0bba 0x22bc00f802712f2 0x37144698a170736 0x1b2c2e7868b118e))) (q (q (w 0x2b44c3839b115e 0x2b41958986815b 0xe361c688c68e47 0x1c8c17085cf065d) (w 0x261c1cd88af015a 0x379c19440ad8e8a 0xb40fb8edb047a 0x285c4c380ad118a)) (q (w 0x304a2e7c39b115e 0xa2470a47238916 0x22bc50b8cf5130e 0x366a393c02d0736) (w 0xa3c51b47458d5a 0xca466786d10f1b 0xb43a288d517c2 0x22bc11e80ad118a)))) (q (q (q (w 0x261c50b8ea90736 0x19f41dd87628e8b 0x23242568f3109ea 0x27541ab87c50da2) (w 0x189430887fb0ffe 0x23342d9874511a2 0x33d417587271d52 0x234c1cf8987044e)) (q (w 0x2c06588cf118e 0xe6c45786c511ae 0x3522393ca17005a 0x2d6446a8b2b0612) (w 0xde446b88d311a2 0x2d6a3a2c8cd03b6 0x22143d0c1550aa2 0x261c1cd88af1be2))) (q (q (w 0x118c24589b88f4f 0x323433581550aa2 0x9ac1398079110a 0x1e9c0ec8c5d0716) (w 0xca446481f90e8a 0x1c9c70386d1142a 0x39408f86c511ae 0x233c2e7800b192a)) (q (w 0x2b4462802d0de2 0x22bc50b86cb020e 0x261c34588c70736 0x173e1cd88af0d9e) (w 0x1d143f2805906ed 0x76c1cd88af11a2 0x233446985b311ae 0xe8c27d84608d17))))) (q (q (q (q (w 0x261c506800500b2 0xe6c4578247012e 0x2b446285cf142e 0x117403b805c8e4f) (w 0x177c35e88d480ef 0x1fac41b85cb0f06 0xfd429b87c30f7a 0xddc1bc830900ee)) (q (w 0x26b415681d90e4e 0x16cc0aa85510d16 0x1b2c36888d31192 0x235c44286cf119e) (w 0xc944668cfb01b2 0xa6c14c8a0d03b6 0x173c1238a23012e 0x261c50b839b115e))) (q (q (w 0x173e05688c5005a 0x189446a86891479 0x1b1446788d71d56 0x379c62e86cf11a2) (w 0x1b2c469832b057e 0x173c64f88cd005a 0xa64511829b130e 0x22bc12388c5012e)) (q (w 0xb60568a170736 0xcbc19581f71edd 0x22bc2e7802d015b 0xb64c38a170736) (w 0x1b141ba80cf11ad 0xb41cd88af19ea 0x285c0fc88cd03de 0x379444240cf930e)))) (q (q (q (w 0x1b446f988d31192 0x1ab41ac83010d96 0x21c44c3839b115e 0x1e822e7c02d1056) (w 0x22bc36888c9142a 0xe2c6f9468b8736 0x1c9c34588848e4f 0x173c46a834503b2)) (q (w 0x43c0678cfb11ae 0x7bc0dc800b118e 0xe6c457833103ee 0x20ac4388987142e) (w 0x66c46740cf805a 0x1b443678a151192 0x23140cdc39b115e 0x285c466802f0132))) (q (q (w 0xb7c005802d063e 0xbe1cd88af130e 0x1dd436785c11979 0xc7c16f800b005e) (w 0xb406782e105aa 0xe6c4578a17130e 0x2c36887d4805f 0x261c06782e105be)) (q (w 0xbc463839b115e 0x6e634488d6805f 0xb5450b802f0ee9 0x261c067802d063e) (w 0xe32017c39b115e 0x233436888c91c96 0x261c1cd88af1e72 0x25c4628009000a))))))) (q (q (q (q (q (q (w 0xb4415802f142e 0xe6c457883311a6 0x392c0cd88c6819f 0xe246bb81f9119a) (w 0x1b4436788c9119e 0xd240ec86c511ae 0x215436580cf068a 0x1e404b808d118a)) (q (w 0x24002802d130e 0x285c1cd88af005e 0x6843f288c4819f 0xddc46980590b66) (w 0x317453388d10d96 0xa6c0ed8a0d119a 0x235c06c8885052a 0x261c14c831f19f6))) (q (q (w 0x91c01680cf1a3a 0x285c1cd88af005e 0x2a6424588d08337 0x232c4638e4b0fca) (w 0x16406f8de50b66 0x1b2c1bb88d511a6 0x66c0ec8301068a 0x20ac43886f11192)) (q (w 0x28344668009000a 0x221414a829b03b6 0xc7c67d88d701b2 0x33c68e89870532) (w 0x22bc0178247005a 0x22bc3688a170736 0xe6c45788330736 0x33e13581d8805f)))) (q (q (q (w 0x2214462819910a9 0x285c06c8097011a 0x33ec46b8079020e 0xb44c3802f0642) (w 0xddc18080ce81b3 0x232406c800b01ca 0x37f414c82930da2 0x285c1cd88af1a42)) (q (w 0x261c01783210646 0x33e0ce88cf005a 0x232435989db1b15 0x235436888d30d12) (w 0x1b141a288d70d96 0x41c19986f119ea 0xc841918d75118e 0x22bc1238987005a))) (q (q (w 0x3660178a170736 0x234c46b883109e1 0x1bc436586c5142a 0x41c199839b115e) (w 0x362a0ccc02d005e 0x66446a419b9062 0x35d446380d90692 0xb401783210646)) (q (w 0x22bc0678247130e 0x232a016ca170736 0xacc468402f8a92 0x335c4f08baa819f) (w 0x6660fc85dc81b3 0x3c20cec48b1f09 0x2b02082c4c9020a 0x1ee457441a1895a))))) (q (q (q (q (w 0xe2603e844c8647 0x226a1c6c4ad0a71 0x173e083811b0656 0x2f22345c7bf0a71) (w 0x1fac5f347278be2 0x1dd62e08bc48e8b 0x18da172c2e50ef5 0x71405547a19df6)) (q (w 0x150c2a885af110a 0x12b42488b050a66 0x23145d587b313ea 0x233428c85131652) (w 0x232446b8bc90be2 0x2acc4f8807f0d9a 0x29fc4fd8509118e 0x312436b83688157))) (q (q (w 0x16fc457822702c2 0x27d405583f50d9e 0x2eac3dd87b30e36 0x12b44668b29118a) (w 0x2f2431d88c90be2 0x144c28c807f0d9a 0x27ec5598509118e 0x2ae46b8a7f13e2)) (q (w 0x177c2f88be71199 0x117422f8bfd075a 0x25046938079118a 0x3a4c5a581ab10aa) (w 0x1cdc3f58b4f110a 0x43c6c587bb0f6e 0x1424463807f0de2 0x2acc248851d10e2)))) (q (q (q (w 0x233c53f89f113f6 0x102417245bf8156 0x2d2c42a42e58922 0x281c0a9807d110a) (w 0x1b4478988af1e3a 0x1bc417288c51622 0x14744388509118e 0x1fc33880ab0b82)) (q (w 0x232438985af0356 0x2acc24885190b7e 0x1fe53f89f113f6 0x762055c285112d) (w 0x30ec46642e59b1a 0x1722dfc3ad076a 0x21d446746d7881a 0x232a3d3cce110aa))) (q (q (w 0x1b0403f47bf9ace 0x234c3b7889a8f83 0x38623b7c8cd119e 0x15fc2b5843117f2) (w 0x1a6419b8bb28ad7 0x384412c82f30952 0x29ac1b5867d0cf2 0x1cc44df8a470e2a)) (q (w 0x2b442d982cb0e5e 0x43446488d302c2 0x1b5444d86c30d7e 0x2df464a433780fe) (w 0x25b427f89910652 0x17242e583ad03b6 0x2b4442189828d33 0x1a643f787370ad6)))))) (q (q (q (q (q (w 0xab40ec8e09099e 0x234c3d385b3112e 0x143436186bf1192 0x1aec2ef829b06b6) (w 0x233433283370bfa 0x296403f866b17fe 0x21c45df87bf0a06 0x142467088cf0a22)) (q (w 0x3e0c15c43378d5a 0x2efc32083368ad7 0xcde28487bf00fe 0xcda34cc6c500fd) (w 0x1fc34c88af0d82 0xa3435f8cbe866f 0x3e0c2b786ec8f4f 0x1f9615c86bf03ae))) (q (q (w 0x19ac33285f50f4e 0xf247ae89950c82 0x141c59c85730756 0x280c4ff848b0a02) (w 0x94a19bc07f066e 0x1efa3d3cbe90d8a 0x25c6d747ef952a 0x205e1278253000a)) (q (w 0x20ae32182650dd9 0x2c9a1a7c34f1e31 0x121c52c83ab166a 0x8c40ed883c9063) (w 0x1c6c3f583690b96 0x55c62287c70f86 0x234c44284ad0b66 0x17ec5b348439196)))) (q (q (q (w 0x19ac567866d0c82 0x1afc46949319d3a 0x25e61fa838c9267 0x260e0aa868b1625) (w 0x1efa4c3c6c300fd 0x2e824c8c9ff0a32 0x265603f8991130e 0x110c0e180730cd5)) (q (w 0x15cc1d585250c82 0x1bc4503887080e7 0x1cc28a81ab00f2 0x11743bd83ad0012) (w 0x122c4ca85730b5e 0x1fc19b88c71406 0x1cc46d9873a80e7 0x225c0b089890b2e))) (q (q (w 0x233c039800b012e 0x1b1436088c7115e 0x170c03c85af0356 0x2c3422e83ad0ae6) (w 0x2324245877b160e 0xcdc03f86f11406 0xeaa039c987132a 0x122c2898b0d18aa)) (q (w 0x1afc1468d408b2f 0xeac2728e711476 0x1b0459a8f850c82 0x2c3422e89310be2) (w 0xcdc4ca8073130e 0x3acc2e949b980fe 0x1afc03f49c58be2 0x32d413c89aa93b7))))) (q (q (q (q (w 0x1b141a288af1c36 0x170c356864f00fe 0x3b5c37649ab8666 0x1dcc4d581d90c86) (w 0x175457481db0f76 0x276c2e088d31f4a 0x17c473889c5075a 0x261c4648337118e)) (q (w 0x1fc24086c11546 0x210a4d5ca5909ca 0x9ac45786670bbe 0x1bb4377869906f2) (w 0x265403f86431056 0x261c4648337118e 0x271646688cf09ca 0xe4445788171085))) (q (q (w 0x764376869906f2 0x177c2fe865d0cc6 0x233c463807f0d7a 0x3d1c43c4843919a) (w 0x27be375866693c3 0x1fc18081d90436 0x841a2820293e3 0x34b46cb829503b2)) (q (w 0x384c3b749fb80fe 0x22bc40b89fb112e 0x27c437686610d8a 0x271442183330d76) (w 0x261c46486ad0c9e 0x296427286c11546 0x26542cb89b91356 0x1afc039807f066e)))) (q (q (q (w 0x11143f7407380fe 0x231c3ab88708b2f 0x6ac28e83370de2 0x144c03f8597186a) (w 0x1ce03987bf13fe 0x6ac3628875115d 0x1efc71f8c3d0b5e 0x261c464885500fe)) (q (w 0x165e4ca80731542 0x1adc2fe856b0dd9 0x120432089310cca 0x15ae4c3833700fe) (w 0x1fc51d86bf1085 0x106c5b18ab31192 0xeac2728337130e 0x1cc4ca8aa10ad6))) (q (q (w 0xe4c0ec85fd13de 0x13c03f818d0722 0x106c00283370746 0x15ac1d584e7130e) (w 0x1cc4ca8aa104f2 0x19842d188848cc3 0x21c45b188cb08c6 0x15ac5e3841b1566)) (q (w 0x232419b88c70b2e 0x26540398aa1130e 0x2d922b5c60904f2 0x280c4ff895b0916) (w 0x1fc304856b0b2f 0x1cc4c38995066e 0x1724328860e8ad7 0x28dc3f5896f075a)))))))) (q (q (q (q (q (q (q (w 0x250427880790f6e 0x234c25685b3021e 0x21c45b181ab0d7e 0x234428e8c3d0b5e) (w 0x231c1fa807f0f7e 0x23344c388c9066e 0x233c4ca80731542 0x22fa328c6f10f82)) (q (w 0x19940ec81c90d6e 0x3c3c32082ad0562 0x122c28e8ab30b5e 0x2a844c3833700fe) (w 0x15ac44b899500e6 0x198632887c1119e 0x152c0dd85cf18a1 0xe4417d84ad110a))) (q (q (w 0x1bb435d88af11a6 0x38cc6ab86c50d7e 0xac420d81d90c82 0x1fc4988b63055a) (w 0x232442a8337118e 0x26540398aa1130e 0x1f04467856b112e 0x6ee33088cb0ca2)) (q (w 0x7342d181871109 0x13c1d188711196 0x139c28b841b000a 0x6ec231892b0902) (w 0xcdc46386510cc2 0x1cc55089871192 0x1f042cb87c1132a 0x261c4ca833700fe)))) (q (q (q (w 0x122c3f741bb80e6 0x12b40b089f68ad7 0x234c2d1c8af0b2f 0x2cf41d686bf0d8a) (w 0x26ac3608b350c82 0x280c3df88c71192 0xfd44c3833700fe 0x231a2e7c1bb00e6)) (q (w 0xeb449986990b46 0x232402a848b08be 0x144c3e0841b13fe 0x261c19b807f0752) (w 0x168e2e7807307ea 0x17d403f87e50cd5 0x1772328c9ff0cca 0x27dc1d68a37051a))) (q (q (w 0x170446984ad02c2 0x1b1435f88c7115e 0x10cc206866b0ca2 0x122c4d28aa10f82) (w 0x1fc4ff88c90a4a 0xfd44c38995066e 0x168c2e781bb00e6 0x19861c881c88ca3)) (q (w 0x19840ec83930391 0x174c35b85f90dda 0x1b042e0851d08ae 0x1cc55984330d7e) (w 0x1fc32881bb0b9e 0xeb42cb88c88377 0x234c45781bb12da 0x168c03983f5130e))))) (q (q (q (q (w 0x1fc36288c70d7e 0x6ee2e785af066e 0x168c2e784450ad5 0xcdc55081ba866f) (w 0x367a039c99500e6 0x234a0ddc07f02aa 0x1e446486bf1282 0xeb422c896d0812)) (q (w 0x21c40dd88c71e3a 0x14242898ab3110a 0x7140d5807f0de2 0x6ee03985af038e) (w 0x19ac29280b91eb9 0xcde1d283a90c82 0x115e1d68f1d10e1 0x1cc247848d0f7d))) (q (q (w 0xeac2bb81ba8ad7 0x15ac03f89910a26 0x1d9a2cbc7bf13fe 0x225c5e58bb712de) (w 0x2ba4159865f0f6e 0x2efc1d688c71262 0x190c32081d9167a 0x17042b586c50c46)) (q (w 0x234c36188c90d82 0x280c773807f0d7e 0x2f922d1c59700e6 0x2cf45df8cd114c6) (w 0x1e41d6896c8b9f 0x1d7441789b70b92 0x1172328c8010ff6 0x18541fa84430162)))) (q (q (q (w 0x2c3c2e783a90ca2 0x1bb42d9823105f6 0x1aec46681d9112e 0xad415985df0d6e) (w 0x19ac3328b350536 0x233c4698ee70b46 0x1b140398a03115e 0x1fc35f86c30d82)) (q (w 0x324a058c5970ad6 0x385c3dd88b50e6e 0x2ee443689d909e6 0x33447b38007004e) (w 0xacc05c845f075a 0x250c4638f0f056e 0x1afc36086c50de2 0x3a2403f86c31742))) (q (q (w 0x16bc0e281ab0b2e 0x168e03980b10ad6 0x2cf4463816108ad 0xcdc59d88c9115e) (w 0x16bc0d585a30376 0x1b1403980b11d12 0x15ac03f86c30d82 0x32344cb40b18b2e)) (q (w 0x1e40b082310a22 0x23242f88897199e 0x117450188af119e 0xa6c1598a911606) (w 0x2a842b98b830cca 0x2c437484e31d22 0x1b0436185971742 0x1bc4039856b0d8a)))))) (q (q (q (q (q (w 0x2c6462807380fe 0x2eac3118b7f0f6d 0x6ee2d983b516da 0x16743c7846d10b9) (w 0xd8c6ac853909aa 0x1e440ec82eb1d02 0x225c40282b3055a 0x375c11682310c6e)) (q (w 0x1f145378a471a5e 0x17243f687e70f4a 0x280c356807f0daa 0x2c41fe87bf0c9e) (w 0xb3c21643378b66 0x8b43d043638966 0x3ac46ac442d846a 0x1c6c3e2845786d2))) (q (q (w 0x10b46eb88010ffe 0x11b61fe86d506c6 0x1ff41ab84d90ced 0x27ac6eb84a90ff6) (w 0x5940b18703085a 0xcdc1d883b908da 0x1efc327807f0daa 0x206219bc5b30162)) (q (w 0xd5c2968bed09b2 0x115a236c60f0ff6 0xd8a0b2c165046a 0x11b4299416382c6) (w 0x20943ca84a90a72 0xec40b281630e1e 0x1f142e585c90032 0x1fec3ff871b105e)))) (q (q (q (w 0x17f419b860f1002 0x19ac33285df0d6e 0x231c5df841f0c82 0x1fc36a85b30376) (w 0xff450186ad0f7e 0x1fc46489330162 0x1fc46688cf0d86 0x1fc67c807f0d82)) (q (w 0x2efc7598bc482c7 0x17c459a89a10c82 0x280c039807f02c6 0x1cc66a41638f7e) (w 0x233c44f88c882cb 0x1fc37886c10d86 0x118c34c88af0162 0x232219bc1630536))) (q (q (w 0x1b0c46688d301b2 0x280c03f8d550d7e 0x36623180b10f7e 0x1e7c5378a6d19f1) (w 0x2c446483fd089a 0x1fc36088cf08c6 0x140c46380d90c46 0x1efc19b8a031ab6)) (q (w 0x36603f86c302c6 0xd8e37686b71325 0x8c42268c370c29 0x1b0446785b307fa) (w 0x1b14058807f115e 0x355446689871192 0x127c35f843911a6 0x1cc03f833701b2))))) (q (q (q (q (w 0xfa423187bf1406 0x16fc6a940d982c6 0x118c35f88d3095a 0xff45018503118e) (w 0x233c6ad86c31192 0x1efc03f81630d82 0x276c2e043378162 0x59419bc6c1066e)) (q (w 0x1fa06cc07f01b2 0x355c6a24165866e 0x1fc2f88d551aca 0x76219bc7bf1406) (w 0x198c15682b11aae 0x115e3df8a0300fe 0x76c22687e90b95 0x299c236c29300f2))) (q (q (w 0x11b414a452d9056 0x375c6428d7688db 0x14b4236822704a6 0x1b0c2d988c907fa) (w 0x1adc3608699119e 0x115c1b186670bbe 0x234c6638337119a 0x59424f86bf0872)) (q (w 0x2a8c1f480d9112e 0x1efc058816308c6 0x366039807f1406 0x1e942e58da10899) (w 0x375c3fd87ff105e 0x11b20b1c3fd0b66 0xff42d98163044e 0x1afc46788d31192)))) (q (q (q (w 0x118c03f86c10d86 0xb2c3c041638162 0x369c44d88711776 0x12b46a983ad0bba) (w 0xff455589a5118e 0x23342f888c9115e 0x58c2e088cf11a6 0x1b1436086c30d7e)) (q (w 0x1fc33385df0162 0x58e06c849108c6 0x2f146a983b51199 0x234c2e084ad07fa) (w 0x1b0c35f88c71192 0x23143608aab119e 0x1244231807300fe 0x58e0b1866301b2))) (q (q (w 0x24cc03986710ee9 0x1fc31c8aab0cba 0x59606c849102c6 0x59446689db1b39) (w 0x233c55586c31192 0x58c31186390162 0x58e06c849100fe 0x335422689b5050d)) (q (w 0x177445781db0462 0xeb41da88cd0d8a 0xff446384ad1aa6 0x233c2e086c31192) (w 0x1fc28080b10d82 0x225c24e846300e6 0x36446986f102c6 0x58c24b80d882c7))))))) (q (q (q (q (q (q (w 0x226a0b1c07f0d7e 0x33e20b2c8710222 0x27d429c833782c2 0x233c05883fd0f66) (w 0x231c4ed88d3095a 0x1b0436188c90a02 0x29b21b1c0d900fe 0x1d744b782811496)) (q (w 0x8c429c87c70f86 0x225c36288af02c2 0xeb42ee81db03f2 0x362c57488cd02ca) (w 0x170425683631756 0x23241fe89db11a6 0x1b0446388cf0d86 0x1bc428085150162))) (q (q (w 0xd8e0b180d900fe 0x1bc41188089132d 0x1b144578073118a 0x16bc0d586c1119e) (w 0x1fc335829b01b2 0x5fc2b0445782c6 0x1e3c28587cb0392 0x12a425683d9118e)) (q (w 0x27d44d98539089a 0x1cbc3998a011cb2 0x1b543788b3700fa 0xff406c859b00fe) (w 0x96c1b4446d8356 0x11b4462449184c2 0xeac20f88cf00e6 0xacc42a836314ee)))) (q (q (q (w 0x3640b185af0cd6 0x1b0c4648457112e 0x2f1222bc07f0d82 0x11b61d58aab07de) (w 0x15dc320816108ad 0xd8c06c807308da 0x1b0c46486c5115e 0x6ec463445780fe)) (q (w 0x115c59c8507119a 0x1b0c46785c11192 0xd8c0b1807f0d82 0x1cc46280d911a6) (w 0x115e06c8ab306c7 0x1c6c75e8a6b114d 0x28143dd815703b6 0x12b45d588bb1122))) (q (q (w 0x23241da83790376 0x1cc462807f0722 0x1bb47c188cd03b2 0x19942ef821f0d6e) (w 0x2c442bb86410cd6 0x1b0c46385c108ae 0xd8c28486c50d82 0x364039807f11a6)) (q (w 0x1ce03f86bf02c6 0x1fa0b1c161115d 0x1ecc4fa8539066e 0x276c46984ad09e2) (w 0x27fc28488c707fa 0x231c087807301b2 0x27fc28e88710a12 0x1fc6cf807301b2))))) (q (q (q (q (w 0x1ce03f80b11a52 0x226a03fcb770a69 0x1a7c61240b19786 0x262206cc6430dde) (w 0x6920ddc1610d16 0x26dc457433780f6 0x115e256853486c7 0x253a236c079129d)) (q (w 0x12b427a449f80e6 0x15860398d1e8a5b 0x211a2b5c0731411 0x167633c859786ae) (w 0x196c2d1c9511019 0x2c841f085d28b7f 0x18e61d985c887c3 0x8e2328c10f09e1))) (q (q (w 0x11c21184070ea6 0xd9c624853904b2 0x206c38d87c506d6 0x8e60b0867d103a) (w 0x27d4203c0731089 0x198603989488cbb 0x253a34cc07312f9 0x90477446f18366)) (q (w 0x1d5e3dc84f48ea7 0x2f323b3cf9d0dc5 0x1ee4330476f80e6 0x6a427684508eeb) (w 0xb420344ed8f4a 0x21123c0c9f5080f 0x3cc4781467b8cf6 0x27d42a7854d0a72)))) (q (q (q (w 0x211456183b7075e 0x153625683fd104e 0x13d22a7c0890351 0x112629c81a90892) (w 0x19aa3c8c9b31091 0x1304424479f891e 0x35ec2ba8f168983 0xcc09189ae8f43)) (q (w 0x1ece2a485a48067 0x68c3dbc7190cc1 0x6de1fe81b68f7f 0x3223e0c5f50cd9) (w 0x2afa3e1c06d092a 0xc046e047cb80e6 0x1f9e4b788488fcb 0x1d9e31286f90ecd))) (q (q (w 0xa4a3f4cf2f0bb5 0x277a3f6c2951576 0x102463e47ef80e6 0x1fee4ba845d08be) (w 0x169a3fec0ef05cd 0x146c2b947ff88f6 0x11bc2d448179d12 0x206e03989509033)) (q (w 0x175a412c1fb1db5 0x175e14b866d08aa 0x20ae5fe8c2708b9 0x39c23d0c1c30f41) (w 0x309c22f46a98d52 0x13061fe84c09087 0x1bd243acf990349 0x284c6e848bf80e6)))))) (q (q (q (q (q (w 0x25061fe85389257 0x228444e88a7095a 0xa1c7528cae9287 0x2c54466495b850a) (w 0x3c1168a4292fb 0x2bb40d28369007e 0x21144df89490e32 0x119c3ca403f8736)) (q (w 0x156c504446788d6 0x1cc4ae446b8df6 0x264678f8948930f 0x1cc4234995876a) (w 0x26ae3448af89343 0x2a823d4c7a909dd 0x26be22e845f07c6 0xaf24dac5b31799))) (q (q (w 0x26de6bb8299011a 0x26ba4dcc02d1071 0x12342d7848d012a 0x246c2a88890938b) (w 0x18563f3861493b3 0x1f9e5748f0109e5 0x226c3efc0730fbd 0x123428d8cc493b7)) (q (w 0x222c596888293bf 0x3a2428d87129117 0x76c070832c93df 0x1d7408f8285029e) (w 0x231c00586f513b6 0xb444b80730536 0x123460083ad0a16 0x23c0498079134a)))) (q (q (q (w 0x2af205ac9c5016a 0x2354469883909b6 0xb403986f511ae 0x234c5af88c689b7) (w 0x27d43dc84db1192 0x1cc26dc8451292 0x226a4edc02d0a86 0x2ec40d489f18236)) (q (w 0x76c44288af02aa 0x1d7439b82851316 0x231c46780730dea 0x225c285802d1192) (w 0xa6c4e580b513b6 0x14742858c6d13de 0x271444b80791d12 0x17ac3658f3a816b))) (q (q (w 0x199400a82330f52 0x177c142828309e6 0x25244a9875d0f72 0x232446388d50dea) (w 0x142c0398459075a 0x233c01688970a3a 0x225c28e850b13b6 0x17ac36384da8bd7)) (q (w 0x150c28e850b00e6 0xb444b843d083e 0x272c03c80b50666 0x27bc4ef89c50536) (w 0x117474489a5091a 0x1bd205ac9df091a 0x1cc30a44db9616 0x1ea60398a748bd7))))) (q (q (q (q (w 0x27160e986431451 0x31d24edc2cb15b5 0x274c70849f78562 0x6a24fdc11109e6) (w 0x27067bc81531382 0x3082250c3e90941 0x1cc65949ff8d86 0x20c631d88309403)) (q (w 0x25fa501cf991311 0x10bc5cb497f8c4a 0xe6c086894c940b 0x265e03d8996940f) (w 0x3e5a504c1690309 0x2242284a13817a 0xd0c16a832a942f 0x28a65518e90944b))) (q (q (w 0xb84621821f1aed 0x28ee192832105aa 0x203c32d88571b85 0x350c2ef81a70e66) (w 0x3aa4354829b11a2 0x1cc04b8079020e 0x1aa60468ce1005a 0xb5417086031885)) (q (w 0xa4a42bc3210c07 0x1aa442b8a3d9a8a 0xc8416a82e11476 0x28f2354c247064a) (w 0x3cda42bc2d51e0e 0xb840ec86030a12 0x91c190885705aa 0x25c3548a3b064a)))) (q (q (q (w 0x16762d9859c8d53 0xa6251dc46f14e5 0x1cc2cc4a3d86e2 0x237c49288d88b33) (w 0x236646d88e511c2 0x2402472c0731329 0x28dc46c4995943a 0x17742cc884706ae)) (q (w 0xb403986cf0b82 0xc9408382bf108f 0x1b44013812b1c02 0x3dbc0918c5905c2) (w 0x28f444b48d98642 0xc84700832511b2 0x2d2c55948d99ede 0x14b61da852c943b))) (q (q (w 0x3a4c50e843b00e9 0x74c0d58c8d09d2 0x35fc44b8603108e 0x1b4451e85dd06e6) (w 0x41c16a82df057e 0x4ac0918e01064a 0x3dbc19088d9004e 0x231a274c2e10b82)) (q (w 0x292e4698a49951e 0x13a636786c509d1 0x3234531ce771d25 0x28f444b88470356) (w 0x41c17082bf0da2 0x4ac0918e01064a 0x13a47b78321004e 0x91c42b44e991b2))))))))) (q (q (q (q (q (q (q (q (w 0x2efc5e3812e908f 0x253c2068cd490af 0x309413b86630ec2 0x1a43228d4b0b06) (w 0xb7c42b8e030752 0x90c0398005020e 0x225c62185fd03b2 0x13a442386c5005a)) (q (w 0xc841708d7f0da2 0x3352034c2d5064a 0x33844a780790dae 0x380c42b83a9184a) (w 0xb40398005020e 0x225c1b9806900ca 0x310c2fe81d90486 0xb5416f82e10d8a))) (q (q (w 0xc942748321108e 0x1cc016894880cb 0x236a2c1cf1f00d3 0x91c6b746d79dc6) (w 0x1b14354476189d2 0x1d8644b84e90ec2 0x2834148821f0c05 0xb541708c430d52)) (q (w 0x91c03283250642 0x19c42b429189d2 0x140b685750316 0x211e28e8c8c8d53) (w 0x6ac30086a98d52 0x180c2fb86a88c03 0xb843628c430c02 0x19427482d505be)))) (q (q (q (w 0x2322300c3210356 0x4fc0c246a9895a 0x352c670816d00be 0x13a40d5860118b2) (w 0x236638c80688c03 0x23141d081071dda 0x1d861b686010ec2 0x28f60d580bf19c1)) (q (w 0x1702300c36d0c01 0x105e6538a93082e 0x1cc300810708d9 0x120c0e5446d805a) (w 0x49c0028e0310ae 0x29ac0a0812e94d7 0x25dc4314141800a 0x38fc4a7807b10d2))) (q (q (w 0x88c4a8880d0282 0x41c16f8603043e 0x177c039860109d2 0x225c16a83211886) (w 0x1d8436782e1005a 0x11b403286c50522 0x2194256885a80cb 0x1ee442c84f500f6)) (q (w 0xb40398069129e 0x17420688568283 0xdcc1d6814100c2 0x1b442ee81d906e2) (w 0x11b403285f9082e 0x41c16f86cf0b82 0x1d842748005064a 0xc841708c430c02))))) (q (q (q (q (w 0x1b14148889705aa 0xd242fe8c4280c3 0xcbc7068eaa80cb 0xb840ec834900ca) (w 0x6da032c06105aa 0x145c1a841418a92 0x75c612869b1ce2 0x39dc7c241b783a6)) (q (w 0xa46239844e8447 0xb861a2869d1ce1 0xd1416c869d168d 0x28b424b85228643) (w 0xc967388acf09ca 0x13ca1a8c39f1f35 0x141d1439f8222 0x11b63638bb8882f))) (q (q (w 0xe8e02b8a0d0745 0x3aba274c4fb19a1 0x117a291c1d903de 0x2a22217c461085e) (w 0x23fa100c2011ece 0xd9c29b888b0702 0x386439789bf13ea 0x54c4cb46019c2e)) (q (w 0x16bc5d085728c07 0x117a3b0c48b1eda 0x1841974857812a 0x131409484fe80c3) (w 0x123442a48598792 0x234c49288c890c7 0x219646788cd118e 0x233c466859d11a5)))) (q (q (q (w 0x184194459d80e6 0x17f62fe866c80c3 0x21a60f9834900c1 0x8023b6cf430ed9) (w 0x1cdc0d4488b83e6 0x6bc42a47bb8f76 0x4dc62c41af910a 0x6b60d68adc92ef)) (q (w 0x2fc24cbc3431571 0x1c4b24a6b800e 0x29de15b8b9c92cb 0x1ffa4bdc39d12f5) (w 0x1bec3d947ff8e02 0x29fe1cd8f6a8f67 0x37a40cc7011031 0xe9449f40df8dfe))) (q (q (w 0x2a263628b248dff 0x2c3205ac1c70169 0xe8477241c796c6 0x2a560168c2c951f) (w 0x227a4a6c39b1299 0x1cc0cf489f8736 0x66e37b819a833f 0xe8a4e0c39b1381)) (q (w 0x143b643a380a2 0x2ae61cd8abe8edb 0x25ca318c6f90c61 0xb47c846f98dfa) (w 0x2aee0e08fa092e7 0x16723f3c4eb0fcd 0xb476c459d805a 0x2c163808d7295bb)))))) (q (q (q (q (q (w 0xe0a41fc83f15bd 0xe6c39d43838382 0x2c1e1d08e228e77 0x164a585c0731a79) (w 0x2f4c48e4593805a 0x61cd8000923b 0x37a274c02709d1 0x1bf451f40df8d5a)) (q (w 0x28fe0398a948dfb 0xb423acc39d0eb1 0x1bdc4d542d183ae 0xe8e00283a28def) (w 0x2b72380c7011ded 0xf2441f49ab80e6 0xe0e0b78382907f 0x2c2a54ac0731c61))) (q (q (w 0x1cc2c94add805a 0x2476356891c8b27 0x2aa2000c1610001 0x6de6aa8acf036e) (w 0x1172554c9751901 0x325a585c92d1852 0x1d7c1544b0f86fe 0x2d1448c42a98e7a)) (q (w 0x224e493889311fa 0x3922589c10f10ed 0x2c9629c853302a2 0x32323ebc6250fad) (w 0x2282593c1ab0312 0x23fa594c877021a 0x1ac0c64895912a 0x5e4025818e9657)))) (q (q (q (w 0x9c40c4404b82fa 0x7fc1098e3684e3 0x17d477f85d483ff 0x31a410f8c74968b) (w 0x25060b08940968f 0x2c9a58bc213162d 0x5f2593c1ab0096 0x15420e4b4f80a2)) (q (w 0x1c004809c96b3 0x2d8e64788fe96b7 0x237448189050981 0x352a482c90b11ea) (w 0x20ea485c1ab0316 0x30dc2264b6582c2 0x2fdc4004b678c1e 0x1cb639681a496db))) (q (q (w 0x22ba5bdc1211da5 0x232446288550b22 0x3e2a2c8c02d00e6 0x4840784b7f80e6) (w 0x1245a7818c972f 0x12e0258188973b 0x13ba5d5cddd1191 0x163c14c4bb1876a)) (q (w 0x47c64a824b0b1f 0x2ece64f8e0b03f2 0x31406181c107cd 0x2f9e2458be897a7) (w 0x276a530ca6114ad 0x2a8c61c4bf180e6 0x339c4684bf789c6 0x17f615885fc9843))))) (q (q (q (q (w 0x26da614c2ab19c1 0x11a472649b78496 0x762616c5a50b52 0x269a61bc2ab055e) (w 0x277c6b549a78856 0x28260798a0893bf 0x362a61ccb4b1555 0x310437647758eea)) (q (w 0x2b4a622c6411883 0x1a12628c6650dd2 0x11e41718f870d72 0xb8c26288590b7a) (w 0x1a162f88bf688f3 0x2d9441b89f51ce9 0x1ae60b08951108a 0x23444668c3111a9))) (q (q (w 0x1cc5614b6580e6 0x68603981a09863 0x2c52642c0731091 0x338a58ac3b50b66) (w 0x385c7b14c8f8c4a 0x2bae57581a29927 0x24ae039894b1255 0x2142276c71909d9)) (q (w 0x46c38c889d166e 0x20ea4a5caed1292 0x16544384c978462 0x25bc3074595918a) (w 0x232446783fd1092 0x2f0c4404c9b80e6 0x13b45084caf98f6 0xb41fe840700d2)))) (q (q (q (w 0x36d42ee4a118112 0x33161a58e4e997f 0x234442a8e3f1bfd 0x2ae60398ab8998f) (w 0x1b241cc4ce38a96 0x33ce0038d3099cf 0x25746ca854b1221 0x10a43074911957e)) (q (w 0x8242e544218842 0x10e456744298422 0x2e9c6704cfb9aaa 0xea44184cff8356) (w 0xb8c07289e29063 0x1bee37d8af89a13 0x2be645d85b31171 0x25ea687cd3b114d))) (q (q (w 0x3b544574d138462 0x2664568831b00f2 0x1bd401687370ee6 0x25dc5dd802d00e6) (w 0x21c444d810d0b36 0xb445f4d1d94f6 0x2041ef80cc9a5b 0x4ec09c831b0022)) (q (w 0x1ca43b989990346 0x16942138d2d0e6e 0x25dc01680730b52 0x225c5bf810d0b36) (w 0x226c438802d1a3a 0x1fd42f740cd9776 0x4ee3d284508273 0x8ea1efc0730f21))))))) (q (q (q (q (q (q (w 0x1cc37845ef8ea2 0x35541098e1a8e53 0x1e844af47519982 0x2b4453d47f590aa) (w 0xb42b54d1d8236 0x34ee2a48f8c9a63 0x2eaa68ecd1d115d 0x25725d5c6c90d7e)) (q (w 0x376269ec07312ee 0x342c46685b3159a 0x21244b78d3d10e2 0x1cc01686090836) (w 0x342e46888cb07ea 0x12b456289ff11ad 0x342c46784131192 0x234c46583f5005a))) (q (q (w 0x117c231848f091a 0x2c049842f08c2 0x232419189488827 0x234c46380730d9a) (w 0x21924ffc3ad005a 0x2ee419882bf0da2 0x9c4ff8845148e 0xb420983cd0052)) (q (w 0x104e463800b00e6 0x295c44b85930ff1 0x3d0419886cb0c12 0x232c246845f004e) (w 0x7dc44547f98126 0x232c2468a330ff2 0x2eac2d047f98126 0x1cc01689510fa2)))) (q (q (q (w 0x1b1c209488b88c6 0x222c58183a9180a 0x27fe00584130ff2 0x295c4648593112d) (w 0xeac2058409119e 0xa4013833113fe 0x222c581845f078e 0x24c20986cb0ff2)) (q (w 0x177c49744138016 0x232c670895c8b27 0x118c039802d0916 0x48c4af894e8ff3) (w 0x3a52445c073020e 0x235c53a8fa306fa 0x2ee419886bf057e 0x262c150888b053a))) (q (q (w 0x21244e6800d00f6 0x233c0168073115e 0x8043fc8e3e853b 0x76c0fe81f31966) (w 0xb413c8231053a 0x233c457885500e6 0xa7439a8896853b 0x9c5dc429d8016)) (q (w 0x14e41fa84610052 0x1f1436388d3095a 0x584039802d1292 0x11b2150c8af1192) (w 0x1b34150801f0042 0x1b3c14ec00b053a 0xa72150c8c70826 0x11b646384130da2))))) (q (q (q (q (w 0x1d8c06b81150351 0x2f34178807b1e62 0x11b443288c9095a 0x291c60c88cd0b66) (w 0x1a442287190f8a 0x225c36588d30b82 0x34039830f005a 0xa741ad88550016)) (q (w 0xa8446788c70826 0x13d41d6846088db 0x100c3dc876301a6 0x233475c894907ea) (w 0xb446985c11832 0x344638073061e 0xbc446488cf06b6 0x3b6c11380990d96))) (q (q (w 0x165c43242f183ee 0xbc436585c11832 0x2332178c073005a 0x234c2e08c19136a) (w 0xbc44678073005a 0x232436588d3095a 0xa8423686d1118e 0x231c0058413053a)) (q (w 0x25244ae8e3c853b 0x241c4f088ec85e3 0x37e2236c85d11ea 0x1c14e45978d96) (w 0x2ec0c247f9800a 0x17c460d40bb817a 0x30643648c88817b 0x3d5441f877891db)))) (q (q (q (w 0x23b43fc81fd000a 0x1c6c240bd817a 0x23b628487f8907f 0xafc5178601160d) (w 0x3c2c081832d030e 0x1afc36583210d76 0x225c60e85bd0cca 0x3004219843518b2)) (q (w 0x840e683f50812 0x128c40a80790132 0x2c0c5df85110a1a 0x2ac46518c4f1902) (w 0x1c3fc812b0796 0x2efa05ec8ed017a 0x1414e80bd0902 0x11ec4ae40bd800e))) (q (q (w 0x4ac6518aa910aa 0x1414e88d11196 0xb44768073000e 0x14443fc40bd817a) (w 0x2f647680bd18b2 0x24fc4ba8a0518fd 0x328c0d580310126 0xd0c78846018246)) (q (w 0x3f42718a12902b 0x1ac13580c112ea 0xf1c29048ed97be 0x7cc019802b01fa) (w 0x352c40a88ed03b2 0x338404980310c02 0xae09180bd0356 0x23421e3ca5917e5)))))) (q (q (q (q (q (w 0x148646588550b0a 0x3162300c0050e69 0x135425b402b8056 0x1404b8b928e6b) (w 0x8f4156829291db 0x238c442490783ee 0x142c64648e391a6 0x146c6a5492f9a96)) (q (w 0x324c03f451b991a 0x1fe15f82df149e 0x10fc064814d0655 0x12340d582e3134a) (w 0x352c0d780b5023e 0x28ac0bc495f991a 0x51c0a6807f01e2 0x235446480c9095a))) (q (q (w 0x1474389843f0992 0x6ac28d89a50a2a 0x47c246892f118e 0x352c40b88d7016a) (w 0x234c2a181af191a 0x352c6468e8912be 0x2fa402e407f835e 0x23c54c840d00c6)) (q (w 0x314027845c80c7 0x1fc209808f016a 0x32346a581ab091a 0x2a0203fc92f035e) (w 0x7ec72b414d83aa 0x8846db4179997a 0x48c41f44138baa 0x145673f85ae887f)))) (q (q (q (w 0x262c4bd8e9b1ca5 0x1d642db451b8462 0x1c2c0e887411d36 0x390c28d829f0546) (w 0x33ec5df451b8462 0x329c331884292bf 0x313a421c3c917c6 0x329c6548bf5004a)) (q (w 0x25ee21783aa804b 0x11644e88d631541 0x26d655183990792 0x2b42262c4c518cd) (w 0xf244bd49e1821a 0x9c69b8bb892f7 0x36d465f8d0d000e 0x281634089e293ff))) (q (q (w 0x225a519c7c50a65 0xa343f44a759c42 0x1e7466c47e980f2 0x99476b8c728f3b) (w 0x329c1e4878c9503 0x240c5a188dc8f1b 0x393457984049553 0x2ac63cd85490aae)) (q (w 0x4345ee833b13b9 0x35ec3898f168677 0x294e5298e8493bb 0x25742a284690f29) (w 0x25244d88f4f157e 0x2afe74885ae92bb 0x2c1e74480b51451 0x56c57680d50a71))))) (q (q (q (q (w 0x175a576c9490f8a 0x175e2fa81f10562 0xc325a1c2891915 0x1cc41d4b93869a) (w 0x12bc08a84489077 0x2eae17c89e28893 0x2f76230805b146d 0xf54382805b1b05)) (q (w 0x30162f88e7297eb 0x7de0fb81f901bd 0x19b414b8d9308bd 0x17c422a85d29837) (w 0x84c2ed4c67959e 0x11fc6004213843e 0xf7e1ef8d2e88ff 0x296a640c5091ab9))) (q (q (w 0x378c0e64a5b80a2 0xc0c7bd8185173a 0x278c0fc83431d7a 0x3226024808d1c16) (w 0x33643f4c5df0fd1 0x76415688d108e6 0x26cc4ab88851912 0x26fc4fa89e7101e)) (q (w 0x5840d4872f0e66 0x1b0436688d71192 0x231442a86c711a6 0x1cc0058097011a) (w 0x41c36788af005a 0xa6c03c8e0b1a2a 0x283452d81f90526 0x9b477c473393c6)))) (q (q (q (w 0x7644718c4904d6 0x2354397834513ea 0x23240b0819b0352 0x1b3450c88d311ae) (w 0xccc01686c70d82 0x292c0b087ba8337 0x231a3ddc02d1192 0x1ccc09480dd0336)) (q (w 0xa4c68a807914b6 0x1b3c45781f9141a 0x66e4f181071c16 0x1e436386cd0f75) (w 0x35d408386cf115e 0x278c0cd824b03f2 0x23241d68d908e67 0x1b043668cbf11ae))) (q (q (w 0xd1446a86c711a6 0x1ccc14b821b03b2 0x9041258d75118e 0x382c19981f90336) (w 0x384c4a988d48337 0x7c68d85db0bbe 0xccc0cd8005004e 0xb403989e31c16)) (q (w 0x254a0cdc6cf03f2 0x203e016873380e6 0xacc42a807d1115 0x984385488b805a) (w 0x1c6c379865706ca 0x347c37a8adb101a 0x203c19e888b11a2 0xa6c2ed82270bbe)))))))) (q (q (q (q (q (w 0x12640138d21118a 0x2c15082eb001a 0xb403982e91772 0x66c15f88af03f2) (w 0x187468a42a18d9e 0xb5c6bc83591636 0x4dc0cd86cf03f2 0x2ee47bd82a0867b)) (q (w 0x4dc36781f9067a 0x1e4414842a18d5a 0x26cc3f4865a867b 0x11cc68f8849101a) (w 0x43c3dd465b8536 0x76468d80790d9a 0x2416b8d790692 0x231c0cd88af03f2))) (q (q (w 0x1e4615088d50d9e 0x195c1b286db0cf1 0x203438d8a471d32 0x347c37a884518a6) (w 0x89c2ef85b115b6 0x9c69085db0bba 0x26dc14d800b001a 0xd146b88ea911a2)) (q (w 0x2ee40ea81d705d6 0xa8446a879105d2 0x7e42e1802d00e6 0x66c15f88af0c12) (w 0x8e2150c6cf11a6 0x196c36688c9095a 0x283415585b110aa 0x7641a588d10826)))) (q (q (q (w 0xb5c6bc8d471e66 0x18240fc802d00e6 0x234c0cd82bf115e 0x8e644b86cf1eee) (w 0x61439b81ab1a4d 0x270433c8885103a 0x235446b85b10d12 0x1e452d804910aa)) (q (w 0x35c436088c51a1a 0x26dc5d98a0d0566 0xbec17e81070496 0x2ee400581d70686) (w 0xb47bb823905d2 0x66c15f88af03f2 0x21c421f88d3118e 0x8e644b86cf0542))) (q (q (w 0xa4c17c83471b55 0xa8443882391d52 0x8e644b819b03f2 0xa4c69f822115a9) (w 0x35e2150c1f91d52 0x1e460eb82ad1abe 0x26dc02a865f0c41 0x1e440ec82d70016)) (q (w 0x66c0fc89a91d5a 0x283436786c71eee 0x69c3448e1c8c43 0x21540d988d511ae) (w 0x2344388d710d82 0x41c64a8127136e 0xb5c17c8bb91c02 0xafc0fc802d03b2))))) (q (q (q (q (w 0x1b3c36388d30336 0x196c462479180f2 0x21544ac80ef15be 0xaac6bc82e911a2) (w 0x16c43c881d7055a 0xb40398a0d0c42 0x3ddc0cd88af03f2 0x2ee2077c6cf0d8e)) (q (w 0x92c79982d71ea6 0x1b3c0fc8f7701de 0x2c6a077c6c70336 0xbe412081d90c3a) (w 0x8e40778ea90526 0x225c0fc819b0d8e 0x66e6c888c881df 0x104c0cc84550cd5))) (q (q (w 0x113a11ccea903f2 0x231442489b317ae 0xb403984130472 0x1e40cc83ad03f2) (w 0x225c75480ef0b82 0x3bc2e089a90d76 0xa2c6cb88971d52 0x8e644b80ef03f2)) (q (w 0x231a120ca850331 0x1cc1208ca71322 0x17040cc83ad005a 0x41c44b81f901de) (w 0x92e0d98d268483 0x295c00482411771 0x225c07781f90472 0x66c46b423986e2)))) (q (q (q (w 0x231c46a86c50da2 0x91c67a8d75068a 0x47c55b419b8666 0x92a16bc2530016) (w 0x21c446286f50e6e 0x14c1a1885508ba 0x16c79982b30cc6 0x1cc20982d71aee)) (q (w 0x66c08389a9005a 0x278c70580271636 0x17040cc83ad0472 0x225c0fc88d301de) (w 0x253c04a8a268337 0x35dc03c8d751a1a 0xd144388f33052e 0x7e401680730696))) (q (q (w 0x6644f18027020e 0x170411c8e0b1636 0x66e0cd889701de 0x1bc211cc79d0521) (w 0x231465388c7021e 0x21541a588710472 0x351c15588d10826 0x327c4f182f903b2)) (q (w 0x2d1c03c829b0482 0xeb40cd8a0d0526 0x17044d481990bbe 0x225c0fc802d00e6) (w 0x19b81de 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52178324404540922302229504235372142606),(1,220453289410566),(13,126455515504777),(18,69823804979453883109982376),(21,1008920128266493985),(22,63),(23,123153691680859),(25,6752269527285920596103),(31,2596413366571885129873384928395282),(37,544759510679549847462585991314),(48,1121499123901980838),(49,936862535705043083),(50,9298280512273448853676),(52,428),(57,129),(59,40047192331988312521137636160897663115),(63,113811735674913),(85,11142617080943813640206),(86,6899911046515867697290),(88,1288129554824822798),(90,1013423727491358865),(93,63173310847859545213141137),(94,136903090692231),(102,1117021912419205217),(103,97318524297328),(108,76473745654651475627057297),(111,1035928528602734689),(119,129208119910446),(128,4949432886693967323635782427803794),(130,329429556983314167756427346892381201023123),(152,117659959230615),(153,13577312604388663763017),(156,15053083657681976754216),(157,1932087675817869326),(160,38690238395625053528645649),(166,131953543487632),(177,12482994203),(178,100065759387671),(179,27202970889757340920266758),(187,119857237680263),(188,9150666051479267565703),(189,123709286916303),(201,109412029908202684592807978),(204,1040455772025577647),(205,133056410607662),(206,9187564043226247192749),(207,1117019163707097185),(208,4243165518152533000218),(209,1288063580436119574),(210,1288063580436119566),(211,1288063580436086798),(212,1288063580033433614),(214,1288077326143430681),(215,10470162465),(218,10201341985),(219,5111783787710920992413176068178065),(220,138546586230899),(221,3357676757270472687630),(227,8486466158589753491595),(229,554660008236408864685138469000),(231,72846045714492562034884760),(232,222104838832168),(240,13208413748962376736809),(251,824254950284402785),(255,623994626214580098034163835014),(256,8486439136440018600103),(258,1532018),(265,127006882013353),(273,1121528813870391469),(290,8892389092256384262289),(312,623988277582909994478114914452),(328,12322933991431280402446),(334,963884131992879242),(336,601709287545101041937327456431),(338,1360149213027319825),(340,4132304886632550826000),(349,594274089419844137426158207116),(360,75264561580636857687212205),(363,5030616993865876554747850454548614),(366,267427390608980068933149515790),(368,9187573055923462529205),(370,8892389088408227872910),(376,4908897787115657044923964257992726),(386,34759827421229969580310534),(400,9187573047676252905653),(401,1932107468168159302),(402,75264524642103368145567896),(403,74962256289190918019350625),(411,10551816859179431444497),(413,36572293687333141761703961),(414,38689795547651649579393038),(415,109415387251655096578826282),(416,4427475311459307946008),(423,136901614207129),(424,576490990618198030),(426,136351858475160),(427,3449203),(433,747786514375157185341655736334),(434,1414163272303001642),(435,1414163272303001626),(436,1414163272302936090),(437,1414162721943142426),(449,72845861093901949281116299),(452,1504246261309063185),(454,12765664862997775466522),(459,38690238179429178918953002),(460,1094496220117393614),(463,1540278906014588953),(465,7896138809287613046923),(479,103375185313601849316196424),(480,15053002578592818323462),(483,614091105900292572029103235270),(488,65894353330339971014918343),(495,3948013103325702045758),(496,8560329705974331482318),(499,109412682498185),(501,576949579437753854169768378502),(502,435805674616520401644369838214),(504,92369178402950),(505,128103306305670),(515,416),(521,9150666051479267647654),(523,1035945575932190859),(524,130305953980587),(528,1630361895557537869),(532,1612345298024603689),(534,2515296122368783587787465577086982),(535,113813212414094),(543,8929061901823173140615),(548,7018560560291902968517783527309331),(549,1504246261309063238),(550,1504246261309063182),(551,1504246261309030414),(552,1504245711217672206),(553,66499000698579723998519450),(555,12765664863547799822362),(563,1837530776011939919),(565,4612122911575868964893),(566,40213690672051463397749079809397743648),(572,8966171580347039801491),(574,29017319088589939268976656),(575,1058469621383405766),(579,1121528814205788361),(584,1414190210337841178),(585,123709286916241),(587,132506252378321),(588,96768768532615),(591,34087008124942),(592,1080987069898653840),(608,38689611206323248063561770),(610,9003105606938956046483),(617,1085487920612253835),(621,4722645736286467702806),(628,15436669079),(630,1062178850905948235340437471246),(631,188022327492678),(632,188022327492630),(633,188022327394326),(634,1540278906820018198),(650,1013430876330262681),(653,4036845963303466798325424248478827722582646802),(656,1585399025263312928),(657,70729023460508926341406892),(662,103367400792108542871592982),(664,111829881506892948152139803),(665,1558296054712647754),(666,1558296054712647706),(667,1558296054712582170),(668,1558295504352788506),(669,995415928132460742),(678,316950433232153379682829066302),(679,10551893428620440584214),(682,1837521980522823709),(684,309517351944682999927913291790),(688,3383355),(690,76171219020334487509377243),(693,436899746759032864),(694,66196547657538609962229900),(695,136355885498548),(697,139103322218696),(698,123709890822301),(700,136904298963101),(705,5839044630),(706,1585329197751205905),(707,1085481319381712967),(708,12987070831177098764368),(709,12987052816778924777545),(710,316941969902744236751417720854),(711,932341341542989970),(712,981897980947857440),(713,1612416773058781282),(714,10552465435253824413728),(715,1859771),(716,43433863675926),(718,1089999768120098866),(720,1585337444088905808),(721,24764219454),(722,1585337444088905760),(723,12987084341976316379168),(724,1585337444088807456),(732,224308023345251),(735,4722875446807511941168),(738,1925244),(743,75264266383184937218597068),(747,8892371099300633370793),(757,481939041164967978),(758,297137346941367964621597106216),(759,14905446625006609326090),(761,1085494517279613073),(766,1121528812326477993),(768,8634008573885799587975),(769,153522398298325593218313592849),(773,5030634339535196750063513282142342),(778,4722848421910810181674),(781,9298140877039728304144),(791,13577366650333038387277),(792,4612208498113751253054),(794,138548934877277),(796,13208337187768711700553),(798,9187564045425672847533),(804,1080994218401956011),(806,76171182131349388753494155),(808,188022327492633),(814,2842686),(816,3506238),(820,120408805597319),(825,940873120095320660024565923891),(829,4722888963653842223154),(834,1121528813870358728),(837,1292583126337929242),(842,9187564042676491477199),(843,10469777441),(844,279253966913945622),(852,119854485659731),(853,14020088512500382261301),(860,316950432936937920507387805755),(875,846820508149536170097108508694),(882,63140926257732844179407098236942032968),(887,9335151509361906786461),(889,213858971246598),(890,28992077886),(891,4612231017211466842174),(892,4464621029225822404656),(893,4612208495364301094974),(894,544997684231520312),(895,14430052505),(896,508960089508921376),(897,213856219643910),(898,8486466158039661658246),(899,216055242899462),(900,218254266155014),(901,213308745809960),(902,222652312666118),(903,224851335921670),(904,1842038771873669164),(905,123709890977992),(906,3449143),(907,1015914),(908,3514655),(909,3547451),(910,123709890978007),(911,119857237205085),(913,7261726632733180496448369571192930),(914,27506272503543844001349638),(915,1121528814138876129),(916,279236922268852238),(917,96768164479022),(918,38689205256340490441408526),(921,66527433310264),(922,12470512455318239862802),(923,3547423),(925,5821333838919515698717910599327758),(926,218256548134952),(927,220455571390504),(928,3187043),(929,3187015),(930,15680250435441118732358),(931,3186983),(933,162179173138438),(934,3350823),(935,3186987),(936,75264524664630714949877934),(937,1058442131310518414),(939,1932092074401251350),(940,4722830383870988599310),(942,3547439),(944,1139543211977072800),(945,17531416866987303042629638),(947,4612208498113751007292),(948,3088695),(950,936862535235518603),(951,522480785270915134),(953,3547447),(954,517963990765649942),(955,1040455771018895529),(956,8929206034605582499975),(957,1085491219147604166),(958,576493741612089370),(959,128658296430691),(960,347),(961,14020088512500852293692),(964,130307833077937),(965,2990435),(966,4746655843864993281921077015306378),(967,218258695880776),(969,222656742391880),(970,224306009833544),(971,3318099),(975,1085497266461343889),(976,132506251927705),(977,38689574240771459292577806),(978,3514703),(979,9335106457972940046507),(980,481918149437308975),(982,1288077325875019802),(984,3383639),(985,1585335794821455904),(986,316947410253454002461937500182),(987,2351166),(988,3514711),(990,3383643),(991,34087008157718),(992,1085494517749383337),(993,72845344589573134576918664),(994,3514715),(997,53332488470560),(999,64685206127272410331078795),(1001,1085496716705276043),(1002,1089990971020664967),(1003,309519165923789306921090285597),(1004,1396163716999209010),(1006,563003285842673696),(1007,5839044663),(1010,136904768463029),(1011,12618554831199376433222),(1013,3481959),(1014,8486322025807343861928),(1015,463901001410535438),(1018,1085491215791685665),(1019,37783396492999086157127754),(1020,117661637206151),(1021,8523382166934332252302),(1022,1089987120515678387),(1023,12987016787981905428497),(1027,72845455256526777952116878),(1028,37480832969660159670714408),(1029,4612122917624391122976),(1031,8121024568),(1032,38688983890914605919617038),(1033,995390085313699978),(1034,55315034689386229911437448),(1035,139103321661585),(1036,1585329197751590944),(1037,3383358),(1039,124829265653053476420935767),(1041,11585037213481465954351),(1042,1040445325121503367),(1043,316940156329556390618482655294),(1045,5111763977949877173695750816014503),(1046,56825306493165181198278796),(1047,3449191),(1048,9187564045424532250829),(1049,1532010),(1050,623996742093032377856596467912),(1052,4612231017210392854588),(1053,32989308600346),(1054,96768433111086),(1055,8929061901823173116039),(1056,508960090381475902),(1057,72846304045475188767637681),(1058,27918336062),(1059,136904298430497),(1060,28455206974),(1061,38689869442725882024812606),(1062,623996742093032377856596476104),(1063,123155772473377),(1067,936862535235526801),(1068,8966158069548157690003),(1073,123709085573136),(1074,111834567592453645356679218),(1076,1121499123834757255),(1078,117659959230487),(1082,576494839311581198),(1091,856730677555863171585989828686),(1094,8671005660219421614219),(1097,856730678662757894598180143183),(1098,856730678146176996343205036124),(1103,264946674421302480245042307086),(1113,963872585039691799),(1119,3539006),(1132,287),(1138,463918595677077526),(1142,8486434621845811880075),(1154,5111761502069503500065462410526762),(1155,8892172917275381571719),(1157,8265132240304329556001),(1160,539804122564168692977491230752),(1166,76171255940843675956265016),(1169,96768432914478),(1170,111829881547431942942285874),(1172,95667176218673),(1173,73148646144809535443288090),(1174,113813011112078),(1175,14429683745),(1176,626472924402985975673557475504),(1177,2072690),(1178,1058459725644046478),(1179,932357836364963985),(1180,3449209),(1181,1008908577555570715),(1182,73450914556265487358607560),(1183,14430077081),(1184,12765628834200420999227),(1185,7018293144695921571928420030791706),(1186,1693419988130340967),(1187,2892063),(1188,28723642430),(1189,510086307623607940699459420186),(1190,576510784042172438),(1192,27717009470),(1193,576527279736733752),(1194,9150666051479267770566),(1195,7708172398800220013494626989596701),(1197,6125881982250684735367682497757198),(1198,123315156404074242401353760),(1199,1121528813870309552),(1200,544750442739634438176733528204),(1201,37783396502006285545832488),(1202,8486488680436113793171),(1203,38689869460746876463071270),(1204,8486326530506415587462),(1205,544999334170386494),(1206,116562125701262),(1207,3481963),(1208,4612194984016132833342),(1209,1360200340318011430),(1210,116562259992721),(1211,15032655897),(1212,12766061192959392145434),(1213,8523364152535823220878),(1214,13208904651218371756102),(1215,13356357008817132494890),(1216,8929264587446643253417),(1217,27506272499037494252404765),(1218,1058469621920293067),(1219,53331683164192),(1220,1288079525166710798),(1221,11142315338119512449038),(1222,8043712770668483002454),(1223,1013423728900579470),(1225,132506722082992),(1226,8634112177563386011744),(1227,100617461899411),(1228,1288082823433101326),(1229,132505983885488),(1230,88521223381088),(1231,121504357154906),(1232,3440702),(1233,1040449725315334286),(1234,15101165721),(1235,32946770778245046251094044),(1236,1044962122311065775),(1237,113261374865430),(1238,1085463728873414795),(1239,121509995208846),(1240,3514721),(1241,3481935),(1242,1094501717876883671),(1243,72544219934816898037104779),(1244,563016481593065532),(1245,120407060603014),(1246,38689205310399632244293664),(1247,3416379),(1249,102814874558598),(1250,9335169526511208628397),(1251,1013431426891784399),(1252,1040449725382910154),(1253,1139534414675706009),(1254,3481903),(1255,1040449725517127703),(1256,70730683838633239379574991),(1257,2810167),(1258,3449175),(1259,38689205256340490441408534),(1260,9298212941231439978587),(1261,4722884429266077171738),(1262,1085491219952566425),(1263,8301967174510170022033),(1264,10551947470167238508569),(1265,1040432131183337622),(1266,2892119),(1267,3416445),(1268,1121496924475826326),(1269,213310893555784),(1270,1085485721589465289),(1271,123709756219537),(1272,12214525975),(1273,1139543211977187537),(1274,3416411),(1275,1085494515534741673),(1276,5111721883150033868310140299034650),(1277,34759827362673827502284825),(1278,108203104070562660382826534),(1279,73148535446330701119840422),(1280,279249568330498086),(1281,4722776344524556075022),(1282,8966158076143616778390),(1283,4722776342875020197913),(1284,56826413324833400894414988),(1285,1044962120432017583),(1286,1040432130981970062),(1287,36573880323514957748928556),(1288,3948013107173992554522),(1289,66498631664601462463430801),(1290,12550070355),(1291,1504245711217672239),(1293,13208413754460270542886),(1294,136904298438801),(1295,66196252509633430609363084),(1296,842269899086766219),(1297,932347939015483531),(1298,842273747780182166),(1299,9663946777),(1300,16175046832),(1301,842274297670213779),(1302,16174882992),(1303,1135030266030686301),(1304,1080987070167130256),(1305,1932094823784398922),(1306,599232500034115663481835536518),(1307,8634058125027579117706),(1308,6494024117452704669832),(1309,37783101309056311812931632),(1310,8264934056631018258465),(1311,1089999768119722022),(1312,17833685210871661313736710),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,3416435),(1316,1540350933690376214),(1318,91277847263391892178780174),(1319,13651153631026661179442),(1320,316949223900415307494430392345),(1321,1121528813467689120),(1322,9298276038911934242894),(1323,8633913992245169733770),(1324,132505379938511),(1326,5030617005654120920731282910216344),(1327,13208332681418425950255),(1328,542280306423910036403689472138),(1329,1121528813467205789),(1330,32644945066126123295170586),(1331,103915594293390),(1332,96218677321870),(1333,8486470650642897944723),(1334,109411771653779054783848495),(1335,3416427),(1336,8633913996085943459883),(1337,4612194984014522073136),(1338,102266796621887),(1339,8892371075658583056529),(1340,14020520860263969022012),(1341,1925210),(1342,136349642858551),(1343,1288061931168702478),(1344,616566985941785177053134708909),(1345,8486470663288824971398),(1346,13826056343),(1347,3023201),(1348,1121528813870080169),(1349,85770296074299),(1350,13577366650333239574576),(1351,86446239720610822038487062),(1352,1085484072322023622),(1353,1040449725315760270),(1354,1035941176207073322),(1355,93469629595694),(1356,114363102093451),(1357,118211594215559),(1358,9150670557827942711496),(1359,1058466322915647686),(1360,14832722120),(1361,1810641),(1362,4612122917622981713937),(1363,9150648036529794515056),(1364,4746638506656493238599231621021722),(1365,15101255884),(1366,747675610650206251),(1367,102261762416683),(1368,8276094665860934852607303108263946),(1369,16711950540),(1370,10551929457416452915225),(1371,136351858401432),(1372,53332488445984),(1373,544756488992145071750031548561),(1374,563016481592819768),(1375,1085491219214500000),(1376,4722780864068645797914),(1377,38689574245281106435366974),(1378,4612122917624525439038),(1379,27506272508047443628711954),(1380,1135037413930541228),(1381,7505387856700126030729720984199195),(1382,13356005721448725102666),(1383,1121528813870252208),(1384,1288079525166710806),(1385,9298244509318241820880),(1386,73448995856160252103032966),(1387,8523206506205483950226),(1388,1085495067773632685),(1390,1116992773346967574),(1391,1040449725517127830),(1392,12765709902292852490266),(1393,7674777888649368625296),(1394,38689205310399632243949594),(1395,32039965665507386935296006),(1396,1540294300586926150),(1397,27808651527887142609174550),(1398,4722776351121827168275),(1399,61057026490673648194666635),(1400,1085494518957400233),(1401,12987052816778052313120),(1402,1035925232752582790),(1403,856689267197407851383156326406),(1404,8634112156672665083962),(1405,8486488679886492393677),(1406,55616491349509745386070151),(1407,68008497545424204245057670),(1408,8929174493463661822102),(1409,114363102478471),(1410,37783396483986388672962622),(1411,1085491219147202705),(1412,123709823778849),(1413,1067469673812541582),(1414,8486466158589753508040),(1415,114852675792886373519155245),(1416,9187564043226314358990),(1417,981868287690989591),(1418,886401642377635721902182555727),(1419,100617193595030),(1420,116010826260627),(1422,1121523315976364201),(1423,13208386729564038815782),(1424,8560329705974331457736),(1425,1040455772629491847),(1426,856711332602670283501880361034),(1427,544759510679549843063935483937),(1428,981884784526180375),(1429,66497856833785376934101137),(1430,1558296054712582203),(1431,614085967264501865862003212471),(1432,74961702814824861019668632),(1433,891425031574052344718489616454),(1434,1121528814205984976),(1435,10551893428619433951249),(1436,76473708761179823500034248),(1437,70730683825120790760251596),(1438,8634058125577939419334),(1439,9298244509316563935374),(1440,123623216985053249566523402),(1441,623994626214584597785366323367),(1442,1085497268072366249),(1443,1040455770481967273),(1444,1013430326641533073),(1445,123708816728209),(1446,127558852591655),(1447,981886983751221391),(1448,851277648030400656),(1449,12175256455500821782571),(1450,1040449725516660871),(1451,130304208887976),(1452,1053962173398212751),(1453,113259563843727),(1454,4243165518152532705305),(1455,104584701487576381735493665),(1456,9150521906047507890285),(1457,9298212975317508284491),(1458,13577920662914648899632),(1459,32644945174223510810738702),(1460,792729753094414482),(1461,67706708632200790344679456),(1462,1634856696474238998),(1463,623997044324487282064853745838),(1464,111225787599529900205940815),(1465,75264524642109967228846280),(1466,1558314196654506013),(1467,3039579),(1468,544757697290793403921059741836),(1469,64986551913254707258335368),(1470,118211594018951),(1471,2891838),(1472,179771359182854),(1473,139103053611165),(1474,114852565094406983399596124),(1475,1085494518957547718),(1476,1842015679511912458),(1477,132506990485703),(1478,132506990485680),(1479,34458149440711615975153682),(1480,1504253408134668358),(1481,75264635128894884081246356),(1482,968389381894381703),(1483,64987511238522682488291475),(1484,1040449725516931207),(1485,1630361895557636173),(1486,4462669911486872336897757622165643),(1487,127008761258150),(1488,1139543211507310793),(1489,118207768879242),(1490,63475173277808086433841299),(1491,1085491220020101280),(1492,1085481871217631337),(1493,8523229028602338467990),(1494,1085491220020125856),(1495,9298244509318174744777),(1496,1540287703248683087),(1497,581901641567992283501677453446),(1498,121510733349021),(1499,8560329705972183711912),(1500,8929061901822569136274),(1501,136351656902713),(1502,9187564032779745624237),(1503,16711868620),(1504,1121523315976560841),(1505,1288077325875019790),(1506,1044962122311319758),(1507,16711778457),(1508,1121528814138884321),(1509,1139547610493149365),(1510,4722888963654916128830),(1511,842273746773524627),(1512,1612416766616059942),(1513,515043206896254627164032450700),(1514,139100905865373),(1516,8892393620597372199057),(1517,1135039612953878729),(1518,8634058125027579355278),(1519,53199119357155448965939336),(1520,76171514199765411257778348),(1521,1044962122311327951),(1522,1035945575999725770),(1523,1085491219147350155),(1524,114363102224523),(1525,932325396946477190),(1526,921139219441970303187357958226),(1527,106390785351392678063595552),(1528,517946396431958042),(1529,614091105900292572028834799814),(1530,4746653365566915461945483857084550),(1531,132506722214088),(1532,114363102478351),(1533,1080961228623446157),(1534,9298244509318241714379),(1535,9187564043225576104141),(1536,1058460275534569670),(1537,76171514199766512648708300),(1538,76171514199766513923522731),(1539,136354475983053),(1540,10551947485560669921312),(1541,1117020815726657748),(1542,7626502961104250170341420549374024),(1543,12987016787981905813536),(1544,9298244509316631068777),(1545,7261726632732959085979889155498082),(1546,544759813907237043329574289551),(1547,13355924648406880313355),(1548,1040455772629557383),(1549,72845455409661261185933454),(1550,133055538421906),(1551,1040449725315375251),(1552,131955220553809),(1553,1117024664487215302),(1554,1121528812594897041),(1555,100067437764751),(1556,1008903635055517729),(1557,1121530463137489065),(1558,123323420685049545634734112),(1559,12322934001327489499150),(1560,3948017612972844769342),(1561,8486484144393913065499),(1562,1139547610023592096),(1563,98967926202513),(1564,123709487816849),(1565,1121528813870399686),(1566,136904298864847),(1567,205060126621702),(1568,76473745654671269990891708),(1569,9298280542513306992820),(1570,76473745654662473092538556),(1571,74962367014719950362837190),(1572,1558296054712647739),(1573,579421832554398342737652990090),(1574,114852675792881974466011165),(1575,968387729405624455),(1576,1085496168627806416),(1577,224854087524358),(1578,9335174030110903509197),(1579,1058459725644292241),(1580,15033630753),(1581,1040428282691068039),(1582,1085463729074946190),(1583,932356186829086859),(1584,119861130453138),(1585,8486322025257252274310),(1586,896312544523829383),(1587,75264524642109966758838415),(1588,1044962122311000233),(1589,1013430876330262673),(1590,123705595469969),(1591,8117409665079062012051),(1592,8117414157133615882380),(1593,8597218666330316988586),(1594,1040428282691272873),(1595,1085497266528559277),(1596,544755278406032920444406988938),(1597,10551947471814962421774),(1598,1040448076048335047),(1599,7933036814230610911367),(1600,1080992018774810792),(1601,127008761233447),(1602,3473470),(1603,1103514961828012178),(1605,9298244509318241452204),(1606,10470228001),(1607,13577366650333239771216),(1608,96218677100583),(1609,119859250954267),(1610,98416425255046),(1611,4722848401019082498074),(1612,842269349062525062),(1613,8634058070595042140222),(1614,8523382168583599734931),(1615,1040432681274695830),(1616,8523413684433464967302),(1618,8892339564757392293904),(1619,1040455773166624934),(1620,69823804979453883109982342),(1621,968382784086392978),(1622,31131758528153741401669642),(1623,708156714351824009266135826446),(1624,72543814313632103021019278),(1625,4722645732437975711782),(1626,11437499272096421175334),(1627,118211661652110),(1628,936862535705018507),(1629,599232499111764944048062873743),(1630,127008760782983),(1632,1121528813870399654),(1633,1121523864255922360),(1634,1121523313090437255),(1635,111230030490288337657126959),(1636,896306371543924372040243961903),(1637,1139547610023583904),(1638,1053963823470960778),(1639,1049465171377447046),(1640,126458200121478),(1641,1121528814205796553),(1642,113259361722383),(1643,12322888959833724805134),(1644,111225898279992691517685777),(1645,846782120068754461097887612934),(1646,8855419053355559501905),(1647,188022327492663),(1648,15033565217),(1649,436899195593687069),(1650,23575750664013640577925126),(1651,133605495595214),(1652,13824811023),(1653,164378196393990),(1654,17531121683048928624328710),(1655,12483739711),(1656,56826413423925238221193362),(1657,8966153565948462940307),(1659,109412398870107956041179215),(1660,2072634),(1662,113811198722191),(1663,1085488470703603745),(1664,119853948723275),(1665,74962293182675219765354664),(1666,1990714),(1667,100616522227758),(1668,8966158051953823932563),(1670,8523413693231168536710),(1671,8634112154473641828406),(1672,1925234),(1673,91277847448039477437923375),(1674,101716571013289),(1675,127008760971335),(1676,995415378779332754),(1678,10552596058334715895840),(1681,1121498024323154088),(1682,136355080093864),(1683,10551893428619433918481),(1684,2072682),(1685,8265123232005697019962),(1686,432),(1688,53332488618016),(1689,103916399558813),(1690,968374537145409671),(1692,56826413423925238221193367),(1693,4612231007314721243198),(1695,1040455770549117063),(1697,127558852501670),(1699,132503232192687),(1701,15033663521),(1702,1053944579802652841),(1703,13577348635934797389872),(1704,1085463728604979342),(1706,1121528814205984944),(1707,9335174027362191507637),(1708,12765628834750780792858),(1709,132505379938449),(1711,16108036281),(1712,13355929156955920621615),(1714,1121523315976298665),(1716,1058466322915647630),(1717,1013423729169260689),(1718,1117024664621293736),(1720,9187564043223428407462),(1722,7932924208295196278922),(1723,96768768655499),(1725,15101141145),(1726,1085491219280551951),(1731,8855364996965891448886),(1732,927841582420713487),(1733,1540294300586926102),(1737,128106460790951),(1740,130305752514731),(1741,623996742093032377854448730280),(1743,2072666),(1745,103916131229846),(1746,8523413690482456576143),(1748,13356577678601401155626),(1750,4746653365566915461945481910894726),(1752,515045625596326953934933082138),(1755,9150666051479267508390),(1756,1040432130981437511),(1757,2103172047373022330904),(1758,72846267097939996992471174),(1759,1396163716999208998),(1763,1121523862846480534),(1764,1053967119656853683),(1765,8671005660219421368459),(1766,9335174025159879524520),(1767,103372086810108647520862230),(1768,12766200861180406939674),(1769,1099002567986659442),(1770,9298122849998177460310),(1771,13355924648408021327914),(1772,1794172),(1773,139103322218711),(1775,62871780364736984255660168),(1776,1094492919233421465),(1779,842273747646120104),(1780,9150404784419448447030),(1781,13872496542763753201720),(1782,1841985993033531402),(1783,1085463728873414798),(1787,6899911046515666509959),(1795,6936818046012461760659),(1796,968375087236817043),(1797,1040432681274720431),(1798,8523238036351483216022),(1799,8080516174183870578843),(1800,11437499272096421175318),(1801,136901614297260),(1802,828762948898177171),(1803,119857236893723),(1805,75264524642109965081100456),(1807,8265123242997524987979),(1810,833266547921584281),(1811,8523382168583667310797),(1812,1085495067438088337),(1813,233104854622267),(1814,12322888959833657655343),(1815,8486322008206566809616),(1818,1008919572671488015),(1819,9298244509318174343337),(1820,138555110105330),(1821,41875225666782005104206695762565955729),(1823,131951059410991),(1824,11585037196439035723823),(1825,109412398870107956040917039),(1826,123709890470041),(1827,8744693534779314937998),(1829,599232500292500697545736077446),(1830,1837537373954220104),(1832,6863017558368784269427),(1834,10847144907794660253719),(1835,74962256293718159898493070),(1837,833266548458487961),(1838,114363102445583),(1839,1040445877024596103),(1840,8633859946850014077069),(1841,1914089222441812010),(1842,106390084321065885076029457),(1843,932341891634380939),(1844,8523413693231168536719),(1845,30830781564451929039388678),(1847,827016490425324027076103684110),(1848,1121530463808970936),(1850,63145347830456800377835441619514777626),(1851,136905372737745),(1852,8486515704233438339277),(1853,792729753094307879),(1854,213858702778378),(1856,921139219441970303187357696050),(1857,162181455118376),(1858,1121528813467697312),(1859,8117526762517664342156),(1860,123709823328401),(1861,4722884429816101527578),(1862,38689205305889983759122461),(1863,891425031574052344718489354278),(1866,2176950012070290743302),(1867,9335174032310597722319),(1869,222654258888719),(1871,1085491220019675281),(1872,1085491220019650705),(1873,1121523314097250473),(1875,9187564045425673101465),(1876,1040432681274704047),(1877,623997044361407791257462661287),(1878,1040455773166362759),(1881,16980459747),(1882,76473745650164369345388712),(1883,936862535235256395),(1884,38689869460746876731506730),(1885,1010267275345448851108805279782),(1886,103916131229862),(1887,10551947481162623344672),(1888,1121520016166199441),(1889,8929061902373466005673),(1891,1135026959374860320),(1892,9298276025712023183453),(1893,71333523232276441975726225),(1894,1085494517682217105),(1895,932356183070220359),(1897,55616380669045303061651592),(1899,1121528813870096557),(1902,73751411801025943633666201),(1903,8855473083357954695207),(1907,1121528812259319953),(1909,842269349196734606),(1911,990912328840593562),(1912,824254950418817166),(1913,70126220951324129169359015),(1914,1540340481685938263),(1918,8929264565456276480169),(1920,981902378725490711),(1922,4722776344522744111118),(1923,1085468127255675049),(1924,193521630584849),(1926,76169041687463664078471200),(1927,4888640139939974774716667598012592),(1929,126458200178759),(1930,8634098644228005576842),(1931,1085491220019675289),(1933,1085468127255666827),(1936,111829881506892948957519927),(1937,7674566190327541407759),(1938,569508639874179046496250413171),(1939,9298244509318241558704),(1940,9298212975316300472413),(1941,100949475365900790123339790),(1942,66496823744058005491163275),(1944,1558304301049856011),(1945,98967926169768),(1946,108203104088588605979025455),(1950,5111763977949434501379228699934825),(1951,8929075414271926919334),(1952,1990762),(1954,1504246261309030447),(1957,66800715464475091397607563),(1958,1135026965348057115),(1959,106390194929469433955590176),(1960,1117015866649149592),(1962,118209782145162),(1963,8117553796212875042955),(1964,9150666051479267893455),(1965,74961665925842512922214550),(1967,8855378505021028368525),(1968,596757829619378413292138127536),(1970,3874072990348069928984),(1972,986402131471908998),(1975,842273747645841542),(1976,74962256293718160435437736),(1977,15052930516600733884422),(1978,584378731421040985658298343599),(1979,8929061901823307538601),(1980,1414199006430904349),(1981,117657945956491),(1982,28110587807869520008265734),(1983,8633913992243559088167),(1984,968376736571383955),(1986,1121528813870252205),(1988,100949475365906288218857486),(1990,544988887400448062),(1991,7711459685072970612876),(1994,8154253602084701175944),(1999,1950106471165780006),(2001,4722848400468722704410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c08f872910e1 0x25c00582e313c6 0xb444b819b0132 0x9066dc84f28473) (w 0x23245ce85591109 0x1afc3648ce711ae 0xd0c4388f7b0366 0x1b2c0ec8ebd0606)) (q (w 0x2d6c04e8d77055a 0x7c4628855005a 0x351c34082a08367 0x8840d989e305f2) (w 0x215411c80ef119e 0x6ce44b81f90336 0x76416c8a8513c5 0x27478d8d77055a))) (q (q (w 0x66c0d98a0b0046 0x215411c889703f2 0x3aa416c8d468367 0x225c0d982219c16) (w 0x281469f41b38336 0x7e46bb800b0932 0x3362125c19b112e 0xb403985df0b46)) (q (w 0xcf2150c85511a2 0xa6c1508a0b075a 0x234444b802d00e6 0x215411c88c50366) (w 0x215411c8b5b0496 0x8e634087768367 0x1ddc10d86811c15 0x2834131819b057a)))) (q (q (q (w 0x225c0fc81b3052e 0x14549812e8497 0x69a150c05b0012 0x6f42d487db0e6e) (w 0x6f6016807308e2 0xcf667389611759 0x16c43648d010c29 0x6f4465833d1a1a)) (q (w 0x15c02682a1118a 0x233c0168073000a 0xc0c75e822710aa 0x8841a1887101de) (w 0x76416c89e3020e 0x2834131824b0562 0x66c0fc81b3052e 0x1b2c52b41bd912e))) (q (q (w 0x7e40d981bd0443 0x6ce0cd80ef112e 0x8820dec07d1189 0x86c712422180f2) (w 0x382c11c8ad48497 0xa5c131812f0496 0x66c1108009000a 0x6cc03c8a0d03f2)) (q (w 0x2b52097c0ef112e 0x28340cd89e3162e 0x4bc44b81f9052e 0x66c0778221000a) (w 0x225c0fc81b300f2 0x282c1e481bc825f 0x7e403c8297043e 0x35d415081bc843f))))) (q (q (q (q (w 0x76416c8de113c6 0xa5c131812f043e 0x21540d98079141a 0x4be0cd889703f2) (w 0x23145938b6d1bad 0x1b245498ce71192 0x22bc506822700b6 0x4a47aa86cb011a)) (q (w 0x41c75e80ef119e 0x16c4181824b13c6 0x382c1a281f90826 0xabc0ec819b05b2) (w 0x4bc44b82b30556 0x254c3dc82408367 0x23540d988c71292 0x382c0838333068a))) (q (q (w 0xabc0ec82d913c6 0x225c01680730556 0xb5a0d9c12f0336 0x61464641bd8d96) (w 0x200439b81a70356 0x234446b86250c22 0x9941338d550d7e 0x6f41a28e1316ae)) (q (w 0x89c75488cf005a 0x41c0778d0900f2 0x16c44f180dd023e 0x2c1718d751a1a) (w 0x2541498d770336 0x6cc62d81f9052e 0x3532097c897025e 0x6cc754812f0d96)))) (q (q (q (w 0x3be44b80ef0336 0x19f2097c1610351 0x1c0c3c782c70956 0x18dc4048803100a) (w 0x4c12f820f0ca6 0xa1c65983db0082 0x1fac37a875d163e 0x10944228a471092)) (q (w 0x25aa0d9c5b30c2a 0x16c461141bd805a 0x88636488d2843f 0x314211cc6890ecd) (w 0x16cc67b424187ca 0x97e32e8d588497 0x14da132c2b31c51 0x27aa133c44b0b3e))) (q (q (w 0xe5a149c5450a8e 0xb2428d42a18462 0x1d744b782cb0582 0xb0637a88490542) (w 0xb1e428807d1139 0xb2643c81111b9d 0x229c44c82310c05 0x29d444b888110a2)) (q (w 0xb666ed8bac85af 0xcf66bd85731e2d 0x33521cbc10d10e1 0x1172225c07908be) (w 0xf941e344998916 0xd921e3c605074e 0x3bcc2ea44ab9482 0xdec16283668a37)))))) (q (q (q (q (q (w 0x4be044812e86cf 0x22fa03ec07d1e55 0x23f21bdc31d0ee6 0x156603989190f46) (w 0x183c56186d91799 0xff4016884912de 0x11cc5b0457380e6 0x23f42ac84c108c6)) (q (w 0x234a2acc0731232 0x204c63745a399e6 0x5a41c380f7030a 0x180e0d581af03ae) (w 0x235c467823911a1 0x52c71c830c8c0b 0x3a2453c88ce8c2b 0x22141c088d10d8e))) (q (q (w 0x205c46b8951106e 0xb46a58c8d035e 0x1ae47a0461d80e6 0x18744ee88c90aa2) (w 0x235c1c081ab005a 0x352c64681af102e 0x19ca30ec073110a 0x25443be8ac1106e)) (q (w 0x2774464855100e6 0xe040a981ab005a 0x32340d7881711ae 0x1812310c8851a96) (w 0x232428e88d50d9a 0x20dc4df89f512ae 0x234c3108951108a 0x205c46b8381005a)))) (q (q (q (w 0x22146a58c8d035e 0x341430ec61d00e6 0x1cc04488748c43 0x187630e88ae8c6f) (w 0x2f322dfc0730b7d 0x196e03984ad0d12 0x19760af83ff0a71 0x2342224c15b0891)) (q (w 0x2b1c226467392fa 0x1afe0468aee8d73 0x1b1e20a8bb51ead 0x276c165827f09b5) (w 0x2eda1cec073073a 0xba226dc6c10b82 0x1a7446942e98ce2 0x16ee2dd88d28d3b))) (q (q (w 0x1a9a352c6710d49 0x19c42e046a78ce2 0x1a0e34188d28b83 0x234a340c68111a5) (w 0x19c4173467f8cfe 0x133e33884ce85cf 0x16922d4c0730b51 0x1cc35945a580e6)) (q (w 0x1ad603986b48d67 0x1ac2357c0730d5d 0x12fc46946b180e6 0x132633884c8897f) (w 0x1342266c6710999 0x131c46944d18ce2 0x19660398658898f 0x1b8232ac0730ca9))))) (q (q (q (q (w 0x1cc37346c980e6 0x195e03986568d97 0x169a370c0730dc5 0x1cc2d045a780e6) (w 0x1b4e33886d28b43 0x234a34dc69b11a5 0x19c42b742e385c6 0x1b8e03989d68adf)) (q (w 0x209a373c07315c9 0x1cc4ab46f180e6 0x1ca6039884a8deb 0x2ee23b3cc4711a5) (w 0x1cc606478f8ce2 0x1e763388cba8f23 0x259a3d1c0730f45 0x24f446947bb80e6))) (q (q (w 0x1636039858c8fd3 0x1df2400c07314a1 0x1cc408477d80e6 0x20160398e749007) (w 0x3a32408c6711d55 0x1cc75c481380e6 0x1b9603986e4903b 0x3a2a3dac0730f69)) (q (w 0x19c448e482780e6 0x21263388f3e908b 0x3bf2425c0731899 0x19c476148758ce2) (w 0x238e3388a3e9117 0x28d2193c073064d 0x1cc4a648fd8ce2 0x1f5633887d49233)))) (q (q (q (w 0x1de248ec6711601 0x19c472547798ce2 0x252603989bc927b 0x234a4a6c6711301) (w 0x1cc3ac43998732 0x253e0398ac08eb3 0xb424a8c67114a9 0x1cc7a742d18ce2)) (q (w 0x255e3388f7692a7 0x321a082c6710209 0x1cc01f49598ce2 0x259e0398a06807f) (w 0x3c122a6c0730a99 0x1cc260496b80e6 0xd4603983508983 0x234a170c2e111a5))) (q (q (w 0x19c443241b7836e 0x25f63388c4290cb 0x30722cec6710b39 0x1cc33d49818ce2) (w 0x26460398b0e8cf7 0x234a190c32111a5 0x1cc396485990b2 0x50603981408e5b)) (q (w 0x252a488c0731221 0x19c4495494b80e6 0x26f60398fa29257 0x30b24e0c0731405) (w 0x11e446949d780e6 0x26d64da88d288f3 0x325a262c4c511a5 0x19c423649db80e6))))))) (q (q (q (q (q (q (w 0x27760398aa888db 0x20fa4aec07312b9 0x19c421f483f8ce2 0x1ff633887fc887f) (w 0xbc24ffc67113fd 0x2bb2178c0730ce2 0x19c40cd4a0380e6 0x6ce03981b28337)) (q (w 0xb02150c0730541 0x19c4164407380e6 0xb2633886148583 0x136a30ac62111a5) (w 0x24a405544db8ce2 0x18860e08a1e8157 0xcfe466833f1191 0x97e016855104bd))) (q (q (w 0x15441c0880506d1 0x7e44ff436982ae 0x32142d98e628ce3 0x18442d988cc900b) (w 0x188c0168c8512de 0x234e30c88cf044e 0x192c2a083a90999 0x9a430c86c31592)) (q (w 0x1e3a494c0570012 0x17040fc819909f6 0x1864134824f0012 0x27fe30c88ce8f1f) (w 0x19c60fc8d750ce1 0x3012502c0f70319 0x1752503ccc10512 0x293c46a4a0b9686)))) (q (q (q (w 0x26841ab889b0596 0x281c46b8cef115e 0x24a42a0878f0946 0x10643698ac90c8e) (w 0x93c02b88d30b82 0x231220cc61904d2 0xe6c464878f8982 0x27fc1138623115e)) (q (w 0x6321cdc4190d86 0x2f4c66a441981fe 0x286648587ca9253 0x287e083890b1355) (w 0x28665178a191c3d 0x286428583550201 0x156443341018d4a 0x24a45dd873311ce))) (q (q (w 0x4040c680fb17a6 0x25bc30986d10d8a 0xb45ab8897190a 0x34342ef85f50cbe) (w 0x2dbc0ff8ca10baa 0x234c2e082270c46 0x15c004800513fe 0xdc41b78053009a)) (q (w 0x10e41d48ac9048e 0xe6c36286470c96 0x2802080c2690c32 0xa6c32f8d4303b6) (w 0xb40e488970186 0x91c029804d044e 0x2b2421c83f1174e 0x234c2e0810115e2))))) (q (q (q (q (w 0x192c1d480050c8e 0x1864134839b0d8a 0x14740a282c88393 0xdc41b78ba70392) (w 0x2d5c32583a91592 0x234c2e0810115e2 0x18641cd86c50c8e 0x287c706414584d2)) (q (w 0xdbc02680570686 0x2bc45ab8ac9048e 0x191c46985c10202 0x9a430c839b0d8a) (w 0x244423641c9828a 0x30c016890b112e 0x2bc401c8b210cbe 0x287c7ad41ff8b82))) (q (q (w 0x371a0ffc6d103fe 0xfc62f88c3b150a 0x15c0a281c903fd 0x2b241b78053009a) (w 0x1b441d484cf0872 0x2bc45ab83f10012 0x191c32583a50202 0xe6c12382690d8a)) (q (w 0x18642e088d3000a 0xa1c2e8844a828b 0xa6c3ae8c8b0186 0xb40ed8a01117e) (w 0xe419486c5112e 0x5140c680fb0606 0x10e40808af116ae 0x2b243258647074a)))) (q (q (q (w 0x1b141b78371048e 0x15c02680530736 0x17041348227000a 0x2352080c8d30c32) (w 0x25420a2cbbb0d6a 0x225437d86f71126 0x19843e28a2f1c3e 0x7241648ba68393)) (q (w 0x25bc309814501ea 0x188c4d08c851272 0xea436889ff044e 0x177c1b88671140e) (w 0x197c69f800b140a 0x94450585f516ae 0x110432388d30b82 0xdbc3628ac90c96))) (q (q (w 0x1864080825306ea 0x3ba080c02d04d2 0x884464414584f2 0x233a080c1010393) (w 0x89c311802d0f1e 0xc82080c1010c32 0xb2617081ff8b7a 0x23e44c687451909)) (q (w 0x223a1cdc3ad005a 0x25ac44843f198f6 0x1fac1f885c90b66 0xfc645f8c850e6e) (w 0x17f45ab8a050c06 0xeb42208ac9005a 0xdd4005809500f2 0xf54275839b06de)))))) (q (q (q (q (q (w 0x322c2ef83a51606 0x814128845d0516 0x12045f482530da2 0x192c1d484331522) (w 0x112e30c810104d2 0x6340798bbb0e65 0x112c46a8cff07e2 0xf542758d750736)) (q (w 0x11041d28ac9005a 0x1e41d48a91075a 0x2c0c005828f012a 0xdbc10286d106ea) (w 0x322c2ef825306e2 0x944219845d0516 0x404325848117d2 0x32ba1cdc2690c32))) (q (q (w 0x69c444810713c6 0x154436443f198f6 0x2ba444488f31baa 0x1cbc39889e713aa) (w 0x3c021f8c20507e2 0x13ca225c10713c6 0x112c0d3873113aa 0x281430183f1131a)) (q (w 0x281c71b88d516ae 0x17041cd85c30f1a 0x1b44102836f06e2 0x254145800b06ea) (w 0x94c12883ad00f2 0x2fa4548845d1606 0xea424084330882 0x18643118ac90c96)))) (q (q (q (w 0x946080802d04d2 0x152c2d289e515d1 0x213c46488851196 0x2a4c56b88c70832) (w 0x1ba437586c31266 0x2f9c02680570012 0x11841d6848f1616 0x1e246bb8d9900a6)) (q (w 0x93c129810117d2 0x186413482510d8a 0x22443dd888e8737 0x22ec3dd88b887e3) (w 0x76c1cd88e28897 0x11843c483ad1aee 0x93c6cc805317d2 0x944362893304a6))) (q (q (w 0x93e08082690c32 0x192432384390f4d 0x18641348101049e 0x390417b867a8203) (w 0x93e45f871b058a 0x946638817d0315 0x3ad2129c5e1163d 0x2a8c376426983aa)) (q (w 0x22e479a88988737 0xb2c2ce446d9176 0x3cd444d45599136 0x22dc69587ca8beb) (w 0x23342fa88ce8c07 0x186616589bc8beb 0x2bda0d4c0870351 0x19843e289b10b16))))) (q (q (q (q (w 0x15de2bb8c068b17 0x3d42324c6230dc1 0x269c370465f874a 0x302338c6890f06) (w 0x9ac1ca46c9828e 0xc0618083528dd7 0x1efa1a9c06d1349 0x391428a46fb82a2)) (q (w 0x10cc22d47458386 0x38a43cf8d930c96 0x116e04a8297091e 0x15ae45b8d2b0ad5) (w 0x2f62325c4631f19 0xad4335449b8936 0xeac377884f092a 0x1e2632181d70d4e))) (q (q (w 0xfbc1f48c510dd9 0x15bc32186ef0726 0xfbc62846ef83ae 0x2a8c27185770756) (w 0x199c2ef873287df 0x23541f786ed04d6 0xb432181d70ade 0x352a1f7c9330d82)) (q (w 0x15de0d582d90726 0x1cce1f781ab05b1 0x213c377c6c10ddd 0x1bb23c6c933056a) (w 0x352a3c7c1d70ade 0x2e343c4878f0afa 0x1e2632189330f1a 0xfbe1f785770e66)))) (q (q (q (w 0x15de0d582d90f11 0x1dd41fe85b70bd5 0x233c11388e50e82 0x1b0413b88c50e16) (w 0x1e7c08d8339066a 0x2354464806b056a 0x190c12a8d4b19c2 0x1b0c2bb88c7005a)) (q (w 0x6ac53e833d07de 0x1c7c325427787de 0xcf446a88cb18ee 0xe4c0d586c30c86) (w 0x9dc1f78a7d005a 0x3a144f98c3484ef 0x17ec24d43ef8356 0x352c670864301b2))) (q (q (w 0x36613b83ef04ee 0x1bb434f84971881 0x9de1c986430af6 0x22dc4818d131201) (w 0x136c45f89870eba 0x118c14d82ad112e 0xc3c35b8c4115b2 0x1a7c01680d903a6)) (q (w 0x190c49986c50dda 0x35541568e1a87df 0x1b041f7449b83a6 0xb021f7c2770726) (w 0x231c4d087cb13aa 0x150c2bf8bbf178e 0x24cc016827707de 0x9de37780d90d86)))))))) (q (q (q (q (q (q (q (w 0x19ea160cb8b170d 0x1ec3f743ef895a 0x24ca26dc855119a 0xb434c427784ee) (w 0x15fe70b86188aef 0x17ee016811b0f7d 0x142c463464b9c2e 0x364361864b0d33)) (q (w 0x192e36288af04ee 0xab43358463130d 0x232c467857f112e 0x1b0c32188af0c96) (w 0x1b14016827701b2 0x1862325c6c11266 0x232444288af02ae 0x232234fc2ad112e))) (q (q (w 0x76c2ee83ad07be 0x32d42d6856a8ddf 0xc3c5dd85c10dde 0x118c01688bf0ee6) (w 0x231424581ce8b5b 0x1a7c4e2866b0b5a 0x9dc06c86c30c86 0x192c36089330d8a)) (q (w 0xcea0e7c6c1119e 0x2354442887102ae 0x24cc01682cb1192 0x231a0abc6c304ee) (w 0x15ac377880105b2 0x19ac33384630bbe 0x190c458869f138a 0x233c0e785c1005a)))) (q (q (q (w 0x36413b89330d82 0x55c43788c10d86 0x34ac5b542d98d8a 0x55c46082d90ec2) (w 0xb413b80d90d86 0x232a0abc1cf0d8a 0x2324442833d1026 0x73c13b80d90d86)) (q (w 0x225a06cccf902ae 0x399a0abc2ad0afe 0x118c06c41cf847e 0x190c67c81570cd6) (w 0x233c49982770d86 0x1adc1cd40d98d82 0x19ac18780d91502 0x3cd20abc6430cce))) (q (q (w 0x18644d08c33105e 0x199c2ef8157112e 0x126c01682770d86 0x1b0449985c101b2) (w 0x55e694830f0c86 0x8c461981e51401 0xa6c15688970c32 0xb413b86c302ae)) (q (w 0x24cc2e080d90936 0x34a418786430d82 0x1fb206cc6c5115e 0x16820abc1d3047a) (w 0x395418b427788ea 0x120433542d98632 0x334c69243198c82 0x2e0c6ad82c10cca))))) (q (q (q (q (w 0x24cc2e086e903aa 0x33846a5857d0d82 0xad403580c88677 0xadc2ff866c867b) (w 0xdc19d833d03b2 0x338462c8b831ab6 0xcee6a5857d0356 0x6121cdc39d06a1)) (q (w 0xa8c142449b82a2 0x65473e870b03ba 0x171c2ed88cc8ad7 0x1e942ef80ab0522) (w 0x22fc33085bf0eba 0x225c3278e3f005a 0x183a055c85508e6 0x2294687880516a6))) (q (q (w 0x1dba2bfc8a7005a 0x18e2253c4a709b2 0x12b41df43dd87ba 0xa421dfc2930e86) (w 0x13742644291875a 0x171e01689048b5b 0x13222ffcf0d1145 0x3b2448444df89be)) (q (w 0x192e3ab86608c73 0x20e2333c3a90d49 0x235c46488850aa2 0x181630288d48d3f) (w 0x18ce2da878b0c65 0x115a374ca8b11ad 0x1b7433d46ef8aa2 0xb2c25688270342)))) (q (q (q (w 0x1c7e31288048dbb 0x1de2399c12b107d 0x2fac67047418256 0x81436884d08e87) (w 0x1e26016849e8eaf 0x21c2345c1610d15 0x1a2c568478b944e 0x232a345c8c9115e)) (q (w 0x324c3df478d833e 0x13e4074829c8f1f 0x1e9e2b485148f3f 0x1fc3d3874308c1) (w 0x1fb60d58005082a 0x1660278059030d 0x1a2a3f6c7ed18c1 0x1fb4251810707ea))) (q (q (w 0x13e43cf87571ef6 0x1edc547468b81d2 0x1ede0168c5f112e 0x70402f86fb030d) (w 0x1a2c3c787b7005a 0x346426584e10eae 0x3dec3f68107005a 0x1a2e07484f90f3e)) (q (w 0xb424f807908c1 0x10547bd87ed020e 0x13e4074879f0d16 0x192e016864a8d17) (w 0x41c46383ad0946 0x3cb227ec68b09fa 0x14f4230468b8382 0x3a409a801f004e)))))) (q (q (q (q (q (w 0x261c465453d89fa 0x1ba637488ae8df7 0x142308d110835 0x13f409a801f004e) (w 0x14f426583a909a2 0x186c2d3401f81d2 0xfd4230402790ba 0x6ac02c8d4a81d3)) (q (w 0x134603c8a36826b 0x88200fc4f9003d 0x132e26584f9899a 0x234445787d711ad) (w 0x13f644288cb119e 0x399229ecc63112d 0x186e23d8a8d150e 0x1d5e27d850512d9))) (q (q (w 0x1e3e68885bd1ba5 0x62a3cfc4cf0731 0xa923dbc0671e96 0x1e7a3ebcedf04f6) (w 0x6122b8c3a90ae2 0xaac76547ed81f6 0x1ae635c844e9003 0x75c1a28df700c1)) (q (w 0x20e627b8cd09027 0xe861d08b7f0b09 0x27243358433127d 0x16165ff8bbe8867) (w 0x21765da816b0311 0x321223fc47f1555 0x22264d98867805a 0x25b2447caa31391)))) (q (q (q (w 0x762449c3c90a02 0xf42409c81310d2 0x57c0d243d189ee 0x4246f648698106) (w 0x127c0ad8b88912b 0x257443488950346 0x1cdc465887118b2 0x17aa24fc02d117e)) (q (w 0x22c6304802d0efe 0x1efa45fcd5b0cd5 0x231a460c879021a 0x9ac15e48d39256) (w 0x24167be84f091e7 0xeb41e487df118d 0x24a60948c9c9213 0x232c46485490dcd))) (q (q (w 0x24ae08389a28dcf 0x118c75b495d918e 0xbdc1f7498d8a6e 0x179c35743ef85de) (w 0x206e016881a8bcf 0xa4a4d2c02d130d 0x11a443489a79cfa 0x19844c387cb0e32)) (q (w 0x38547284661805a 0x23c55584a0930f 0x2b12250c46108b2 0x14447ac49c5805a) (w 0x22264448f4493cb 0x20b24a3c9470b49 0xb423549f380da 0x118c14d80c888d7))))) (q (q (q (q (w 0x28662958bb093ff 0x6823e5c02d0f95 0xd4c06241a1805a 0x31e21a9c48d016a) (w 0xb43df40f981f2 0x47c17189e88f7f 0xa160168284943f 0xa02141c02d0505)) (q (w 0xb41434281805a 0x68e01681a2850f 0x6920d3c02d034d 0xb418d41a5805a) (w 0xc5e01683168637 0x2ad218ec02d0639 0xb455e4a27805a 0x1f7601687dc946b))) (q (q (w 0x1bc2371c02d0dc5 0xb442046f1805a 0x268601689a09083 0x2d0251fc02d1861) (w 0xb459b4a4b805a 0x1ca6016872894a3 0x25c23d1c02d0f45 0xb43dd4971805a)) (q (w 0x1dbe016876e8f77 0x200a2c6c02d0b19 0xb45394803805a 0x2076016881c94ab) (w 0x2112500c02d1401 0xb437e4845805a 0x18c601686308dfb 0x1c0252dc02d1609)))) (q (q (q (w 0xb437c4701805a 0x29ce0168ec68df3 0x349a4a7c02d129d 0xb47c64a75805a) (w 0x256e016895a94f3 0x239237bc02d0ded 0xb42a648e5805a 0x25ae016896a8a9b)) (q (w 0x13022f5c02d0bd5 0xb433d44c1805a 0x1cb6016872c8cf7 0x252a488c02d1221) (w 0xb464d494b805a 0x2a060168aea94fb 0x13b24e0c02d1381 0xb44ee44ed805a))) (q (q (w 0xcde016833693bb 0x16fa543c02d1a75 0xb417845bf805a 0x280e0168a0285e3) (w 0x1ca097c02d025d 0xb451d4073805a 0x6ce01681b29477 0xf7a31bc02d0c6d)) (q (w 0xb432d43df805a 0x112601684488cb7 0x1a7a11cc02d0471 0xb41f8469f805a) (w 0x1bee01686fa87e3 0x1dd238fc02d0e3d 0xb43014775805a 0x202e016880a8c07))))))) (q (q (q (q (q (q (w 0x6a22a7c02d0a9d 0xb42c541a9805a 0x201601688048b17 0x112a526c02d1499) (w 0xb41bd444b805a 0x93e016824e86f7 0x18122b5c02d0ad5 0xb416c4605805a)) (q (w 0x1b7601686dc85b3 0x21a2253c02d094d 0xb44604869805a 0x234e01688d29183) (w 0xfba2ffc02d0bfd 0x150c3e5402d805a 0x2a2e0a887be87df 0x338a3cfc79f1a31))) (q (q (w 0x260456f4a8f8362 0x221446c8a7e9553 0xf143b64aab915e 0x35dc331845c956b) (w 0x26a60fc80971352 0x11742318ce10df5 0x2af626984150932 0x177c560c6890d5d)) (q (w 0x76c63385d511aa 0x1e41418a4d0536 0x225c1188221157a 0x206c4148d2d0eba) (w 0x233c46b84151352 0x1b4445782210b82 0x2af63a181a69353 0x1a438c80790ef6)))) (q (q (q (w 0x115412083d49587 0x41c00f85411586 0x105c38280971e4a 0x1054004800509d6) (w 0x1fd40d742418442 0x1e72561cce10feb 0x1c6456181a7020e 0x2403c809700d2)) (q (w 0x2b164d484d30442 0x1bea563c6351a61 0x296425c86c7109e 0x134c24c845d08c6) (w 0x26a412088c713da 0x1b343688ac5082a 0x19340ed88e28483 0x317c5068299075a))) (q (q (w 0x15c1208221082a 0x1b34467464d80a2 0x225c45789db1353 0x19360a886e90c9a) (w 0x2aae03f80791555 0x233c22e846314a9 0x35da562ce3f11ae 0x395c58e823f057a)) (q (w 0xaf2564ca0d03f2 0x13ec6e3495792ae 0x2b460a9883a89f7 0x35dc0ed83f10896) (w 0xeb4113823f12ae 0x29a45fd8e6687e3 0x317c56483f100ba 0x88436685c1082a))))) (q (q (q (q (w 0x225c56288d087e3 0x1ba4120841507e2 0xfc63268aab0d9a 0x118c2468ac71195) (w 0xfc403f841508ba 0x1438243f19556 0x7e441c464d882a 0x24b4363801f123a)) (q (w 0x1054002809718be 0x128248ec3f10442 0x105436383a50786 0xf0c00f88fc8787) (w 0x2af2250c221000a 0x1c647bd81070e8a 0x193403480790f3a 0x88400480050942))) (q (q (w 0x11646b685d28943 0x256a326c3c51782 0x13323cec079011e 0x193436384cd89ba) (w 0x2436685c1129a 0x24742508221082a 0xba2326c24107e2 0x734195818b05f6)) (q (w 0x17045f189e51abe 0x1374366817b003e 0x27241e1808f0092 0x12843268a93111e) (w 0x241f8816f123a 0x1b441208221082a 0x209c44d401f8d86 0x32321e1c8af0483)))) (q (q (q (w 0x6ac6a581af13be 0x1402b8c6287e3 0x7c04b84151526 0x1054551845c8943) (w 0x20e42a0464d812e 0x2a4c62f80050c9a 0x128604b84150942 0xf0a326c11b0c95)) (q (w 0x5d40b781510dd2 0x20e600f82210d86 0x28c465884cb0a81 0x25c265c45d0012) (w 0x23f641c84a1082a 0x24766bb8d931915 0x282c03b84dd0d8d 0x7c62f891d0cc6))) (q (q (w 0x1b3411085c10d86 0x1284382845d14b2 0x20e42698005125a 0x73a03bc097082a) (w 0x17203bc077055a 0x3d7a11fc23f04da 0x25c11f805d14d2 0x24765518eee80bb)) (q (w 0x17e415e895792ea 0x17414485d51cae 0x14382845d047e 0x105411085c10942) (w 0x1dc04b88390d9a 0xfb42b68d4a80bb 0x21b42c1423f8356 0x231c5da80ff0d16)))))) (q (q (q (q (q (w 0x35ac4ba823f09fa 0x117423183ad125a 0x1dc36886c30d9a 0x2b5c0f88c5f003e) (w 0x128438280091aee 0x17414a804d000a 0x13604b84151072 0x128c02ec64d1135)) (q (w 0x13447e87130a82 0x1284463883900ee 0x25c62f892d075a 0x172026c01f082a) (w 0x12e44638461075a 0x7c2b185410946 0x5ec22e405d882a 0x132a02ec41500ba))) (q (q (w 0x17602e84eb082a 0x231c54984db1135 0x38fc00f841500ba 0x296202ec04d112e) (w 0x105402e845d123a 0x10544ab845c80bb 0x13e4363405d80ba 0x143a140778012)) (q (w 0x1e2a07fc05d0012 0x6ac02e808f0f4e 0x17404781af01fe 0x1c4c4e38ab481ff) (w 0x38fc1b1417b809a 0x3284696875d047f 0x7c00284550916 0x23c03c804d112e)))) (q (q (q (w 0x1b342e086d100ba 0x13dc26642958442 0x150411082950eda 0xa5602684150012) (w 0xf943ae8c51047d 0x1b44366853b1a5a 0x23c03c804d112e 0x5ec00f89c70e26)) (q (w 0x24320bdc05d052a 0x15fc20281e50c26 0x9ec00a870f0f36 0x29342e6890c847f) (w 0x1e240d280d1047e 0x20bc034871908da 0xd8c2038a6f1342 0x38ba11fcd2d0eba))) (q (q (w 0x9ee047879d0fae 0x188c2ef841f047d 0x19ac33683ad0756 0x9ec52c8a9113da) (w 0x34b43ae83630536 0x1b3436885c11952 0x1429484450972 0x13444b801f0076)) (q (w 0x88407f805d00f2 0x28a413d423f882a 0x34b43ae83630536 0x1b443668541111e) (w 0x225c00f8415047e 0x8fe02e8079009a 0x2a4214ac4551b79 0x9ec14a8459123a))))) (q (q (q (q (w 0x34b43ae83630536 0x13444b8079003e 0x17411f86cd0da2 0xb5a13dc415000a) (w 0xa5603487191786 0x1dc2708b510319 0x23c0268bb50d8e 0xa5411f805d0092)) (q (w 0x1e45a2866b0536 0x231c36880ff011e 0x328422a83c5047e 0x7c002804d04f6) (w 0x17411086cd0b82 0x21441d088a88093 0x1a438c8bc31146 0x1de0478079112e))) (q (q (w 0x292c3098ab10ded 0x228c4538a711156 0x26c438c8bc3115a 0x188c2038a6f00d2) (w 0x9ec03b8b6f0092 0x1b0c36882210b82 0x13444b803b0d9a 0x5ec07f805d00f2)) (q (w 0x12600f823f118e 0x217a02ec11b0f11 0xcdc4308e2f0f76 0xeb411080690e32) (w 0x134c2308499109e 0x5bc0a8801f082a 0x225c366804900a2 0x189c2024077809a)))) (q (q (q (w 0x1c3c6b085eb0f36 0x229c4548a711132 0x29bc08d81151a1e 0x7c44d40ff880e) (w 0x178c7b987ba82f7 0x22e423681e50e1e 0x233c11fc619117a 0x3c07f817b0226)) (q (w 0x1efc38c882f034a 0x111411080691342 0x225c0a8803b0a52 0x5d43668077009a) (w 0x185207fc01f0092 0x12407f817b82de 0xa5620b804884f7 0x8fc16bc2cd0639))) (q (q (w 0x22e445d808503ca 0x34b43b9839b06a2 0x15aa19bc9a1105e 0x22ec448829f06ce) (w 0x45c0ca823f06c6 0xa5427583370226 0x26843ae871b105e 0x226c468827b1a5a)) (q (w 0x1114366807701fe 0x13444b801f0076 0x1240ba816f02a2 0x6c424688b680ef) (w 0xe7403d888310a6 0x11740ba815106a2 0x46c026889702de 0x1dc54988c71136))))))))) (q (q (q (q (q (q (q (q (w 0x7c0248051082a 0x3fc0bd804881ff 0x22b41c0883a81ff 0x225c53888811132) (w 0x54402686c30bf6 0x231c07f817502de 0x14420a80771526 0x7e366801f0092)) (q (w 0x375c307825b19d9 0x1a0c5cc404987fa 0x128c0dd404d8b7a 0x3fe0fc8d7080ef) (w 0x5ee58f87eb10cd 0x35420d8c9af0b5d 0x215211fc1f9012a 0x1f646688d100fa))) (q (q (w 0x313a12dc0911aa1 0x100460b427b8256 0xcde4d188c6852b 0xd8e1bf84910d95) (w 0x284a1b3caaf119d 0xe0634b8c370722 0xe4e0358393031d 0x15243da439b8afa)) (q (w 0x1e40ed8286873b 0x66444b84610bba 0xf9631284c08743 0x1eea1f6c1951b15) (w 0x4ec034441583b6 0x327c44b413b876a 0x17c41688be0882f 0x107e5d58c9e85a3)))) (q (q (q (w 0x26c44348af3134d 0x26c42d244558e32 0x11dc149446d8a96 0x11342118d308943) (w 0x12e603487a508ca 0xf02260c2b70f81 0x1c321e0c10b112a 0xee422841098212)) (q (w 0x58c4644451810e 0x132e2a486f682c7 0xd42266c637112d 0xe4c0ec44d39cfa) (w 0x49457e439381e6 0x1386165867a89b7 0x78c38586f309a5 0xa14117822903ba))) (q (q (w 0x8a6696875d0506 0x293a117c7571345 0x2fa269c53516ee 0x225a05fc0c70876) (w 0x1bfc5da40c794ae 0x1c7462c8d4b09f3 0x2df229acb0909fb 0x24fc03680c10a7e)) (q (w 0x316401881ab1a96 0x1baa29dc53519c2 0x62c07d86d10d86 0x1b4064853b0c42) (w 0x352c27e81ab127e 0x14d462c8ce10062 0x136c180818e89fb 0xadc0ec80fb102a))))) (q (q (q (q (w 0x3242888125067a 0x24fc03681ab0062 0xc062858ce11a96 0x9bc323898b19f1) (w 0x107469684430eba 0x15c41808d11119e 0x1c0028b7d0faa 0x32414d807909fa)) (q (w 0x3040498091112e 0x24fc03681ab0062 0x2462858ce11a96 0x3234137cc390f15) (w 0x24426dcc590603 0x13f62858ce08123 0x140424945358f16 0x24429a803118b2))) (q (q (w 0xa6410d8f328927 0x142c1804299852e 0x233414d86f88603 0x6ac01183cf017e) (w 0x144446a849308c6 0x14146ad88d1127e 0x2441808ce118b2 0xc045ca8c588047)) (q (w 0x14fe52d88ca8a77 0x231428888d511ae 0x14146ad88d112ea 0x2441808ce118b2) (w 0x24cc36189808a97 0x16c46808b668ac7 0x1e401086070bb2 0x1bac1ca80bf03a6)))) (q (q (q (w 0x61c46780fb0c4a 0x6ac267817d1a22 0xfa46a5849308c6 0x25d4462843b0a22) (w 0x33842828d5b11a2 0x152c466800511ae 0x1c0488aa30ac6 0x316449f80230a76)) (q (w 0x87c3b740218602 0x233401082210d12 0x128c2b188d70a96 0x235400380230a76) (w 0x31642828d5b0a22 0x86180809119c2 0x177c40d88290d5d 0x2fe10280208047))) (q (q (w 0x2fc466898116a9 0x1b441c788d70a7e 0x4946a580070042 0x25d4462851111aa) (w 0x31642828d5b11a2 0x86048830119c2 0xff403487c51649 0x128c2678d11119e)) (q (w 0x14fc46683cf09fe 0x1b1436888d71192 0x144446a8125000e 0x25d44628d5b11a2) (w 0x6ac0108ce10a0a 0x352c048893f0876 0x22ba05fc30118b2 0x7f4251889b09c2)))))) (q (q (q (q (q (w 0x177c1e785db0a76 0x1a2429f86af119a 0x1bb440d88d71052 0x2fc12882210ade) (w 0x2344010818f01f6 0x25d421d8439118a 0x141449f88d51ab6 0x352c6708aa30a22)) (q (w 0x14048830118b2 0xde411c40218356 0x1b340b788cf0316 0x33846a581ab00be) (w 0x130c0b585408123 0x24428888d4817f 0xe5413988bf11a2 0x15b40c580fb0dd6))) (q (q (w 0x2c02f816f0d16 0x840d58221017e 0x1b546708d4b18b2 0x24427c8c588123) (w 0x1baa048cdd91a96 0x17c345818b01f6 0x3164207893e817f 0x62417d8270824b)) (q (w 0x3cc2618b9709f2 0x840d581250016 0x26ec36a8d4b18b2 0x846a580911bb2) (w 0x244137850b0123 0x32344f781ae824b 0xa12048c091024a 0x1e943ae844f13fe)))) (q (q (q (w 0x1172092c0691a5a 0x30e4646416f92ea 0x74e30e8c6d02fb 0x74e0e9850b0f15) (w 0x233a0fec3df119d 0x2224077421f9a22 0x34440fe426f8786 0x841d683d304de)) (q (w 0x58c46288c908c6 0x63c1bc850f0122 0x6ac49f843b1546 0x74c6a58c5901e6) (w 0x10ec0c380ed09fe 0x484079893f1546 0x74c6a58c590356 0x1bb407d86a683fb))) (q (q (w 0xf0c46b83790096 0x26044208b2f0a92 0x232c4648d4b0356 0x1444287809102c6) (w 0x227c10f426f98b2 0xa6c61b889719d2 0x3ec0a38b4f147a 0x31640d5804b1216)) (q (w 0x17c46288c9115e 0x374217dcce11a96 0x29021cac7670f02 0xc4438c82570352) (w 0x1df441d85bf041a 0x178437e889b00d2 0xc4646a88cd064e 0x1e446b83811479))))) (q (q (q (q (w 0x276c1a88549112e 0x41c0a1813f1082 0x128c59784ff1136 0xc443b38395119e) (w 0x118c13782fb06f2 0x58c46588c9115e 0x23146ad88d10122 0x7f4005805f0076)) (q (w 0x143c6708d4b0042 0x24fc21c85111546 0x1c5a0fec1d318b2 0xeb442083df0a92) (w 0x244464846303fa 0x356c46888cb118a 0x316428281d319c2 0x8241a041d383a6))) (q (q (w 0x3384241893e83fb 0x1e3a137c1d318b2 0x1d140d742fb8d36 0x9bc24683118f16) (w 0x25444b41d383a6 0x8406f88ca84df 0x23421c0c50b11aa 0x173414d85df1326)) (q (w 0x1e41d687ef1436 0x268441789351802 0x3c8c526439583ca 0x7941ca88cf1a26) (w 0x34b43ae83811136 0x233445781ab112e 0x143c28283ab00da 0x23546a581d30a6a)))) (q (q (q (w 0x1fdc46843818a16 0xe4418484c511ae 0xacc614825103b2 0x233c2de83f5006a) (w 0x24dc06080c5135e 0x2c1c0809518ae 0x24401081ab00c6 0xeac03688d5119a)) (q (w 0x74c29a850f0a0a 0x3162184c50b1a96 0x5f629a830902fa 0x2a9a184c4cb1195) (w 0xc24311850f037a 0x136c0e988d70d12 0xc0446688d51192 0x2d6464843818122))) (q (q (w 0x1b4468844304a6 0x143c49f8b391706 0x8c431188970a0a 0xff40c9860f044e) (w 0x352c36088cf0b66 0x29bc46a88c919c2 0x23344d0882f080e 0xc044578381118a)) (q (w 0x136c0be81d30122 0xe4609085a28703 0x18ec46b853f11a1 0x235420884430c7e) (w 0xe544a088ce872b 0x233403487c5127e 0x2a0c2518ce100be 0x2324457839903a6))))))) (q (q (q (q (q (q (w 0xe4400588c50122 0x1854010817d09b6 0x1fbc44b43958702 0x30414d8c3700f2) (w 0x17c07d813d0192 0x2d3c0a180c08193 0x49c44d80c9030e 0x2334005805f072a)) (q (w 0x74c01081ab19c2 0xe4404883990c2a 0x142c0be84db0702 0x144462c40c989b6) (w 0x19ba064c0c90a12 0x210446540238046 0x23441598022827b 0x223c4628543027a))) (q (q (w 0x8e46a88d70d12 0x33a435782291ec9 0xa6c130837d1052 0x28d437b89b91036) (w 0x8c44b809f018a 0xe6428888d50d12 0x1b421e8431111e 0x2e0c1d588af11ae)) (q (w 0x24401081ab0aea 0x1414004813703a6 0x2e3a09ec5430192 0x14dc29c860f09aa) (w 0x1a420387c514de 0x10741fe84430c46 0x242e18d11119e 0x231446481510196)))) (q (q (q (w 0x235c32082ba8197 0x226c4f18309013e 0x6ac3118273104e 0x38d20bec3790042) (w 0x200c3d287c504ce 0x278c120422980d2 0x110c1fa8229112e 0x23141d680cb02fa)) (q (w 0x22bc46488d509fe 0x3b40758c1f06f2 0x63c285851102a2 0xeac09e806d030e) (w 0x2440d584eb0a1e 0x1414090800903a6 0x24bc27e80f30192 0x3b64d688968197))) (q (q (w 0x2994090c2b3112d 0x63c5a786c8827b 0x33846a581ab1216 0x11bc23486e482fb) (w 0x279c25488cb1112 0x8a4203894f07fa 0x8c1d68151112e 0x50c0a384ff030a)) (q (w 0x10f42a18ce10356 0x223c46285050756 0x2e0c46b86891542 0x144446a8d4b0a1e) (w 0x5409241438a16 0x232c0b1854f0b16 0x1a427f8719075a 0x2d3c44b8185027e))))) (q (q (q (q (w 0x50c0608079011a 0x223c46283990f3e 0x6ac0be85431542 0x143c28280c903a6) (w 0x144446a80911192 0x84065800b00be 0x4962858ce11a96 0x150c5c1878311ad)) (q (w 0x29b4467413f9a96 0x2aec05f86230c7e 0x29bc4f3813f0886 0x17c45781ab080e) (w 0xb7205fcce11a96 0x2aec46786230536 0x2fc1cc8d110886 0x2345a788c5112e))) (q (q (w 0x74c03c874300aa 0xeac04888c9115e 0x144446a85050a1e 0x84065800b00be) (w 0xde42858ce11a96 0x4f43234055824a 0x54422183fd0c46 0x34443458135119e)) (q (w 0x352c02f88c90732 0xc2209ec8c519c2 0x4d4221413f8c46 0x4d66708d4b00be) (w 0x60c01180bf112d 0x4f409f81351542 0x51c1358bd511ae 0x30406288c5006a)))) (q (q (q (w 0x4941bc805512f6 0x2c1d588d500be 0x352c67088af1192 0x142c282850f0a22) (w 0x24401081ab0196 0x8e26d80c903a6 0xe1c0c24055840a 0xff4401409181f6)) (q (w 0x1edc1d688c500f2 0x32ac4678aa300c6 0x49c36788c90b02 0x3f467886d10d8a) (w 0x5b4121818b030a 0x1ac1c58a090016 0x8c01081ab03ae 0x2fe6708d4b18b2))) (q (q (w 0x33c40938b171f29 0x6ac01180910316 0xadc3e140c9806a 0x234411c88328197) (w 0x144449f88d50196 0x76401a80550356 0xde46708c59017e 0x352c011838f11ae)) (q (w 0x7640048ce10192 0x31646a5816d0122 0x15605f81ab0046 0xe3c064ca5511ad) (w 0xfa41d584371216 0x118c7c788d101fa 0x233c060829b056e 0x15412680531472)))))) (q (q (q (q (q (w 0x5b404881d9006a 0x352c62c80230356 0x3e52029c0bf19c2 0x76401a8b7b0436) (w 0x5a40798091030e 0x840d580530016 0x33846a58c590046 0x1b449f4021817e)) (q (w 0x31646a58ce10042 0x32dc27f40218602 0x167c12e86ca8047 0x1e4c32a865703a2) (w 0xd6349862f12c6 0x11dc53c86d90ca9 0xce419a86af006a 0x203c4f3880d1052))) (q (q (w 0x312a01ac4071036 0x160028e5f079a 0x3cc76980e51f1d 0x156330891880a7) (w 0xc7205fc08718a5 0x1e243b980791efe 0x4c3dd40c19a5a 0x1142f540cb8022)) (q (w 0x46c18e40e58086 0x49e165831c824b 0x225a09ac2ad112d 0x241c44b413d847a) (w 0x50e7518896827f 0x58c0a3c1a11191 0x33606688ca82fb 0x225a0c1c4630dc5)))) (q (q (q (w 0x24e435a417982f2 0x21fa0e9c5df0e62 0x16e41ee421b8fba 0x2412114c7250e1e) (w 0xf64009803d084e 0x1efc3c487cb0f72 0xbc447a80690b06 0xe74461403d8eea)) (q (w 0xf641df4239916a 0x1f2c4d287b915d2 0x138c743423d80d2 0x9060358c251dae) (w 0x225a121c7750dad 0x17f444b424d98ba 0x99e23189a484bb 0x20c0d280450275))) (q (q (w 0x2e442348bb1060a 0x46439b89d51366 0x268443387cb134a 0x9ae1da88e51a5a) (w 0x23d216ec74b03d5 0x5741a842f19276 0x7ac3a487070106 0xb2c708831d0672)) (q (w 0x2a02180cd2d0ee6 0x2754524438182aa 0xe464a68f70871f 0x177c35a87691969) (w 0x9962f88264872b 0x55a093c11b024d 0x1c044874157855a 0xa4405542ad91be))))) (q (q (q (q (w 0x1a43d288d110aa 0x225c71f828503b6 0x2282055cd2d0eba 0x1a2148c8a70a9a) (w 0x8f445143998646 0xe7408d8774873b 0x186c428439d918e 0xf363d68942877f)) (q (w 0x302214cc299193d 0xd21e7c549128e 0x3aa201ac8d10bc2 0x5ac5d243d38696) (w 0xf7626382e3023e 0xa660fc841f0531 0x103e69884470a6d 0xa62208c1450999))) (q (q (w 0x1efc0d2810700f2 0x66a20fc0690e32 0x198444d443184f2 0x10c40b188cb0f7e) (w 0x152422a88ac8873 0x6943df840f0c72 0x10ee46580690e32 0x18ca21cc4391191)) (q (w 0x235c184865b0922 0x14e446783f70d82 0x235425681611282 0x8446388c9115e) (w 0x26fc32785c30872 0x18da184c40713ea 0xfde184889702c6 0x1f8c2da865b0b89)))) (q (q (q (w 0x197408c88cf0e1e 0x12b4224812f1282 0x8446388af11aa 0x101c4fa85c307ee) (w 0x225c03487b90e32 0x1c0a184c8c90612 0x229c4f583fd1406 0xfde034871910d2)) (q (w 0x3d3221cc3091265 0x10ea227c2f10f66 0x101c4fa844f083e 0x107e21c80691362) (w 0x107c44b844f0c6d 0x107e21c80691362 0x232c5708447150d 0x58444d811b06a2))) (q (q (w 0x231c46a840713ea 0x10e613c80ef0042 0x10e444b8a11043d 0x22bc0b0893311ae) (w 0xc2420f8021118e 0x205c1cb421f9192 0x225c14c889b0b22 0x270431b810700f2)) (q (w 0x58410f84451232 0x267455f4309915e 0x33c1cb849d0dd2 0xa6444d85910786) (w 0x18dc0838079112e 0x58418489191382 0x166c222864f115e 0x150c5af4309843e)))))))) (q (q (q (q (q (q (w 0x16bc4fa87b9083f 0x2b0c24e840700d2 0xc240d58021118e 0x27c425b4309843e) (w 0x280c26a80030f56 0x233c1fe89411ab2 0x1e404388970532 0x24644e08ebf020e)) (q (w 0x1c6443488af02c2 0x3444203806913ea 0x2f6c2ba44398612 0x185424e85af0af6) (w 0x344421c81ab1586 0x87e464821f0612 0xe32184c0791255 0x231c0d0811515ce))) (q (q (w 0x1e404080851346 0x24644e087c5020e 0x231221cc16100d2 0xe64463443b843e) (w 0x7e40cc8ca7075a 0x8f4652845c8333 0x268c463838d07ea 0x27d4083807900f6)) (q (w 0x170c20389191382 0x87c457839982c2 0x170421d8199112e 0x2e457144478d82) (w 0x224c65383c91ec2 0xfd424c444f8916 0x27044fa8079071a 0x58422788c7080e)))) (q (q (q (w 0x6642238761115e 0x66636085c10876 0x2694178893f1181 0x226c7b084630902) (w 0x17042e1839d1086 0x19ac61385dc85e3 0x242459e845f0c82 0x2314178848b1136)) (q (w 0x87c0cc86c10b82 0x225c21c88ae8333 0x10ec10f86090862 0x113c4e88ba685e3) (w 0x1b4a1cec48b0a02 0x27020ccc19905e2 0xbc645789190612 0x231c2568cdf1135))) (q (q (w 0x1a43dc88c505e2 0x11620ccc21f0332 0xfd423189d51dea 0x26240dd872d0e62) (w 0x117a178c4ad02c2 0x296460043099b62 0x10c643f8505127e 0xb4e1698e9b0ec9)) (q (w 0x283221cc1991265 0x1804005809717ba 0x1e403b8b2e888f 0x117c1d283a907ea) (w 0x1de1e48b3b1392 0x3d5455b804d0659 0x84c05c82b90136 0x2eb47b0876d1e2a))))) (q (q (q (q (w 0x122c449839d0a16 0x26d442c83c91a22 0x215455288ca809b 0x13403b848f11ae) (w 0xf2442c8447112e 0x66421c843b1a22 0x1cec4c4404d915e 0x84e087887080ef)) (q (w 0x1f744658919160e 0x1dc03d88d710aa 0x231c0a28897119e 0xc3c2e188af009a) (w 0x66421c843b1a22 0x128c5d18ade809b 0x10341fa80790376 0x2cec4e4845f0cbe))) (q (q (w 0x273c2c641458792 0x5142a484a308c6 0x235c0b088cb0dce 0x2ff40e989e0828b) (w 0x142c3bd88711776 0x226c46a81450916 0x6641e48d11115e 0x516026843b0872)) (q (w 0x226c46b83cf1195 0xea41d68b3c8377 0x1e844388525073e 0x279c4ea8369110a) (w 0x1cbc39889bf13ea 0x226c46b88cf1812 0x231c21c81bb175e 0x51468888af009a)))) (q (q (q (w 0x1b8a0ccc1990876 0x122c44d88cb0236 0x22bc0b0819908c6 0x13421d8145118e) (w 0x76c03c8a4c809b 0xe520a2c5dd08be 0x6666538be303b6 0x942026c04d1191)) (q (w 0xe4c1bc8815015e 0x1d0c04789db023e 0xcec36088cf0612 0x6ac3b08ecd18b2) (w 0x8fc44b848f1cbe 0x22bc01088c7095a 0x1abc1b18f648377 0x20dc162871b0d66))) (q (q (w 0x207c26987c71052 0x25dc465854908ae 0x1a2401088c7095a 0x21c42a18b5c83a7) (w 0x235c0e987a10b5e 0x58c45788d50376 0x232401088c70356 0x1fc1878ac3091e)) (q (w 0x6ee026821f118a 0x65422f83ad0b05 0x1d7438d800100f2 0x22bc68888cf1a5a) (w 0xc3c11f88970376 0x232401088c70b86 0x1344628ac3091e 0x201c22d41bb843e)))))) (q (q (q (q (q (w 0x74e24780950566 0x5844848e5d06a1 0x6ec44d811b115e 0x2b0c46488c5091e) (w 0x87c0268021118e 0x6ee73e870a809b 0x1e44d1823d118d 0x170c4e08919020e)) (q (w 0x714635421f888a 0xf2423f423f8af6 0x11744bc88c68613 0x27043e280791126) (w 0x12a196c16100d2 0xca4728884905fa 0x76c4c3404b930e 0x231c28588ca86c7))) (q (q (w 0x278408d805510e2 0x246420887371136 0x58c46488c51a5a 0x87c4654055915e) (w 0x15410fc8af1192 0xcb403d88628727 0xcb6457819b1382 0x1e408d8893118d)) (q (w 0xcb444d89c11232 0x22bc46480550726 0xfb42a286b880ab 0xe4e01088c708de) (w 0x16d423984a70d71 0x1c3439c87e1037e 0x22409781190006 0x11241c984ad0cba)))) (q (q (q (w 0x231c3e28d2d0e6e 0x1a43d287b90042 0x46c0d48300837f 0x19440df819b1136) (w 0x1cdc3dc87c50892 0x1824696806902fa 0x58c2e188c511a6 0x8446384ad115e)) (q (w 0x15430e817f1192 0x205472d80528353 0x2dc05980f30736 0x118422c874312ea) (w 0x152457488d7075a 0x6ac67088cb0056 0xfd428a8021118e 0x43c2a1838d10e2))) (q (q (w 0x5f43dc87c5020e 0x6ac0b180690eea 0x15401088c70c3a 0x13446881a91192) (w 0x1dd4463405391aa 0x14c44d811b0042 0x232402a8021118e 0xcda02acd1100a7)) (q (w 0x246403c81070236 0x58c20840b39382 0x35643d78734816f 0x46c467870f1ba2) (w 0x21c0418d110226 0x1a44e089190f8a 0x14c46280b71136 0x2de45781631192))))) (q (q (w 0x117c46581070305 0x1dc03c88931346 0xf247ac85bb119e 0x60e077830f0b86) (w 0x232c37d84a11571 0x233c72188d68353 0x16dc0d48d11102e 0x21c474d87030fc2)) (q (w 0x204087811510aa 0x2464537807b010a 0x60c46384071382 0x232402985c301de) (w 0x13446888af02c6 0x183816e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52178324404540922302229504235372142606),(1,220453289410566),(2,70730683825116388485349511),(13,126455515504777),(15,14698537099),(16,1761313),(17,968387732626915470),(18,69823804979453883109982376),(19,871585958248666644077842006032),(21,1008920128266493985),(22,517963990765641781),(23,123153691680859),(25,6752269527285920596103),(26,72540161407888364140945441),(30,67707889642668919162667030),(31,264937304471315608136763785234),(36,60149737269758787654810196241998233606),(37,4462669910882335757217635052527731),(38,1117025214242963642),(41,1117019715812147315),(42,1117021915708080314),(44,8117481711128026448011),(46,47832447057934),(48,1121499123901980838),(49,936862535705043083),(50,9298280512273448853676),(52,428),(57,4612194984013112729647),(59,2312459644815663473045342135779342),(62,12323506031602050981967),(63,113811735674913),(72,56523960509000859153277068),(85,1080959577744859150),(86,6899911046515867697290),(88,1288129554824822798),(89,8523328057208417476640),(90,1013423727491358865),(91,9150625511934453563424),(93,63173310847859545213141137),(94,136903090692231),(95,1842015682263474191),(96,579412159893152001696259637270),(99,8633913987295756763182),(100,1134969235685638192),(101,517972787932028935),(102,1117021915238023320),(103,97318524297328),(108,139104395567159),(111,1035928528602734689),(114,58830448975883),(116,113812742193227),(118,1085460978416574510),(119,15503646766),(124,4462657536921223530864991035064458),(127,9187564043223428407471),(128,1941675),(130,296761785104262134830914751935056557793395),(132,1823971594523983878),(144,132503030603822),(146,1396163716932059174),(147,11437499287489785290790),(151,10551947481162623344662),(152,117659959230615),(153,13577312604388663763017),(154,132503030833198),(156,15053083657681976754216),(157,463918595677175822),(158,102815948431406),(159,8892172917275247042606),(160,4612167956919938048017),(161,1121523314097201198),(162,6125859696912937899834266526113839),(163,981847946860093466),(166,131953543487632),(171,8892366574258851537069),(177,14631256091),(178,100065759387671),(179,27202970889757340920266758),(183,954876934013198478),(187,119857237680263),(188,9150666051479267237934),(189,517972787999858726),(190,981886981066424407),(193,9150625511933111361568),(201,109412029908202684592807978),(204,4685796232328693161147684136353847),(205,127005874872366),(206,9187564043226247192749),(207,1117019163707097185),(208,517964540790104090),(209,157232310468630),(210,157232310468622),(211,157232310435854),(214,1288077326143430681),(215,10470162465),(216,1013424279260496014),(217,2515303550009019421672902249234470),(218,10201341985),(219,5111783787106199814651092227203186),(220,138546586230899),(221,2029376059480614297610),(222,66528239034471),(227,8486466158589753491595),(228,933978),(229,554660008236408864685138469000),(231,932341891634405515),(232,222104838832168),(233,5111763977948954719380881364197521),(240,13208413748962376736809),(251,824254950284402785),(254,4427475311459307937816),(255,75264266383184935540662386),(256,8486439136440018600103),(258,1532018),(265,10201260055),(269,9297843613625395445784),(271,69823731205988387421839392),(272,1794162),(273,1121528813870391469),(276,32702370422052108271164855555639993704510256136198),(279,1040449725315358862),(284,5111707018196643172748769666269206),(286,34760380886610822994444320),(287,1139534414675681425),(288,75264524642080826546430097),(289,103371644061222677013782550),(290,8892389092256384262289),(293,896306371617738378730550288463),(294,1085462629361762350),(295,4243233067197262110767),(296,544759510679549847462585925770),(297,108203325485551235583762470),(301,1085463728604979335),(302,1121528812326428718),(303,4612167953620597448730),(306,9187564043225038971025),(307,14026547232),(308,9335174029561080242357),(309,4243215061046969098272),(311,113809185431598),(312,623988277582909994478114914452),(315,1585329197751697485),(317,968387731620216967),(320,1360113478899417126),(321,1360113478899417102),(322,1360113478899384334),(323,1360112928808026126),(328,579421831557904821954267439158),(329,1747449987975569480),(330,13355924648407215857675),(332,1040432130981806222),(334,963884131992879242),(336,4612167936026800963631),(338,1360149213027319825),(340,4132304886632550826000),(342,8855473096551423549472),(349,594274089419844137426158207116),(352,1085497268072366281),(355,927841588460568591),(356,75264524655616365983866994),(360,76171514199764861501964403),(361,34456378341592113434738703),(363,11437499269896189689875),(364,767611684168065468537604784168),(366,30829305680793252013359110),(368,9187564043223428407410),(369,100617327632498),(370,8892389088408227872910),(371,819754100241612915),(372,837768498751094899),(376,512541936460539580095469453326),(381,9187514493733734596722),(384,20106906165914918995887324693736341510),(386,34759827421229969580310534),(388,1058472921126330575),(392,123708950839329),(395,1396146674501828646),(396,1139543210769096880),(397,1396146674501730326),(398,1396146124410372118),(400,9187496482082192269426),(401,1932107468168159302),(402,75264524642103368145567896),(403,9150666050926625734753),(406,571996307864988826553950101536),(413,1139543211910078497),(414,72845455256526777952116872),(415,109416273159295822887477290),(416,4427475311459307946008),(423,136901614207129),(424,30238314774542),(425,68009715026031669142495374),(426,136351858475160),(427,3449203),(433,6863017558366569259047),(434,1414163272303001642),(435,128655343083563),(436,940939013525403961419945697309),(437,1414162721943142426),(445,30239925518358),(448,3394610782210772672534),(449,72845861093901949281116299),(452,1504246261309063185),(454,12765664862997775466522),(455,1896135304252645398),(456,614090803558139171936910303347),(457,56831271429373137993688161807977685010),(459,10200997911),(460,40047679164298737961271547124792025120),(463,1540278906014588953),(464,747785607533313108377456795690),(465,7896138809287613046923),(479,30242857880608927872891971993631850528),(480,30830781564451929509257226),(481,837769593967050778),(483,614091105900306089425457766568),(486,57494912166266088324436146942078353434),(488,8043735295270669844679),(489,9187518980838405824665),(494,8080498149338524049522),(495,481935193277063238),(496,8560329705974331482318),(498,4612194984015260409898),(499,109412682498185),(501,576949579437753854169768378502),(503,14831853600),(504,113811198804001),(505,128103306305670),(507,38883610500587131393532508961075625990),(515,416),(519,856683827031219585549185794063),(520,1040432124538388506),(521,9150666051479267647654),(522,752164366870962246),(523,1040432681274490926),(524,66498779238556251163148428),(527,104584701964970586620485665),(528,1630361895557537869),(532,1612345298024603689),(534,2515296122368783587787465577086982),(535,113813212414094),(536,623994626251401542333050617880),(537,72846303995931744575815833),(543,6863013050369298194547),(548,104584702257691367991533587),(549,70730646787462470421659686),(550,1504246261309063182),(552,1504258905692782599),(553,66499000698579723998519450),(563,1837530776011939919),(565,563003285104230429),(566,1932097572563058717),(572,8634044614227690414194),(574,29017319088589939268976656),(579,1121528814205788361),(587,132506252378321),(588,1085491219147604110),(589,6936696433976766726171),(591,123155503603791),(597,6368825186185023938097789209231366),(604,436892599731879950),(607,117112149532786),(608,1085494517749325969),(612,981902380739747955),(616,8634058125027579084815),(623,995415378779332723),(628,15436669079),(630,129660504260980009196535822),(631,188022327492678),(632,188022327492630),(633,188022327394326),(634,1540278906820018198),(637,9187523502031762809013),(653,8560329705972183736494),(656,1585399025263312928),(657,70729023460508926341406892),(662,103367400792108542871592982),(664,111829881506892948152139803),(665,1558296054712647754),(667,1558296054712582170),(668,1558295504352788506),(670,8486322022506594091054),(678,4612203991214515216463),(682,1837521980522823709),(684,8634112154473709068347),(688,3383355),(690,76171219020334487509377243),(697,37783175096033157212422223),(698,123709890822301),(699,30790016974870),(700,136904298963101),(706,1121528813870309583),(707,1085481319381712967),(708,12987070831177098764368),(711,932341341542989970),(712,981897980947857440),(713,1612416773058781282),(714,10552465435253824413728),(715,1859771),(716,43433863675926),(718,1053968764427460658),(720,193520556802128),(722,193520556802080),(723,1585320401323032608),(724,193520556703776),(726,119861130453107),(736,15705333875),(738,1925244),(739,623994323983093688972834766890),(743,75264266383184937218597068),(747,8892371099300633370793),(755,1693419988130259017),(757,58830449360938),(758,297137346941367964621597106216),(759,14905446625006609326090),(761,1085494517279613073),(762,108207494967663784778072111),(765,47832447057946),(766,1121528812326477993),(767,9298167919527810482208),(768,8634008573885799587975),(769,8265123232005696733216),(770,9298276037814301646908),(773,5030634339535196750063513282142342),(778,10469916705),(782,12483526689),(792,563013732679901276),(794,138548934877277),(795,43433863675930),(796,9298276029017134923869),(798,9187564045425672847533),(804,1711498158918238268),(805,47834259308566),(808,188022327492633),(810,1657386792527921232),(811,1657386792527921200),(812,1657386792527724592),(813,4612231017210795745367),(814,1558295504352829451),(816,3579078221300144275479),(819,1135043461982560371),(820,120408805597319),(824,63140865400600210088290008187105935388),(825,13208949747138566045766),(829,63779392602162),(831,16443531378),(832,15235178610),(834,1121528813870358728),(842,9187564042676491477199),(844,15100747862),(846,136905640812658),(847,9298140883638408863804),(850,1135043461982617715),(852,119854485659731),(853,14020088512500382261301),(855,206716307144808),(856,1693419988130267192),(858,206716307046456),(863,61057211016662830317445259),(873,1135035763589070963),(878,37783175023969513712836634),(880,1711436585663037500),(884,138550948626493),(885,1135011022429913265),(887,104576695600647841765367834),(888,3357699279667998572614),(889,213858971246598),(890,940939013525403965817992208413),(891,563016481593196636),(893,15033040928),(894,66528037625912),(896,62128917176352),(897,213856219643910),(898,8486466158039661658246),(900,218254266155014),(901,213308745809960),(902,222652312666118),(903,224851335921670),(904,1842038771873669164),(905,123709890977992),(906,3449143),(908,3514655),(909,3547451),(911,4612203994514123972650),(913,7261726632733180496448369571192930),(915,1121528814138876129),(916,517970588104056911),(917,96768164479022),(921,7932937721842857205875),(923,3547423),(926,218256548134952),(927,220455571390504),(928,8043748803868984664179),(929,8265073670418691309601),(930,123708950945945),(931,3186983),(933,162179173138438),(934,3350823),(935,3186987),(936,75264524664630714949877934),(937,1058442131310518414),(940,463901001343385614),(942,3547439),(945,17531416866987303042629638),(951,63779392733266),(953,3547447),(954,63228026216470),(955,1040455771018895529),(956,8043748803866770071667),(957,1085491219147604166),(958,32989308665882),(959,128658296430691),(961,14020088512500852293692),(964,2147663886),(965,10201727009),(966,1117019166458962054),(968,930968390707639553604031447112),(970,224306009833544),(971,3318099),(976,132506251927705),(977,481935193277063182),(978,3514703),(980,481918149437308975),(982,1288077325875019802),(984,3383639),(985,1585335794821455904),(988,3514711),(989,517972787932479526),(990,3383643),(991,2147696662),(994,3514715),(997,6510313504),(999,64685206127272410331078795),(1001,1085496716705276043),(1002,981902925864427635),(1004,1396163716999209010),(1006,68725987041312),(1007,5839044663),(1010,136904768463029),(1011,12618554831199376433222),(1012,71032952232058840738758770),(1013,3481959),(1014,56826191963904516446953612),(1015,463901001410535438),(1018,132506251821089),(1020,117661637206151),(1021,8523382166934332252302),(1022,950359589014364275),(1023,12987016787981905428497),(1024,8707705472140105195665),(1025,409871001766641678),(1026,517973337956999210),(1028,37480832969660159670714408),(1029,563003285842821152),(1032,623997044287575753677247668339),(1033,1121499123834781831),(1034,55315034689386229911437448),(1035,139103321661585),(1036,1585329197751590944),(1037,413),(1038,517972787932512298),(1041,11585037213481465954351),(1042,1040445325121503367),(1043,517946946456313882),(1045,5111763977949877173695750816014503),(1046,56825306493165181198278796),(1047,3449191),(1048,9187564045424532250829),(1050,623996742093032377856596467912),(1053,32989308600346),(1054,96768433111086),(1055,6863013050369096867955),(1057,72846304045475188767637681),(1058,9298240003512141242424),(1059,136904298430497),(1060,6973707030560253460595),(1061,14020088505352482938909),(1062,623996742093032377856596476104),(1067,936862535235526801),(1070,66196068168295132548989075),(1074,111834272426527470155358258),(1075,424),(1076,1288079526508888075),(1078,117659959230487),(1082,8523233532751855820915),(1091,856730677555863171585989828686),(1092,43985767284783),(1093,6863017558368448749683),(1094,8671005660219421614219),(1112,1035891143395065898),(1113,963872585039691799),(1129,8634058128876406464538),(1132,287),(1137,1053968764359983142),(1138,56630687948822),(1142,8486434621845811880075),(1145,1080967826297389200),(1156,127007486173239),(1160,8043708243432174264352),(1164,50031738748950),(1169,96768432914478),(1170,111829881547431942942285874),(1172,8523382168583600005267),(1176,626472924402985975673557475504),(1177,2072690),(1182,569518312461471699435135221875),(1183,14430077081),(1186,1693419988130340967),(1188,3579082731498653696032),(1189,7600878292671192629274),(1190,8523413677836462268531),(1191,50583642456090),(1192,9298276019114752237646),(1193,12986944727088460570656),(1194,9150666051479267770566),(1196,1103481976277581939),(1198,1040445322906222615),(1199,1121528813870309552),(1200,544750442739634438176733528204),(1202,8486488680436113793171),(1203,409860005374984217),(1204,8486326530506415587462),(1205,50029926785038),(1206,116562125701262),(1207,3481963),(1208,563012083009781840),(1209,1360200340318011430),(1210,116562259992721),(1213,8523364152535823220878),(1214,9298280537012527595635),(1215,13356357008817132494890),(1216,119860928594035),(1217,27506272499037494252404765),(1218,1058469621920293067),(1219,6863017558367844589683),(1220,1288079525166710798),(1221,11142315338119512449038),(1222,856717076402198422209696505882),(1223,1013423728900579470),(1224,14020088509751536082989),(1226,8634112177563386011744),(1227,100617461899411),(1228,1288082823433101326),(1229,132505983885488),(1231,121504357154906),(1232,420),(1233,1040449725315334286),(1234,6510215200),(1236,1794154),(1237,113261374865430),(1240,3514721),(1241,3481935),(1243,72544219934816898037104779),(1244,563016481593065532),(1246,481917599077490714),(1247,3416379),(1248,50031738748942),(1249,102814874558598),(1250,563003285842837578),(1253,1139534414675706009),(1254,3481903),(1257,2810167),(1259,15054128499941815476256),(1260,9298212941231439978587),(1261,481918149437284378),(1262,70730425516595134570651674),(1266,8855477611153751400601),(1267,3416445),(1268,1121496924475826326),(1269,213310893555784),(1271,123709756219537),(1272,12214525975),(1273,61964384938171274156474513),(1274,3416411),(1275,1085494515534741673),(1276,5111721883150033868310140299034650),(1277,34759827362673827502284825),(1278,108203104070562660382826534),(1280,26391433527334),(1281,50032745381907),(1282,66497856869814173953056908),(1283,623997044324487282064853688491),(1284,56826413324833400894414988),(1286,1040432130981970062),(1287,36573880323514957748928556),(1290,12550070355),(1291,1504245711217672239),(1292,103366958025214777568649291),(1294,136904298438801),(1295,1121496922798055538),(1296,842269899086766219),(1297,932347939015483531),(1298,842273747780182166),(1299,1288077324331466777),(1300,16175046832),(1301,842274297670213779),(1302,16174882992),(1303,1135030266030686301),(1305,1932094823784398922),(1306,68727597850680),(1307,8634058125027579117706),(1309,4612194984015663063088),(1310,8264934056631018258465),(1311,481935743771099215),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,3416435),(1316,1540350933690376214),(1317,15090724729618744590346),(1318,11142315338119445266446),(1319,13651153631026661179442),(1320,1288072926284955665),(1321,1121528813467689120),(1323,8633913992245169733770),(1324,132505379938511),(1326,5030617005654120920731282910216344),(1327,13208332681418425950255),(1328,542280306423910036403689472138),(1329,1121528813467205789),(1331,103915594293390),(1332,96218677321870),(1333,8486470650642897944723),(1335,3416427),(1337,138553095626784),(1338,1288072926284922897),(1339,8892371075658583056529),(1340,66526963794000),(1341,1925210),(1342,1053962166820683855),(1343,1288061931168702478),(1345,8486470663288824971398),(1346,13826056343),(1348,1121528813870080169),(1349,10402136086),(1350,13577366650333239574576),(1351,53332421337117),(1354,1035941176207073322),(1355,93469629595694),(1356,114363102093451),(1357,118211594215559),(1358,9150670557827942711496),(1359,1058466322915647686),(1360,14832722120),(1361,1810641),(1364,69823509831548701609443443),(1366,747675610650206251),(1369,16711950540),(1372,53332488445984),(1375,1085491219214500000),(1376,1693422187489157224),(1377,16174415905),(1381,7505387856700126030729720984199195),(1382,13356005721448725102666),(1383,1121528813870252208),(1384,32989308600349),(1385,9298244509318241820880),(1390,1116992773346967574),(1391,1040449725517127830),(1392,12765709902292852490266),(1400,1085494518957400233),(1401,12987052816778052313120),(1402,1035925232752582790),(1404,8634112156672665083962),(1405,8486488679886492393677),(1407,68008497545424204245057670),(1411,1085491219147202705),(1413,1067469673812541582),(1414,8486466158589753508040),(1416,9187564043226314358990),(1417,981868287690989591),(1418,886401642377635721902182555727),(1420,116010826260627),(1422,1121523315976364201),(1423,13208386729564038815782),(1425,1040455772629491847),(1428,981884784526180375),(1429,66497856833785376934101137),(1430,1558296054712582203),(1432,74961702814824861019668632),(1433,891425031574052344718489616454),(1434,1121528814205984976),(1438,8634058125577939419334),(1439,9298244509316563935374),(1443,1040455770481967273),(1444,1013430326641533073),(1445,123708816728209),(1446,127558852591655),(1451,130304208887976),(1453,113259563843727),(1455,104584701487576381735493665),(1457,9298212975317508284491),(1458,13577920662914648899632),(1460,792729753094414482),(1463,623997044324487282064853745838),(1464,111225787599529900205940815),(1465,75264524642109967228846280),(1466,1558314196654506013),(1468,544757697290793403921059741836),(1472,179771359182854),(1473,139103053611165),(1474,114852565094406983399596124),(1481,75264635128894884081246356),(1483,64987511238522682488291475),(1485,1630361895557636173),(1487,127008761258150),(1488,1139543211507310793),(1489,118207768879242),(1491,1085491220020101280),(1492,1085481871217631337),(1495,9298244509318174744777),(1496,1540287703248683087),(1497,581901641567992283501677453446),(1498,121510733349021),(1501,136351656902713),(1502,9187564032779745624237),(1503,16711868620),(1504,1121523315976560841),(1505,1288077325875019790),(1506,1044962122311319758),(1507,16711778457),(1508,1121528814138884321),(1509,1139547610493149365),(1511,842273746773524627),(1512,1612416766616059942),(1514,139100905865373),(1518,8634058125027579355278),(1519,53199119357155448965939336),(1521,1044962122311327951),(1522,1035945575999725770),(1526,921139219441970303187357958226),(1527,106390785351392678063595552),(1528,517946396431958042),(1529,614091105900292572028834799814),(1530,4746653365566915461945483857084550),(1531,132506722214088),(1532,114363102478351),(1534,9298244509318241714379),(1536,1058460275534569670),(1537,76171514199766512648708300),(1539,136354475983053),(1541,1117020815726657748),(1543,12987016787981905813536),(1544,9298244509316631068777),(1545,7261726632732959085979889155498082),(1546,544759813907237043329574289551),(1548,1040455772629557383),(1549,72845455409661261185933454),(1551,1040449725315375251),(1552,131955220553809),(1554,1121528812594897041),(1555,100067437764751),(1556,1008903635055517729),(1557,1121530463137489065),(1559,12322934001327489499150),(1563,98967926202513),(1564,123709487816849),(1565,1121528813870399686),(1566,136904298864847),(1567,205060126621702),(1570,76473745654662473092538556),(1572,1558296054712647739),(1577,224854087524358),(1578,9335174030110903509197),(1579,1058459725644292241),(1580,15033630753),(1583,932356186829086859),(1585,8486322025257252274310),(1586,896312544523829383),(1587,75264524642109966758838415),(1588,1044962122311000233),(1589,1013430876330262673),(1593,8597218666330316988586),(1594,1040428282691272873),(1598,1040448076048335047),(1599,7933036814230610911367),(1600,1080992018774810792),(1601,127008761233447),(1605,9298244509318241452204),(1606,10470228001),(1607,13577366650333239771216),(1608,96218677100583),(1609,119859250954267),(1610,98416425255046),(1612,842269349062525062),(1614,8523382168583599734931),(1616,8523413684433464967302),(1619,1040455773166624934),(1620,69823804979453883109982342),(1621,968382784086392978),(1622,31131758528153741401669642),(1624,72543814313632103021019278),(1626,11437499272096421175334),(1627,118211661652110),(1628,936862535705018507),(1630,127008760782983),(1632,1121528813870399654),(1633,1121523864255922360),(1634,1121523313090437255),(1635,111230030490288337657126959),(1636,896306371543924372040243961903),(1637,1139547610023583904),(1638,1053963823470960778),(1639,1049465171377447046),(1640,126458200121478),(1642,113259361722383),(1643,12322888959833724805134),(1645,846782120068754461097887612934),(1646,8855419053355559501905),(1647,188022327492663),(1648,15033565217),(1650,23575750664013640577925126),(1652,13824811023),(1653,164378196393990),(1654,17531121683048928624328710),(1656,56826413423925238221193362),(1659,109412398870107956041179215),(1662,113811198722191),(1665,74962293182675219765354664),(1667,100616522227758),(1670,8523413693231168536710),(1671,8634112154473641828406),(1672,1925234),(1673,91277847448039477437923375),(1674,101716571013289),(1675,127008760971335),(1678,10552596058334715895840),(1681,1121498024323154088),(1686,432),(1689,103916399558813),(1690,968374537145409671),(1692,56826413423925238221193367),(1695,1040455770549117063),(1697,127558852501670),(1699,132503232192687),(1701,15033663521),(1703,13577348635934797389872),(1706,1121528814205984944),(1707,9335174027362191507637),(1708,12765628834750780792858),(1709,132505379938449),(1711,16108036281),(1712,13355929156955920621615),(1714,1121523315976298665),(1716,1058466322915647630),(1722,7932924208295196278922),(1726,1085491219280551951),(1731,8855364996965891448886),(1732,927841582420713487),(1741,623996742093032377854448730280),(1743,2072666),(1745,103916131229846),(1746,8523413690482456576143),(1748,13356577678601401155626),(1750,4746653365566915461945481910894726),(1755,9150666051479267508390),(1757,2103172047373022330904),(1759,1396163716999208998),(1764,1053967119656853683),(1765,8671005660219421368459),(1766,9335174025159879524520),(1768,12766200861180406939674),(1772,1794172),(1775,62871780364736984255660168),(1779,842273747646120104),(1780,9150404784419448447030),(1781,13872496542763753201720),(1783,1085463728873414798),(1795,6936818046012461760659),(1796,968375087236817043),(1797,1040432681274720431),(1798,8523238036351483216022),(1799,8080516174183870578843),(1800,11437499272096421175318),(1805,75264524642109965081100456),(1807,8265123242997524987979),(1811,8523382168583667310797),(1812,1085495067438088337),(1813,233104854622267),(1814,12322888959833657655343),(1819,9298244509318174343337),(1821,41875225666782005104206695762565955729),(1827,8744693534779314937998),(1830,1837537373954220104),(1832,6863017558368784269427),(1838,114363102445583),(1839,1040445877024596103),(1840,8633859946850014077069),(1842,106390084321065885076029457),(1844,8523413693231168536719),(1845,30830781564451929039388678),(1847,827016490425324027076103684110),(1848,1121530463808970936),(1851,136905372737745),(1852,8486515704233438339277),(1853,792729753094307879),(1854,213858702778378),(1856,921139219441970303187357696050),(1857,162181455118376),(1858,1121528813467697312),(1860,123709823328401),(1863,891425031574052344718489354278),(1866,2176950012070290743302),(1867,9335174032310597722319),(1869,222654258888719),(1871,1085491220019675281),(1872,1085491220019650705),(1875,9187564045425673101465),(1878,1040455773166362759),(1881,16980459747),(1885,1010267275345448851108805279782),(1886,103916131229862),(1888,1121520016166199441),(1895,932356183070220359),(1897,55616380669045303061651592),(1899,1121528813870096557),(1902,73751411801025943633666201),(1907,1121528812259319953),(1909,842269349196734606),(1912,824254950418817166),(1920,981902378725490711),(1923,1085468127255675049),(1924,193521630584849),(1927,4888640139939974774716667598012592),(1929,126458200178759),(1933,1085468127255666827),(1936,111829881506892948957519927),(1939,9298244509318241558704),(1940,9298212975316300472413),(1944,1558304301049856011),(1946,108203104088588605979025455),(1950,5111763977949434501379228699934825),(1964,9150666051479267893455),(1968,596757829619378413292138127536),(1972,986402131471908998),(1975,842273747645841542),(1978,584378731421040985658298343599),(1980,1414199006430904349),(1981,117657945956491),(1982,28110587807869520008265734),(1984,968376736571383955),(1986,1121528813870252205),(1988,100949475365906288218857486),(1999,1950106471165780006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc0c180b31135 0x1fb2059c8c9115e 0x15c02f8f7b1d7a 0x295c5068299186e) (w 0x15e04a81f9052e 0x31aa05bc7450f15 0x16dc67b41838af6 0x1c3c49987e311ae)) (q (w 0xff427680870106 0x112468888cf1ba2 0x1cdc3dc87c514de 0x23146968069080e) (w 0x58c46480530b86 0x84463804d11a2 0x12bc16941a98166 0x276c0ca82ef09e2))) (q (q (w 0xc3c0778001137a 0x1d7401088c70b86 0x1a43dc8d2d0e36 0x3f42a180588003) (w 0x118c4ba841b0b42 0x1e422f8461085e 0x226c08d83511212 0x316467088cb0002)) (q (w 0x233c46486150356 0x84463881b0fa2 0x29405180c880b3 0x6ac3c588551396) (w 0xeb41cf88708147 0x1e4051898f06a6 0x444d811b06a2 0x233c03487b900b2)))) (q (q (q (w 0x22bc46881a900aa 0x231c30a88c902c6 0x14c05981ab0042 0x155c2d34001809a) (w 0x1ba43c1404d88ca 0x150c2b48567133e 0x2029c59b0a52 0x3a7c56140558d9a)) (q (w 0x1b0c00040598356 0x543a581ec8147 0x11c44d24015840e 0x262c00a8a4c814b) (w 0x33a42cc815d02b2 0x170c187819b0822 0x56696875d118a 0xb62059c5430b49))) (q (q (w 0x1c443588cb50416 0x264415089d70e9a 0x235a064c2cb0d12 0x5444d80c90146) (w 0x20a441b89a10e2a 0x233c462881b0fa2 0x170c02a88af11aa 0x20540ec40c99196)) (q (w 0x39a4091801d17be 0xa6c0ed85dd1a1a 0x2bc4674898b149a 0x233c45785c10336) (w 0x376200ecd2d0eba 0x12c41db83010542 0xb2c08d8cdf0fbe 0x8446380690f72))))) (q (q (q (q (w 0x7b41278e828353 0x10041d783b7060a 0x2224151829f07f2 0x30844c58c2f149a) (w 0x66c00e8ce911a2 0x352c67081a91136 0x6ac01088c718b2 0x34b43d2875d0192)) (q (w 0x233c46588c500d2 0x42e188af11aa 0x24a4005401d80aa 0x2a064cc19003e) (w 0x3cf435741a9930e 0x235c31a868902d6 0xeb427784a30d86 0x118c3e580b3028a))) (q (q (w 0x1d743e888290f72 0x34b440d8069134a 0x3064064800b118e 0x22bc00f85c10336) (w 0x118c71340b3919e 0x6645dd89a5127e 0x118c4848e5c837f 0x6fc46386fb1786)) (q (w 0x17040008d2d0e6e 0x2354457801d00aa 0x2eea0dfc89b1196 0x7c0cc8c9d1746) (w 0x6fa0ccc89b11aa 0x2354000801d0166 0x276a059c8cb00aa 0x21740c881bf86f2)))) (q (q (q (w 0x5141d683c509e6 0x34b4034875d0f72 0x231c0d585c10336 0xa8444b41918042) (w 0x1b0c16588d703a6 0x2c07981911136 0x352c670848f1cbe 0x7c05981ab18b2)) (q (w 0x233c4578001003a 0x5740d240b380aa 0x13bc08c83050102 0x11d40a283ad09e6) (w 0x232c37d846308ee 0x5160cd80690f72 0x25545da84bd08a5 0x5ac0c8848912ea))) (q (q (w 0x51462c8d4b01e6 0x17047ac801f053a 0x215469687370eba 0x234440d87d11e12) (w 0x49a0a2c8cb119e 0x51444d89091906 0x3d644638d2d0ee6 0x170400e88af0166)) (q (w 0x411080550002 0x2ce08b81a6803b 0x1efa0a2c3dd0015 0x1c3a05fc789017e) (w 0x2fe05f81170226 0x1544578015119d 0x1620c8c0010442 0x25346db419b8aca)))))) (q (q (q (q (q (w 0x22bc4678a4d03b6 0x34b444b875d19d2 0x1704361819b0722 0x64400e80550002) (w 0x12620c8c0010442 0xea4204852515fe 0x304435741ed803e 0x9e4344882903da)) (q (w 0x235407788d71036 0x2ebc06487130b5e 0x306400e80010916 0x28c0c880550b82) (w 0x21542468b4883db 0x181411886e9054a 0x34b43ae88af119e 0x7b41c888d1112e))) (q (q (w 0x1704000801d0146 0x4110819100aa 0x7b61cb8adc8323 0x235c7bc88850f42) (w 0x7400082cb0d86 0x34b438d889b115e 0x81e00082210322 0x19642118389054d)) (q (w 0x1f34233875f0aba 0x28d419c87110e7a 0x293c1be837f09aa 0x1cc3128b851ef2) (w 0xb2c36188d70c0a 0x742cd80010a52 0x231446788d5115e 0x206c41b880d1136)))) (q (q (q (w 0x26841ab80690f4a 0x64402a8d2d0e36 0x4110820711a2 0x93e04a87fa840f) (w 0x664463811b0181 0xa8444b8b230016 0x170416580a311ae 0x22bc0008207003e)) (q (w 0x64444d8055119e 0xd42051c0010442 0x7ac309801106c2 0x1c2c2ae87470846) (w 0xce426a87cd024e 0x19ec4b787110e2a 0xdfc4d085770c62 0x1cc715862506fa))) (q (q (w 0x1814165817f0d12 0x233c30e88d711a2 0x1b0c0cd88af11aa 0x15400085290b86) (w 0x231c08d801d0b36 0x644051889b0042 0x1d14635878a803b 0x7411040558356)) (q (w 0x1ccc06f40018002 0x183c501842c803b 0x24644e0800f0bd6 0x28e3078b2d0856) (w 0x1bf20c8ce7b112d 0x2a0c49e8b190666 0x280c67241998e66 0x28dc230803b07ea))))) (q (q (q (q (w 0xee03c844504f2 0x66e116862d0c21 0x19520f5c1331c99 0x36ea103c4210c4e) (w 0xd8412c87bf0376 0x10a43078805008e 0x6ee17989a1105e 0x42214bc6c302c5)) (q (w 0x9643df81d10216 0x20140dd804706c2 0x268441784290c1e 0x2cb46cf410985e6) (w 0x984404842b084a 0x1f1446b82f30212 0x10a42038a6f00d2 0xfa0ddc9a1105e))) (q (q (w 0x1efc3be80d3058a 0x10a40dd8297007f 0x22bc360877f119e 0x20bc32788d7119a) (w 0x1ad20ddc0011342 0x35438681d10bd2 0x167433e800f0d1a 0x9641ae87bf034a)) (q (w 0x183c402804706c2 0x206c41488cd115e 0x26841ab80690e32 0x233c3bf840714de) (w 0x1dbc29580a28533 0x1bb436186871192 0xa6431187cb0a86 0x235c32788af06f2)))) (q (q (q (w 0x101c53780690f8a 0x20fa14cc8cf0efe 0xf0c3df80df020e 0x22bc6b08897052e) (w 0x233c3bf840714de 0xa8614b88d6853f 0x69400782cf0859 0xa843df883b0efa)) (q (w 0xa6414f87cb1736 0x1c6432788d5115e 0x6ec2038a6f00d2 0x1b0446780010efe) (w 0x29f446241bb91ae 0x69403c84990d86 0x183c40283f506c2 0x29bc0348719119a))) (q (q (w 0xa66467877f080e 0xcfa14fcd9f11ad 0x28c1fa860d0932 0x69403c829f0a52) (w 0x193c4578299052e 0x29bc03487c50e32 0x233c000877f080e 0x6ec46588d70d82)) (q (w 0x17a4648817a8147 0xfc44b822700f2 0xa5c4ed883b034a 0x1c6436088cf0146) (w 0x233446a88af00d2 0x226a01fc8d70002 0x3c4c3308897003a 0x339200ec8c519d2))))))) (q (q (q (q (q (q (w 0x280c11882351e12 0x3a440d87d11162 0x233c457801d088a 0x1dfc2e58019075a) (w 0x268441788cd0bc2 0x1c04462401d80f2 0x1e407488b08147 0x6ec11880c68377)) (q (w 0x7446480a3003e 0x76c33983ad115e 0x233446885e10b96 0x1e43df89a1105e) (w 0x1dfc4678297034a 0x76034871911ae 0x13540cc839707ed 0xec46ac8897102e))) (q (q (w 0x33a478985911ba2 0x29bc10387c5118a 0x6440d880d080e 0x20bc46685e10b96) (w 0x1a438c81a51342 0x233c14b87bf020e 0x6ea00cc8c90efe 0x1e41d68019155a)) (q (w 0x1a438c8297034a 0x20bc2f085cb03b6 0x22bc466877f1342 0x7446586c3119e) (w 0x20bc2e2877f0ce6 0x235c01f88d11342 0x1aba00cc00111aa 0x155c2a9837f141e)))) (q (q (q (w 0x22bc37b86e10d56 0x206c41b88290d12 0x643ee8a7a803b 0x28e3668162807f) (w 0x1644245898508b9 0x21c451388c71872 0x232437a88850f42 0x1f1440d8837115e)) (q (w 0x69403c8d2d0e36 0x1922063c0690e32 0xacc750866b0dd2 0x294444b8855093a) (w 0x69436a88c519d2 0x6642458d688333 0x69403c80c700a6 0x1a2401f88cb0146))) (q (q (w 0x206c41b88d50032 0x234201fc0690e32 0x1a24466803f037a 0xfe00088d50032) (w 0x16943578553141d 0x1f44466801d0c56 0x20dc34489911052 0x7645782c51036)) (q (w 0xd7c4dc84d50ce1 0x1b4a029c16102a6 0x340c6cd40a38daa 0x215477882b31bde) (w 0x23146748a51112e 0x28c39181a500f2 0x69403c88cb0daa 0x233c2ac801d00a6))))) (q (q (q (q (w 0x268441788290bce 0x16743bf876f119a 0x206c41b8689007e 0x1c6445788d50032) (w 0x42200ec00100d2 0x23443028deb0c4a 0xfc3bf88cf003a 0x206c203882914de)) (q (w 0x1b5400088cd115e 0x6646a80190d12 0x7643887a11109 0x225a01fca5908bd) (w 0x6411040538c02 0x31e00c8d108147 0x1262084c7190349 0x6662458b3f106a))) (q (q (w 0x270403487c5081d 0x24cc53941bb918a 0x3a2443842078032 0x1ebc25b810f0533) (w 0x35426a85430e1e 0x16446e88d590106 0x3c4678163118a 0x22bc46489191382)) (q (w 0x662150c0690f8a 0x31fc00542a79266 0x226c20d88c708f2 0xe5c036805f144e) (w 0x7141a980c510e2 0x118c14d80a710aa 0x18944b888851a9e 0x178449988d706d2)))) (q (q (q (w 0x232c15082a711a2 0x1c643e2871b040e 0x34b403c880d106e 0x24644e0881b00d2) (w 0x23240b180c7119e 0x233446a88af0032 0x2b0a00cc0a30002 0x65447240a3960e)) (q (w 0x84463813b014f 0x1a43dc8a19018f 0x31a09dc021118e 0x109c32a420787fa) (w 0x8a466b42a78c4e 0x23941ff81950232 0x20bc03487a5040e 0x8446384af1342))) (q (q (w 0x81c5f288c4840f 0x150c4a7853707ea 0x1854561849d1d42 0x8a601080690f8a) (w 0x1f1429b8207129d 0x81c06342d980d2 0x8446387291762 0x67a063c0690f72)) (q (w 0x29e2103c8cb0056 0x33c33642f3931a 0x2044688897091e 0x1e4466d85df0bc2) (w 0x129417985490a8e 0x1e41d683b30776 0xe3c1a887df19be 0x2314103889b0236)))))) (q (q (q (q (q (w 0x20a43dc87c5018e 0x58c40d80691342 0x338400088cd1192 0x8446388d51196) (w 0x302c11240c78032 0xadc1a381f309ce 0xcf440a81d90066 0x67c2318c210062)) (q (w 0x41c0ca889b19ae 0x1a447287df0f4a 0x338462c88cd0356 0x3c4c46288c71196) (w 0x64000861d0042 0x225c04a8a608063 0x22bc09381db03ca 0x844638ce1119a))) (q (q (w 0x64103889b003e 0x2932019c3ad0002 0x233c44b807903ca 0x123c54f885708be) (w 0x9dc15388ce819f 0x6f426b87910d9a 0x33c46880350bc2 0xeb41d98cdf0066)) (q (w 0x20a43dc87150eba 0x34b43ef87d1101a 0x22bc40d80691342 0x23544658ce1119a) (w 0x226c0638021118e 0x400c8031040e 0x1ca409d82d88063 0x233446388c902c6)))) (q (q (q (w 0x400c8021118a 0xd63bf86728067 0x268441786cd0442 0x3c4c019856900b2) (w 0x187400088d50042 0x152019c0310032 0x1874463817d0a86 0x6401080330062)) (q (w 0x195a063cd1100b3 0x235c64786250152 0x6ac3c588551396 0x12941fd847c8153) (w 0x15d44a7853707ae 0x1a43e2859b0a86 0x60c46b8c8f00aa 0x31c46780a90142))) (q (q (w 0x16411488d10bc2 0x23240b1881b101a 0x235401088c70356 0x446680190c3a) (w 0x16601984450062 0xcc02c856900a9 0x6600c861d0062 0x7641598bcb1c35)) (q (w 0x17c47c28acf0982 0x356c28183e08063 0x2ca018c5f10062 0xd147044033810e) (w 0x2a661281d880b3 0x3bc40ec40b38bfa 0x40433540c78ea6 0x4ee1a582d0819f))))) (q (q (q (q (w 0x72a0c1c5df02f5 0x222a0cacd5b0566 0x170401841bd8692 0x1fa40db40318d82) (w 0x6de2f882b30be6 0x33720e5c20905b9 0x21e20f9c5a90f66 0x81e2888b290436)) (q (w 0x38440ac81cb0639 0x10d40c641cb8596 0x896281897a8437 0x8a600f8c9d0015) (w 0x137452c84330a4d 0x233a13bca2d15be 0x319463142a79316 0x135c25a42b388c2))) (q (q (w 0x245215bc67d0cf2 0xb7647b82d98fba 0x81c0f086390f95 0x19e473e82f70e16) (w 0x2fc42d98259046a 0xd5c41788270596 0x81e3df810d1342 0x393460787ff0115)) (q (w 0x22e384870f0e42 0x1eac1c2846d056d 0x39f400182f70f0a 0x16cc12c82350cf2) (w 0xd5c41382cb17e2 0x1a438c87ad1342 0xe3df81170226 0x25624780951835)))) (q (q (q (w 0x34c17782d30349 0x26f44ed87bf0e32 0xf6c2aa423580d2 0x59c2258b1f0ffe) (w 0xb340ed8ce50e1e 0x14a400f80c114ae 0x2684417881b0fa2 0x1e457c80e504f2)) (q (w 0x22e445d87890196 0x2e041de4259888a 0xb4e08d81170226 0xbce16682c31489) (w 0x1c543c4831d010a 0x1c342f742f79342 0x1d643f7804304ae 0xc060898117032e))) (q (q (w 0x20c0d28045185d 0xe5c08d8698808b 0x35840d98a5e8107 0xc1628682248367) (w 0xcde312855b1095 0x221219ec8311565 0x7bc44b43478e8a 0x926124889683df)) (q (w 0x225a04cc099112d 0x9e404d41fb83f6 0xac615888968137 0x225a15cc2790571) (w 0x7e444b4247848e 0xa3e147889683f3 0x27a146c28d112d 0x25c44b409f84f2)))))))) (q (q (q (q (q (q (q (w 0xa2e1458896812f 0x225a046c08d112d 0xabc44b41f183e2 0xaae1558896855f) (w 0x225a144c289112d 0x1f3c44b43539446 0xd7e533889686bb 0x225a1b0ca69112d)) (q (w 0x9e44b4437d98ae 0xe3e13c8ca08713 0x225a1c8c2791951 0x351c44b439598ea) (w 0xe765b488968737 0x225a1d7cd15112d 0x33f444b43b19a6a 0xede6f788968767))) (q (q (w 0x225a1e1cddf112d 0x9e415d43c587d6 0xf3e13c8e1a8577 0x225a1ebce0f112d) (w 0x9e44d543dd9de2 0xfae775889687c3 0x29aa1f6cf75112d 0x317c44b43f784f2)) (q (w 0xffe783889687f7 0x225a200c669112d 0x3c6c44b440f911a 0xe0e1c188968823) (w 0x6a210c27915e9 0x9e45b7401b84f2 0x10966b288968847 0x3982213cead112d)))) (q (q (q (w 0x35d444b442d84f2 0xb961728896885f 0x225a219cc73112d 0x27dc44b40ad815a) (w 0x10e64128896886b 0x225a21dcc69112d 0x148c44b43a38746 0x112e7058896888f)) (q (w 0x225a100c2790401 0x2ecc44b444f9442 0x11562c7889688a7 0x225a22bc9b7112d) (w 0x9e43a84459968e 0x9613c802488b7 0x225a232c5d7112d 0x10fc44b446d9a7e))) (q (q (w 0x11ce4768896887f 0x225a23ac2790a35 0x7dc44b447d8d7e 0x11fe64c889683ef) (w 0x225a244cb23112d 0x73c44b415782ae 0x12465038896839f 0x225a249c801112d)) (q (w 0x3fc44b43f187e2 0x996132889681ff 0x225a055c2790155 0x30a444b40c18182) (w 0x96e12d889684f3 0x225a1e9c3d3112d 0x65444b425984b2 0x25604a8896832b))))) (q (q (q (q (w 0x225a063c0c7112d 0x6f444b40b38166 0xee01d8896837b 0x225a159c2b3112d) (w 0x74c44b41b7836e 0x93e127889683a7 0x231a02bc057112d 0x88453944a18042)) (q (w 0x1eb40088e94894b 0x3232253cbc3024e 0x1474559878b1696 0x12f62888870896f) (w 0x1f6446384c1821a 0x29ea262c2cb1c22 0x231c26084c79232 0x6469687371a3a))) (q (q (w 0x58436e44c1915e 0x1b3446b84a11192 0x130626086c1115e 0x2322265c57900a9) (w 0x133646b8c211016 0x1c12260c4c11a21 0xfd40208ce5001a 0x31245968351095e)) (q (w 0x232c2a4811b02c6 0x1a43e284a10042 0x28446488af088a 0x2392267cce104de) (w 0x2322269c4a10236 0xfb433544d58fba 0xfb631d84810816 0x14cc03c83ad01d1)))) (q (q (q (w 0x1ec43de81a709ea 0x102e3ed87d10e6e 0x1a204ac1210129 0x8419e44d79466) (w 0x136e3ef84a0867b 0x58c46b85490375 0x23220ddc8cb1192 0xc6a270c8cb047a)) (q (w 0x133446544e393a6 0x139e53988ca899b 0x5f2275c6cd0d82 0x2fa276c8cb0a92) (w 0x1e946968737008a 0x9bc49144f180d2 0x13f6265861c89f3 0x231a280c4cb07e1))) (q (q (w 0x9643d645058a12 0x1cdc45e88b70236 0x96646384c11a5a 0x302287c5291b3d) (w 0xb2c2888871021a 0x7c00c84c1115e 0x1c2a12cc2590a2b 0x1f6437986910412)) (q (w 0x15640cd87ad024e 0xc3c46b88cf0efe 0x29bc69687730e6e 0x302104c2cb080e) (w 0xb2c2878209023a 0x7c28a88c704b2 0xa5c00140c18982 0x130446688cb119e)))))) (q (q (q (q (q (w 0x7ac60740038daa 0x2314467862509e2 0x233446588d711a2 0x143c40d880d0fa2) (w 0x30626080c1115e 0x2192001c003115d 0x232c0b188cf040e 0x26841ab830f119a)) (q (w 0x22bc06082cb0982 0x7f43ec40c18006 0x12846968773024e 0x1a240cd86910596) (w 0x16cc33c840714de 0x376416589a106ae 0x16cc09b8f211192 0x233c46688af18b2))) (q (q (w 0x26841ab80c10942 0x1c0447040c18982 0x2a2a08ec903122e 0x1d142b48541072e) (w 0x19f41fa88850946 0x233c3bf8acd1ef2 0x34b438d88d711a2 0x101c53789a106ae)) (q (w 0x22bc16580c10982 0x178c4b841378d86 0xfe405f879508ce 0x156456682950d1e) (w 0x234446288cf0efe 0x29bc18788cd11ae 0x1b0c45784c1080e 0x249428240bf826e)))) (q (q (q (w 0x233446488cf0032 0x30426089a106ae 0x2fe45782cb017e 0x2314464824b119d) (w 0x4de46688d711a2 0x130445782cb10c9 0x844d083570d86 0x620fec0bf03d7)) (q (w 0x7a452142078a02 0x1eec2e484b10416 0x66c14a867d0d22 0x233c3bf85591e26) (w 0xc3c46688d7118a 0xb2c2038a6f105e 0x81c104c9a106ae 0x8425081fd115e))) (q (q (w 0x2fe26080c1017e 0x17d468986531ac1 0x233446888cf0efe 0x34b43ae88af061e) (w 0x101c53789a1105e 0x405fc0bf0982 0x89413785208003 0x57400881ca8183)) (q (w 0x49c08d8bc30f5a 0x2f040608011918e 0x1cdc40d87d10b86 0x2312060cd2d0ee6) (w 0x1f4446580c11032 0x4428488d11036 0x2fc2e185c10002 0x34b43b98737115e))))) (q (q (q (q (w 0x345c26d40018982 0x12842e0812703b6 0x462608d2d0ee6 0x600088af017e) (w 0xb2c0398823053d 0x1c6c45788d1119e 0x626080011a5a 0x88426a40bf9266)) (q (w 0x2fc46588d70002 0x3c4c11084ce8183 0x128446b80010fbe 0x49e05f80c10042) (w 0x11820e5c517049d 0x58c57083f51212 0x6413781cb1192 0x2fc46b80690f8a))) (q (q (w 0x338446581b5024e 0x155c2f641278182 0x162410787df0b42 0x23146108a3b16e2) (w 0x234400c86ad024e 0x128446588d7119e 0x30440d880d0fa2 0x235c03984c1017e)) (q (w 0x2fc45788d1119e 0x147400c40738982 0x259c0e440bf80e6 0x2fc43888af0002) (w 0x30666481c8817f 0x2874093c51d0f15 0x1cc00086150032 0x2efc1924001817e)))) (q (q (q (w 0x11d43208215178e 0x17c42ea845b079e 0xe001893280e7 0x1a8465a83331ce1) (w 0x10942ea81d903b6 0x2fe2f880d90b82 0x1dcc26080031266 0x6400088af1a5a)) (q (w 0x8c40f281b2836b 0x20bc46788cd0efe 0x6ce4d0840714de 0x6d40018eb300e5) (w 0x6400084c1061e 0x444271839e8007 0xc8c43b411190de 0x44405f89fb0ee2))) (q (q (w 0x355c3208bbf118e 0xccc1a686c317ee 0x7643508e7107c6 0x174c21d81db075a) (w 0xc3c2e085d500e6 0x642f880d90982 0x20c00140738002 0x22bc69687731c22)) (q (w 0x20141308364817f 0x10a4410873f045a 0x23343bf82f51d02 0x34b438d88cf0b3a) (w 0x2fc4d08357105e 0x1b5426088af0596 0x2fe49980190d5a 0xc05f8c551565))))))) (q (q (q (q (q (q (w 0x24cc0f580190002 0x1672001c93300e6 0xb2c039c8d50372 0x2fe2608003115e) (w 0x12d206cc4bd118d 0x259c3cb87bf02b2 0xd0425381d1021a 0x66c33e84c50852)) (q (w 0x1dfc46b868f0d22 0x1cdc467859d119a 0x29bc4178d2d0ee6 0xd5c16586ad080e) (w 0x2fc45781119342 0x358205fc4c10006 0x1dfc0d987a90db6 0x101c53788cf0b3a))) (q (q (w 0x6ce45781598596 0x352c67081d30411 0x840d58001061e 0x130400180bf0942) (w 0x13044578159115e 0x142410488c6817f 0x564103811082b3 0x2fc45782cb00e6)) (q (w 0x6ca05fc4c10006 0x2ef205fc0bf0982 0x2f445fe4111826a 0x296401f845d075a) (w 0x56625288ca807f 0x1efa0d9c003017e 0x434a81630106 0x88415040838032)))) (q (q (q (w 0x6cc05f84c10106 0x296457d8c028107 0x46c47288c48367 0x12841878ce1012a) (w 0x6d60008083119a 0x316454a8517007d 0x7944d0882f061e 0x8c4466875900f2)) (q (w 0x44578019036a 0x20c26088cf0006 0x18545318018836b 0x20c0d580bf0002) (w 0x48455f4083836a 0x2c2c46240bf893a 0x118c2388b3517fa 0x48461389a510aa))) (q (q (w 0xccc73882d109ca 0x170466081db196a 0x34b43b985f1061e 0x22bc041801902b2) (w 0x232c26080030002 0x22bc0088082836b 0x9940db4011836a 0x6d4010801119c2)) (q (w 0x20c0018001061e 0x59428240118032 0x33040ed831d0a3a 0x6d618785c10596) (w 0xccc1d68b4d0635 0x1a740b28e7109e6 0x14240ec851d118e 0x6d41118c8b0562))))) (q (q (q (q (w 0x642f8830f0022 0x1ee469687730106 0xc00088af00d2 0x1b7c2d040118982) (w 0x1040ee81e30956 0xa6c465898b0502 0x2cd46aa84631cee 0x66c6b085eb0c46)) (q (w 0x4421182310b62 0x1f443ae871b14de 0x235c40d8d2d080e 0x418788af119e) (w 0x6404184c10006 0xe204845c8003 0x462f8882b159d 0x20e2e085091621))) (q (q (w 0x2fb20b2c0011135 0x4542a28f31187e 0x26841ab8ab9095a 0xaac1e141159232) (w 0xf9c5bc81cd12ea 0x14445c183a900e2 0x231c2868bbf0046 0x1e4442811506be)) (q (w 0x27045478107001e 0x232c3bf81d91232 0x6f435688af119e 0x5946cf82690daa) (w 0x13ac00c80690f8a 0x1f14565838c801f 0x29bc4d0835700d2 0x232a011c4ad080e)))) (q (q (q (w 0x102422e811584ce 0x3c3698019177e 0xfbc60a419b89d6 0x54400588c90986) (w 0x27040d288cb020e 0x66c03c80970f12 0x22bc6968737017a 0x2b320cdc01902ca)) (q (w 0x6d646788d70efe 0x101c53781b791a2 0x3c05e870507ea 0x66c00c84eb02ca) (w 0x10142ab87fe8373 0x1e6c46b81b510aa 0x29bc40d87d11496 0x6940ae89c1080e))) (q (q (w 0x232c4688d2d0e6e 0x231c0dc807904de 0x3c45784450336 0x73c223400f89d6) (w 0x3c49981588337 0x5660778164801f 0x265c063400f801e 0x338462c800b04de)) (q (w 0x840dcc40f0056 0x72e000800f1136 0x248c4cb827903b1 0x207446482271ed2) (w 0x16cc38283f50046 0x338462c88cd04de 0x8e250802b0042 0x73c4918bf5146d)))))) (q (q (q (q (q (w 0x88419081d904f2 0x338413783dd0046 0x72c46780190b7a 0x226c01588af0042) (w 0x114a0e5c001001e 0x316413780c70686 0x352a063c02b19c2 0x840d58ce100ae)) (q (w 0x15e000889b018e 0x131a007c00f0396 0x1424463851d0426 0x81c00c800f115e) (w 0x14241ea40c7801e 0x30f422f8ab3074a 0x72e0638053001e 0x220c0e185091165))) (q (q (w 0x2704665896b0f12 0x72c03c800f1b3e 0x2aca0e5c1650032 0x72c36985091cf2) (w 0x72e063800f0032 0x1d144388a270a09 0x235c4648369110a 0x28da0e7c8cf02c6)) (q (w 0x20dc0e741dd9b5a 0x22bc39b871b0f8a 0x24cc69680691036 0x64063800f0442) (w 0x11e400540c78396 0x3c10380c68397 0x69c4c48b12801f 0x3e0ac800e818f)))) (q (q (q (w 0x22ca0e7c3f51291 0x118c2d3840b178e 0x265c0ec41e3918e 0x22d42a481ce83d7) (w 0x2f9436088c30d9a 0x2efc46384ad03c6 0x22dc45a88c30a92 0x6436683ed0d82)) (q (w 0x121c66141cf801e 0x1c1430f8617078a 0x2f41728345177e 0xbc446441e387da) (w 0x1b341f68bbf118e 0x640de81e300f2 0x232c0e7800f02ca 0x3c00c83ed1566))) (q (q (w 0x2f545c18c44839f 0x269423186030b9e 0x2e840de81cf116e 0x3c0b280190d86) (w 0x9341e28dcc83c7 0x14c38281dd00b6 0x2a02dc00f0d86 0x11740ec840d00b2)) (q (w 0x2efc28184810222 0x16e029800f00b6 0x2f1c46388d9018d 0x1e40f186c3177e) (w 0x73c00c81bd00b6 0x1aec0d440c782ca 0x12040d4c665051a 0x25c06386410632))))) (q (q (q (q (w 0x6f40e7805300b6 0x31e00c800f02ca 0x24c40e386410351 0x122c28485cf00b6) (w 0x14c3618ba1018e 0x640de800f039e 0x45422f405b82ca 0x16c59f8bbf07aa)) (q (w 0x73c029800f0032 0x1204001405382ca 0x73c02d86d300a6 0x2ed407c4003801e) (w 0x1e22029c3a702d6 0x29fc43540c79166 0x1a43c48719021e 0x7344638053018e))) (q (q (w 0x7c6018bc7177e 0x44402c81d880a7 0x14c1d484810366 0xc03c826f0766) (w 0x73c02d86d3037a 0x1a540b2800f0032 0x73c00c805b0da6 0x4d40cd4003801e)) (q (w 0x14e007841103b2 0xbea02dc1cb03b9 0x9740ec40c7897e 0xb8c0638a590222) (w 0x31e68882210592 0xb24029805b0766 0x6405e8d110442 0x3bc0b2800f0006)))) (q (q (q (w 0x4d431e400382ca 0x16e66081d90b82 0x6e207cc48b0361 0x233a08ac021067a) (w 0x45445785010046 0x226c00c81bd001e 0x16a011c0010006 0x6f401181f901fe)) (q (w 0x444d800f0032 0x15c063800a8047 0x88416480530a02 0x8c00c80bd1a22) (w 0x400780031136 0x1e2c11f8c8c8007 0x2212007c1ab1396 0x27d437a88551d82))) (q (q (w 0x101c41b871b00f6 0x23242b08d2d1382 0x22bc001801911ae 0x344427586cd0d82) (w 0x59419688c88047 0x25d460083aa80a7 0x3b4c28b803719a2 0x2f46e5800b023e)) (q (w 0xd2c6708d4b0042 0x13b446b403798b2 0x1b3446484a10d82 0x13f4688802300af) (w 0xe2202dc0190046 0xdac3df82bf020e 0x101c46b89bf052e 0x233446783670e3e))))))))) (q (q (q (q (q (q (q (q (w 0x2344001805b115e 0x31e0b28019017a 0x22bc46781630469 0x88407fc0030002) (w 0x3a6c15181d0822b 0x66e6568a4d0502 0x6a6063805b0229 0x15041d684a309dd)) (q (w 0xfd45da816b0742 0x189419b8613110a 0x231c361829d11ae 0x87c5e080c9003e) (w 0x22bc0d481650b82 0x232c1b388cf11a2 0x1ee420389e714de 0x16c696875d00d2))) (q (q (w 0x16c08a80190006 0x117c0318c7c8193 0x1b0c02941a992ea 0x2212029c0c9018e) (w 0x215476086e915a2 0x1d744578367054a 0x31e00c80031a5a 0x32402d88d100a6)) (q (w 0x24cc06388d080a7 0x14e02d80c900a6 0x20439e81df050d 0xb141c2819b0f0e) (w 0xa5c4de89db059e 0x18a436a8d2d0eba 0x23340018231100a 0x233c0b2807f02fe)))) (q (q (q (w 0x14c468805b115e 0x5840df8250818f 0x120c03688c900c6 0x2f045e386c31706) (w 0x6ac0018019018e 0x338462c816500fe 0x16c2e088cf115e 0x1c7c468406380a6)) (q (w 0x16c45788cf0462 0x5ba063c8d70006 0x145c7698187015e 0x2c08f80f302d6) (w 0x6ac05e801f176a 0x2be62c834b19c2 0x32625084ed1191 0x5ae029806311ae))) (q (q (w 0x5ac057897f11a1 0x235c06388cd1782 0x17042038a6f00c6 0x8c40b2807f0032) (w 0x22bc001805b119e 0x12bc0cd406380a6 0x2b842a48403129e 0xbbc1bf88d11196)) (q (w 0x23240b0882313b6 0x1d7449988d70442 0x101c69689bf13ea 0x233c11884a1119a) (w 0x316400f8144815f 0x316450f800a818f 0x59400c80bd00a6 0x23c28b81a8828b))))) (q (q (q (q (w 0x14c62c8ce1028a 0x22bc03180af0032 0x132c029805b0006 0x14c00c816500fe) (w 0x6942318bf880a7 0x22c40b189a507ea 0x1c6446783671196 0x1b0c275800300d2)) (q (w 0x26c5df870480b7 0x18e05e848f0902 0x19ac03c829b0505 0xfd431180631826) (w 0x23343bf88b1100a 0x20bc696875d003e 0x22bc46782311342 0x13ac00c805302ca))) (q (q (w 0x16c273805b0006 0x3b5c74b86ec803f 0x2c740ec86431f0a 0x2e845fb86c10b82) (w 0x16e2f88bcb0d86 0x1ec14d8e2910a9 0x233c1b38a4d1402 0x76c696875d0006)) (q (w 0x17c445785c11982 0x7c36680638032 0x22cc11c409b80a6 0x2322057c8c7116e) (w 0x3a9c05784450732 0x594001805b0136 0x64029801f0b0a 0x7e029801f00c6)))) (q (q (q (w 0x7e00f81151a22 0xae2031cbfd08b9 0x1ddc24c809b8172 0x2b3c02d8bfd0b82) (w 0x1a542f8819d0e4e 0x1262057c48b14a6 0x58c1fa81a500f2 0xc46783671162)) (q (w 0x7c05780690e32 0x8c00c816500a6 0x26c74240238006 0x2b4c2e087770932) (w 0x1c9c567805b17fa 0x59401185f1033a 0x7c24580190006 0x1a5407f402380a6))) (q (q (w 0x14c00f80191a22 0x19fc615405b8046 0x67417081d915e2 0x640b2802300b6) (w 0x2c3200fc053003e 0x207431183f5090e 0xb240544023900a 0x8c401180c70a2e)) (q (w 0x2f44668037119e 0x123c62c8d4b0042 0x63a01bcce11dce 0x764185806d0fca) (w 0x147c7388bf7178e 0x3b9c01b85f11f0a 0x3384457834b091e 0xc0b28c591a96)))))) (q (q (q (q (q (w 0x7c0d5801900a6 0xe00c801f09fa 0x269200fc22914e5 0xde46580031842) (w 0x14e456880b1141 0x16e00c8509006d 0x239204dc5090031 0x1f44f78871021e)) (q (w 0x26cc4638003118a 0x233401b805b10ce 0x289c2a1829880fb 0x231c01b816302fa) (w 0x1f402d8d2d0e6e 0x16e03e80030b22 0x344403e80030541 0x221202dc05b006e))) (q (q (w 0xc4578ce914fe 0x594077805a80fb 0x1f450e80aa80b7 0x1c6401b88c519d2) (w 0xc02d801900d2 0x232403b88ce806f 0xc00088af19d2 0x232c0538f8880b7)) (q (w 0xc46288671366 0xcba03bc4a1119a 0xda03ec1231a0e 0x2874423407780ee) (w 0xdc00c8077014f 0x640938ce080ef 0x3722057c0370153 0x47c00581d908ae)))) (q (q (q (w 0x1f46868279055e 0x7e41e984170896 0x234403b80210006 0x226c62c834b015e) (w 0x1f600c8001006e 0x63c55180510575 0x75c6d180fb030a 0xd2c0d5832b05d2)) (q (w 0x6400080371136 0x4bc53d405180be 0x41c4578003118a 0x1c646a5800b00a2) (w 0x226c62c8cc500d2 0x234405780770002 0x14601b807d0032 0x9c421b86eb0189))) (q (q (w 0x3ac1d5806b105a 0x145c195851f03b2 0x47c0798997013e 0xc36080510012) (w 0x331403e8d4b0356 0x2bc468807710ea 0xdc44d8c590696 0x26f2028c0190002)) (q (w 0x2c15f805f0936 0x3944194898701f6 0x8c44b981db1092 0x6ac6628051119e) (w 0x22bc6a580af00ee 0x444d8c590696 0xc43389cd00fa 0x14600c803711a2))))) (q (q (q (q (w 0x1a04686409f9a22 0xd2c00180210652 0x234403b8051198a 0x444d8c59015e) (w 0x30203bc0370032 0x76c4b9875514de 0x27c467823100ee 0x1f400188c5115e)) (q (w 0x2344028893311ae 0xdc00c80af014e 0x37c0fb825a806f 0x316405f878a80a3) (w 0x6ea03bc1ab006e 0x231c13589330442 0x231446588cd0a22 0x6428e8003115e))) (q (q (w 0xe4046819480fb 0x143442a800b0752 0x232c0528965177e 0x232411081bd0802) (w 0xc462807d093e 0x64000889b006e 0xe413588c68073 0x231424f88c90442)) (q (w 0x2334001807d1196 0x23600c85090073 0x29d44428a1d10a9 0x234463810f035a) (w 0xe400c8d2d0e6e 0x1f443888c5115e 0x1dfc33b40398006 0x3df446b84d90d82)))) (q (q (q (w 0x1f2c4eb855f08d2 0x291c11087c9134a 0x54c0b186f318a6 0x12e44d8810b02ba) (w 0xf8431b849f080e 0x232c46288af00d2 0x1f4438800319d2 0x1652046c09b0072)) (q (w 0x231c03487190006 0x1f401c808d0137 0xc05288c48073 0x232c01b803110aa) (w 0x1f600c80390006 0x226c00a89a914e5 0x232c03e80030002 0x16a00ac039115e))) (q (q (w 0x56411085c31a22 0x142400ac039002a 0x14740ac809b0032 0x5600c8039002a) (w 0x1b0c0258415119d 0x6ac01b833b0d82 0xe66a580011136 0xe0c47183630015)) (q (w 0x10fc56180c90d9a 0xed401c88d71a96 0x128401b8003118a 0x444d834b119a) (w 0x640d58077017e 0xe601b80151586 0x358414d8ba90b91 0xdc46782a70b66))))))) (q (q (q (q (q (q (w 0x335c2318057115e 0x1a43d288cd076a 0x219c3f5840714de 0x2242508d2d0eba) (w 0xc01c8015118a 0x150c64981468073 0xe47428a1d14a6 0x6ac00c80371586)) (q (w 0x63a01cc0150942 0x2f1c3f280fb00da 0xd2c28f897d0d0a 0x226c0d58c591a96) (w 0xc42f88001002a 0x6401b80390006 0xc58885c11792 0x642f880150042))) (q (q (w 0x2ca018c0370072 0xe6688822103fe 0x344446783fd0391 0x219c4d980391c5a) (w 0xc46284a1119a 0x31645e384950a2e 0x226c0d5861514c6 0x2a401b80310002)) (q (w 0x762001c019002a 0xc170824114ee 0xc430a8a6318b2 0x540d5889b0152) (w 0x601b80010032 0xe47080a510c1 0x5603487b90485 0x200cc35b0001)))) (q (q (q (w 0x1b4400040318d9e 0x244c38f8926806f 0xb540004039923e 0x15e16d80008097) (w 0x202dc3870001 0xdcc00040778492 0x2360ba800080fb 0x204dc1730001)) (q (w 0x5b4000409f82e2 0x2a61ba8000814f 0x2057c1690001 0xddc00040b38d8a) (w 0x30600c823a8173 0x2062c019046d 0xdbc00040c7840a 0x3ae09e80008193))) (q (q (w 0x207fc2470001 0xb7c000410b86e2 0x47e1b68000822b 0x2091c38b0001) (w 0xd4c00041279456 0x4f650a8000825f 0x20a2c01919d9 0x32ac0004147979e)) (q (w 0x56669c800082a7 0x20aeccf10001 0x379c00041619a86 0x596706800082c7) (w 0x20b4ce070001 0xf5c000416b8b2e 0x59e00c816682db 0x20b7c3eb0001))))) (q (q (q (q (w 0x34cc0004171848a 0x5d61fb800082e7 0x20becf810001 0x2b4000417f9386) (w 0x61e5448000815b 0x2032c0650001 0x2894000406180c2 0x6562278000831f)) (q (w 0x1d8a0cdc4730001 0x4fc000419d8032 0x6b623f8000827f 0x20abc1570001) (w 0x3dbc00041b38926 0x6ee40980008373 0x2024c0190091 0x282400040918122))) (q (q (w 0x6600c83008003 0x19620dec36103b1 0x203431482571842 0x343c33e41bf9036) (w 0x34e08980d301aa 0x64206ac1bf0289 0x46c5e1831d00f2 0x9ea0a2c7730e6e)) (q (w 0x69204cc7f90132 0x7bc030419180f2 0x37a433b41bf8692 0x2a6a0e3cd0f115a) (w 0x1c3ea872b1302 0x229438f88ac8393 0x219c4b781368397 0x77e3448944839f)))) (q (q (q (w 0x20a446888d7119a 0x73a0f1c81b11aa 0x2cc0f141f78062 0x7e6137845c83c7) (w 0x171a029cd8700a5 0x31a0fec22700ee 0x2cc0e741ff83c6 0x27c43c442058062)) (q (w 0xf608d803c840f 0x45c23d846b02cd 0x6943c4885b01a2 0xfd4159807904de) (w 0x1c7c5668227008e 0x23dc47c88ff0b66 0x34b439b88a111f6 0x11e018886712de))) (q (q (w 0x1f740b3c51110fd 0x82669687371332 0x17ac672852f0ffd 0x1f4448d85b30196) (w 0x27f418e420b9036 0x22c1fa81e9138a 0x202c231847708ba 0xf2c29e82270416)) (q (w 0x1e40cb8a37075a 0x1dcc0cd84450412 0x1fac40d87d11a5a 0x57c0ad803110ce) (w 0x7e4428408b808e 0x202c73283f508c6 0x229c68788ad159a 0x206c3e882d90116)))))) (q (q (q (q (q (w 0x11c018886712de 0xb4c3f88b328117 0x1f74490415b9cfa 0x59a045c0470116) (w 0x68c3ee88ad021a 0x11c69687370116 0x231c01e85fe8117 0x7fc01b80470116)) (q (w 0x122023c0c70166 0x114019808b9406 0x246c4748b630b66 0xc449088ff122a) (w 0x1a43d28d2d0e6e 0x3120b3c86712de 0x4cc12b89eb0e9e 0x1c7c3128a3b0aa6))) (q (q (w 0x23e40268c0f008a 0x1cdc46d88fb11ee 0x206c40687d11a5a 0x59a026c0690f4a) (w 0x206c02987d103e6 0xdc0598047018e 0x3161be8bc6808f 0x338406284d31189)) (q (w 0x226c0ff88cd18b2 0xeb43ef40c5808e 0x23140cd826f146e 0x3144668ce109a6) (w 0xdc02384a11136 0x10cc64540479196 0x2cc53940c582ae 0xeb42684133806e)))) (q (q (q (w 0x4ce09988ca82af 0x11e023809519c2 0xcc2b984b30091 0x23143bf88cf10d2) (w 0x25bc696873711ae 0x16cc045403390ce 0x25bc48a891b16c6 0x34b439b886910ce)) (q (w 0x232401980c68117 0x11c01b80b31136 0x14b406340958062 0x2314034811b0f72) (w 0x128444d88cd1192 0x11e01b8047012a 0x11c4658099033d 0x234438088da812b))) (q (q (w 0x11450180d482cf 0x1cdc46283fd0326 0x25bc03487a51a5a 0xc9c00688d110ce) (w 0x11608e8167055a 0x3564708f29181d 0x23344628b1511a9 0x234402284a1119e)) (q (w 0x216a022c8670fd6 0x28fa08ec8db014a 0x1c0c3ca82930952 0x21a45798a030e1e) (w 0x47446283fd12a6 0x1f4469687370006 0xac40b140039036 0x47609f83b10392))))) (q (q (q (q (w 0x37c028800d0005 0x11446a805119c2 0x2540188047006e 0x21c1dc88028007) (w 0x128450188690092 0x265470f88dd0e52 0xc48088f51206 0x34b4433873712de)) (q (w 0x31c01b8031012a 0x3601888ce8007 0x1e241d680cb0075 0xcac0ed81070f76) (w 0x7640b1834500c2 0x6fc050826f02de 0x1f445f788d68077 0xee059803b1036))) (q (q (w 0xe8c05c83c50fc9 0x7640ee816301fe 0x2f40df826f02de 0x234401d88c8808b) (w 0x36466800d0062 0x338201dc26f02dd 0x442028c021008a 0x32e2043c3a90902)) (q (w 0x25604b8bbf0902 0xa3c0ec834500c1 0x1f2a088c1bf01d6 0x14409fc0b31e52) (w 0xdc02380030062 0x18c2c9845e82cf 0x2f404a800a82df 0x2efc04381d8812b)))) (q (q (q (w 0x21e0df809500b2 0x3204ac5b302dd 0x60c7934087810e 0xcc405c81db051a) (w 0x1e240d2810702a2 0x6e403c8d2d0e6e 0x8c04a8227012e 0x2f401889a508c6)) (q (w 0x219c3f5800d0166 0x59c05982dd010e 0x11c001803100a2 0x6b2006c8cb006e) (w 0x23c2011c0eb0376 0x13447f405184d6 0x21e3ee88e8809b 0x33dc1ef83b90115))) (q (q (w 0x25bc2d9808708de 0x1f4406a804d10ce 0x234405982dd1036 0x136018800d006e) (w 0x1914037899b0885 0x1645df81d9092a 0x4840ca841d0016 0x6fc46d80a510b6)) (q (w 0x2cc0434059823a 0x122037c03100b2 0x1261fe85b308a2 0x4fc1fe8a0305b2) (w 0x1cdc02c806f10d2 0x25bc03487a51a5a 0x166059803110ce 0x236c47b826b11d5)))))))) (q (q (q (q (q (w 0x146028890c80df 0x12448a854d11dd 0x21a402883fd1406 0x25bc02c806f010e) (w 0x1a443387370f4a 0x13405980311a5a 0x340238003006e 0x12b41fe86f08007)) (q (w 0x233446488c5076a 0x122023c4a1119e 0x1c643d2896f10d2 0x23740348a0310ce) (w 0x240447a89031c3e 0xc400680470006 0x233a001c0c7006e 0x1c7c47c400d867e))) (q (q (w 0xd2023c8f711fe 0x219c3f58bdd075a 0xd611388cf0072 0x69c4b58347072d) (w 0x233c0e5803500f2 0x234402380690e32 0xc405982270006 0xa2c0674035806e)) (q (w 0xc401a848b0332 0x3201ac0b30006 0xd4433896f044e 0x23ea006c0370062) (w 0xafc0394035808e 0x18141bc80398172 0xc400680b3008f 0x2eec51a88d6809b)))) (q (q (q (w 0xf1c5fe8be50a16 0xcc46440518916 0x31415880511136 0x3446a804d0166) (w 0x3601b80030062 0x1a438c80b1118d 0x3600680c68067 0xa454b404d8152)) (q (w 0xa60cd853d146e 0xa403c810900d1 0x13400681510062 0xdc0fb8051806e) (w 0x1e840bb40598166 0xb1c15883970406 0x1e41db8a971246 0x54400187bf034a))) (q (q (w 0x14402c80690e32 0x36006804d006e 0x13610e82171079 0x1a438c87ad1135) (w 0x340634051918e 0x233438f88d6801b 0x16611388cf11a2 0x122c55f828b01f1)) (q (w 0xc400781ab00b2 0xc4202cc003001a 0xdc02c802904de 0xa60188003001a) (w 0x1543a285ab14b9 0x31a02ac0210356 0x2fc3fa40298052 0xa410240598356))))) (q (q (q (q (w 0xc0068059006e 0x1424001400d818e 0x1f7a037c00d0053 0x66c463803302ae) (w 0xc403780371136 0x1440cb801480df 0xdc28488c70066 0x31c0378003001a)) (q (w 0x36001800d096e 0x6841c683fd13b1 0x221412f88d6802b 0x1be46788c51192) (w 0x31c039c3790c09 0x32dc07b80f0810f 0x4a40f7828f06b2 0xc3a2842f02fa))) (q (q (w 0x3404c81ad01fe 0x69c08381468117 0x22c0ee8079051e 0xdc07f810b035a) (w 0x26401880690e32 0x2cc0438039001a 0x76201cc031018e 0x32dc0f780f10606)) (q (w 0x774083842f02fa 0x25ac0aa80790f7e 0x3fc08581ad006a 0xc404c822701d6) (w 0xe40598885006e 0x2e201ac00d018e 0xe605980c700e6 0x31c0598035008d)))) (q (q (w 0x14240ee40358062 0x26400180ff0222 0x144c0824047801a 0x27a4056800b068a) (w 0x77403c81a7020e 0x31c03487190132 0x142402380b902e6 0x6fc01880370006)) (q (w 0x4ba039c00d006a 0x6fc05c807311e6 0xc2848045008e 0x3401a8031006e) (w 0x8b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936696433977102327948),(1,15436873774),(2,70730683825116388485349511),(6,15436529710),(7,139103322103841),(8,5111783787106199814665387959042215),(10,7018337715371194147915092969775130),(12,3911173644627768205335),(13,126455045496879),(14,132506250870808),(15,623991603198946682674336243744),(16,1761313),(17,1121496924006006830),(18,69823804979453883109933103),(19,871585958248666644077842006032),(20,136904634458158),(21,1008920128266493985),(22,517963990765641781),(23,123153691680859),(24,235),(25,117659958247438),(26,74962256289204113500389408),(27,219),(28,9150666053125313740954),(29,113811064496174),(30,67707889642668919162855456),(31,7261726632733512506316498951528486),(34,72544035611494646611820576),(35,75264266383184937151193134),(36,60154341418833614508570172600891883530),(37,12282405043),(38,93469830881326),(40,117659958247450),(41,623994323392716794022311936032),(42,74962034905763281720549409),(43,12148170899),(44,132506251018273),(45,12685058205),(46,47832447057934),(48,136901547188390),(49,76171219020335036124225678),(50,1135044007577411756),(52,428),(55,9298212975323011842074),(59,15771983918),(62,1466523),(63,113811735674913),(65,75264524655623515628224627),(70,14698111115),(72,6678442016945235763340),(74,59488064575352934304170806822050816103),(75,113809051181102),(76,113811735502894),(77,14698111123),(79,14698127515),(81,1085491219147202593),(83,10537361547),(84,1400987),(85,1080943080708104206),(87,10537361555),(89,253),(90,1013423727491358865),(91,1013423726149107745),(92,103366039781530),(93,63173310847859545213141137),(94,136903090692231),(96,1342130966025822218),(99,114),(100,1548459),(101,517972787932028935),(102,1117021915238023320),(105,111834272426507672301527059),(108,16710811672),(111,1035928528602734689),(114,58830448975883),(116,113812742193227),(117,11611234350),(118,1085460978416574510),(119,15503646766),(124,1085491219147260046),(127,11476754478),(128,1941675),(132,235847391854606),(133,1466539),(138,12282388627),(143,1548467),(144,132503030603822),(145,12684992669),(146,1396163716932059174),(147,101167351931027),(151,113811265773614),(152,117659959230615),(153,1835040),(154,132503030833198),(155,896344759624742164816830513267),(156,15053083657681976754216),(157,623997044324473744874336886899),(158,712787),(160,4612167956919938048017),(161,1121523314097201198),(162,1072109273029487190215083016224),(166,131953543487632),(169,118210788769938),(172,6936795525814429106327),(173,59485386977857125768589656700469043210),(174,6936795525814429106322),(176,15571148966),(177,100617327837352),(178,1040432681274671254),(180,846777897297723539),(181,227),(182,986385086827159598),(184,1085496714423672977),(185,12684951709),(186,1035946124077326383),(188,9150666051479267237934),(189,517972787999858726),(191,10537361542),(195,136905372786857),(199,100617461899414),(200,157239759601690),(204,623996742093032377857737351310),(206,1992482575180009390086),(210,157232310468622),(212,8523350638984000815243),(214,94018043166766),(215,10470162465),(216,1013424279260496014),(217,1062944630352519214),(218,109417084888105854285258826),(219,109417084915129658790273098),(220,100617327558790),(221,136901479989383),(222,810742502336348206),(223,136901479964718),(227,7505115550092952816780514607906870),(231,76171182126845789864575091),(232,222104838832168),(233,5111763977948954719372634825564206),(238,579425459663930110096941596806),(239,13872514559911176052839),(240,13208413748962376736809),(241,136355549855859),(245,824253301084332179),(246,1116992773347008562),(248,127004935774254),(253,127004801294382),(254,623994323614131779301460934702),(256,8486439136439615938607),(259,100061396860942),(269,66498484158208914511577236),(279,1040449725315358862),(286,34760380886610822994444320),(293,896306371617738378730550288463),(294,1085462629361762350),(297,108203325485551235583762470),(311,113809185431598),(315,614091105789585084339478462614),(322,1360113478899384334),(323,1360112928808026126),(324,97318256042030),(325,97318255845422),(326,97317987409966),(327,94019452526638),(328,579421831557904821954267439158),(340,4132304886632550826000),(343,97318121644078),(344,132503030800430),(347,916177787546131378791088799762),(352,1085497268072366281),(361,2878016373708214689802),(363,11437499269896189689875),(371,819754100241612915),(377,284758549830683712087677796358),(379,2332742040212813377453618920423446),(386,1121523315238363278),(388,1058472921126330575),(395,1396146674501828646),(397,1396146674501730326),(398,1396146124410372118),(423,136901614207129),(424,30238314774542),(426,136351858475160),(427,3449203),(430,64685206127272410330783790),(431,103915459821614),(445,30239925518358),(448,3394610782210772672534),(452,8486326530504804843567),(454,12765664862997775466522),(455,8523413684433464639535),(456,69823804979453883109654575),(457,56831271429373137993688161807977685010),(458,1040428282355720238),(461,132503232192558),(462,792727003308638254),(465,7896138809286270738478),(471,101716235460654),(479,30242857880608927872891971993631850528),(480,30830781564451929509257226),(483,614091105900306089425457766568),(486,57494912166266088324436146942078353434),(488,8043735295270669844679),(496,113252852039702),(498,4612194984015260409898),(504,113809922834465),(505,128103306305670),(509,932356186828791854),(511,1085468126920122414),(515,416),(521,9150666051479267647654),(524,66498779238556251163148428),(527,104584701964970586620485665),(528,1035925232282550319),(529,623997044324487282064853745711),(530,1121523315976249390),(531,1040455773166034990),(532,1612345298024603689),(534,8633846428353745231919),(535,7932924208294592069678),(536,623994626251401542333050617880),(538,1085494515199189038),(540,1040445324785672238),(548,104584702257691367991533587),(550,1504246261309063182),(554,932338592495321134),(556,1040455770146414638),(562,8892371099300633321518),(566,1040455770548789294),(574,61057026490673648194641966),(580,1040455772629164078),(584,623997044324487282064853655598),(587,132506252378321),(588,1085491219147604110),(591,123155503603791),(592,704545),(603,16711950369),(612,981902380739747955),(613,1121520016166199329),(614,9298240000220116664352),(619,50583642456138),(623,995415378779332723),(624,67707889196805409227784224),(627,138553499271200),(628,15436669079),(631,188022327492678),(634,1540278906820018198),(636,932341891298631726),(637,9187523502031762809013),(640,1121520016165290017),(664,111829881506892948152139803),(668,1558295504352788506),(678,4612203991214515216463),(698,123709890822301),(706,1121528813870309583),(707,1085481319381712967),(716,43433863675926),(718,1053968764427460658),(726,119861130453107),(736,15705333875),(755,1693419988130259017),(757,58830449360938),(762,108207494967663784778072111),(765,47832447057946),(770,9298276037814301646908),(773,5030634339535196750063513282142342),(795,43433863675930),(805,47834259308566),(808,188022327492633),(811,1657386792527921200),(813,4612231017210795745367),(814,1558295504352829451),(819,1135043461982560371),(842,9187564042676491477199),(847,9298140883638408863804),(850,1135043461982617715),(852,119854485659731),(856,1693419988130267192),(880,1711436585663037500),(887,104576695600647841765367834),(891,563016481593196636),(896,62128917176352),(902,222652312666118),(903,224851335921670),(906,3449143),(908,3514655),(911,4612203994514123972650),(916,517970588104056911),(917,96768164479022),(923,3547423),(928,8043748803868984664179),(929,8265073670418691309601),(930,123708950945945),(940,463901001343385614),(942,3547439),(951,63779392733266),(953,3547447),(954,63228026216470),(956,8043748803866770071667),(957,1085491219147604166),(959,128658296430691),(964,2147663886),(965,10201727009),(966,1117019166458962054),(976,132506251927705),(977,481935193277063182),(978,3514703),(982,1288077325875019802),(988,3514711),(989,517972787932479526),(991,2147696662),(994,3514715),(997,6510313504),(1001,1085496716705276043),(1010,136904768463029),(1011,12618554831199376433222),(1013,3481959),(1015,463901001410535438),(1020,117661637206151),(1022,950359589014364275),(1026,517973337956999210),(1032,623997044287575753677247668339),(1037,413),(1047,3449191),(1054,96768433111086),(1057,72846304045475188767637681),(1058,9298240003512141242424),(1059,136904298430497),(1062,623996742093032377856596476104),(1070,66196068168295132548989075),(1075,424),(1076,1288079526508888075),(1078,117659959230487),(1091,856730677555863171585989828686),(1129,8634058128876406464538),(1137,1053968764359983142),(1160,8043708243432174264352),(1183,14430077081),(1189,7600878292671192629274),(1191,50583642456090),(1192,9298276019114752237646),(1194,9150666051479267770566),(1196,1103481976277581939),(1198,1040445322906222615),(1199,1121528813870309552),(1200,544750442739634438176733528204),(1205,50029926785038),(1206,116562125701262),(1207,3481963),(1214,9298280537012527595635),(1217,27506272499037494252404765),(1223,1013423728900579470),(1226,8634112177563386011744),(1228,1288082823433101326),(1232,420),(1233,1040449725315334286),(1240,3514721),(1244,563016481593065532),(1250,563003285842837578),(1253,1139534414675706009),(1262,70730425516595134570651674),(1266,8855477611153751400601),(1271,123709756219537),(1273,61964384938171274156474513),(1276,5111721883150033868310140299034650),(1281,50032745381907),(1282,66497856869814173953056908),(1291,1504245711217672239),(1294,136904298438801),(1300,16175046832),(1303,1135030266030686301),(1306,68727597850680),(1307,8634058125027579117706),(1310,8264934056631018258465),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,3416435),(1316,1540350933690376214),(1319,13651153631026661179442),(1324,132505379938511),(1327,13208332681418425950255),(1335,3416427),(1339,8892371075658583056529),(1346,13826056343),(1350,13577366650333239574576),(1355,93469629595694),(1356,114363102093451),(1358,9150670557827942711496),(1360,14832722120),(1364,69823509831548701609443443),(1376,1693422187489157224),(1377,16174415905),(1391,1040449725517127830),(1416,9187564043226314358990),(1428,981884784526180375),(1429,66497856833785376934101137),(1432,74961702814824861019668632),(1438,8634058125577939419334),(1439,9298244509316563935374),(1451,130304208887976),(1453,113259563843727),(1455,104584701487576381735493665),(1457,9298212975317508284491),(1458,13577920662914648899632),(1465,75264524642109967228846280),(1466,1558314196654506013),(1474,114852565094406983399596124),(1481,75264635128894884081246356),(1483,64987511238522682488291475),(1487,127008761258150),(1491,1085491220020101280),(1501,136351656902713),(1503,16711868620),(1504,1121523315976560841),(1505,1288077325875019790),(1506,1044962122311319758),(1518,8634058125027579355278),(1521,1044962122311327951),(1522,1035945575999725770),(1529,614091105900292572028834799814),(1534,9298244509318241714379),(1536,1058460275534569670),(1539,136354475983053),(1551,1040449725315375251),(1564,123709487816849),(1565,1121528813870399686),(1580,15033630753),(1587,75264524642109966758838415),(1589,1013430876330262673),(1600,1080992018774810792),(1605,9298244509318241452204),(1606,10470228001),(1610,98416425255046),(1619,1040455773166624934),(1622,31131758528153741401669642),(1624,72543814313632103021019278),(1630,127008760782983),(1632,1121528813870399654),(1635,111230030490288337657126959),(1638,1053963823470960778),(1639,1049465171377447046),(1642,113259361722383),(1648,15033565217),(1652,13824811023),(1653,164378196393990),(1670,8523413693231168536710),(1671,8634112154473641828406),(1681,1121498024323154088),(1686,432),(1701,15033663521),(1711,16108036281),(1726,1085491219280551951),(1732,927841582420713487),(1746,8523413690482456576143),(1748,13356577678601401155626),(1755,9150666051479267508390),(1759,1396163716999208998),(1780,9150404784419448447030),(1819,9298244509318174343337),(1821,41875225666782005104206695762565955729),(1827,8744693534779314937998),(1830,1837537373954220104),(1839,1040445877024596103),(1845,30830781564451929039388678),(1847,827016490425324027076103684110),(1848,1121530463808970936),(1863,891425031574052344718489354278),(1869,222654258888719),(1885,1010267275345448851108805279782),(1895,932356183070220359),(1899,1121528813870096557),(1902,73751411801025943633666201),(1907,1121528812259319953),(1920,981902378725490711),(1927,4888640139939974774716667598012592),(1946,108203104088588605979025455),(1964,9150666051479267893455),(1968,596757829619378413292138127536),(1982,28110587807869520008265734),(1986,1121528813870252205),(1999,1950106471165780006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x45422a831f1021 0xd40598047008a 0xdc00680c70062 0x140402a807e806b) (w 0xc40018037006a 0xa3c0cc4035801a 0x6e4001842f0166 0x116006809901fe)) (q (w 0x774667828b0cd9 0x3404c80ff008a 0x116001848b17e6 0x66414684e90661) (w 0x19b409a81630166 0x2fcc02283ff078e 0xc245800d006e 0xa3435d8060808b))) (q (q (w 0x14645f28f0f17fa 0x2cc245809903ba 0x11e00680030d2a 0x11c04b8b3f06b9) (w 0x122c02280b30052 0xc40068003006a 0x2cc0e780c68053 0xd60188029006e)) (q (w 0xff44348a030091 0x233446788c51192 0x25bc03487a50e32 0xa401b804590ce) (w 0xd406380590062 0x1a8c24b40298006 0xa2406e866b061a 0x3241a280610656)))) (q (q (q (w 0x8c0ec81010216 0x340df800301d6 0xd605480288047 0x2c54c846316c9) (w 0x3404c839d0536 0x5a41998844808f 0xa43028379008e 0xc440d880d0166)) (q (w 0x4dc01a88d5001a 0x219c4b780b3006e 0x11201ac0c70062 0x2cc0d280790332) (w 0xdc06380690e32 0xd402c802902a2 0x77201ac0030062 0xdc28483a30322))) (q (q (w 0xa40a880030132 0xc40348719006a 0xdc09b4045801a 0x2cc433896f008a) (w 0x23400540458062 0xdc46940478136 0xc02280210a02 0xd401481510062)) (q (w 0x9346914045818e 0x69408380790656 0x54403487190f7e 0x164011807d037e) (w 0xc0148035008a 0x1f9c4634003801a 0x1772006c0690f72 0x341d68bdd051e))))) (q (q (q (q (w 0xdc01885c11eb2 0x36a446740238006 0x8e01180c68053 0x231446b83e51191) (w 0x11601b8035919e 0x8c11388d10166 0xc401c80238062 0x1260a7878a8073)) (q (w 0xdea02ac1551191 0x17047ac88c70236 0x11646db81db1136 0x8c01c82bf0006) (w 0x2eea039c0310b82 0x133444d83170a16 0x76c6968773057e 0x1f62e080031b6e))) (q (q (w 0x226a03fc7011195 0x76c03e88c7024a 0xafc00180b31b6e 0x1dcc01b85c10072) (w 0x1f601880731a5a 0xb9c54b82af16b5 0x1f40ea81f1072a 0x8c01c800300e6)) (q (w 0x36dc0ed812480e7 0xc42e08d2d0ee6 0x128401c82bf0006 0x12203ec0731136) (w 0xb9c15780e101ce 0x7541ca83af009a 0xc03981ab00fa 0x8e06380230072)))) (q (q (q (w 0xf24653828f17b9 0x17445ee403980ee 0x3692024c0770e56 0x322c3358049051e) (w 0x3b72024c0eb00ee 0x301c0d885250296 0x117420d83a90d4a 0xa2c14481610cc6)) (q (w 0x32416080390092 0x3fc05980370202 0x1704075846503b2 0x15c001802300ee) (w 0x11940ec8489035a 0x170407580230006 0xac471b404980ee 0x22b4148889c809b))) (q (q (w 0xc34333807480e7 0x1e842ba8355140a 0x2e5a03ac0f71872 0xff424f89c50946) (w 0x235c46588c9118a 0x3fc07b8075119e 0x124059804d03b2 0xb04064803701d6)) (q (w 0x109c0d680230202 0x13603b85c10006 0x156442805500dd 0x1240598037009a) (w 0x1534462404d80ee 0x1d646b88cf1192 0xdc026807d918e 0x42c02480770166)))))) (q (q (q (q (q (w 0x1362a688c88093 0x23541bc81730d3d 0xe02043c003086a 0x2214464813d0aa2) (w 0x226c08d803711ae 0x2e401b80868117 0x21e02480230166 0x4bc2458c9504ed)) (q (w 0xc21388431ec2 0x2745148b2a8133 0xe6c00480e1049a 0xc21a82e703b2) (w 0x23140a088ca813b 0x233c46b88551192 0x7b444d40a581da 0x15c00580a50f42))) (q (q (w 0x47c15f80b3013a 0x12401b8099084e 0xc42e080870006 0x2cc04c80550046) (w 0xc404380370b82 0x1e401940998046 0xc21a81d9049a 0x235c09e8a4e8067)) (q (w 0x46c18e876b148e 0x15c22a81db1136 0x235446382bf0066 0xdc04c88c700ea) (w 0x12401180b3010e 0xdc02640338062 0x338446b81d3118a 0x128402c88cf1a96)))) (q (q (q (w 0x2cc01880330356 0x2a4011c0c70046 0x54436188d28067 0x10e400540498042) (w 0x1bda026c0af014e 0x22b445086250aa2 0x22142fd88a9114e 0x3d64463804d0166)) (q (w 0x8c0a8800311aa 0xdc01885c10066 0x109c0bf806e809b 0x54400183cd118e) (w 0x1c6401b85c10046 0xc402680690f8a 0x22c463404d8166 0xe740bf8c1f010f))) (q (q (w 0xcc05980030872 0x5fc043408b8046 0x10e4059808b1086 0xc019804d0046) (w 0x231a045c0310b82 0x48400584271296 0x54404d808d02da 0xc019804d0046)) (q (w 0x13604580310b82 0x29c005842711a5 0x134059806f015e 0xc01885c10116) (w 0x13e2026c02302a2 0x352c64681af016a 0x8c001843902fe 0x2322037c04d0066))))) (q (q (q (q (w 0x221446b86ef008e 0x124250815102fe 0x17040bc80690f8a 0x8c001806f0062) (w 0x1646704047809a 0x484057839c8093 0x11c02c80491a96 0x31c0198023009a)) (q (w 0x32011c00301de 0x3fc51b8033875a 0x170400180370072 0x1a8c264404780ee) (w 0x12602b830d01e2 0x41c436834f01ea 0xe402380790f12 0x10940ec80c9006e))) (q (q (w 0x3ac00180770b82 0x38c18640398046 0x1f402b84ff0d6e 0x10940ec80b30ba6) (w 0xdc07580770b82 0x11e00180230192 0xc2c5e284f701e1 0x15c02385d10d7a)) (q (w 0x1dc2e0842503b2 0x11e07580030046 0x1dc2e086b70ba5 0xc3454280230006) (w 0x32402b804701ba 0xc2e0842503b2 0x1dc01c802301d6 0x34b47cf8072808f)))) (q (q (q (w 0x1666af85d2809b 0x143407884bb07a2 0x1bc542805880df 0xccc181804d118e) (w 0x15c05981db008e 0x170421281d9006e 0x8c075800300ee 0x39bc43940478072)) (q (w 0x1e9402989991652 0x1a40fe87890e32 0x1e42888c8100ee 0x17743958d0d075a) (w 0xdc01c80470baa 0x170421281ad0166 0xe6001802300ee 0x1a8c1d589f30299))) (q (q (w 0x15c024830d0262 0x86c20d404781ee 0x2ec078845d09be 0x11c1a7814d0262) (w 0x32401b805701ee 0x6b405980ff010e 0x2e7c075842503b2 0xc1403b85c10512)) (q (w 0xc01c828b0046 0xdc01a88d08073 0x1dc11380b30072 0x23ec3128656806b) (w 0x192c25688f911fe 0x206c40680730236 0x231c14d85df075a 0x11b42ea85dd006e))))))) (q (q (q (q (q (q (w 0x2cc0fd8489084e 0xe603b85c10006 0x217471d86a31725 0x316467080f700b6) (w 0x2cc2808bc11a96 0x6ac02b80030046 0xd44688045008f 0x89c0598039035a)) (q (w 0x1dc2e0842503b2 0x2a407580030046 0x2aa44f2812c806b 0xd7c04b800a8073) (w 0x5ac22c815d03b2 0x1062022c003006a 0xfec4b6804f1542 0x256417c86bd0ba2))) (q (q (w 0x2f0422c81730172 0x21c04b8a9702d6 0x5ac01c80450016 0xd400180230166) (w 0x1ff456f4045806e 0x76409180b902b2 0x226a024c3c90286 0x228a026cd2d028a)) (q (w 0x22a445388ad077e 0x1e43c4811b1e02 0x9b40c68ccd1962 0xec059804d0536) (w 0x11640b980b9057e 0x13646380310b82 0x9b441e81db06f5 0x226c2ba886d031a)))) (q (q (q (w 0xafc070804d0e8a 0x2f040ec81730172 0x12401885c108b2 0xdc01a80030046) (w 0x232a004c0450012 0x2cc2848a2f0f96 0x1e410340498046 0x2cc0248086809b)) (q (w 0x25b2004c0370012 0x145c00683ad009a 0x231c2d680f10262 0x2e402d83070092) (w 0x8c022800900ae 0x572004c037006a 0x6cc0e6400d82e6 0x1c40c2818d087a))) (q (q (w 0x8c2888bbf0a12 0x49403940458246 0x76c69687730093 0x38402288c71a1a) (w 0x76409180b9057e 0xc42e08459001a 0xdc01a80030166 0x2cc02a400d8012)) (q (w 0x340048037008b 0x11f415e400d8062 0x6342e88aa1107a 0x2efc096806702a6) (w 0x1af42fb800b0a22 0x122026c0030046 0x1344638d0d03b6 0xbfc17c8d2d0ee6))))) (q (q (q (q (w 0x2e415f805705fa 0xdc00180b300b6 0xc40b581d703aa 0x360048035001a) (w 0x2400680310089 0x307c01c4009806e 0xc42e0803700a2 0x3600481510006)) (q (w 0x2cc018817f00a9 0x260048037001a 0x7ec54b816b1979 0xec13781bc801b) (w 0xe42808ce08073 0xafc02440398046 0x1dcc0ed81730172 0x343402a84a11a5a))) (q (q (w 0x170422c80370072 0x2401080b30062 0xee0018035001a 0x5fc44380151191) (w 0xc401c80690f8a 0x2cc01d8151006e 0x3400484a10042 0x24200ac003006a)) (q (w 0x2c62c8ce100be 0x6ac023850107e2 0x2cc01b80750046 0x3400480150942) (w 0xc42e08003006a 0x5fc4238d4a802b 0xd40068009002a 0x2606380030046)))) (q (q (q (w 0xfa4633895f16e5 0x7647c28135049a 0x31c2e08491030e 0x3600180310166) (w 0x5617f82f91ce1 0x122c46389f91191 0x2772008c5850022 0x23246708a2f1222)) (q (w 0x5440bf80110106 0x322c09080150172 0x7ec00681d70fca 0x30ec0b08491075a) (w 0x17c401885c1006e 0x8c0598009018e 0xe00180ef0006 0x260d581851a95))) (q (q (w 0x363c480190349 0x92c16187af056d 0x46c1698a450e1e 0x8cc17b80d3022e) (w 0x1c7c3dd85e30bca 0x233c2fa877f03ca 0x219c3f588cd11ae 0x101c5238a6f1136)) (q (w 0xc05988d10062 0xc741dd82f28023 0x79438f87bb0bca 0x233446b88cf0bea) (w 0x128400180158236 0x1c5443387eb1136 0x234405980311342 0x1c6400640198022)))))) (q (q (q (q (q (w 0xcd418b400d80d2 0x7840e840238586 0x8cc11585b30e1a 0x1d6400680d3022e) (w 0xd5c43387eb0f12 0x268438a81e50046 0x8cc3878eba806b 0x1d640698117041e)) (q (w 0x26841ab87890fde 0x219c3f581e50b96 0xee1898a348073 0x291419c820f0d61) (w 0xec0118285050e 0x21542c388e28047 0xee03c807b19d2 0x233446a81e5006a))) (q (q (w 0x10452140358006 0x20142f580cb0c5a 0x10ac7be40418eb2 0x67417789b90dc2) (w 0x5c3dd404581b6 0x694072804503ce 0x20dc03487190f12 0x179c4d083570cf2)) (q (w 0x26e2022c81b1052 0x1c3c45182ef1c9a 0x2046c48199033a 0x36c0228079010a) (w 0x37a445386790bce 0x71c4568d0f1156 0x20a41ab8035114a 0xc018881b1342)))) (q (q (q (w 0x231a023c0b30032 0x13608d8049977e 0x268438a81e5063a 0x8446df404f8006) (w 0x172c74783db077a 0x9a028c1e514be 0x9e2318d7d091e 0x117a024c64b0091)) (q (w 0x1e400186cd004e 0x237c773885e804f 0xe2029c08900f6 0x122006c00d0b66) (w 0x16cc33a88610b0e 0x1c3c3f9879900a2 0x13402782cd1d36 0x1ab4327803f0752))) (q (q (w 0x268438a88670fd6 0x224042807903ca 0xe6001807b0102 0x10a401fca450081) (w 0xc6c18e80d705da 0x1eec1ed815b0f7e 0x238447485b31e6a 0x21404480810072)) (q (w 0x1ab432781e5001a 0x268438a88670fd6 0x21ea01cc003001b 0x2f0c08688c70a22) (w 0xe403487190f12 0x1c0a483f28083 0x9d4723815d0186 0x18c335827316ae))))) (q (q (q (q (w 0x217c0ec848f056a 0x22403d805311be 0xc01c804100f2 0x6402380b30062) (w 0x83c38781388073 0x5ec142801707b6 0x123c04a40178f76 0xe601c889a8083)) (q (w 0x1d6410682570551 0xcc22f40478fde 0x224462848f0d9a 0x2b0c050804700f2) (w 0xb0c18d80210c9e 0x46c4d08715063a 0x226c00181e50942 0x2b0c05080468067))) (q (q (w 0xb0c01d80478c9e 0x46c0f2831b063a 0x268438a84a11136 0x6401888cd0006) (w 0x33ac06040198072 0x44c16b40398086 0x233c02088548077 0x1ec020c07919d2)) (q (w 0x4400680348087 0x2cc00188cd0062 0x1043f7400d9136 0x1fac56188cd0142) (w 0x226c018800310ce 0xcc4664011801a 0x4c01f4033801a 0x238c46788d7008e)))) (q (q (q (w 0x36fc01d820d0efe 0x1c5425088cd03ca 0x4401980031342 0x3444d801905d6) (w 0x1fac00a40118166 0x12844d0871510ce 0xc018800d1136 0x4e059801111a2)) (q (w 0x41c46389a31189 0x22403c87bf0f5a 0x3d6200acd2d0e6e 0x1eb44ae4019860a) (w 0xce69687370f7e 0xc00c8cbd0721 0xd602e88c68033 0xa1414382570071))) (q (q (w 0x1c645e180d88073 0x33a43c4810d00d2 0x10b40ae403b8006 0x6240c580fb01e6) (w 0x150c0c088850382 0x331c3028b8506f2 0x235446788d110e2 0x20dc40688d702a2)) (q (w 0x6943c4810d1036 0x231400180690e32 0xc059803b19d2 0xf64735403b8062) (w 0x23fc50b844d10d2 0x1e942e1803716c6 0x45c08980031786 0xfe03487190f12)))))))) (q (q (q (q (q (q (q (w 0x235446786890045 0x1d7440d88290ee6 0xfc08b81131a5a 0x17043c480030846) (w 0x254401188e6807f 0x45c01f88e111d2 0x1dcc3ae87890226 0x108c40d88291a5a)) (q (w 0xec67480030b82 0xc400180b3001a 0x19f418a80388047 0x6456f85b10946) (w 0x46c08b81a5118e 0x1d741ab81070226 0x34b44d087890e32 0xe6304800300d2))) (q (q (w 0xe42e080190069 0xc1411780cc806b 0x1e400680230612 0xee3ba88c88073) (w 0x65c3668039118e 0x8c01a8003002a 0xdc01d403f801a 0x6400a88c7032e)) (q (w 0xc01a803f0b82 0x21f200ac00d0046 0x30043b7893f0d12 0x13741c88a590b62) (w 0x2b7c3bc84310946 0x231c36683c90b0a 0x1e24083810d0236 0x2cc01180150006)))) (q (q (q (w 0x1aa427a4019801a 0x1b3401c83ad118e 0x1ee44d88197004e 0x8c00a80690066) (w 0x1ec03c800d0166 0x221200cc0030032 0x21542568983038a 0x86401240279192)) (q (w 0x231a012cca717c6 0xfd40134033807a 0xdc019849901f2 0x543c4807900f6) (w 0x170401288c70236 0xc00680230032 0x7d4030400d9136 0x1fc46240158692))) (q (q (w 0x27bc438401991a2 0x1e240558075021e 0x640598509118e 0x231400180890062) (w 0x2e418f84128047 0x62c035842d02ca 0x150c0c08885038a 0x235c3028b8506f2)) (q (w 0x41c0a888370166 0x166431b80ab1036 0x231467488cf11aa 0x6401885c10006) (w 0x8c0f1800d0046 0x8e022876e8033 0x1d6a00cc01911a1 0x2e414281510212))))) (q (q (q (q (w 0xa6c15a826319aa 0x25f476b831f12be 0x2c440ed84fb03b2 0x17c466080151876) (w 0x3401885c10166 0x182012c0030032 0x12c0ec81db0692 0x3440728389002e)) (q (w 0x166431b875d020e 0x233c466877f1a5a 0x9e04481bb0d5a 0xcc434882bf0b39) (w 0x34400b81db195a 0x18dc3ae810701ca 0x9c12a8d2d0b32 0x233c466877f11ae))) (q (q (w 0x193c01880890d5a 0x9405988c50006 0xf02012c019001a 0x1e9450b887107b2) (w 0xff43d1815f0f42 0x1541f080690c6e 0x170c46788c900ea 0xdc00180890166)) (q (w 0x231400c81330062 0x9e05988d68033 0xc4467877f0045 0x233446a80270d12) (w 0xc006830f19d2 0x232a00cc0250032 0x139a00fc509003e 0x23244b588850e8a)))) (q (q (q (w 0x1e240878871006e 0x1e24083801f118e 0x8f4465401f817a 0x23245ba8885143a) (w 0x1f142228037027a 0x1ec42a85c300d2 0x1e418288c70006 0x7e46b801f0047)) (q (w 0xdc15f85311191 0x1e240d281070712 0x26841ab80690e32 0x238c7678a8c804b) (w 0x9403c827f04fa 0x23343bf83f50e3e 0xc468801f036e 0x29bc40d880d017a))) (q (q (w 0x7e46788d7080e 0x43c14d813b10e1 0x76c4638789050a 0xc66085850046) (w 0x8e46b8d2d0eba 0x167412a86911959 0xe2400b82bf00ca 0x69408380d102be)) (q (w 0x1a438c86ad0f12 0x233c46b8d2d0eba 0x8c4668043119a 0x7c32780371192) (w 0xc42e080bd0006 0x3400c89a1105e 0xb40ce40178166 0x272c46b8605149e)))))) (q (q (q (q (q (w 0x57c43888850386 0x464087896b095a 0x235446388c909c2 0x1c640d280d1088a) (w 0x26841ab878900d2 0xe3200fc30f006e 0xeb41fa864b032e 0x12b4246898f08ba)) (q (w 0x231c46484e110aa 0x1e403487c5088a 0x3d6400f807b006e 0xc2e180310b82) (w 0x7e00b800d0032 0x6d4014827f0049 0x23443bf82530166 0x20bc46a88cf119a))) (q (q (w 0xc2038a6f1342 0x3400b801f0062 0x1c1e58152803f 0x6400f87f90256) (w 0x2b0446b4007801a 0x2cc5f185df11aa 0x206c41480310b82 0x2dd4328801c803f)) (q (w 0xdc27088c9095a 0x170c22288d7118e 0x1a43e287b90166 0x640038017003e) (w 0x23c0818960803b 0xe24005804b023e 0x2e9c274850b02a2 0xea421e8441034a)))) (q (q (q (w 0x21345f98a9d00f2 0x1e3424581990a0e 0x5d401b87410166 0x1a438c80070006) (w 0x3400c8017003a 0x1fe43c6401f8062 0x8c245860a8047 0xc400f87f9006e)) (q (w 0x640068007003a 0x845244007802e 0x1a43dc889b0236 0x3601b80070942) (w 0x2314250839316bd 0x4643ba401791a2 0x196c2da87e10e1a 0x235405988d70a9a))) (q (q (w 0x197400b88cb096e 0x231446484ad0892 0x1ee43d287190b86 0xdc25080690f8a) (w 0xd2c0304017800e 0x5c40c781d88033 0x15343ba88cf020e 0x352c62c88d714ee)) (q (w 0x128446488c50166 0x16ba00ecac3006e 0x1f1400e849d083e 0xdc46480690f72) (w 0x12840d580171586 0x2322006c00d000e 0x128446688c50e52 0x36003800d006e))))) (q (q (q (q (w 0xd4429c807901d1 0x1200bc0690f8a 0xc42e0838f0126 0x226c08d864b075a) (w 0x23242568ce1001a 0xdc00384a10006 0x29c07e8008800b 0x1d0c00581a900be)) (q (w 0x541a5812702e6 0x338400680050056 0x260038c591a96 0x2cc46b802f1709) (w 0x206c41b8031119e 0x232400488d511a2 0x132c4234009806e 0x5542a8894e802b))) (q (q (w 0x232446b8885095a 0x3400780370942 0xeb4277400f800e 0x128425680690f72) (w 0x121459e401d800e 0x232400e8955074a 0x5401b80310b82 0x26003800d0012)) (q (w 0x5e32583ad002d 0x10843a1805f1479 0x54400b401b8036 0x3444d80130236) (w 0xdc46484ad0012 0x2a009c0070942 0xd2c00c81270036 0x3400180130056)))) (q (q (q (w 0x31646a58ce10012 0x77c46b4013800e 0x234400988d50166 0x2440d8829119a) (w 0x2d7c2a18c6a8013 0x1a43e287b90356 0x3c46480b70942 0xdc003800d0012)) (q (w 0x1f4c0f5800a8013 0x2e62c8d4b02e2 0x3e03487b909dd 0x5cc3a1806d0001) (w 0x3c1d6845f167a 0x397c62c8d4b0356 0x29dc00584a1095a 0x397c01b88c9000a))) (q (q (w 0x240068ac3091e 0x5a000c00718b2 0x54404f88c9095a 0x128444d80110236) (w 0x1c0008d4b001a 0x80400c40058012 0x9a005c48f1dce 0x232401889950cb6)) (q (w 0x2c46a80df006e 0x316400080050056 0x2b0c00684a10006 0x135a000c0070012) (w 0x23243bd84ad07ea 0x2cc42a1856907c6 0x28c00a85af191a 0x6ac561848f0002))))))) (w 0x2400384a10042 0xc7001a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h96 h97 h108 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u81 81),Z1868,Z2693⟩,⟨⟨(R u15 Z314 15),Z3944,(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1151 u55 55),Z2040,(R u125 Z2956 125)⟩,⟨⟨(R Z507 u66 66),Z4135,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1325 82),(R u108 Z2250 108),(R u63 Z3272 63)⟩,⟨Z681,Z1510,Z2376,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R Z2749 u119 119)⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,Z1188,Z2063,Z3004⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1370,(R u108 Z2270 108),Z3385⟩,⟨(R u15 Z746 15),(R u63 (R u15 Z1573 15) 63),(R Z2456 u44 44),Z3683⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R u98 Z1950 98),Z2793⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1236,Z2102,(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u108 Z598 108),(R Z1420 u32 32),(R Z2324 u111 111),Z3493⟩,⟨Z814,(R Z1770 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3737⟩⟩,⟨⟨⟨Z276,Z3913,Z276,Z276⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2901⟩,⟨⟨(R u65 Z440 65),Z4109,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R u98 Z2152 98),(R Z3198 u61 61)⟩,⟨(R u15 Z634 15),Z1455,Z2355,Z3553⟩,⟨Z926,(R u98 Z1826 98),Z2652,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1880,Z2700⟩,⟨⟨(R u15 Z320 15),Z3950,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1156,Z2044,Z2966⟩,⟨⟨(R u15 Z513 15),Z4139,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1332 82),(R u108 Z2255 108),Z3321⟩,⟨Z720,Z1533,(R u63 Z2388 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u34 Z1917 34),Z2757⟩,⟨⟨Z373,Z4046,Z373,Z373⟩,(R Z1208 u32 32),Z2070,(R Z3016 u114 114)⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),Z2276,Z3439⟩,⟨(R u15 Z750 15),(R u98 Z1739 98),(R Z2460 u44 44),Z3691⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z1971,(R Z2802 u114 114)⟩,⟨⟨Z405,(R (R Z4069 u32 32) u96 96),Z405,Z405⟩,Z1247,(R Z2111 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u108 Z609 108),Z1429,Z2332,Z3500⟩,⟨(R (R Z824 u79 79) u96 96),Z1789,(R (R Z2615 u55 55) u59 59),Z3742⟩⟩,⟨⟨⟨Z283,Z3917,Z283,Z283⟩,(R u82 Z1109 82),Z2016,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1286 u81 81),(R u98 Z2161 98),(R u125 Z3211 125)⟩,⟨Z650,(R Z1471 u61 61),Z2359,Z3572⟩,⟨Z937,(R u108 (R u98 Z1836 98) 108),Z2656,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),Z1888,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z332,Z3956,Z332,Z332⟩,(R Z1176 u95 95),Z2051,Z2972⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1344,(R u108 Z2259 108),Z3328⟩,⟨(R u15 Z725 15),Z1545,(R u63 Z2396 63),Z3637⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,Z1038,(R u98 Z1936 98),Z2768⟩,⟨⟨Z382,Z4053,Z382,Z382⟩,Z1215,Z2080,(R Z3093 u59 59)⟩,⟨(R Z561 u79 79),(R (R Z1393 u95 95) u123 123),Z2294,Z3463⟩,⟨(R u15 Z781 15),Z1752,Z2488,Z3716⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1072 u81 81),(R Z1984 u55 55),Z2870⟩,⟨⟨(R u1 Z417 1),(R (R Z4075 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1256 u17 17),(R Z2116 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z618,(R Z1441 u96 96),Z2339,Z3524⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z2630,Z3758⟩⟩,⟨⟨⟨Z293,(R (R Z3925 u32 32) u96 96),Z293,Z293⟩,(R u82 Z1119 82),Z2020,Z2912⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R u18 Z1297 18),(R (R Z2193 u44 44) u59 59),(R u63 Z3236 63)⟩,⟨Z654,(R u125 Z1491 125),Z2364,Z3578⟩,⟨Z950,(R u108 (R u98 Z1840 98) 108),Z2678,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R Z1901 u97 97),(R u125 Z2735 125)⟩,⟨⟨Z345,Z4034,Z345,Z345⟩,(R (R Z1181 u95 95) u119 119),Z2055,(R Z2991 u50 50)⟩,⟨⟨(R u15 Z530 15),Z4160,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1364 u59 59),(R u108 Z2266 108),Z3337⟩,⟨(R u15 Z736 15),(R u63 Z1568 63),(R u63 (R u15 Z2402 15) 63),Z3651⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3874,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1046 u17 17),(R u98 Z1943 98),Z2781⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R Z1229 u96 96),Z2091,(R u108 Z3113 108)⟩,⟨(R Z588 u44 44),Z1403,(R Z2302 u61 61),Z3472⟩,⟨Z790,Z1765,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3722⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3907,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4103,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R u34 Z2134 34),Z3194⟩,⟨(R u15 Z630 15),(R Z1446 u96 96),Z2344,Z3540⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),(R Z2644 u123 123),Z3763⟩⟩,⟨⟨⟨Z300,Z3931,Z300,Z300⟩,Z1129,Z2029,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,(R u82 Z1316 82),(R u108 Z2200 108),(R u63 Z3266 63)⟩,⟨(R Z667 u79 79),Z1500,Z2370,Z3586⟩,⟨Z961,Z1855,Z2682,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3810,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z967 u81 81),Z1872,(R Z2696 u114 114)⟩,⟨⟨(R u15 Z315 15),Z3945,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1153 u55 55),Z2041,Z2958⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),(R u108 Z2252 108),Z3317⟩,⟨Z707,Z1520,Z2378,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u34 Z1910 34),Z2753⟩,⟨⟨Z361,Z4041,Z361,Z361⟩,Z1189,Z2064,Z3007⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,Z1375,(R u108 Z2271 108),Z3392⟩,⟨(R u15 Z747 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2457 u44 44),Z3684⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,Z1955,Z2794⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,Z1239,Z2103,(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u108 Z600 108),Z1423,Z2329,Z3495⟩,⟨Z816,Z1777,Z2594,Z3738⟩⟩,⟨⟨⟨Z277,Z3914,Z277,Z277⟩,(R u82 Z1103 82),Z2011,Z2904⟩,⟨⟨(R u65 Z441 65),Z4110,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R u108 (R u98 Z2154 98) 108),(R Z3199 u61 61)⟩,⟨Z637,Z1464,Z2356,Z3559⟩,⟨Z934,(R u108 (R u98 Z1827 98) 108),Z2653,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z974 18),Z1881,Z2706⟩,⟨⟨Z323,Z3951,Z323,Z323⟩,Z1158,Z2045,Z2968⟩,⟨⟨(R u15 Z517 15),Z4140,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1334 82),(R u108 Z2256 108),Z3323⟩,⟨Z721,Z1534,(R u63 Z2390 63),Z3620⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,Z1027,(R u34 Z1922 34),Z2761⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,Z1211,Z2074,(R Z3017 u114 114)⟩,⟨Z558,(R (R Z1390 u95 95) u123 123),Z2281,Z3445⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u108 Z2472 108),Z3703⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,(R Z1979 u55 55),(R Z2804 u114 114)⟩,⟨⟨Z406,(R (R Z4070 u32 32) u96 96),Z406,Z406⟩,Z1248,(R Z2112 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u108 Z610 108),Z1430,Z2333,Z3505⟩,⟨(R (R Z826 u79 79) u96 96),Z1790,(R (R Z2616 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,(R u82 Z1113 82),Z2017,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2170,(R u125 Z3212 125)⟩,⟨Z651,(R Z1473 u61 61),Z2361,Z3574⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),Z2664,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3831,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z1892,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,Z3959,Z333,Z333⟩,(R (R Z1177 u95 95) u119 119),Z2052,Z2977⟩,⟨⟨(R u15 Z524 15),Z4156,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1349,(R u108 Z2261 108),Z3331⟩,⟨(R u15 Z726 15),Z1546,(R u63 (R u15 Z2398 15) 63),Z3639⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,Z1039,(R u98 Z1937 98),(R Z2776 u50 50)⟩,⟨⟨Z383,Z4054,Z383,Z383⟩,Z1218,Z2083,(R (R Z3094 u44 44) u59 59)⟩,⟨(R Z563 u79 79),Z1394,(R Z2297 u61 61),Z3464⟩,⟨(R u15 Z782 15),Z1754,Z2499,Z3718⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1074 u81 81),Z1985,Z2872⟩,⟨⟨(R u1 Z420 1),(R (R Z4076 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1259 u17 17),Z2117,(R u125 Z3175 125)⟩,⟨(R u15 Z621 15),(R Z1442 u96 96),Z2341,Z3525⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3928,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1120 82),Z2021,Z2922⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,(R u18 Z1299 18),(R (R Z2195 u44 44) u59 59),(R u63 Z3246 63)⟩,⟨Z663,(R u125 Z1492 125),Z2367,Z3579⟩,⟨Z951,(R u98 Z1841 98),Z2679,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R Z1903 u97 97),Z2736⟩,⟨⟨(R Z347 u79 79),(R (R Z4035 u32 32) u96 96),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1182,Z2056,Z2994⟩,⟨⟨(R u15 Z531 15),Z4161,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1366 u59 59),(R u108 Z2267 108),Z3339⟩,⟨(R u15 Z738 15),(R u63 (R u15 Z1569 15) 63),Z2435,Z3670⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,(R Z1048 u17 17),(R u98 Z1944 98),Z2782⟩,⟨⟨Z395,Z4060,Z395,Z395⟩,(R Z1230 u96 96),Z2094,(R u108 Z3117 108)⟩,⟨(R Z590 u44 44),Z1404,(R u125 Z2310 125),Z3488⟩,⟨Z792,Z1766,Z2525,Z3724⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3908,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,(R u34 Z2135 34),Z3195⟩,⟨(R u15 Z631 15),Z1447,Z2345,Z3542⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2645 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3934,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1130,Z2031,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u82 Z1319 82),(R u108 Z2205 108),(R u63 Z3267 63)⟩,⟨(R Z668 u79 79),Z1506,Z2371,Z3589⟩,⟨Z962,Z1860,Z2690,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z969 u81 81),(R Z1874 u33 33),(R Z2697 u114 114)⟩,⟨⟨(R u15 Z317 15),(R (R Z3946 u32 32) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1154 u55 55),Z2042,(R Z2962 u123 123)⟩,⟨⟨(R Z511 u66 66),Z4137,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1329 82),(R u108 Z2253 108),Z3318⟩,⟨Z718,(R Z1526 u32 32),Z2379,Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u34 Z1911 34),Z2755⟩,⟨⟨Z362,Z4044,Z362,Z362⟩,Z1192,Z2065,(R Z3012 u114 114)⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,Z1381,(R u108 Z2273 108),Z3397⟩,⟨(R u15 Z748 15),(R u98 Z1735 98),(R Z2458 u44 44),Z3686⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,Z1958,Z2795⟩,⟨⟨Z403,(R (R Z4067 u32 32) u96 96),Z403,Z403⟩,Z1242,Z2106,(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u108 Z604 108),Z1424,Z2330,Z3496⟩,⟨Z818,Z1778,Z2598,Z3739⟩⟩,⟨⟨⟨Z281,Z3915,Z281,Z281⟩,(R u82 Z1107 82),Z2013,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u81 81),(R u108 (R u98 Z2157 98) 108),(R Z3200 u61 61)⟩,⟨Z638,(R Z1469 u61 61),Z2357,Z3560⟩,⟨Z935,(R u98 Z1828 98),Z2654,Z3784⟩⟩⟩,⟨⟨⟨⟨Z88,Z3826,Z88,Z88⟩,(R u18 Z981 18),Z1882,Z2710⟩,⟨⟨Z329,Z3952,Z329,Z329⟩,Z1161,Z2046,Z2969⟩,⟨⟨(R u15 Z518 15),Z4153,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1337,(R u108 Z2257 108),Z3325⟩,⟨Z722,Z1535,(R u63 (R u15 Z2392 15) 63),Z3632⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,Z1032,(R u34 Z1924 34),Z2762⟩,⟨⟨Z378,Z4049,Z378,Z378⟩,Z1212,Z2076,Z3071⟩,⟨(R Z559 u79 79),(R Z1391 u123 123),Z2283,Z3460⟩,⟨(R u15 Z778 15),Z1746,(R u108 Z2479 108),Z3704⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1069,(R Z1982 u55 55),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z411 1),(R (R Z4073 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1251,(R Z2114 u97 97),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u108 Z611 108),Z1436,Z2335,Z3506⟩,⟨(R (R Z828 u79 79) u96 96),Z1791,(R (R Z2619 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨Z288,Z3923,Z288,Z288⟩,(R u82 Z1114 82),Z2018,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4115,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1290 18),Z2185,(R Z3229 u128 128)⟩,⟨Z652,(R u125 Z1480 125),Z2362,Z3575⟩,⟨(R Z941 u17 17),(R u98 Z1838 98),(R Z2671 u50 50),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z1893,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z336,Z3960,Z336,Z336⟩,(R (R Z1179 u95 95) u119 119),Z2053,Z2978⟩,⟨⟨(R u15 Z525 15),Z4157,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1355,(R u108 Z2262 108),Z3333⟩,⟨(R u15 Z729 15),(R Z1548 u96 96),(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z1043,(R u98 Z1938 98),(R Z2778 u50 50)⟩,⟨⟨Z385,Z4055,Z385,Z385⟩,Z1224,(R Z2086 u33 33),(R (R Z3096 u44 44) u59 59)⟩,⟨(R Z564 u79 79),Z1398,(R Z2299 u61 61),Z3465⟩,⟨(R u15 Z784 15),Z1763,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3719⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3903 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z1991,(R Z2880 u55 55)⟩,⟨⟨(R u1 Z421 1),(R (R Z4077 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,(R u34 Z2122 34),Z3177⟩,⟨(R u15 Z622 15),(R Z1443 u96 96),Z2342,Z3538⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3929,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),Z2025,Z2932⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,(R u18 Z1303 18),(R Z2196 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z664,(R u125 Z1493 125),Z2368,Z3582⟩,⟨Z952,Z1852,Z2680,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),(R Z1904 u97 97),(R u125 Z2744 125)⟩,⟨⟨(R Z348 u79 79),Z4038,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1185,Z2057,Z2995⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,(R Z1367 u59 59),(R u108 Z2268 108),Z3341⟩,⟨(R u15 Z741 15),(R u63 Z1571 63),Z2449,Z3680⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3876,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1948 98),Z2783⟩,⟨⟨Z399,Z4061,Z399,Z399⟩,(R Z1234 u96 96),Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨Z593,Z1414,(R u125 Z2319 125),Z3489⟩,⟨Z795,(R Z1768 u33 33),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨Z244,Z3909,Z244,Z244⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z2897⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1271,(R u108 (R u98 Z2145 98) 108),Z3196⟩,⟨(R u15 Z632 15),Z1452,Z2351,Z3543⟩,⟨Z922,(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3938,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1132,Z2033,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R u82 Z1322 82),Z2211,(R u63 Z3269 63)⟩,⟨(R Z670 u79 79),Z1507,Z2374,Z3591⟩,⟨Z963,Z1866,Z2691,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R Z1875 u33 33),(R Z2699 u114 114)⟩,⟨⟨(R u15 Z318 15),Z3949,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1155 u55 55),Z2043,Z2965⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u82 Z1331 82),(R u108 Z2254 108),Z3319⟩,⟨Z719,Z1532,(R u63 Z2385 63),Z3601⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u34 Z1916 34),Z2756⟩,⟨⟨Z363,Z4045,Z363,Z363⟩,(R Z1203 u32 32),Z2067,(R Z3015 u114 114)⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,(R Z1388 u95 95),(R u108 Z2275 108),Z3399⟩,⟨(R u15 Z749 15),(R u98 Z1736 98),Z2459,Z3688⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1063,Z1962,(R Z2801 u114 114)⟩,⟨⟨Z404,(R (R Z4068 u32 32) u96 96),Z404,Z404⟩,Z1245,Z2109,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u108 Z606 108),Z1428,Z2331,Z3498⟩,⟨Z821,Z1779,Z2604,Z3741⟩⟩,⟨⟨⟨Z282,Z3916,Z282,Z282⟩,(R u82 Z1108 82),Z2014,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1285 u81 81),(R u108 (R u98 Z2158 98) 108),(R Z3201 u61 61)⟩,⟨Z643,(R Z1470 u61 61),Z2358,Z3561⟩,⟨Z936,(R u98 Z1829 98),Z2655,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z1887,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z330,Z3955,Z330,Z330⟩,Z1167,Z2047,Z2971⟩,⟨⟨(R u15 Z519 15),Z4154,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1341,(R u108 Z2258 108),Z3327⟩,⟨Z723,Z1536,(R u63 Z2394 63),Z3635⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,Z1037,(R u98 Z1932 98),Z2767⟩,⟨⟨Z380,(R (R Z4050 u32 32) u96 96),Z380,Z380⟩,Z1214,Z2077,(R (R Z3092 u44 44) u59 59)⟩,⟨(R Z560 u79 79),(R (R Z1392 u95 95) u123 123),Z2285,Z3462⟩,⟨(R u15 Z779 15),Z1751,(R (R Z2485 u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1071 u81 81),(R Z1983 u55 55),Z2859⟩,⟨⟨(R u1 Z414 1),(R (R Z4074 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1254,(R Z2115 u97 97),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z612,Z1440,Z2337,Z3517⟩,⟨(R Z829 u96 96),Z1792,(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z289,Z3924,Z289,Z289⟩,(R u82 Z1115 82),Z2019,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),(R (R Z2191 u44 44) u59 59),(R u63 Z3235 63)⟩,⟨Z653,(R u125 Z1482 125),Z2363,Z3577⟩,⟨Z948,(R u108 (R u98 Z1839 98) 108),(R Z2673 u50 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z1894,(R u125 Z2734 125)⟩,⟨⟨Z342,(R (R Z4019 u32 32) u96 96),Z342,Z342⟩,(R (R Z1180 u95 95) u119 119),Z2054,(R Z2990 u50 50)⟩,⟨⟨(R u15 Z529 15),Z4158,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1363 u59 59),(R u108 Z2265 108),Z3335⟩,⟨(R u15 Z735 15),(R u63 Z1566 63),(R u63 (R u15 Z2401 15) 63),Z3642⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,(R Z1044 u17 17),(R u98 Z1942 98),(R Z2779 u50 50)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1227,(R Z2088 u33 33),(R u108 Z3111 108)⟩,⟨Z565,Z1402,(R Z2300 u61 61),Z3467⟩,⟨(R u15 Z786 15),Z1764,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3906,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z1997,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z423 1),(R (R Z4078 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,(R u34 Z2125 34),Z3193⟩,⟨Z628,(R Z1445 u96 96),Z2343,Z3539⟩,⟨(R u82 Z910 82),Z1799,(R Z2643 u119 119),Z3762⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3930,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1126,Z2028,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,(R u18 Z1306 18),(R u108 Z2198 108),(R u63 Z3265 63)⟩,⟨(R Z666 u79 79),(R Z1494 u95 95),Z2369,Z3585⟩,⟨Z960,Z1854,Z2681,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3845,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),Z1905,(R u125 Z2746 125)⟩,⟨⟨(R Z352 u79 79),Z4039,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1186,Z2059,Z3003⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1369,(R u108 Z2269 108),Z3382⟩,⟨(R u15 Z745 15),(R u63 (R u15 Z1572 15) 63),Z2450,Z3682⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u98 Z1949 98),Z2787⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1235,Z2100,(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u108 Z595 108),(R Z1415 u32 32),(R u125 Z2321 125),Z3491⟩,⟨(R Z803 u32 32),(R Z1769 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩⟩,⟨⟨⟨Z275,Z3912,Z275,Z275⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z2898⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,(R u98 Z2148 98),Z3197⟩,⟨(R u15 Z633 15),Z1453,Z2354,Z3547⟩,⟨Z924,(R u34 Z1812 34),Z2647,Z3769⟩⟩,⟨⟨⟨Z310,Z3939,Z310,Z310⟩,Z1141,Z2039,(R u125 Z2943 125)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨Z671,Z1509,Z2375,Z3594⟩,⟨(R Z964 u81 81),Z1867,Z2692,Z3808⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
