import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 10805829775) (lf 47834058006599) (lf 66528037642343)) (node (node (lf 25840603766799) (lf 136349911810076) (lf 25840603766799) (lf 25840603766799)) (lf 7046897705) (lf 7315529805) (lf 132506990739632)) (node (lf 14161207443) (lf 62125695688749) (lf 6241853525) (lf 3260675)) (node (lf 50029859676187) (lf 12416639143) (lf 123709890977997) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 10625756950164750401552) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 32438747488267) (lf 12322848423038629232654) (lf 134156727894226)) (node (lf 47830836387863) (lf 63225610018867) (lf 12617996333166656897094) (lf 3277079)) (node (lf 120407060603027) (lf 136901614297269) (lf 6510338139) (lf 3457359))) (node (node (node (lf 900812294652502150) (lf 85771570872336) (lf 900812294652502150) (lf 900812294652502150)) (lf 368681) (lf 13490512009) (lf 129758144512202)) (node (node (lf 7600842271574581174406) (lf 1785946) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094009387) (lf 62128917192721) (lf 16443416757)) (node (lf 100615582834823) (lf 837769598330101906) (lf 53332287348761) (lf 3260709)) (node (lf 8043618172539877081226) (lf 12685107379) (lf 106390194929471084095471648) (lf 3539291))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338443943) (lf 129207314784459) (lf 132507057627309)) (node (node (lf 792721505079378060) (lf 123159932829786) (lf 792721505079378060) (lf 792721505079378060)) (lf 26941189316623) (lf 133605361361107) (lf 16443613405)) (node (lf 84628054252200188107210772) (lf 12416622741) (lf 121510733439179) (lf 3359031)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 1892455) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (lf 1318945) (lf 47834057990151) (lf 66527500754985)) (node (node (lf 43432789794827) (lf 113260301500446) (lf 43432789794827) (lf 43432789794827)) (lf 15637749927) (lf 13758980237) (lf 132506990739632)) (node (lf 7748434236364146507923) (lf 11216124826914660876304) (lf 14832804051) (lf 3350935)) (node (lf 32437673615379) (lf 100617327796375) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 1035941177416278150) (lf 1080992019110232232)) (node (node (lf 113811198713999) (lf 128655075131446) (lf 113811198713999) (lf 113811198713999)) (lf 10994520702001000833034) (lf 13893157006) (lf 2007157)) (node (lf 47832446984211) (lf 63225878470707) (lf 118211661586583) (lf 3359007)) (node (lf 102815008776339) (lf 136901614280857) (lf 6376087639) (lf 3342675))) (node (node (node (lf 5033287691) (lf 113259361976336) (lf 5033287691) (lf 5033287691)) (lf 1482921) (lf 50033081294923) (lf 1941613)) (node (node (lf 44532435656719) (lf 1966192) (lf 44532435656719) (lf 44532435656719)) (lf 7315365933) (lf 63228026200147) (lf 70926621024345)) (node (lf 118209782145171) (lf 1482805) (lf 66526963769429) (lf 3211559)) (node (lf 51129237069837) (lf 846779546229620890) (lf 15101296800) (lf 3318163))) (node (node (node (lf 95117487743115) (lf 133051108442136) (lf 95117487743115) (lf 95117487743115)) (lf 127005338427527) (lf 120410416439435) (lf 62129722695761)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 1360113478899384334) (lf 120410953375891) (lf 16376365244)) (node (lf 101715631349911) (lf 1499191) (lf 120960977617098) (lf 3506487)) (node (lf 8117414157133615890572) (lf 1532063) (lf 1612345848116297798) (lf 3539303)))) (node (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (lf 18144022437905) (lf 12027736546106405347334) (lf 13282196222757367775272)) (node (node (lf 43433863536647) (lf 126454441230366) (lf 43433863536647) (lf 43433863536647)) (lf 12416524425) (lf 1062970472097464460) (lf 1666395641519816786)) (node (lf 117108525703317) (lf 132503030849705) (lf 14832803989) (lf 3547567)) (node (lf 50031738740763) (lf 31339772813337) (lf 15101305045) (lf 3162439))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863938201) (lf 5973286983) (lf 59930565173323)) (node (node (lf 96217938911367) (lf 113262180548666) (lf 96217938911367) (lf 96217938911367)) (lf 102815948431499) (lf 53331750412361) (lf 1675405039931916340)) (node (lf 47832446984199) (lf 11289920815357093109778) (lf 118211594469526) (lf 3490079)) (node (lf 120409073901723) (lf 1531963) (lf 6376054815) (lf 3473751))) (node (node (node (lf 10403029131) (lf 131951059927056) (lf 10403029131) (lf 10403029131)) (lf 30239724216359) (lf 50033081278475) (lf 1639371844329504812)) (node (node (lf 82209907429036952849072136) (lf 123159127523406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 63227757748243) (lf 13872528070710125068344)) (node (lf 6715326495144419672198) (lf 4094107701) (lf 66526963769369) (lf 3440943)) (node (lf 121506840682651) (lf 1423171021246464044) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 1277980) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981128999046) (lf 981897982156300426) (lf 62129454063665)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 981902380739747986) (lf 25636634718)) (node (lf 828750302635278484) (lf 30239992635415) (lf 1810525) (lf 3391803)) (node (lf 18144022421519) (lf 102266796621982) (lf 128108608643271) (lf 3342697)))) (node (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (lf 53328528777241) (lf 113812943986823) (lf 132506789404841)) (node (node (lf 87420906365067) (lf 136351119769646) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 43435743043599) (lf 134706483716307)) (node (lf 1237015) (lf 797232803100295312) (lf 48934106587207) (lf 3211535)) (node (lf 87421711769747) (lf 66524279136281) (lf 15101304989) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (lf 1008894837821505688) (lf 5436416009) (lf 1630362445917274154)) (node (node (lf 6420178585566483398790) (lf 128655343566906) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1053937981860438154) (lf 53331750412305) (lf 16443662549)) (node (lf 118207768879251) (lf 133602810945683) (lf 66526426882133) (lf 3277089)) (node (lf 8043492070650799079562) (lf 1414163272303001642) (lf 53332555800609) (lf 3391835))) (node (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (lf 56628540203047) (lf 12175328519691929477130) (lf 15906726093)) (node (node (lf 97317584773263) (lf 119861129461846) (lf 97317584773263) (lf 97317584773263)) (lf 15906349229) (lf 12470512453668838203410) (lf 136905574121656)) (node (lf 1253401) (lf 12685058227) (lf 12765570287955625001034) (lf 3244337)) (node (lf 121506572230797) (lf 103916399599773) (lf 133606435250403) (lf 3228003))) (node (node (node (lf 918828892453707914) (lf 126454307012636) (lf 918828892453707914) (lf 918828892453707914)) (lf 2751782921) (lf 5436448843) (lf 13577380161132188794928)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 11745452175) (lf 1744981) (lf 3162371)) (node (lf 1269787) (lf 1396146124410372118) (lf 53332555767837) (lf 3522875)) (node (lf 10551960966121102950414) (lf 1745097) (lf 1044962122311188646) (lf 3506539))))) (node (node (node (node (node (lf 141838208024582) (lf 3285391) (lf 141838208024582) (lf 141838208024582)) (lf 10671579279) (lf 56630151028807) (lf 62129454243913)) (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 11879653543) (lf 7315628109) (lf 132506990739632)) (node (lf 12013756563) (lf 62125695688745) (lf 7852466261) (lf 3285391)) (node (lf 32437539397651) (lf 12416639127) (lf 15101305051) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 88521357631641) (lf 127007486173319) (lf 136905372803241)) (node (node (lf 113809185431687) (lf 119858981978166) (lf 113809185431687) (lf 113809185431687)) (lf 58827831894059) (lf 13893189830) (lf 134156727894194)) (node (lf 47832447000599) (lf 63225878454323) (lf 12617996333166656897046) (lf 3522841)) (node (lf 102814874558603) (lf 101717107875993) (lf 6510338135) (lf 3490127))) (node (node (node (lf 1138699) (lf 86871082516496) (lf 1138699) (lf 1138699)) (lf 434217) (lf 15638012041) (lf 129758144512170)) (node (node (lf 7600842271574514024582) (lf 1835104) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315234859) (lf 1728595) (lf 1117027414004367540)) (node (lf 118207768879239) (lf 1089973376620331187) (lf 66526426882121) (lf 3309861)) (node (lf 1286173) (lf 12685107371) (lf 106390194929471083827036192) (lf 3178845))) (node (node (node (lf 42333143965709) (lf 123155503644696) (lf 42333143965709) (lf 42333143965709)) (lf 127005875314855) (lf 120410282221707) (lf 1080994218401956012)) (node (node (lf 792721505079378056) (lf 126458467762266) (lf 792721505079378056) (lf 792721505079378056)) (lf 25841409253391) (lf 120410819158163) (lf 15906611389)) (node (lf 84628054252200188107210760) (lf 16443187381) (lf 121510733439131) (lf 3408183)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 57731273482279) (lf 3424615)))) (node (node (node (node (lf 9799024774) (lf 3506545) (lf 9799024774) (lf 9799024774)) (lf 18144022470681) (lf 56630151012359) (lf 66528037642313)) (node (node (lf 43433863536651) (lf 117658348077086) (lf 43433863536651) (lf 43433863536651)) (lf 12416589993) (lf 15906611405) (lf 1990771)) (node (lf 86321931657363) (lf 97318524526737) (lf 16443416787) (lf 3449251)) (node (lf 50029859659795) (lf 12282290327) (lf 14832853197) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 123705863954585) (lf 1035945575462789254) (lf 1117020816129196200)) (node (node (lf 96217938911371) (lf 131953610063926) (lf 96217938911371) (lf 96217938911371)) (lf 10994736874783114616842) (lf 113813011087502) (lf 66528306159701)) (node (lf 30238650327047) (lf 63225610002451) (lf 14430126278) (lf 3408159)) (node (lf 120407194820755) (lf 136901614182553) (lf 6376087631) (lf 3359063))) (node (node (node (lf 2885902347) (lf 119856431841296) (lf 2885902347) (lf 2885902347)) (lf 1482925) (lf 58829174317131) (lf 62129722712141)) (node (node (lf 44533509398543) (lf 1982578) (lf 44533509398543) (lf 44533509398543)) (lf 11879686315) (lf 63227623530515) (lf 66527500640313)) (node (lf 118208171532423) (lf 3825639475) (lf 53332287332377) (lf 3309863)) (node (lf 51131384569883) (lf 1548349) (lf 15101296800) (lf 3375457))) (node (node (node (lf 112709673787531) (lf 136349643374616) (lf 112709673787531) (lf 112709673787531)) (lf 127005875298439) (lf 129206509461643) (lf 62129722695729)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 133605092909203) (lf 15839494332)) (node (lf 101715631349897) (lf 31339772796967) (lf 120960977617050) (lf 3522871)) (node (lf 1302559) (lf 1499311) (lf 1612345848116297766) (lf 3178857)))) (node (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (lf 53328528793625) (lf 12027736550504451858438) (lf 13282196226605859799080)) (node (node (lf 43433863667727) (lf 128653464518686) (lf 43433863667727) (lf 43433863667727)) (lf 15637881001) (lf 1695823) (lf 1666395641519816754)) (node (lf 810733705035423890) (lf 132503030849681) (lf 16443416725) (lf 3383707)) (node (lf 50031738707987) (lf 66524279136309) (lf 123709890928797) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 123705863938193) (lf 7047028807) (lf 59930564976683)) (node (node (lf 113810124955783) (lf 119859250413626) (lf 113810124955783) (lf 113810124955783)) (lf 129205167038635) (lf 62127843434569) (lf 16712114419)) (node (lf 84023517546404981246148614) (lf 133602945179827) (lf 14430027926) (lf 3522847)) (node (lf 120409073868947) (lf 33539064487979) (lf 6375989279) (lf 3490135))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (lf 56628003282983) (lf 58829174300683) (lf 16175177963)) (node (node (lf 79724190736521) (lf 126457662455886) (lf 79724190736521) (lf 79724190736521)) (lf 11879686285) (lf 63228026183699) (lf 13872528070709319761976)) (node (lf 7895918115861830975622) (lf 7852204085) (lf 1794139) (lf 3457327)) (node (lf 86322065875085) (lf 1423171020843745308) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 113260167282716) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 1053955576194228362) (lf 13577380161132188991568)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 97318524477583) (lf 1089988771796639890) (lf 8658034801)) (node (lf 828746454143238280) (lf 1396146674501828646) (lf 53332555817045) (lf 3440955)) (node (lf 17044242358287) (lf 630857) (lf 128108608413863) (lf 3391851)))) (node (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (lf 53328528777233) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 96216999387275) (lf 102266795671606) (lf 96216999387275) (lf 96216999387275)) (lf 32438747504683) (lf 12322848423588720623686) (lf 134706483716275)) (node (lf 17044108140563) (lf 1080961229026328744) (lf 48934106587159) (lf 3244303)) (node (lf 87421711769739) (lf 11511025036863824265240) (lf 14832803997) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (lf 1008894837821505680) (lf 7047159881) (lf 1630361895557480490)) (node (node (lf 7600770206283894702214) (lf 136351925076026) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1053944578930204810) (lf 62127843434513) (lf 16443662517)) (node (lf 87421443301511) (lf 133603213631667) (lf 48934106603545) (lf 3178789)) (node (lf 8043618172539944263826) (lf 1414163272303001626) (lf 53332287299617) (lf 3440987))) (node (node (node (lf 11476885643) (lf 1245208) (lf 11476885643) (lf 11476885643)) (lf 56628003266567) (lf 120410416455883) (lf 15906726061)) (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 120410953392339) (lf 16712106168)) (node (lf 31338296188951) (lf 12148170901) (lf 12765570287955625000986) (lf 3162419)) (node (lf 121506572181645) (lf 12685107373) (lf 15705358563) (lf 3309923))) (node (node (node (lf 918828892453732493) (lf 128653330300956) (lf 918828892453732493) (lf 918828892453732493)) (lf 7046766631) (lf 6241755211) (lf 13577380161131920359472)) (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 5973385299) (lf 3187075)) (node (lf 17044376608787) (lf 12416639155) (lf 12839352759550854397980) (lf 3178813)) (node (lf 10551960965571011592206) (lf 1745101) (lf 127558852591782) (lf 3178861))))) (node (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (lf 10671546511) (lf 56630687899719) (lf 62129454243881)) (node (node (lf 43433863553039) (lf 102265185058846) (lf 43433863553039) (lf 43433863553039)) (lf 12416524455) (lf 14832738507) (lf 16175169712)) (node (lf 14161240211) (lf 62125695688721) (lf 7852499029) (lf 3293443)) (node (lf 32437539397643) (lf 12282388647) (lf 123709890977949) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 88521357631633) (lf 127008023044231) (lf 132506789159081)) (node (node (lf 96217938927759) (lf 123157516910646) (lf 96217938927759) (lf 96217938927759)) (lf 58827026554891) (lf 113813011087502) (lf 134156727763122)) (node (lf 30238650327059) (lf 63225475784723) (lf 12617996333166656798742) (lf 3244315)) (node (lf 120407060603019) (lf 136901614297257) (lf 6510338127) (lf 3539279))) (node (node (node (lf 1812062219) (lf 102264245534736) (lf 1812062219) (lf 1812062219)) (lf 160532187676712) (lf 127556839325832) (lf 129758144315562)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 50033618231379) (lf 2039929)) (node (lf 118209782161559) (lf 1089971177462849682) (lf 48934106505241) (lf 3326245)) (node (lf 33537319477275) (lf 12550824107) (lf 1843420) (lf 3244381))) (node (node (node (lf 9887797121271134789642) (lf 128653061865496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 127004935774343) (lf 129206375243915) (lf 1974385)) (node (node (lf 792721505079361672) (lf 128657491050586) (lf 792721505079361672) (lf 792721505079361672)) (lf 1360113478899417126) (lf 133604958691475) (lf 16376496348)) (node (lf 84122774184073) (lf 12685058197) (lf 121510733373595) (lf 3424567)) (node (lf 8117414157133615939724) (lf 1532087) (lf 57731273252903) (lf 3457383)))) (node (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 18144022470673) (lf 56630687883271) (lf 66528037642281)) (node (node (lf 25840603750407) (lf 119857371365406) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 14832738445) (lf 64329148555315)) (node (lf 117108257235091) (lf 132503030849709) (lf 14295916693) (lf 3482023)) (node (lf 32437673615371) (lf 828762948696850582) (lf 121510733389981) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 123705863954577) (lf 1646665) (lf 1117024664621220008)) (node (node (lf 113810124955787) (lf 136351656640566) (lf 113810124955787) (lf 113810124955787)) (lf 10994736881380184383498) (lf 53331750412365) (lf 66528306159669)) (node (lf 47830836371463) (lf 63225878437907) (lf 118211594469526) (lf 3440927)) (node (lf 102815008776331) (lf 833265998702641304) (lf 6376087583) (lf 3408215))) (node (node (node (lf 5033385995) (lf 123154966773776) (lf 5033385995) (lf 5033385995)) (lf 12081004712) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 44533509529617) (lf 2031736) (lf 44533509529617) (lf 44533509529617)) (lf 12684992683) (lf 63228026216531) (lf 13872528070710125199448)) (node (lf 118209782210711) (lf 4094074931) (lf 66526963769417) (lf 3162411)) (node (lf 51131384602653) (lf 33539064504349) (lf 1843360) (lf 3440993))) (node (node (node (lf 95118293049483) (lf 86871887822876) (lf 95118293049483) (lf 95118293049483)) (lf 819750800968704134) (lf 129207314768011) (lf 62129722499121)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 133605361344659) (lf 134156258083004)) (node (lf 6789122479188201341064) (lf 31339772796951) (lf 120960977551514) (lf 3211577)) (node (lf 18144022454295) (lf 1499295) (lf 1612345848116068390) (lf 3211625)))) (node (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (lf 53328528793617) (lf 118211393167559) (lf 136905372803303)) (node (node (lf 81605370651179753903570950) (lf 131951999451166) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637749897) (lf 44535523139599) (lf 1666395641519685682)) (node (lf 954862087250813074) (lf 132503030833297) (lf 1098999269653364884) (lf 3211529)) (node (lf 50031738707979) (lf 31339772715033) (lf 15101305037) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (lf 123705863905425) (lf 5973352521) (lf 1630362445917470794)) (node (node (lf 113811198697607) (lf 123157785346106) (lf 113811198697607) (lf 113811198697607)) (lf 129204361715851) (lf 44535523123217) (lf 136905641320661)) (node (lf 87421443301523) (lf 102816485367955) (lf 118211594469526) (lf 3178785)) (node (lf 120409073868939) (lf 33539064422427) (lf 1843297) (lf 3539287))) (node (node (node (lf 10403045515) (lf 86871619387416) (lf 10403045515) (lf 10403045515)) (lf 56628540153895) (lf 58829979607051) (lf 132507057873101)) (node (node (lf 97316511015053) (lf 131955220676686) (lf 97316511015053) (lf 97316511015053)) (lf 15906250925) (lf 12470404365078758055954) (lf 136905641238713)) (node (lf 7896026202252887867526) (lf 7852236853) (lf 51133398278171) (lf 3506479)) (node (lf 103914386186389) (lf 103916399665309) (lf 194621209362531) (lf 3539297))) (node (node (node (lf 112711552966797) (lf 119857237147676) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 1053962173263995018) (lf 13577380161132188991536)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 1089990970819895442) (lf 8658034785)) (node (lf 828750302635278472) (lf 1396146674501828630) (lf 53332555817037) (lf 3473723)) (node (lf 10551960966121102983190) (lf 178126521466952) (lf 127558852821190) (lf 3441003)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 53328528744465) (lf 118210990497927) (lf 136904835915945)) (node (node (lf 113809185431691) (lf 1490998) (lf 113809185431691) (lf 113809185431691)) (lf 58827026571307) (lf 12322848423588720623630) (lf 134706483585203)) (node (lf 17044108140551) (lf 1466419) (lf 48934106488855) (lf 3490065)) (node (lf 120407194837147) (lf 11511308765289616048152) (lf 14832738461) (lf 3408207))) (node (node (node (lf 756688309946753158) (lf 3539327) (lf 756688309946753158) (lf 756688309946753158)) (lf 1008894837821472912) (lf 5973286921) (lf 130307900334251)) (node (node (lf 7600842263877932630150) (lf 1687630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 62128917192781) (lf 16712114389)) (node (lf 100615985504407) (lf 133602945163411) (lf 53332287348809) (lf 3195173)) (node (lf 8043618172539944263818) (lf 1414163272302936090) (lf 106390194929471084095537232) (lf 3473755))) (node (node (node (lf 13624369291) (lf 113259898847256) (lf 13624369291) (lf 13624369291)) (lf 10847144907794660253702) (lf 129206509478091) (lf 16175177933)) (node (node (lf 720655664502898824) (lf 131955757547606) (lf 720655664502898824) (lf 720655664502898824)) (lf 1433647) (lf 133605092925651) (lf 16712007864)) (node (lf 48929945346057) (lf 16443154611) (lf 12765570287955624935450) (lf 3277107)) (node (lf 121508719730837) (lf 12685107357) (lf 16242229475) (lf 3342691))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 7315497035) (lf 132507057856689)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 792729753094504590) (lf 6241820755) (lf 3195139)) (node (lf 17044376608779) (lf 101717107957927) (lf 12839366271999003951132) (lf 3244349)) (node (lf 10805829787) (lf 14228750536) (lf 127008761233574) (lf 3244397))))) (node (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 720663361889681550) (lf 56630687948871) (lf 66527500755017)) (node (node (lf 25840603750411) (lf 1294366) (lf 25840603750411) (lf 25840603750411)) (lf 11342766217) (lf 15906480331) (lf 16175136944)) (node (lf 14161436819) (lf 11215841098488869093392) (lf 6241820693) (lf 3326211)) (node (lf 50031738724379) (lf 12282388631) (lf 14832853205) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 123705863954589) (lf 963883583378350214) (lf 136904835670185)) (node (node (lf 113810124972175) (lf 126456051843126) (lf 113810124972175) (lf 113810124972175)) (lf 58827831861259) (lf 13893189774) (lf 133605831098546)) (node (lf 47830836371475) (lf 32439284424723) (lf 12617996332616565440534) (lf 3522845)) (node (lf 120409073885339) (lf 136901614297241) (lf 6510338079) (lf 3277139))) (node (node (node (lf 2885804043) (lf 1179664) (lf 2885804043) (lf 2885804043)) (lf 1417385) (lf 1663051) (lf 129207784521898)) (node (node (lf 26940249612303) (lf 1917034) (lf 26940249612303) (lf 26940249612303)) (lf 7315267629) (lf 63227757764691) (lf 66528305946681)) (node (lf 118208171532435) (lf 1089973376486105234) (lf 66526426882073) (lf 3162407)) (node (lf 51129505521691) (lf 12550824091) (lf 15101296800) (lf 3293533))) (node (node (node (lf 86321394720907) (lf 131951596797976) (lf 86321394720907) (lf 86321394720907)) (lf 127005875364007) (lf 129207314800843) (lf 70926084186217)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 1360113478899417102) (lf 133605361377491) (lf 16376496316)) (node (lf 101715094462613) (lf 16443220149) (lf 120410684874907) (lf 3473719)) (node (lf 8117414155484147122316) (lf 1532079) (lf 56631493189671) (lf 3506535)))) (node (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (lf 53328528793629) (lf 12027664488512367419398) (lf 13282160193960348811304)) (node (node (lf 43432789794823) (lf 123155906297886) (lf 43432789794823) (lf 43432789794823)) (lf 15637815465) (lf 15906480269) (lf 63228563054643)) (node (lf 99516339658901) (lf 97318524493969) (lf 16443482325) (lf 3514795)) (node (lf 50029859659787) (lf 1515577) (lf 14832853149) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521223381137) (lf 5436416071) (lf 1925227)) (node (node (lf 113811198697611) (lf 1523770) (lf 113811198697611) (lf 113811198697611)) (lf 129204361732267) (lf 62127843434573) (lf 1675403390463148084)) (node (lf 47832447049751) (lf 11289920813158069854226) (lf 14430126230) (lf 3473695)) (node (lf 120407194820747) (lf 1116994424628740264) (lf 6376054863) (lf 3424599))) (node (node (node (lf 5033517067) (lf 128652524994576) (lf 5033517067) (lf 5033517067)) (lf 1368103) (lf 58829979639883) (lf 1639370194860736556)) (node (node (lf 82209907429036952849072140) (lf 119860592590926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218155) (lf 50033618214931) (lf 13872528070710125199416)) (node (lf 118209782145159) (lf 7852171315) (lf 53332287234073) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 33539064438813) (lf 1859683) (lf 3473761))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 1035923583082487942) (lf 1053962173398221003) (lf 70926084153425)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 97318524510351) (lf 1089990970954121427) (lf 134156258083004)) (node (lf 720660063086346376) (lf 31339772698647) (lf 120410617757850) (lf 3309881)) (node (lf 18144022454287) (lf 1433759) (lf 1612345298024710182) (lf 3309929)))) (node (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 18143888220177) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 81605370723237347941498886) (lf 1425454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8560118009301034123400) (lf 44535523106831) (lf 1666395090623021106)) (node (lf 954862087519248530) (lf 132503030800529) (lf 1761367) (lf 3326221)) (node (lf 85232590957988797898440714) (lf 66524279136297) (lf 123709890863261) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (lf 725166411895472272) (lf 7047094345) (lf 1630362445917470762)) (node (node (lf 113811198828687) (lf 126456320278586) (lf 113811198828687) (lf 113811198828687)) (lf 837765199746654346) (lf 62128917192783) (lf 136905641320629)) (node (lf 100615582834835) (lf 133603213615283) (lf 53332287348821) (lf 3244321)) (node (lf 6862900449933387776138) (lf 32439015923739) (lf 53332555800657) (lf 3359067))) (node (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (lf 30239724199943) (lf 12175328513094859710474) (lf 132507057873069)) (node (node (lf 88520417992841) (lf 136353267253326) (lf 88520417992841) (lf 88520417992841)) (lf 12684992653) (lf 12470512451469814947858) (lf 16712106216)) (node (lf 7896026205551422750854) (lf 12416622771) (lf 51133398212635) (lf 3522863)) (node (lf 121506572230805) (lf 12685107381) (lf 194621209395299) (lf 3162467))) (node (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541159) (lf 1679437) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 133056342933606) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 1089990970954113170) (lf 8657969249)) (node (lf 828750302635262088) (lf 1396146674501730326) (lf 53332555816989) (lf 3506491)) (node (lf 10551960966121102983182) (lf 1679561) (lf 127558852821158) (lf 3457387)))) (node (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 10625473221738958618640) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 113261912113206) (lf 87420906365063) (lf 87420906365063)) (lf 58827831877675) (lf 12322848423588720590862) (lf 133605898215603)) (node (lf 30238650343447) (lf 32439284441139) (lf 47834326425623) (lf 3522833)) (node (lf 102814874558611) (lf 101717107974297) (lf 8265136760400524181660) (lf 3440975))) (node (node (node (lf 900812294115631238) (lf 83572547584016) (lf 900812294115631238) (lf 900812294115631238)) (lf 1008894837687255184) (lf 15638012103) (lf 130307900137643)) (node (node (lf 7600842271574581174410) (lf 1753174) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288703019) (lf 62128917192777) (lf 16712114357)) (node (lf 118208171548823) (lf 133603213598867) (lf 66526963769431) (lf 3227941)) (node (lf 8043618171440365453450) (lf 1414162721943142426) (lf 106390194929471084095537184) (lf 3490139))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 10847144912192706764806) (lf 113813212455051) (lf 16175177901)) (node (node (lf 792713258540826760) (lf 136353804124246) (lf 792713258540826760) (lf 792713258540826760)) (lf 26941189349391) (lf 118211795902611) (lf 136905574121656)) (node (lf 48932092911641) (lf 12685090997) (lf 12765570287405265141786) (lf 3309875)) (node (lf 6936696433977169445004) (lf 12685058205) (lf 16242262243) (lf 3359079))) (node (node (node (lf 25839664226311) (lf 133051376877596) (lf 25839664226311) (lf 25839664226311)) (lf 7046832169) (lf 6241787981) (lf 16175169768)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 7852433491) (lf 3227907)) (node (lf 32437673631771) (lf 101717107957911) (lf 123709890978005) (lf 3309885)) (node (lf 10805829783) (lf 1630279) (lf 1908841) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225a480c4e70a55 0x126a481c847060a 0x14aa482c4b70b4a 0x20cc3ef490787fe) (w 0x1ca641987289213 0x23fc477855110cd 0x23fe0c881f490cf 0x129a485c0570171)) (q (w 0x209c412490d8152 0x24462ec85f4921f 0x209641288270f99 0x1f2a489c6010d99) (w 0x1bc248ac1f90e52 0x246638789179076 0x24760fc891b8e62 0x1c4e38988310de1))) (q (q (w 0x20cc411491f9046 0x1f2c41988309243 0x24962e189238de2 0x9143c687c90e85) (w 0x247c368492787ea 0x24ae38687e49253 0x247c489492d8bde 0x1d864908760925f)) (q (w 0x18b2490c4670ad1 0x8c25449318512 0xff422f800a9267 0x201249ac4150842) (w 0x19ec41889379066 0x1cca418c6010de2 0x6440fb87338e22 0x190a49cc6f1107a)))) (q (q (q (w 0x20843fe493b8532 0x24f61fa864f0f12 0x202c38ec7d30e39 0x250612c82e4927f) (w 0x20f24a1c6990c81 0x1cba4a2c6f10e22 0x12a24a3c7531012 0x8742e1494987fe)) (q (w 0x50c299494b8982 0x253e0c881f6929b 0x2a4a8c2a305cd 0x20ac3ad4953867e) (w 0x1d6e122832f0e76 0x7e23efc9370fbd 0xd0249bc213023e 0xb3c373495586ae))) (q (q (w 0x8c44614957859a 0x256e2c188c292b3 0x194c33f495d9182 0x258635986a492bf) (w 0x22ba4b1c6530c81 0x188436b496587ba 0x25a61d1816c92cf 0x1e824b5c7d30fa1)) (q (w 0x1f4c3d1496d9012 0x1d923aac7550f47 0x69400547658e16 0x1eda4b8c1a112df) (w 0x1dda3dbc7cb1066 0x20bc3b847778e1e 0x1dde3bb87be92e7 0x1bc24bac41f0945))))) (q (q (q (q (w 0x25143b54837906e 0x16542c883fc928b 0x25e623488bc92ef 0x25ee2c5845b0ad9) (w 0x22fa4bec70d0ea5 0x6ea4bfc8c30b46 0x22fa0ddc1bd0012 0x2a0dec8870b62)) (q (w 0x260e0d58981835e 0x1da24c2c76106ed 0x1cc41bb89878e1e 0x1ebe41387ae9313) (w 0x2636292898b8e5a 0x1cb23d5c8330f55 0x1c44406498f8eca 0x261c1bc49918cf6))) (q (q (w 0x202441c49878e62 0xba43a9c6f10ea6 0x265638887569327 0xff24cbc7af0f3d) (w 0x14fc45649998b16 0x1f2a4cdc8a51142 0x1c3c39847ab8f56 0x1db4416873c8e1f)) (q (w 0x1c0c3ae4731848a 0xfd2381c7410662 0x1c243a2475d8f0a 0x11a42b64709848a) (w 0x267635986da8e8b 0x14ba4cfc5290955 0x2b400549a189d2 0x1acc35149a3917a)))) (q (q (q (w 0x269e2ec8642934b 0x1f2c3cdc8330f35 0x26a641787b89067 0x25dc2e249ab8f5a) (w 0x1b744d7c621135b 0x26ce3f185ec9363 0x23324dac6b30dad 0x25b439749b78de6)) (q (w 0x26ca4ddc49f1373 0x1974342470b8e16 0x230c37a88cc9367 0x1ec649587b0937b) (w 0x2e24dfc13902e5 0x270625484a300b2 0x1e7a4e1c98d03f1 0x133446549c5904e))) (q (q (w 0x18042f649c79182 0x272e2e888929393 0x2736174894703f1 0x273e2ce83e103cd) (w 0x1a1a4e8c4df0a5d 0x20ea4e9c2830512 0x1c34403483b8fa6 0x275630b8444900f)) (q (w 0x275e16682d90c89 0x15ba4ecc4230951 0x209c40849db8986 0x1a023b9c77313bb) (w 0xa2c18c49df8c92 0x278e26d83fc93c3 0x1b4a4f2c2930889 0x51c00549e79046)))))) (q (q (q (q (q (w 0x20ac37c49e98296 0x914001873b13d7 0x27be14e82a513db 0x203a4f8c5510da1) (w 0xbfc34249f3905e 0x27de15182ea93eb 0x1f86407882f0fc1 0x1be637d86f90005)) (q (w 0x1b4a37dc02b0951 0x22623b0c3770ec2 0x15aa407c8bb0546 0x9641bb48998362) (w 0x27ee07e800a93f3 0x1902388c7110ef1 0xe644f847798b9e 0x27f612c85ee93e3))) (q (q (w 0x191a386c70d0ecd 0x12aa4ffc05b00ba 0x1643234a0188ce 0x18044f34a0380ae) (w 0x1304182867a93cf 0x281e3298642940b 0x1ba2504c6a90dc9 0x1b92505c6a90796)) (q (w 0x161c4cc4a0d8ca6 0x1112507c5691333 0x19245044a118bfe 0x1aa43744a098d22) (w 0x6cc2b54a138ae2 0x285e40487f6942b 0xd9c37247758eea 0x1c343f24a198dd6)))) (q (q (q (w 0x1f9619483ba8e1b 0xef250dc2a30c71 0x1dd615186390eea 0x1fca50ec6490dc9) (w 0x287e3b187f3905e 0x1baa510c5d10c75 0x209c3fa4a238c92 0x1a4431a88119022)) (q (w 0x289e38883b8944b 0x17e2514c6170cfd 0x143c3754a2b849e 0x28be2ff85e8945b) (w 0x15ba3cbc82b0f2d 0x4144c04a3188ce 0x1b5a519c5690ada 0x8042e64a358bfe))) (q (q (w 0x28e61cc88cc946f 0x2a51dc4170951 0xfb44434a3d9342 0x290620a8532947f) (w 0x14bc1fe85090b89 0x139c2b74a439482 0x209e41387e2948b 0x129a523c41f0955)) (q (w 0x10541fe4a4980aa 0x29362c083fc9497 0x129a527c1490a5d 0x105425140b7816e) (w 0x268a529c8bd14a3 0x15aa4d1c8bd0166 0x12a445e4a55890a 0x16944bc88c094af))))) (q (q (q (q (w 0xa3c31549798b42 0x22fa52cc67f0d0a 0x108429a4a5b8a5e 0x297e11385ca94bb) (w 0x1712530ca5d0015 0x230445f852f0ac2 0x16942d585af1186 0x13a449a853294c7)) (q (w 0x298c45e852f09b6 0x17142d1895a926b 0x24d649a88bf12fe 0x290c4adc4850b89) (w 0x16a42d088bf1186 0x298c45e89351182 0x221c27489a2926b 0x298e2d085a71182))) (q (q (w 0x231a532c533117d 0xa8c4574a678c8e 0x29ae32288c694d3 0x16bc536c4a31179) (w 0x29be49a8533117e 0x14ba538c50907f9 0x2c0de8a73820a 0x129c01380551306)) (q (w 0x29d64608a6f126a 0x1714526c57f1499 0x221c45f8983083a 0x29d445e85b30b5e) (w 0x227253ac8c114de 0xfa44574a7787da 0x28de51b84a694f3 0x29d42b685b512b9)))) (q (q (q (w 0x129a53ac9351182 0x28dc4434a7b8402 0x29d42d588bd0b5a 0x151c3684a37926a) (w 0x129c531856e94eb 0x169c44384211306 0x22f42d088c1126a 0x25fc53788c30b4a)) (q (w 0x2b44cf4935946e 0x169c44389e912f2 0x24d446185a5117a 0x27a44bc81af0ade) (w 0x24d446185a7110e 0x14ac2b08a5292f3 0x15fc1fe8493082a 0x231a2c0c9790b02))) (q (q (w 0x294e4628a378ba2 0x25e4531c1ff0b99 0x160445e85b3110e 0x298c49a4581926a) (w 0xac2954a6f910e 0x24d42b580fd0016 0x16042b54a7d8b02 0x29fc02e856894ff)) (q (w 0x22f253ec58114fa 0x15444385b3094a 0x18d253fc05d035e 0x7fc2e44a099412) (w 0x11a445e85b3110e 0x16044bc8a7f0ada 0x160653e89350a52 0x221c01185b314ad))))))) (q (q (q (q (q (q (w 0x4042c089e90016 0x160649a8a7d0a52 0x17b44bcc70d06ed 0x230c2d68a6e94fb) (w 0x16062c088c10b42 0x17fc537c6a90dad 0x2a061ab83ac94ff 0x1b5c36d82930c51)) (q (w 0x2a161f788969507 0x16040de81ff1269 0x24d650b8638837b 0x1732543c2050951) (w 0x6f62c0897f037a 0x1d5a2c0c97d05cd 0x27ac3c247579322 0x27b23c2c3f50006))) (q (q (w 0x1baa18fc31f064e 0x13042e1497f8796 0x27ae02e84aa9323 0x14ba405c7d31015) (w 0x11842b64a8989ce 0x143c3504a8b8b16 0x2a3e270856b151b 0x1ba2548c4670945)) (q (w 0x189c36b4a938b06 0x1b5c14986da952b 0x1c0e3818244952f 0x2a660a4814f0015) (w 0x7d252aca550add 0x1a9a54dc5b10242 0x20bc3954a9d8676 0x2a8649185be953f)))) (q (q (q (w 0x1564551c9a91069 0x11443c24aa58de2 0x17643504aa78892 0x15a402e84729553) (w 0x263c0fc4aab8ad6 0xb641264aad86ea 0x1b6c54b86e506be 0x18ec1db8696955f)) (q (w 0x17fc35486cc876f 0x8422080409563 0x1a1a55ac2911567 0x1eac2e14ab78c2a) (w 0x2a7c3dc47ab8a4a 0x6442ae88ff0f73 0x133c2628784953f 0x20e641c86f09573))) (q (q (w 0x6042ae4abb9012 0x24643df4abd889e 0x1fdc40487bc9233 0x113c3fbc63b0ab2) (w 0x2afe0bf81f49013 0x2a6c09085411319 0xff426d84709583 0x38400e80409587)) (q (w 0x107c29a4ac581ca 0x292602e8a48958f 0x205241ac8350de1 0x2b263df86910fa6) (w 0x115c38387810f31 0x19643204acb8006 0x1f42567c45d159b 0x12fc33947d19016))))) (q (q (q (q (w 0x25141ba46038c06 0x128455d87a09017 0x251648d81f48f43 0x19ca55dc98f06e9) (w 0x26340fa4ad1896e 0x17da569c12f131b 0x170a56ac2630c32 0xa0c1374ad78962)) (q (w 0x2b6e2eb85e895b3 0x20ee378883b0f65 0x246c47f4add8a4a 0x20be41788349237) (w 0x1eca3c7c78f07e9 0x4bc56e47b38fa6 0xefc388883c95bb 0x11ac0054adf8de2))) (q (q (w 0x1dae3c1876a95c3 0x2b8e09183991015 0x2b96295802b0a5d 0x128a573c3ff0945) (w 0x16f2574c4a7004e 0x1dac1bc4aeb9246 0x2b94214852a95db 0x128c574842a95df)) (q (w 0x2bce1d286dc95e3 0x1aba57ac19115bd 0x4bc0fa4af786a6 0x2bee24585c495f3) (w 0x148a57ec6010bd1 0x1b723e6c7cd0f5e 0x2bfe30e85f7050a 0x17da580c37b0d45)))) (q (q (q (w 0x1a8a581c61d04c6 0x1ba2582c6b70666 0x1e241fa4aaf955e 0x2c1e132800a8f13) (w 0x17f2575c4b715d5 0x24c42fe4b098846 0x20bc3b849318bea 0x1b5a417c3bd0ee3)) (q (w 0x1acc3724b0b8c2a 0x2c3e4eb83e2961b 0x14c2588c191077d 0xcc06e453187fe) (w 0x2c5622e8af09627 0x6442ae4b1787fa 0x1e363c683f49633 0x1b3258dc2c71279))) (q (q (w 0x9ec3094825904a 0xada13dc5e90bde 0x188c1264b1d8596 0x133c2628aa6963f) (w 0x2c8e16586849643 0x15ba3dfc7d30f7d 0x4bc1ba41b5836a 0x2c9608885148fa7)) (q (w 0x1b923b8c7710775 0x17c2384b278b0e 0x1f8a594c6430c82 0x164437247e3938a) (w 0x1702595c6b9138b 0x2a8c2ad49239246 0x2cb60c38aa38de2 0x126a597c9770dc9)))))) (q (q (q (q (q (w 0x101c4824b31880e 0x2cd620f852a9667 0x7da59bc6150cfd 0xffc24f4b398106) (w 0x20c4dd81f69677 0x244e37989129377 0x274249bc5a7126d 0x1d44e74b3d8272)) (q (w 0x275620b89d4939f 0x23fa4f8c6f513e1 0x1bdc4a548ff8b5a 0x264637b89909297) (w 0x2b023d5c5a30f55 0x16cc4dd4ac18b4e 0x1c1638280029377 0xa383c7070005))) (q (q (w 0x1bfc00146fd8dfa 0xe38080028dff 0x912380c73b0489 0x1cfc122473b8e7a) (w 0x1cfe3a082448e7b 0xfd2122c7430489 0x1e2c1fa47418f0e 0x1bc641e86f087eb)) (q (w 0x1c8a38fc7830e3d 0x1e0c39347238f06 0x1d0e41587d68e4f 0x1d1a3c1c82b0f21) (w 0x20ac3a647479056 0x1bf641686fc8e9b 0x1d0239dc82d0e75 0x20843ec4741905a)))) (q (q (q (w 0x1bfe41086fe8f0f 0x1e2239ec8210e79 0x200c00147899042 0x1cfe401873e8007) (w 0x1f1a1fac80307e9 0x1f24382478b8f92 0x1e363e4878c8e0b 0x1c1a38bc7810e2d)) (q (w 0x16c457c47078f02 0x1e462d68a9e8f03 0x2b723e3c2131581 0x113c59847c98b62) (w 0x1f664d4879c8faf 0x129a401c37f12a9 0x41c3514821890a 0x122c342482b89e2))) (q (q (w 0x20f632e8a58905b 0x1e0254fc7050ebd 0x14245464ac18302 0x1a8c28586a6951b) (w 0x2be64dc81f695bb 0x16423a4b318942 0x198a59fc4a90946 0x27145a0c6e905b2)) (q (w 0x7f60fe856a938b 0x2d0e09681270e0d 0x1ad45854b4583f2 0x10242008784968f) (w 0x2d2e40386789693 0x2af25a6c5cf0c69 0x1c1c3ee4b4f9232 0x2d4e11985ca96a3))))) (q (q (q (q (w 0x1ea25aac0570571 0x4641034b578e0e 0x12ec57c849c96b3 0x60454d4af98106) (w 0x2d7648c855c96b7 0xc625afc7f30c69 0x1a14375861905a2 0x14ba5b0c65d0cfe)) (q (w 0x130c2b54b63828a 0x8344dd4b6582f2 0x1a444ee879e96cf 0x2dae2698aa696d3) (w 0x15645b6c7bf0fcd 0x2dbe22784070bd2 0x12a25b8c96d0941 0x2dce02c80050856))) (q (q (w 0x1ba25bacaf108ea 0x4642994b778a16 0x2dee091852296f3 0x2df62048401154d) (w 0x2dfe2e786a90d21 0x1fc25c0c78d0fdd 0x194c5944b838e0e 0x2e1e3c687fe970b)) (q (w 0x2a5c4cb510ba5 0x2ba40054b8b80b2 0x2a2b3c5671492 0xd7c1264b8d8286) (w 0x1c1c3ca8410971f 0x2d065a086e49723 0x1af43724b938d7a 0x130c2238568972b)))) (q (q (q (w 0x2e66261852e972f 0x17a25cdc6a90db5 0xd9c3754b9d880e 0xd9e1b386c2973f) (w 0x15625d0c9dd0f75 0x9c29a4ac99592 0x2e962ff867e9747 0x1baa552c44f1549)) (q (w 0x14aa1b3c6e506ce 0x2e9e2ac83ff0986 0x2d325d4c4850c81 0x113c2ac4b4d8c92) (w 0x2eb6140860e9757 0x14ba5d7c7070f29 0x16741fe4bb1827e 0x2ed63758bb38b36))) (q (q (w 0x2c925dbc5cf0d2d 0x2002592c6b909ba 0xc5412648018e12 0x13d25ddc3171773) (w 0x2ef6299852b0202 0x185c2fa4bbf8836 0x1c1a5e1c41b1783 0x173c3494bc5811e)) (q (w 0x2f2620d85f4978f 0x14ca5e5c43f0cfd 0x17643204bcd827e 0x2bde57b86d2979f) (w 0x2f4635c84dd0d41 0x14ca57bcaf70d99 0x106c2fd4bd3828a 0x2f5e35d86a297ab)))))))) (q (q (q (q (q (q (q (w 0x2f66329865d1555 0x2f6e23f847b0935 0x126c02480110e0d 0x2eb43684bdd893e) (w 0xf7c1264bad8d9a 0x2f860d0800a97bf 0x2f8e3c487c50af5 0x2f9632a84610c81)) (q (w 0x15a42b684e912dd 0x126c024845892df 0x8bc06e4be7893e 0x2fae274800a97d3) (w 0x19cc33d84831635 0xffc2994bed8c02 0x120c23d863497df 0x2fce20d852a97e3))) (q (q (w 0x185c297838b0bf5 0x6945224bf58836 0x2fe6236856c97ef 0x17da14bc039052d) (w 0x16fa5fdc5fd087e 0x250c50647cd8f9a 0x121459449438ca6 0x14ca5fec5d9179e)) (q (w 0x2f2c2954bff884a 0x1a643734c018ca6 0x50c09c800a9807 0x301e0858108980b) (w 0x13ca601cc031651 0x1482604c56d020a 0xfe45df4c0b880e 0x277e2ff89de977f)))) (q (q (q (w 0x1a52606c1191731 0x111c2b64c0f8986 0x414239856c9823 0x304e55584f30012) (w 0x257c59486170bb9 0x3d408b4c158ca6 0x93207ac17502ee 0x16241fe4c1787b6)) (q (w 0x52c5ff4c198b1a 0x30760a585329837 0x1b9260fc02d04d9 0x111c5044c218cba) (w 0x28262b5856d0986 0x307e2fb8c1f0be9 0x1b6a611c41b0a65 0xe0460f4c25871e))) (q (q (w 0xe062fb8aff0dba 0x19fa613c46107f9 0x49c2934c298caa 0x18841fe4c2b89a2) (w 0x30be30d85f4985b 0x2ffa5e4c61b1791 0x29c45774c31829e 0x30d6145824c9867)) (q (w 0x2e3a604cc090ad1 0x30de36d8a9713ae 0x30e632d89d70dd5 0x7e261dc65907f9) (w 0x15aa0aec0d102ba 0x18541c04c3d8342 0x1afc1d086d88703 0x1d2e382874a987f))))) (q (q (q (q (w 0x1ba2566c4611599 0x1e62620c6bf07ae 0x2f9c044808f0e0e 0x2f9e2038c2b093e) (w 0x310e41b89dd0d21 0x1baa622c5ff0be9 0x312632d8c4787c2 0x1b72625c3a50499)) (q (w 0x313631186810516 0xe40ba4c4f8ca6 0x314e35f824c98a3 0x157a62ac2cb0631) (w 0xf841264c57888e 0x13245b54c5987be 0x302e2668c0a96d7 0x13b4353483b9076))) (q (q (w 0x31764cc8b0c98b7 0x1ba262fc3150d11 0x47c0fa4c6185b2 0x122c243856898c7) (w 0x1adc19b86a498cb 0x36e03880da98cf 0x2c3437383dd0b3d 0x197c3734c698d66)) (q (w 0xff432e8b0c98d7 0x31be270899918db 0x17d2415c82b0d41 0x116c6044c71883e) (w 0x31d622e83fc98e7 0x17a263bc2cf056d 0x14ca63cc3ff0ba2 0x2a0a499c4211266)))) (q (q (q (w 0x31f61fe8c7b8d7a 0x12aa63dc3f918f5 0x142c1fe4c7f813a 0x320e04e800a9903) (w 0xd7c1f14c858146 0x1d743cb8456990f 0x1e5e35e83fc88af 0xff25bdc54116f5)) (q (w 0xfec6394b939726 0x26645ca83fc98e7 0x24cc5c584a8972b 0x5ca5c5c41f12ea) (w 0x3226215802b0042 0x1042645cc190ad9 0x104629185210032 0x107c5c581010a65))) (q (q (w 0x10545de4b8b966a 0x15c2534c8d87f2 0x11ac648c647191f 0x325620b84a29927) (w 0x24842b681050acd 0x434084456788ce 0x1e4e3a08792821b 0x17aa64bc3f90b3d)) (q (w 0x7e212ac60904aa 0x111c2534c99825e 0x3276012826c9937 0x156a64fc9991725) (w 0x10fc2514ca19732 0x329623584a69947 0x1a82527c4eb149d 0x11742534ca78d6a)))))) (q (q (q (q (q (w 0x32ae22e84a29953 0x2c52656c4eb0a5d 0xa2c3434b1587ee 0x1a1416886e6995f) (w 0x32ce09788fe9963 0xd0265ac415167d 0x111c2554cb786b2 0x32ee35486a49973)) (q (w 0x1b4a538c48514e1 0x186c36b491f923e 0x32fe18e8696997b 0x18ea660c78d1039) (w 0x9ac5844cc3854e 0x30f62768c3c998b 0x107c29981011669 0x332614185fa998f))) (q (q (w 0xd9a412c8250b85 0x932665c3fb0cba 0xeac36e4ccd8cbe 0x30ba668c61d199f) (w 0xa0c1364c2f882e 0x33561d383f099a7 0x19ea66bc3fb0cc5 0x13044c887d18fa2)) (q (w 0x106620c84a899b3 0x81a66dc4cd0a45 0x13342904cdd8332 0x3386234800a99bf) (w 0x338e20a84eb0a55 0x149a4f3c71313cd 0xef2672c5591356 0x1b8436b47778eee)))) (q (q (q (w 0x33a6310867f19cf 0x2ab2675c6bf0db5 0x1dac1bb4ced823e 0x33c638685e899df) (w 0x1712679c7051039 0xb543734cf58b06 0x33e60c3855a99ef 0x2a67dc5d91261)) (q (w 0x14ca67ec0290202 0x2cec2994cff8842 0x17643234b3b8f36 0x340e2a88aa09a03) (w 0x34160c4818d0e0d 0x341e0c5818f0e09 0x165e2cb859307f9 0x1b72684c4810ca1))) (q (q (w 0x2ad65598ab5052a 0xbce01282f319a5 0x12aa669c07d1971 0xd643744d0b815e) (w 0x343e0248aca9a1b 0x34462b681050ad1 0x17da4e1c1211385 0x26ac2904d1384c2)) (q (w 0x330457b49ab8abe 0x3841468ab29983 0x3dc0f44ab381ba 0x110c5624d1583ca) (w 0x1baa68bc0e5052a 0x9c268cc2d105aa 0x1adc35142718512 0x112c31c4d1b866e))))) (q (q (q (q (w 0x347e16886849a3b 0x7840f182d700ed 0xb5e524800a80ef 0x34860c085ad03ed) (w 0x25ec691c41707f9 0x349e2878a829a4b 0x15aa341c5ff0d05 0x93c2fe4d299332)) (q (w 0x34b617a86849a57 0x34be05780b50015 0x14ca698c7e10d21 0x2a699c52b19fa) (w 0xc343424d358046 0x1d5e3ab82e89a6f 0xd0269cc0ff0015 0x1a9c3508d3b86ba))) (q (q (w 0x34fe27386a69a7b 0x139c350835d0d4d 0x35041a086a69a83 0xa241364d4189ce) (w 0x5c26a1c5f50bfa 0x2cc4ec4d458216 0x2d6603e8b589a8f 0x19026a4c41b1a85)) (q (w 0x17f263bc64718ee 0x11040b74d4b883e 0x353e1ff85ee9a9b 0x350a6a8c41b07f9) (w 0x94c4f64d53883e 0x122c2cf4d5584b6 0x1a426abc6e90dce 0xca434a4d598ba2)))) (q (q (q (w 0x1d363a687009ab7 0x1a523c9c793081d 0x26541724d5d93e6 0x358619483729abf) (w 0xff26b1c41f0a65 0x10fc2994d659482 0x35a612c85d29acf 0x1b6c54b835f0759)) (q (w 0x9401385fc9ad7 0x32d61fb8cb49adb 0x6746b7c58f0ad9 0x288e51186389ae3) (w 0x34a26b9c50909e5 0x12a26bac3fd09c2 0x2ddc6944d77887e 0x18da5bbc3f90b0e))) (q (q (w 0x25da6bcc2a30ba2 0x28bc36b4d7b882e 0x35fe21f842a9afb 0x360637e874904bd) (w 0x1b9a6c1c6210cfd 0xd5c126865b07b6 0x41c36d8a9712aa 0x361635986a30d42)) (q (w 0x361e32184870c8d 0x210e04280931085 0x210c44480811091 0x3626203849e9087) (w 0x24723a9c75305d5 0x4bc2914d8b8126 0x221c10a88469b1b 0x195c3214d8f9186))))))) (q (q (q (q (q (q (w 0x8240728d8e9b23 0x365625b849c9b27 0x365e33984b71179 0x1bc2568c6f715a1) (w 0x24c4434a27944e 0x1c143a74d99917a 0x1f2a154c2a91b37 0x2c40054b3b9676)) (q (w 0x367e22788c09b3b 0x2a6cec0ab1b39 0xeba0d4c1a9035a 0x6b6142835706fa) (w 0x17f21becbfb084d 0x101c45f43af8bb2 0x17642fb4da1918a 0x369628484f09b47))) (q (q (w 0x5ba516ca2d0d85 0x31843724037806e 0x369e32f8d3698c3 0xabc6d4c65b0c85) (w 0x12e426088d49b57 0x22042a8885291ab 0x23a42a888609b5b 0x36c63cd849c9b5f)) (q (w 0x126a6d9c6530d01 0x2a5c1d64db5889e 0xffc5b887bc9b6f 0x137c1fe4b718ab2) (w 0x36ee35986e69b73 0x29126dec5d1114d 0x122c3314dbf80b2 0x370601c80e28cc7)))) (q (q (q (w 0x198e37386630dd1 0x370e2978ae502a1 0x3716050809b0015 0x36426e3c2cf0499) (w 0x6942b64d91855e 0x8242e64dc988da 0x10f400780309b97 0xc625b85c0801f)) (q (w 0x19d26e6ca8d0b89 0x274c2fb4dcf8c02 0xc5c1264dd18c4a 0x1a6e34d85dc9ba7) (w 0x126a6eac03b02dd 0x28326ebc521132e 0x1a025cfc653173e 0xf5c3734dd98c2a))) (q (q (w 0x277434b4ddb8d7e 0x1a2614586889bbb 0x2a5a657c623195d 0x194c3734ddf8d7a) (w 0x378e227855c9bc3 0x17a26f2c1a70ad5 0x34c42f447e38fc6 0x2ef400384289a63)) (q (w 0xf7c3744de789ea 0x17645808d849bd3 0x37ae15186369603 0x2a6f6c61d0bed) (w 0x1d541744def89d6 0x1a8c1998d849be3 0x195430b83fc9be7 0x37de2b886ea9beb))))) (q (q (q (q (w 0x14ca6fcc05d0381 0x119c253438b8716 0x174449688389bf7 0x33962668ce4925b) (w 0x33e25aec18716b9 0x151c4314dfd899a 0x150447848638a7e 0x217a431c86310d6)) (q (w 0xd1a435c8db0aa2 0x1a761ae869d020e 0x1f862f487e10d2d 0x21ae431886b11bd) (w 0x236e295843f15dd 0x34ea46fc1451115 0x14bc35080ff070e 0x129a1c3cadd09ba))) (q (q (w 0x37fe1fb8d3b88ea 0x318a700c6230d0d 0x10fc36e4c638416 0xfb44424e038a56) (w 0x19643754e0587ca 0x22ac25b889e9c0f 0x382e02980789c13 0x5da706c5850b91)) (q (w 0x24c44f4e0f821e 0x1e3c04387069c23 0x1b0636083fc9c27 0x5da70ac3a91c1d) (w 0x3a70bc62b0886 0x1ae4593400f84f2 0x2c662d68b1884f3 0x336a593c5b11b19)))) (q (q (q (w 0x16ac55e4cdb8b52 0x1f5e2d587d6957b 0x253a59cc5b31671 0x16ac605494f8b5a) (w 0x30ae2d88c2a9817 0x32625adc20b16b5 0x1bdc0184c998b62 0x20ee2d5883a8063)) (q (w 0x24ba6c6c1eb1b25 0x16ac404492f8de6 0x2bae37b8aea9013 0x26aa57cc5b315f1) (w 0x1bdc6cb49ab8b52 0x270e2d889c29b27 0x20926cbc5af1bad 0x16c45a248258dea))) (q (q (w 0x2dbe2d78b6e968b 0x3025f3c5b317cd 0x180a05fc0bf000a 0x166c59240c18dee) (w 0x168e2d18b7a8c07 0x3652592c5a919bd 0x16940184b7b8b4a 0x2bae2d28aea8063)) (q (w 0x3052552c5ab1549 0x16a46724c1587ee 0x33962d7871299bf 0x25a5f6c6f317d9) (w 0x11d204bc6ff0e36 0x2e8a38dc05d0aca 0x1c0db4ba38046 0xc4c3434d95800a)))))) (q (q (q (q (q (w 0x38662b8856a9baf 0x9c270dc5d10bd5 0x17b2138c02d0be6 0x1f742eb45f3880e) (w 0x387e21485329c3b 0x129c1ff84471355 0x388610c88709357 0x388e2fb8bfb0c59)) (q (w 0xe6a712c4b7093d 0xada1cdc73b0eda 0x1db6321864100be 0x269c5e7805f1639) (w 0x2ce0598418963b 0x2572713c4051571 0x17f26fec5711bfa 0x113c2af437d86fa))) (q (q (w 0x38ae227863a9c53 0x6e2716c50b0a5d 0x110c0204e2f81fa 0x1e624780789c63) (w 0x31aa247c8df10a9 0x34246fc65f145a 0x328c314493f927e 0x38ce30086ce9947)) (q (w 0x1c1a71ac4e715c9 0x69c2b64e37823a 0x2d8e2618b629c73 0x1b9a0dac46d0369) (w 0x151c66d4a2d945a 0x28b466b86c29c77 0x13345b74cd78cc6 0x38662618e189c7b)))) (q (q (q (w 0xe642a381230ec1 0x38fe19483748ec3 0x2a625c3a11895 0xeb436d4cc7998e) (w 0x24e604189389c83 0x253c721c17f10e9 0x174471e4e4583ee 0x37ac40886929c7b)) (q (w 0x307a408c3290ba2 0x5fc43d4e478c2a 0x25cc1dc83bb0546 0x1b62724ce450e56) (w 0x113c4704e4b8d66 0x6447214e4d91a2 0x37ac50f83729c87 0x113c3c84a1f84b2))) (q (q (w 0xca42e88a1e9c9f 0x11f427f8b80943f 0x1a4c219827f0c26 0x17ac2f7863b0d2e) (w 0x17441518a1f05ca 0x1d9c50b892b12fa 0xca41b9876313e6 0x47c42f476384b2)) (q (w 0x96453e485f825e 0x29f608c852e943f 0x340a5c0c6f51245 0x6f445a88590dea) (w 0x86c10c883e9a07 0x20fe37a89248433 0x39460c3819110d9 0x217c42b81211141))))) (q (q (q (q (w 0xb9c4a3894e90af 0x22863b2879e90bf 0x12724a3c2591399 0x217a729c2e70eaa) (w 0x357c378485f8102 0x395621f89009abf 0x3fc005846911b5 0x38d448086a50be2)) (q (w 0x39541fe850f151a 0x15ac52a8a89148a 0x24c48a4e3589ce 0x16cc5984e578062) (w 0x101c04984a09663 0x396e09783769cb3 0x2f5a72ec17f18c5 0xacc6d44e5f866e))) (q (q (w 0x1c3638685ea9b53 0x912730c32706f1 0x542731c27706a6 0x2400283a90742) (w 0x399e35f89bc9ccb 0x23226adc4cd1ab5 0x9644794e699206 0x39ae17489511152)) (q (w 0xc6a736c28b0635 0xc6e07080dd051a 0x14ba737c33b0d49 0x8ac2e64e7181fe) (w 0x1dde3bb855c9ce7 0x7da73ac57103c9 0x217a73bc1910102 0x153456b485f8546)))) (q (q (q (w 0x2c261348b0895af 0x1c261cb83930e11 0x17aa73cc06703bd 0x1f42544e7b84b2) (w 0x39fe2768a149cfb 0x326a740c0a313b1 0x68c0054e8380fa 0x18de50b86369d0b)) (q (w 0xdf2743c4671a21 0x11a467e4e899ada 0x3a3623484a69d17 0x1b62747c18d0df1) (w 0x9846f64e918c2a 0x37b62ff85f684c3 0x1732749c45d0c89 0x2b742784e95846a))) (q (q (w 0x4ac37c4e978d4e 0x3a6e14c82fc9d33 0x2af26d9c6191b65 0x15dc67c4e9d8f72) (w 0x3a8627f86b09d3f 0x303a3a3c7470e01 0x18843434c0f8d52 0x3a963548a0c9d47)) (q (w 0x1dc2753c6b30dd1 0xf3c3804ea98652 0x38ce3798e329d57 0x37aa756c5771245) (w 0x10cc3094eaf8b9e 0x1b72309c5eb0bde 0x122c1fe4eb18c36 0xe5c12883729d67))))))))) (q (q (q (q (q (q (q (q (w 0x3a3e0c48e8e9d6b 0x17aa74cc1251d31 0x15342de4eb78bae 0x289e1518a269d73) (w 0x1a5a75dc65d07f9 0x3612750c6931d42 0x19346f54ebd8bb2 0x174c35686929d7f)) (q (w 0x1c12760c7db048a 0xb92761c08d010e 0x41c1a04ec58536 0x3b2635c86e89d8f) (w 0x19e433a84370c21 0x1a12308c2c50592 0x215c4454ecb8ca6 0x3b362c185c89117))) (q (q (w 0x3b3e16582d50c89 0x1a1434386611859 0x3b4615183b88cc3 0x1b9a769c07101c1) (w 0x1a5a76ac36306be 0x2f945ca4ed78ba2 0x3b6e1998bd69db3 0x20043284edd8bb2)) (q (w 0x3b7e30b86869003 0x2ed2770c6bf0cc5 0xe9c7584bb59452 0x20d43f9863a9dc7) (w 0x1fc43094ee58ba2 0x3b9e2c28b528fe3 0x1732774c093129d 0x113c50d4eeb8466)))) (q (q (q (w 0x3bb674186389437 0x383a777c2350b91 0x2a7c1984ef1873e 0x245648a85c28663) (w 0x1a1a54fc3ff0bf5 0x1c940cb4ef38c32 0x3c419841978dfe 0x4bc55d87808663)) (q (w 0x1c9620389fc8dff 0x1b7234fc69f1b09 0x3bd61fe8abb8c4e 0x221c44b8d991239) (w 0x3be6221803e9def 0x235442484b710a1 0x188c18b868690a3 0x3846708888291ab))) (q (q (w 0x215251cca3910b5 0x3bee28b88570246 0x1b6a77ec09303f1 0x3c0635f8eff8752) (w 0x3a4a781c6b31055 0x146c2ad4e938cb2 0x31d43204f058f7e 0x9644c94c3b9876)) (q (w 0x11e40468e129327 0x157469084d309f6 0x26a421a87330ab6 0x20d449186f11542) (w 0x2512709c1810aee 0x3c1655089171e0a 0x25143d985550a45 0x2492783c9171542))))) (q (q (q (q (w 0x2d2c3974f09896e 0x3c2e2ff86869697 0x3c3645e8085108d 0xc5c6d94f0f85d2) (w 0x12dc3e880309e23 0x3c4e37c87fa8fa3 0x3c1274ece9d1a41 0x37c46c44f058322)) (q (w 0x1dcc6ad4df184b2 0xa0c34047738fca 0x3c5e30a86dc9e2b 0x236646c812f1145) (w 0x93278cc70f1a41 0xc547694f1b8752 0x3c7623c855c9da7 0x15d441a89231352))) (q (q (w 0x3c8603881e49e3f 0x6e600280070371 0x3c8e00280070381 0x3c82792c07303c1) (w 0x34546fc4f2187c2 0x43c0b64f278922 0x203e40788fc9e53 0x3ada795c1271289)) (q (w 0xe8c6284eb78e86 0x196c1f08dba98a3 0x3cbe18b8ef29e5b 0x2347618d071e55) (w 0xc5c31286869e57 0x68c0cf800a9e63 0x3cd603380dc9e67 0x3ae2793cf2703c9)))) (q (q (q (w 0x1adc36d4eb98962 0x9642f94f378752 0x3bfe3548efe8be7 0x3ce61d5861d0db1) (w 0x1a5a79dc11102e1 0x1e3a79ec329099a 0x41c4aa4f3f8ae6 0x1c127a0c6a10d46)) (q (w 0x2d343404f43832a 0x3d0e0c98f42969b 0x31161ff8c4515a1 0x3bd24b2c96510e1) (w 0x1cc41ce4ef598f6 0x3d1626387848e63 0x7cc3838f1f0f1d 0x3d1e043808d03e2))) (q (q (w 0xcec45782a315e9 0x389c292433b863a 0x181c57b4af58a46 0x15cc40e878f1c4f) (w 0x49c5508f2b0e0e 0x2340438af503e2 0x1ebc38988230a7e 0x7bc78e4f2b906e)) (q (w 0x3cac2ba8aa10b7a 0x1c4c41a87cb1352 0x83c4384f1d8a7e 0x2c461518b109e57) (w 0x157a7a4c57710e1 0x9327a5c18f08aa 0x3d3e1478f4d8596 0x2be27a8c2591c35)))))) (q (q (q (q (q (w 0x213a7a9c44f0302 0x3d5645c88931cee 0x21264448e771091 0x2afa4ddc4b91375) (w 0x3d544724e77841e 0x3d56109885a91cb 0x218442c8ee910a9 0x484783486190ba)) (q (w 0x154446b4f078a82 0x18346c0485d90ba 0x1836182867b05d2 0x57246bc5511175) (w 0x3bda0aec7330e3e 0xe846754f578232 0x214c10e88409eb3 0xb3c5e742198432))) (q (q (w 0x235c42c48539a02 0x217425b886690b3 0x21762da85bf0b82 0x219e0fb87b91bc5) (w 0x330246bc46718ed 0x194c3b64f5b8a0a 0x3d7e24280609ebb 0x36b642c8e771b59)) (q (w 0x20442581911089 0x233a7b0c1f903ea 0x25d2424c8b11092 0x24c459a8bbf1d16) (w 0x7da745ce23083e 0x1c3c4ca82eb0096 0x3d8e04389170de2 0x36c248ac4b71229)))) (q (q (q (w 0x198a6d8c7cb0972 0x38b43614cf799ee 0x38b618082448d87 0x208c25e84bf1eb5) (w 0x1c4c41f8aa1125e 0x33943e54f5b8c02 0x1832672c4b70b86 0x1804502460d802e)) (q (w 0xb6016826e940b 0xba40c681890c19 0xc14260891d03ee 0x245c38782150102) (w 0x1bc44028995140a 0xc1466c460d8e26 0x2afc47f887499b3 0x28262e88a0890eb))) (q (q (w 0x111c510c2a31441 0x3d9e1a6875a9ecb 0x1c6a681cd031175 0xa54718471b890a) (w 0x1e616d80789c63 0x3bea734c2dd1cd1 0x16bc6c44efb86d2 0x36d62d58db49b13)) (q (w 0x39da74fc5a11d3d 0x16b47a545a78b4e 0x16be2d78e589cef 0x373a56bc5a515ad) (w 0x1bd475c4dcf8de6 0x28163798a049cb3 0x237a4e2c5911389 0x8bc2e648df8496))))) (q (q (q (q (w 0x16c62d88ad29d73 0x395a569c20d1ea5 0x9043084e578b4a 0x16ce2d98d8a8483) (w 0x1e82308c1bd1bf9 0x8440ae47a18b56 0x16a62d48af482bb 0x2b5a2d0c5a11c25)) (q (w 0x169472c4ad78dea 0x2bd62d58de28b4b 0x1f424e2c6b91389 0xc5433047d18dee) (w 0x16ae2d589388cc3 0x168219dc5ad0675 0x12e424e45a1841e 0x24e6347863a8b5b))) (q (q (w 0x36226c5c121157d 0x8346904de392da 0x15c47774dfd8102 0x39661ff8b789c27) (w 0x129a7a5c5570c71 0xa247454f5385de 0x31c66388d4b1ac6 0xff2745c4e70ad1)) (q (w 0x412f4bf397e6 0x639d875b0e92 0xbac162834d04ea 0xa8c4a88b11077a) (w 0x1d6e1518ade8e77 0x15dc01887b715e9 0x390c44647b7830e 0x2144a84f699ca2)))) (q (q (q (w 0x85610a89909ed7 0x36227b6c1491341 0x3d544434f6f896e 0x3dce143826e9ee3) (w 0xbaa10ec21d108d 0x154442d4f759b32 0x3de604e8ca49eef 0x22f27bdc1a51915)) (q (w 0x267c2b74f7d9e12 0x21c24cfc09d08d2 0x6a4443820f1e66 0x3dfe32486ec8353) (w 0x21e447185a111ed 0x25ec1fe45a19122 0x15c43a248e3882a 0x33945508745917a))) (q (q (w 0x366448a48f79182 0x246c460899f117a 0x18042a88cd9108e 0x2314457885b110e) (w 0x225c1f681530232 0x23da48ac00907ca 0x14fc45788871236 0x130c2b887cc91ef)) (q (w 0x22fa3e6c56f0ada 0x245409e814511ee 0x3cfa09ec3e50232 0x16fc38388f7897e) (w 0x24562a8811b0b86 0x8bc0338f210635 0x16fc2b8857710e2 0x3b41718ade933f))))))) (q (q (q (q (q (q (w 0x15343c98f471392 0x216c4cf853f0a92 0x3ba403e808d122a 0x1c3c4138847129e) (w 0x20dc3068f1f0f96 0x64448d8713122e 0x231445788871182 0x3c82306c043112e)) (q (w 0x37418d803b1766 0xfb41b4860c933f 0x3c243a2460d87ca 0x1e8c71247459542) (w 0x238c48b8d99117a 0x14bc29984db07fe 0x18343a2853f117e 0x4f644b813d07da))) (q (q (w 0x1836033809d133d 0x127c1ff8b791b41 0x366445e81fb096e 0x83c0c888710c1a) (w 0x211c1f68f71110e 0x201438787a3140a 0x22bc4608713122e 0x1d161048897118a)) (q (w 0x20c24cfc21d10b5 0x16407084b705fe 0x19c306856d117a 0x221c10788710b1e) (w 0x23141f68f711b1e 0x4f43a282090b6a 0x23dc2e1413d87ca 0x1c84099853f1e0a)))) (q (q (q (w 0x21c48a87070006 0x1f2c387894f011a 0x246c38989171e3e 0x288446341338322) (w 0x15c42b6844708ce 0x1c4c3e585bf1eb6 0x2682306c8350fe6 0x154445f885b028a)) (q (w 0x18347be47218a7e 0x221c09988c10e42 0x22bc44b836907da 0x78a306c00b01ce) (w 0xec5d98f2117be 0xf840ef47218072 0xe7c1d1824d00e2 0x21c4085872102da))) (q (q (w 0x363c4438137041e 0x183410483ed1ee2 0xf942da88c50016 0x8bc0b6413d827a) (w 0x42c390460d8216 0x129463c88c68e8b 0x3d6c78488bd1ef2 0x129641b88270c02)) (q (w 0x16dc339863117d9 0x1524300855f0ab6 0x174453348318a9a 0x20c446084e71196) (w 0xffc26185e90b9e 0x216c0a285330a5e 0x129429f8551117e 0x1efc4138a05108e))))) (q (q (q (q (w 0x1c4c48b8837100a 0x16c4628601112e 0x12960bc805d00aa 0x15dc443819910e1) (w 0x231a099c0e70266 0x23044908d111eca 0x3c242b888bd0266 0x1fcc0828aa11eb6)) (q (w 0x14fc52d4133906a 0x3f408281331063 0x225c1b484a50016 0x1bb2099c8c5115e) (w 0xc6c168803b1766 0x373c32480e101ba 0xe6a18dc713100a 0x1aa418d83030602))) (q (q (w 0xda448f892f06a6 0x281442381590c02 0x231444b8713100a 0x22fc5b1855a8637) (w 0x1efc18d853f0b72 0x83c4388209122e 0x83c43881a51182 0x1541f68f71110e)) (q (w 0xc6e099817900a2 0x6ec3068f730719 0x3f408183ed1ee2 0x1bb67958886894b) (w 0x211a47bc1ab0342 0x20141c78a05094a 0x20c447b8713123e 0xc6c00580fd020a)))) (q (q (q (w 0x225c46286010266 0x2b647b980de8267 0xf94099813c8637 0x2152099c3eb1192) (w 0x4f608c81451b5a 0x215442c88ff1b5d 0xeda252c119028a 0x139c43288690ba2)) (q (w 0x15ac223846d0986 0x21642c789450ada 0x4640a2813d10aa 0x27cc3f989170e1e) (w 0x25142474855906a 0x1374352448f8232 0x21a611781de90b3 0x1bb247bcf491181))) (q (q (w 0xd6c10483ed1cf2 0x148a48ac34706b2 0x15aa497c53f138e 0x38a445e4a218b1e) (w 0x37252dc8c71182 0xd6c0f34a678076 0xd6e19e8c5a83cf 0x2d8e48b87bf1941)) (q (w 0x23325bcc9450232 0xfe470f41338266 0x10143c24bdf89ea 0x336c592812d024e) (w 0x17e02f8c8e98b7 0x231a63cc4cd1dad 0x323e46288cb125a 0x2222650cf1d129d)))))) (q (q (q (q (q (w 0x221a62dcc0b18b6 0x53466cc8af1236 0x3a0c45e4ce58232 0x1744774894f0c76) (w 0x22bc46388870546 0x1fcc48b870f07da 0x23144658897106a 0x12960a684a49b5b)) (q (w 0x3d726d6c3e51b59 0x21fe43f8daf9892 0x21fc62d8daf0b41 0x15dc2ba83ed1926) (w 0x2a843d985710ae6 0x225c2ee8043122e 0x14ba2d0c8bf0a7e 0x324c672887f97be))) (q (q (w 0x36b42d085dd0012 0x33622d0c13307ca 0xfac2d04bdf8232 0x2ae420688c48b43) (w 0x22fc2928523085e 0x231c19d888698b7 0x3286650889299b3 0x1be440c8e270eb9)) (q (w 0x3396702812d024e 0x2b7c1e585571445 0x288e2b882a3144e 0x245c3878ce51942) (w 0x20dc48788350fe6 0x14fc55085750ae6 0x2c444484ca187da 0xc7465088b711e6)))) (q (q (q (w 0x15d462d83ed1d2e 0x1ecc3888aa1107e 0x22fc48b86f10a7e 0x176c34580430012) (w 0xc745114ce5912e 0x36be41e83fc9447 0xc5c1c68a2311c9 0x197c56c824d0516)) (q (w 0x36bc6b3867f0d0e 0x2a845ef88af1db6 0x245c38785db0266 0x288e44b88350fe6) (w 0x222456cccb51b5d 0x2d8e5b18aa50322 0x1a1c424865f1ba5 0x36bc6b38cb51796))) (q (q (w 0x1c3c5b185b71b6a 0x14cc1ff89170f46 0x253c03e80dc9093 0x36bc033803b045e) (w 0x21ec43288e51126 0x22bc74f8edb1092 0x154425288310986 0x1efc1f683871446)) (q (w 0x225c2ed89170e1e 0x4cc1f285a119ca 0x2ac44af45a187d6 0x2a844878571141a) (w 0x17c3224865906e 0x2f2c2148ab188d6 0x154445f84a50a66 0x245c432870f0a7e))))) (q (q (q (q (w 0xf942d081330ca6 0x3d8c78e8b448b43 0x1c3c20385e51112 0x2cfc3f68bad122e) (w 0x1b341ff87410f1e 0x1aa429083f7085a 0x2b7435184c31b5e 0xfb4005833d0d4e)) (q (w 0x176c0998665117e 0x16fc2b985750d16 0x208c48b87b30f96 0x16846d688970e26) (w 0x2f7c6f7852e96c7 0x36b42d08b6307da 0x293c0054b6387ca 0x16845b1853f117e))) (q (q (w 0xb3446f4b639b5a 0x177465acf5d140e 0x33960998b6307ca 0x4cc45f853f10c9) (w 0x33940058a4f16c6 0x121c52c45a18b42 0x293e59f84a307ee 0x225a2d0c3eb0b41)) (q (w 0x195c69b4b6387d6 0x16862d088c08caf 0x339650382cd1eb9 0x231a6e9c3ff1799) (w 0x27743f98a099412 0x20dc41a88650ae2 0x219646288cb1542 0x9ba6f7c6e30d09)))) (q (q (q (w 0xd74686426f93a6 0x4cc43285a09a1b 0x10a43248bca90cb 0x14cc6f584db11c6) (w 0x2c42a85d11062 0x231445788cb118e 0x177465a88350fe6 0xfb47b688970266)) (q (w 0x21942a8853f117e 0x4f242ac5a107ca 0x15442b588310b1e 0x232a09ec53f117e) (w 0x2152432c8c51412 0x11040b9485587d6 0x368467088bc91c7 0x14fc48b87b30a42))) (q (q (w 0x368445e4a09917e 0x13b42738a089c0b 0x21542b5856d0986 0x53409e4a098b42) (w 0x14fc45f84e70a5e 0x15c448b8aa10e1e 0x168442a83e51412 0x20c425288be827b)) (q (w 0x22f22d0c53f0aa2 0x215646288cb1076 0x28261f58dad1181 0x177450483eb1969) (w 0x1482504c3e50266 0x29242b484c31c0a 0x22fc6d6c00b00ba 0x2a8448b87b30ae2)))))))) (q (q (q (q (q (q (q (w 0x3b9270fca09027a 0x22bc46588c70546 0x9bc1c64e25918a 0x389444b426f871e) (w 0x15c4688844707d6 0xf945048e1f1542 0x238e471842a9c3f 0x23144578d791195)) (q (w 0x1fcc44b8d79918e 0x136c1b38649106a 0x332c1f582d71556 0x4f455085711eda) (w 0x4cc5048e1f07ca 0xd9c3248d789c3f 0x14bc3f9856309b6 0xfac44b848f106a))) (q (q (w 0x14fc2a888bf07da 0xf9409e81791c3e 0x6841f1448f9412 0x15940058b9f0dd6) (w 0x32d44ff86411a6e 0xf94504848f0ca6 0x123e09e81330bba 0x328445b875b11e5)) (q (w 0x3a5c021831d18b6 0x3c7c2ed868b0016 0x230449287af02f2 0x22fc29f8897106e) (w 0x40c08286a68acb 0xfac2ed85650eb7 0x15961f2848f027a 0x23045e883ed1445)))) (q (q (q (w 0x176c2b2848f07ca 0x11045f488e491e7 0x22bc6d7884910c2 0x14402a8edb1492) (w 0x14cc1f681bb0382 0x168425284c309ba 0x4f409986f10e66 0x123c46085650bb6)) (q (w 0x23cc2a883e5112e 0x176c247813d0eb6 0x15c46d644a587d6 0x14fc41b8aa10f5e) (w 0x159609e84a5117e 0x14bc0a28f771541 0x2c02e85690ae2 0x12943ad856509ce))) (q (q (w 0x129609e848f0bb6 0x1912137c26f1251 0x17402d85658ca6 0x1294099813d0016) (w 0x20c4354826e894b 0x40c07e81050d4a 0x123c09e8133094a 0x2154460413d87d6)) (q (w 0x374220842a84df 0x19c137809d149e 0x8242da8d8f0dda 0x14fc09e813307da) (w 0x10aa247c00b117e 0x14fc1378a4f1a9a 0x1bb445f81370216 0x4cc24783ed1ee2))))) (q (q (q (q (w 0x32d2247c13d0412 0x1774099848f07ca 0x16d45dd8d8e891f 0xe7c48a838c894b) (w 0x38418d84a507ca 0x2c43f8067013a 0x1bb42da8d8f0412 0xc6e1f68f71028a)) (q (w 0x42c0a2872102dd 0x363c376848f0636 0x4cc2da83ed1ee2 0x5ba18dc13d0412) (w 0x2c215844101ee 0x46465a8a49149e 0x22fc497853f04de 0x1ebc7b885dd0412))) (q (q (w 0x21fa137c1a9106e 0x3dc40a2800b1492 0x3dc4137814514e6 0x4f4099831b07da) (w 0x176c66c8e9684df 0x181c590431b9182 0x22f42f485210b5e 0x18bc7bc85d71c0a)) (q (w 0x4b438287db0636 0x3c740c881fb024e 0x1a2c45788c1110e 0x1ccc41b88270f5e) (w 0x10c41c896d0de2 0x16d46c788bf0a7e 0xf2c73a431b918a 0xa8c261882f0ab6)))) (q (q (q (w 0x176c66c88c70d4e 0x221c0c888351352 0x15c42238942891f 0x14bc261855b0abe) (w 0x23044438191091e 0x19c41a89a9115e 0x36bc6b3895e891f 0xc6c0a2848e894b)) (q (w 0x3dc410481330016 0xfb437685b51b1e 0x315c251448f827a 0x23044438e050322) (w 0x14fc29083ff115e 0x42426184eb117e 0x123c19e81370216 0x20dc41a87af1352))) (q (q (w 0x225c7b886ed07ca 0x123e137813d07da 0x2b6435384c314b5 0x159446085db19b2) (w 0x16c18d81330c06 0x3dc40bc800b1bf2 0x6a441a89a90dda 0x32ec368405b827a)) (q (w 0x3dcc0b641a9871e 0x41441881a9071a 0x16c08180fd01ee 0x3dc444b87131046) (w 0x824137848f07da 0x118c645405b827a 0x5b623484a28207 0x21920d4c3ff1c0a)))))) (q (q (q (q (q (w 0x1fcc2ee858f196a 0x1bb441b883513ba 0x4f402d83e507da 0x6a4290426f8266) (w 0x14fc45f88370f5e 0x288426184e7117e 0x4dc60341a98dda 0x6a400584ed067a)) (q (w 0xfb43768f7104de 0x1bb44b8813d00b6 0x16e09e805b07da 0x4f645e85d11c55) (w 0x6a6438821b108d 0x3d1202dc3eb00b5 0xc8c6aa421b89a2 0xc6e02d88cc84df))) (q (q (w 0x280463b84230bb9 0x2162247c00508ce 0x137429745a18d72 0x29046dc852e8c07) (w 0x1c86286816e8c0f 0x3292424c43f0851 0x3bec4454855815a 0x25d42358cc690b3)) (q (w 0x7c13648619266 0x17ec22289d305e2 0x225a136c6170d0e 0x5a44ce42f187ce) (w 0x222e056820690cb 0x14ba472c1471959 0x351c00548f383fe 0x24be0ff8d66922b)))) (q (q (q (w 0x24024a1c1af17f1 0x2a0435149719aa2 0x3802504c6db152e 0x391c30a85f70506) (w 0x288e11585c88507 0x14242878b351505 0x28062118a009483 0x45a539c5091761)) (q (w 0x2cd60b7817506c2 0x22725ddc1bd0e25 0x12142374be99472 0x23144a3889c88df) (w 0x251e0de88871b32 0x2fe601380230a65 0x22344448aa51125 0x6f40c8855a980f))) (q (q (w 0x316e47f87b918af 0x247a650c1190986 0x233442d88c30aa2 0x2de2652c1bd17d2) (w 0x6f448c4b798322 0x113c72887769977 0x82c4434cd9837a 0x2a8269bc87110b6)) (q (w 0x89c2e64dad837a 0x33661518cd89b73 0x37e64a787b91631 0x12e40428db10b81) (w 0x1adc5854db1837a 0x387e3dc8af49c03 0x1d4e0de82590ea5 0x20b2712c48b14b1))))) (q (q (q (q (w 0x2bca713c4851d9e 0x315c6034af38c46 0x38a604c800a980f 0x18273ac0ff1005) (w 0x123468b4e79817e 0x1b5c2f886a09d07 0x2fe45894ecf8a56 0x3b5e4a888c69627)) (q (w 0x224a76dc2b70c89 0x2bac4644bab9756 0x14cc20d89769df7 0x21ea78ec5cd03fe) (w 0x21ee0de8aa519f2 0x2394297814d1a79 0x20d44d4887a9e57 0x130c460887b837a))) (q (q (w 0x3d162ed8f2b1e7f 0x22f47a28f3f17e5 0x16442ca85710762 0xe2c1364f458b32) (w 0x3d1e30b841b0bf6 0x3d264678c5b1111 0x224c297811910e9 0x394443d8af50986)) (q (w 0x245c38788351352 0x22f44608875837a 0x16642b88f451b96 0x18ec2f382ea9e8b) (w 0x285c151844f0942 0x1ef4463899512da 0x211c67c80850f82 0x6f444b88c510e2)))) (q (q (q (w 0x179c2618f2a8bcf 0x173478e822d0bb6 0xec42cc857107de 0x26de4db88c89e3b) (w 0x32866b38ca111b5 0x225c7748e1f118d 0x3d8e20e894c9c3f 0x1a8403084eb0016)) (q (w 0x8dc37082ed05ea 0x375c33f868700f6 0x176c6508e1f1b4e 0x8240dd88871ca2) (w 0x26dc2e68f1d1e8e 0x25dc7a288bd1182 0xec42b885950b32 0x26f4652407b88de))) (q (q (w 0x387c79f8bb09c3f 0x26f4245867f0bfe 0x202c44e4e1f8ae2 0x46478ec1bd17d2) (w 0x16842978bb1063a 0xfb470f859f0a12 0x2eca70fc8bd137a 0x1ec70f8f3f9e8e)) (q (w 0x3d1655288c69c3f 0x3d964de85711182 0x22f27b6c5711e89 0x3cac2618f659eca) (w 0x1ec1d88e1f0bb6 0x21f448288769c3f 0x2bd4295818707fe 0x21ec4d487a30986))))))) (q (q (q (q (q (q (w 0x6f42278835122e 0x26f445e88c1118e 0x233c74f887290f7 0x15c443d487391a2) (w 0x3db243dce1f00f6 0x166c5f984c3137a 0x1ec46088bd0b3a 0x1ec7b2487b90f6)) (q (w 0x21ec2ed8f2b0986 0x2af4447487b8762 0x1bb44d488ed10ee 0x26f40de8875106a) (w 0x1ec4608571117a 0x1bb4461487590f6 0x393458c888e91a3 0x3fc3534abd91da))) (q (q (w 0x3bda70fc52f1a7a 0x14bc70f811907d6 0x3cfc2ed8c070986 0xec42b888351352) (w 0x21d443d807b137a 0x51470f4e4d837a 0x301c795c4c30a5e 0x2af47b88f3f0bb6)) (q (w 0x21d44de83b10ae2 0x393448c887b00f6 0x23040de807b137a 0x5142ed8e1e9c9b) (w 0x301c261852f17e6 0x26a44b58abd10ba 0x6f41d88835122e 0x6f462b8baa9e7f)))) (q (q (q (w 0x16742b88f3e9757 0x24645d54f3f8b36 0x26f42b88bf30986 0x24660de859b0b3a) (w 0x2af46038f2b1ee1 0x6f41d888351352 0x3cfc45e89190bb6 0x21ec03d89bd0ae2)) (q (w 0x1ee4608e4d10ea 0x5ba43ac3131dbd 0x352243dc10b0272 0x2f441f783fd07da) (w 0x2ff42ec8c1b0916 0x1734497895e9233 0x130c48389c8925f 0x232444e8cf904b2))) (q (q (w 0x6f446288cd10e2 0x20dc41388351352 0x225c49783ed037a 0x16542c883ef07fa) (w 0x230c03d89190ae2 0x26dc4978976957b 0x24be03d8abd137a 0x130c299811918b5)) (q (w 0x2af64438bf30836 0x156c2618bdf0a5d 0x39441d888351352 0x2eae4978571037a) (w 0x257c4bb86171941 0x2eac4de89b7110e 0x24be03d8571125e 0x122c5e88abd07f9))))) (q (q (q (q (w 0x2af62b88bfd0bb2 0x24bc5d5c5991185 0x122c5e8859e925f 0x23025efcbfd0bb2) (w 0x36bc43e492f925e 0x25ac45e8cf90062 0x142441a89171352 0x26f42b88aef0986)) (q (w 0x325a603c1bd0b6a 0x301c4604c9787ee 0x16d403d8bdf192e 0x4fc2524c07925e) (w 0x12dc2a888c910b6 0x2a8449188bd119a 0x166c2da89bd0ae2 0x24bc03d81bd1232))) (q (q (w 0x2bb445144a5980e 0x93c1c587d50232 0x2fec018831d0a66 0x2ecc47386a30836) (w 0x2af432986e1119e 0x228e2b88bfd0bb2 0x233e4af8ca1110d 0x2252550c1bd16f1)) (q (w 0x233c5508889096e 0x2304467c1bd1246 0x16d44de85711766 0x24bc60384a51146) (w 0x14242cf44a580f6 0x228e4bb8aef1c4a 0x228c497c5cd192d 0x2f7a451c65317fa)))) (q (q (q (w 0x2cb443b4aa18b9a 0x2bbc2618977037a 0x1ec550892f0ae2 0x24be5d584a50412) (w 0x26f44db85991145 0x2af449788c0957b 0x24be03d84a50412 0x15245688b1b0cf5)) (q (w 0x169425b8aeb0c02 0x21cc440887d10f2 0x1f2c40287bf19f2 0x6f42da8713122e) (w 0x14242cf84771182 0x2a8464b8aef0986 0x2af431785711146 0x16d403d84a50412))) (q (q (w 0x5dc4cf45a5925e 0x934145828d062e 0x300c1ef81dd07c2 0x194c1fe8c011d96) (w 0x7762cd859d0412 0x6b4126803b1c1d 0x363c7b889110512 0x17f432d86e10d46)) (q (w 0x2ff42ec89190836 0x17b20d6c5b50412 0x180412c8ca51ba6 0x231446688c9113a) (w 0x209c2da83ef112e 0x82455e83ed106e 0x16940ee8bb3035a 0x6f403d84a5125e)))))) (q (q (q (q (q (w 0xb1c224893c90e7 0x1524568867b1632 0x2bac30088050f7e 0x23243898917096e) (w 0x23140de8887119a 0x18bc2b88873117a 0x6b42168209157a 0x24bc2d281dd1766)) (q (w 0x6b6460807b094a 0x2194351837f1411 0x186c6b385db0b9a 0x1acc36b899d12ee) (w 0xd7c09f83ac86ff 0x16842f88d570a66 0x26741f68955134a 0x23943598a970dae))) (q (q (w 0xfb44aa86a2894b 0x1acc47284a50bb6 0x39e400544a5933a 0xeb461883eb1d06) (w 0x22522d0c48d0472 0x316c43688930f6e 0x14cc08c8f491182 0xe9c4aa89a50be2)) (q (w 0xf8c16889570b42 0x14242cf8d5706be 0x185476784c309d6 0x2674461846f152e) (w 0x6ec2b886b30dae 0xec40d6837f094a 0x222466c889288df 0x2b144218e49111a)))) (q (q (q (w 0xf8c11c889705a2 0x12341e583a707d6 0x355c18e895506ae 0x2f4435184eb0b3e) (w 0x15c423785db15de 0x12943598a97133a 0xec40d6837f192e 0xec425288d1037a)) (q (w 0x200a237c1ad06fe 0x176c46d86a309d6 0x11bc5d9861b1ace 0x1acc36b899d0762) (w 0x1acc580446f835a 0x230462d8886894b 0x173408c820903fe 0x1b5c2b889771ace))) (q (q (w 0xd7c58745a18d66 0x168464b8d5714e2 0x130c4ce86b30762 0x1bdc46445a18a12) (w 0x230c42889230b4b 0x267c4614713837a 0x77c03387130f6f 0x2c1ef83610336)) (q (w 0x5340a581ff075a 0x223a389c4eb179a 0x233a401c8e118b6 0x46440188c10b4a) (w 0xea4796824c9007 0x1c4c40188c31ee2 0x2ecc310843f1ace 0x236c26185a10b32))))) (q (q (q (q (w 0x26742b8846f094a 0x6b435986d7152e 0x14cc0148d42835b 0x11be2ec841b17f6) (w 0x194c6018c0107f9 0x325c5ef8e248b43 0x200e77d88bc8e27 0x214645e84b71191)) (q (w 0x231c4388b4f110d 0x30ca436c1bd117a 0x6b445748739c4a 0x21e62848aee835b) (w 0x211c22780850941 0x21f60de88bd118e 0x2272451c3e7115d 0x366446288cf8ea6))) (q (q (w 0x24662278db091cb 0x6b2497ce711b85 0x2464423493d87ce 0x219a48cc8bd118e) (w 0x130c2984867837a 0x14cc2618b708a63 0x12824cfc1bd0a5e 0x2a944b684c3120e)) (q (w 0x6b2550c44f1072 0x130c7a24abd87d2 0x2c0615c83c8958b 0x1732587ce8503bd) (w 0x173c63b4b1b8462 0x2d3e1f281ac965b 0x143c6338a971c81 0x46459d4b718a12)))) (q (q (q (w 0x6f425b8e570062 0x2de67a389769677 0x3bf241bc1bd106d 0x23024c4c1bd1312) (w 0x21f25d5c3e910da 0x1da44b687bf174e 0x267c08c83770ece 0x211c2278259010a)) (q (w 0x28e40de88c7118a 0x231a3b4ce73045a 0x24c4cfc8711d3a 0x22f44608769110e) (w 0x2de42e68209112e 0x22742b881ad07ce 0x15c44db8baa8ed3 0x17323b4c1ad0ed2))) (q (q (w 0x26f44364b79845a 0x1da40d683e90ae2 0xfa446847699182 0xf9c23783fc90db) (w 0x17645ef8bd10b2a 0x18941264ba7835a 0x16841eb83db12be 0x21ce2c8859510e6)) (q (w 0x39a425d80850ead 0x26225d5c8c9108e 0x28e442d8887023e 0x18045d58e9516f2) (w 0x231446688c904b2 0xf9c44b88bd136e 0x1da45d381ad10e6 0x1ff2439cdcb113a)))))))))) (q (q (q (q (q (q (w 0x2b442eb864f0f0e 0xc0448488070bd6 0xc43e887cb0f9e 0x1c4c12c88c90c02) (w 0xf9c2cf889708ee 0x18bc345857110f2 0x233446288bd192e 0x6b444e886d1186)) (q (w 0x193e4398769174e 0xfa429783e71ead 0x15c44638aa50986 0x2cea389c1bd117a) (w 0xfa446488871b32 0x166c2ce85710b42 0x166446188bd07ba 0x6b438983e7112e))) (q (q (w 0x193c2cc88c1137a 0x11bc5628bf28b43 0x1c4e0de8aa088df 0x18043ab82ff1b19) (w 0x231c0ee88c9096e 0x11bc46282590e26 0x225c0058d9900ce 0x3d8c01d83e710f6)) (q (w 0xfa46c788871ee2 0x230c5d985a10412 0x230445e88cd113a 0x6b42cd859d0ae2) (w 0x7763278599137a 0x2962237c1bd1545 0x2b4c44745a18ca6 0x21dc47688ef109a)))) (q (q (q (w 0x2464460464f91c2 0x392a10cc5a50432 0x1a2612686230d12 0x22f407282190c9d) (w 0x18747258e6d0522 0x93210cc239112e 0x269211cc3db07ae 0x8e410c85db0782)) (q (w 0xf6c2468abd0d12 0x355c2cf86e307ae 0x1acc0d6857116e2 0x86649e81dd06fe) (w 0x21e41e0cc171aad 0x325c0ee86b3035a 0x3b3c28483c0891b 0x267454b83a9091a))) (q (q (w 0x1acc0d6837f0432 0x6e41e4421983ba 0x7fc6dd81510c7a 0x1a7c2e688651ad6) (w 0x1b5c46d8d6709d6 0x2e9c35981ad12ee 0xdfe0ee82191b0a 0xf5c1ed8a970499)) (q (w 0xdfc64b88791aae 0x8645d386b3035a 0x5a4587421983ba 0xcfc6b38f6302ce) (w 0x176c16d89a51412 0x186c310899d0cc6 0x59e35983dd0dae 0x4646c78e69128d))))) (q (q (q (q (w 0x7440ec8d671a2e 0x39b444b83c907d2 0x9341f383370752 0x59c6c2865b0c7a) (w 0x186c2cc899d152a 0x2ecc35986d70c42 0x166c2cc8c6907ba 0x6b40ee82190b3a)) (q (w 0x21e46f34167969e 0x7d20d6c16715de 0x6f40fc41d1837a 0x7d60de852083bb) (w 0x16fa0fcc1bd0b85 0x6f40fb4219837a 0x7ee0de81fa83ef 0x157216dc1bd1295))) (q (q (w 0x6f42ad437f837a 0x12360de85588783 0x16f2290c1bd0b81 0x6f42924559837a) (w 0x149e0de85268a4b 0x157a291c1bd0a45 0x6f424e455b837a 0x127e0de849e893b)) (q (w 0x128224dc1bd0935 0x6f448e44a1837a 0x157e0de89cc8abb 0x26422dec1bd1559) (w 0x6f455f45bf837a 0x170e0de880a8b83 0x24a230ec1bd15c5 0x6f4378464f837a)))) (q (q (q (w 0x1a260de88348cc7 0x20e234fc1bd122d 0x6f456446f1837a 0x1da60de8bdc8e27) (w 0x25123c3c1bd15bd 0x6f45ed47cf837a 0x1fde0de87f68fa3 0x2492208c1bd0821)) (q (w 0x6f45ae4807837a 0x20d60de8cf89017 0x310a41cc1bd1259 0x6f4412484d837a) (w 0x21960de8922904b 0x394a436c1bd18c5 0x6f47224873837a 0x1dc60de877091df))) (q (q (w 0x39723bbc1bd0eed 0x6f441f4909837a 0x245e0de8b80907f 0x3ab248cc1bd144d) (w 0x6f4772491d837a 0x24960de8d5e9247 0x264a494c1bd1e09 0x6f46f8492d837a)) (q (w 0x25160de8ef6927b 0x20ba4a3c1bd1e3d 0x6f442e482f837a 0x5760de815c90bb) (w 0x33b24a5c1bd1e0d 0x6f47544989837a 0x264e0de8f5a9323 0x16b24e6c1bd13cd)))))) (q (q (q (q (w 0x6f47b045ad837a 0x28260de8d8a93cf 0x16a48fc1bd123d 0x6f4647405b837a) (w 0x296e0de8a5a944f 0x3c22099c1bd0265 0x6f44c64a95837a 0x246e0de891a931b)) (q (w 0x1f32550c1bd1df9 0x6f410a47cd837a 0x6f60de831a842b 0x263218dcf190d3d) (w 0x29340d6498d8242 0x2ab63d985249547 0x216642b88591105 0x2552441c3e9046d))) (q (q (w 0x89c4384abd86f6 0x1acc4b38c6c957f 0x1b7435b8c34958b 0x360c31082d50dae) (w 0x1f8c2504ac99d46 0x8444234adf880e 0x1b6c54086a495c7 0x149a540c6b50a12)) (q (w 0x742224b0f9316 0x2b244bb4b3b804e 0x2d3e46585c51593 0xf025aec0091b85) (w 0x11d25b8c72b1352 0x12a4253842b16ba 0x2d7604181dc8857 0x1e3a5c0ce59093d)))) (q (q (q (w 0xeb22a5c54b0a9e 0xa8c439454f86c6 0x2742544873889e 0x2eae0a78cfe974f) (w 0x1b7436d86211901 0x2f6e049849e979b 0x1b6c1c683e50d39 0x12b42ba85208d3b)) (q (w 0x2f7e4dc849e97bb 0x7da314cd670c51 0x46c3834bf382fe 0x1400481529807) (w 0x1ca43e581f882a7 0x305e55084b7180f 0x30c627e80f30f09 0x1e12619c27705c9))) (q (q (w 0x2b1a074c50701d2 0xb640f2450789d2 0x310e32f8d1e986b 0x98c30c83a3052d) (w 0xe8e35e8b0a852f 0x2ada631c8330a41 0x1f2a634cb3705aa 0x32062ac8c6d9776)) (q (w 0x17ca647ca671765 0x14fc64045f38bfe 0x1ccc3314c818dea 0x3cd2652c1fb1943) (w 0x66c0f04cd9813a 0xa8c3c34ced80ce 0x19f3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,1188999232510689289),(22,1035937327380496551),(24,12987016787981905813536),(27,7416311777694326096007),(45,74961887142613322904313953),(47,13892935819),(59,544755278406032920444406988938),(60,130302598029450),(61,614091710363161846947245572155),(75,23575750664013640577925126),(89,113812943659143),(91,113813010899103),(95,927837191354318991),(96,13577312604388663763017),(109,53199119357155448965939336),(116,28110329535413350150782982),(122,64079857652130375701569672),(129,8080597252170094690443),(134,64383048328715367900954771),(153,74962256289190918019350625),(158,109415387251655096578826282),(169,963857191877664907),(174,1072082975572320985181528924174),(179,1094496220117393614),(182,120410416398475),(203,27202970889757340920266758),(212,85771571437601),(214,8486497689285240144072),(218,1058466323049701515),(220,981871590655615111),(221,981886983952629915),(222,9150620989088540393569),(232,1288047087694594070),(238,1288047087694561294),(243,66497856869826268782346380),(250,1540279456911474758),(251,1288047087694594062),(252,12987084341976047943712),(253,1288046537603203086),(254,990912328638931103),(266,12987016787981636984849),(268,12987084341976316444704),(269,34759827421229969580310534),(270,79171347030041),(284,12685107368),(288,911232676960712175905661231149),(290,222104838832168),(298,13208413748962376736809),(304,1121523315976298665),(310,1085494517279801526),(311,2332732137901572505995236178280458),(312,128106460790951),(316,133606502260949),(317,891425031574052344718489616454),(321,9187564043226314096814),(331,72846303851798961763590289),(340,17531121683048928624328710),(363,113809856544902),(365,12987016787981636935697),(376,1531950),(377,100067437764751),(397,4722776328030002585614),(399,17833685210871661313736710),(408,34456525915544701768908806),(413,601694174053453080856019460127),(429,1094498968963309715),(435,1117025764334338260),(446,8523413693231168536710),(447,1558296054712582170),(448,1121528813870399662),(451,1094498968695120058),(453,118210789040295),(461,2103172047373022330904),(465,136905372786901),(471,1094503917571063974),(475,7505387856700126030729720984199195),(480,1558296054712647706),(506,220457719136328),(520,846849518089030855946956030024),(524,113812943519879),(533,2609500284231372874670628590421618222133526662),(555,32039633624114613744893962),(567,576511335945879578),(582,1558296054712647754),(583,599234011486632664189098901639),(589,1504246261309063238),(590,1504246261309063182),(591,1504246261309030414),(592,1504245711217672206),(594,1121529913650503865),(643,8523382168583599734931),(656,12987084341976316379168),(657,1540279456911474710),(658,1540279456911376406),(659,1540278906820018198),(664,118207566995527),(677,1837521980254421017),(679,1103483625746530456),(684,12987084341976316444752),(685,1558295504352788506),(686,576478346570022926),(687,14508844000472858901004302),(690,132506923385002),(691,129207382008015),(704,1914056233065988110),(715,123709890822301),(720,1117025214511497416),(721,12618009843415447429145),(722,16107184225),(723,10551974491763392094230),(724,6936839127603273488371326264623110),(725,38688983890906357032017937),(726,12322861933837510909966),(727,100949106358957323512569887),(728,26599578080272879938953242),(729,4722722293080878473238),(734,16926990841650492131688462),(735,12987016787981636993041),(736,10551803340134145040406),(737,576491542320398358),(755,38884584261767916257987845011056222267),(761,108207457502166255464276015),(769,133605092925590),(771,968387733029568659),(774,55616380669045303061651592),(776,104580237375512742778593309),(777,891425031574052344718489354278),(782,4722911466257004249113),(788,8855486620552029077654),(795,1914089222441812010),(807,576527280542253112),(811,132506923163821),(816,1121528812594897041),(817,3539072),(833,132506990280809),(836,3408000),(845,134705611301043),(846,9187428909396083916950),(847,3506304),(864,134703866249397),(865,9150688575523980214422),(886,86871888371745),(888,3473536),(892,213856219643910),(893,113809588076679),(894,216055242899462),(895,26296202859679909463449626),(896,213308745809960),(897,34456525915544702910005266),(898,222652312666118),(899,224851335921670),(900,1842038771873669164),(901,1896072624640409638),(902,1400676665629884454),(903,3514655),(904,3547451),(905,35063091961364546388115530),(907,3350797),(909,128657693171867),(910,3514641),(911,3547409),(912,7859263322892843270280),(913,3547417),(914,108202661326189092844003375),(915,3547421),(916,3383583),(920,4427475311459307946008),(921,3547423),(925,3501628076212217737214886696519013108675723278),(926,218256548134952),(927,220455571390504),(928,216059672625224),(929,3187043),(930,48362825755862776908226697),(931,162181455118376),(933,162179173138438),(934,164380478373928),(937,4722830383870988599310),(938,2744623),(939,316946806048744545341571121166),(941,133605830647955),(942,213310893555784),(944,38690090808156164995727385),(945,2434173912501107104681488659439663),(946,3449143),(948,123624987840968476690931730),(949,3547447),(950,8707921672960638042284),(952,576493741612089370),(953,287236849089221411937397956634),(954,32644945066126123295170586),(955,27808651491857247890653210),(956,129758144315491),(960,10551929453568162258970),(961,3187015),(962,3099395317538511470598),(963,576493191252230170),(964,218258695880776),(965,3318109),(966,222656742391880),(967,224306009833544),(968,27808651491856696322809878),(969,25995004526041467670028294),(971,136905641001160),(973,3383631),(976,4722776353871411855374),(977,3514703),(981,316941969755201819257287737366),(983,3449175),(984,2941271),(985,3514711),(987,123155504037921),(988,2842911),(991,3514715),(995,3579060201952221806617),(996,4722762847470307696671),(998,4442347877523953975019148354519062),(999,576478346570055702),(1000,1504253408134668358),(1001,11437373169657520209951),(1003,100949254004974105169363023),(1004,2842959),(1007,3023207),(1008,34760454700612563551961138),(1009,1508763056686776390),(1010,11585073225236054728730),(1016,1010267275345448851108805279782),(1017,3416427),(1019,32342381650910976496189482),(1024,4132561606655254822952),(1025,1080977166776893528),(1027,576514084523606048),(1028,32342381650910976496230442),(1029,4722780864068108902429),(1031,9150639005139001606187),(1032,287236849716500806075570118703),(1040,121509928083598),(1042,36574286156395326617550880),(1043,3449191),(1045,9003105606939157643476),(1046,132505983885488),(1047,576493741612023834),(1048,945838393240854617),(1049,2892111),(1050,12765561280206010277917),(1051,3440768),(1052,4722884455657577693222),(1053,38689869442725882091987023),(1054,1117025214175748296),(1055,544988887132012576),(1057,927828394320977935),(1060,1049465170840576134),(1062,576524531696156754),(1064,131955220553809),(1065,1094503917571096749),(1066,129206509101195),(1067,963870386016215063),(1068,963870386419859479),(1070,7140022271288023457899419850735648),(1071,264946673646399610962649014289),(1072,129208120172751),(1073,1117015863091470423),(1074,576514084792041504),(1075,264946977058585738679398121486),(1076,56825306493165181198278796),(1077,1117015867252736089),(1078,10551785325185745502233),(1081,264946674421302480245042307086),(1082,1085494517279613073),(1084,8486497687635838484680),(1085,7932820613957418115208),(1086,100953939941868726341124143),(1087,599232500292500697545736077446),(1089,842261651474546832),(1093,7637672709877644050571),(1100,990912328639144095),(1104,2744631),(1105,1433658),(1127,6715191360210583502862),(1128,123155906789409),(1130,136905372278929),(1131,71032730817082911062605962),(1132,8043744286519219970071),(1133,1049465171444646094),(1135,1117025764669620397),(1137,569517102945257196904988704902),(1138,69520835506141548071215146),(1143,86446239585456102966550542),(1145,118211594166431),(1147,119857237205085),(1151,10551947470165694996502),(1152,133605361377478),(1153,95667176218673),(1154,12322934001327489499206),(1155,14430126151),(1156,10551803352778528759833),(1157,6420237140058287759494),(1158,113813010899089),(1159,3449209),(1160,1094503917638443206),(1161,13872496542763753201752),(1162,1040445324047564938),(1163,544988887400448032),(1164,4722848401019082522671),(1165,4722776342873476685846),(1166,4722803382066648186909),(1167,576527279736946744),(1168,1058466873409683663),(1169,4722884455657577725994),(1170,576487143736950822),(1171,3099395317540793450536),(1172,316941969902793790093026131999),(1173,3481959),(1174,4722830383871055749134),(1175,7933045807684426907800),(1176,9150666051479267770566),(1177,14430101639),(1178,1914089222441615402),(1179,10551974489564368805902),(1180,109412029908191688335450154),(1181,129758144512043),(1182,255041945181199821217651351566),(1183,111526358554691710335696904),(1184,11142297321521979711530),(1185,1058466873409265803),(1186,7600842271573506523158),(1187,4722803382066446860314),(1188,13892698183),(1189,38689205305893830237872153),(1190,118210788794503),(1191,10551947470165694996494),(1192,11142315338119512449038),(1193,1094477525801844870),(1194,837771247731761298),(1195,16375980203),(1196,88521223381088),(1197,15101173963),(1198,14831845466),(1199,16175161576),(1200,136905506832562),(1201,132506923581642),(1202,12684050460),(1203,136905574195401),(1204,55314591967526261657600136),(1205,3514721),(1206,3481935),(1207,8117553798961654112390),(1208,8966158071747718054092),(1209,3416379),(1210,127008023109834),(1211,15101305032),(1212,1616823056242884630),(1213,120410416455834),(1214,3481903),(1215,15839494205),(1216,986375739971616902),(1217,120407194820742),(1218,1697887849535553558),(1219,1292563332980850710),(1220,16926990841650492131713038),(1221,2810143),(1222,26599578080260235488083993),(1223,2547999),(1224,4722884429816101527578),(1225,316949224269467305101740408864),(1226,3547439),(1227,2810191),(1228,14832853192),(1229,9150593984536427307062),(1230,16712097976),(1231,579403089887133719752108924942),(1232,120410952876179),(1233,87420973473870),(1234,136905506963634),(1235,1094504467595583658),(1236,3416411),(1237,512567325562958454493633200154),(1238,1843400),(1239,136905372803297),(1240,136905372737720),(1241,16174915760),(1242,16712098024),(1243,16644964481),(1244,2744607),(1245,29319366026487971778347025),(1246,16644833409),(1247,7932928698149116207240),(1248,7637843854910089724038),(1249,26599578080260235488075790),(1250,8966198612391372693708),(1251,133055537406035),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,4722911480553876947000),(1255,923333041904107668),(1256,118211795402899),(1257,16174620839),(1258,1085494517682479240),(1259,129206173802669),(1260,127007485706375),(1261,120410080493651),(1262,3449203),(1263,132502963200105),(1264,833263249520951440),(1265,986406530055766216),(1266,905332389169143944),(1267,708167595791243854139286085654),(1268,118208171532426),(1269,932353984919879819),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,13872496542762679066649),(1273,3416435),(1274,16175169585),(1275,11142315338119445266446),(1276,11437445227251558113302),(1277,85222285721734),(1278,13208332681418425950255),(1279,129207784136843),(1280,8671010166567827783815),(1281,129207784038539),(1282,111225640025575111036100625),(1283,132506923581610),(1284,86441406101644783734988825),(1285,14764908605),(1286,134156593750236),(1287,120410617757896),(1288,110514207260777),(1289,12617424989),(1290,990912328639144083),(1291,3481963),(1292,15839494325),(1293,109411771653779054783848495),(1294,16376365165),(1295,31435871654542306642878486),(1296,120410617389210),(1297,123709823377561),(1298,35063092006408789468790858),(1299,8929278100440655380518),(1300,132506990731465),(1301,1044962122311188519),(1302,1117025764334076084),(1303,1612416766616289350),(1304,1058466323049865370),(1305,990912328102043782),(1306,16712106089),(1307,128650578813027),(1308,136349642858551),(1309,127007486189710),(1310,986406525961584774),(1311,1499166),(1312,75264487703579776154984648),(1313,1013428127551553686),(1314,1094495120404332698),(1315,1040449725315760270),(1316,13892804747),(1317,968390482010407111),(1318,123709890977992),(1319,74962293200719308108980422),(1320,118211393175753),(1321,128658296430691),(1322,120410617782426),(1323,13288718414),(1324,1117025214578606280),(1325,12766200861180406939674),(1326,968389382498336903),(1327,123709823377565),(1328,7933045821426375999626),(1329,15100797079),(1330,13288783958),(1331,7416311777693990502540),(1332,102261762416683),(1333,129755929460842),(1334,13557612622),(1335,16712007797),(1336,121510196502728),(1337,995413729444356249),(1338,113643749955257344492765209),(1339,1302582),(1340,1302586),(1341,113813010784415),(1342,14430126103),(1343,16711065705),(1344,75264598384043116819972248),(1345,1121530463741853896),(1346,1302574),(1347,113812742332567),(1348,133605361377430),(1349,129207314784410),(1350,133605831188693),(1351,1094498968963555482),(1352,129207314800838),(1353,134155519877308),(1354,4722875442959758254112),(1355,16712106153),(1356,118209782145162),(1357,10551929440923711389721),(1358,1094498968359362743),(1359,127558852329543),(1360,10551893420373096783894),(1361,8486515705333017067720),(1362,4722848418613416312911),(1363,27506161805062804009533446),(1364,1099011915513651410),(1365,8634067138824709456076),(1366,1932092624492609558),(1367,16712106204),(1368,129758144356491),(1369,7342524800849396482188),(1370,136902553567369),(1371,136905372786864),(1372,27506272503542194532073478),(1373,136902688047273),(1374,102266997989522),(1375,123705863954460),(1376,86441553801710807428620317),(1377,64987548258139110620332170),(1378,1121529914053066964),(1379,1040449725517127830),(1380,1121529914053107933),(1381,32039412254177976394006534),(1382,129207784661197),(1383,129207784562893),(1384,13577312604388730871887),(1385,34156102417216046910119953),(1386,1085494518957400233),(1387,12987052816778052313120),(1388,614091105900292572029304602831),(1389,108211921663782136115421254),(1390,133605831123122),(1391,31435871780660140250316814),(1392,1058459725509836934),(1393,79167052046361),(1394,14430126215),(1395,13893189703),(1396,13893189767),(1397,508960090381549647),(1398,1950088878576943126),(1399,1035946125889749192),(1400,1035945575932575944),(1401,136905372393641),(1402,12765628834750780792858),(1403,931043344366741608341088960596),(1404,34155069322960886986653713),(1405,15906644173),(1406,13208413754460270772294),(1407,136904701657257),(1408,579412764798963876194101182602),(1409,1121523315976364201),(1410,1121529913046130869),(1411,1040424433863508106),(1412,1040455772629491847),(1413,136905574195431),(1414,136905507045596),(1415,1292580927314640918),(1416,94904624852840169098043423),(1417,7932820611757857931399),(1418,1058472370632253645),(1419,8671005660219757420744),(1420,12765561280205473407007),(1421,15100780697),(1422,73450951463264431780536494),(1423,1121528814004240556),(1424,27506272503543844001349638),(1425,132506990256299),(1426,12618090910408166268998),(1427,12617969311018801094687),(1428,8707921672962785788108),(1429,133606502310101),(1430,8670879544034477555811),(1431,134156258123976),(1432,23879015370781403396653070),(1433,100949475365906288218857546),(1434,64078972100324597892792456),(1435,136905372827879),(1436,10551893412126692425745),(1437,127556838875271),(1438,118211795427475),(1439,1053962173465329862),(1440,1099010266179010764),(1441,1842020078430904330),(1442,123623216985036756824997898),(1443,1121529914053157077),(1444,26297235985448724523532298),(1445,10589007621191241433136),(1446,109416679050727388246532170),(1447,136905372737650),(1448,195164521971718),(1449,123709823361169),(1450,1053937981860438159),(1451,186368428949510),(1452,720663361888641039),(1453,10551947485558790660121),(1454,10551893412126692392977),(1455,1878060425422848074),(1456,8892371096001964261520),(1457,1499182),(1458,120960976576539),(1459,24181431293125247895814161),(1460,1508769654561849426),(1461,34759974995184208725999622),(1462,2941275),(1463,2170475350252355925755882562535503),(1464,1292583676697788442),(1465,8486466158039729242251),(1466,70730646931632093518201032),(1467,120410818969754),(1468,15100797073),(1469,12322934001327489499150),(1470,27506272508047443628711954),(1471,1666466567536140370),(1472,12323393359143632035854),(1473,198463056855046),(1474,8892389113699881304268),(1475,200666509836360),(1476,3911169165215450349574),(1477,15503909071),(1478,968358042658816138),(1479,103916265373864),(1480,30830486416546749686562822),(1481,9187559541275551695048),(1482,1121526064285843656),(1483,120960976576587),(1484,14429634643),(1485,16711614581),(1486,13208337187768711700559),(1487,132506923532469),(1488,3039579),(1489,118211594018951),(1490,16175169641),(1491,113812742217867),(1492,1062978719844114637),(1493,118211393020039),(1494,7627077366491404415415201427030088),(1495,179771359182854),(1496,118211594150041),(1497,14832697501),(1498,1085497268072054941),(1499,1666456664415027250),(1500,1085466478122434705),(1501,3383424),(1502,1089990971021230278),(1503,1089998118048161993),(1504,1085494518957547718),(1505,1085494518957662409),(1506,15089792453708613804042),(1507,1666456664482406450),(1508,1121523315976626377),(1509,132506990485703),(1510,1121528812528042168),(1511,1094504467595583690),(1512,133605831139541),(1513,118210789040281),(1514,1044962121573015718),(1515,133605830860978),(1516,8892398117600668303566),(1517,12322785372643577421855),(1518,106390194929469433955590176),(1519,1292577078822617102),(1520,986374640459923590),(1521,3431499767861029175324),(1522,1085496717980950733),(1523,465561775549407417097021457150760446427167),(1524,136351656902713),(1525,986406530055225478),(1526,7464226349789387355817909219360840),(1527,14429634631),(1528,1630361895557636173),(1529,10551803340134145040398),(1530,8892371093253520957623),(1531,8966104026352293486731),(1532,14429577351),(1533,127008761258150),(1534,73450951463264434129682638),(1535,127008022642823),(1536,1085496717242679497),(1537,15089576277628300640262),(1538,118207768879242),(1539,10589007612393806233632),(1540,8929215044004330766538),(1541,103367400792108542938767439),(1542,14429085719),(1543,1666466566462398514),(1544,120960977158219),(1545,599233709292125307270466224332),(1546,8929309628392866955465),(1547,2596428233035990418629316967653398),(1548,121510733349021),(1549,127008022716551),(1550,118210788843655),(1551,8560329705972183711912),(1552,134156593627341),(1553,127008023060630),(1554,16712106041),(1555,1058466323184050376),(1556,132506923630797),(1557,12618090908207934595091),(1558,1121528814004502732),(1559,1121523315976560841),(1560,28110587807869520008265734),(1561,11142090152090762821673),(1562,71636972158769917806723212),(1563,1121530463406080189),(1564,129207381868717),(1565,1058470171474780360),(1566,1094495670428213395),(1567,136904768413877),(1568,136903963140277),(1569,16174784685),(1570,911193692718559914615343013959),(1571,129757137445021),(1572,129207381631133),(1573,136901614297260),(1574,136905372827817),(1575,136905372819625),(1576,6752269527285920612497),(1577,136905640738984),(1578,797232803033186448),(1579,12765561280206010277919),(1580,12684951709),(1581,27808651527885493341773846),(1582,1121529913717514440),(1583,1085497268139040913),(1584,16376365229),(1585,12359895043470191624224),(1586,130306826453197),(1587,1121529911972421813),(1588,136905372786861),(1589,134156593365165),(1590,2891904),(1591,9187573055922657452232),(1592,74962330121229603585056975),(1593,8929215044004330725581),(1594,1058462474557808840),(1595,8670987639222433071242),(1596,111829881547431942942285874),(1597,136905305669845),(1598,1121528264047296712),(1599,932356186828841099),(1600,544988887400505424),(1601,932325396946477190),(1602,113809252556943),(1603,851282596570955932),(1604,69521130735134064464044180),(1605,986399382491603098),(1606,1089990971021189321),(1607,66799055198961112827674764),(1608,1058470171139195019),(1609,129207784562827),(1610,127007486197961),(1611,1008927827197239452),(1612,10551929453568162258958),(1613,13892698187),(1614,819750800968704143),(1615,9187559541275484586184),(1616,2351232),(1617,8855486620551492485288),(1618,576477796478664718),(1619,1121529913046376658),(1620,129206509478030),(1621,129206509478086),(1622,133605092409491),(1623,136905372410025),(1624,134156593758381),(1625,86441553801713007995387935),(1626,74962330125735402235445422),(1627,851282596369686674),(1628,113812742193227),(1629,2842752),(1630,136905574113481),(1631,1666430276136091730),(1632,7626502960197297506168624367894600),(1633,13355924648406880313355),(1634,1040455772629557383),(1635,1040449725315235974),(1636,1044962120431968425),(1637,1117025764669882573),(1638,132507057422504),(1639,136904768299161),(1640,136904701190297),(1641,113812741644303),(1642,9187316319954551423129),(1643,74962330121231250302075052),(1644,7637672708777528352904),(1645,12618090910408166268950),(1646,5903674262249538740366),(1647,34760011924705551143452694),(1648,986402131471908998),(1649,1094492920844198035),(1650,8892389113697934983342),(1651,136905104359645),(1652,136905372704969),(1653,16711614645),(1654,66496823753066854013345931),(1655,1950089428668301334),(1656,1400676665629884486),(1657,205060126621702),(1658,1843419),(1659,1099010266178748593),(1660,4722848400468722704410),(1661,74962367014719950362837190),(1662,116009685147786),(1663,118211392749703),(1664,1094503917571096746),(1665,74961665795205130460020768),(1666,1842004685268148230),(1667,1824007878944710662),(1668,1639371844329545772),(1669,932356186829086859),(1670,14765433011),(1671,32039412254177976394047494),(1672,120960977551507),(1673,1044962122311000233),(1674,8117414157133615882380),(1676,14765400237),(1677,1121529913046163637),(1678,13355929156954645700650),(1679,132506990387373),(1680,10551947455322220896270),(1681,1040448076048335047),(1682,8523382166934332694682),(1683,9187559539076595622088),(1684,120410617741466),(1685,127008761233447),(1686,132506990272655),(1687,113811198722191),(1688,35063091988392191936053318),(1689,118210788909194),(1690,83022926962826),(1691,86871888822305),(1692,98416425255046),(1693,8634058125027981770890),(1694,8966135548799832473746),(1695,1094498968963571890),(1696,73450582456316567458594962),(1697,8523413684433464967302),(1698,6789122481387425939603),(1699,127007485845639),(1701,1040455773166624934),(1702,7416487421928285585556),(1703,1612398074918617126),(1704,1040449725651321031),(1705,69823804979453883109982342),(1706,31131758528153741401669642),(1707,9003020034147788226716),(1708,13651113095330943262802),(1709,111829918476942290041921591),(1710,1878064824006098994),(1712,11437499272096421175334),(1713,127008023109782),(1714,968390482010407062),(1715,128107534688406),(1716,13060772240176380764199),(1717,1121530460318908568),(1718,127008760782983),(1719,120410080518298),(1720,120410080534685),(1721,1089992620221554834),(1722,1094495119666118810),(1723,128106997817486),(1724,109416715953224384858914863),(1725,1040455223813464263),(1726,13208990287230585815110),(1727,1049465171377447046),(1728,30829600828698431366184966),(1729,136905372827849),(1730,1121529913650462902),(1731,129207784546474),(1732,12322888959833724805134),(1734,8264934055531237351455),(1735,123155906691105),(1736,1085496717980590253),(1737,13577731441903123890273),(1738,837756402579759239),(1739,26599578134329822517215302),(1740,113260301246479),(1741,164378196393990),(1742,96217938935951),(1743,119853948723275),(1744,126458199138375),(1745,1094503917638443174),(1746,995415378779332754),(1747,16174669997),(1748,129207784399021),(1749,129207784300717),(1750,576514084792107040),(1753,1085496718316142761),(1754,12322906976431257542726),(1755,9187577528733475963032),(1756,15100797085),(1757,136905507045564),(1758,8486321992267675230262),(1759,8966104026349072146571),(1760,6494015110253986848910),(1761,7933045807683017572498),(1762,96217066512527),(1763,130304208887976),(1764,1058466873409249419),(1765,1843233),(1766,133605831221461),(1767,13577348635934797389872),(1768,1085494518957547689),(1769,118208171548743),(1770,7416311777694326096017),(1771,132506721837201),(1772,1121528814205984944),(1773,136905036882101),(1774,1896078671618916402),(1775,16711852201),(1776,134156593750204),(1777,15680196381248863199246),(1778,990912328639144093),(1779,599232500292500700848365093064),(1780,134155184021661),(1781,13355929156955920621615),(1782,127008760971369),(1783,132505983754416),(1785,9187577560622870315189),(1786,8892398125847945208020),(1787,15839232093),(1788,27808651491856696322809870),(1789,129207314800782),(1790,10551947463568558104593),(1791,8634058125027780444298),(1792,1121529914053157045),(1793,1121514518809747640),(1794,126458200178759),(1795,129207381893308),(1796,8855364996965891448886),(1797,918845935957803149),(1798,123709756276893),(1799,6789217058629136621704),(1800,7600878300365559554063),(1801,123705326968925),(1802,9187293788211378331784),(1803,614088687900872197106937569428),(1804,120406858768467),(1805,13208386729564038815782),(1806,224308023345251),(1807,8966135551550222188726),(1808,85768416796697),(1809,9150666051479267508390),(1811,1085496717645291693),(1812,716152614832693382),(1813,13355924648408021327914),(1814,14905478146905801613352),(1815,8043492070650799120522),(1816,128103306305670),(1817,13872496542763753201720),(1818,1094502817254269082),(1819,15089576277628300705802),(1820,990912328102273181),(1821,103367622207080622914215958),(1822,284758551638698843234070356047),(1823,11437499272096421175318),(1825,981870484633411611),(1827,75264524642109965081100456),(1831,264946977058585753522872246294),(1832,711654509138894875),(1834,1094502817254269129),(1836,14428987415),(1837,11437373169657520111647),(1839,133605830910133),(1840,11437247068317056942099),(1841,1819518574713471015),(1842,9187311814154826997899),(1843,134705208270977),(1844,131951059410991),(1845,747786514375139103323181146126),(1847,1099011913835569335),(1849,15100797081),(1850,102266997989527),(1851,12765628834200420605963),(1853,13208337187768711438383),(1854,13893156879),(1855,1094495670428459155),(1856,127007485730951),(1859,1058466873409659027),(1860,8523413693231168536719),(1861,1094495670428688586),(1862,120410415939723),(1863,1751932692720738310),(1864,1121530463808970936),(1865,129206509478058),(1866,15100747921),(1867,8966135553199758000274),(1868,1751930493697449994),(1869,792729752825872427),(1871,12765583798204147130397),(1872,112443752355270242096021554),(1873,136905372541104),(1874,132506923532405),(1875,136905506914492),(1877,14314948153214964662301),(1879,13356465085861937504303),(1880,136904701452472),(1881,130306960687304),(1882,11437526291494759424041),(1883,117581244339748101895807014),(1884,123705595469969),(1885,132507057684680),(1886,1121529913650503862),(1887,109411956121223638827786285),(1888,8195009592078595304595239553302568),(1889,1823983689688825871),(1890,11142099159290017587238),(1891,950361788171845811),(1892,133605428469948),(1893,16175161520),(1894,15101288608),(1896,11585037196439035723823),(1897,8892109854235006476430),(1898,15839207605),(1899,11142887295272188502030),(1900,75264524664632913973436616),(1901,71335294236807155785498762),(1902,1094503917570941109),(1904,9187559541273404022956),(1905,1121523314298642585),(1907,123709756252305),(1908,86441553765684210439553055),(1909,15100780689),(1910,13356375013869389955087),(1911,123709823328401),(1912,6752323570481717518472),(1913,132506654736553),(1914,9187559539075454533801),(1916,1049431081818857606),(1919,136901345615989),(1920,16711590041),(1921,9187573047676253159636),(1925,16174678121),(1926,113259361722383),(1927,11142761241211866308646),(1928,1085496718316085393),(1929,200662080110598),(1930,1085497268139008167),(1931,136905372786872),(1933,1121498023584923801),(1934,9150404799263593086998),(1936,8117346603139205382289),(1937,981886983952621703),(1938,66498483964537087903039633),(1939,39216688545571643131650155491791970444),(1940,55617266144289887205113992),(1942,1121529913650028701),(1943,132506654679185),(1944,132504641413265),(1945,102814874558598),(1946,5903665248452677296264),(1947,136905506594969),(1948,1121530463137374361),(1949,7859141725703172726934),(1950,111829881506892948957519927),(1952,9003105606937009922230),(1953,1824007880823758854),(1957,109411771653780155100643355),(1958,98967926169768),(1959,128105185681579),(1960,108203104088588605979025455),(1961,932356185419800747),(1962,83569393541151),(1964,16711606453),(1966,8892389113697733558444),(1967,66800715464475091397607563),(1969,118210990121095),(1971,34456636605016344422055954),(1972,981871590654828571),(1973,91277847339953085911261201),(1975,100949475365906288218857486),(1976,86871619936289),(1978,11142761248908380553254),(1980,129206508986507),(1981,986399382491603083),(1983,134155184078957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc0fc8833093d 0x6c60d8856c9067 0x216a68bccdb1181 0x265c2504d498422) (w 0x362e4d4855a9abf 0x156a6d7c4bb108d 0x20226d8c6971742 0xc4c46448098b9e)) (q (w 0x36244cb8c0a9be3 0x302e266846e932f 0x2002712cb0f03f5 0x1bfa1c8c391072a) (w 0x25921cac32902fe 0x156a4b2c1910302 0xd7c3744e41899a 0x392635f86db1c8b))) (q (q (w 0x2d9a725ced50db5 0xe9c44e4b678976 0x394e18888969c9b 0x2dba72bc7b90ab5) (w 0x3c4c3284b6f8ba2 0x39b60918a769cbb 0x216a738cf0d1509 0x12142384e6d9cda)) (q (w 0x3a0e17488969cf3 0x3a163d2873303ed 0xd3c2058d550551 0xedc02582c301e2) (w 0x1a4434b85e90bd6 0x209c2ad8e2b0c6a 0x1e7c4d487f313e6 0xaa622785d10f3a)))) (q (q (q (w 0x2d7274ecb29118d 0x1e25efc08317be 0x1e625380df00a6 0x37e1d383ed046d) (w 0x16742428a7b0475 0x5cc07d811694f7 0x8fe11f8bb1027e 0x51c4e780fb0a5d)) (q (w 0x35c24e7c199049a 0x13d44794ea988b6 0x8fe11f89cf1d52 0x117c005810b137d) (w 0x8ec11e80750922 0x9344998a7b047e 0x345416b40759cce 0x28fa11ec59d03ca))) (q (q (w 0x22bc42388c710be 0x230427a8dc307ca 0x24cc0058a4912f6 0x121468c423f9b1e) (w 0x8fc00480b9094e 0xc3444b893305fe 0x1d8c1c88810847f 0xfb41f4889d115e)) (q (w 0x231446388cb10b6 0x281c15e84770cca 0x8f407a823f0bba 0x1d462182d3140e) (w 0x93418682cb112e 0x399c49983fd007e 0x188c33e85dd0d52 0x1b7478b86db0c42))))) (q (q (q (q (w 0xfe36289b1133a 0x294420a8ae1167d 0x16544bb8c8d19c6 0x171403ac9330b06) (w 0x25da11ec9bd01eb 0x17142c18ac9191a 0x1b5c733824c847f 0x360c31082d78cbe)) (q (w 0x1d8e76a824c8723 0xa2c1c883fd0cba 0x32c411e803f047e 0xff432e867f0daa) (w 0xfc11f828b0722 0x188475d403f847a 0x8f401f86870d0a 0x8fe2d288c2807f))) (q (q (w 0x1ba201fc03f01ea 0x1b6c0b483831ad6 0x1af452085cd1ac6 0xfe44db823f18f6) (w 0x217e621824c82d3 0x2a5c3298ed50dce 0x5a411e86bd0db6 0x26fe1af885e9363)) (q (w 0x8f435e8a970db6 0x1ba24e7c03f02d2 0x290611e86bd0a12 0x22742e88cf11c7d) (w 0x294646288c71196 0x399478080b90855 0xf9c1f48999049a 0x294445786e918d6)))) (q (q (q (w 0xe3c36b85ff152e 0xffc1c181190db6 0x2904297852b15ca 0x26c42ed8bd1139e) (w 0x8f435e83a30db6 0xfc1fc83fb02d2 0xf246fc88ae807f 0x281c62186e70d36)) (q (w 0x2e462a83190372 0x16410082f5110e 0x293c312844700fa 0x1a1433f84a30952) (w 0x16642b88bcb1452 0x23042e6820912ee 0x26f44db85c50b06 0x6e641588ca82d3))) (q (q (w 0x7d436485e90ba2 0x1ef43dd892b0f5e 0x23344628871106a 0x16442cc8571118e) (w 0x105c2ed83ff1182 0x25dc2ca8583167e 0x8f645f89bd0b8a 0x176c45f84cd0371)) (q (w 0x105c2c8823d1182 0x25dc2ca8583167e 0x157a11ec9bd0b8a 0x22740408259025e) (w 0x221c1f383e5112e 0x22fc42388c507d2 0x82401f823d115e 0xbfc20b86e10b9a)))))) (q (q (q (q (q (w 0x194c59f843f0d0e 0x25dc2ca858302d2 0x5a64db89bd0b8a 0x17c23a8f530571) (w 0x1b5a17ac5950596 0xf9c15c43838d7a 0xae6165805f0576 0x1974310847515e1)) (q (w 0x2adc342868700be 0x1a6e1d582368abf 0x2572364c6d702d1 0x273e45f89b1899a) (w 0x5c5c14a418b4a 0x1ecc2f7827b0a4e 0x204c40a84551256 0x23d42e886910fee))) (q (q (w 0x9ee46e88e711f6 0x34c440986670c6d 0x231c46285d10d22 0x1b243548a4104f6) (w 0x10b407389b51196 0x2ba45788d7f0016 0x17c59f847507fe 0x16542b882990d8a)) (q (w 0xae42af823f0b8a 0x1b6a13dc03f02d2 0x35ec59f46c9971e 0x17142ca827b0fef) (w 0xfc15c855f047e 0x1b544ab427b82d2 0x45c313824d02e6 0x2cec011801d1e02)))) (q (q (q (w 0x8044e08237000e 0x45e0b484a905f2 0xeb20b9ccd5046d 0xacc0b9822b07da) (w 0xeac4414173848e 0x5ce0b9824d056e 0xabc1f7869b0499 0x1b5c36e86bf02e6)) (q (w 0x5a44bb8117087e 0x16442cc85cd00be 0xeac78d41178b8a 0x8fc08b827a82e7) (w 0x1b9c54b86c8822f 0x2cdc58a42af92ae 0xaba15ccd8307fa 0xfc0b482b90d7a))) (q (q (w 0x45e13d81170ca6 0x1a1c32e862116e9 0x9ee7658685156e 0x9ec33e86d50dcd) (w 0xae673386d6855f 0x26fc15782d70cfd 0xb5e0b48caf007e 0x157e2e28ce912ed)) (q (w 0x1b7216bc16905ae 0x286442f46278cfa 0x11d4242869b8dd6 0x17743118b73140e) (w 0x360c59b867f15e2 0x9ec16b899d0c4e 0xb5e08b8169007e 0x1b7459f843f12ed))))) (q (q (q (q (w 0x8fc2e2859502d2 0x3ac42ee462785ae 0x189c32d864312ee 0xb5c11f85c5022e) (w 0x25da08bc169133a 0x5a408b824d1576 0x33ac16b823f0b8a 0x1dac4fc411782d2)) (q (w 0x149c05b87b5112e 0x337c4628a41088e 0x48c1ff84171196 0x8dc42d8445136a) (w 0x5a41d582910526 0xe3c2cc85710b9a 0x230401f88bf022e 0xb5c11f85c512ee))) (q (q (w 0x1b5c03e8d76816f 0xddc3b3897d05d2 0xfbc44b890304b2 0x45c1c78169118a) (w 0x8fc2e289771192 0x48c65e889d05ae 0x1afc1d4823710b6 0x5a444e80b7049a)) (q (w 0x22fc08b85990b9a 0x8fc2e28977007e 0x45c0b48c4b05ae 0x173406f8168816f) (w 0x8fc2e28599022e 0x258446540df85ae 0xf0426189cf0c4f 0x1cac37f89a9063a)))) (q (q (q (w 0x8ac4438ac10302 0x21c406f889d075a 0x5a401f88bf1182 0x17142cc85710b4a) (w 0xb5c11f85cd0412 0x91c1258117071e 0x161c55740b7816e 0x33a44cc40df8d7a)) (q (w 0xb5e65786dc822f 0x116c1fe86210722 0x33d408b8ac51812 0x33d411f40df81be) (w 0x1b7a06fc0df0d93 0x220e733885f8752 0xfc0b480df016d 0xfac4f086d8807f))) (q (q (w 0x26f465789be816f 0x5a64c5852281bf 0x18d236cca190499 0x221a333c5e90cce) (w 0x23760c38191157e 0x1b6a473c97b1181 0x93473386e901be 0x8fc46a869b0cbe)) (q (w 0x37e01f85c5137a 0x23d611f81171379 0x934733867d0dad 0x235447a827b062a) (w 0x25864de823f007e 0x177423a82b7140d 0x2bc44ce8b73090a 0x25846c18ed51bb6))))))) (q (q (q (q (q (q (w 0xc4c1268e671616 0x37c47a827b062a 0x26f401f823f11aa 0x9347338e4a91eb) (w 0x8fc46a8685062a 0xfc24b0c9bd007e 0x29c5aa8e2f0792 0x1e429780a9013a)) (q (w 0x142433e83a106ae 0x1b5c36d8f01156a 0x1b841268b3f07fa 0x197c32e86530dc6) (w 0xe4408b8bb312c2 0x8fc46a80df11ea 0x12a203cc9bd007e 0xe463428bcb01b2))) (q (q (w 0x1054370823d115d 0xe443298595167e 0x160c01f89770b9a 0x230211ec0df00f2) (w 0x221c61f885719be 0x15c445f823d169e 0x10541ff8b791d2a 0x36412684a7088e)) (q (w 0x2cfc21f8687062e 0xe4432f85950ca6 0x1e44bb85830b9a 0x22fa11ec03f01be) (w 0x216446088cb19be 0x8f41e483e5066e 0x129c223871b049a 0x1a1c17a831701b2)))) (q (q (q (w 0x2cfc1ff8415087e 0xe4432f86530dc6 0x25dc2e68e9516f2 0x16542c18571007e) (w 0x36da06cc0df00f2 0x1acc4ce8c671cde 0xf042618a411196 0x22fc54d872b1352)) (q (w 0x216c46089b70ae2 0x37c03a8078847b 0x2a5c30d8ca280eb 0x111c46586b3136a) (w 0x22bc62d87911482 0x1d445f823d0242 0x82442d88870302 0x23042e68e9516f2))) (q (q (w 0x3644db83fd10e2 0x160c2c885950b32 0xfc06f857100f2 0x36c203ac8bd007f) (w 0x397203cc4d3065a 0x1e206cc2a7053e 0x1b8460940798326 0xe944aa40df8d66)) (q (w 0x1a841ab8107049a 0x22ba17ac9bd134a 0xa8c46343a587ca 0x8fc1e58ce5077a) (w 0x2272269c8af05ba 0x1dd238dc85b0246 0xef23bac8af11ba 0x332a3c8c2c90586))))) (q (q (q (q (w 0x23fc45748578b2a 0x38146cb48d587ce 0x8b611685c691eb 0x2d6c42d8e130781) (w 0x1ed43d687331352 0x1eb60c084cd19b6 0x216c69b8e051319 0x26dc01f8e950c36)) (q (w 0x8fc775851703d6 0x2bec2528b408f6b 0x1ed44bb8b2f1506 0x232c4ce89b50d66) (w 0x3bac43881810f5a 0x12723d6c23f136e 0x1ebc4b685231642 0x1cb439784090802))) (q (q (w 0x1ed604181dd17be 0x8342e4859910e1 0x211c25d87b50412 0x1eb6464823f0f5a) (w 0x26b23dacc39118d 0x20c4cb88c51dc6 0x232c464823f0976 0x48442d83a7133a)) (q (w 0x26dc3d6812f113a 0x258674a884692ab 0x1eb4090885b12aa 0x17a446247ad847e) (w 0x3c0c33784a50b9e 0x232c047849f133a 0x18445908519118e 0x25b458c8c571c9e)))) (q (q (q (w 0x1cbc45789a9104e 0x2d6c11e872b0e5a 0x3a5442d8d370242 0x15c44bb8591085a) (w 0x7ac46489b70b4a 0x6043d685170aa6 0x171411f8eeb10e2 0x3c04126423d847e)) (q (w 0x111c6688c390cdf 0x8dc57c88c71c0a 0x70c0c08ad316ce 0x7ac46489b7007e) (w 0x82411e88470a2e 0xf024aac23f0b92 0x1e240c587c50afa 0x25b424e8449154e))) (q (q (w 0x1cbc28c84091352 0x14ec0ee8bdf0e56 0x8c442d81210a8a 0x1724104895510e2) (w 0x12ec3d6823f0b4a 0x8f442380831192 0x348428c8b708a77 0x21c4106818116ce)) (q (w 0x20c29d85710b32 0x8fc3d6823d108e 0x2d8c44e423d9192 0x7dc43680930a33) (w 0x6041e087c10e66 0x26a457a8e9c8a77 0x14bc08c81d10e56 0x3a5442d853b0986)))))) (q (q (q (q (q (w 0x2d9c36b88470dc2 0xffc21f81810412 0x2ef443885dd0b9a 0x16542cc8167177e) (w 0xfc2b889770b22 0x22fc2a988c9047e 0x8fc2e289b7047a 0x8f44ae85c4847b)) (q (w 0x22ba11ec23f0b4a 0xfc787453b8652 0x15f62e2823e8a8b 0x1eb601f8e71093d) (w 0x240c14c8f0d05cd 0xfc1f78645112e 0x113c2e886668f8b 0x1fcc41387c5118e))) (q (q (w 0x1e943ce879f132a 0x12ec36b86e10f5a 0x231442383ff087e 0x2efc5bc88cb177a) (w 0xfc4bb859102ce 0x8f444388c9047e 0x15f44db86c91182 0x1f5c2e88b688ccf)) (q (w 0x1d543d6479f899a 0x1d5642384bb0f8a 0x1f5c3cf8a7f0551 0x23147028755118e) (w 0x8f444389b7007e 0x133446488470976 0x230433388bf1196 0x8f451f42a98d92)))) (q (q (q (w 0x18445d08d5a8eab 0x1b5c35483e9115e 0x25dc2cc861b10e2 0x221c11f89b70b4a) (w 0x169636488c1047a 0x1aa41e581870ee5 0xfa437286eb115e 0x8fc2e4822710e2)) (q (w 0x221c465889d0b4a 0x89e36488c1047a 0x199c45f82a90eaa 0x25dc3708cbc8553) (w 0x15f611f89b70afa 0x151434885e30ced 0x27cc40288971206 0x1e743cd83ef132a))) (q (q (w 0x12ec35487ad0f4a 0x151632484cd108e 0xfbc40289030ced 0x1b5c2ff87ad0f36) (w 0x15f44628e050a8a 0xfc46582a90c92 0x230411e8887136e 0x12ec33388bf0d92)) (q (w 0x1f8a154c8c9108e 0x381478187ad0b9e 0x221c01f8c7b118a 0x211c25d86c9047a) (w 0x26dc4da85ff1192 0x2e4c57d8b2e8a8b 0x1514252861b12ee 0xaa44ce89b50d66))))) (q (q (q (q (w 0x2de4333823f136e 0xaa611f823d110e 0x133424d87d90919 0x33bc3d244a5880e) (w 0xe3c44b849b04b2 0xfbc1ff8119113a 0x2ef429783ed1c06 0x1a2c27a84a5117e)) (q (w 0x211c25d88c1136e 0x232411e888716f2 0x16444bb8571088e 0x1b2473c8009047e) (w 0x1512154c2a9007e 0x178415488cb02ce 0x221c5bc86c9007e 0x22fa154c23f047a))) (q (q (w 0xfb45df857d044e 0xaa4462861b136a 0x221c36489b712ee 0x8fc2e2823f047a) (w 0x2f61f780bc844f 0x380c2f7838f12f1 0x231457782590ba2 0xfc46385df0702)) (q (w 0x14ac1ff88970d16 0xeb211ec52f0232 0x2bbc5858f170d7e 0x26f411e8c01189e) (w 0x14bc0a6889d14c6 0xfc1f788bf1762 0x8fe26684c3044e 0x2c2c154c8db0dad)))) (q (q (q (w 0x173446e8a78894b 0x2cdc5774545937a 0x15f4600823c8afb 0x53401f889d07de) (w 0x24238414d8a5e 0xfa455e8e270c8a 0x9343298a0d12ae 0x185435285db06ae)) (q (w 0x26d435986a10c46 0x8f601f88cb133a 0x22745f4871b143d 0x8ac4af83ed0bfe) (w 0x21f22bec9bd0b9a 0xfc46e837f0fb2 0x113c44b89bd0b9a 0x25b443e45a5918e))) (q (q (w 0x2fa438d83750ece 0x16944578a9d113a 0x15f42ed86a7063a 0x8ac5bc83ef112e) (w 0x231420385710b9a 0x59c45f89771452 0x154c4de82270b8a 0x8fc11e88cb007e)) (q (w 0x15f611384c30aa6 0x1a9407c8d0d0225 0x3e62c886b90a2a 0xfbc5bc85a514f1) (w 0x26f432985c50ae2 0x154c11f823d0afa 0x9b2089c2270986 0xffc20388c507da)))))))) (q (q (q (q (q (q (q (w 0x36e407c83fd0226 0x26f42e6822b1196 0x130c2a9823f047a 0x3e6113857d0cba) (w 0x173407c88f3117d 0x154c11f823d137a 0x7f207cc4c3044e 0x26f446085cd0b06)) (q (w 0x1bac62183e28227 0x22640ce8bd91432 0x26620fec03f0ad6 0x230411fc1fd1b06) (w 0x89c26180f90226 0x7f44cc862119ce 0x130c07c81131182 0x8fc4de40f9844e))) (q (q (w 0x26643108ce7044e 0x44e4de822703fa 0x231435485d11449 0xfe42798bc30dae) (w 0x177c46588c70c92 0x2422389bd136a 0xfc329865d08e6 0x7f41c183fc83fb)) (q (w 0x1b7a11fc9bd0cba 0x1af40d886e9190e 0x35c44de83fd1332 0x15f636b89bc8707) (w 0x231444e8811112d 0x2f0c57988af07de 0x1b8406f824d0362 0xfe42be86a90d7e)))) (q (q (q (w 0x232c2ef823f0706 0x19244de803f136a 0x194c463865d0cbe 0x101c19487e08363) (w 0x174444e88bf115e 0xfb426d88cb1882 0x2664637824d118a 0x1884311861507fa)) (q (w 0x194c46381b10bfe 0x3e4113865f0cba 0x9ba0d8c113137a 0x17ac31d80f1009a) (w 0x24ac50b84d30772 0xa8c40b88130e22 0xaf445788970d22 0xf2c1ed83ef0ba2))) (q (q (w 0x232c35488c7049a 0x30845f28a190dd6 0x266463785dd118a 0x18843118615172a) (w 0x1a0211fc9bd0bfe 0x9be2c586eb05a2 0x44c0d8823f0cfd 0x89a089c22701f2)) (q (w 0x379c27741b18cfe 0xe0e37286bd047f 0x1884089803f161a 0x26f411381b10c2a) (w 0x26744df8dba89a7 0x18542698509047e 0xfc0d886210c46 0x6c608989bd044e))))) (q (q (q (q (w 0xbd64de82f51339 0x17a42ad840b1e85 0x1ac441387bf103a 0x18d451287f50ff2) (w 0x22bc17a88cb0ba2 0x1af428483491882 0x93446285db09f2 0x1884311861507fa)) (q (w 0x26f436282270bfe 0x28921a4c8c7089e 0x134e22785d114de 0x15f64de89b51196) (w 0x17d41fe841b09dd 0x177c2be88c50746 0x194c4638349136a 0x6c4324865f0cba))) (q (q (w 0x23044de80f9044e 0xfbc1c041b18226 0x1a2c59b86530bbe 0x44c4de81b1047a) (w 0x313434d44ef844e 0xfc3208b85090a 0x1a0c69845a5937a 0x1aa4126840705a2)) (q (w 0x1bac3728a19117e 0x231c2e880f9029a 0x231434585dd0b4a 0x26f40d8823d09de) (w 0x26f462682270226 0x28d45b745e3844e 0x53438988bf0d52 0x113c2e885e30ae2)))) (q (q (q (w 0x230407c85a5118e 0x1a2c27785dd118a 0x44c4de81b1047a 0x129445f414d844e) (w 0x1fd441385e9080e 0x289431a85ff0d52 0x231c22785d10afa 0x23140a686490ca6)) (q (w 0x23040d8823d09de 0x89c01f89bd0226 0x339c2e2411381f2 0x19fc0898227135e) (w 0x2db42ad414d844e 0x26bc0a641b18bd2 0xc620a6c2270226 0x1a14621862507de))) (q (q (w 0x18d432486e70cfe 0x44c5bc82270ba2 0x113c24687bd142e 0xffc515423d81f2) (w 0x2fa438d852706ee 0x2efc45f83ed113a 0x1ebc11e88c50c2e 0x12343e087bb0ed6)) (q (w 0x305446385df089e 0x3e401f857112ee 0x44c11385cd0456 0x8f60a688c10d16) (w 0xfbc44b83e90ee9 0xf2c22781130b9a 0x1b9437488c70c92 0x2304113823d141a)))))) (q (q (q (q (q (w 0x1efc2a2855a847b 0x113c2e88691102a 0x17842ee8b85118e 0x1a2c42b80f9007e) (w 0x53446082270226 0x25da252c23d0d52 0x13be2e286e11452 0x89c08984a5118a)) (q (w 0x8f60898cf5047a 0x164446088091055 0x171427785710b06 0x225c151811301f2) (w 0x232c1f488af07de 0x3b2a252c227047a 0x1712277c653163a 0x231c2528a8900f6))) (q (q (w 0xfbc53188af09de 0x89c089803f07d2 0x1ee0a6823d1196 0x15c42c185e71181) (w 0x2de46dc80f90b8a 0x22bc1f7807b0226 0x39b4293414d87d2 0x101c2f487e70f66)) (q (w 0x2e140b385cf117e 0x257c2c185950bfe 0x1ec462814d0b8a 0x3e401f823d1196) (w 0x44c11385cd0456 0x160c60a897680f7 0x59c60a899e81f3 0x15c42c1897712ba)))) (q (q (q (w 0x16d403d8887007e 0x89c4de85cd0412 0x211c04185c50227 0x8d4118807b110e) (w 0x44a0a6c9bd0b9a 0x10fc6eb88970126 0x25dc0b38237177a 0xfc2c185910b32)) (q (w 0x26f42e6807b110e 0x26f42e2814d044e 0x536742849c8227 0x216c118c23110e1) (w 0x26f40ee8d210242 0x2e74462423d8412 0x2e145fe85ff0b9e 0xfc32980f912be))) (q (q (w 0x8f439688270b2a 0x22fc2e285831182 0x89c4de85cd0226 0x23044cf807b110e) (w 0x17142b885830b32 0x1734104807b110e 0x393c451423d937a 0x160c09088c71182)) (q (w 0x171442d8ecb0ae2 0x225c42382350626 0x22fc11e80930106 0x221c2e682090226) (w 0x44e03d8227137a 0x134c5858ac1114d 0x197c37080b71082 0x360c7518dd70c92))))) (q (q (q (q (w 0x1ccc2cc89770c42 0x2d3c266848d0f82 0x15c422782270226 0x18846eb40b78412) (w 0x2dc425823d92ee 0x89c0498083112e 0x197c6c140b78226 0x1ec05b8886894b)) (q (w 0x3e442740b78b8a 0x24c0418897047a 0x8f407c8892847b 0x1ec01f80b70b8a) (w 0x89c0898b4f0d16 0x38f446540b78b9a 0x176c1fe85090d42 0x17fc31086e1118e))) (q (q (w 0x20b43428ecb118a 0x44c2b88ab70d0e 0x3e611383131182 0x232c26685d10361) (w 0x310445782f50322 0xff4126844f0d7a 0x197446385db080e 0x17fc31086230cbe)) (q (w 0x1a1c3428ecb118a 0x221c0898227156e 0x1a8446541b180f6 0xc4c07c81b0847b) (w 0x24c0418897108e 0x89c05b88871182 0x130c1a440b780f6 0x236c324865f0cba)))) (q (q (q (w 0x2adc34386851d96 0xc4c0898227007e 0x24c0418897108e 0x89c44388c1117e) (w 0x19fa05bc0b700f6 0x157c05b40f98dc2 0x2f3205bc113044e 0xff4126850b1c8a)) (q (w 0x1884311865f17b2 0x26cc01f86870d0a 0x225c04188470626 0x44c05b88870126) (w 0x26620d8c22700f6 0x211c18981b11d46 0x221c0498083112e 0x44c03d8227016e))) (q (q (w 0x44c08b8226816f 0xd2631086808363 0x3b2a269c113044e 0x30fc609824d1a32) (w 0xfdc1fc8621158a 0x44c57981b1007e 0x9bc1fe44ef844e 0x1b5c12686bd0cbe)) (q (w 0x89c0898af3187e 0x257c32e80de84df 0x2c2c1d18615166e 0x149c5cb84a081bf) (w 0x1cb439787af12da 0x2cc21d1cc99025e 0x15a4694844702f2 0x15f63298ed88a8b))))))) (q (q (q (q (q (q (w 0x15b4399817903ed 0x2b7c2f484470fd2 0x17742be88c70ba2 0x17fc2a28c6f1196) (w 0xe8c44e84ef04de 0x145c06f88c5080e 0x2dc0898227007e 0x37e03d88870362)) (q (w 0x136c1fe865d0d35 0xfc137861511b6 0x44c1138af30362 0x1bac16884d284df) (w 0x188461f824d0cbe 0x44c1138af304de 0x9be06f88bf0362 0x15b41ff84470941))) (q (q (w 0x7dc08c81790a66 0x204c399896d03ba 0x258c46343a3902e 0xf9c1c088c50ba2) (w 0x1a542e78329115e 0x134e08982270d22 0x9344628c4f146d 0x89c1f383db0702)) (q (w 0x1a52277c5cf0226 0x370a2c8c5bd181a 0x1a441d584c3142a 0x22bc1ed84ef049a) (w 0x22741c785910652 0x1ec44383a304de 0x232c35f86a9016e 0x37c45f8aaf0d66)))) (q (q (q (w 0x231a277c1130362 0x17742be84c31ab2 0x3c5c31088db118a 0xe8c113803f0dba) (w 0x1aa405b807b110e 0x22fc55786b31196 0x15f608981b101be 0xff426181fd09a5)) (q (w 0x13bc375865d17b2 0x1acc465857d0daa 0xe8c55786a90d7a 0x37c45f826f113a) (w 0x2dc0898227007e 0x37e03d88870362 0x230a0fec65f188d 0x188c667426f9ee2))) (q (q (w 0x9347338de88747 0x23440fe826f0746 0x44c03d822701be 0x37e0d885c50362) (w 0x2bcc05b8c991139 0x44c113807b110e 0x230422788c68363 0x1cbc4b684a112be)) (q (w 0x37c05b84070362 0x6c608982270c46 0x26d457f8c4f0bbd 0x6c446244d38c46) (w 0x89c08984d3117e 0x7744dc84a08363 0x2274463811f089e 0x2ef442d83ff1182))))) (q (q (q (q (w 0x2a5c36e86bd0756 0x37c05b81b1189e 0x26d403d888715e6 0x6c608982270c46) (w 0x1ec11383a304dd 0x8242e681b10226 0x2ee434341b18362 0x89c5d986211106)) (q (w 0x23446c781b10226 0xeae03d8dcb04de 0x19ba277c1fd0499 0x234413783ab03fa) (w 0x44c03d82271b96 0x17445af43ab8362 0x253c46586490e56 0x22bc75386ef089e))) (q (q (w 0x2e7c62083df118e 0x7f4462824d1cce 0x2dc08982270c2a 0x1ec44383ab0362) (w 0x13ba2bec0df1182 0x44c113857d0572 0x2fc406c42b98362 0x102c03c86350c76)) (q (w 0x219c59885d10fe6 0x23bc0c888cb0e56 0x176c457844f05ea 0x399c5cf8c41118e) (w 0xeac05b86650496 0x37c460807b110e 0x89c30a88c50572 0xe0c57740798226)))) (q (q (q (w 0x113c2e88adf117e 0x232c2ee85a5118e 0x1e4126865f161a 0x17fc3108615118a) (w 0x2dc0898227007e 0xfe06f88c10362 0x1e6460818110e1 0x156c2668bbd117d)) (q (w 0x232c4608b3107fe 0x26a4089803f136a 0xae403c81f70e56 0x221c1d580b701be) (w 0x113c3da42b980f6 0x1b5c35e82b9088e 0xfc06f88c10226 0xe3c19489888573))) (q (q (w 0x1b7c42d889d115e 0x399c4418c3f1882 0x26d446582b9049a 0x6c405b8113007e) (w 0xfe03d88870756 0x30da15cc6d70225 0x194c1bf86e7088e 0x219c39588c71352)) (q (w 0x18845d9807903ee 0x2dc08982270572 0x230403d88870756 0xae601f857101be) (w 0x1e47138867118d 0x2dc1138bb307fa 0x230403d88870756 0xfc35e857101be)))))) (q (q (q (q (q (w 0x44c15c86bf049a 0x188407c40798362 0x44c15c822700f2 0x89c089855f007e) (w 0x1e62b885c4807f 0x93201fc03f00e9 0x134c35f807598d2 0x32bc629407b9616)) (q (w 0x19fc36e86d70cbe 0x2dc3118ccc816f 0x3e658f80b681bf 0x1b6c3778a730759) (w 0x117c1f683fd0d7a 0x44e05684a716e6 0x27020d8c08103ed 0x20dc41385e907fe))) (q (q (w 0x231c46288cb0ba2 0x17fc01f800b0226 0xc5405b86230c42 0x36ec2ee8a07061a) (w 0x1a1407c82cb1886 0x2e4253411381be 0xff41f68227890a 0x188437386eb0d7a)) (q (w 0x24b444d42b98012 0xff217ace6b116e 0x1b9c37586bd1042 0x1bc44be82f500fa) (w 0x225c17f8621007e 0x2dc18a81130572 0x36ec2ee8a07061a 0x1a1407c82cb1886)))) (q (q (q (w 0x89c1fe42b981be 0x1b9c37586bd07d2 0x188408980090572 0x1a141868315016e) (w 0x44e06f80f91886 0x1af41fe848515d1 0x2dc31086e70dd6 0x37c07c8c430226)) (q (w 0x3e603e855c81bf 0xfa47328e2f1601 0x14241f3827b0a5e 0x25dc329867d1aae) (w 0x31046ed81171766 0xd5c12580b70c42 0x37c35f86db06be 0x34dc07c842a8227))) (q (q (w 0x35e207cc03f110e 0xfbc44b86890fe6 0x9ec297811901f2 0x1ba408b8bb30a12) (w 0x1b6c1d0835f007e 0xff433e86490d7e 0x44c32986210cba 0x3e605b80df1e02)) (q (w 0x3b52089c9990dd1 0x44c157893301f2 0x37c35f86db06be 0x355a07cc0b70c42) (w 0x3a9c5408bb312ee 0xd7c1d0811301f2 0x37c35f8f010db6 0x2de05b86210c46))))) (q (q (q (q (w 0x149a06fc03f0ab9 0x1f406f40f9899a 0x1ee03d80b6822f 0x219205bc03f1775) (w 0xb343754227807e 0x9ee32f8a071c4e 0xabe34989dd106d 0x148215cc07b1179)) (q (w 0x2eec40243838ae2 0x17a2205c67b0757 0x484291442b880a 0x1ecc34f44d38a8e) (w 0x15f601f87868abf 0x26a42c8c03f0d11 0x16f64f985908b4b 0x170a2f1c03f0d3d))) (q (q (w 0x179e19485c3807e 0x149a2fac55f0a4d 0xfc42646118f66 0x199e3d985e28c4b) (w 0x1e8c0fd851f0941 0x19de6ae86888a3f 0x149a340c09303f5 0x1a0e2ad81fb0932)) (q (w 0x38a34ac96d0de1 0x1bc234dc0a10066 0x5044b446c9926a 0x113c2d64035806a) (w 0x1b5638785e28b5b 0x1cc07246df83a2 0x1cae08581e08e27 0x36b2015c02b0889)))) (q (q (q (w 0x17c436b4755807e 0x1b5c2a786dc8ecf 0x1dce50b86f08a9f 0x37ea3bac03f1259) (w 0x116c691479d814e 0xd123cfc4a70952 0x13042904107820e 0x1ed60bc8a8e8f5b)) (q (w 0x156a3ddc4b703f1 0x92c77047bd8d1e 0xbe019802e8f83 0x17e62fc82f30951) (w 0x1b223e2c0a70951 0x41427846c9889e 0x7da2b1c5090ac6 0xfc33147d99942))) (q (q (w 0x1f8e4e38a5a8fc3 0x1e123f3c44f0ab5 0x2c6407784fb0092 0x443df8947106a) (w 0x1f3c34f870f03ee 0x21946d6843502fe 0x1fe657e88c48feb 0x11c008829f13d9)) (q (w 0x1c3c3e781f7077a 0x202634489730d3e 0x204629b853d0f1d 0x1e3a3ebc6950fad) (w 0xd12259c4b3095e 0x201a409c4e909ce 0x2ab434f4815807e 0xfc41b4817880e))))))))) (q (q (q (q (q (q (q (q (w 0x20ae55c81f49043 0x35c00e816b0079 0x11142fd84a9050a 0x186c20b85cd0dba) (w 0x35e3b9863a807b 0x2c9429288d91119 0xa16097889c82d7 0x198a3b9cf551185)) (q (w 0xfc06b483595da 0x213601f89189083 0x1e1a427c65f0d09 0x18fc15d47878652) (w 0xaee17e805f059e 0x190a42bc03f1249 0xaea432c6eb059a 0x1a1425384a904e2))) (q (q (w 0xfac18980a90d0e 0xaee650894e84e3 0x219e23582b50c8d 0x2042608b4b03ed) (w 0x21f62338c9090db 0x257a441c22f1ba9 0x77a446cecb051e 0x180450f4899833e)) (q (w 0x22de04984a0914f 0x23660978b0f1931 0x205a157c5d1055d 0xfc2d94817807e) (w 0x36b470c85228b67 0x2d4a46ec8370f5e 0xfc1d548ef8b2e 0x3e620380f88757)))) (q (q (q (w 0x22fa244c4891c15 0x2ab42f148f39a2e 0x24d628584f49233 0x1194322494f8db6) (w 0x291c23585de92ab 0x1a407049699a96 0x221c6cc899e80d3 0x12ec24f4979917a)) (q (w 0xe8435b8e909313 0x262e20c8b168743 0x23024c6c0a90951 0x231445f88cb18f2) (w 0xabc4654997918e 0xabe01f88c7118a 0x244a4cfc58b18e5 0x1af408949138a7e))) (q (q (w 0x14fc10c411387f2 0xfe426d8d28935f 0x1ae427086a4936f 0x26f65d389c09373) (w 0x211a4dfca2111a1 0x27064388887041a 0x1dca350c6b30d41 0xfec4e249c782b2)) (q (w 0x82e1058a08938b 0xa5a4e7c58b1995 0x8946764297862e 0x1eb637b87ac93c3) (w 0x16a3ddc6f70f75 0xfe443c405b8dea 0x6f601f81bc8deb 0x252a43cc0051379))))) (q (q (q (q (w 0x1bdc60b42138426 0x26f632e86ea9297 0x3c720b5c51702d5 0x8bc64749f9807e) (w 0x21b6182886c9413 0x273202dc6c500b5 0xfc51346f38de6 0x20ce37b8832939b)) (q (w 0x251250ac6f71529 0xfc4724945807e 0xcee01f833a91cb 0x1cea37bc6f710d9) (w 0x1e0445f473b8322 0x2866608849c90db 0xc2639e87590611 0x1a9250fcde30de1))) (q (q (w 0x1ee40fb4a259cea 0x3d3c33f43c18782 0x1ee66c386550d0a 0x7040dd805103d1) (w 0x186478a85f680a3 0x289e1cc864e8377 0x1f9a515ccbb0ab5 0xcfc35347e78322)) (q (w 0x1540e04a3589d6 0xddc1a58330946f 0x47c2d9433186f2 0x8240f288d0947f) (w 0x1ee63dc8b849483 0xb6675382d91619 0x22ba523cc0703ed 0x230445e88470b56)))) (q (q (q (w 0x31b22d5c887007e 0x4e40844a51807e 0x29be35d8de88213 0x7d2028c05103c5) (w 0x35cc2b74a73880e 0x209c2f74a798ada 0x191a53dc5cf106e 0x1e1a53fc6411b8e)) (q (w 0xfb46c74a81807e 0x2a762618522952b 0x2fda0d4c1a91185 0x275c6dd4aad88da) (w 0x19546264aaf8cb6 0x2aee35b8df2956b 0x11b429789fb0ad5 0x27ee74584e715ca))) (q (q (w 0x5ba450c8a11cb5 0x29fa55ec0330452 0x1f7c57e4abb9576 0x26f41fe47df9b9e) (w 0x4a44f649bd9766 0x93255fc3970262 0x2262185c30b061e 0x199c66d430f8216)) (q (w 0x214182893c9133 0x2a9601f8aa4927b 0x302a562c5a50919 0xfc3784ad3807e) (w 0x2bb601f880a95bf 0x1282577c92b15bd 0x1272578c6f112da 0xd840b74af9889e)))))) (q (q (q (q (q (w 0x464652436182ea 0x604728886e95f7 0x28a2437ce431166 0x186c4bb4b018cbe) (w 0x2c3e3598a96961b 0x1f8e01f8cbb0fc5 0x20ba28fc70f0a3d 0x282c6ad4b158546)) (q (w 0x25ce4f989730fca 0x36ca505cb0f0499 0x285c31a4b178622 0x2304463844f0de2) (w 0x187c4884b1d807e 0x362a30fc3ff1c0a 0x113c2c885e30a3e 0x164663451f8126))) (q (q (w 0x2c7e49989750952 0x129c63d841518e9 0x124c15c88610952 0x15dc01f87f490c3) (w 0xa840458752965f 0x2d2e0948e609677 0x2d3e23c84810c69 0xa0614082770bd5)) (q (w 0x19ea432c65b10c9 0x10f621d843d127e 0x3a9c4ce8b0f171d 0x1d6e2ec875a927f) (w 0x176420d8d3317f5 0x2d562cd8ec896a7 0x230a5adcf410db5 0x22a25afc85b1c42)))) (q (q (q (w 0x14fc4034b679b7a 0x2db6151894096d3 0xfc331873311a9 0x227408f85b5138e) (w 0x38fc45148d590b6 0x3212451c11f0ed6 0x119c6fd88471a22 0x257c464885105b6)) (q (w 0x86436985710bfe 0x228c3ea882903f2 0x154401f88d51182 0x271c5f4889d119a) (w 0x3a216dc85b0b6a 0xddc00980870872 0x24dc0e8816302c2 0x1f8439987230ed6))) (q (q (w 0xfc0fc821908fe 0x47c2da89c70aa2 0x216c16d889714a2 0x3a65f4889d119a) (w 0x225a0b0cb3d0015 0x1f401f82f90ea6 0xa644ba88c5094e 0x195459141638aca)) (q (w 0x52417c8607056e 0x2c0b1889d07ca 0x2ba4253856500be 0x7e62cb8a5e82c7) (w 0x1a1a16dc03f0d29 0x20dc17f88270be6 0xb6c4c488c9125a 0x28c221cc407007e))))) (q (q (q (q (w 0x22f44d184ed0356 0x15964f48a888357 0x17ce01f8da115e1 0x32741fe861f15e1) (w 0x17641be8a8f06b6 0x15bc22385650be6 0x2c4c184ed14aa 0xfc04f8099014a)) (q (w 0x2f2052c49300fa 0x1f405285f31ada 0x2f622381ab0926 0x31dc14c83e5119d) (w 0x225c03e803f0c8e 0x9c2fe88c51b3a 0x15bc276800b004a 0x2f62ec8a03017a))) (q (q (w 0x1e8c24f84b912b9 0x17cc223869f0ada 0x1f410180bd1b42 0x2944238553007e) (w 0x36fc2b240a58356 0x2942738ba31306 0x29dc21c8846814b 0x268c44b8bf9117e)) (q (w 0x1c03e80b1013e 0x9401383af118a 0x12d459085f48163 0x1d3c15640bd8942) (w 0x63c68381910357 0x1d4c4968ca5057e 0x22740c883a48873 0x198c399843903f6)))) (q (q (q (w 0x2c6c4e043a5807e 0x3a5405f44398146 0xaec090885b0872 0x4bc44e83e5115e) (w 0x1f4317800d074a 0x225c45f80b1110e 0x9401383af118a 0x3d9a05fc8c3007e)) (q (w 0xb9c1df8253058a 0x20aa1dec3bd05d6 0x362422484b10b76 0x28c45e8e050be6) (w 0xa8405f85b51b1e 0x22bc0c882bb077a 0x4bc093889d07ca 0x1c443d187b3074a))) (q (q (w 0x225c331869f132a 0xfc317868b00fa 0x23040588887001a 0x9c1d788c5117e) (w 0x2f46c440bf804a 0xfac44e812f0d2a 0x2d442388bd1c0a 0x1f445f80bf0142)) (q (w 0xebc462800d007e 0x2c44438025004e 0x9c01185331182 0x2f636a81f6816b) (w 0x2fe05a80271521 0x2f21d2c4e71745 0xef6058888700fa 0x204422c8d5f14e5))))))) (q (q (q (q (q (q (w 0x12b450f43bf8f32 0x22bc682818d077e 0xfc46c889d07ca 0x77428d8218877f) (w 0x1e943cd87330f96 0x15ac22385710942 0x5e41df84c30ade 0xfc317807d077a)) (q (w 0x154c0588887001a 0x381445e88c5117e 0x9c1d780b5074a 0x17ca006c0bf004a) (w 0x1f42b783bd888e 0x157c53943bf874a 0x16146ca4439807e 0x111c44e856907ca))) (q (q (w 0xefc0bc8b310b62 0x231403e84390986 0x230c1d288bf110e 0x17fc3a18ada8873) (w 0x10d452684450eba 0x111c6c4856908f2 0x1cbc598882712da 0xefc0ee81790e5a)) (q (w 0x1f4261851b09f6 0x221c00e862f0d16 0x10e446188c5117e 0x22f41d28e05001a) (w 0xebc05880b5017e 0x221a1dfc025004e 0xef42b640bd817a 0x2fca05ec0bd02f2)))) (q (q (q (w 0x21c421cc6630e66 0xf9445780bd0b0a 0x230c1df88d9113a 0x2fc45e8e05001a) (w 0x2c4443803f00fa 0xebc05a83a5117e 0x34da006c025004e 0x8242bf8585166a)) (q (w 0x2fe10485c7017b 0x362426185bb14e5 0x1a7c22387a30ad2 0x231445f803f0be6) (w 0x363c05188bd1186 0xebc05a83a5017e 0x8c012801d004e 0x34058807d000e))) (q (q (w 0x23321dfc03f0abe 0x14fc09781751c9a 0x932222ca730a4e 0x5c401a8315073e) (w 0x7640eb88511b1a 0x111c3d1856f1b12 0x22fc01f85f30d3e 0x22f44618209118a)) (q (w 0x36241c788a0806b 0x96429285bb02ea 0x130c01a889d025e 0x225c1df8667088a) (w 0x28c05088bd1c0a 0x230c6c788d104de 0x22fc0068209017e 0x2c444380b5074a))))) (q (q (q (q (w 0x7401383af118a 0x1f40038023004a 0x7602a8be0801b 0x28c445e807d0be5) (w 0x3400e856f088e 0x2c2c78dc8803b 0x145c006801d09da 0x10e4457401d8bc2)) (q (w 0xffc46c889d07ca 0x1f404e89c11522 0x21c40528887007e 0x1642b784c3003a) (w 0x25b423c8d88804b 0x2fcc598872f08b2 0xec526402782fe 0x270446880bd006b))) (q (q (w 0x216c3838799004e 0x4640908127025a 0x221c2a9817f1c4a 0x3a5469b402790e2) (w 0x2364050c9c111a2 0x9c45783e5113a 0x130c01288bd1c0a 0x10c02c856f0ada)) (q (w 0x221c317807d0012 0x742f08517014a 0x15bc1de88bc804b 0x9400584ed1462) (w 0x178428b800d00fa 0x9e01f8438804b 0xd40b740b1915e 0x8244688d370b8e)))) (q (q (q (w 0x221c03e80bb0162 0x3534526403590e2 0x8244688d371522 0x22bc01a84391242) (w 0x13b40d980f701fa 0x21c401280550016 0x3401f807d003a 0x20d200ec0a5110e)) (q (w 0xdf418e812f049e 0xd6c51886a7113a 0x280c00584ed0eb6 0x145c00e88c50bb2) (w 0x294443800d007e 0x9bc2c28d36803b 0x46402c8c050aba 0x1f45448a450ad6))) (q (q (w 0x139c0528887007e 0x2a22012c01d117e 0x9402a800b01fa 0x7600e88bf001a) (w 0x824012c5cd04dd 0xfc03e855d006b 0x2c0a38c05110e 0x7ea052c119001a)) (q (w 0x29429740b18daa 0x296006800b09d6 0x280c462803f14f5 0x231444e80a504b2) (w 0xfc57d40b585e2 0x16aa05dc8af0322 0x26ea05ec5c70412 0xffc05e88c31b1e)))))) (q (q (q (q (q (w 0x22bc0c880bb0a66 0x59c443884707ce 0x2bc055809b117a 0x29400e88c100fa) (w 0x17146938eb28157 0x29b41ff87df119a 0x23140b188c91cd2 0x2ac44b86490926)) (q (w 0x2ec20a8a6c8177 0xffc05a40bb8926 0x6444578a6d07ca 0x7446088c90dee) (w 0x194c42380ab112e 0x192405d88c31b1e 0x16450186450b9e 0x2ac00680b91216))) (q (q (w 0x292055c493110e 0x24fa052c0ab013a 0x2ea45c240ab85b2 0x14741bb40b58ca6) (w 0x175c3ee8709123e 0x1dac378892b0bd6 0x18047a840bb8cc6 0x2fe14a8ef8817b)) (q (w 0x82407bc5cd1b1d 0x211c58d8d4882c7 0x75e085816e8367 0x23fc03e8dfb1181) (w 0x766457812f1932 0x2da21d2c44f0eed 0x154441f43bd807e 0x27c09d8206877f)))) (q (q (q (w 0x4541b281e48873 0x3a5a08ac00900ce 0x231c2ed88c10676 0x2ba41fe845d08b6) (w 0x221c051841913b2 0xd961f5889707da 0xcec67c87b51181 0x3a042ed8add063a)) (q (w 0xfb4443803f118e 0xfac44b83e5115e 0x216c4a487c6888b 0x4440b74449910e) (w 0x11240a08033045e 0x6440518eeb1186 0x112644388af1182 0x82c2558c8910b5))) (q (q (w 0x1a7c405870f088e 0x143c2ec86a506f6 0x15c454685110a12 0xfb444388bf007e) (w 0x82e1fc83e5115e 0x230c46888f70fe9 0x2304443803f1dde 0x48448d437b90e2)) (q (w 0xdec25ac85b1a6e 0x230422488710416 0xfc1b284451bf6 0xfb444380a3117e) (w 0x12d2105c3e5115e 0x302a1b2c887007e 0x23041b2837b0ae2 0x221c438817f007e))))) (q (q (q (q (w 0xa8c49188c486cb 0x29e446384471d02 0xfc6ca83651bf6 0x22bc1f680a3117e) (w 0x82c46583eb112e 0x326c491436587ca 0x231c74082a3118a 0x22fc01f8449091e)) (q (w 0x225c45783ed0146 0xf9410588cb07d6 0xa8c491436586ca 0x2314223845d118e) (w 0x10644ec8ae907fa 0x225c10588cb06ca 0x28c1f283eb115e 0x156a105c00b007e))) (q (q (w 0x230422384cd0322 0xd964578c7708ce 0x39a41bdc6490d09 0x17444a88deb05fe) (w 0x25f450b8365118e 0x177434f86f10f7e 0x22bc45f803f1196 0x221c423808107ca)) (q (w 0xfac44b85e107da 0x111c1bd863886cb 0x254417f8e6915d2 0xa8c378897d142e) (w 0xf94457803f118e 0x211c1f588970102 0x1da1bdc3ed110e 0x216c4c585930222)))) (q (q (q (w 0x8241088a951382 0x119c4608f230576 0xf94457803f08ba 0xfb444388470102) (w 0xfac44b837b001a 0x3657483650bc2 0x7dc460817914f1 0x1c3c0b1803f0576)) (q (w 0x225c040803f0d3e 0x22bc1f68887108e 0x9ac2fe85d907d6 0x82c00688c50846) (w 0x28aa03bc3e50016 0x119c46084cd0322 0x17644658077088e 0xf9445788bf007e))) (q (q (w 0x9ac2fe83ed110e 0x82c00688c50846 0x111c57440778016 0x1dc46382a301ae) (w 0x9ac21185fd0b9e 0x22bc44b800d118a 0x2c01f83e507d6 0xbfc492400d8416)) (q (w 0x117463b40778532 0x14003800c8417 0xd961f6826e8423 0x1bea108cbab0421) (w 0x10844a6437b8046 0xe7e1cf8f288843 0x932222c07101b9 0xe7c222844998a2)))))))) (q (q (q (q (q (q (w 0x28c01983ed11a2 0x11160a08209152a 0x230c42385bf1191 0x12d64eb8eda891f) (w 0xd920a7c14f14b9 0x13f426b4365888a 0xb60168532888b 0x117c035805f00c1)) (q (w 0x18b2035c09d1492 0x1bca14ac443052a 0x26410344438a7e 0x203c1d245118336) (w 0x34f21d2c8bb11fa 0x2be228bcd430a52 0x2e2c0b3451b810a 0x14bc51286da8a4f))) (q (q (w 0xb5a2afc4dd0d6a 0x47c47f42d78c46 0x52c0a389808acb 0x15fe2738a8914aa) (w 0x79e1a08cb703cd 0x14aa288c2250a21 0xccc74b45938ece 0x6c610681b08667)) (q (w 0x235a106c6fd0e29 0x285c77645f390fa 0x38e22aec6f10aba 0x12c43c745f58b1e) (w 0x152c6d688070ae6 0x181e34f896b17ba 0x62c3e780ef0ab5 0x149230fc69f0f7e)))) (q (q (q (w 0x127232ac4070a7e 0x15ac223857118c6 0xe0c2b446958ade 0x53439484470f96) (w 0x53634a817903ee 0x20ba1c1c39906ed 0x49c3414695807e 0x147424f4683899e)) (q (w 0x152a34fca15096e 0xa3c664454b9806 0x1bde16d8db48de7 0x7ea37dc03f123d) (w 0x61c43847158322 0xede22383b68e47 0x1e2419284cb0d2d 0x20043fd87fd0df2))) (q (q (w 0xb1c13f866b0ca2 0x24942198049002a 0x198c4ca8e1b05d6 0x1a244f986f11256) (w 0x35e2e880d708fa 0xc962e285830a4d 0x132e0558b0d1369 0x2d72331c5990b91)) (q (w 0x3aba041c0831702 0xebc46546898c92 0x15cc2ba875c875f 0x45608a89e08de3) (w 0x1ca62ba84ad0ab1 0x1f12396c0731565 0x232a397c3fd082a 0x34fc465475b9b0a))))) (q (q (q (q (w 0x1e1c5b286768eef 0x160c3fb479b8652 0x1ed626688be8f4b 0x1f1e3a887af0b51) (w 0x59a3e7c11f10b5 0x15aa3eac901149e 0x1a9c46547df8b06 0x18ac21f8a4e8d4f)) (q (w 0x1fd618f83b88c57 0x130c2e7868f0d4d 0xf3419183ba8d1f 0x1fee5fe88ca8fef) (w 0xf4639e877d07a1 0x1c523fec57112e5 0x12ec49e47158126 0x202e3b587e0900f))) (q (q (w 0x1e92407ccad1195 0x3a544e047a58b2a 0x3804126482b9a6e 0xa4c0bb482f98d2) (w 0x1f620bbc2950c5a 0x102a149c03f0126 0x11442ad440b807e 0x62c34147d9831e)) (q (w 0x1fe63fc88c88d07 0x2f6c41bcb7d0939 0xb8c41a48a18126 0x1e1e01f87870652) (w 0x36b241ac9a71195 0xfc2a88a271426 0x139e27388ca9147 0x232a1a3c68b068d)))) (q (q (q (w 0xce44654337866e 0x1ade35b88ca8673 0x232a35dc6bb1195 0x1a9446546a38d46) (w 0x17662ec88ca8d4b 0x177a467c9531195 0x1a6446545df8d16 0xd1634583448d33)) (q (w 0x86227ac68b09e9 0x1acc4654219807e 0x1ae635c88ca8d67 0x1b4a368c03f0da1) (w 0xfc36646d3807e 0x1b3e01f86ce8d9b 0x232a26ec4dd1195 0x139446544e189c2))) (q (q (w 0x13ce34584f289cb 0x232a27bc68b09ed 0x13ac46544ed89da 0x19e601f867889d7) (w 0x19d2339c03f0ce5 0xfc2904675807e 0x156601f85588a43 0x232a1a1c68b0685)) (q (w 0xcfc46546b58d6a 0xcf619e88ca867f 0x232a33dc03f0cf5 0x1a2c2ee48d5948a) (w 0x1eae01f87aa8bbb 0x187246bca8f1195 0x2cac465461d807e 0x1f2601f87c891b3)))))) (q (q (q (q (q (w 0xd9a485c9c51195 0x1a2c5de43678d16 0x248e5a388ca923f 0x232a492cbd11195) (w 0xfc32749119222 0x24b601f8bac8c9f 0x232a49bc03f15ed 0x2b74465493d951a)) (q (w 0x9e613c88ca927f 0x2efa4a6cbcf1195 0x240446549538d16 0x25ce3458c089203) (w 0x332a41dc03f1075 0x33ec46549758d16 0x262e3458c8c9303 0x232a4d1cc3d1195))) (q (q (w 0x346c46549a79a82 0x27166ba88ca9377 0x20e24ebc03f1981 0x37344654839807e) (w 0x26964d288ca9407 0x232a46fc68b11bd 0xe1c4654a139b76 0x285e5eb88ca870f)) (q (w 0x28b23b0c03f0ec1 0x1a2c66b4a1f8d16 0x289e01f8a74944b 0x232a515cc671195) (w 0x31744654a2d9a7a 0x1dc601f87709463 0x232a522ce351195 0x397c4654a499512)))) (q (q (q (w 0x1e8601f87a0949f 0x232a52ace551195 0x26744654a5d9d4e 0x297e76e88ca933b) (w 0x232a536cb051195 0x3af44654a759d2e 0x247601f891c94f7 0x232a120c03f0481)) (q (w 0x39fc4654a899a02 0x24a601f8928951b 0x21724a3c03f128d 0xfc109485d807e) (w 0xcee19d88ca8427 0x2642429c8531195 0xfc4c94991807e 0x2a3e3458c709327))) (q (q (w 0x232a361c68b0d85 0x1a2c4e64a959552 0x4ce01f8132939b 0x32d21adc35b1195) (w 0xfc48d4aa98d16 0x1f3601f87cc9237 0x21fa4e7c68b139d 0x59c465487f8d16)) (q (w 0x1d4e01f875282cf 0x232a56dce1f1195 0x25c44654add9e5a 0x11be01f846e92e3) (w 0x2f723abc03f0ead 0xfc17a4ae9807e 0x8fe345823e85eb 0x232a578cf031195))))) (q (q (w 0x26d446546a18d42 0x2b2656488ca936b 0x232a404c03f1011 0xfc18d4af79b46) (w 0x1b2601f86c88637 0x26ba3ebc03f0fad 0xfc46e49af807e 0xe861d088ca91bb)) (q (w 0x253a4cbc68b132d 0x1a2c157494f8d16 0x267e345899e855f 0x232a33bc03f0ced) (w 0x9b99372 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(6,963884131992879242),(7,1188999232510689289),(14,133606435152015),(18,87971534667809),(19,265729972281516046),(21,1044945624603099271),(22,8486470643495065673878),(23,59847953079089831810809991),(24,12987016787981905813536),(26,10604445729),(27,7416311777694326096007),(30,1121523315909451977),(31,129),(40,4462669911486872350414054800654482),(45,1035928528602734689),(47,13892935819),(52,6494033124651959435403),(53,113813211979915),(58,1121528813870022824),(59,797231150879072294),(60,1843293),(61,16712081615),(65,827030392371196752716760342545),(75,23575750664013640577925126),(80,10604478497),(82,73450914547249491540689039),(85,16712098012),(88,17044175241230),(89,113812943659143),(90,8892389113700082729166),(91,413),(93,174244678749413909686316129146863970779174),(94,886401642377635721902182293551),(95,128102769434758),(96,13577312604388663763017),(107,2596433188423626103368691254378534),(108,277331515976455218006417620998),(109,53199119357155448965939336),(111,17594266599438),(116,74962071605560355104497695),(122,15101255887),(123,87971534602273),(124,103367400792108542871592982),(129,8080597252170094690443),(131,1089987120515678387),(132,64987511238522682488291475),(134,64383048328715367900954771),(137,136903896244412),(138,4462655047742924050855373231497355),(139,78617229123606),(153,9150666050926625734753),(158,109415387251655096578826282),(166,4442367676705420938909741954097166),(167,968389382498607239),(169,963857191877664907),(174,1072082975572320985181528924174),(176,968391028141801606),(177,10604380193),(179,995415378846400626),(180,1292581477406097430),(181,846816880043695580120248672326),(182,120410416398475),(185,136901614207129),(187,74962256302711064495333524),(203,27202970889757340920266758),(212,123155772473377),(213,14905446625006609326090),(214,8486497689285240144072),(216,10551749296388726538257),(217,1013396237485088799),(218,1058466323049701515),(220,9003029041347177382002),(221,1085497268072366249),(222,1117019163707097185),(232,1288047087694594070),(235,5903665252851260743816),(236,708172734500929640585205383199),(238,1288047087694561294),(243,544749839051600474697813344396),(250,1540279456911474758),(251,1288047087694594062),(252,123708481200285),(253,1288046537603203086),(254,132505916514461),(261,71032730763038616022532234),(262,145686498721798),(264,13893034119),(265,436899197472727065),(266,12987016787981636984849),(268,1585320401323098144),(269,34759827421229969580310534),(270,79171347030041),(275,53332488618016),(278,123709823377553),(280,123705863905308),(284,12685107368),(286,134155586912370),(287,69521278363136448215449715),(288,111234457600773039487164461),(290,222104838832168),(298,13208413748962376736809),(304,1121523315976298665),(310,1085494517279801526),(311,123155906756641),(312,1085481322133446801),(316,129757070663794),(317,1085496717980836013),(320,1612345298024603689),(321,9187564043226314096814),(322,100061396852759),(329,355810211233259546),(330,136355549880457),(331,8892371075658583056529),(340,9187577553474702426318),(343,1053968764427460658),(348,16712081486),(349,4722776342873476685838),(363,16712081577),(364,136905506914477),(365,335),(376,1531950),(377,100067437764751),(378,747786514375157185341655736334),(388,4132304886632550826000),(389,98967926202513),(391,56826413324833400894414988),(397,409845160357371918),(399,17833685210871661313736710),(402,133606166765783),(408,6287829244992428595538186706436102),(409,73450582451812417874075794),(411,102816485367922),(412,99517816004722),(413,55314960695216860261900319),(414,100617327632498),(415,102816350888050),(417,837769598330101875),(418,819754100241612915),(419,837768498751094899),(420,1121528814205739184),(429,1017933924591100018),(432,815239503753166984),(434,1008920128266493985),(435,1117022464725647475),(445,13892771975),(446,8523413693231168536710),(447,1558296054712582170),(448,1121528813870399662),(449,11437526291493953937430),(451,1017931727581429874),(453,118210789040295),(456,8892393606853006991505),(458,284752505349182113926925770781),(461,2103172047373022330904),(463,55315034689386229911437448),(464,9187564043223428407410),(465,136905372278937),(466,41210814413745933865844880046157168666),(469,369),(471,1058472919313989746),(475,7505387883296789250697935456788507),(478,544988887064903712),(479,544988886594748441),(480,27808651527870649867649038),(488,274751466596827176),(506,220457719136328),(517,62129386946608),(520,846849518089030855946956030024),(524,113812943519879),(528,118211392774279),(533,13208337187768711700553),(540,5903674260600472608903),(542,2596428230617843604473831256891406),(545,4464621029226963460152),(546,12470512455318239862802),(548,55314997849942927288221841),(555,32039633624114613744893962),(567,50583642456090),(580,111611974221965),(582,1558296054712647754),(583,12987588814957059964960),(589,1504246261309063238),(590,1504246261309063182),(591,1504246261309030414),(592,1504245711217672206),(594,136905372541101),(601,1837530776011939919),(602,71335294236808805858263178),(613,136905507004641),(617,12618117929806504124441),(622,118211795902578),(624,120410819158130),(626,117112149532786),(627,120410953375858),(629,118211661160562),(630,120410684416114),(631,1085488468556316829),(633,963886882650996851),(634,981901281160478835),(635,981902380672106611),(643,8523382168583599734931),(648,716158662482206859),(651,40379986168199147558125788063388024966),(652,442414),(653,100949253950924861789822993),(655,32342123373969347006685210),(656,1585320401323032608),(657,1540279456911474710),(658,1540279456911376406),(659,1094501717876883671),(664,118207566995527),(669,102262299353139),(674,4462672394016559073049172209033230),(677,240187269024894923367306575878),(679,1121523862779265176),(684,1585320401323098192),(685,1558295504352788506),(686,512545865875353730115111739414),(687,1121529912308179130),(689,121510397894811),(690,86441553675610017862246425),(691,129207382008015),(702,32438948806682),(703,1094495120404357279),(704,1914056233065988110),(712,416),(713,9187577554025263587538),(715,123709890822301),(720,1117025214511497416),(721,12618009843415447429145),(722,347),(723,10551974491763392094230),(724,6936839127603273488371326264623110),(725,8043708259925788590112),(726,100949253977952506867752974),(727,100949106358957323512569887),(728,26599578080272879938953242),(729,355810211233259542),(734,371),(735,12987016787981636993041),(736,10551803340134145040406),(737,30790016974870),(748,129208120270962),(750,15436898419),(751,15705333875),(753,428),(755,517946396499173398),(761,8670987648569691291822),(762,120410080764061),(764,70126220951337874474057905),(769,133605092925590),(771,123315156404074242401107993),(774,55616380669045303061651592),(776,1932092074401251350),(777,891425031574052344718489354278),(782,544983387359035417),(783,4722776351119813894163),(786,63779392733266),(787,136903291977842),(788,8855486620552029077654),(789,614091105900306089425457766568),(795,1914089222441812010),(807,66528238829624),(810,103367622153040725921095702),(811,132506923163821),(816,1121528812594897041),(817,15100805277),(819,343),(823,136900741759129),(825,1657386792527921232),(826,1657386792527921200),(827,63779392602162),(828,1657386792527724592),(829,1657386792259289136),(832,10551893420373029634070),(833,856757880895007686586643243027),(836,13356510187279153061935),(839,97863179329587),(842,32989308600346),(844,134705409843314),(845,6494042131851751071879),(846,9187428909396083916950),(847,826978101976098343806891646990),(848,136904365981810),(849,134155586650226),(850,134154512908402),(851,124258908258418),(857,16712114290),(858,136905641074802),(859,136905640812658),(860,16443416690),(861,16443154546),(864,134703866249397),(865,9150688560678224183411),(868,486447589735653418),(870,1693419988130267224),(871,1693419988130267192),(872,1693419988130136120),(873,1693419987324829752),(874,287),(876,129757137436840),(879,17594266632214),(886,86871888371745),(888,1747449987975569480),(889,127006882013353),(890,1035949424760234190),(891,481935193277063238),(892,213856219643910),(893,66527433523256),(894,216055242899462),(895,26296202859679909463449626),(896,213308745809960),(897,34456525915544702910005266),(898,222652312666118),(899,224851335921670),(900,1842038771873669164),(901,1896072624640409638),(902,1400676665629884454),(903,3514655),(904,3547451),(905,7563957791726800871560),(906,86441553765684210439544854),(907,3350797),(909,100065759387671),(910,3514641),(911,3547409),(912,7859263322892843270280),(913,85768014356507),(914,108202661326189092844003375),(915,3547421),(916,106390194929469434559586381),(917,66496823744058005826723980),(918,61964790780053343849029774),(919,7933054828629254725777),(920,4427475311459307946008),(921,3547423),(925,427444833521999235499864098696168592367630),(926,218256548134952),(927,220455571390504),(928,216059672625224),(929,3187043),(930,48362825755862776908226697),(931,162181455118376),(933,162179173138438),(934,164380478373928),(937,463901001343385614),(938,53332488683552),(939,34155991687194967395319822),(941,1121525514999611506),(942,213310893555784),(944,4464580488031405129753),(945,129754788626600),(946,3449143),(947,1121530463137849543),(948,123624987840968476690931730),(949,3547447),(950,8707921672960638042284),(952,32989308665882),(953,123155503128607),(954,463901001410535438),(955,1017933926738837618),(956,129758144315491),(960,10551929453568162258970),(961,3187015),(962,3099395317538511470598),(963,34758794277445106273533967),(964,218258695880776),(965,3318109),(966,222656742391880),(967,224306009833544),(968,1414190210337841178),(969,25995004526041467670028294),(971,136905641001160),(973,544759810697080185555228483626),(974,1058466322848145553),(975,1040451924674601102),(976,409871001766641678),(977,3514703),(978,1053969321499009231),(981,29319698144468883111936022),(982,12987016787981905428497),(983,3449175),(984,2941271),(985,3514711),(986,117655462436947),(987,123155504037921),(988,8892389113699881304244),(989,12987016787981637378080),(990,104576326593708772664172570),(991,3514715),(992,1121528264315601077),(994,113812742332561),(995,6145825153060858341837383464468486),(996,396364600662482975),(998,542278793642921171429886263318),(999,83566574952471),(1000,1504253408134668358),(1001,11437373169657520209951),(1002,614091710621474817371807604934),(1003,3948067152569081397327),(1004,12765556771658379026443),(1007,123709756686490),(1008,432),(1009,8929278093848820244506),(1010,11585073225236054728730),(1011,104576031409769848825667615),(1016,1010267275345448851108805279782),(1017,3416427),(1018,6368825186185023938097789209231366),(1019,11585073224685896048666),(1020,13208949747138566045766),(1021,71335294367430789385797746),(1022,1032476752812825342963425402906),(1024,4132561606655254822952),(1025,1080977166776893528),(1027,34155954825249060334985233),(1028,2170366398229017461856369264246802),(1029,311),(1031,118207567519858),(1032,1837521980254511180),(1033,8080642294215360282803),(1034,53332220182560),(1035,463919145969901590),(1040,420),(1042,36574286156395326617550880),(1043,3449191),(1045,123705662603297),(1046,132505983885488),(1047,1121529914053157032),(1048,945838393240854617),(1049,34155733468823776454246414),(1050,1062978720179241074),(1051,6774550139004043850762386988482574),(1052,517972787932479526),(1053,4243215057748501389391),(1054,1117025214175748296),(1055,544988887132012576),(1056,58830449360938),(1057,927828394320977935),(1060,1049465170840576134),(1062,481918149437308975),(1063,16174678189),(1064,131955220553809),(1065,1058472919582482546),(1066,129206509101195),(1067,26391433527334),(1068,963870386419859479),(1070,871584749913088801011032358944),(1071,1121530463204581529),(1072,1121525514261618830),(1073,1117015863091470423),(1074,129207784669357),(1075,1058470171138973835),(1076,56825306493165181198278796),(1077,1117015867252736089),(1078,10552501410720838311962),(1079,8043618172539943247899),(1081,264946674421302480245042307086),(1082,1085494517279613073),(1084,932353986195079307),(1085,7932820613957418115208),(1086,1058470171944542347),(1087,569518312461471699435135221875),(1089,7416298266895443984529),(1093,7637672709877644050571),(1094,16175161513),(1100,517963990832963606),(1104,6774550139004043850762385377976338),(1105,6936520760599708434457),(1107,299615645461810701747874029590),(1115,12322780866295170981919),(1127,842271545871089778),(1128,123155906789409),(1130,986406529451376754),(1131,1017933926604423282),(1132,129757473316978),(1133,1049465171444646094),(1134,66194370657973198062354454),(1135,1117025211356913779),(1137,569517102945257196904988704902),(1138,8486430115495793778730),(1139,113813212053594),(1143,123708481183889),(1145,12618554848791562485782),(1146,4665484109439625069234152926732362),(1147,119857237205085),(1151,10551947470165694996502),(1152,120410953269362),(1153,95667176218673),(1154,12322934001327489499206),(1155,14430126151),(1156,10551803352778528759833),(1157,1080992568530608242),(1158,113813010899089),(1159,3449209),(1160,1058473471284658290),(1161,113643491678320666228826199),(1162,1040445324047564938),(1163,544988887400448032),(1164,48384350666774),(1165,409860003831472150),(1166,436899197002973213),(1167,981902930495455347),(1168,1058466873409683663),(1169,1121528813870293106),(1170,124259244089458),(1171,3099395317540793450536),(1172,29319845736439718850330655),(1173,3481959),(1174,931039717331005828323848421448),(1175,7933045807684426907800),(1176,9150666051479267770566),(1177,14430101639),(1178,1103514964244193426),(1179,113652751966364216383438932),(1180,109412029908191688335450154),(1181,129758144512043),(1182,124259646742642),(1183,124259109585010),(1184,11142297321521979711530),(1185,1058466873409265803),(1186,927837191353401366),(1187,436899196801646618),(1188,13892698183),(1189,279803768576604364068803043350),(1190,1062978720179503218),(1191,9187460449436949430387),(1192,11142315338119512449038),(1193,1040451375120064627),(1194,1062978718434410635),(1195,16375980203),(1196,88521223381088),(1197,15101173963),(1198,14831845466),(1199,16175161576),(1200,15100747792),(1201,132506923581642),(1202,103909955985435),(1203,136905574195401),(1204,73148535450834849361936523),(1205,3514721),(1206,3481935),(1207,8117553798961654112390),(1208,8523382168583935721586),(1209,8117553798412569755763),(1210,1117025213504659571),(1211,15101305032),(1212,579418203895141861473017782304),(1213,120410416455834),(1214,3481903),(1215,15839494205),(1216,74962256311735308865028210),(1217,120407194820742),(1218,1697887849535553558),(1219,1292563332980850710),(1220,12322933991431280402446),(1221,981902930159935603),(1222,113812742463633),(1223,2547999),(1224,517946946456313882),(1225,36574212409954727564607520),(1226,3547439),(1227,111834272426527470155358258),(1228,14832853192),(1229,9150593984536427307062),(1230,16711614578),(1231,986405980031524979),(1232,120410952876179),(1233,990912325082046578),(1234,136904365719666),(1235,68312389450507019835555954),(1236,3416411),(1237,512567325562958454493633200154),(1238,1843400),(1239,12987052816778924843040),(1240,995358746010640467),(1241,16174915760),(1242,16712007794),(1243,120410953392282),(1244,120410818887794),(1245,1121520564580032626),(1246,1085484071852146845),(1247,8265127748799598641185),(1248,86871888756769),(1249,26599578080260235488075790),(1250,986400482003206258),(1251,123147517157401),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,1053968764359983142),(1255,1117025213437550707),(1256,118211795402899),(1257,16174620839),(1258,1085494517682479240),(1259,930967483754975380807849967688),(1260,127007485706375),(1261,120410080493651),(1262,3449203),(1263,132502963200105),(1264,8117283551094550700171),(1265,986406530055766216),(1266,905332389169143944),(1267,708167595791243854139286085654),(1268,118208171532426),(1269,932353984919879819),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,13872496542762679066649),(1273,3416435),(1274,16175169585),(1275,11142315338119445266446),(1276,1116992773346967574),(1277,1094503916833038551),(1278,13208332681418425950255),(1279,129207784136843),(1280,8671010166567827783815),(1281,124259915178098),(1282,111225640025575111036100625),(1283,132506923581610),(1284,8154168029843490455692),(1285,136905506586796),(1286,134156593750236),(1287,120410617757896),(1288,110514207260777),(1289,136905036890226),(1290,508960090113040416),(1291,124256962101362),(1292,100953423491586954449510414),(1293,109411771653779054783848495),(1294,16376365165),(1295,1117022462577901683),(1296,120410617389210),(1297,123709823377561),(1298,74962256307208068395270259),(1299,13872496542762007986201),(1300,132506990731465),(1301,1121511768487010418),(1302,8338874179505261527154),(1303,1612416766616289350),(1304,1121526064285810802),(1305,990912328102043782),(1306,1094498968694907027),(1307,8043618172539877081231),(1308,136349642858551),(1309,127007486189710),(1310,986406525961584774),(1311,2914833287466285522969),(1312,67707963312575267686416417),(1313,1013428127551553686),(1314,1049459124130234482),(1315,316941969755170267668999782414),(1316,120410952876146),(1317,968390482010407111),(1318,123709890977992),(1319,124257364779122),(1320,353),(1321,128658296430691),(1322,1049459124130619506),(1323,13288718414),(1324,1117025214578606280),(1325,12766200861180406939674),(1326,136903963148402),(1327,1058472918307479666),(1328,7933045821426375999626),(1329,15100797079),(1330,13288783958),(1331,7416311777693990502540),(1332,102261762416683),(1333,129755929460842),(1334,1121520564311597170),(1335,133605428207773),(1336,121510196502728),(1337,12618036865563303231567),(1338,8338910223695174844530),(1339,1302582),(1340,8929210537655118545042),(1341,1121525515335155826),(1342,14430126103),(1343,1058470170803470504),(1344,517946396431958042),(1345,1121530463741853896),(1346,1302574),(1347,113812742332567),(1348,1058472919582457970),(1349,129207314784410),(1350,990912327095312498),(1351,74962256293718162583183475),(1352,129207314800838),(1353,134155519877308),(1354,1099007517198532722),(1355,16712106153),(1356,118209782145162),(1357,10551929440923711389721),(1358,1540347076943732758),(1359,127558852329543),(1360,10551893420373096783894),(1361,8486515705333017067720),(1362,481935743771099215),(1363,27506161805062804009533446),(1364,74962293205220706565341299),(1365,8634067138824709456076),(1366,8966176086146227085451),(1367,1121529913650266285),(1368,129758144356491),(1369,7342524800849396482188),(1370,1121528814138663081),(1371,136905372786864),(1372,27506272503542194532073478),(1373,9187573052624592257192),(1374,5866753748655930482823),(1375,299607785746815195682787483658),(1376,86441553801710807428620317),(1377,64987548258139110620332170),(1378,50583642456138),(1379,1040449725517127830),(1380,1121528813467705458),(1381,32039412254177976394006534),(1382,129207784661197),(1383,129207784562893),(1384,13577312604388730871887),(1385,517964540790104090),(1386,1085494518957400233),(1387,12987052816778052313120),(1388,614091105900292572029304602831),(1389,8338896710697806643314),(1390,1121525511442636914),(1391,424),(1392,1058459725509836934),(1393,79167052046361),(1394,14430126215),(1395,13893189703),(1396,12986944727088460570656),(1397,508960090381549647),(1398,414381198463688733),(1399,359),(1400,9187496482084272898162),(1401,136905372393641),(1402,12765628834750780792858),(1403,1058473471284396146),(1404,12322906976431257542670),(1406,13208413754460270772294),(1407,136904701657257),(1408,132506654941357),(1409,1121523315976364201),(1411,1040424433863508106),(1412,1040455772629491847),(1413,136905574195431),(1414,1121524415823880413),(1415,16712097961),(1416,94904624852840169098043423),(1417,7932820611757857931399),(1418,4722848401019082498074),(1419,1085496718316134569),(1420,12765561280205473407007),(1421,15100780697),(1422,1053962166820683855),(1423,127008023109830),(1424,27506272503543844001349638),(1426,12618090910408166268998),(1427,12617969311018801094687),(1428,8707921672962785788108),(1430,8670879544034477555811),(1431,3579078210303484485661),(1433,100949475365906288218857546),(1434,64078972100324597892792456),(1435,136905372827879),(1436,10551893412126692425745),(1437,38689426612764127604891659),(1438,118211795427475),(1439,1053962173465329862),(1440,1099010266179010764),(1441,1842020078430904330),(1442,123623216985036756824997898),(1444,26297235985448724523532298),(1445,11437373171306787553299),(1446,109416679050727388246532170),(1447,1630361895557537869),(1448,195164521971718),(1449,8966176092743297212554),(1450,133604958503069),(1451,186368428949510),(1452,720663361888641039),(1453,9187577560622266007734),(1455,123155772538913),(1456,8892371096001964261520),(1457,1499182),(1459,8634112154473641828406),(1461,34759974995184208725999622),(1462,91277847448039477437923375),(1467,120410818969754),(1468,15100797073),(1469,12322934001327489499150),(1471,1666466567536140370),(1474,8892389113699881304268),(1475,200666509836360),(1476,3911169165215450349574),(1477,15503909071),(1478,968358042658816138),(1480,30830486416546749686562822),(1481,9187559541275551695048),(1482,1121526064285843656),(1484,14429634643),(1485,16711614581),(1487,132506923532469),(1490,16175169641),(1491,113812742217867),(1493,118211393020039),(1495,179771359182854),(1497,14832697501),(1498,1085497268072054941),(1499,1666456664415027250),(1504,1085494518957547718),(1505,1085494518957662409),(1506,15089792453708613804042),(1507,1666456664482406450),(1508,1121523315976626377),(1509,132506990485703),(1513,118210789040281),(1514,1044962121573015718),(1517,12322785372643577421855),(1521,3431499767861029175324),(1522,1085496717980950733),(1523,465561775549407417097021457150760446427167),(1524,136351656902713),(1525,986406530055225478),(1526,7464226349789387355817909219360840),(1527,14429634631),(1528,1630361895557636173),(1529,10551803340134145040398),(1530,8892371093253520957623),(1532,14429577351),(1533,127008761258150),(1535,127008022642823),(1536,1085496717242679497),(1538,118207768879242),(1542,14429085719),(1543,1666466566462398514),(1544,120960977158219),(1548,121510733349021),(1549,127008022716551),(1550,118210788843655),(1551,8560329705972183711912),(1553,127008023060630),(1554,16712106041),(1555,1058466323184050376),(1556,132506923630797),(1557,12618090908207934595091),(1558,1121528814004502732),(1559,1121523315976560841),(1560,28110587807869520008265734),(1561,11142090152090762821673),(1562,71636972158769917806723212),(1564,129207381868717),(1565,1058470171474780360),(1567,136904768413877),(1569,16174784685),(1570,911193692718559914615343013959),(1572,129207381631133),(1573,136901614297260),(1576,6752269527285920612497),(1579,12765561280206010277919),(1580,12684951709),(1583,1085497268139040913),(1584,16376365229),(1586,130306826453197),(1588,136905372786861),(1589,134156593365165),(1594,1058462474557808840),(1595,8670987639222433071242),(1596,111829881547431942942285874),(1597,136905305669845),(1598,1121528264047296712),(1599,932356186828841099),(1600,544988887400505424),(1601,932325396946477190),(1603,851282596570955932),(1605,986399382491603098),(1609,129207784562827),(1610,127007486197961),(1611,1008927827197239452),(1612,10551929453568162258958),(1613,13892698187),(1615,9187559541275484586184),(1619,1121529913046376658),(1620,129206509478030),(1621,129206509478086),(1625,86441553801713007995387935),(1628,113812742193227),(1631,1666430276136091730),(1633,13355924648406880313355),(1634,1040455772629557383),(1640,136904701190297),(1641,113812741644303),(1644,7637672708777528352904),(1645,12618090910408166268950),(1646,5903674262249538740366),(1648,986402131471908998),(1650,8892389113697934983342),(1653,16711614645),(1657,205060126621702),(1658,1843419),(1659,1099010266178748593),(1660,4722848400468722704410),(1662,116009685147786),(1663,118211392749703),(1665,74961665795205130460020768),(1666,1842004685268148230),(1667,1824007878944710662),(1668,1639371844329545772),(1669,932356186829086859),(1670,14765433011),(1671,32039412254177976394047494),(1672,120960977551507),(1673,1044962122311000233),(1674,8117414157133615882380),(1678,13355929156954645700650),(1679,132506990387373),(1681,1040448076048335047),(1682,8523382166934332694682),(1684,120410617741466),(1685,127008761233447),(1686,132506990272655),(1687,113811198722191),(1690,83022926962826),(1691,86871888822305),(1692,98416425255046),(1693,8634058125027981770890),(1697,8523413684433464967302),(1698,6789122481387425939603),(1699,127007485845639),(1703,1612398074918617126),(1704,1040449725651321031),(1705,69823804979453883109982342),(1706,31131758528153741401669642),(1709,111829918476942290041921591),(1712,11437499272096421175334),(1713,127008023109782),(1714,968390482010407062),(1715,128107534688406),(1716,13060772240176380764199),(1718,127008760782983),(1719,120410080518298),(1720,120410080534685),(1726,13208990287230585815110),(1727,1049465171377447046),(1728,30829600828698431366184966),(1729,136905372827849),(1731,129207784546474),(1732,12322888959833724805134),(1734,8264934055531237351455),(1735,123155906691105),(1736,1085496717980590253),(1737,13577731441903123890273),(1740,113260301246479),(1741,164378196393990),(1743,119853948723275),(1746,995415378779332754),(1747,16174669997),(1748,129207784399021),(1749,129207784300717),(1751,79172421165135),(1756,15100797085),(1760,6494015110253986848910),(1762,96217066512527),(1764,1058466873409249419),(1765,1843233),(1767,13577348635934797389872),(1768,1085494518957547689),(1769,118208171548743),(1772,1121528814205984944),(1774,1896078671618916402),(1775,16711852201),(1776,134156593750204),(1778,990912328639144093),(1780,134155184021661),(1781,13355929156955920621615),(1782,127008760971369),(1783,132505983754416),(1784,97318524297328),(1786,8892398125847945208020),(1787,15839232093),(1789,129207314800782),(1790,10551947463568558104593),(1791,8634058125027780444298),(1794,126458200178759),(1795,129207381893308),(1796,8855364996965891448886),(1798,123709756276893),(1799,6789217058629136621704),(1800,7600878300365559554063),(1802,9187293788211378331784),(1803,614088687900872197106937569428),(1805,13208386729564038815782),(1806,224308023345251),(1809,9150666051479267508390),(1811,1085496717645291693),(1812,716152614832693382),(1813,13355924648408021327914),(1814,14905478146905801613352),(1816,128103306305670),(1817,13872496542763753201720),(1819,15089576277628300705802),(1821,103367622207080622914215958),(1823,11437499272096421175318),(1824,12765664862997775466522),(1827,75264524642109965081100456),(1828,16711909557),(1833,132503030800430),(1835,1292583126337929242),(1836,14428987415),(1837,11437373169657520111647),(1841,1819518574713471015),(1844,131951059410991),(1849,15100797081),(1851,12765628834200420605963),(1852,995415378242396298),(1853,13208337187768711438383),(1854,13893156879),(1856,127007485730951),(1857,1360182748199043086),(1859,1058466873409659027),(1860,8523413693231168536719),(1862,120410415939723),(1863,1751932692720738310),(1864,1121530463808970936),(1865,129206509478058),(1866,15100747921),(1868,1751930493697449994),(1869,792729752825872427),(1871,12765583798204147130397),(1872,112443752355270242096021554),(1874,132506923532405),(1877,14314948153214964662301),(1882,11437526291494759424041),(1883,117581244339748101895807014),(1884,123705595469969),(1887,109411956121223638827786285),(1888,8195009592078595304595239553302568),(1889,1823983689688825871),(1890,11142099159290017587238),(1891,950361788171845811),(1893,16175161520),(1894,15101288608),(1896,11585037196439035723823),(1897,8892109854235006476430),(1898,15839207605),(1899,11142887295272188502030),(1905,1121523314298642585),(1907,123709756252305),(1908,86441553765684210439553055),(1909,15100780689),(1911,123709823328401),(1912,6752323570481717518472),(1913,132506654736553),(1914,9187559539075454533801),(1919,136901345615989),(1920,16711590041),(1925,16174678121),(1926,113259361722383),(1928,1085496718316085393),(1931,136905372786872),(1936,8117346603139205382289),(1938,66498483964537087903039633),(1939,39216688545571643131650155491791970444),(1943,132506654679185),(1944,132504641413265),(1945,102814874558598),(1946,5903665248452677296264),(1947,136905506594969),(1948,1121530463137374361),(1949,7859141725703172726934),(1950,111829881506892948957519927),(1953,1824007880823758854),(1957,109411771653780155100643355),(1958,98967926169768),(1960,108203104088588605979025455),(1964,16711606453),(1966,8892389113697733558444),(1967,66800715464475091397607563),(1969,118210990121095),(1972,981871590654828571),(1973,91277847339953085911261201),(1975,100949475365906288218857486),(1976,86871619936289),(1978,11142761248908380553254),(1980,129206508986507),(1981,986399382491603083),(1983,134155184078957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d24b4c68b12d1 0x329c46549358d16 0x29e63458a7895f7 0x232a523c03f148d) (w 0x1a2c3f142d985b2 0x2abe55788ca8fc7 0x232a505ca0b1195 0x29bc46549fb93f6)) (q (w 0x2c1601f8cf894df 0x232a15dc03f0575 0x2ab44654b0f961e 0x28d651a88ca955b) (w 0x232a21ec03f0879 0xfc59d4abb9576 0x149e29388ca9647 0x232a595cb551195))) (q (q (w 0xccc4654b3196a6 0x2c5601f8b148667 0x181a00ec01d1195 0x145c4654607807e) (w 0x1de01f80768a2f 0x232a055c0ab1195 0x180c465455f8abe 0x41e34581068c07)) (q (w 0x232a345cb5b1195 0x294465457f8afe 0x157601f855c814b 0x187a0a6c03f0299) (w 0xfc05d461f807e 0x35e01f80d68177 0x232a192c3251195 0xfc39444cb8996)))) (q (q (q (w 0xfe01f879a8e53 0x232a3cdc7d51195 0x3cdc46547d5905e 0x232e4818e82905f) (w 0x221c4578b11118d 0x4f446049039182 0x15c44bf413d918a 0x1ba432e86c092ff)) (q (w 0x174431b46c18dd6 0x14fc474463795be 0x26543f04b1191c2 0x3b441aa86769677) (w 0x2d1e3f087110646 0x70668a81c103c9 0x22064788e9f1101 0xaba478c5710ea9))) (q (q (w 0x22725a9c89d0652 0x2d5646288c71ea2 0x2d6e45e88510ded 0x193a5aec3291609) (w 0x7ea5b2c6a50d52 0x61c5694b69811e 0x11842c5897296df 0x2a7c292458b87f6)) (q (w 0x2dc618e86a4953f 0x30425b9c1790dbd 0x25dc4614b758b0a 0x1a141868c1f0c2e) (w 0x14fc4664b7d8376 0x2e062da81a90eaa 0x22fc18a8a291766 0x1acc2b885270d0a))))) (q (q (q (q (w 0xb446f74b7d96fa 0x19fa5c1c2d91426 0x12e44234a5594aa 0x230c29f8825117a) (w 0x1d52412c67f0bfe 0x6a446688c30a7e 0x160c2c78571062a 0x295432f88bf0d0a)) (q (w 0x1baa52ac65f1332 0x197c52a8b8f9886 0x1dd252ac65f1706 0xbfc1868897010a) (w 0x2e5e2528998810b 0x2e5e5cb865f171d 0x2e76194884d118d 0x29545cb8d1f11bd))) (q (q (w 0xc543424a558cbe 0x2e861f088de972f 0x2e8e12583db143d 0x243c5d2cba50d9d) (w 0x2ea637386a91042 0x213a5d6c8cd0cbe 0x347c5d64bb1862a 0x2f2c5434bad8cbe)) (q (w 0x29646c7867f1ace 0x1a140b38527062a 0x372c32f88df0dd6 0x29d432285da950f) (w 0x15c02c8a2911be 0xd040f282071766 0x92c1f4819b00da 0x2ec40d443418cbe)))) (q (q (q (w 0x2a1c005834114eb 0xd061b4820914aa 0xe3c5d88d450351 0x2ec61048bad1472) (w 0x2cc45e84b91901 0x23340fe85711766 0x2a1c45f88470352 0x6fa059c8c314aa)) (q (w 0x27c01980db07d2 0x1405983150872 0x28e452a8bb10682 0x1a2059cbad0412) (w 0xbd2034c3150132 0x265406480cd1562 0x205c3f08c81117a 0x15c45d98a29118a))) (q (q (w 0x66c03681e50a7e 0x211c0d488cd07d2 0x2c1f7889700d2 0x2cc08c813b026a) (w 0x2a1c45f8a390cbe 0x8245d688c314aa 0x2e5c6c7406986d2 0x8242e680690cbe)) (q (w 0x188462f40699886 0x1b45d981fc80db 0x2c14542406d8cbe 0x1ed2059c1e502f2) (w 0x214462867712a6 0xae437386a90692 0xca442388c11766 0x1b46c783e9115e)))))) (q (q (q (q (q (w 0x310c5098a5514ea 0x37620dfc0690cbe 0x231c5a980b305a6 0x6fc3778c490d52) (w 0x284c1b488af0652 0x1b46c783e90cbe 0x8240348c4314ea 0xc3472340699b96)) (q (w 0x2eca036c2471bb2 0x2f02059c1fd094a 0x133433b41bf9796 0xd065b688c485a7) (w 0x1dd21a4c0b31741 0x10543cd44398102 0x26f44d788bf02ce 0x2dc3e58b2b1186))) (q (q (w 0xd2437585710b32 0x295403483e10cbe 0x2ce05988cd0166 0x2cac0598a291379) (w 0x2ce32f83e10692 0x20844138e7b1189 0x173c41a867f0bfe 0x188657785ea894b)) (q (w 0x3d3444b84a5140d 0x92c0598ecb061a 0x2ce32f8349048e 0x2e121a4c88111d1) (w 0x25e213dc27b00f6 0x225c15c849307d2 0xf6c37583e70ae2 0x197c13d88c1115e)))) (q (q (q (w 0x29542ee80b300d2 0x197c5d188ae84f7 0x1aa45a9427b84f6 0xa641e58a070dce) (w 0x23040c38a811322 0x177452a865f06d2 0x9ee059887104f6 0x237c3548bc700d9)) (q (w 0x2302036c65f0dce 0xf2c3f284a58e46 0x2cc1b4832900da 0x27743f0871104f6) (w 0x2e8c4578a551042 0x1b632f827b18d2 0x22f446088250749 0x17c4251427b8762))) (q (q (w 0xc54034827b16fa 0x12147138571061a 0x296429388bf0cfe 0x167c0368c971426) (w 0x1bac52a86e70a1e 0x2cc32f884f05a2 0x2cc52a84a506d2 0x149c5c088be84f7)) (q (w 0x325c18a8a59074b 0x23dc1ed86eb0d0a 0x295432f88af1186 0x2e0c13d806d0166) (w 0x31aa13dc06d0cbe 0x9ee13d86a91886 0x2b2a293cac905b1 0xa84031832700fe))))) (q (q (q (q (w 0xeec1bf8775010a 0x211c1a08941039e 0x230443884a5118a 0x265439387111352) (w 0x1a452a87e10b22 0xc5417f85710166 0x18e427830d112e 0x9ec0318b0112ed)) (q (w 0x2ea2031c65f171e 0x197c03188af07b6 0x60436a81b080c7 0x3a547398847110e) (w 0x230443880631472 0x369c44b80b314aa 0x233413d806d0a4e 0x18e036827b0a4e))) (q (q (w 0x20844878ba51199 0xf2c50986e70d52 0x1fe036865f00c6 0x233415d839707a1) (w 0x211c44380811182 0xd4451c8e951ce6 0xaf46d3889700fe 0x1b4509806914aa)) (q (w 0x1a632f80630796 0x1b9c287883d0b3d 0x1bac52a8069192e 0x18c1e58a130166) (w 0x230c1d2806d0cbe 0x1a434283150ae2 0x284c05986eb14aa 0x1b432f80630796)))) (q (q (q (w 0x1a625e855880c7 0xec1048ed51c1d 0x22f455288c680db 0x133419c86a480ff) (w 0x194c370807f0986 0x163c460857100da 0x2ecc01d887b117e 0x1b613782091b1e)) (q (w 0x129c31580d50d0d 0xd844ea80fd03be 0x1b8c23a824d1c2a 0x163c00486530cbe) (w 0x3cc42ce803b0216 0x1d8c70b407f9766 0x1a1433f8d83062a 0x824798807f1452))) (q (q (w 0x9bc0858d8f1766 0x1c4072406d80da 0x3cc4126407f862a 0x2ecc01d806d00fe) (w 0x23441048d8f04de 0x21612c88c480db 0x76c0338b8d02dd 0x50c7998a368167)) (q (w 0xf7c087836103be 0x36345048317049a 0xec03f858f0166 0xff46c7820904de) (w 0x23442cd859d00da 0x55c33e802a8167 0x3bc41b08e0f1daa 0x1fc0368317049a))))))) (q (q (q (q (q (q (w 0xae10488d10076 0x76c0338d3502dd 0x2cc0158d8d01c6 0x363c137803b0412) (w 0x166c2ce806d07fa 0x2c2015c88711a2 0x3244a8406d8f0e 0x23040af88988167)) (q (w 0xda438d880b1c7e 0x216c4578a77117e 0x3262cc826f0b1e 0x166406483e904dd) (w 0x1a5c59688c68193 0x27a429784c3154a 0x22f446085711cf2 0x3f61f7882113ba))) (q (q (w 0x13d40afcab30a55 0x3f4004809900ce 0x1cbc1f6889d0652 0x230c10e83e9115e) (w 0x1664104826f10b6 0x3242ce858f0b36 0x85c5bc88468193 0x2d7c69b887110b6)) (q (w 0x39cc0d440c98192 0x32207ec9c10192 0xba20d8c0fd1d2a 0x3a6438082510606) (w 0xb1417341cf83e2 0x8761da835107a6 0xa6c2e98e630d25 0x1dfc10e83b9109a)))) (q (q (q (w 0x96412b87050fb6 0xde40c681ef0312 0x2654194806d0b86 0x27743f087110ed6) (w 0x35a4349406d9042 0x1f6c1a883551ac2 0xa6c1508705039e 0x7b458289911502)) (q (w 0x2774036812b024a 0x1f8441089950ed6 0x6c4468406d8652 0x17942fd88c48363) (w 0x1e8c2ff88cb1312 0x1f842f1840b132a 0x12ec44b86651cd2 0x1f7c4df41cf908e))) (q (q (w 0x5a60b481dc843b 0x269c3bb80ff1491 0x9ee3548b7081ff 0x194c13c81bf07f9) (w 0x35f213cc5d917ca 0x1acc4b342bd8b9e 0x1892186c6531462 0x10aa1a0c4c70a0a)) (q (w 0x133420843a5886e 0x1bc21e8c6f10f06 0xffc4c4442b8df2 0x149e30f86f88a1f) (w 0xd0a2cdc1951501 0xd8c126434386b2 0x178a2cfcf171616 0xb0c15645e58c22))))) (q (q (q (q (w 0x10e618284388c23 0x37a315cc831b1d 0x64472b465f8102 0x212c42289e70cfb) (w 0x111c005846907ca 0x216a32fc4c30cbe 0x514251865f15c6 0x46408088871756)) (q (w 0x19f633e88fe8cbf 0x22ba32fc65f16c5 0x197a33ec8c10cfa 0x21bc36f465f974e) (w 0x1bbe73e80de8dc7 0x4045d5865f0015 0x197c080800c8cbf 0x383431584aa8e47))) (q (q (w 0x82400284690142 0x19c4f581e08e4f 0x824002862b1b1e 0x1740f047638142) (w 0x17243b1405d80a6 0x3694278850d0412 0x111c33e47278e4e 0x221c39384c30232)) (q (w 0x40432f872307ca 0x225c36a89e68cfb 0x2dcc0f046d59a16 0x8be36a822f00ce) (w 0x1b8a08bc1170955 0x14341f2867d045e 0x1c9c08c8da509e2 0x221c32f872302a6)))) (q (q (q (w 0x46408b41538202 0x197c08088870e4e 0x45e391815308d2 0x22fc1ff84c30bc9) (w 0x45c0a9c5290232 0x230c1de88cc822f 0x55a32fc8bf045f 0x19f608b810106f6)) (q (w 0x221a36ac1011a5d 0x40469a40e981d2 0x2342371c5290952 0x2a0a391c20900ba) (w 0x46437747278d66 0x1d8e33e8529110e 0x14c3cdca6707f9 0x14e04e8c7f08be))) (q (q (w 0x1ed633e85290951 0x4043da80230c55 0x1b5425447638ec6 0x2e236ac67d0a52) (w 0x12a401181511d2a 0x14a408b81010daa 0x21e2011c7630cfa 0x2e633e80230a52)) (q (w 0x8c05c80af0951 0x1792011c67d0a52 0x298c01140b987fe 0x2e605c84a8822f) (w 0x36920a8c3ed0045 0xdec0aa45298ac2 0x26720aac1510202 0xe3c5f48101129e)))))) (q (q (q (q (q (w 0x2274042811906ee 0x54454288210eca 0x1b8c2348b8b0046 0x116c278408582aa) (w 0xd2445d415587f6 0x22d40c3855a8693 0x2b820c3c8e110ee 0x8c042813b0202)) (q (w 0x61c29f834886f7 0x178c3d987bf0a46 0x176c2f88b3e830f 0x1740c386d70d16) (w 0x143428583e903fe 0x46427b84f108ea 0x22fc22381170986 0x4fc0aa852902a2))) (q (q (w 0xdec0808023010a 0x404042813b19c2 0x814255405d8046 0x8e011805d02a6) (w 0x79202ec4f502cd 0x1b72037c06f1ebe 0x12e424f40858c46 0x1be41e68eaa8203)) (q (w 0xca40c28183109a 0x45e128825716ba 0x1362091c1230705 0x179427d80f316ae) (w 0x1140478407102e 0x22fa0a8c0df0dbe 0x20dc24f415389ce 0x6162b880aa82ab)))) (q (q (q (w 0x33c0fb81c900c9 0x1c5c2f1871d0e1e 0x19e4326864b0f1e 0x196182843d0a02) (w 0x5c075820d001d 0xba40ee81f701a2 0x2654399871f02ba 0x16fc2908065101a)) (q (w 0x1792007ca51060a 0x6840f14065825e 0xb6c25040cf9832 0x3ae13283ae81a3) (w 0x17120aec5871725 0x3d3476541878f4a 0x176456a8a5f140e 0x361c4ec84708393))) (q (q (w 0x28b41ae83c514fe 0x2444144823d0d4e 0x17646b68007000a 0x280a0ffc3af04d6) (w 0x1dc34242058bb2 0xff44c08d871bea 0x7fc10284f11662 0x1c2ec8911049e)) (q (w 0xebc1348897000a 0xebc13585d90eb6 0x2e2c0b385c480ef 0x8362728afa83ff) (w 0x13c211ec4a908e1 0x8f40048a2d040a 0xbdc17d8a891b0e 0x17646a183af07ce))))) (q (q (q (q (w 0x1a9a0ffc1ff00ee 0x8161d785d9070a 0xebc2ec8385127d 0xe2c278426983fe) (w 0x7fc1d7820504d2 0xf0446042058012 0x15c42cc888710de 0x173437583ed0412)) (q (w 0xb34353807d0986 0xadc19e823d0c7e 0xfdc1f2800b18ee 0x244414485d90c5a) (w 0xebc0ff826700ee 0x29c42e2423d840a 0x186c55d83850d4e 0x8f2133c2890bb2))) (q (q (w 0x24441d782670392 0xcf4005423d83fe 0x1b842e24267927e 0x361c2388b1f0372) (w 0x99c11e88351512 0x176403b81ff040a 0x1b840b381b880ef 0xff20ffc5c5127a)) (q (w 0x17640ff84171406 0x17120ffc0770cb2 0x31d2102c1ff0ff6 0x23644a68205082e) (w 0x153a03bc07703fe 0x63c0fb41ff8c36 0x46c71b42058112 0x37c0c58bc4847b)))) (q (q (q (w 0x181c102823d03a2 0x221c461885b04de 0x309211ec7e10e66 0x9a633b85c30d52) (w 0x210217bc33b0d4d 0xbda17dc62f14a6 0x6442d28a5b0986 0x154c249888711ca)) (q (w 0xa8c17d862f0bb6 0x25fc58a42f7889e 0x154c43884a515da 0xbde1f682f68677) (w 0x1baa1a4c1670155 0x1fd445f83cb02ce 0x232433683030fae 0x124c59185530d0a))) (q (q (w 0x1f8438887530122 0xbfc36482c70c92 0xbdc44e825910ae 0x113c15182fb118a) (w 0xcee227833a85ef 0xa8c19d86490d91 0xd763f188be8677 0xdee2f485310d2d)) (q (w 0x33f456186170bf5 0xe0e572842517fe 0x6de2b68d11036d 0x4321c2c4eb0015) (w 0x15443aa410d89be 0x107c3e488be8717 0x52428343c187fe 0xf1661183fc8293)))))))) (q (q (q (q (q (q (q (w 0x11942978bff0709 0x24941e28659129a 0x22c37c43858bb2 0x89466e40918122) (w 0xfee65c837e878b 0x107e1a6835505a5 0x1140c580151721 0x37c36f85e50a7a)) (q (w 0x2e7a21ec4cd1132 0xffc4e440b5816a 0x128630086d288eb 0x136618e86a90d45) (w 0x156c02287d10f09 0x14e455387a1091a 0x932272c4cd0a86 0x1bc2278c88d173e))) (q (q (w 0x1c3c25882051d32 0x13de2f188150eaa 0x16dc37884310ded 0x2d605a87b889f7) (w 0xdd61ba898f03a1 0xeba283cd6717a9 0xebe5ff8029084a 0x170a16dc2db17b5)) (q (w 0x125c40a4529825e 0x4bc06f45319232 0x161e59d89508ac3 0x14ba2d2c89711f6) (w 0x29c10345b78272 0x1e8c0aa45bf8452 0x51c1c245f18bc6 0x188e2618bb68c0f)))) (q (q (q (w 0x964091462d9aa6 0x19b644183fc8247 0x42233ecc4b1339 0x9ec2e1468b89d6) (w 0xf9c138427b8c9e 0xf9e0f5886e84e3 0x3692351c1eb0141 0x83c597405d80ba)) (q (w 0x230c040800e8d93 0x3e42388c7110e 0x21c202ac0551d19 0x221c013c8af004e) (w 0x1f42c780a10dab 0x15b41f683e5094e 0x160c2b646e188d2 0x15437046e388d2))) (q (q (w 0x363c0d989c08dc3 0x3c26088c28367 0x264444e400f908e 0x2bc7464717915e) (w 0x23240078896815f 0x24002862a801f 0x383238ece8d015a 0x270438e871f8412)) (q (w 0x1c7674680ad013a 0x2b404e8043001d 0x21f4371871d1d1a 0x11a446a80af0bba) (w 0x26544fa82f4801f 0xf22021c48b0fc2 0xc6412582d11026 0x10c52c882d05ae))))) (q (q (q (q (w 0x10541fe848b001e 0x2e2c2ee887d02da 0x2bc44b86e10ada 0x3a3402b809d00fa) (w 0x15bc26d846911aa 0x5a4447400f88d2 0x2cd442c88630f9a 0x34946bf8441136a)) (q (w 0x22fc371871d00fa 0x2b4370800502ae 0x3c0048a791d1a 0x26642b785090986) (w 0x128c234856d0b1e 0x2b404e858f0476 0x11a42b686e31d1a 0xcac1bc400f80aa))) (q (q (w 0x3c743800a8087 0x2b6273856a80ab 0x386a057c9ff040d 0x1f44408415795de) (w 0x5a6094851d0ed2 0x5b6217847f1861 0x2e7a11dc53101bd 0x114c66142d18b06)) (q (w 0xee402583ba85eb 0x26d458786288633 0x147653488c688d3 0x28b2136c41704d9) (w 0x4d41e245318bb2 0x1c41f081e88dc3 0x1a6c033800a87c3 0x1bb47b8820901c2)))) (q (q (q (w 0x1a6e2da8d8f1b8a 0x18da09ac13503ad 0x15044e141d781ae 0x16e456946e3880e) (w 0x7be0f881ef19b6 0x2682376c40701a1 0x15343c2471d828e 0x148423c80490992)) (q (w 0x7dc58c8e9f0432 0x15dc38787bf12d6 0xf7c5d986c08433 0x148625f86f088f3) (w 0x12b424e847b044d 0x1c12256c5e30f46 0x644457411b8236 0x10c421545779182))) (q (q (w 0x155c24d849d002a 0x1d7224dc2050316 0x81474c84f70a92 0x225a3b1c5e30e1e) (w 0xf2c4c847698526 0x50c01983608f43 0x1ee608883fc8f6b 0xde234dc3130d35)) (q (w 0x56e1948d6102b6 0xd8e1b183570d49 0x9323ebc5d9183d 0x14ba1f0c10b07c2) (w 0xda3f1cb350e42 0x161c45a40378286 0x3c34080458791da 0x14cc1ff88c3108e)))))) (q (q (q (q (q (w 0x22f4080c5e30f46 0x52c1f7889719fe 0x288c60d8aa28fcb 0x74c06e47f59ec6) (w 0x81c0038abd0fc6 0x33fc3fa87e50066 0x74e104814b17f2 0x22744578b5d118d)) (q (w 0x81c0bc83e907da 0x52c5fc83ef112e 0x10740fc47e38412 0x21c20fcc14b0a66) (w 0x216c0fc8847042e 0x11c20fcc1d30f6e 0x2d7c0ce85330e5a 0x1f8c63b81f90b9a))) (q (q (w 0x81c1f783e919fe 0x1410485dd17f2 0x7e660d81d30296 0x37210bc4dd15c9) (w 0x107410b83fd00e6 0x17345af8c1d0042 0x7e40e98209013e 0x7e42e687b683f3)) (q (w 0x9320e9c20903a6 0x10744f241f9873e 0x1cc03883fd049a 0x3dc1048b12842f) (w 0x82401281d30412 0x74c01a402583a6 0x165c0ed8036883b 0x44410b40378b8e)))) (q (q (q (w 0xcc3da817502de 0x10740a180371b1e 0x960e98209004a 0x82401285cd11a1) (w 0x23444b7802583a6 0x231430b8bd4806f 0x1f417f82f30eea 0x1a6c06e80e5112e)) (q (w 0x9400580670412 0x363c137803b11a2 0xffc508414386d2 0x1f417f849f0cf6) (w 0x232425b80dd01ca 0x178c40287a30286 0x19c10488c3016e 0xec46880250016))) (q (q (w 0x50e45e8d8f04de 0x19140998587112d 0x1fc03e809b05fe 0x37407282cb05aa) (w 0x5d4126841b074e 0x5141cf8c510a66 0x19c1048143113a 0x363c1378c190076)) (q (w 0x940058037001e 0x220c60c409b91a2 0xdc04d81390216 0xde6c788d104de) (w 0x234427481a10439 0x118c088879a8137 0x163c033872300b2 0x94104809b0016))))) (q (q (q (q (w 0xdc6c788d104de 0xdc415871f006f 0x1c74012800a806f 0x1646b8409b806e) (w 0x4ce104813f040e 0xe3c36e8e3101b9 0x19c04c85e71472 0x8243db85110232)) (q (w 0x16344b885da8287 0x2b407f8aad0b12 0x22bc1f6889d0286 0x372c012809b0266) (w 0x38a4103409b806e 0x26c5af81a9027e 0x372c104871d004a 0x9401b8983006e))) (q (q (w 0x21c45cc8e9e806f 0x230c46085e30f7e 0x2d7c09f88af006e 0x27a44e8800a8137) (w 0x253c0af4133804a 0xca471f89f9071e 0x1a920a1c89d0412 0x13744f081e70a26)) (q (w 0x1f843b5814302ce 0x19c08c813f115e 0x240cd85110132 0x26c1f680370266) (w 0x23342a8827a8267 0x23120a1c55f17d2 0x56c127825912d2 0x225c3f0876b0286)))) (q (q (q (w 0x27a442d88af07de 0x227408c813f0046 0x4cc05388c307da 0x14441e2800a8287) (w 0x4cc053814302b7 0x56a099c09b004a 0x1cba0a1c0a7004a 0x50e0a189e900d6)) (q (w 0x374070828d0081 0x4560cd81148083 0x27a408a80c902cd 0x231a0adc209027e) (w 0x130c55286970ef2 0xca441089dd0a5e 0x15c473c81670916 0x3420e9c8c1117a))) (q (q (w 0x231a068c07d088e 0x124432c865d16b6 0x3ec29a83ff01a2 0x22f410181d303c2) (w 0x230445780410016 0xfb444e80250412 0x4cc0a1815b0a22 0x26c03983f7006e)) (q (w 0x2c0cc872a8083 0x1cc28880250412 0x22cc55288b881a3 0x130c25a8b9d1162) (w 0x21a41e583430212 0x122c00581990216 0x3442b88e7902ce 0x9402083ef112e))))))) (q (q (q (q (q (q (w 0x56c28883ed113a 0x1cc01b81330286 0x173c6ee40418136 0xf2c5ce8c771042) (w 0x13ac07d832903c6 0xfbc29788970986 0xfb444e82090332 0x346288803708e2)) (q (w 0x42601b84f50a5d 0x50c01280d10015 0x50c0ad88af0a22 0x10404d80370266) (w 0x6643a2887a8083 0x1040b380c90212 0xdc104814302b6 0x10646181330136))) (q (q (w 0x2312068c19b1115 0x42644b87751716 0x39a434380bf0269 0x81c03e810905fe) (w 0xfb444e800b0332 0x8241f7889701a2 0x2fe3db813f004a 0x22f41f78101112d)) (q (w 0x1043db813f017e 0x2fbc24f40418136 0x1066e580408137 0x2fe43d81050e89) (w 0x225a068c0230a55 0x5e454041018152 0x2cf403983fc8213 0x17c176800b01c2)))) (q (q (q (w 0x2a446880250412 0x1ac005405f82c6 0xe1c56d83fd09d6 0x192432188c70ba2) (w 0x17c17e82ff0cea 0x2bf412785cf07d6 0x9c446486011392 0x9405484a907fe)) (q (w 0x208441380b7100a 0x372c46288cd02c6 0x34c0f0405f8082 0x18ac085887b020a) (w 0x156c2b88447094e 0x223c261819118ae 0xfc40a2805b0a5e 0x23440b180250412))) (q (q (w 0x10401b88c1115e 0x23342f187bf00be 0x21ec005405f9b96 0x234402f803b19b2) (w 0x58c01282091b96 0x17e02080350082 0x2272099c0410069 0x1aac493413587d6)) (q (w 0xca412a86930d5a 0xffc2018bd3113a 0x1744325864d15fa 0x14b20a1c821104e) (w 0x2c6028429017e 0x1904594846507ee 0x363c46880250412 0x113c0a18634817f))))) (q (q (q (q (w 0x2b4446141438ba2 0x50c46380bf0c92 0x233446085dd0c02 0x27cc3f980b7100a) (w 0x22bc45e88c50b22 0x10402f81331b96 0x296205fc8c9006e 0x18d4324836707f2)) (q (w 0x2e1446385d1089e 0x23042ee802b12ea 0x22f446285910fe6 0x10401b8dcb017e) (w 0x4e440740bf80be 0x28dc790824c8287 0x39406e83610516 0x14cc214844102ea))) (q (q (w 0x19c01b81670412 0x17c09981430016 0x363c05f80a1004a 0x1dd444b415b8082) (w 0x37417f830b00fa 0x19c087816501ca 0x37401c8c588337 0x74e0f081e9146e)) (q (w 0x56c0a2889d0336 0x363c462800b00ce 0x10405080250412 0x2fc0a1803702ce) (w 0x59c2e3805f0266 0xdc104805f017e 0x336401d8bb280bf 0x363c468826f0412)))) (q (q (q (w 0x2fc0a1800a817f 0x1734137802502ce 0x262c5d940bf8412 0x2fc10485cd11a2) (w 0xe3c2f3889c8267 0x21fc36e8119028a 0xec48f887b1092 0x2fc09981ad0dea)) (q (w 0x9bc6c788d1004a 0x1b7205fc2090b9a 0x179c1c7894f11b6 0x21fc08c8145113a) (w 0x220c11f4133804a 0x4e40858b3d0a5e 0x9bc6c788d10266 0xff40828f248267))) (q (q (w 0x4e40858b3d0a5e 0x24d41ff8d7c8287 0x1420adc52f0a66 0x56c0b2819b98b2) (w 0xe42e88821104e 0x2c7bc8cd9118e 0x94099898b0286 0x9bc4628d8f11a2)) (q (w 0x8242e688af017e 0x2ac01b804100be 0x1044578037017e 0x2a94535405f80be) (w 0x77c1af824d059a 0x5c401c84c3020a 0x4e4104887b0a5e 0x22f401b88c10216)))))) (q (q (q (q (q (w 0x1cc24584851716 0x15c402f8b3d07fa 0x4e410488830286 0x10410480f70216) (w 0x2eca05fc0410142 0xdc468816712a6 0x10402f8b8b1b96 0x384185889681ef)) (q (w 0x7a451b810f00da 0x15dc38b83cb1482 0xdc4578209110e 0x2fc00580670386) (w 0x3dc6c788d1004a 0x1b644e80411b96 0x14bc27a81110335 0xdc104814518a2))) (q (q (w 0x2fc6e58d8f11a2 0x2322082c0f70082 0x30d2036c10500da 0xc547698685146e) (w 0x1440bc87a08267 0x3cbc126405183c2 0x4cc028810f0287 0x19c457820900da)) (q (w 0x234401280bf0016 0x3dc0208dcb1b1e 0x41444e805f006e 0xdc10481d280a3) (w 0x9405f800b00ce 0x1046e58d8f11a2 0x12dc439406d81ee 0xc5c46385a50b0e)))) (q (q (q (w 0x15c62c88971512 0xbfc185807d00b2 0x8240b280e501ba 0x22f401b88c1115e) (w 0x2c033805f1716 0x1446c78025017e 0x372c468806d021e 0xa2c0ba40518082)) (q (w 0x14462c803901ca 0x2fc00580670412 0x372c4688d8f004a 0xb5479340518082) (w 0xe401d824d07fa 0x290451b80dd01c2 0x1b4087811100a2 0x363c005806701ee))) (q (q (w 0x941048dcb11a2 0xd405f8041006e 0x16479a40378082 0x16dc60c800b0076) (w 0x69c27380ad11aa 0x234413780250412 0x1a2a020c0371b1e 0x2c467819f0216)) (q (w 0x23441378037004a 0x59c1ee8a4080a3 0x2401280610c56 0x14403381a30082) (w 0x17e46880371b1e 0x18608783d503bd 0x934036c03901b9 0x19c03082b100ae))))) (q (q (q (q (w 0x234402881a31b1e 0x2fe104803704de 0x59c0888a4b00a5 0xf640f281df00de) (w 0x17c02c806d049a 0x68c0338061017e 0xdc104804100a2 0x1066c788d104de)) (q (w 0x1461f283450791 0xc3c00581a30562 0x824125807107b2 0x23441378037004a) (w 0x142029c0411b1e 0xf74104803700c2 0x23440d180090082 0x372020c03704de))) (q (q (w 0x93401c804100ae 0xdc10481a300c2 0x14c6c788d104de 0x93401c816e8083) (w 0x67c09c810b00c2 0x9410480410016 0x363c468826f006e 0xcd4086404180a6)) (q (w 0x220c01c83fd049a 0x21ec0cf81390216 0x10403380730016 0x9bc4688d8f00a6) (w 0x372c01b80250412 0x1c02012c03707d2 0x111c59640378122 0x130c1ff855b0bde)))) (q (q (q (w 0x1efc0a58ae50a66 0x231c41088270bc6 0x22f4460825905ee 0xfa41f685e1113a) (w 0x5e467f83ef112e 0x8940a58207033a 0x231201cc00b013e 0x2c01c814b17fe)) (q (w 0x3c9201cc3e9115e 0x782020c4711cf2 0x359c1fe80730916 0x231a028c6850d0e) (w 0x31dc45e88c105ee 0x177407d88af0082 0x1c7444b880f0a5e 0xf140538199044a))) (q (q (w 0x214404d4041828e 0x178c3d188c3117a 0xf14053807d00a7 0x2ecc0f04057828e) (w 0x14417980d50a0e 0xfb426f80fb00ae 0x51c1e28199044a 0xfa41f780390082)) (q (w 0x1040a3852e8083 0xa442a740398072 0x10606e8e310dba 0x942b885e71a05) (w 0xfb409f8be90232 0xfa453b80390a22 0x2784286811480a3 0x139c02e4057844a))))))))) (q (q (q (q (q (q (q (q (w 0x8c02b850900a2 0xe4288813f0012 0x19c04c822502be 0x10401c8511027e) (w 0x26400283ed044a 0xe4288813f00ce 0x2ec38588208073 0x1b7c606846e8083)) (q (w 0x1d3c75a82aa80a3 0xf3c74c87050e02 0x2a044c887f7008e 0x2fcc0bf812b024a) (w 0x1d8a02bc3290b4e 0x2dc3e5891b15d2 0x17618e837880b3 0x1bea02fc08f1a09))) (q (q (w 0xd3c2e140619e16 0x1b63c6881d0d5e 0x1be00980151071 0x30ca038c32906f1) (w 0x186c4cc409984fa 0x27e05589b50137 0x230205dc5cf145d 0x3562bb80bf95a6)) (q (w 0x1c941bc831d0d1d 0x3a446140dd84b2 0x3a62ec80b481cb 0x2c843838e1d0749) (w 0x1d540b6881481ef 0x1b7c06f8045002a 0x24642f187b30a46 0x4162708afa802b)))) (q (q (q (w 0x1ecc592842f07a1 0x4362f18755102a 0x972087c9230cc1 0x133445941118e96) (w 0x45634986910652 0x251c7208d0f03ed 0x4ce2f187bf0e1e 0x1bf4044818d0161)) (q (w 0xde41cb825d0e92 0x1f843b583291c7e 0x5163d788f28273 0x2f9a038c12f00e1) (w 0xc425b84070fa2 0x251c5a18810828f 0x398a0a5c10d087a 0x12fc40a415b8f1a))) (q (q (w 0x211c28781ce82bf 0x93c2f187a31192 0x265444b8e6905d2 0x14fc4c941658fc2) (w 0x1aec1ef8de082db 0x5c6189868482df 0x22f20cccb510bad 0xdfa0cdc8c11dd2)) (q (w 0x23dc0cfc227092a 0x1c3c0fb88c31182 0x23442c885e31352 0x1da20d1c3e703d6) (w 0x194c5da41ad87d6 0x74e0fe86d8839f 0x2ecc5698953117d 0x194c58b81d30ae2))))) (q (q (q (q (w 0x77e56b876283b7 0x25ac57488bb1136 0x3a6427d41e18bc6 0x81445688fd09ee) (w 0x22720f2c5e30e1e 0x67c0f28ad70ec6 0x1c3c0fb896b15d2 0x76c46186df0bc6)) (q (w 0xfac2c889a90aee 0x231a0f3c8c10346 0x13340c887e703b6 0x9445f88c1115e) (w 0x16444d481a303ce 0x225c2bb829283b7 0x18920f4c1db03cf 0x1c1c3ee85d31d4a))) (q (q (w 0x1f640968571118e 0x1a0c38a8c570fce 0x9445f88af099a 0x16444d485e103d2) (w 0x225c2f187b30e1e 0x22d20edc8c103b6 0x113c29341e183c2 0x1c3c10288a90eba)) (q (w 0x2b5c02c81e98bc6 0x2ba40cf81e50ae6 0x7dc04786df12d6 0x78446185e30e1e) (w 0x26a41f585770dbe 0x124c0ed80e90b22 0x2d3468941e183ce 0x113c30c8317112e)))) (q (q (q (w 0x7f4463824d0a3e 0x124c01580e914de 0x1fcc0d98025117e 0x22bc0c881eb0b22) (w 0x23040ed81a303c2 0x16ac74a87ce8347 0xa4c44b83eb113a 0x68c24981eb1236)) (q (w 0x68c6e588af0322 0xe1445f41a39182 0x22f20edc119025e 0x326c72041e18346) (w 0x46403e8d63117e 0x164448d82bb1352 0x7840f2c8af0322 0x80e5c588be83cf))) (q (q (w 0x2ecc37484790d85 0x8964d584a8842f 0x8fe1978ec30ebd 0x8fa12ec26d1765) (w 0xaec48d834d01da 0x7244638b05162a 0x79c1b483eb112e 0x285a0e4c8af0322)) (q (w 0x2c24126800b0672 0x176458b8d9110ce 0x12a432e8d2c84db 0x61c4614271967e) (w 0x9c41ff85b10a7e 0x22fc136889d119a 0x6440e483f11716 0x79c0f581e1115e)))))) (q (q (q (q (q (w 0xccc429824c8393 0x7862ec800908d6 0x12a4127807d13ed 0x72446041e78bfa) (w 0x74e32981d28393 0xf2c1cf80d30381 0x27458a813707c2 0x14fc46382250c56)) (q (w 0x9bc01588c303a6 0x3a0410485cd1e5e 0x22fc26683eb112e 0x15dc46688af004a) (w 0x1a8c0f581b31182 0x2760e481a3117a 0x3cbc0158a6f09dd 0x1a8c04e82090b9a))) (q (q (w 0x2760e481eb0366 0x34e1e08e7d0161 0x23340c888c30a7e 0x227409785cd115e) (w 0x22fc46088bd013a 0x68c0e48209004a 0x68e74c8700813b 0x16602c854d09ed)) (q (w 0x21c6b1814b117d 0x246c1f588970232 0x64424985e10576 0x72629f82028297) (w 0x16442d8e951185 0x16ac399889d0aca 0x22f43f0891b035a 0x22bc2bb88c103d6)))) (q (q (q (w 0x246c097820280b3 0x79402c41d3913a 0x15cc0aa40599182 0x9445f84b703de) (w 0x12ec1a08154844b 0x1ce43ed82210ba6 0x1c5409680030e0a 0x89426687d90126)) (q (w 0x1efc3f087330d06 0x1e8c3d98025117e 0x2da409c41558bc6 0x5545b1889d025e) (w 0x1ecc3df868309a6 0x1f842f180d50e66 0x178445e835d0c5e 0x22fc26688af0aee))) (q (q (w 0x2840e188c1004a 0x2c920aac1eb00b2 0x2334461853f15ce 0x111c2e48025117e) (w 0x1ecc3df85711c82 0x8242bb85e301aa 0x230402c8025117e 0x233404e88c902aa)) (q (w 0x5562bb81ac80b3 0x296c57a87a90889 0x49409788c70e0e 0x1efc047808903b6) (w 0x22742f182bb1236 0x230402c88bd02aa 0x24a20aac8af0aee 0x3a54461822f0a42))))) (q (q (q (q (w 0x49c423885b0df2 0x20404680870242 0x2e2c45f82bb1236 0x232445788c116c6) (w 0x5540e98155013a 0x5da0aac8c1115e 0x176457b8bfb0f72 0x74e035820a82ef)) (q (w 0x7c40448b490a49 0x1ca42ac85730be2 0x2dc3e584b70a7e 0x178c3d987bf0d06) (w 0x9445f87e10e66 0x76c33188c283b7 0x7ac0508209117a 0x233404e88c91182))) (q (q (w 0x42c33641db82aa 0x7840058267026e 0xd940e9817704c6 0x284012820907d6) (w 0x1dc6c7826f0bb2 0x7861e08e7c83a7 0x88644e812f01a5 0x1dc461853f03a6)) (q (w 0x2742bb805903d6 0x55401288bf119a 0x133c11f409d83b6 0x2c540f8834d0a46) (w 0xda45b1873b160a 0x265401288bf0bc2 0x178c3d987e10e22 0x2304461853f0442)))) (q (q (q (w 0x372c01288bf118e 0x22bc46681db013a 0x16602c81550aee 0x20a04ecd9b0555) (w 0x1f842f187330f46 0x2bdc4ff8a4482ab 0xebc3bb83891a72 0x159a0e9c5d9070a)) (q (w 0x5e46b741db9332 0x7ac6cc8293004e 0xbb43424221917a 0x52112c6530c8a) (w 0x5645f853f025e 0x1641108225112d 0x1aac26386248443 0x1e543c785d30826))) (q (q (w 0x22dc00c8d050fba 0x178c3e587a315ae 0xa4c2d984ad016e 0x6645e81eb1b32) (w 0x5460283831479 0x645b1889d01ca 0x884223846108da 0x18bc02c85e103d6)) (q (w 0x9e446188cd115e 0xffc16d401580b2 0x2faa00ccb6317a6 0x3724602852f17fe) (w 0x6444e805710e2 0x1d9445f871110b6 0x1f842a885710e1e 0x245c2f18821045e))))))) (q (q (q (q (q (q (w 0x22bc3178059142a 0x23244618851119a 0x3dd200cc8bd002a 0x74c32f4057849e) (w 0x54461885100b2 0x3fc32f40e58032 0x214400c85d901ca 0x564618059002a)) (q (w 0x3429f88f11d0d 0x230c4668b8b117e 0x6602c8015001e 0x1f340bc8ae70b61) (w 0x2e2c45f853f025e 0x230c4668019113a 0x5602c801508ce 0x5200ccc951499))) (q (q (w 0x2d2200ac05919ea 0x130c2f285230a72 0x5e40c681890ad6 0x178c3d9870f0d02) (w 0x5e42578a1881cb 0x1e8c387868101ca 0xcc39040e58bc6 0x1544b9802303a7)) (q (w 0x119c64a8c191242 0x9ac56681768443 0x3c4412642258bb2 0x163c6c78b9f03fa) (w 0x16400a81eb0142 0x74e0e9800a84c7 0x111c4b98d110ad2 0x3664072849d0232)))) (q (q (q (w 0x7ac6c7826f0412 0x22fc45e85e30f46 0x134409c40e5804a 0x4bc3e48b270812) (w 0x1ecc0728b63113a 0x98c46488510bc6 0x178445e858f1b92 0x14fc05088af00b2)) (q (w 0x233401288bf1186 0x164110801503d6 0x9bc05080250412 0x3960f580151b1e) (w 0x14c42618667164d 0x2c1318225113a 0x1642c78dc91346 0x7ac13780a10412))) (q (q (w 0x9445f88c30a7e 0x39607288cd002a 0x540f5871f0141 0x93200ac0e500b2) (w 0x5c6c040e588f2 0x278c555401784ea 0x8862ef8bc3139e 0x1f420aac4b902a9)) (q (w 0x27da112c483188a 0x6340c48951002e 0x2d8c0d68d990b66 0x22f42f081eb06d2) (w 0x266200bc7e1132a 0x15c44d788bf1786 0x130c29f8b2684c7 0x273c1108aab117e))))) (q (q (q (q (w 0x1ecc2ef805904c6 0x1f2c00b889d0bc6 0x22bc46688c7016e 0x22474c4221802a) (w 0x2f8c3ae8bf30b82 0xc42a4822504c7 0x227411088c9142a 0x1642a98ad7002e)) (q (w 0x231c46688af0bbe 0x20143e588bd1186 0x178c3d1870f016e 0x36c0fc4017802a) (w 0xdf474481410042 0x27dc17f824f0bfa 0x2d8c56a8d9912a2 0x265446388af0bbe))) (q (q (w 0x5e410e40db8fc2 0x1344204813916ba 0x4bc59387c90986 0x22fc2f187b303d6) (w 0x2d1c3a34139804a 0x1004204821b04be 0xc0c180844b08a6 0x25445bd89f705b6)) (q (w 0x36c6cc88c910a2 0x14fc09c889d16c6 0x22fc13788d11b1e 0x265400b8209004a) (w 0x22f42f187e10f46 0x22bc46688c71186 0x5402c85e103d6 0x3c0a4800a802f)))) (q (q (q (w 0x13e45f140db998a 0x17e434341398f3e 0x138c1fe8d250c2e 0x2c120a4c1a11442) (w 0x283c0bc84471272 0x7d426182a31a52 0x1fcc0f383ff082e 0x164429f89950f66)) (q (w 0x36c45f87e10bc6 0x231c45785df16c6 0x14fc0f08c9883f3 0x1f843998b8b117e) (w 0x227446188cd002e 0x5264e7814883c3 0x16400b81f903c1 0x7864618015119a))) (q (q (w 0x7b40fcc3cb1629 0xffc20b8525019e 0x178c4ca87b303ce 0x8242ef8b630fc2) (w 0x524067c025117e 0x14fc740800b0216 0x22fc13788d11b1e 0x177c0f581e1004a)) (q (w 0x22bc02c8017001e 0x230c00a88c7119a 0x21c0c681f68293 0x14940fa812d0436) (w 0x12fc25e81e707fe 0x2334461853f045e 0x7865b185e30f66 0x9bc468810b019d)))))) (q (q (q (q (q (w 0x3c0f5800d03c2 0x1ccc4ca85df151e 0x2324466853f0fc2 0x1c2067c8c3118e) (w 0x33c44e83c11a56 0x22fc3f0853f0ed6 0x23344618149151e 0x1642ef8017115e)) (q (w 0x241c2a24017802a 0x2fd444b89990126 0x2b1a067c4e707d6 0x52600784e71532) (w 0x4b425885790f09 0x1d54256817b02fa 0x24c0d685b3077a 0xfac58a889682f7))) (q (q (w 0x7864cc8aaa82fb 0x79e36f817911b9 0x97e09782218a7e 0x22f402c8017019d) (w 0x1fac282892c819f 0x4b44118e8f17c6 0x12b414984b10eaa 0x14fc0bd823b016e)) (q (w 0x199406788bf045e 0x22bc02c85530bc2 0x366445e88c3119a 0x532067cb6303d6) (w 0x33c428822f02a6 0x22f44618059002e 0x33e5b181eb1b32 0x6340c484091b01)))) (q (q (q (w 0x20a6c6810a4a 0x2c5458282c5069a 0xbac13a814d03da 0x1c3c3d9899505ce) (w 0x22fc29f85e30fc2 0x22f46cc80cf004a 0x233400b85e103d6 0x2d8c15183691186)) (q (w 0x600a88c7115e 0x15c40d088d1135d 0x25ac2238d110ade 0xd6c2e785e31082) (w 0x52400688bf09da 0x2d8c1518001001e 0x22bc0f58059002e 0x230c00a88c7119a))) (q (q (w 0x21d44d981e08003 0x1b7a067c3f10626 0x1c1a02fc0df00be 0x17e02f812b024a) (w 0xc42a48bf104c5 0x211c06788c9142a 0x3fc27381550b9e 0x227446388af0aa6)) (q (w 0x16443f985e30e1e 0x1f2c45e8ad703d6 0x4bc11d4149816e 0x22740a488bf0a7e) (w 0x33c6c74149917a 0x1ecc44e8b270986 0x9445f853f0bc6 0x5c0f580010292))))) (q (q (q (q (w 0x23344618059002a 0x2aac23b8be2819f 0x2324575857109fa 0x1f242618401019e) (w 0x22fc107853f164e 0x178c3d98149004a 0x16400b8553117a 0x22744618015119a)) (q (w 0x97c45f40178002 0x1a920a4cb8b019f 0x524466414d8d76 0x5c000889d1186) (w 0x173c420414980b2 0x8740bc80d282a7 0x2c9c261812f00b2 0x22fc29f85e30f66))) (q (q (w 0x227446688c3004a 0x7ac00080170292 0x467a80588003 0x216c11a88468003) (w 0x5e0bf89091672 0x292445f40598462 0xfa069c119025e 0x187c06c403f8d52)) (q (w 0xaec00888410c6a 0x20f469d41499236 0x5220aac0050832 0x52631a8b190906) (w 0x16a0bdce9b112d 0x130c1db41a19756 0x49e093813283c3 0x20142a4854d17d9)))) (q (q (q (w 0x2b5c2a48bec8267 0x7b625b8a150062 0x33d45e584a91cf1 0x3b2c2d086eb05de) (w 0x38fa107c2b50ca6 0x1174521421d8f9e 0x2d3c3258672845f 0x8d62c280548463)) (q (w 0x2aa450382ed1d95 0x2d8a11dc0010bba 0xb24400425f9bd6 0x2fa41c58bf104be) (w 0x1fcc46688af10b6 0x208441382810b22 0x97e1a88001118a 0xb0436f81a30735))) (q (q (w 0x18d431b804f076a 0xd4441088270502 0x2d3c24189168347 0x5640d182c91002) (w 0x2334457835104be 0x209c14085910fe6 0x97e00088c51042 0xbec0bc8c110aed)) (q (w 0x1b1c1f58b5284cf 0x15da136c8af0eaa 0x1c5a138c1790ada 0x15c4138828b87d6) (w 0x225c223826d051b 0x1fcc4578deb0c6a 0xa464638a530b22 0x55c58a825b1a09)))))))) (q (q (q (q (q (w 0x152436588970f1e 0x1d541368b4f086a 0x1fcc46288af044e 0x55e4638a530b22) (w 0x22bc16182670f21 0x1ab419182ae84b7 0x15c45f8825b1002 0xa0412f829102ae)) (q (w 0x22bc11d8a53118e 0x209c33288c5119a 0x1fcc3f087111042 0x9320abc0010b22) (w 0xb44765825f8622 0x83c1e586950aee 0x281c32b89630532 0x22bc00085dd1552))) (q (q (w 0x91408e811a841f 0x13c1da82c10dbe 0xa0431a86370346 0x46e1a88821104e) (w 0x2c640d1c95d0dd5 0xb24400848308fa 0xf2c1a8811b0c92 0x16443f985e30f7e)) (q (w 0x46e41088270502 0x99e2bb858304e1 0x1dc407683231011 0x7843ef426d8dbe) (w 0xa460bc857704ce 0x231c140811b04da 0x55c461820f14a6 0x209c33288c5115e)))) (q (q (q (w 0x16443f9882113ba 0x20c4369411b8002 0x3bc38282450c12 0x46400886ad0986) (w 0x1b7c0fb82af0d2e 0x13c1da82c10766 0x231445786350c6e 0x178c38780b71046)) (q (w 0x16443f9882113ba 0xd9a0abc8c714a6 0x5fc5bb88710b1e 0x83e45781790aee) (w 0x10d46848549170d 0xaae1138755169e 0x55c32482c91bee 0x16443f986650796))) (q (q (w 0x38fa0abc8c714a6 0x1d741f5889d1d32 0x1d545a784350a92 0x225c4108765044e) (w 0x18d402788af1bd6 0x231431b85910fe6 0x18d444b8447051a 0x16443f988af1bd6)) (q (w 0x21c2027c8c714a6 0x96c2bb817f0b1e 0xd9a12dc8af0f22 0x6440bf857b09f2) (w 0x362146c571115e 0x1dc40fb8011065a 0x1e2c14686df0d2a 0xaac5f886510ffe))))) (q (q (q (q (w 0x55c027864904b6 0x1c3c33288cd115e 0x1fcc3f087110bc6 0x4529811b0b22) (w 0x22f2027c23b118e 0x1aa42538a93163a 0xecc0fb82af00fa 0x18d431b8447076a)) (q (w 0x1fcc2f1870f118a 0xf2c4638a530b22 0x18cc253813c81b3 0x68c2a98149088e) (w 0x192410781f700fa 0x199445783cb01b2 0x1fcc2f187bf0e1e 0x231c0008a530b22))) (q (q (w 0x36602788c30476 0x20844ee8291115d 0x1c5a08dc5910fe6 0x230c06c811b02fa) (w 0x8ec52988c7009e 0x2302027c001115e 0x12a4548807d0576 0x23343fc83ff01b3)) (q (w 0x46e45e8821104e 0x15dc6fd80a90be5 0x2c642b987888153 0xc1c22388c10eb2) (w 0x1f417084a71bf6 0x272413a80a903ee 0x130406c884707fe 0x373c33982c5097a)))) (q (q (q (w 0x30630088af0182 0x23042bb87bd0af9 0x190c22384670532 0x178c3df88af0c82) (w 0x1c5c16f8b62827b 0x211c054869503ee 0x373c33980c10982 0x22f408d813d0c92)) (q (w 0x22bc2ee88c303da 0x231446688c90c02 0x1c3c05b88050f96 0x208441385e30f7e) (w 0x3063178001009e 0x17344238233004d 0x36445e84bb092e 0x13c46488af07fe))) (q (q (w 0x1f3c44e40278182 0x225c4238e9507d6 0x1b7c0fb82e10196 0x22f209ec5e30e1e) (w 0x21c42338ee71b5e 0x4f42bb817f04ce 0x373c33980271392 0x23344648601115e)) (w 0x209c05b8805118a 0x304000804f1042 0x4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,220453289410566),(6,963884131992879242),(7,14698537099),(10,1117021915707818015),(11,5801326268324235253167705597141021),(12,8523409193480704614602),(14,129207314276466),(17,14161666199),(18,1761313),(19,74962071623554412178571295),(21,1085490670330953761),(22,8486470643495065673878),(23,59847953079089831810809991),(24,12987016787981905813536),(26,10604445729),(27,23878203610465966420541455),(28,1008924524702572689),(30,1121523315909451977),(31,74054824005140013426073642),(32,2454453844411180794473893188698150),(33,11437499269896189689875),(39,9150670530332433055775),(40,7932514332890752081946),(41,8855446079908441407502),(42,1058466873409659014),(43,11142761253863632003114),(44,5801326268326965461364807724957727),(45,1035928528602734689),(46,1396214294466838550),(47,123615579906902095955222538),(48,1085464275340427320),(49,16174653495),(50,391858252256043039),(52,12987016787981905887309),(53,113813211979915),(54,289712426678033318798936170518),(55,517972787932028935),(56,93695994163116321102151711),(58,1121528813870022824),(59,1058472921126355058),(60,1843293),(61,16712081615),(63,8892109854235006476424),(65,827030392371196752716760342545),(66,136905372401833),(72,1751943688910684175),(75,23575750664013640577925126),(76,1360118426701742121),(77,1121524415823847643),(78,32038231518424478720802822),(79,136904701599858),(80,10604478497),(82,71032878373021100350234738),(84,71032730763028167909433371),(85,16711909490),(86,990912328974418034),(87,71032730551344142352498827),(88,17044175241230),(89,747748125482682656079890096145),(90,1085496717980942542),(91,413),(92,932323194030407702),(93,1612416774937829446),(94,886401642377635721902182293551),(95,981847946860093466),(96,74962071794730231151198239),(100,121506236358689),(103,66196584375353379920281631),(104,118211393142935),(105,986350994248163351),(106,8043618148896148742175),(107,284759156212289103443089768486),(108,8670902068621965787167),(109,8523413695980551921847),(110,7261870192064704909931283600498710),(111,17594266599438),(114,1085477472903168157),(116,8892389116448660373618),(117,8671010155020405497970),(122,15101255887),(123,32702370422052108271164855555639993704510256136198),(124,103367400792108542871592982),(126,995381289220464673),(127,8338914727845095194738),(128,113809185431598),(129,8080597252170094690443),(130,1121520566727778418),(131,950359589014364275),(132,698121168120897578),(134,284757040223115862520848039968),(135,9187564043222757023858),(136,30829305680793252013359110),(137,136903896244412),(138,916141522391061676920597569591),(139,34760565182894980355907613),(141,5030631863957349093699888701767711),(145,93696215596118192817561625),(147,156547503022194906266844678020992598204422),(153,8356652372350060854473787903254608),(154,1433654),(156,4685778898747893323750462636752924),(161,1085494515870302353),(162,15533140412437671641110),(163,32156849903345165088026223914710504380701331423263),(165,4685749180932399450771056817864735),(166,115460869079154),(167,968389382498607239),(168,282281462117727569246406565910),(169,124801751007274),(170,614091105900292572028767158407),(173,35364179619045444489150503),(174,75264487762128770334032072),(175,508960090112991264),(176,968391028141801606),(177,10604380193),(178,1080959577744859150),(179,995415378846400626),(180,6774564996098088503714114320130071),(181,846816880043695580120248672326),(182,36574212409954727564599328),(183,1085496714960543858),(184,132506990272657),(185,136901614207129),(187,41210936229538909918150507829535121522),(189,792724803412148267),(194,16711041117),(195,128658364440783),(203,27202970889757340920266758),(204,4206335084793312657414),(205,86446239810636085341716511),(207,856683827031219585549185794063),(208,8486470661638013788257),(209,129754989330522),(212,123155772473377),(213,14905446625006609326090),(214,824202164665835546),(216,995382389537398817),(217,86871082541087),(218,1058466323049701515),(219,66499000662538279307149450),(220,9003029041347177382002),(221,1085497268072366249),(222,1117019163707097185),(223,1085497268072366281),(224,4462669911486872350414054800588938),(228,1040445321497026649),(231,1085496718316241053),(232,1288047087694594070),(233,527426233476203905599208038538),(235,34760565381062160053256230),(236,708172734500929640585205383199),(237,129207314800840),(238,1288047087694561294),(239,58488486226286213858576681870402248727),(240,7505387885717887552917912582316059),(242,69823103872524109310328863),(243,66192267688615845080326166),(244,318534537220809780375818313409131528314886),(246,7464798280505647108667500210544672),(247,846785747067592254316488155151),(250,1540279456911474758),(251,1288047087694594062),(252,851239157404917786),(253,1288046537603203086),(254,132505916514461),(255,9187518990734413070488),(257,15503843414),(258,10551947481160811274251),(261,71032730763038616022532234),(262,1121520566324584562),(264,13893034119),(265,436899197472727065),(266,12987016787981636984849),(267,614091105199181172742953287795),(268,4783674560860028456538367714326193956242735110),(269,34759827421229969580310534),(270,93697359348278565242593311),(272,66193153172863779785138198),(274,7464753747913861870062463093432397),(275,53332488618016),(278,123709823377553),(279,8670983142771040805014),(280,111234531356220838533414989),(282,8670983144970063683718),(284,12685107368),(286,1008893188150878287),(287,282266651374322593258251894799),(288,111234457600773039487164461),(290,222104838832168),(298,13208413748962376736809),(302,8892371096551854358685),(303,1085466478122492076),(304,1121523315976298665),(305,389298481858629463983462506480196768759839),(308,9186996507748172447766),(310,284758550015187177772763308058),(311,123155906756641),(312,990902981178417179),(316,1085496718316494962),(317,63473070155292609173970966),(320,1612345298024603689),(321,9187564043226314096814),(322,100061396852759),(325,837765745676353562),(329,355810211233259546),(330,136355549880457),(331,8892371075658583056529),(340,9187577553474702426318),(343,1053968764427460658),(348,16712081486),(349,409860003831472142),(350,13208990287238907355206),(361,522480784801194034),(363,16712081577),(364,136903963025522),(365,360331405596942367),(376,1531950),(378,13355924648407215857675),(379,8485984209099603533871),(381,1035891143395065898),(388,4132304886632550826000),(390,1121528814138777714),(396,1414163272303001611),(397,409845160357371918),(399,17833685210871661313736710),(402,127008694263922),(408,6287829244992428595538186706436102),(411,102816485367922),(413,5755866086190589894703),(414,100617327632498),(415,102816350888050),(419,837768498751094899),(420,1121516168412774514),(429,1017933924591100018),(433,115461137539186),(434,1008920128266493985),(435,1117022464725647475),(442,16926990841650492131721238),(445,7505377983404543734616880419979314),(446,8523413693231168536710),(447,1558296054712582170),(448,1121528813870399662),(450,1058472920454709362),(456,8892393606853006991505),(458,284752505349182113926925770781),(463,55315034689386229911437448),(464,9187564043223428407410),(465,136905372278937),(469,369),(471,1058472920454586482),(478,544988887064903712),(479,544988886594748441),(480,8523328116583991533599),(506,220457719136328),(509,104579721240502737086144538),(517,62129386946608),(520,846849518089030855946956030024),(524,113812943519879),(527,517963990765641781),(528,118211392774279),(533,29319882629919617180581894),(540,4169428061659701960721),(545,4464621029226963460152),(548,55314997849942927288221841),(555,32039633624114613744893962),(564,9187559539076192452722),(567,50583642456090),(570,13208765039629923311654),(580,111611974221965),(582,1558296054712647754),(583,12987588814957059964960),(589,454664764074847113837390175494599036100635),(592,13872496541113814548536),(594,119857236893723),(598,436892599731879950),(601,1837530776011939919),(613,136904701649010),(617,12618117929806504124441),(620,124252666609715),(626,471006293541859169428238257925715126272006),(627,120410953375858),(630,120410684416114),(632,132506923532460),(633,963886882650996851),(643,1040449724912812182),(651,38386042735230309766337391595998986354),(652,442414),(653,100949253950924861789822993),(654,128655343083563),(657,1540279456911474710),(658,1540279456911376406),(660,391843957598208031),(669,102262299353139),(677,240187269024894923367306575878),(679,1121523862779265176),(685,1558295504352788506),(686,62565896143685233074757654),(688,391843406298734606),(689,121510397894811),(691,129207382008015),(699,119859249930267),(703,986406529652744306),(704,1914056233065988110),(709,1058466323318284403),(712,416),(713,9187577554025263587538),(717,4243160996958571937803),(719,1121528813869957288),(721,12618009843415447429145),(724,6936839127603273488371326264623110),(725,8043708259925788590112),(726,100949253977952506867752974),(727,100949106358957323512569887),(729,355810211233259542),(734,371),(735,7637668203529170501777),(737,30790016974870),(748,129208120270962),(750,15436898419),(751,15705333875),(753,428),(754,47834259308566),(760,27506272508047993652527118),(761,8670987648569691291822),(762,120410080764061),(769,118211795402866),(771,8671010164365583343730),(774,55616380669045303061651592),(776,10994750418568285085706),(777,891425031574052344718489354278),(782,544983387359035417),(783,409868250168680467),(784,57181517660198),(785,1666456670857748530),(787,136903291977842),(788,8855486620552029077654),(790,61481480574048798025138995563043119154),(795,517973337956999210),(807,66528238829624),(810,103367622153040725921095702),(816,1121528812594897041),(817,15100805277),(823,136900741759129),(825,1657386792527921232),(827,63779392602162),(828,1657386792527724592),(829,1657386792259289136),(830,136901479989362),(832,10551893420373029634070),(833,856757880895007686586643243027),(836,13356510187279153061935),(842,32989308600346),(844,134705409843314),(846,9187428909396083916950),(847,826978101976098343806891646990),(848,136904365981810),(849,10469253151),(850,134154512908402),(851,124258908258418),(857,16712114290),(858,136905641074802),(859,136905640812658),(860,16443416690),(861,16443154546),(864,1085488469898657973),(868,436899195593678877),(870,1693419988130267224),(871,1693419988130267192),(872,1693419988130136120),(873,1693419987324829752),(874,837756402578751502),(879,17594266632214),(880,5866771764703640297614),(881,255044967754003262176997089294),(886,463918595677175822),(887,932353976664580118),(888,1747449987975569480),(889,127006882013353),(891,481935193277063238),(892,213856219643910),(893,66527433523256),(894,216055242899462),(895,26296202859679909463449626),(896,213308745809960),(897,34456525915544702910005266),(898,222652312666118),(899,224851335921670),(900,1842038771873669164),(902,1400676665629884454),(903,3514655),(904,3547451),(905,7563957791726800871560),(906,86441553765684210439544854),(907,837769593967050778),(909,100065759387671),(910,120410952949907),(914,108202661326189092844003375),(915,1121528264047263858),(916,12986944727089064566861),(920,4427475311459307946008),(921,3547423),(926,218256548134952),(927,220455571390504),(928,216059672625224),(929,3187043),(934,164380478373928),(937,463901001343385614),(938,53332488683552),(939,34155991687194967395319822),(941,1121525514999611506),(942,213310893555784),(944,4464580488031405129753),(945,20106541055307373028807192243696033815),(946,3449143),(947,1121530463137849543),(949,3547447),(950,8707921672960638042284),(952,32989308665882),(953,123155503128607),(954,463901001410535438),(955,1017933926738837618),(960,10551929453568162258970),(961,3187015),(963,34758794277445106273533967),(967,224306009833544),(969,25995004526041467670028294),(971,136905641001160),(974,1058466322848145553),(975,1040451924674601102),(977,3514703),(978,1053969321499009231),(981,29319698144468883111936022),(982,12987016787981905428497),(983,3449175),(984,2941271),(985,3514711),(989,12987016787981637378080),(991,3514715),(992,1121528264315601077),(994,113812742332561),(995,6145825153060858341837383464468486),(996,396364600662482975),(999,83566574952471),(1000,1504253408134668358),(1001,11437373169657520209951),(1002,1121528813869924466),(1003,71032952232041246404968562),(1007,123709756686490),(1008,432),(1016,1010267275345448851108805279782),(1017,3416427),(1020,13208949747138566045766),(1022,1032476752812825342963425402906),(1025,1080977166776893528),(1027,34155954825249060334985233),(1032,1837521980254511180),(1034,53332220182560),(1035,463919145969901590),(1040,420),(1043,3449191),(1045,123705662603297),(1047,136901345615986),(1049,34155733468823776454246414),(1052,517972787932479526),(1053,4243215057748501389391),(1055,544988887132012576),(1056,58830449360938),(1057,927828394320977935),(1062,481918149437308975),(1064,131955220553809),(1066,129206509101195),(1067,26391433527334),(1068,963870386419859479),(1070,871584749913088801011032358944),(1071,1121530463204581529),(1072,1121525514261618830),(1074,129207784669357),(1077,1117015867252736089),(1078,10552501410720838311962),(1094,16175161513),(1100,517963990832963606),(1104,6774550139004043850762385377976338),(1105,6936520760599708434457),(1107,299615645461810701747874029590),(1115,12322780866295170981919),(1127,842271545871089778),(1128,123155906789409),(1131,1017933926604423282),(1133,1049465171444646094),(1137,569517102945257196904988704902),(1138,8486430115495793778730),(1139,113813212053594),(1143,123708481183889),(1145,12618554848791562485782),(1146,4665484109439625069234152926732362),(1147,119857237205085),(1151,10551947470165694996502),(1152,120410953269362),(1153,94909310897861870236352559),(1154,12322934001327489499206),(1155,14430126151),(1157,1080992568530608242),(1158,113813010899089),(1159,3449209),(1160,1058473471284658290),(1161,113643491678320666228826199),(1162,1040445324047564938),(1163,544988887400448032),(1165,409860003831472150),(1166,436899197002973213),(1168,1058466873409683663),(1170,124259244089458),(1171,3099395317540793450536),(1173,3481959),(1174,931039717331005828323848421448),(1175,7933045807684426907800),(1176,9150666051479267770566),(1177,14430101639),(1179,113652751966364216383438932),(1181,129758144512043),(1182,124259646742642),(1183,124259109585010),(1184,11142297321521979711530),(1185,1058466873409265803),(1186,927837191353401366),(1187,436899196801646618),(1188,13892698183),(1189,279803768576604364068803043350),(1192,11142315338119512449038),(1193,1040451375120064627),(1194,1062978718434410635),(1195,16375980203),(1196,88521223381088),(1197,15101173963),(1198,14831845466),(1199,16175161576),(1200,15100747792),(1202,103909955985435),(1205,3514721),(1206,3481935),(1211,15101305032),(1213,120410416455834),(1214,3481903),(1217,120407194820742),(1218,1697887849535553558),(1219,1292563332980850710),(1221,981902930159935603),(1222,113812742463633),(1224,517946946456313882),(1225,36574212409954727564607520),(1226,3547439),(1227,111834272426527470155358258),(1228,14832853192),(1229,9150593984536427307062),(1230,16711614578),(1231,986405980031524979),(1234,136904365719666),(1238,1843400),(1239,12987052816778924843040),(1240,995358746010640467),(1242,16712007794),(1243,120410953392282),(1244,120410818887794),(1245,1121520564580032626),(1250,986400482003206258),(1251,123147517157401),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,1053968764359983142),(1255,1117025213437550707),(1257,16174620839),(1259,930967483754975380807849967688),(1260,127007485706375),(1261,120410080493651),(1262,3449203),(1263,132502963200105),(1268,118208171532426),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,13872496542762679066649),(1273,3416435),(1275,11142315338119445266446),(1276,1116992773346967574),(1277,1058466873409724530),(1278,13208332681418425950255),(1279,129207784136843),(1280,8671010166567827783815),(1282,111225640025575111036100625),(1283,132506923581610),(1285,136901278662770),(1286,134156593750236),(1287,120410617757896),(1289,136905036890226),(1290,508960090113040416),(1291,124256962101362),(1293,109411771653779054783848495),(1294,16376365165),(1295,1117022462577901683),(1296,120410617389210),(1297,123709823377561),(1298,74962256307208068395270259),(1299,13872496542762007986201),(1300,132506990731465),(1301,1121511768487010418),(1305,990912328102043782),(1306,1017931725836279922),(1309,127007486189710),(1311,2914833287466285522969),(1312,67707963312575267686416417),(1313,1013428127551553686),(1315,29319698112917294823981070),(1316,120410952876146),(1317,968390482010407111),(1319,124257364779122),(1320,353),(1321,128658296430691),(1323,13288718414),(1324,1117025214578606280),(1325,12766200861180406939674),(1326,136903963148402),(1328,7933045821426375999626),(1330,13288783958),(1334,1121520564311597170),(1335,120958427046002),(1337,12618036865563303231567),(1339,1302582),(1340,8080637785666051260531),(1341,1121525515335155826),(1342,14430126103),(1343,1058470170803470504),(1344,517946396431958042),(1345,1121530463741853896),(1346,1302574),(1349,129207314784410),(1350,990912327095312498),(1351,74962256293718162583183475),(1352,129207314800838),(1353,134155519877308),(1354,1099007517198532722),(1355,16712106153),(1357,10551929440923711389721),(1358,1540347076943732758),(1359,103371717906723774963310614),(1360,10551893420373096783894),(1364,74962293205220706565341299),(1365,8634067138824709456076),(1367,1121525513388925042),(1370,1121528814138663081),(1371,136905372786864),(1372,27506272503542194532073478),(1373,9187537018878160076914),(1375,299607785746815195682787483658),(1376,86441553801710807428620317),(1378,50583642456138),(1379,1040449725517127830),(1380,1121528813467705458),(1382,129207784661197),(1383,129207784562893),(1384,13577312604388730871887),(1385,517964540790104090),(1387,12987052816778052313120),(1388,614091105900292572029304602831),(1389,8338896710697806643314),(1390,1121525511442636914),(1391,424),(1392,1058459725509836934),(1397,508960090381549647),(1400,9187496482084272898162),(1401,136905372393641),(1402,12765628834750780792858),(1403,1058473471284396146),(1404,12322906976431257542670),(1406,13208413754460270772294),(1407,136904701657257),(1409,1121523315976364201),(1410,481917599077490714),(1411,1040424433863508106),(1413,136905574195431),(1414,1121524415823880413),(1415,16711491698),(1416,9150593986729276547159),(1418,481918149437284378),(1420,12765561280205473407007),(1421,15100780697),(1422,1053962166820683855),(1425,3800385095994014294027),(1426,12618090910408166268998),(1427,12617969311018801094687),(1429,117110606110834),(1433,100949475365906288218857546),(1435,136905372827879),(1436,10551893412126692425745),(1440,1099010266179010764),(1442,123623216985036756824997898),(1444,26297235985448724523532298),(1445,11437373171306787553299),(1449,8634112154473709068347),(1450,108207494967663784778072111),(1452,720663361888641039),(1454,4243233054552609906714),(1455,123155772538913),(1456,8892371096001964261520),(1457,1499182),(1458,7748434218219788238904),(1459,8634112154473641828406),(1461,34759974995184208725999622),(1462,91277847448039477437923375),(1463,4243165518152532975645),(1466,1013430323218956363),(1469,12322934001327489499150),(1471,1666466567536140370),(1476,3911169165215450349574),(1477,15503909071),(1481,9187559541275551695048),(1482,1121526064285843656),(1484,14429634643),(1485,16711614581),(1495,179771359182854),(1497,14832697501),(1505,1085494518957662409),(1508,1121523315976626377),(1509,132506990485703),(1521,3431499767861029175324),(1522,1085496717980950733),(1524,136351656902713),(1525,986406530055225478),(1526,7464226349789387355817909219360840),(1528,1630361895557636173),(1529,10551803340134145040398),(1533,127008761258150),(1536,1085496717242679497),(1538,118207768879242),(1543,1666466566462398514),(1544,120960977158219),(1548,121510733349021),(1551,8560329705972183711912),(1554,16712106041),(1555,1058466323184050376),(1556,132506923630797),(1557,12618090908207934595091),(1558,1121528814004502732),(1559,1121523315976560841),(1560,28110587807869520008265734),(1564,129207381868717),(1565,1058470171474780360),(1567,136904768413877),(1572,129207381631133),(1580,12684951709),(1584,16376365229),(1586,130306826453197),(1588,136905372786861),(1595,8670987639222433071242),(1596,111829881547431942942285874),(1597,136905305669845),(1598,1121528264047296712),(1600,544988887400505424),(1603,851282596570955932),(1605,986399382491603098),(1609,129207784562827),(1610,127007486197961),(1612,10551929453568162258958),(1615,9187559541275484586184),(1620,129206509478030),(1621,129206509478086),(1625,86441553801713007995387935),(1628,113812742193227),(1631,1666430276136091730),(1640,136904701190297),(1641,113812741644303),(1650,8892389113697934983342),(1653,16711614645),(1657,205060126621702),(1658,1843419),(1659,1099010266178748593),(1663,118211392749703),(1667,1824007878944710662),(1670,14765433011),(1673,1044962122311000233),(1678,13355929156954645700650),(1681,1040448076048335047),(1697,8523413684433464967302),(1698,6789122481387425939603),(1699,127007485845639),(1703,1612398074918617126),(1704,1040449725651321031),(1705,69823804979453883109982342),(1706,31131758528153741401669642),(1709,111829918476942290041921591),(1712,11437499272096421175334),(1713,127008023109782),(1714,968390482010407062),(1715,128107534688406),(1718,127008760782983),(1720,120410080534685),(1727,1049465171377447046),(1732,12322888959833724805134),(1735,123155906691105),(1737,13577731441903123890273),(1740,113260301246479),(1743,119853948723275),(1746,995415378779332754),(1748,129207784399021),(1749,129207784300717),(1756,15100797085),(1760,6494015110253986848910),(1764,1058466873409249419),(1765,1843233),(1767,13577348635934797389872),(1768,1085494518957547689),(1769,118208171548743),(1775,16711852201),(1776,134156593750204),(1778,990912328639144093),(1780,134155184021661),(1781,13355929156955920621615),(1782,127008760971369),(1784,97318524297328),(1789,129207314800782),(1790,10551947463568558104593),(1791,8634058125027780444298),(1794,126458200178759),(1795,129207381893308),(1796,8855364996965891448886),(1798,123709756276893),(1800,7600878300365559554063),(1809,9150666051479267508390),(1813,13355924648408021327914),(1814,14905478146905801613352),(1817,13872496542763753201720),(1821,103367622207080622914215958),(1823,11437499272096421175318),(1827,75264524642109965081100456),(1828,16711909557),(1833,132503030800430),(1836,14428987415),(1837,11437373169657520111647),(1841,1819518574713471015),(1844,131951059410991),(1849,15100797081),(1851,12765628834200420605963),(1856,127007485730951),(1860,8523413693231168536719),(1863,1751932692720738310),(1864,1121530463808970936),(1865,129206509478058),(1866,15100747921),(1868,1751930493697449994),(1871,12765583798204147130397),(1872,112443752355270242096021554),(1882,11437526291494759424041),(1883,117581244339748101895807014),(1884,123705595469969),(1887,109411956121223638827786285),(1888,8195009592078595304595239553302568),(1889,1823983689688825871),(1890,11142099159290017587238),(1891,950361788171845811),(1893,16175161520),(1894,15101288608),(1896,11585037196439035723823),(1899,11142887295272188502030),(1905,1121523314298642585),(1909,15100780689),(1911,123709823328401),(1913,132506654736553),(1914,9187559539075454533801),(1919,136901345615989),(1920,16711590041),(1926,113259361722383),(1931,136905372786872),(1943,132506654679185),(1948,1121530463137374361),(1949,7859141725703172726934),(1950,111829881506892948957519927),(1953,1824007880823758854),(1957,109411771653780155100643355),(1958,98967926169768),(1960,108203104088588605979025455),(1964,16711606453),(1966,8892389113697733558444),(1972,981871590654828571),(1973,91277847339953085911261201),(1975,100949475365906288218857486),(1978,11142761248908380553254),(1980,129206508986507),(1981,986399382491603083),(1983,134155184078957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c372850b06cd 0x4f60bc85770fbe 0x12423e8b6b08ad 0x11bc58c842d0992) (w 0x68c375857112ee 0x19242da85e30f7e 0xf2c49d86948293 0x1b7c0fb80110292)) (q (w 0x3040138649027a 0x1c3c45785dd0c5e 0x9c2013c0010bc6 0x21c42c78a2103c2) (w 0x22bc0bc857702fe 0x16443f9882113ba 0x2b5c3b185188183 0x1f2c0f588bd1b32))) (q (q (w 0x153410a413d816e 0xa9c37c86f1012e 0xbec30f8b190546 0x178c3df80b70f96) (w 0x22bc09e84931972 0x16443f988c70462 0x6c1ff80b7100a 0x23143008a530bd6)) (q (w 0x25e03e8821104e 0xfac2a482631139 0x28540188ad7112e 0x22bc0f588bd1b32) (w 0xbf43548cf6827b 0xa8c1d98897055e 0xf2c46388af0532 0x1f465c82fa8293)))) (q (q (q (w 0x524145889682af 0x25c09e81570546 0x1fcc11887cb115e 0xffc05b88050b22) (w 0x18042f5824f0ff2 0x208441388c51192 0x3040fb807d0dbe 0x178c3878a53118e)) (q (w 0x18dc17f817a812f 0x7a209ecdcf1bd6 0x3a5427e83eb0f9e 0x296c2018af5112e) (w 0x1efc45e8d990b56 0x7ac2c887f30462 0x17ac00d80b7100a 0x208441388c50c02))) (q (q (w 0x1b7c2f1870f03ee 0x230452988c70182 0x52652188be8037 0x1f41ff84a90035) (w 0x178c38780c103ee 0x1b3a00dc8c714a6 0xf2c354826d0502 0x154c2c181a30dca)) (q (w 0x230c09e86490036 0x3040fb807d012e 0x231c3fc85eb049e 0x209c3f9802714a6) (w 0x180440288230e1e 0x2dc2f188210b22 0x2334457804f1192 0x171a00dc001118a))))) (q (q (q (q (w 0x2582013c85b12b2 0x126c018404f9672 0x7cc0a84097896e 0x7cc3d5413d8dda) (w 0x55e29f84b71066 0x2834375869919c9 0x249456c417b8ca6 0x10fc52c417d8bb6)) (q (w 0x16e0aa805a8347 0x55632981a312bd 0x68e3298c0114b1 0x3c273814f0015) (w 0x160c4fd414f86b6 0x5c60b8889683c3 0x29240f4c285117d 0x15c44fd420f8232))) (q (q (w 0x15c42b342158062 0x8bc2534231935e 0x128a119c07d045f 0x119c32981db1796) (w 0x8ee03e8dfa83b7 0x3642d58d9902e1 0x7ac32982bb02aa 0x3664608001115e)) (q (w 0xaec2f187bf033d 0x1643e74155917a 0x1c3c1f5889d0b9a 0xa4c48d85e3112e) (w 0x15dc46088af117a 0x111c03c837e80b3 0x1d0c3784079894e 0x22fc2a685d700a2)))) (q (q (q (w 0x7b40b689930236 0x231446688af0036 0x232431785771182 0x36405b88050f96) (w 0x522028c8c30002 0x3a54654885b1536 0xfac44b8081108e 0x3d445f40d980fa)) (q (w 0x16406c889d025e 0x246c08c82bb0aee 0x178c38788af1182 0x3bc215405180a2) (w 0x296c0aa808915ae 0x246c15d8011117a 0x1efc05b87cb1182 0x16c0f440598bc6))) (q (q (w 0x1f448d801b02fa 0x14402c88c10576 0x445788cd0aee 0x130c73b8e9880b7) (w 0x68456d875d113a 0x264c45f854d0a92 0x16402d88c902da 0x2314466801b128e)) (q (w 0x246c46385db0aee 0x178c3df88af1182 0x216a02cc00100a2 0x1ea426b81211dde) (w 0x3bc27e85710e0e 0x16ac52d8af50112 0x231c2bb81eb117a 0x230448d82bb0022)))))) (q (q (q (q (q (w 0x1e42f187bf115e 0x1f43df80591186 0x15dc02882bb0bc6 0x146457801b1182) (w 0x163c0bd81fd04bd 0x21c40b78ecb1442 0x166457817902fe 0xa4c44b83eb041d)) (q (w 0x6c02c805b8dbe 0x85202cc8bd00a2 0x4cc48b407994a2 0x22fa06cc0b7142a) (w 0x232442883bd00f2 0x233400d88bd00b2 0x37ea02cc8c300a2 0x6c02c8079803a))) (q (q (w 0x111c09e405980a2 0x16144fd856d117e 0x22bc0bc817f10e2 0x6c45e805b0aa6) (w 0x1640288001118a 0x166028801b00f2 0x130c45f853f14e5 0x21c42c78a21015a)) (q (w 0x2314457817902fe 0x3fa02dc5e30f66 0x1e0409a40ad87d6 0xa4c44b80ad117e) (w 0x6c02888cd00b6 0x1642f1870f0bb6 0x53c07f405b8002 0x22741ad800c815b)))) (q (q (q (w 0x14fc0f3812f001b 0x22f400780ad117e 0x6c02888cd00b6 0x16e02c80010bb6) (w 0x5fc2b5858510e1 0x3fc0d680f582f2 0x46e45e88af09ce 0x5fc09e8b7510e1)) (q (w 0x216c027855302f2 0x46c45f81510242 0x154c46288af117a 0x9a027c5e30e1e) (w 0x21c4261858509a6 0x9e461817f01ea 0x22fc01387810019 0x230c027800f015a))) (q (q (w 0x178c38787b300b6 0x233402880590bb6 0x36000801b115e 0x1a0c07c812d09c9) (w 0x1e8c387883b080e 0x6e2f187bf0f66 0x9e0f58e950365 0x22440b85431571)) (q (w 0x156c37681f1011e 0x1f44027c025117e 0x22fc2038af5089e 0x11fc5f64051804a) (w 0x3dc6c4405987e6 0x205c22881f1025a 0x178c3df87a300a2 0x22fc2678821104e))))) (q (q (q (q (w 0x1ca4539804f004a 0x9445f853f0036 0x1efc3d980b70f96 0xd940de401b8bc6) (w 0x37c4343404f9186 0x180404388c9112e 0x15d44eb85a90bfe 0x101420684c507f6)) (q (w 0x1f24593807d07fe 0x227409781450162 0x1efc00d88bd009e 0x178c41088230f66) (w 0x23144608577016e 0x14fc0f58d8f0002 0x9445f88cd1186 0xe7c224401b801a))) (q (q (w 0x6f4428803300fe 0x4640f8889d1b12 0x178c40b87c90f46 0x363c13788c50412) (w 0x2334461853f03d6 0x9470288bd117e 0x29bc446824c80a3 0x28202dc58f03fa)) (q (w 0x340f5800100a2 0x1f412c89f680a3 0x263425488c7112e 0x1f244ca83ff1522) (w 0x363c46288af0fc2 0x2334461853f03d6 0x227400d8025117e 0x40068051009e)))) (q (q (q (w 0x391a006c00d1b96 0x3cbc1268313187e 0x6e30a8c69156e 0x217a027c2d70fa9) (w 0x1a7429740518d6e 0x23e0d2810280ff 0x281c7ae82cb1d95 0x1e8c34f80de815b)) (q (w 0x1acc15440f78bc6 0x177c00d40f989ce 0x321a00dc61512be 0x145432d86db03aa) (w 0x1af408989b709b6 0x2f244cc83fd172a 0x130c2c94103959a 0x1a4c34b811b8d52))) (q (q (w 0x319437241218b9e 0x1a5c35484c31682 0x9dc088412d8d26 0x22dc4cc8c108223) (w 0x3542099c3ff0836 0x4d6297853309b6 0xde209ec2650499 0xca471f81890222)) (q (w 0x5261e086ee8223 0x10420a7c6b50db5 0x37443eb41518986 0x7c0ba41558c2e) (w 0x7e2fe8d430052 0x38a014c58f0361 0x17dc7118033051e 0x30c20b7c37d1d12))))))) (q (q (q (q (q (q (w 0x10042048b2708f6 0x178c3d987c915d6 0x130c5b24171809a 0x5562ec815482f7) (w 0x5c20c4c4c304f5 0x62c5bd88a10a6e 0x4bc2f180b10f46 0xc0c180831e82e3)) (q (w 0xd5430289ec833f 0x1a5c349837b01de 0x20844ee88270776 0x68608c87e10e22) (w 0x1a5c34984ff09a9 0xb0415381a0834b 0x26441948a810ba2 0x6920d0c6df0256))) (q (q (w 0x1e9c75083d30432 0xc1aa877b1032 0xb0415386931d32 0x26441948a810ba2) (w 0x1c3c3c0882113ba 0x1b7c09581250bc6 0x12f402c82268007 0x11c160809c80b3)) (q (w 0x444c88a81024a 0x27612c8d4e808f 0x7da0afc54d02bd 0x1c3c076834d047e) (w 0x178c5828b150dbe 0x6b627e8754834b 0x4ac0928baf081d 0xc844f741b1825e)))) (q (q (q (w 0x37c1bc808d0656 0xcc20dec8210eca 0x7560228259011a 0x12c15f87050355) (w 0x4ac0f987530eea 0x201402c41ab824a 0x1345bd4059816e 0x1162044c08903ee)) (q (w 0x7cc04b8b7b095a 0x1e8c04480b70f96 0x359204bc5e30e1e 0x3461fe841501a2) (w 0x1dac0e881d503b9 0x1bf438c41d18e66 0x3cf204ac011012a 0x18b20eac1311712))) (q (q (w 0x75445f8ac719fe 0x77619485e10232 0x1e7c0248153127d 0xdc44fb807d012a) (w 0x3143f089950926 0x54e193831d0546 0x178c4b589af0405 0x35e06b89fc83cf)) (q (w 0x19dc31c86a91efd 0x1fcc2b885550aae 0x32c3a941e98b22 0x2852065c2a316da) (w 0xa6408441eb8a7e 0x6bc2368a788213 0x1bc10d41af8012 0xaa445f8f6f0a7a))))) (q (q (q (q (w 0x1a4c34b86a90986 0xc44e582f517e2 0x224444a8329142a 0x25ac3d188851112) (w 0x1fcc41089dd0bc6 0x35c6f5406f8b22 0x60c01b89f681af 0x2d7408b83cd079e)) (q (w 0x1f844ca8329109a 0x152402c875c806f 0x179202cc15f1326 0x2d2c0cc813101ba) (w 0x96420387251646 0x209c3f0876b0c5e 0x15c442e40dd9042 0x29242bf813f1556))) (q (q (w 0x614113419989ce 0x111c5148a0e83db 0x176c6f588410c92 0xa8c07f84e70b9e) (w 0x1a820f8c5910fe6 0x277a0fec9a51d8e 0x2db47a8863705fe 0x18043b0420f8546)) (q (w 0x119c00781b6842b 0x8663fe8ad2836f 0x6de2338019036d 0x80a10dca9d04f5) (w 0xada113c399144e 0xb741f8423f85ba 0x97e17c889684b7 0x225a061c2dd0185)))) (q (q (q (w 0xb745b04263921a 0x99e16e8c1e84cb 0x31da136c2dd0701 0xb746a1427185ba) (w 0xa1616e8d5284eb 0x2512145c2dd0ed9 0xb74554428d85ba 0xa4616e85f2851f)) (q (w 0xa0a056c2dd0159 0x98444b428385ba 0xa9e6d5889684c3 0x145a155cd13112d) (w 0xb7401642b185ba 0x82e16e820a805b 0x1f5a0b2c2dd02c9 0xb740ee42b585ba))) (q (q (w 0x55616e815483bb 0x22fa00fc2dd003d 0x846bf42b7804a 0x1334134402181c6) (w 0xa44311892084d3 0x7340e38770858b 0x186c3cb86da838f 0x2c140e2884c839b)) (q (w 0x2ce06680b2838b 0x3362e78f3d0bb1 0x146a101c5410405 0xadc06c42cb8976) (w 0x3444342cd8886 0x17741488a8485a3 0x1f1412c847485ab 0x19cc2608847150a)))))) (q (q (q (q (q (w 0xb7630086430c92 0x28143a9809506f1 0x6540c98a8504b2 0x209c16e82991502) (w 0x1f8441088050ed6 0x23244608329016e 0x3445788c51186 0xb5424985dd05a2)) (q (w 0x2afa04ac8cd05a2 0x2ccc32a8f6f0092 0x2b4415b8393058e 0xb3440287a30f66) (w 0x178c30080d90816 0x232442888bd016e 0x25431788c51186 0xa3c5424049919a))) (q (q (w 0x12616885dd0092 0x3ada04aca8505a1 0x18044108059104e 0xb9206cc62f00b3) (w 0x1044ca829b0602 0xadc12c86010fc2 0x2324542825901b2 0x18bc46288cd1186)) (q (w 0x10645782d10092 0x1262f585ff12bd 0x2b42e78821104e 0x10404a88c504b2) (w 0x36630180d08083 0xa3e10486630141 0x3584163c4d906e5 0x1dac05b88231c66)))) (q (q (q (w 0x9642f585cf0fc2 0xb3641088270c02 0x23241668e7317d1 0x12216ac369118a) (w 0x2b42e788c504b2 0x208441388af05aa 0x10604a82d10082 0x2332024c2d5115d)) (q (w 0x31ec06840418082 0xca456787d3117e 0x11a445f42d58bba 0x230447f8cb30232) (w 0x1ccc45782d500f2 0xb5602087e10ed6 0x1e6404b804703ed 0x28540448e3f00be))) (q (q (w 0xb5445e885103da 0x232446188af0c5e 0x1e8c3f0876b0e66 0x93204bc0410bc6) (w 0xa9c5678ceb1dea 0xb542ee899c85ab 0x303c46d42d58082 0x51a16ec6dd0db6)) (q (w 0xca416e88bf1966 0xb5445e885103da 0x22bc3178097071e 0x232446188c5110e) (w 0x2dc3e5859113e6 0x1ecc3d187e10e66 0x282a04bc0410bc6 0x1cc20a3cadd105e))))) (q (q (q (q (w 0x1c5c54082c106a2 0x38fc03880a904ee 0x1b141b481470bba 0x1043f0876b115e) (w 0xa42b440a9825e 0x16e4261814701aa 0x2ccc40b85e5088e 0x4bc05488bd1c0a)) (q (w 0x363c3b989c711a2 0x1e8c04b8025056e 0x231446188c90bc6 0x191a04bc041110e) (w 0x262c2338dfb04be 0x17745678c7b07fa 0x2ac07c81668153 0x25e542809681ab))) (q (q (w 0x96a07cc1d9110d 0x97e04b81d986d2 0x1ac213bc98b18f9 0xd4c09886f91032) (w 0x2d2c0ca848d0a0a 0x13346ad837306f2 0x230419482590432 0x1dac2c888af118a)) (q (w 0x27742f187bf0fc2 0x215413884471042 0xa445678277117e 0xb0602086c50bba) (w 0x9642f585ff1369 0x208441382d5918a 0x97c160875b0b9e 0x97e020809706d2)))) (q (q (q (w 0x5a41c782dd117d 0x2854018837306f2 0x22f4428832904b2 0x22bc46288c31192) (w 0x1f843b580b70f96 0x20844ee85e30f46 0x231406e88bc85c3 0xb9e45f80dd915e)) (q (w 0x97c17080d581aa 0x9c2170c041012e 0x1f46cc8119015e 0x2ccc7b78379088e) (w 0x232445e832904b2 0x1dac45788c51186 0x17742f187a30fc2 0xb8415b8209012e))) (q (q (w 0x37415b40af84be 0x25c170825f015e 0x1ccc54280f8812f 0x10405488bf0fc2) (w 0xe3c0b9821c8153 0xa9c54282dd110e 0x3d2057c3290bba 0x1e042f285770986)) (q (w 0x22bc3f08733025e 0x3d6542888681bb 0x22fc70280dd81ba 0x1dac04b88af015e) (w 0x10441089dd0fc2 0x12ec04140a98152 0x3e6542828e8107 0x932054c0970152)))))))) (q (q (q (q (q (q (q (w 0x130c2238363155e 0x22bc7b4846f06fe 0x160c2f187bf1182 0x2ac58785710b32) (w 0x1040548a85133a 0x8760ec80a9812e 0x22fc40389610e35 0x35841bc838f05ba)) (q (w 0x231446488bd04b2 0x27743f0876b06d2 0xb0445783291042 0x1040548097043a) (w 0x1d6c2e782d4812f 0x2a44108827012e 0x2a0a04bc04106d2 0x211a054c533082a))) (q (q (w 0x272041ceeb0106 0x27607f89010b9e 0x25a07fc2bd0eb5 0x166a10ec04100f6) (w 0x30b436e425f8542 0x1334562414f829e 0x1afc6f042a19166 0xee47298f4d0796)) (q (w 0x1c4450382991d96 0x22bc19485dd0fc2 0xc3415ec0970082 0x1e02160c041012e) (w 0xd2444388bf0aee 0x8743f087330582 0xb0602082bd150a 0xe8c35a86610499)))) (q (q (q (w 0x209c1b480ff105e 0x9bc45e84071042 0xb0415b88c51b1e 0x10404b82bd150a) (w 0x177405640ff843a 0xaf607f8097812e 0xda441088270139 0xaf410e80d4813b)) (q (w 0x22ba06ac0ff0082 0x27743f0876b015e 0x106020821d1042 0x381445f80dd01a9) (w 0x10604b821d0082 0x23142e2809d02cd 0x87402082c105ce 0x10606a8dcb01aa))) (q (q (w 0x230c460853f0219 0x5407a4097919a 0x7ac45e409d8082 0x2be46688c31192) (w 0x288a00cc01900a9 0x14a06ace9501fa 0x1544786885b027e 0x230c01c848f0392)) (q (w 0x2854118809681bb 0x230c466853f015e 0x109401740fd9192 0x14c005807d1e1a) (w 0x1c744cc82c51286 0xbe283882113ba 0x23dc48e81e710a1 0xefa029c8711182))))) (q (q (q (q (w 0xbc162885b10a2 0x46412785071332 0x1dac19485c31ac2 0x14c41089dd0fc2) (w 0x230c05b87cb01ba 0x424322402f8082 0x4d432c8a8b08c2 0x14c0178be9027e)) (q (w 0x1f2c07e88bf01ba 0xda446688c3016e 0x5404e88870bc2 0x221a017c8af0082) (w 0x10400a802f1b72 0x26b467a895281fb 0x2dba07fc041005e 0x3b342e488c10ae2))) (q (q (w 0x22fc30e885b0456 0x233407e887101fe 0xca40208015110e 0x2dea017c02f115e) (w 0x130c45e852316b2 0x163c2b5844708ce 0x75207ec19d1ae2 0x2304479812904be)) (q (w 0x200a07fc2b7004a 0x21c40d481c70f3a 0x3f415b88c30a7e 0x18bc461853f01fe) (w 0x1e8c19488c9056e 0x20844ee85e30f66 0x36e406a40fd8412 0xca430e885b01fa)))) (q (q (q (w 0x221c2f088af119a 0xadc0208015013a 0x129438b402f805e 0x37845d989990796) (w 0x130c3548c01141a 0x2b42e786970d26 0xda441089dd115e 0x13c206ac8af0652)) (q (w 0x22fc4d7857100c6 0x27405b87cb01aa 0x3f646188cd005e 0x22fc30e8e7310b5) (w 0x2334017809d01aa 0xca40208015110e 0xde206ac0fd115e 0x3b0207ec13104ae))) (q (q (w 0x3f438288cd1d6a 0xf2c1dc83190536 0x1a4c26886a91bc2 0x1dac38889dd0d2e) (w 0x178431787e11042 0x2b42e78329056e 0xbc06a88af013a 0x181c158402f8082)) (q (w 0x3562ec83af070a 0x1aa43c181511529 0x1d5432786f10f66 0xa4446085e302be) (w 0x14fc2ec85e10926 0x176405688c9015e 0x27406a88bf1186 0x1040178015110e)))))) (q (q (q (q (q (w 0x3b14384410986d2 0x275c3c7824f0ce2 0x208c4ca822302ee 0x14c3aa85730aea) (w 0xef405b87e102be 0x23241488acf1182 0x22fc29f85d9015a 0x54443809d01aa)) (q (w 0xda45f48041005e 0x14941ff827482a3 0x2ba09dc1190276 0x2b4461810902a2) (w 0x27406a88bf0bb2 0xda40208015110e 0x35646688af005e 0x354084ccf500ed))) (q (q (w 0xb1a06ac02f0082 0x5463f0864f0ed6 0x1bec12785ff15ed 0x99a0a8c5d902a2) (w 0x176414a8af7050e 0x2fa409d817482cf 0x178c0a887b3071e 0x221c46688c30a7e)) (q (w 0x59c15b8209002a 0x35404e85d9015a 0x5601783690082 0x10400a8ecd00ed) (w 0x5606a8209005e 0xe54438858f1bd1 0x22bc0208103117e 0x216a017c0150d7e)))) (q (q (q (w 0x15dc1ba811f1e02 0x22bc1948015005e 0xbc1c78cea805f 0x5413082a7049a) (w 0x5e4510402f8082 0x22fc1ca86ff10e2 0x16f434b81210986 0x22bc1948041002a)) (q (w 0x11c15d409d8b9e 0x274460857706ea 0x11e45783290c5e 0x542de8b9b0d25) (w 0xe3c2e788af0652 0x96c443802f008e 0x26c2a7402f86d2 0x196c5ca40479c92))) (q (q (w 0x318428485928137 0x2764a983fd0d7a 0x1b7206acddf07f9 0x484081413b839a) (w 0x2f8c0c18b488207 0x8940b487870116 0x24145bd853d0a6e 0x21442238a150062)) (q (w 0x154c1488271117a 0x1e8c05b88050f96 0x277408188bf0bc6 0x22bc19488c91042) (w 0x11a090c041002a 0x186c04d824d1e02 0x1a4c35486d7152e 0x162c0d781210b9e))))) (q (q (q (q (w 0xca441089dd0206 0x1045428369115e 0x932023c02f002a 0x15c457f88651c92) (w 0x6540ee409b8062 0x22fc10c82690326 0x277404d88bd1716 0x2dc41085910f96)) (q (w 0x22bc46488c10652 0x54020862f06d2 0x186c3cb89568137 0x29fc1338643090a) (w 0x92c123865b10ca 0xbc04d8a848207 0x46c45f402f808e 0x277406686970d26))) (q (q (w 0x22bc46083291042 0x26e2e780150082 0xba06ac95301a9 0xbe46180470136) (w 0xbc023c61512bd 0x9ba017c041002a 0x2a1404dc2a70cde 0x19246c988c88237)) (q (w 0x186c05b8b95100a 0x46c14882670bfe 0x26a08dcacd15fe 0x19ca04dca8504c2) (w 0x22bc46480ff0b76 0x201402085e10c5e 0x27742f187b3016e 0x2bfc13385ff1042)))) (q (q (q (w 0x1041b4828b0c92 0x46c04d8103002a 0xbc020801506d2 0x2d7c0648de88137) (w 0x2a5a064c6bf1e02 0x22bc19486930d52 0x26c41089dd0b9e 0x14ec34940ff802a)) (q (w 0x2e5430d86d70d52 0x32407f824d0cb6 0x27742e780250b16 0x104017809b1042) (w 0x33446040c9802a 0x33615b8041115e 0x3fe41089dd0229 0x20844ee80c90199))) (q (q (w 0x11c461802f0136 0x1b5a017c041002a 0x93435f8e49161a 0x2c34133404795fe) (w 0x11c12382a710ca 0x26e67a802e808f 0x39244bb8f0103fd 0x1aa407f40c9849a)) (q (w 0x35454b88bf019b 0xda401780470b9e 0x35602080150136 0x26c5c58db90b55) (w 0x165470383e311de 0x32406a83f70492 0xda40208015005e 0x173c07f88be8207))))))) (q (q (q (q (q (q (w 0x196437286a90136 0x11c06480d50b2a 0xbc1b48041002a 0x32401281028193) (w 0x173c0668c608193 0x26c064809d117e 0x10400a802f008e 0x33436b40d586d2)) (q (w 0x22fc06a89770c36 0xbc02385cf013a 0x26c1b48041002a 0x256c61c40478192) (w 0xbc06480470b2a 0x1a5c0bc89da805f 0x20844ee83291502 0x9341d4854e808f))) (q (q (w 0x26e30a82d71e2e 0x1f84399808900bd 0xff202fc5e30f46 0x26004820d0416) (w 0xda40208a7b0029 0xfe40ae4015805e 0x294c0608780805f 0x1f843998887118e)) (q (w 0x1bc4494041802a 0x1be1688015111e 0xbe0178a4b0a55 0xbc1fb845b141d) (w 0xb4400a893317d6 0x10445f402f801e 0x304001402f805e 0x231446188c714a6)))) (q (q (q (w 0x22bc0378003802a 0x6844cb402f805e 0x23144648577118e 0xca400a882113ba) (w 0xbe44388af005e 0x3cf446080290259 0x231445785d10652 0x277401782b7118e)) (q (w 0xa654280151042 0x27742c18a530259 0xca401480151042 0x262c5414029915e) (w 0x1a4c63c86a9117e 0x23044638a53001a 0x20844ee88c5110e 0xca40148a85002a))) (q (q (w 0x100c493402f915e 0x233457e82550d5a 0x192c26184ff0552 0x265c34b86a90c9a) (w 0x231c5298b53163a 0xda446288c9117a 0x20844ee8329104e 0xbc4578029002a)) (q (w 0x2db43358dea8053 0x23244638a5316aa 0x26544578369118a 0x1fcc41088270fc2) (w 0xa601480150b22 0x39cc45f871b13f1 0x407a402f951e 0x442037c0290003))))) (q (q (q (q (w 0x32643c0818d0026 0x22fc07a8071025e 0x1ccc2f08b8b0113 0x230204ec7e10ed6) (w 0x111c3198631008e 0x10c456889050dee 0x1e8c05b88050876 0x3d2023c8c90bc6)) (q (w 0x894023878f00be 0x21443dd80310a02 0x1f2c461809d117a 0x178c3d180b7100a) (w 0x5c438405f9192 0x25dc2e480f50106 0x1e8c3f087331792 0x17c04e88bd0bc6))) (q (q (w 0x177c03780891192 0x1ccc45780290bc2 0x5446387e10ed6 0x23044cf813a802f) (w 0x4bc3e98269071e 0x943f0876b110e 0x464134405f856e 0xca4542805e80df)) (q (w 0x2b44318890480bf 0x2ecc2ff83ff025a 0x2fec2fb85fd1182 0x1c4097824f04d2) (w 0xca42ef888711a2 0x1f843b580b7100a 0x20844ee85e30f46 0x230c15b88c9118e)))) (q (q (q (w 0x3e402f88bd150a 0x5445780170002 0x267c64f40018052 0x163c01f86e8802f) (w 0x5fc48183cb10e2 0xca41518b5d109a 0x1c4445788c7110e 0x17e00a80010fc2)) (q (w 0x72c04b80a70271 0x20fc247810d08fe 0x2a3c0e481e7117e 0x2dc3e585e10926) (w 0x232446188cd02be 0x22fc06e887080e3 0x1c445e80af006e 0xa42ef88cd1d6a))) (q (q (w 0x1f843b580b70f96 0x231c4268b5d00be 0x44578329002a 0x26644bd8b9280e3) (w 0x22fc03785be8107 0x80c4238b8b10b6 0x23040f487550f5a 0x1f2c2ef8c2f0106)) (q (w 0x5e446388c9016e 0x2f8c3258d1c80df 0x11c28081e90396 0x22f442887bb0062) (w 0xa4461807100de 0x16443f980b70f96 0x2d7415188c900be 0x54463884d0796)))))) (q (q (q (q (q (w 0xc600088af0652 0x22f401b8db910e1 0xda4466802f1d6a 0x231c3f0876b0bbe) (w 0x20c252402f8652 0x11e0bc8c2f1b72 0xfe2c1803f1525 0x12941658eeb108d)) (q (w 0x11c45e803f1182 0x21341e58031005e 0x232446382a316ba 0x178c3d180290bbe) (w 0xca402f80150002 0x13cc5104031915e 0x42c279403f8226 0x163c51081e30a1a))) (q (q (w 0x1aac217875c808f 0x2c9464080690df2 0x6540f481931ab6 0x187442d80471182) (w 0x1ecc05b87cb0a7e 0xca441089dd0bc6 0x9041e9406982f2 0x3d0c20f877f0fde)) (q (w 0xfc07d81e280df 0x1bc460858f1442 0x21c41e58179119a 0x1a401788c2807f) (w 0xf2c438803f0d8a 0x2d7442681c501fa 0x231c02f83290546 0xa42f088af1192)))) (q (q (q (w 0x1f843b580b7100a 0x9410480150002 0x1f02000c031056e 0xda44d281fd06b2) (w 0x26d2014c001002a 0x316452e8bb30c36 0xc6359802f9e72 0x27245f48dd3117d)) (q (w 0x233412c82cd02da 0x209c1b488c51186 0x221c45780011042 0xfe464800d012a) (w 0x148a02fc9131185 0x2c14357836d09fe 0x27b43848045103e 0xe5c1c98301081a))) (q (q (w 0x1d4c29f89c91696 0x964166891316da 0x208c46288c3119a 0x1f843b58995016e) (w 0x208441385e30f66 0x25415b80010546 0x5401f88c7115e 0x3c4f4403f9192)) (q (w 0x37402981991492 0x25ac168803f0002 0x230c00a80950bc6 0x13f44eb4053919a) (w 0xffc31c81f50cd2 0x29c25384a9088e 0x2bc4d7848f097a 0x14c45f853f077a))))) (q (q (q (q (w 0x230c46682a302be 0xb444578001118e 0x208c2f1896b0f66 0x2542c887f3016e) (w 0x98a029c8c9002a 0x2ecc5a086e5090e 0x129a034c1011476 0x2d04372806f890e)) (q (w 0x1c60538a3b1766 0x320433c85711439 0x1c473488470166 0x117c48a4071856e) (w 0x129c51d86e107fa 0xdbc54f4083814e 0x20c7348857049e 0x1b44366885b0bfe))) (q (q (w 0x1c435486b913e2 0x265405b8823100a 0xa8c2f187b30fc2 0xadc461853f118e) (w 0x1cf42ea8ebe80e3 0x20e39a87370e86 0x2f8a044c3051ed5 0xa8c50d86390896)) (q (w 0x25440948090812f 0x192c335806d0eba 0x193c3058505012e 0x1fcc3f089950df6) (w 0x20c10f406d8b22 0x1b404c83990726 0x1c445e8aeb0112 0x1fcc3f089950386)))) (q (q (q (w 0x231c44382a30b22 0xadc461853f0bc2 0x148c0a988c080db 0x178c3df87b31d3e) (w 0x37ac33586cc80e3 0xdac2e786a910ae 0x208c5b286a70d4a 0xa8c2c887f3016e)) (q (w 0x22c0cf4083863a 0xdc445e89f710ae 0x130c29180710262 0x6a443881c50106) (w 0xadc461853f00da 0x178c3d987e1132a 0x25446688c70546 0x401f800d115e))) (q (q (w 0xfe464801500a6 0x230c42381850f59 0x1b642881ec80a7 0x5fc041cb8b10d9) (w 0x14c036806910e2 0x2dc3f087cb0e66 0x445788c30d66 0xfc00a80290bb6)) (q (w 0x9ba034c8c901ea 0x2a1403488d1005e 0xa42ed80010d66 0x12aa017c015007e) (w 0x29c31d84470ece 0x232446380530546 0x1fcc2ed85cf0d66 0x96c2f1859112d6))))))))) (q (q (q (q (q (q (q (q (w 0xa40008369115e 0x14e00a802f007e 0xfc029806d1185 0x39a476b40538002) (w 0x96c103807d014e 0x265410483690046 0xc743138b1502f2 0x192450983cb1da2)) (q (w 0x173c2c887f31bd6 0x1f8438888c70052 0x22bc00a802f00a6 0x2302029c001007e) (w 0x14c45e844f013e 0xbc46382a31082 0xfc01485cf0bb6 0xbe4578001002a))) (q (q (w 0xa601484cb0bb5 0xbc0008015012a 0x1ba029c1d9007f 0x172c3728b410402) (w 0x14c11387a50d52 0x2572034c02f002a 0x211c775822d0676 0x216c03488bd0112)) (q (w 0x231c46680491ce6 0xfc2da88af1192 0x2654017801500a6 0xfe05b87e11046) (w 0xfc01780010051 0x88c0234001802a 0x72c46088711716 0x83c46281e703d2)))) (q (q (q (w 0xa8c0068887119a 0x208441387e1132a 0x21341e58b5d02f2 0x25445780010652) (w 0x85a014c015118e 0x2302017c13f1786 0x22fc02389af03d2 0x83c462403f82f2)) (q (w 0x21c4111803f005e 0x221c01488bd006e 0x178c4b582a3001a 0x177c4108827132a) (w 0x23343f0876b1d6a 0xca442683cb16ba 0x231c04a88af0002 0x11343c74029802a))) (q (q (w 0x1aac6408707085e 0x64c0ca8b25091a 0x23042668d5b03d2 0x14fc07e8871008e) (w 0x82401282b7038a 0x1ecc15188cd0052 0x1f843b585e30f7e 0x2d740bc882113ba)) (q (w 0x22bc194884d0796 0xa600a88c7012a 0x96437d8ded1189 0x216c6b08551049e) (w 0xda42ef802917d2 0x1f843b588cd115e 0x22f2014c015012a 0x230446382f702fa))))) (q (q (q (q (w 0x22f478685ac805f 0x2304423802f1716 0x22bc1b481f10072 0x178c3d1800d110e) (w 0x404a8015118e 0x370201bc8c30052 0x1d4c17f884700fa 0xe61518b6d0196)) (q (w 0x274c33f86890bed 0x93401c88c50c32 0xef44d7857114de 0x18c1118037117e) (w 0x3444388cd115e 0x1f844ca85e312d6 0x231c04a85910fe6 0x230c01480150002))) (q (q (w 0x2e2c19d88bc806f 0xda40f888c1005e 0x231c04a88af0002 0xe64618029002a) (w 0x38401984891465 0x211c03e822901c6 0x2db4065875305fe 0x13b42b5403f8546)) (q (w 0x351c00789830016 0x24b412186ae8093 0x275c40d87ed0c1e 0x22f456b83f50e82) (w 0x15e401f88c50092 0x26bc23f857111ee 0xe445f853f077a 0x18c332803710e2)))) (q (q (q (w 0x3444388cd115e 0x2dc41185e312d6 0x231c04a87e1132a 0x230c01480150002) (w 0x1a1c01087c4806f 0x1cd404888bd0043 0x1f40638847043e 0x2db43a98b4b05fe)) (q (w 0xa8c44388c504b2 0xe615b80250412 0x2c5201fc58f0091 0x1b941e586491e96) (w 0x1fcc15186b91656 0x348c37940498b22 0x32040248ef304ca 0x93479788470166))) (q (q (w 0xfc460825d14de 0xfe15b87e1132a 0x9342e786490375 0x111c53788410c72) (w 0x16443f98d710b1e 0x6fc0dd80e48093 0x286c71586490b9e 0xfc45e80491182)) (q (w 0x18c1b481c30072 0x1dac4ca82a3110e 0xe62c887f30fc2 0x205c539836d02f5) (w 0xbfc03e8021117a 0x23344628b6d0ea6 0x8618e88c70546 0x1c412684c30299)))))) (q (q (q (q (q (w 0xfe18e80631e5e 0x7d41b8849913ed 0x173c26188410a46 0x93435d8a170d4a) (w 0x8401f88bd1e5e 0x6a443881c5063a 0x9415b853f0072 0x18c0ac80370412)) (q (w 0xa8c0068887119a 0x26542f187b3115e 0x446380950fc2 0x864618029002a) (w 0xadc38d81890b45 0x1c1a01bc55106d2 0x1e3c19380450026 0x213458a895105ca))) (q (q (w 0xbfc23f84370a0a 0x18441f87550796 0x27c437d80371146 0x845f4885b0aa2) (w 0x23341b488c30052 0x178c3d988af0546 0x1f844ca80b71046 0x5400088c7012a)) (q (w 0x36e408b88708027 0x863f0876b1ac2 0x48c45f81f1005d 0x1f843b588cd118a) (w 0x39cc5f4802110b6 0x221c04a801306d2 0x22bc00a88c7001a 0x151c10d40298002)))) (q (q (q (w 0xa419288bf0e36 0x39cc5f4885b0042 0x2542f187b30026 0x22bc46388cd110e) (w 0x36006801506d2 0x26940fe83571339 0x22bc00180f48027 0x541b485db0026)) (q (w 0xe3c7484003801a 0x93412786bf1ac2 0x18c2ef82610bee 0x54001804f0c2a) (w 0x445787e10ed6 0x96406b4003801a 0x231c4628a530546 0x20842c887f3104e))) (q (q (w 0xc45780150043 0x541b485db0026 0x177c4da4029801a 0xc01486150506) (w 0x34000801506d2 0xa0c155859e8007 0x18c00a83690bbe 0xa6000800d0c2a)) (q (w 0x10434b8b99117d 0x277400a8a53150a 0x38fc08c83291042 0x8445787e10ed6) (w 0xee2017c8af002a 0x1cfc14f86370592 0xd4c75082811036 0x231c15788c514a6))))) (q (q (q (q (w 0x277441387e10e22 0xca401780379042 0x343628015115e 0x269468681fc805f) (w 0xda42ed802f1592 0xc0068001002a 0x403183690136 0x845424003801a)) (q (w 0xca43e98887002a 0xadc3f0876b115e 0x22bc19480370006 0x4c00a800d0d8a) (w 0x3400a83690bb6 0x18544da80290007 0x6000800d0006 0x2272001c02308d1))) (q (q (w 0x4e5b1800d8002 0xb4200ac98b1359 0x29da010c00d07da 0x96c00940298002) (w 0x9dc09388be805f 0x1b7c15d8011159e 0x221c2bb88c31182 0xa4431780210926)) (q (w 0x4645780130bba 0x1b244388add1415 0x22bc00880791182 0x221c010802f1eb2) (w 0x32544cc40119186 0x230201bc46700aa 0x22bc44388c30296 0xe9c09d4039805e)))) (q (q (q (w 0x84401b8038807f 0x29fa020c011005e 0x30bc536800915c2 0x4402085d91606) (w 0x8401782110026 0xa847b480be8013 0x171422385710b32 0x5445f8c9304e2)) (q (w 0x4c2ee82910012 0x12a403e86d48023 0x2ac393843f0b32 0x440108009136a) (w 0x221c0f288c08023 0x5411a81b6802b 0x44004802f0422 0x84423380188083))) (q (q (w 0x10403b4019805e 0x2600480110032 0xec4718cab07f9 0x4dc306810b1e76) (w 0x8241088f790016 0xe9c6c788d1004a 0x312411f401184de 0xfc2ce8e9300d6)) (q (w 0x234413780210026 0x8401780111b1e 0x260048dcb0012 0x3040fb807d094d) (w 0x178c420870f088e 0x221c463851d14a6 0x2a008c0130012 0x176c108800f06b6))))))) (q (q (q (q (q (q (w 0x231c2bb81a48033 0xee0098001115e 0xc0c12240198032 0x35544fb82e51d86) (w 0x2400c802e8083 0x5a00cc8870022 0x177c01c8c2f01b6 0x840048019005e)) (q (w 0x2c2768a208033 0x5e40bf800f10e2 0x400c81a50076 0x231c457802f0422) (w 0x2aa00cc0130012 0x13b431340399b4a 0x844007800b067a 0x6600c88868077))) (q (q (w 0x2e2c01e80170029 0x6400480210022 0x6e401180a88023 0x1acc48585db0d42) (w 0x1e9416c867c802b 0x64008803b002a 0x46010802f0012 0x21c39e825305d5)) (q (w 0xc8c1e980410efa 0x3045828b15065a 0x19342e887e1132a 0x231400982a30c6e) (w 0x22bc46386a30386 0x5600888c90012 0x1ac0c881f90381 0x5c5d980731182)))) (q (q (q (w 0x8400a8c2f007e 0x1a8c01282090026 0x22bc6c7826f005e 0x4400485df118e) (w 0x561d3899c8013 0x44010826f0012 0x221c0088dcb005e 0x26014802100f6)) (q (w 0x3dc08c83ff14c9 0x22f4443828d05b6 0x230c42880091b32 0xa400480131192) (w 0x210c0b288bc8023 0x3bac00bc0090026 0x2fcc43840118022 0x2445788871b32))) (q (q (w 0x4c2f1870f0022 0x22bc0cd88868023 0x4c2f1870f0012 0x341f680108033) (w 0x230c42882da8023 0x4c00488bd110e 0xadc45e88c5080e 0x8242e680090022)) (q (w 0x111c53c402f8022 0x1a045bd88c102f2 0x221c4618d990e2a 0x22bc00488bd004a) (w 0xe342e78cbe8077 0x19644aa403d86fa 0xf41278f750532 0xff404788c1099a))))) (q (q (q (q (w 0xe9c01282091e76 0x277456f897d0026 0x3b8c00482b71042 0x840178001113a) (w 0xf600888d104de 0x2c01e81190075 0x1c3c56f896d0026 0xee00888c90bc6)) (q (w 0x82401d81371a89 0x444e83a711a2 0xee008826f0042 0xcc1c6839f068d) (w 0x824003826b0282 0x17f2003c001113a 0x231c2ef82a300ae 0x3b8c00384270076))) (q (q (w 0xbc0128adf12fa 0x2445788d1002e 0x4444e826f074e 0x5400980210002) (w 0x84000889d04de 0x4410485cd0022 0xb403f40078052 0x29ca008c3a7010a)) (q (w 0x12c4408878f035a 0x4445f8d89168a 0x1ccc4b687b3031a 0x178c14984ad0232) (w 0x1c2d987e115be 0x22744618d99118a 0x2400088af117a 0x246cc86d48023)))) (q (q (q (w 0xb4400980111636 0x2b452986908023 0x15ec2588c310a0a 0x1f0c40a87550bba) (w 0x3a3c4f9854b1492 0x4740c6817f0aee 0x8f42c884ad0232 0x22bc003828d0526)) (q (w 0x246cc88c3117a 0x56009801110b6 0x231400a86e3117d 0x22f44618d9910b6) (w 0x4600480130022 0x221c0088cf50031 0x30fc57980748023 0x44003800d0c2a))) (q (q (w 0x277c2f4400d85a2 0x3b5c2e88deb05fe 0x2b44578007118e 0x1fcc2ee88c5080e) (w 0x265456f892b0b22 0x22f404982b70fc2 0x240098007001a 0x6c1684011910e)) (q (w 0x30a2008c0070022 0x4e55a8abb0176 0x3847bd80330185 0x113c17f88c10e26) (w 0x111c00988c71dae 0x24ac5b180930b5e 0x1f8456f899512da 0x22f415b88c5080e)))))) (q (q (q (q (q (w 0x1cc1fb88af0012 0x173413783a7029e 0x444e82090142 0x340b180070022) (w 0xa5c126400985a2 0x221a009c3a1021e 0x173413780130012 0x82444e81630022)) (q (w 0x1c00082d1001a 0x38ec42d40018052 0xe435040079182 0x361d880008013) (w 0x464648dcf1199 0x2009c3370001 0xacc000401587ae 0x664678000802f))) (q (q (w 0x200dc1a70001 0xf7400040218792 0xb600682ac8053 0x2017c3e50001) (w 0xfa4000403385e2 0xee1e380008073 0x201ec3c30001 0xf6c000403f867e)) (q (w 0x1161ec80008083 0x2024c9bb0001 0x6d4000404f9bca 0x156515800080a7) (w 0x202bca4f0001 0x340cb4061951a 0x1ae11c800080d3 0x1c0a036cda90001)))) (q (q (q (w 0x28d4000406f801a 0x1d6006861080e3 0x6aa000c5f50001 0x340e8407f801a) (w 0x3bc5b38696801b 0xde2042c12501da 0x133403240898e1a 0x22fc0b58b111336)) (q (w 0x1d4a032c5e30f66 0x231444e88e50476 0x4bc0a2408b8066 0x22fc466889d0a7e) (w 0x12ac31f8a1e811f 0x1d4c4e4807d07fe 0x233444e88e504b2 0x2b7c4958299118a))) (q (q (w 0x2464648033007a 0xf450f82cf1449 0x1fc0fb40918122 0x1f44a485ec80ff) (w 0x22743a9860104b2 0x2b7c49588c5119a 0x37a04ac8e51192 0x1924008407f80fe)) (q (w 0x227403f82df0c86 0x1c3c443862f118a 0x4605b88050bc6 0x24401985dd012a) (w 0x227405e88c68123 0x2b7c49588c5119a 0x24601980911192 0x216c3468e9500bd))))) (q (q (q (q (w 0x48c1bc88470c42 0x4bc21c82590c02 0x208c44388c5119a 0xcc4108765016e) (w 0x244464889d056e 0x230c109839c80bf 0x9cc775876f0642 0x9344388d0706f2)) (q (w 0x2b043c0812f1cb6 0x9dc46088bf00da 0x36640468dfb1952 0x1774317807f00fa) (w 0x178c387805f0d8a 0x96444388210eca 0x17e019889d118a 0x6f408c812f14c9))) (q (q (w 0x273430283ff03ae 0x211c02f88c716aa 0x231444e843904b2 0xcc56f892b110e) (w 0x7bc461405f9192 0xc7401082990ea6 0x1ecc15b812f06f2 0x96441087650bc6)) (q (w 0xa402388c1118a 0x824137802511a2 0xcc44e8887051e 0x11a02fc05f0123) (w 0xa3c468826f0052 0x287a023c0250412 0x17745038653007a 0x1ab4157403d80be)))) (q (q (q (w 0x21409589ef0642 0x182441c81d7037a 0x22744638b5504b2 0x24ac44388c5119a) (w 0x25e41089dd15be 0x22a01ec033007a 0x1ec50380b50532 0x184c74c87ea8117)) (q (w 0x75c13981bd054a 0x96403189fd049a 0x231444e88c714a6 0x2b7c4958665110e) (w 0xcc01e86c50116 0x1fa01ec05f0bba 0x1fc203fc5e30e1e 0x4ac13f82a50e0e))) (q (q (w 0x37c3ba8753010a 0x9642f5882113ba 0x2732042cadf1256 0x17fc36e408b9292) (w 0x26656f892b0bda 0x21603f85d10109 0x1d4c13e82bf0611 0xffc032409b8eea)) (q (w 0x22f40138dfb0952 0x31404d807d0126 0x9433281b317d2 0x1d941bc832106ee) (w 0x96415b812f1042 0xb2013c89d0066 0x9f415f804b0e9a 0x4bc3ba875303f6)))))))) (q (q (q (q (w 0x295a016c62f056e 0x1f4049809907fe 0xe3c1908027005a 0x1c3c3b2837706f2) (w 0xcc12c85e31042 0xf415b889d025e 0x26a013c8c500be 0xb633281b3018a)) (q (w 0x1f4049808b1179 0xddc1bc8321005a 0xadc44e812f04b2 0x231401988210eca) (w 0x221c01e805f004e 0xcc16f8094804f 0x215c14c8010805b 0x1fc12c85dd005a))) (q (q (w 0x4646280330c5e 0x1b5c1bb81190c51 0x1afc1248ceb071e 0x22fc6128e5a805b) (w 0x20843b28259005a 0x4446286bf0066 0xc0c4644011804e 0x221a016c25110ae)) (q (w 0x6c2008c89d0022 0x1f0404b403d8866 0x9c0198011002a 0x9e12c88568023) (w 0x10a025c58115bd 0xbfc0134043824a 0x23145038ecb0532 0x227400885dd0066)))) (q (q (w 0x21404982b8804f 0x199401986c5110e 0x9c00888c5012e 0x46048889d0066) (w 0x32a4210816101a1 0x1b7c08f89ff10b6 0x1e0445f81f700fa 0x36640bc85e30e1e)) (q (w 0x440bc85dd03ee 0x221c01985e30e1e 0xf441c4027913a 0x2b7c49588c71ea2) (w 0x7dc04388c504b2 0x1ccc0bc86df0526 0x4444380330fc2 0x13c89d004e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698496157),(1,75264487744112172667101298),(3,103371201042080603333910550),(4,9187496482084272357490),(6,1072090532207275337998464704534),(7,14698537099),(8,1035927980457803891),(9,12148170866),(10,1548469),(11,15772000427),(12,98415552807026),(13,14698127515),(14,129207314276466),(15,571996609764393329138481700911),(16,103366039781530),(17,14161666199),(18,1761313),(19,1035927980457484320),(20,1548445),(21,1085490670330953761),(22,1080894150293143593),(23,183),(24,1121523311345606770),(25,46),(26,10604445729),(27,1058472920723611782),(28,159),(29,1466523),(31,12013690994),(32,1548461),(33,11437499269896189763603),(34,12684992669),(35,986375190148440097),(36,136904365744242),(37,26391433527310),(39,120960977617053),(40,1121523862712033394),(41,129207314825355),(42,136903292002418),(43,15168086130),(44,299615948062362642307285827616),(45,1085496717510680690),(46,1396214294466838550),(48,120960977100914),(49,16174653495),(52,3320540048901900681222),(53,1548456),(54,15772434605),(55,4206091864026900660242),(56,124259243548786),(58,1342132619454013450),(59,1058472921126355058),(60,129207314800754),(61,16712081615),(63,32040334496790677473714190),(65,86446719430483401387532314),(68,31435871780642546117820438),(71,1042420474522850584994792611871),(79,136904701599858),(80,10604478497),(82,71032878373021100350234738),(85,16711909490),(88,17044175241230),(91,413),(92,932323194030407702),(103,66196584375353379920281631),(105,986350994248163351),(108,968387733029568626),(111,17594266599438),(116,8892389116448660373618),(117,8671010155020405497970),(130,1121520566727778418),(131,950359589014364275),(132,129208120254578),(153,6774896802114429387439021291331615),(154,1040451924875903126),(157,136904701477048),(158,1040430481513177223),(161,1085494515870302353),(163,1121525510368862322),(164,69823103431138356519755798),(170,72846451641938078321229871),(171,2454451365810391832186183173267483),(173,35364179619045444489150503),(175,544997683828957216),(183,41210936219633878815707976101895807121),(184,18777313059524875155148092229839740942),(185,136901614207129),(190,614091105900292572029304561778),(195,128658364440783),(209,9150670557278186954962),(217,86871082541087),(222,19109822793423367188100046196108943382),(231,1085496718316241053),(233,527426233476203905599208038538),(237,132506923524303),(239,58488486226286213858576681870402248727),(240,1058469622188793970),(251,1288047087694594062),(253,1288046537603203086),(258,10551947481160811274251),(265,436899197472727065),(266,36574175471421784959795225),(272,66193153172863779785138198),(279,8670983142771040370830),(281,8670983142771040370703),(290,222104838832168),(308,75259875432023017860251670),(310,1121528813870399535),(311,123155906756641),(314,8523413684433464639535),(316,1085496718316494962),(317,63473070155292609173970966),(321,9187564043226314096687),(322,69823804979453883109654575),(326,927828387811295254),(327,15100788769),(329,355810211233259546),(346,71032952232041246001872943),(347,704545),(361,522480784801194034),(364,136903963025522),(365,360331405596942367),(397,409845160357371918),(420,1121516168412774514),(456,8892393606853006991505),(469,369),(471,1058472920454586482),(480,8523328116583991533599),(524,113812943519879),(592,13872496541113814548536),(598,436892599731879950),(601,1837530776011939919),(627,120410953375858),(657,1540279456911474710),(660,391843957598208031),(685,1558295504352788506),(686,62565896143685233074757654),(688,391843406298734606),(689,121510397894811),(713,9187577554025263587538),(729,355810211233259542),(737,30790016974870),(748,129208120270962),(751,15705333875),(753,428),(754,47834259308566),(760,27506272508047993652527118),(787,136903291977842),(827,63779392602162),(828,1657386792527724592),(829,1657386792259289136),(848,136904365981810),(851,124258908258418),(857,16712114290),(864,1085488469898657973),(873,1693419987324829752),(879,17594266632214),(896,213308745809960),(898,222652312666118),(899,224851335921670),(900,1842038771873669164),(903,3514655),(921,3547423),(939,34155991687194967395319822),(941,1121525514999611506),(946,3449143),(949,3547447),(955,1017933926738837618),(960,10551929453568162258970),(969,25995004526041467670028294),(977,3514703),(983,3449175),(984,2941271),(985,3514711),(991,3514715),(992,1121528264315601077),(995,6145825153060858341837383464468486),(996,396364600662482975),(999,83566574952471),(1008,432),(1040,420),(1043,3449191),(1045,123705662603297),(1047,136901345615986),(1056,58830449360938),(1064,131955220553809),(1067,26391433527334),(1068,963870386419859479),(1072,1121525514261618830),(1077,1117015867252736089),(1100,517963990832963606),(1107,299615645461810701747874029590),(1115,12322780866295170981919),(1128,123155906789409),(1131,1017933926604423282),(1139,113813212053594),(1145,12618554848791562485782),(1146,4665484109439625069234152926732362),(1155,14430126151),(1159,3449209),(1160,1058473471284658290),(1161,113643491678320666228826199),(1175,7933045807684426907800),(1176,9150666051479267770566),(1179,113652751966364216383438932),(1182,124259646742642),(1183,124259109585010),(1184,11142297321521979711530),(1189,279803768576604364068803043350),(1199,16175161576),(1202,103909955985435),(1218,1697887849535553558),(1219,1292563332980850710),(1225,36574212409954727564607520),(1226,3547439),(1229,9150593984536427307062),(1230,16711614578),(1234,136904365719666),(1240,995358746010640467),(1242,16712007794),(1244,120410818887794),(1250,986400482003206258),(1252,13208413754460270542886),(1255,1117025213437550707),(1259,930967483754975380807849967688),(1260,127007485706375),(1262,3449203),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1280,8671010166567827783815),(1285,136901278662770),(1289,136905036890226),(1291,124256962101362),(1311,2914833287466285522969),(1312,67707963312575267686416417),(1315,29319698112917294823981070),(1316,120410952876146),(1324,1117025214578606280),(1326,136903963148402),(1328,7933045821426375999626),(1335,120958427046002),(1340,8080637785666051260531),(1342,14430126103),(1349,129207314784410),(1360,10551893420373096783894),(1373,9187537018878160076914),(1382,129207784661197),(1400,9187496482084272898162),(1404,12322906976431257542670),(1407,136904701657257),(1411,1040424433863508106),(1413,136905574195431),(1415,16711491698),(1421,15100780697),(1427,12617969311018801094687),(1429,117110606110834),(1435,136905372827879),(1469,12322934001327489499150),(1471,1666466567536140370),(1477,15503909071),(1522,1085496717980950733),(1524,136351656902713),(1533,127008761258150),(1538,118207768879242),(1548,121510733349021),(1555,1058466323184050376),(1557,12618090908207934595091),(1565,1058470171474780360),(1605,986399382491603098),(1609,129207784562827),(1610,127007486197961),(1640,136904701190297),(1641,113812741644303),(1657,205060126621702),(1658,1843419),(1667,1824007878944710662),(1713,127008023109782),(1715,128107534688406),(1718,127008760782983),(1735,123155906691105),(1740,113260301246479),(1743,119853948723275),(1764,1058466873409249419),(1765,1843233),(1767,13577348635934797389872),(1789,129207314800782),(1790,10551947463568558104593),(1791,8634058125027780444298),(1796,8855364996965891448886),(1798,123709756276893),(1800,7600878300365559554063),(1814,14905478146905801613352),(1836,14428987415),(1841,1819518574713471015),(1856,127007485730951),(1866,15100747921),(1868,1751930493697449994),(1884,123705595469969),(1888,8195009592078595304595239553302568),(1889,1823983689688825871),(1919,136901345615989),(1920,16711590041),(1943,132506654679185),(1948,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x46445f8d631179 0x1ccc04986df0f02 0x9cc035403d8fc2 0xc7414c81bd0042) (w 0x17e3f0876b06f2 0x17c0168e2d05c9 0xde41bb8ec30696 0x1f844ca876b0086)) (q (w 0xb4c473813a805b 0xe3c1c98e63119a 0x3b0c4f683210b86 0x7cc0bc808d010e) (w 0x56a021c03304a2 0x148c33b85030862 0x3c40798c2b0b86 0x1574326864b0086))) (q (q (w 0x178c3d9802d05c6 0x23240f981790066 0x9c01e8b8b117e 0x24c45e402d8066) (w 0xf401688c6807b 0x14fc4d8402d8066 0xf0445f85e50d82 0x5414283ff082e)) (q (w 0x3cbc12689d90952 0x20403e8847119a 0x177c019828300c6 0x1ccc041404383e6) (w 0xb401e80430fc2 0x82016c0270066 0x3344083824d0082 0x367c45b40438a5e)))) (q (q (q (w 0x14cc01983ff0266 0x4642f187a3117a 0x1f8439981f702f2 0x358c06f812f117e) (w 0x46409788bf118e 0x221c013802d01be 0x280401b402d913a 0x17e2d988bc806f)) (q (w 0x73a032c9cf0269 0xc6c149887112ca 0x22fc03288c1117a 0xcc02f8119025e) (w 0x36640168887004e 0xb43298b370066 0x2a2c09a405f804e 0x3b04190870080cb))) (q (q (w 0x12ca040c3030602 0xdc433c86970992 0x20402582e900ea 0x1c1c3ed874f0ba6) (w 0x23041028d071d32 0x4ac4ee817900ca 0x26543998119024a 0x37c4108293100a)) (q (w 0x178401980b70fc2 0x232445e88870c5e 0x9c01688cd00be 0x17e2b088be8097) (w 0x221c01e88870096 0x5c126403d8066 0x216c7808cd10086 0xa4c51f811902f2))))) (q (q (q (q (w 0x22f402f803301be 0xf44438027005a 0x2e201ec0331b32 0x1f401b88c1099a) (w 0x2e2c45f812f01be 0xf44438027005a 0xb62d98032804f 0x2c2a013c0271139)) (q (w 0xde266826d16fe 0x12dc2d98e5905b5 0x5600a87c0807b 0x2342013c02f004d) (w 0x10e14780470036 0x102453c80e700d1 0x2dec16d8447009a 0x234446181c3096e))) (q (q (w 0x5e42a982b7004a 0x2c42f187a30b9a 0xadc09782090066 0x12cc2f84047804e) (w 0x1f6c2e986910a06 0x179420487050e0e 0x22640c5818f13ba 0x23040588821099a)) (q (w 0xcc45e8d99008e 0x18bc01382b7025e 0x11e2f0889d1192 0x12e012808f1185) (w 0x2be2021c043004d 0x23cc14788c30b76 0x22f46cc88c71182 0x1e8c44e812f004a)))) (q (q (q (w 0xadc02385e30f66 0x11e0218033004e 0xadc41089dd006d 0x12c75c8006806f) (w 0x1ecc4388037119a 0x2c42f188210302 0xcc0d98d991182 0x11c02182b7025e)) (q (w 0x2c2003c027113a 0xadc44e812f1b32 0x440bc8033004e 0x322a003c02f000e) (w 0x74a01bc01b192a 0xff402784e30046 0x363c00782091832 0x9d2021c26f11a2))) (q (q (w 0x105c740802f0bbe 0xdc233845b0086 0x23446c780070066 0xbc0084037804e) (w 0x9c468801b006e 0x3834013882b006f 0xde01b80270412 0x5e00b80450041)) (q (w 0x173c1268eff0d21 0x10c0b9801e8087 0x3344134831d002e 0x227441089dd0412) (w 0xadc26685e507fe 0x2c4669855a802f 0x9d200fc5e30f7e 0x5e400b85df1d02)))))) (q (q (q (q (q (w 0x4bc2f283ff003e 0x23446c78007113a 0xcc46084cd04de 0xbc01b8027056e) (w 0xbc0258820802f 0x5e01b8027002e 0x24c40028d6d1bfd 0x372c013400584ea)) (q (w 0xffc00f4017802e 0x4409781790bca 0x133400b8007113a 0x9c15b80371182) (w 0x1e01c8887005e 0x15431e85630041 0x1ac1d686e70026 0x1acc4ce8b0f0156))) (q (q (w 0x9e407440118eb6 0x1c0844013800e 0x7e1468032802f 0xad455d861b184d) (w 0x343f0402195fe 0xb201bc11f004f 0x22f444e8887023e 0xb2021c26f10b6)) (q (w 0x372c44e88bd0f9e 0xe401788870086 0x460038010805b 0x2fa446685510941) (w 0x47c006882910c2 0x29444e88c51186 0xbc5c5888710b6 0x10e0168033000e)))) (q (q (q (w 0x1160038b8b0005 0xbc022892f0c4d 0x10c4644045800e 0x229c01189068087) (w 0x2314466811f045e 0x2e2c44380a5113a 0x216c003802f0066 0x23240228be90086)) (q (w 0x9d2021c02d005e 0x30ec20b8bfb027a 0x176450b893f00da 0x116003802f0066) (w 0x64126842301d5 0x11402b8c9300da 0x852022c0070bb2 0x232446288cd04b2))) (q (q (w 0x44023c85b113a 0xbc0198043117e 0x359a008c02d008a 0x29644af81a30046) (w 0x8e022807b0ca6 0x216c46182131181 0x8da021c8bf110e 0x171452c83910b32)) (q (w 0x8c03d80430b9a 0x11400881db0ca6 0x2e2c0164011805a 0x227401b88c48087) (w 0xbc019888710b6 0x10e0218037800e 0xbc4ce8b0f0759 0x12e0088007002a))))) (q (q (q (q (w 0xbc44381491139 0x12c42c886b009b 0x61c016802f0086 0x11a02ac011005a) (w 0x22fc01980550096 0xb403d802f0086 0xbc42c804c808f 0x11c021886b005a)) (q (w 0x271401d89b88087 0x10a023c00707fa 0xdc0168011030e 0x1c03c4011806a) (w 0x4601c8010805b 0x1f842d9800d11a5 0x77a006c033000e 0x9c0194035895a))) (q (q (w 0x4140104027800e 0x1c2ec802f0066 0xebc02980188043 0x1c2ec84e70eee) (w 0x235c01d893e8033 0x38240ab8a46806f 0x266c4558e11113e 0x7c09788a5115a)) (q (w 0x934144891107fe 0x2b3402b804717f6 0x221c019804500da 0x6445f80070bb2) (w 0x2f940aa83fc8033 0x1c2ec80370066 0x6601780210032 0x282c035865b1425)))) (q (q (q (w 0x44003882f161e 0x29240298c04803f 0x86003801109ce 0x3201bc12f110d) (w 0x22fc01b88870032 0xbc016889d0042 0x6601388ea801b 0x2314010c12f004d)) (q (w 0xf4019402d913a 0x4bc29f894a806f 0xcc45e8037117e 0x2334022889d110e) (w 0xde00f88c31192 0x2334462825900b1 0x18bc003889d1186 0x232400f80370066))) (q (q (w 0x114074401f805e 0x366403f4037800e 0x231444e862f0077 0xcc006801f006e) (w 0x8c01088be807b 0xdc44e88c5007a 0x36443801f001a 0x7e44e803b1189)) (q (w 0x8ca006c02f0019 0x9c03f88bf0232 0x2274462802d003e 0xb200fc62f0066) (w 0x1c0f088bf002e 0x1dc00f4017801a 0x221c0068007002e 0x1c0a3400d805e))))))) (q (q (q (q (q (w 0x18458340178022 0x442c78dc902de 0x5c6c780250412 0x1c2ec800d0142) (w 0x230200fc0450026 0x2324126801f02e2 0x15c45e88511b32 0x1764022801300da)) (q (w 0x3415b80070066 0x214447a40139186 0x37ec2618447117a 0x163c027800100b6) (w 0x230c29f8025003a 0x28400b88cd056e 0x1b4a00ec00d000e 0x62c0fd401f930a))) (q (q (w 0x2243f4806f0e66 0x1c243ee85d70bd6 0x2c9a010c393072e 0x1ebc48989d709fe) (w 0x12fc25e8751121e 0x84180875705d2 0x964300801f000e 0x86097853f0066)) (q (w 0x133c2f587b1164d 0x9143ee8ec30bae 0xe4c1cb80070e12 0x4bc0198259003e) (w 0x12043e38940803f 0xeac6e7867b0586 0x234043801f0602 0x14fc09786010042)))) (q (q (q (w 0xac375401f8066 0x7c46040218ca6 0x230c00988c5003a 0x5c46682b70c5e) (w 0x28401480211192 0x4e443889d001a 0x22f44288d9902e1 0x4a00bc8c3056e)) (q (w 0x36006802f1b96 0x9a009c007013d 0x4c462800701a6 0xa42c78a5c8027) (w 0x4e009889c803b 0x189c45f831d0a51 0xff449e85090b26 0x4ec4da838f0c36))) (q (q (w 0xb640208a130916 0x543598f39049a 0x5600680070022 0x1acc0318f390499) (w 0x44003861500a2 0xc1a44015802a 0x2694350803f0012 0x4c00a85db000e)) (q (w 0x18c5054003801a 0x176c00180070092 0x221c44e8015001a 0x2e2c53e828c8007) (w 0x26019800709ce 0x366445e80350519 0x2e2c009c0b70f96 0x2601980091182))))) (q (q (q (q (w 0x4a00ac8cd019e 0x14fc00a88c10292 0x233400488bf025e 0x227400180331186) (w 0x34c4c38aa08013 0x5618e80070066 0x22f40078c0514c1 0xcc4628259002a)) (q (w 0x1ddc00384e70022 0x342ed800700e2 0x9c47c400f8012 0x4bc00c812f0442) (w 0xc004800f117e 0x15243c9400f913a 0x11dc4c9815f1392 0x22fc0be80d91192))) (q (q (w 0x209c08c812f0256 0x4c41080270926 0x233446288c104b2 0x3401980071186) (w 0x227400780030012 0x2bc2001c02f110e 0xa459580310bb6 0x940088007003a)) (q (w 0x26001800d0142 0x271423980a30831 0x290403380730016 0xa42c7800100c2) (w 0x28400d8d8f001a 0x172000c0070006 0x176c46286a704b2 0x24dc22a8cf28017)))) (q (q (q (w 0x17ec4f785ff1082 0x208c019824f04ae 0x215a007c007016e 0xde40378301053a) (w 0x5c00285cf001e 0xffc3b288c71192 0x230426284cf0f92 0x9ec1c983970002)) (q (w 0x20843d78b270986 0xcc00388c30a7e 0x227415b812f001a 0x60018009119a) (w 0x18c0158a6f0285 0x28444e8d8f0002 0x130c00580070006 0x2334461853f164e))) (q (q (w 0x1ebc3b2812f0012 0x227400680331042 0x221c0038003056e 0x2c6c0084001805e) (w 0x21c46fe88c08007 0x178c3878cf5108e 0xc0088e950066 0x1c88870002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u95 Z758 95),Z1751,Z2652⟩,⟨⟨Z308,Z3959,Z308,Z308⟩,(R u18 Z985 18),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z447 65),Z1186,(R u34 Z2128 34),Z3323⟩,⟨Z622,(R u95 Z1372 95),Z2357,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z803 u32 32),Z1790,Z2690⟩,⟨⟨Z332,Z4039,Z332,Z332⟩,Z1037,(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨Z519,Z1239,(R Z2191 u59 59),Z3427⟩,⟨Z651,Z1424,(R u63 Z2385 63),Z3684⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3896,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z890 18),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z351,(R (R Z4069 u32 32) u96 96),Z351,Z351⟩,(R u18 Z1081 18),Z2031,(R u126 Z3010 126)⟩,⟨Z546,(R Z1282 u81 81),Z2230,Z3493⟩,⟨Z670,(R u95 Z1474 95),Z2459,Z3741⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,Z950,Z1886,Z2795⟩,⟨⟨(R Z403 u104 104),Z4124,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1135,Z2096,(R u126 Z3220 126)⟩,⟨Z588,(R u82 Z1328 82),Z2307,Z3572⟩,⟨Z719,(R u126 Z1546 126),Z2594,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,Z777,Z1764,Z2656⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,(R u82 Z1000 82),(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128)⟩,⟨Z455,(R Z1208 u32 32),(R u98 Z2148 98),Z3328⟩,⟨Z630,Z1381,Z2362,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,(R Z1795 u97 97),(R Z2696 u114 114)⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,(R Z1044 u17 17),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2965⟩,⟨Z528,Z1248,Z2211,Z3460⟩,⟨Z656,Z1436,(R u63 Z2394 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3906,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z907 82),Z1854,Z2753⟩,⟨⟨Z362,(R (R Z4075 u32 32) u96 96),Z362,Z362⟩,(R u18 Z1094 18),Z2070,Z3088⟩,⟨Z554,Z1288,Z2235,Z3500⟩,⟨Z680,(R Z1498 u125 125),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨Z276,Z3937,Z276,Z276⟩,Z962,Z1893,Z2871⟩,⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1154 u31 31) u55 55),Z2103,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z597,Z1341,(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨Z723,(R u127 (R u95 Z1595 95) 127),(R (R Z2615 u55 55) u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,Z782,(R Z1769 u33 33),(R Z2671 u50 50)⟩,⟨⟨Z319,Z3975,Z319,Z319⟩,(R u82 Z1010 82),(R Z1955 u104 104),(R (R Z2933 u59 59) u61 61)⟩,⟨Z498,Z1215,(R u98 Z2161 98),Z3339⟩,⟨Z634,Z1397,(R u126 Z2367 126),Z3642⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3880,(R Z165 u2 2),(R Z165 u2 2)⟩,Z816,(R u34 Z1801 34),Z2706⟩,⟨⟨Z343,Z4053,Z343,Z343⟩,Z1057,Z2016,(R (R Z2991 u50 50) u62 62)⟩,⟨Z532,(R Z1260 u17 17),(R (R Z2220 u108 108) u123 123),Z3465⟩,⟨Z660,Z1447,(R u63 Z2401 63),Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3914,(R u65 Z225 65),(R u65 Z225 65)⟩,Z922,Z1867,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z378,Z4105,Z378,Z378⟩,(R u82 Z1113 82),Z2080,(R Z3094 u59 59)⟩,⟨Z559,(R u18 Z1299 18),Z2242,Z3539⟩,⟨Z701,(R (R Z1522 u32 32) u62 62),Z2499,Z3762⟩⟩,⟨⟨⟨Z287,(R (R Z3946 u32 32) u96 96),Z287,Z287⟩,(R Z967 u81 81),(R Z1900 u97 97),Z2878⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1160 95),(R Z2112 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z614 u108 108),Z1355,Z2329,Z3591⟩,⟨Z729,(R (R u95 Z1600 95) u96 96),Z2623,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,Z790,Z1779,Z2680⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,Z1023,Z1971,Z2946⟩,⟨Z512,(R Z1229 u96 96),Z2172,Z3384⟩,⟨Z645,Z1404,(R u126 Z2371 126),Z3670⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,(R Z826 u96 96),(R u34 Z1812 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z347,Z4060,Z347,Z347⟩,(R Z1072 u81 81),Z2020,(R u126 Z2997 126)⟩,⟨Z542,Z1271,Z2226,Z3472⟩,⟨Z666,(R (R Z1469 u31 31) u61 61),Z2448,Z3735⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3924,(R u65 Z233 65),(R u65 Z233 65)⟩,Z935,(R Z1877 u33 33),(R u126 Z2787 126)⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R u82 Z1120 82),(R Z2089 u33 33),(R (R Z3119 u123 123) u128 128)⟩,⟨Z565,(R u82 Z1319 82),(R Z2297 u61 61),Z3547⟩,⟨Z706,Z1534,Z2525,Z3769⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3955,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z973 18),(R u34 Z1906 34),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1169 95),Z2117,Z3317⟩,⟨Z618,(R (R Z1367 u31 31) u59 59),Z2342,Z3596⟩,⟨(R Z749 u31 31),(R u98 Z1736 98),(R Z2643 u119 119),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u95 Z764 95),Z1752,Z2653⟩,⟨⟨Z309,Z3964,Z309,Z309⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2908 u104 104) u119 119)⟩,⟨(R u65 Z449 65),Z1189,(R u34 Z2131 34),Z3324⟩,⟨Z624,(R u95 Z1373 95),(R u126 Z2358 126),Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,Z804,Z1791,Z2691⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,Z1038,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨Z522,Z1242,(R Z2193 u59 59),Z3439⟩,⟨Z652,Z1428,(R u63 Z2388 63),Z3686⟩⟩,⟨⟨⟨Z194,Z3897,Z194,Z194⟩,(R u18 Z891 18),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z352,(R (R Z4070 u32 32) u96 96),Z352,Z352⟩,(R u18 Z1083 18),Z2064,(R Z3015 u114 114)⟩,⟨Z547,(R Z1283 u81 81),Z2231,Z3495⟩,⟨Z671,(R u95 Z1475 95),Z2460,Z3742⟩⟩,⟨⟨⟨Z262,Z3931,Z262,Z262⟩,Z952,Z1887,(R Z2802 u114 114)⟩,⟨⟨(R Z404 u104 104),Z4127,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1141,Z2097,(R u126 Z3223 126)⟩,⟨Z590,(R u82 Z1329 82),Z2309,Z3574⟩,⟨Z720,(R Z1547 u96 96),Z2598,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3831,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z778,Z1765,Z2664⟩,⟨⟨Z316,Z3970,Z316,Z316⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z2912⟩,⟨Z486,Z1211,(R u98 Z2151 98),Z3333⟩,⟨Z631,(R u95 Z1384 95),(R u126 Z2363 126),Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,Z810,(R Z1796 u97 97),(R Z2697 u114 114)⟩,⟨⟨Z340,Z4046,Z340,Z340⟩,(R Z1046 u17 17),(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨Z529,Z1251,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3462⟩,⟨Z657,Z1440,(R u63 Z2396 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3908,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z910 82),Z1855,Z2756⟩,⟨⟨Z363,(R (R Z4076 u32 32) u96 96),Z363,Z363⟩,(R u82 Z1103 82),Z2074,Z3091⟩,⟨Z556,(R u18 Z1290 18),Z2236,Z3505⟩,⟨Z681,Z1500,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z277,Z3938,Z277,Z277⟩,Z963,Z1894,Z2872⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),Z2106,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z608,Z1343,(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z724,(R u127 (R u95 Z1597 95) 127),(R (R Z2616 u55 55) u59 59),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,Z784,(R Z1770 u33 33),(R Z2673 u50 50)⟩,⟨⟨Z320,Z3976,Z320,Z320⟩,(R u82 Z1011 82),Z1958,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z506 u66 66),Z1218,(R u98 Z2163 98),Z3341⟩,⟨Z637,Z1398,Z2368,Z3644⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,Z818,(R u34 Z1802 34),Z2710⟩,⟨⟨Z344,Z4055,Z344,Z344⟩,Z1058,Z2017,(R u126 Z2992 126)⟩,⟨Z536,Z1265,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3467⟩,⟨Z663,Z1452,(R u63 Z2402 63),Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3918,(R u65 Z227 65),(R u65 Z227 65)⟩,Z924,Z1868,(R u126 Z2781 126)⟩,⟨⟨Z380,Z4108,Z380,Z380⟩,(R u82 Z1114 82),Z2083,(R Z3096 u59 59)⟩,⟨Z560,(R u18 Z1303 18),Z2276,Z3540⟩,⟨Z702,(R (R Z1526 u32 32) u62 62),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,Z970,(R Z1901 u97 97),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1161,(R Z2114 u97 97),(R u63 Z3269 63)⟩,⟨(R Z615 u108 108),(R (R Z1363 u31 31) u59 59),Z2330,Z3593⟩,⟨Z735,(R u34 Z1719 34),Z2630,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,Z792,Z1780,Z2681⟩,⟨⟨Z329,Z4034,Z329,Z329⟩,Z1025,(R Z1979 u55 55),Z2947⟩,⟨Z513,(R Z1230 u96 96),Z2174,Z3385⟩,⟨Z646,(R Z1415 u32 32),(R u126 Z2374 126),Z3680⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,(R Z827 u96 96),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z348,Z4063,Z348,Z348⟩,(R Z1074 u81 81),Z2021,(R u126 Z2998 126)⟩,⟨Z543,Z1274,Z2227,Z3488⟩,⟨Z667,(R (R Z1470 u31 31) u61 61),Z2453,Z3737⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3925 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z936,Z1880,(R u126 Z2788 126)⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u82 Z1121 82),Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z571,(R u82 Z1322 82),(R Z2299 u61 61),Z3553⟩,⟨Z715,(R u126 Z1535 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3956,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z974 18),(R u34 Z1910 34),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1172 95),(R u34 Z2119 34),Z3318⟩,⟨Z619,(R u95 Z1368 95),(R Z2354 u62 62),Z3598⟩,⟨(R Z750 u31 31),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z767 95),Z1754,Z2654⟩,⟨⟨Z310,Z3965,Z310,Z310⟩,(R u82 Z998 82),(R u98 Z1936 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z450 65),Z1192,(R u34 Z2134 34),Z3325⟩,⟨Z626,(R u95 Z1378 95),Z2359,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,Z805,Z1792,Z2692⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1039,(R (R Z2006 u104 104) u111 111),(R (R Z2961 u123 123) u125 125)⟩,⟨Z524,Z1245,(R Z2195 u59 59),Z3445⟩,⟨Z653,Z1429,(R u63 Z2390 63),Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3902,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1850 u104 104) u108 108),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z353,(R (R Z4073 u32 32) u96 96),Z353,Z353⟩,(R u18 Z1087 18),Z2065,Z3071⟩,⟨Z548,(R Z1285 u81 81),Z2232,Z3496⟩,⟨Z674,(R u95 Z1484 95),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3935,(R Z272 u2 2),(R Z272 u2 2)⟩,Z953,Z1888,Z2859⟩,⟨⟨(R Z405 u104 104),Z4128,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1151 u31 31) u55 55),Z2100,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z593,(R u82 Z1331 82),Z2311,Z3575⟩,⟨Z721,(R u127 (R u95 Z1592 95) 127),Z2604,Z3789⟩⟩⟩,⟨⟨⟨⟨Z88,Z3832,Z88,Z88⟩,Z779,Z1766,Z2665⟩,⟨⟨Z317,Z3971,Z317,Z317⟩,(R u82 Z1008 82),(R u98 Z1949 98),Z2921⟩,⟨Z489,Z1212,(R u98 Z2152 98),Z3335⟩,⟨Z632,(R Z1391 u123 123),Z2364,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,Z812,Z1799,(R Z2699 u114 114)⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,(R Z1048 u17 17),Z2013,Z2969⟩,⟨Z530,Z1254,(R (R Z2218 u108 108) u111 111),Z3463⟩,⟨Z658,(R Z1441 u96 96),(R u63 Z2398 63),Z3718⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3909,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z2757⟩,⟨⟨Z373,(R (R Z4077 u32 32) u96 96),Z373,Z373⟩,(R u82 Z1107 82),Z2076,(R Z3092 u59 59)⟩,⟨Z557,(R u18 Z1293 18),Z2240,Z3517⟩,⟨Z687,Z1506,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z281,Z3940,Z281,Z281⟩,(R Z964 u81 81),Z1898,Z2875⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1157 95),Z2109,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z612,Z1344,(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨Z725,(R u127 (R u95 Z1598 95) 127),(R (R Z2619 u55 55) u59 59),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,Z786,Z1777,Z2678⟩,⟨⟨Z322,Z3977,Z322,Z322⟩,(R u82 Z1012 82),Z1962,(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z509 u66 66),Z1224,(R Z2166 u108 108),Z3352⟩,⟨Z638,Z1402,(R u126 Z2369 126),Z3651⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,Z821,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z345,Z4056,Z345,Z345⟩,Z1065,Z2018,Z2994⟩,⟨Z539,Z1267,(R (R Z2222 u111 111) u123 123),Z3469⟩,⟨Z664,Z1455,Z2435,Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3919,(R u65 Z231 65),(R u65 Z231 65)⟩,Z926,Z1872,Z2782⟩,⟨⟨Z382,Z4110,Z382,Z382⟩,(R u82 Z1115 82),(R Z2086 u33 33),Z3112⟩,⟨Z562,(R u18 Z1306 18),Z2283,Z3542⟩,⟨Z703,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩⟩,⟨⟨⟨Z293,Z3951,Z293,Z293⟩,(R u18 Z971 18),(R Z1903 u97 97),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1163 95),(R Z2115 u97 97),(R u63 Z3270 63)⟩,⟨(R Z616 u108 108),(R (R Z1364 u31 31) u59 59),Z2331,Z3594⟩,⟨(R Z747 u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2641 u119 119) u123 123),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,Z795,Z1781,Z2682⟩,⟨⟨Z330,(R (R Z4035 u32 32) u96 96),Z330,Z330⟩,Z1027,(R Z1982 u55 55),Z2948⟩,⟨Z517,Z1235,Z2179,Z3397⟩,⟨Z648,(R Z1420 u32 32),(R u126 Z2375 126),Z3682⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3886,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z828 u96 96),(R u34 Z1814 34),Z2733⟩,⟨⟨Z349,(R (R Z4067 u32 32) u96 96),Z349,Z349⟩,Z1076,Z2025,(R u126 Z3003 126)⟩,⟨Z544,Z1277,Z2228,Z3489⟩,⟨Z668,(R (R Z1471 u31 31) u61 61),Z2456,Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3928,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z940 u17 17),Z1881,(R u126 Z2793 126)⟩,⟨⟨(R Z401 u104 104),Z4120,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1129,Z2093,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z574,(R u82 Z1323 82),(R Z2300 u61 61),Z3559⟩,⟨Z716,(R u126 Z1536 126),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,(R u18 Z981 18),(R u34 Z1911 34),Z2898⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3319⟩,⟨Z620,Z1369,(R Z2355 u62 62),Z3601⟩,⟨(R u95 Z753 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2646 u119 119) u123 123),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z772 u111 111),Z1763,Z2655⟩,⟨⟨Z314,(R (R Z3966 u32 32) u96 96),Z314,Z314⟩,(R u82 Z999 82),(R u98 Z1937 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z452 65),(R Z1203 u32 32),(R u34 Z2135 34),Z3327⟩,⟨Z628,(R u95 Z1379 95),(R u126 Z2361 126),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,Z807,(R Z1794 u97 97),Z2693⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,Z1043,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨Z525,Z1247,(R Z2196 u59 59),Z3458⟩,⟨Z654,Z1430,(R u63 Z2392 63),Z3703⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3903 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z906 82),Z1852,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z361,(R (R Z4074 u32 32) u96 96),Z361,Z361⟩,(R u18 Z1089 18),Z2067,Z3087⟩,⟨Z551,(R Z1286 u81 81),Z2233,Z3498⟩,⟨Z675,(R u95 Z1485 95),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3747⟩⟩,⟨⟨⟨Z275,Z3936,Z275,Z275⟩,Z961,Z1892,Z2870⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R (R Z1153 u31 31) u55 55),Z2102,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z594,(R u82 Z1332 82),Z2320,Z3577⟩,⟨Z722,(R u127 (R u95 Z1594 95) 127),Z2610,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,Z781,(R Z1768 u33 33),(R Z2670 u50 50)⟩,⟨⟨Z318,Z3972,Z318,Z318⟩,(R u82 Z1009 82),(R u98 Z1950 98),Z2932⟩,⟨Z497,Z1214,(R u98 Z2160 98),Z3337⟩,⟨Z633,Z1394,(R u126 Z2365 126),Z3641⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,Z814,(R u34 Z1800 34),Z2700⟩,⟨⟨Z342,(R (R Z4050 u32 32) u96 96),Z342,Z342⟩,Z1053,Z2014,(R (R Z2990 u50 50) u62 62)⟩,⟨Z531,(R Z1259 u17 17),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3464⟩,⟨Z659,(R Z1442 u96 96),(R u63 Z2399 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3913,(R u1 Z213 1),(R u1 Z213 1)⟩,Z917,Z1866,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z377,Z4104,Z377,Z377⟩,(R u82 Z1109 82),Z2077,(R Z3093 u59 59)⟩,⟨Z558,(R u18 Z1297 18),Z2241,Z3524⟩,⟨Z695,Z1508,Z2488,Z3761⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,(R Z966 u81 81),(R Z1899 u97 97),Z2876⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1158,(R Z2111 u97 97),(R (R u126 Z3229 126) u128 128)⟩,⟨(R Z613 u108 108),Z1349,(R (R Z2328 u111 111) u125 125),Z3586⟩,⟨Z726,(R u127 (R u95 Z1599 95) 127),(R (R Z2620 u55 55) u59 59),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,Z788,Z1778,Z2679⟩,⟨⟨Z323,(R (R Z4019 u32 32) u96 96),Z323,Z323⟩,Z1021,Z1965,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z510 u66 66),Z1227,Z2170,Z3380⟩,⟨Z643,Z1403,Z2370,Z3661⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,(R Z824 u96 96),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z346,Z4059,Z346,Z346⟩,(R Z1070 u81 81),Z2019,Z2995⟩,⟨Z541,Z1268,Z2224,Z3471⟩,⟨Z665,Z1464,Z2446,Z3733⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3923,(R u65 Z232 65),(R u65 Z232 65)⟩,Z934,(R Z1875 u33 33),Z2783⟩,⟨⟨Z384,Z4112,Z384,Z384⟩,(R u82 Z1119 82),(R Z2088 u33 33),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z564,(R u82 Z1316 82),Z2285,Z3543⟩,⟨Z704,(R u126 Z1533 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z972 18),Z1905,(R Z2882 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1166 95),(R Z2116 u97 97),(R u63 Z3272 63)⟩,⟨(R Z617 u108 108),(R (R Z1366 u31 31) u59 59),Z2333,Z3595⟩,⟨(R Z748 u31 31),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z798 u32 32),Z1789,Z2683⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,Z1032,(R Z1983 u55 55),Z2958⟩,⟨Z518,Z1236,Z2185,Z3399⟩,⟨Z650,Z1423,Z2377,Z3683⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3895,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z829 u96 96),(R u98 Z1828 98),Z2736⟩,⟨⟨Z350,(R (R Z4068 u32 32) u96 96),Z350,Z350⟩,(R u18 Z1077 18),Z2028,(R u126 Z3004 126)⟩,⟨Z545,Z1280,Z2229,Z3491⟩,⟨Z669,(R (R Z1473 u31 31) u61 61),Z2458,Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z941 u17 17),Z1882,(R u126 Z2794 126)⟩,⟨⟨(R Z402 u104 104),Z4122,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1132,Z2094,(R (R Z3123 u108 108) u128 128)⟩,⟨Z584,(R u82 Z1325 82),(R Z2302 u61 61),Z3560⟩,⟨Z718,(R u126 Z1545 126),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨Z306,Z3958,Z306,Z306⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,(R u34 Z2125 34),Z3321⟩,⟨Z621,Z1370,Z2356,Z3603⟩,⟨(R u95 Z756 95),Z1746,Z2647,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
