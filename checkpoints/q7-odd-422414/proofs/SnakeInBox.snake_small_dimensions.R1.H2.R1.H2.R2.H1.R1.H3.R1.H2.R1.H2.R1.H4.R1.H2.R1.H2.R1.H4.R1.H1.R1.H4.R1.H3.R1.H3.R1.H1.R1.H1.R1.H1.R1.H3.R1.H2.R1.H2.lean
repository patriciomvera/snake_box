import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16980123805) (lf 59930565173291) (lf 3441023)) (node (lf 14832345229) (lf 14027432139) (lf 1099011914909499570) (lf 12483584058)) (node (lf 129205167055019) (lf 16443482325) (lf 909375) (lf 12885729344)) (node (lf 3825639475) (lf 139103053652125) (lf 3162451) (lf 138555109113976))) (node (node (lf 900812294115631238) (lf 614467) (lf 62129722712109) (lf 126453501706256)) (node (lf 811043) (lf 114363102478534) (lf 2040023) (lf 16644333688)) (node (lf 61026184060971) (lf 136904298930391) (lf 3326211) (lf 16912449603)) (node (lf 66524279136309) (lf 15101296848) (lf 3309923) (lf 66524279136309))) (node (node (lf 1187857) (lf 118211393151111) (lf 7584211047) (lf 119856968712216)) (node (lf 56628540153895) (lf 132505178595533) (lf 16712114409) (lf 138550143057966)) (node (lf 62125695688745) (lf 51133398278219) (lf 3440943) (lf 16242098290)) (node (lf 101717107875993) (lf 57731273482279) (lf 3244397) (lf 101717107875993))) (node (node (lf 1761463) (lf 58829174317131) (lf 132507057660081) (lf 113260167282716)) (node (lf 15637749927) (lf 1728595) (lf 114852675792889672658419804) (lf 12482797626)) (node (lf 132504104607917) (lf 68725987057693) (lf 3375425) (lf 138553498501216)) (node (lf 1414197357364863018) (lf 66527500754985) (lf 3375481) (lf 1414197357364863018)))) (node (node (node (lf 10872766598) (lf 4362592315) (lf 109412288176133265261412394) (lf 83572547584016)) (node (lf 6509797401) (lf 14832771277) (lf 66528306159669) (lf 1753123)) (node (lf 3288703019) (lf 14564384967) (lf 8658067569) (lf 133053792796736)) (node (lf 1482901) (lf 9298154428528259072156) (lf 3440987) (lf 1482901))) (node (node (lf 1400971) (lf 1679561) (lf 68727060930637) (lf 136349106503696)) (node (lf 1859747) (lf 1712209) (lf 1990839) (lf 105564793733166)) (node (lf 61026049810471) (lf 136903762043033) (lf 3514795) (lf 126457662455886)) (node (lf 66524279136297) (lf 106993846205060452603936802) (lf 3424615) (lf 66524279136297))) (node (node (lf 114361021636748) (lf 5436416071) (lf 7449960527) (lf 128653061865496)) (node (lf 127005338443943) (lf 132506252353743) (lf 1121530463204868280) (lf 113261912113206)) (node (lf 62126769446957) (lf 12765696389844703002698) (lf 3359031) (lf 126458467762266)) (node (lf 136901614280857) (lf 13208364209366475784230) (lf 3408241) (lf 136901614280857))) (node (node (lf 119309428007049) (lf 120410416455883) (lf 132506990543024) (lf 10469810204)) (node (lf 12416524425) (lf 12470404363979179180050) (lf 16980549869) (lf 123157785346106)) (node (lf 132503030800529) (lf 123709890978005) (lf 3178821) (lf 133056342933606)) (node (lf 12953542837) (lf 136905372803303) (lf 3473785) (lf 12953542837)))) (node (node (node (lf 1122439) (lf 4228341807) (lf 129758144512202) (lf 100065222246416)) (node (lf 4362280977) (lf 14832738445) (lf 139104933028083) (lf 15435874339)) (node (lf 11611234445) (lf 66526963769429) (lf 8658034785) (lf 1753155)) (node (lf 11437260579666835947558) (lf 1843297) (lf 3375457) (lf 11437260579666835947558))) (node (node (lf 112711552868493) (lf 1630279) (lf 132507057873101) (lf 10939990040)) (node (lf 1482915) (lf 62127843434569) (lf 1117025763931635894) (lf 119858445107246)) (node (lf 91277957943849737030778894) (lf 136904298930377) (lf 3178785) (lf 136353267253326)) (node (lf 66524816023593) (lf 133056343859362) (lf 3211625) (lf 66524816023593))) (node (node (lf 1234031381231861779) (lf 13490512009) (lf 7449731119) (lf 138548666662936)) (node (lf 127005875298439) (lf 123709085556881) (lf 8389615675) (lf 12214640694)) (node (lf 132503030849709) (lf 53332555817037) (lf 3522871) (lf 136354072559706)) (node (lf 136901614182553) (lf 127008828350631) (lf 3506545) (lf 136901614182553))) (node (node (lf 1794205) (lf 120410416439435) (lf 64329148555347) (lf 133051376877596)) (node (lf 58827026571307) (lf 1744981) (lf 1056891) (lf 133053390143546)) (node (lf 63225610018867) (lf 139103053766869) (lf 3342661) (lf 133056611369066)) (node (lf 12550840477) (lf 136905372803241) (lf 3375485) (lf 12550840477)))) (node (node (node (lf 1630343) (lf 11806492703664705568816) (lf 129207784521898) (lf 113259361976336)) (node (lf 1297089473536000016) (lf 100949364644900102929465358) (lf 1117027414004367540) (lf 16107462768)) (node (lf 1417357) (lf 123709622509781) (lf 8657838145) (lf 15704342595)) (node (lf 12416639143) (lf 106390194929471084095537232) (lf 3490145) (lf 12416639143))) (node (node (lf 43431850270727) (lf 12027736542807803314182) (lf 1080994218401956012) (lf 105563317338136)) (node (lf 98967590600866) (lf 62127843434513) (lf 13872528070710125199448) (lf 128654538260526)) (node (lf 11745444006) (lf 9150562459341049888920) (lf 3309861) (lf 1753189)) (node (lf 101717107974297) (lf 893029) (lf 3457387) (lf 101717107974297))) (node (node (lf 1761433) (lf 15638143177) (lf 111225898279995991998988336) (lf 100066027552796)) (node (lf 7046897705) (lf 132505178546321) (lf 8255266907) (lf 133053121708086)) (node (lf 106114751783057) (lf 68725718605853) (lf 3473723) (lf 128657893703776)) (node (lf 67623924949035) (lf 66528037642343) (lf 3539315) (lf 67623924949035))) (node (node (lf 1794235) (lf 1053962173263995018) (lf 13651140117478999998514) (lf 11678277678)) (node (lf 58827831861259) (lf 14832804051) (lf 1007727) (lf 113262583201856)) (node (lf 63225878437907) (lf 139103322218701) (lf 3359055) (lf 136355548954736)) (node (lf 12953493661) (lf 1080992019110232232) (lf 3539325) (lf 12953493661))))) (node (node (node (node (lf 1138823) (lf 16980025501) (lf 61030076801067) (lf 3473791)) (node (lf 14832345237) (lf 14832738507) (lf 2007157) (lf 12886237248)) (node (lf 129204361715851) (lf 14832803989) (lf 778303) (lf 126456722931776)) (node (lf 7852171285) (lf 8265136760400524181660) (lf 3293523) (lf 7852171285))) (node (node (lf 900812294652502150) (lf 680003) (lf 68726792478797) (lf 128652524994576)) (node (lf 1368227) (lf 13960339658) (lf 2039991) (lf 16912769148)) (node (lf 61026184060967) (lf 123709622509721) (lf 3350935) (lf 14362984526)) (node (lf 35737953558569) (lf 15101264080) (lf 3342691) (lf 35737953558569))) (node (node (lf 114910844559497) (lf 127007486173319) (lf 7584211023) (lf 123155503644696)) (node (lf 30239724199943) (lf 114912858316945) (lf 16712114393) (lf 102266795671606)) (node (lf 35737416622097) (lf 104576584825608357357961290) (lf 3457327) (lf 16644751480)) (node (lf 136901614297241) (lf 13208364209916567371846) (lf 3342701) (lf 136901614297241))) (node (node (lf 117659959230598) (lf 58829979639883) (lf 132506789224625) (lf 14362574876)) (node (lf 12416589993) (lf 63228026200147) (lf 14020102025499227619436) (lf 113262180548666)) (node (lf 132503030833297) (lf 68725718556701) (lf 3408193) (lf 16643981413)) (node (lf 11585104751532957909034) (lf 66528037642313) (lf 3408249) (lf 11585104751532957909034)))) (node (node (node (lf 1105927) (lf 4362592311) (lf 109412288176132714901618730) (lf 85771570872336)) (node (lf 4362313745) (lf 15906513101) (lf 68727597867093) (lf 1753251)) (node (lf 7315234859) (lf 1777879) (lf 8658067553) (lf 136352327729216)) (node (lf 2007221) (lf 6510338139) (lf 3490139) (lf 2007221))) (node (node (lf 1663115) (lf 1745097) (lf 68727060930605) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 1892567) (lf 11677491246)) (node (lf 91277957943850287122169894) (lf 136904298930389) (lf 3547567) (lf 128656685744206)) (node (lf 66524279136281) (lf 106994141370980030466244642) (lf 3457383) (lf 66524279136281))) (node (node (lf 114361021636744) (lf 14027399367) (lf 7449960495) (lf 131951596797976)) (node (lf 100617059360903) (lf 123709085573265) (lf 8389615731) (lf 14362787894)) (node (lf 62126769446929) (lf 120960977617098) (lf 3408183) (lf 128657491050586)) (node (lf 106115288604825) (lf 15638257891) (lf 3441009) (lf 106115288604825))) (node (node (lf 972878684850651272) (lf 129206509478091) (lf 132506722107568) (lf 126454307012636)) (node (lf 15637881001) (lf 120410953392339) (lf 16980549853) (lf 126456320278586)) (node (lf 132504104607889) (lf 123709890977997) (lf 3195205) (lf 136354877866086)) (node (lf 12953542829) (lf 132506789404873) (lf 3539321) (lf 12953542829)))) (node (node (node (lf 11208302727) (lf 4228309039) (lf 129758144512170) (lf 102264245534736)) (node (lf 6509764625) (lf 8707854109071898132620) (lf 139104664576213) (lf 15436374118)) (node (lf 15906218155) (lf 66526963769417) (lf 8658034753) (lf 14630469699)) (node (lf 1396149973103861810) (lf 6510321753) (lf 3408225) (lf 1396149973103861810))) (node (node (lf 918828892453707914) (lf 56630151028807) (lf 139104127639757) (lf 95667712540696)) (node (lf 1417385) (lf 44535523123217) (lf 2039929) (lf 123156980039726)) (node (lf 96768768688294) (lf 123709622395033) (lf 3326241) (lf 138552290541646)) (node (lf 66524816023577) (lf 133056612294818) (lf 3359083) (lf 66524816023577))) (node (node (lf 116560313417877) (lf 14564335817) (lf 1974385) (lf 10469269532)) (node (lf 8486322021408760414342) (lf 132505178579089) (lf 8255332459) (lf 126456051843126)) (node (lf 106114751783081) (lf 68725987057755) (lf 3359035) (lf 138553095848026)) (node (lf 9150449853405433594024) (lf 15503777959) (lf 3359091) (lf 9150449853405433594024))) (node (node (lf 12550643851) (lf 129206509461643) (lf 64329148424243) (lf 136349911810076)) (node (lf 58827831877675) (lf 6241820755) (lf 1056879) (lf 136351925076026)) (node (lf 63225878454323) (lf 139103053766861) (lf 3211591) (lf 136355146301546)) (node (lf 16980074677) (lf 132506789159081) (lf 3391869) (lf 16980074677)))) (node (node (node (lf 13356032135) (lf 12953526449) (lf 1941613) (lf 14362476560)) (node (lf 319523) (lf 100949364644900102929432590) (lf 1135041812513849524) (lf 16241279011)) (node (lf 1941677) (lf 136903762043093) (lf 3162371) (lf 16107044931)) (node (lf 1499303) (lf 123709890961617) (lf 3514795) (lf 1499303))) (node (node (lf 43433863553039) (lf 118211393167559) (lf 1135037413930401964) (lf 10201096216)) (node (lf 1368103) (lf 62128917192777) (lf 13872528070710125199416) (lf 131953073193006)) (node (lf 1450033) (lf 9150593986187843141784) (lf 3326245) (lf 15436791910)) (node (lf 106115288719529) (lf 958565) (lf 3506539) (lf 106115288719529))) (node (node (lf 14429905049) (lf 14564270217) (lf 111225898279995991730552880) (lf 102265050841116)) (node (lf 11879653543) (lf 132506252353681) (lf 8255266875) (lf 136351656640566)) (node (lf 132504104607919) (lf 68725987057749) (lf 3506491) (lf 131956428636256)) (node (lf 1414164371814629418) (lf 62129454243913) (lf 3277173) (lf 1414164371814629418))) (node (node (lf 14698373259) (lf 1679437) (lf 13651140116928103333938) (lf 12214255651)) (node (lf 102816082665643) (lf 16443416787) (lf 1007711) (lf 14362869824)) (node (lf 92487031301390908245950482) (lf 123709890863261) (lf 3408207) (lf 138554572243056)) (node (lf 16980123829) (lf 1117020816129196200) (lf 3359103) (lf 16980123829))))) (node (node (node (node (lf 1335431) (lf 16979959965) (lf 109412288176133265261609034) (lf 3506559)) (node (lf 1946361873) (lf 15906480331) (lf 68727597867123) (lf 1335363)) (node (lf 6862972516324592599178) (lf 14564384979) (lf 14093889000143992897598) (lf 128655746220096)) (node (lf 1482931) (lf 9298167940976811344028) (lf 3359067) (lf 1482931))) (node (node (lf 5033287691) (lf 811075) (lf 68726792478765) (lf 131951059927056)) (node (lf 1400995) (lf 13960339654) (lf 1990887) (lf 100067235512366)) (node (lf 34637770743847) (lf 136903762043081) (lf 3449251) (lf 119860592590926)) (node (lf 35737953558553) (lf 1859683) (lf 3359079) (lf 35737953558553))) (node (node (lf 96766755176584) (lf 1035945575462789254) (lf 7584210991) (lf 10201374744)) (node (lf 56628540203047) (lf 123709085573321) (lf 16712016089) (lf 105565330604086)) (node (lf 62126769446959) (lf 12765696389844770185298) (lf 3522863) (lf 16913186940)) (node (lf 106115288703129) (lf 13208364209916567371814) (lf 3285391) (lf 106115288703129))) (node (node (lf 1253401) (lf 50033081278475) (lf 132506990739664) (lf 119857237147676)) (node (lf 11879653513) (lf 63228026183699) (lf 14020102025499227619420) (lf 14362820666)) (node (lf 106114751733905) (lf 68725718491165) (lf 3522881) (lf 128658296356966)) (node (lf 1532083) (lf 66528037642281) (lf 3424633) (lf 1532083)))) (node (node (node (lf 4764852231) (lf 4362592303) (lf 130307900137643) (lf 10939924496)) (node (lf 6509797393) (lf 14027432077) (lf 68727597867061) (lf 14631067738)) (node (lf 11879686315) (lf 1761479) (lf 8658067521) (lf 138551351017536)) (node (lf 1499191) (lf 6510338127) (lf 3244381) (lf 1499191))) (node (node (lf 13624500363) (lf 1745101) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 1384611) (lf 62127843434573) (lf 1892535) (lf 113261375242286)) (node (lf 91277957943850287122169870) (lf 123709622493337) (lf 3383707) (lf 131955220676686)) (node (lf 66524816023605) (lf 133606435250403) (lf 3506535) (lf 66524816023605))) (node (node (lf 936845489248239752) (lf 14564270279) (lf 7449927759) (lf 133051108442136)) (node (lf 127005875364007) (lf 132505178595473) (lf 8389615723) (lf 119858981978166)) (node (lf 106114751783085) (lf 1810525) (lf 3424567) (lf 131956025983066)) (node (lf 136902151184553) (lf 15638257831) (lf 3457393) (lf 136902151184553))) (node (node (lf 1286283) (lf 129207314784459) (lf 1085497268139327664) (lf 128653330300956)) (node (lf 1400875) (lf 133605361377491) (lf 16980484317) (lf 128655343566906)) (node (lf 8855234388183685070992) (lf 139103322218715) (lf 3227973) (lf 138553901154406)) (node (lf 12953542813) (lf 132506789404841) (lf 3187075) (lf 12953542813)))) (node (node (node (lf 13355786375) (lf 1581121) (lf 1062978719843958954) (lf 105562780467216)) (node (lf 6510092313) (lf 1695823) (lf 139104933028053) (lf 15704809578)) (node (lf 1450157) (lf 66526963769369) (lf 8657969249) (lf 15033172035)) (node (lf 1396149973103861798) (lf 70925010313297) (lf 3440993) (lf 1396149973103861798))) (node (node (lf 25839664226315) (lf 56630151012359) (lf 139104396091597) (lf 100065759117336)) (node (lf 1482921) (lf 62128917192783) (lf 66528306077785) (lf 11677769774)) (node (lf 11812593834) (lf 136904298930329) (lf 3178789) (lf 14631485530)) (node (lf 66524279021593) (lf 827491) (lf 3391851) (lf 66524279021593))) (node (node (lf 1253511) (lf 15638077641) (lf 111225898279995991999184976) (lf 10940022812)) (node (lf 1384489) (lf 132506252353737) (lf 8255332443) (lf 128655075131446)) (node (lf 97318524493969) (lf 53332555816989) (lf 3391803) (lf 15033213024)) (node (lf 9150418326558640242840) (lf 1044962122311188646) (lf 3391859) (lf 9150418326558640242840))) (node (node (lf 1532043) (lf 981897982156300426) (lf 13651140117479000129618) (lf 138548935098396)) (node (lf 32438747488267) (lf 7852466261) (lf 1056863) (lf 138550948364346)) (node (lf 32439284424723) (lf 139103322218709) (lf 3293511) (lf 138554169589866)) (node (lf 16980074669) (lf 136904835670185) (lf 3416479) (lf 16980074669)))) (node (node (node (lf 110512261177481) (lf 12953518256) (lf 68727060930667) (lf 119856431841296)) (node (lf 352291) (lf 100949364644899552838074382) (lf 2040051) (lf 16241680498)) (node (lf 1433647) (lf 119311441764505) (lf 3187075) (lf 16241279043)) (node (lf 1515577) (lf 123709823844560) (lf 3162467) (lf 1515577))) (node (node (lf 43433863536651) (lf 113812943986823) (lf 1135039063399170220) (lf 113259898847256)) (node (lf 30239724216359) (lf 62128917192721) (lf 13872528070710125068344) (lf 133052584837166)) (node (lf 26941189365777) (lf 1794139) (lf 3359023) (lf 15705227370)) (node (lf 106115288719513) (lf 1892455) (lf 3539307) (lf 106115288719513))) (node (node (lf 1499271) (lf 1663051) (lf 132507057856721) (lf 105563585773596)) (node (lf 12416524455) (lf 8265082710607389065360) (lf 8255135803) (lf 138550679928886)) (node (lf 132503030849681) (lf 53332555767837) (lf 3522875) (lf 133055940280416)) (node (lf 11585104751532957909034) (lf 62129454243881) (lf 3342709) (lf 11585104751532957909034))) (node (node (lf 119859250954378) (lf 6241755211) (lf 134706483716307) (lf 12215148598)) (node (lf 129204361732267) (lf 14832836821) (lf 1007679) (lf 119859653066816)) (node (lf 837769598330101922) (lf 139103322218653) (lf 3457359) (lf 136355683172466)) (node (lf 12953428125) (lf 1117024664621220008) (lf 3383707) (lf 12953428125))))) (node (node (node (node (lf 1335435) (lf 1135009372759752860) (lf 109412288176133265261609002) (lf 3539327)) (node (lf 4362313753) (lf 13758980237) (lf 66528306159701) (lf 13825761358)) (node (lf 8633913990596238000266) (lf 14564384967) (lf 8658067577) (lf 131954281152576)) (node (lf 1515701) (lf 9298167940976811278492) (lf 3391835) (lf 1515701))) (node (node (lf 1155211) (lf 11953940565911115726914) (lf 59930564993069) (lf 133050571571216)) (node (lf 1466531) (lf 13893189830) (lf 1990871) (lf 102266258800686)) (node (lf 25841409253391) (lf 119311441666201) (lf 3482023) (lf 123159127523406)) (node (lf 66524816023607) (lf 63229100089443) (lf 3408231) (lf 66524816023607))) (node (node (lf 114358941221000) (lf 1646665) (lf 7449960551) (lf 126454038577176)) (node (lf 56628003266567) (lf 132505178595529) (lf 136905641238745) (lf 12214362166)) (node (lf 62125695688721) (lf 12765696389844770185290) (lf 3162419) (lf 123159932829786)) (node (lf 136902151184565) (lf 13208364209916567142438) (lf 3375473) (lf 136902151184565))) (node (node (lf 14564139161) (lf 99740291233316286277107722) (lf 132506990739632) (lf 123155772080156)) (node (lf 15637815465) (lf 12470512453668838203458) (lf 14020102025499227553884) (lf 119859250413626)) (node (lf 132504104607913) (lf 105181121517887267174711324) (lf 3547567) (lf 131956831289446)) (node (lf 1532075) (lf 108807456308923179341512744) (lf 3449251) (lf 1532075)))) (node (node (node (lf 4765048839) (lf 4228341815) (lf 129207851638955) (lf 95667175669776)) (node (lf 6510092317) (lf 15906611405) (lf 112434676543674628493180980) (lf 15033720928)) (node (lf 1417387) (lf 1777753) (lf 8658034801) (lf 13825065027)) (node (lf 31339772796967) (lf 6376087631) (lf 3318163) (lf 31339772796967))) (node (node (lf 112709673787531) (lf 14228750536) (lf 139104396091627) (lf 10200834072)) (node (lf 1417379) (lf 53331750412361) (lf 1761463) (lf 14362722350)) (node (lf 91277957943850287122137102) (lf 136903762026649) (lf 3391763) (lf 133054732320846)) (node (lf 66524279119897) (lf 128658297348258) (lf 3539303) (lf 66524279119897))) (node (node (lf 5570453523) (lf 15638012103) (lf 7449927727) (lf 136349643374616)) (node (lf 127005338427527) (lf 132506252353741) (lf 8389615707) (lf 123157516910646)) (node (lf 97318524526737) (lf 53332555817045) (lf 3473719) (lf 133055537627226)) (node (lf 136902151184537) (lf 15504007367) (lf 3482023) (lf 136902151184537))) (node (node (lf 1532061) (lf 129207314800843) (lf 1990771) (lf 131951865233436)) (node (lf 32438747504683) (lf 133055269994707) (lf 139104597410012) (lf 131953878499386)) (node (lf 32439284441139) (lf 123709890977949) (lf 3293509) (lf 131957099724906)) (node (lf 16980123835) (lf 136905372803273) (lf 3219847) (lf 16980123835)))) (node (node (node (lf 1368199) (lf 4362543153) (lf 129758144315562) (lf 9664225296)) (node (lf 6510092305) (lf 100949364644900102929465414) (lf 139104933028021) (lf 16107044899)) (node (lf 15906250925) (lf 66526426767385) (lf 8657969217) (lf 15435874371)) (node (lf 1396149973036711974) (lf 6510321745) (lf 3473761) (lf 1396149973036711974))) (node (node (lf 25839664226311) (lf 12027628456416746422278) (lf 139104396091565) (lf 102264782405656)) (node (lf 1482925) (lf 53331750412305) (lf 66528306077753) (lf 126455514972206)) (node (lf 11812593830) (lf 136903761928345) (lf 3195173) (lf 15034138720)) (node (lf 106115288719541) (lf 860261) (lf 3441003) (lf 106115288719541))) (node (node (lf 1499289) (lf 14027399305) (lf 111225898279995991999184944) (lf 95667980976156)) (node (lf 3825606697) (lf 123709085524113) (lf 8255332411) (lf 131953610063926)) (node (lf 132503030849705) (lf 68725718605909) (lf 3440955) (lf 126458870415456)) (node (lf 1531963) (lf 1908841) (lf 3424627) (lf 1531963))) (node (node (lf 1794187) (lf 1053955576194228362) (lf 13651140117479000129586) (lf 11677319203)) (node (lf 58827831894059) (lf 14564368595) (lf 1056831) (lf 12885450816)) (node (lf 63225878470707) (lf 123709890928797) (lf 3244363) (lf 133057014022256)) (node (lf 16980074653) (lf 1117024664621465768) (lf 3441021) (lf 16980074653)))) (node (node (node (lf 110512261243017) (lf 581699) (lf 62129722712141) (lf 123154966773776)) (node (lf 417827) (lf 114363102478534) (lf 2040039) (lf 16643981347)) (node (lf 26941189349415) (lf 123709622509769) (lf 3293443) (lf 16643981379)) (node (lf 35737953558581) (lf 15101296856) (lf 3260771) (lf 35737953558581))) (node (node (lf 43433863536647) (lf 127008023109831) (lf 7584211051) (lf 14362542104)) (node (lf 56628003282983) (lf 123709085573325) (lf 13872528070709319761976) (lf 136351119769646)) (node (lf 62125695688749) (lf 52233044189267) (lf 3408175) (lf 16107880560)) (node (lf 136902151184567) (lf 57731273482311) (lf 3178861) (lf 136902151184567))) (node (node (lf 1761415) (lf 50033081294923) (lf 132507057856689) (lf 10469531676)) (node (lf 11342766217) (lf 8855378520966094717072) (lf 2072701) (lf 105565599039546)) (node (lf 106114751766673) (lf 68725987057741) (lf 3350935) (lf 136354475212896)) (node (lf 1414197357364863026) (lf 66527500755017) (lf 3252619) (lf 1414197357364863026))) (node (node (lf 1286285) (lf 7315628109) (lf 16309313747) (lf 12482723875)) (node (lf 102816082649227) (lf 16443449557) (lf 909407) (lf 123158187999296)) (node (lf 1482805) (lf 139103053717661) (lf 3490127) (lf 138554706460786)) (node (lf 16980123821) (lf 1925227) (lf 3408255) (lf 16980123821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0e0a3814b0d51 0x1e0c30781450c29 0x110c1c682968f07 0x110c3944785856a) (w 0x8941e147878882 0x2841e24789843e 0x94c117478b8136 0x1e0e3c1845a8f1b)) (q (w 0x1e3e3b384450d6d 0x1e3c220844f0d75 0x1e462fe85a48f1f 0xa8a3c9c5fd0ac1) (w 0x14ac2b247958586 0x1e5e2f385e48acb 0x172e2f285e70b95 0x1e6e25d879988b6))) (q (q (w 0x14f2193c327045d 0x82c352479d8bfa 0xf6425c479f841a 0x14b42fd85048f43) (w 0x1e962fe85e08f47 0x179629285e50979 0x17ea3d3c5fd0b21 0x17f42a947a98bfa)) (q (w 0x1eb629385aa8f57 0x1ea42f047af8792 0x11043d8c5050f53 0x1e4c29e47b38f42) (w 0x1e963d285488f27 0x19223dac26f0695 0xa043c647b7812a 0x171a3ddc2a50f73)))) (q (q (q (w 0x1efe2fd87bd8bfa 0x4aa3e0c1010271 0x1e643d047c3818a 0x1f163ce85c68f33) (w 0x1b0a302c6050a09 0x1d9a3e3c2090416 0x1cd23e4c43f088e 0xa9a3e5c7370716)) (q (w 0xf643c147bb8f76 0x1f3607b812c8f07 0x1f3e10682090d4d 0x1f4630d823f0c41) (w 0x6422a3c5ed0a8d 0x1e4c10c47d3834e 0x8440a287d58256 0x4e00980228faf))) (q (q (w 0x115a3dec7bd0b49 0x10741ec84bf0b96 0x15823ecc4470a0e 0x11923edc1dd0f56) (w 0x71405c47dd885e 0x1f8619a806a8fbf 0xe8a3f1c3330745 0x1a2c00447e58592)) (q (w 0x1fa629685f08fcf 0x15f23f5c59b0b31 0x59c10e457d8b9e 0x1fbe16a83a28fdb) (w 0x15322bfc59b0afd 0x17f42c247f18a4a 0x1b9c26786f48b0b 0x14a6294855a8fe7))))) (q (q (q (q (w 0x162a3fac5f50aa9 0x146437445298a52 0x146437e47f78dbe 0x1a3400447f98e8e) (w 0x1ff635180088ff7 0x223ffc6830011 0x1a0400448018d1e 0x201608a82069007)) (q (w 0x148c2b84807843a 0x8ba404c53b044e 0xde41ba880b858a 0xa7a406c39f0746) (w 0xdac405480f847e 0x180630085049017 0x8bc1bc82bf0741 0x20464068333065a))) (q (q (w 0x204e1bc8375045d 0xc9a3efc1cb0fbd 0x334099431d863a 0x20561c78734864f) (w 0xe3c40bc8110e45 0x206e29385429033 0x4ba40ec38d0e6d 0x65240fc52d0a7a)) (q (w 0xafc1174821833a 0x209603b80089047 0x209e3b0838b0ea5 0xd2a414c5fd0a91) (w 0x20ae1b683a10f72 0x8bc24c828b09dd 0x20be33e8008905b 0x14142a185cf0c05)))) (q (q (q (w 0x1512418c12f0a87 0x69c3a145458a56 0x8ba419c6fb0d96 0x17d42f9437386e6) (w 0x7a40a980b8906b 0x454372868b0d5e 0x1b2440886dc906f 0x19f40f587de9073)) (q (w 0x132c27247df8d86 0x20f634580b89077 0x2e241fc569044d 0x148c29d46a38d46) (w 0x1d43ff45238156 0x1fea420c6df0a77 0x1aa2421c07900ea 0x82c41748458426))) (q (q (w 0x22423c0750ffe 0x1fd42a5484980ea 0x65c426c1df1097 0x15e62fe8578909f) (w 0x1d122c3c5f50b0d 0x214e3a188518a0e 0x215628685070e15 0x1f8242bc5130e85)) (q (w 0xb243bd47e1839e 0x145c38548598e66 0x141c3af485b8a1e 0x14543af485d8a16) (w 0x1444385485f8a1e 0x144c3af48618dfe 0x1b6a430c8610a32 0x204a431c6cf0a22)))))) (q (q (q (q (q (w 0x20c029486587d6 0x8ba041c1890606 0x219e1d0829f0506 0x33409c4869857e) (w 0x1aa422886f890d7 0x1ef63de845a90db 0x1cea437c6790011 0x22438c723089a)) (q (w 0x14443b548738d0e 0x9541fd48758eae 0x1dba43bc46908ce 0x1de243cc4470882) (w 0x217e42f875b0a22 0x21ee129825908d5 0x1d622e6c5270b99 0x1d1a43ec6b30896))) (q (q (w 0x21fe333876106b2 0x16ca440c28b0879 0x220e2f085b38bfa 0x221622a85cb097d) (w 0xa92443c0551049 0x2dc0ea48898486 0x179c2eb488b8166 0xa9c1408278911b)) (q (w 0x17f42e9488f854a 0x74e0c381d28bfb 0x11ac233828b0875 0x11aa449c0eb1123) (w 0x1fa42e9489587f6 0x13d40bb847709ca 0x90415347e989f6 0x22661b087e8912f)))) (q (q (q (w 0x12fa44dc187040d 0x17c004489d8bc2 0x12ac2538768913f 0x1cec25287409143) (w 0xf6444248a39142 0x221627f84f5083a 0x2092452c0890cc5 0x20d42f1482580be)) (q (w 0x210e02f8842914f 0x174c23b81770dce 0xc5425e85e10a5a 0x254443863e8ba7) (w 0xe3c3a348a98d16 0x17b428d48ab8e4e 0x2ac0008535115b 0x22c624384bc915f))) (q (q (w 0x1752459c3150979 0x127c3a145d58bea 0x228c3a2873b090a 0x22de04b86c4916b) (w 0x12ac3a148b98c22 0x128439d48bb8ed6 0x1d0245dc8bb093e 0x1d0245ec49d0942)) (q (w 0x230636588bf8952 0x230425784a70db1 0x147428d80009183 0x147612582448a37) (w 0x169a2f2c5e50bed 0x20d42e448c38fea 0x221c452863e918b 0x1f2c03887370d16))))) (q (q (q (q (w 0x229600c82a4910f 0x1476153851d0545 0x14fa086c10d020d 0x4da463c5550bea) (w 0x4e2464c139021a 0x2324465c0a3014a 0x6940d3864e9193 0xe9c2428898919b)) (q (w 0x1a4c34e86550d02 0x2435086950cfa 0x209244cc7fd1002 0x1e444c88cf800a) (w 0x1284257807100ee 0x226644384a70956 0x234637980f70d7d 0x234e35281a70d51))) (q (q (w 0x2356367838d0d91 0x235e3af838d0e61 0x2366399838d0ec1 0x1c9246dc68f1049) (w 0x1c96455838b071a 0x16432081ab0ba5 0x12bc36684fb09ea 0x1d3c2508751090a)) (q (w 0x1d3c1d384a70716 0x12ac1c5874b0e92 0x155c0ef45d3894e 0x5dc23b85d70a4a) (w 0x223a2ebc50309f6 0x1ba442480750482 0x1d741d384850bae 0x1d64367875f0eae)))) (q (q (q (w 0x209c39285d30d1e 0x12ac25084af1132 0x13922e9c887094e 0xd8427245d7869a) (w 0x223e163822e9093 0x140c27d817703c5 0x22ae06281309133 0x139a295c52b0ab9)) (q (w 0xec41b084110836 0x90412187450cc6 0x90627d84f5054e 0x235c2aec48509c9) (w 0x236433084a106c2 0x1c400482410e46 0xe342e984fb09ea 0x106c271424188de))) (q (q (w 0x1d44208848511bb 0x209c25084ab0762 0x13ec27a82410f96 0x906237838b0ba6) (w 0x209e27d84f51091 0xe2c3e5805f0ff5 0x209c24288d69093 0x1c8c46c86610942)) (q (w 0x904424826f00e2 0x2941c685d30052 0x9062a9852d0be2 0x154e39184a10e61) (w 0x22ca424c1a50c7d 0x90444c48b38356 0x1e4372424181da 0x9bc44b48d78f96))))))) (q (q (q (q (q (q (w 0x1e401486e30012 0x90446b838d0ba6 0xe2c42148df814a 0x90446b88df0dce) (w 0x12bc36642418716 0x225c00448438f96 0x1b2444bc26f0052 0x220246fc0a5095e)) (q (w 0xa8c09b86fb02b6 0x4143f380cb1152 0x44c46b81d70052 0x1b2c25683b10822) (w 0x237c391826f014a 0x904421838d08de 0xa9a065c5d30716 0xa43f382418032))) (q (q (w 0xe342e9872304de 0x129c44b872e9087 0x2941c685d31086 0x129c3a748438196) (w 0x32c42188978f96 0xec420c40cb8716 0x210e397869d04de 0x1abc46bc0c50791)) (q (w 0x6c29681390b4a 0x139c15385f10462 0xd2c03b834d0fce 0x105c1d2847f0836) (w 0x1d14391826f0832 0xef444b8843094e 0x13ec27a88a31182 0xe341c585d309fe)))) (q (q (q (w 0xf3c153447f8196 0x1c8c13784190762 0x32c1c685d30d16 0xec21e7c47f08de) (w 0x1eac2f845a58152 0x5dc41381df0d17 0x1e403886e30cc2 0x235446c8731090a)) (q (w 0x12ac2d2841904de 0x13ec1e784af0942 0x32c1c685d30a06 0x227a1e7c47f08de) (w 0xec4413c41904e6 0x1f2c392868d0956 0x32c23f846f079e 0xa9a065c5d30716))) (q (q (w 0x1a3c186889f04e6 0xa40158418879f 0x210e20d841288ff 0x174c3e583cf0e49) (w 0x3b40f043cf8196 0x1c9c13782a6912f 0x174c02f8019103a 0x32c1e780771002)) (q (w 0x1f2c13787228197 0xf6425f43cf903a 0x235621784128ba7 0x227a46cc01b026d) (w 0xac1e7868f8d1e 0x1a1c137868c91bf 0x237c1c5838d113e 0x6421e7c3cf0056))))) (q (q (q (q (w 0x10bc27746879096 0x237e0d5863e8d1b 0x238625184a10d95 0x169420c80a51049) (w 0x11ea471c4a70956 0x12741d848e582ee 0x12b41d848e7893e 0xa444f48e98952)) (q (w 0x129c2d28419014a 0x1f2e1e787cb0956 0x1c8a1b9c37106e5 0x13fc455481d903a) (w 0x643f348ab8a06 0x238c40e48eb861a 0xf3c03b88eb054e 0x212c0ee43cf8f96))) (q (q (w 0x16e62e785b88f97 0x3dc44c840b0ab2 0x20760c584ee8b9f 0x238e08781150269) (w 0x34a475c0db0269 0x4d409c80db002e 0x2324014813881b7 0x13bc0c5849891db)) (q (w 0x8b414182850933 0x12841e780cb04f2 0x5dc0ef40cb894e 0x24465886e91df) (w 0x173a478c02b00be 0x20922e7c4ff09f6 0x1e447885cf0d02 0x32e12e802b0196)))) (q (q (q (w 0x32c2e7c695113d 0x1022065c02b079e 0x1a4c44f468181ee 0x32c01584ab074e) (w 0x32e01583cf0b9e 0x129c1e7c69d113d 0x19f444f45cf8056 0xac2e780cb0cfb)) (q (w 0x17d42da40cb895e 0x21ca2e7c54b0b6b 0x1dc4678801071a 0xc3406582a70e4a) (w 0x1c9616382a48197 0x4b2065c0cb110d 0x24c30d47c58f8a 0x233e05d83d4910f))) (q (q (w 0x1602478c41b08c9 0x121439945818bda 0xe8c1b4880a91e7 0xb241ce480b873e) (w 0x174e27a85d291eb 0x1c2a47bc41d09cd 0x12bc37d48f98356 0x23f620e845891f7)) (q (w 0xa9a2d4c5e70b51 0xdac11745e7847e 0x24061b583a091ff 0xd2a481c2fd045d) (w 0x100422b490586d6 0xfea200c12b078a 0x241e232846901ce 0x242618c831f045d)))))) (q (q (q (q (q (w 0x8ba485c331045d 0x8b4434490d849a 0x24241d1490f8452 0x244e1b488fe9223) (w 0x15ea425c84b0325 0x10022aac5550bea 0x149c2e385410b56 0x15342a7852d0a4a)) (q (w 0x6ac1ec81950a92 0x31428184ff09ea 0x40c09c4401828e 0x4ac07688268a4b) (w 0x1e0c2e3852d0a7a 0xb2430a8707028e 0x140c27f84f50596 0x129c2d280cb0d06))) (q (q (w 0x31408e84a10e16 0x12bc36284ab0e06 0x209437e45278552 0x14f6341852d871e) (w 0x14f437c85270745 0x1c1a293c30b0196 0xb2c16486150802 0x32c02c8639054a)) (q (w 0x1c2c25786c5061a 0x1c1425587030942 0x14b437c45278a4e 0x36a293c6830a4e) (w 0x12bc341889f0052 0x1bec29386a90956 0x14b616288228a4f 0x2202150c2cb0541)))) (q (q (q (w 0x18c4004453d8236 0x22640bb884a8a83 0x61c10e45498a06 0x59401180468a9b) (w 0x22b42b445ab8092 0x22ba2b4c2270002 0xf12318c16f02ea 0x1a0e1ec80c50f7a)) (q (w 0x1e0e398838f0ea1 0x1ef60f781ed0711 0x1a0e27f84f50d05 0x21ca056c0ad0011) (w 0x8ba412c7fb071e 0xe3c364482785aa 0xe3c320484b8d9a 0xa241cf48998c7a))) (q (q (w 0x8b419c88ad8746 0x205439149158452 0x202640480aa902b 0xe7a48bc1150439) (w 0x13ba48cc3a104a6 0xd64273491b85fe 0x247627d84f5083a 0xe1a00ec01d045d)) (q (w 0x17421c2c385045a 0x9bc14f43878b36 0x247e16883a08ba3 0x1ea628287a90979) (w 0x161c2ff4921890a 0xec21a1c5050686 0x15a21d8c4a70956 0x9da12fc25f04ca))))) (q (q (q (q (w 0x10ea132c34b0056 0x59c2334277851e 0x10fc20e84048ad3 0x9440114923899a) (w 0xfa42354015802a 0xccc196822e84a3 0x242e195890a924b 0x9da413c2cf104d)) (q (w 0x249e2358465022e 0xd1a494c1711011 0x4e2495c4cf06a6 0xe1c2cc48eb91d6) (w 0x2240368656870f 0x24b60b2821c8b33 0x195a497c5ff0a09 0xd4c1aa86c103ee))) (q (q (w 0x17cc2fa85fe9263 0x89a2f9c4e10a0a 0x17c427145718ae2 0x16e02d86328bff) (w 0x17ee2fd87a70731 0x78c3d3c52b0c0d 0x172c22a49338a0a 0x1aec3c783d90f42)) (q (w 0x159c2a845cb8d6e 0x14140c986070aa3 0x24d625386ae8acf 0x11541c3c3870731) (w 0x24e60ce821c926f 0x11ac49dc0eb0439 0xaa41d0493d82ce 0x25062a88196927f)))) (q (q (q (w 0xe723d8c7b10f41 0x14124a1c28f0516 0xf641e147bf8f7e 0x15b62b68226928b) (w 0x251e22a88c509c1 0x227a248c49109dd 0x22431949498cf2 0x241613689049297)) (q (w 0x14122b7c56f044d 0x1b444f45fb8bf6 0x19e633c808f0cae 0x25c354489f8d52) (w 0x162e2cd858a929b 0x1ec22cdc7a70a09 0x1e9e35b86bb0f1e 0x13ba3d8c20f0d4d))) (q (q (w 0xb413a437186e2 0x77a4a7c4130822 0x6cc02d459b8b36 0x13ba02dc6a911a6) (w 0x1b024a8c49306ea 0xbf41d1495389de 0x13ba4abc3a112ab 0xf5c25c49599026)) (q (w 0x4e06f801292b7 0xeca06fc0a9075d 0x29408243af8152 0x41e0528106820b) (w 0x5f2069c0a301a5 0x2a447340a7814e 0x436052810c82fb 0xec21d9c0a911d1)))))))) (q (q (q (q (q (q (q (w 0x143c3d043b18152 0xf9e1db83e68f43 0x8e2247c3bb091d 0x8841334239843e) (w 0x5ee04f817a84cf 0xb9a216c3b90859 0x88c17442e78446 0x8de10f823685d3)) (q (w 0xeaa1d4c0a10751 0x6f43ef40a18142 0x1f7e28888b28757 0x8621c5c38b1255) (w 0x82c3e948b38412 0x36e46580da8fa7 0x1f5a465c377073d 0x83c42747d78a2e))) (q (q (w 0x97e110825e909f 0x21a2473c515126d 0x147c00048698452 0x629080008a3f) (w 0x2aa028c52f00a1 0x14dc05545218a6a 0x2ae29c80aa8a5f 0x1412113c56b044d)) (q (w 0x180c28245358c0e 0x1462fa80508a0b 0x14ba29bc5ed0b39 0x17bc113452f8bde) (w 0x14e62ef856c844f 0x15d22b5c5c50b3d 0x163c2c1456d8b1e 0x147e2c7851e8aeb)))) (q (q (q (w 0x14ca2b7c58f0add 0x157c00045338abe 0x28e05180088003 0x22058c0b10011) (w 0x29400440a98152 0x2be0578008814b 0x222afc6850011 0x1a7400445838d26)) (q (w 0x167634c80088b1f 0x222cfc6550011 0x1a5400445c58d42 0x2630680088bbf) (w 0x2e2002c0050171 0x8941d44007800e 0x28611280a08173 0x28205cc3b50171))) (q (q (w 0x143445940a1876a 0xed622287d68753 0xe8a2f6c231053d 0x2cc44a45ef8642) (w 0x1a922fac43b022e 0x180e10786a9037e 0x181e497883509c5 0x18361ef83e11011)) (q (w 0x116232ac7a30ac1 0x9a415146858f7e 0x1a4e21a890684d3 0x1a56302858b068d) (w 0x1a66131844909b2 0x10ea34ec3190d5d 0x1a86232846b022e 0x247a3ebc11b0871))))) (q (q (q (q (w 0x14437489586f6 0x6ac3d448b3800e 0x1a1620e868491d3 0x292495c2810695) (w 0x104c13986af00be 0x169429e8411129e 0x1e3c4a3841d0d72 0xda435884d50552)) (q (w 0x1aec1a689350d7a 0x24de11783750d82 0x24da4aec83509c9 0x1af424286bb07b2) (w 0x1adc11783750d82 0x8d414d4937926a 0x97a01cc44d0072 0x13541a2834705ca))) (q (q (w 0x12ec1ef8039071e 0x6742bc85850f2e 0x138410e85f10bee 0x1ad44a7841b08c2) (w 0x1afc24284d50cee 0x183c15485a50d7a 0x1ab41c786b705b6 0x252201cc6b10592)) (q (w 0x1a9410786a700ea 0x1ae434c86af095e 0x24d41a682f10072 0x1ab41c783750d82) (w 0x1ac435f89370592 0x1aba01cc22f06d2 0x1e8c3cf825f895e 0xe435484e50be2)))) (q (q (q (w 0xb24356844d071e 0x1ac426a834d126e 0x1af435f848506d2 0x8bc1ba86c1126a) (w 0x255411740398d6e 0x12ac35740398072 0x1aba01cc0390af3 0x73445949378942)) (q (w 0x24dc01c4955838e 0x257e09d89388073 0x180e35387cf0c05 0x1f3e00182450549) (w 0xd124b0c2a304f2 0x11ce27281df08e6 0xe7a4b1c05d10dd 0x44c21e40398072))) (q (q (w 0x259e208841912cb 0x172a4b4c41b08a9 0xe22e5c485083a 0x1ada01cc22f0d3a) (w 0x172c35d496b8956 0x1e8444189228b97 0x1ae2441c485074e 0x12b435249238822)) (q (w 0x132c24287a711d2 0x10ac214880891d3 0x87409d845a8853 0x5b24b6c19d096e) (w 0x12fa4b7c21d022a 0x12e42e385e112da 0x1efc22a496d8bc2 0x25ce3eb84ee92e3)))))) (q (q (q (q (q (w 0x12542774975892a 0x259e137896692ef 0x254a239c35908e5 0xe24a9c483090a) (w 0x20744164979915a 0x16264468588903b 0x1aec35c82631105 0xec435b89070822)) (q (w 0xa0c14486af0956 0xe449a86bd051e 0x172c49148838d7e 0xb3c35784ab0762) (w 0xe8415482810516 0xe449a86bd1106 0x20722e5c30f0d7e 0x1b041bc83a10516))) (q (q (w 0xe411689350b96 0x172e4bc86b10d5a 0x102c202810b0859 0x220e08a88b2903b) (w 0xd0a491c9350d79 0x8e21a1c44904c6 0xa643c28239801a 0x7823c2c2b50886)) (q (w 0x24c405586a70212 0x135433b86b50912 0x4241a084748213 0x16843c282630172) (w 0xf8c113856f0ae6 0x115422c83d907ca 0xd3c1a886ab0d6a 0x223429a852b056a)))) (q (q (q (w 0x171c302857f0c02 0x42626a84430f46 0x254c3d4820100b5 0x110c084841b00b7) (w 0x195c1a684d50d7e 0x16c35f434186aa 0xd5432b834d09aa 0x110c15a85fa80b7)) (q (w 0x12e406c83e6869f 0x1e5c1d384710f52 0x16c42e0881d0c02 0xd0c17182270a72) (w 0x135449785b504c6 0xd061a086ae8687 0x1ae413183a70809 0x16c35b841b085e))) (q (q (w 0xd0435d86af0956 0x1ab4359892f0b6a 0x15e435b405b89aa 0x1ab402d8341889a) (w 0xf5c46984be80b7 0x11a423284ad02d6 0x183c35c842f120e 0xabc15582b70686)) (q (w 0x1e5c3f583990552 0x1aac35a86010c0a 0x13541a786bb0d82 0x248c02d83410d7e) (w 0x1b0435886ad0d66 0xaae26a834680b7 0xabe1bf8381045d 0x195c1a1c2010d51))))) (q (q (q (q (w 0x8740e588b286a3 0x164319437f83f6 0x25aa1f3c3150703 0xf9c3574471889a) (w 0x1acc02d85b18d7e 0x17ee26a860480b7 0x246a2e1c5230b85 0x58c459478585fa)) (q (w 0x1e1424c47eb82d2 0x227e100889e903b 0x121449788351075 0x1382498c4431237) (w 0xd4c4984979883a 0xe4414a805a9263 0x25ee35f8931067a 0x110c22a83d912d5))) (q (q (w 0xec44a7496b856a 0xcf414a86b912fb 0x25fe20d86af0452 0x162c4bf82630555) (w 0x1abc4b585fb12f6 0x1afc22185050b9a 0x126420d81088557 0xd344bd822b08de)) (q (w 0x1afc49886c10556 0x10bc114897c8213 0x1abc1c886c100b6 0xaae242883a80b7) (w 0x1afc497883500b6 0x16e35c86bb052a 0xd1a498c4ab120d 0xcf402d896b84c6)))) (q (q (q (w 0x16e2fd858b0212 0x16a084c3d711e1 0x2241a8405b8682 0x227c3604351812a) (w 0xd4c1aa86570d5e 0x22ca02dc92300b6 0x11922fdc1cb038a 0x119a125c24f0496)) (q (w 0xa5a127c46904aa 0x11aa11cc2990472 0x129c35e489f82d6 0xeb61d6841091e3) (w 0x119423387eb05b9 0xf5c24c822b045a 0x13bc241818b0972 0x5ac1bf47eb8d7e))) (q (q (w 0x23c04686a90c1e 0x22ca1bfc3510c66 0x594459497b83f2 0x25f60ff821d03f6) (w 0x234354897f8c1e 0x16341b34981811e 0x13c17443678a72 0x1042174c47708ea)) (q (w 0x99a136c43104da 0xe9c14d8297004a 0x16041cb82e9077e 0xf7c29c883f0aee) (w 0x1aac35a84850972 0x15fc3008797111a 0x1adc1ad835f0c0a 0x129c35e86bf0af2))))))) (q (q (q (q (q (q (w 0x9602d86af0682 0x121c130837f06cd 0x1adc1d38475080a 0xbac11782470956) (w 0x10d435c826505c2 0x1fac20d842f086e 0x1afc14a86ab0d6a 0x2234357834d0722)) (q (w 0x24bc2da86010f2e 0x1ac401286c10682 0xd0a123c46f00b6 0x9fc10bc459042e) (w 0xf8c4c0865706ce 0x1ad43d484b9033a 0x173430087970d56 0x18ca130c6c10a0a))) (q (q (w 0x2244c086a90bf6 0x15b411c4267811e 0x1aa40a480ab07b2 0x195c1b3820104fa) (w 0x11641f283e304ce 0x254c20d811b08aa 0x1aac35a82610912 0x17342bf834d0cee)) (q (w 0x181415a86c10a0a 0x195c20d82168293 0xbc41ae88b10932 0x91c35d82b50292) (w 0x1e5c1a686bf08de 0xd0428285cd0c02 0x23c402d80250d82 0x5844bd40258d5e)))) (q (q (q (w 0x12bc469821d02ce 0xe4c012405b833a 0x5264ae892e804b 0x85e0a4848511e1) (w 0x1aa211cc3510701 0x1b02123c08f03fe 0x1afc23882170472 0x25e2012c6af004a)) (q (w 0x1e43534217890a 0x129c01286bd09ae 0x9643ee42398d5e 0x1354491426184a6) (w 0x9601282390d62 0x8e611682ef1209 0x1aa13ec8270741 0xc641cf40838106))) (q (q (w 0x1acc357827f84fa 0xc7c3f742e9804a 0x253a1a8c5cb0683 0xfac350435d8b4a) (w 0xdac1a843678452 0x1abc14a803905d2 0x1abc1a080250d66 0x18ca174c0250d66)) (q (w 0xe7c187832311d2 0x110c01286b30d5e 0x1aec36086bd0d7e 0xd3441d434185d2) (w 0x110c49788350682 0x121426582e90d76 0x24d436086bd0d7e 0xa2c116849885d3))))) (q (q (q (q (w 0xd0648c83a10072 0x173435c8969129d 0xaa41ec85050d32 0x1aec35b85a50f1e) (w 0xc7c1a884ab0746 0xdb435884d50d5e 0xd041a6881306f2 0x9435982e9052a)) (q (w 0x1e8a012c6bf0d7a 0x24d401242e989ae 0xd0618f86ae804b 0x872029c05300d5) (w 0xa3c4b2435182d6 0x921bfc4110832 0x10d42774025926e 0xe5e25186a48703))) (q (q (w 0x1042123c24704cd 0xc6c11742678862 0xefe3578325864a 0xcbe19b832f045d) (w 0x1e3219bc1cf0439 0x11921efc2fd0512 0xbbc1a543eb8862 0x1804446847485df)) (q (w 0x126e0c5849a88e3 0xe6115822d0071 0xfaa2b6c8270fb9 0x106c47343eb904e) (w 0x15e62e689688aef 0x160605085370a41 0x259c1bf822d05dd 0x1636218822e85df)))) (q (q (q (w 0x195a2ccc5991291 0xbdc3da45cb80e2 0x44e08981048d33 0xbee18082fb0f69) (w 0x8ba3c6c975045d 0xbba3f5c37312ee 0x23430742ef84de 0x10cc24c483f8cae)) (q (w 0x9cc15148b1845e 0x1a6617e869891a7 0xa8a133c26b04cd 0x89c2b948e784de) (w 0x23c60fd88b291d3 0x1aa415e819d12fd 0x19e43608399097e 0x1e8c24285910bc2))) (q (q (w 0x1aec1ec878f0f4e 0xaa42bb49498d6e 0x1ac413788e70822 0x1e3c1ec894909aa) (w 0x1adc01286ad0d76 0x23c60ff88f08aef 0x16c498822b0705 0x1214360842f0d1a)) (q (w 0x1afc25c84bf0906 0x16c44f883e8707 0x1e5c1c184bd07ae 0x1b04242883b0bee) (w 0x19e4354893d11e2 0x99c35f86b311ce 0x7bc08243838762 0x10444a6810f04e6)))))) (q (q (q (q (q (w 0x1214360842f0826 0x25360468656907f 0x1e5c41f84bd00b6 0xb341cc860f0b2a) (w 0x12ac2bb83830552 0x1acc35e89370d7e 0x16e01286ad0762 0x1a9c33c81ef0d51)) (q (w 0x1afc1f3805a8707 0x1b0202dc6b3126e 0x1aa449e88f10aba 0x25241cc86790552) (w 0x1e8c2f885910956 0xf8406083c487cf 0x1094211892887c3 0x134c24284e108ee))) (q (q (w 0x11dc0bb83828847 0x16a41f084230d82 0x22341f383130622 0x111c3d185f10c02) (w 0x12ac35b83a709a6 0x1aac33b84af0d4a 0x97415343838d6a 0x89c2978427080a)) (q (w 0x8c400782370ae6 0x122425a83c3078a 0xc4c18883e10706 0x24bc2d485b507ce) (w 0x134c22383a70c02 0x1a9435b805b0d72 0x1aac35a84af0956 0x1acc01286ad0cee)))) (q (q (q (w 0x16e35e89370d7e 0x1aba113c5fb12f9 0xa0c481405b80b6 0xf9e13587948707) (w 0xa7a211c28508c9 0xb04447442784d6 0x9843c2822e896b 0xac1534261885e)) (q (w 0x157614285f48a5f 0x1a82053c185014d 0x157448341858846 0x15761f685688847) (w 0x126202dc93500b5 0x1ac22b9c22d086a 0xd8432b835300e2 0x1acc02d86c10aef))) (q (q (w 0x18cc0ff82268b23 0x1abc33c85990d52 0xd0a113c6b30b22 0x1644113860f012e) (w 0x16c35883550cae 0x91c2e5405b8d66 0x16e2c886b300b6 0x1aba113c4850f4d)) (q (w 0x14b41d042479212 0x94356805b0072 0x14b412383a28687 0xdec01286ad0072) (w 0x89a1a1c05b0686 0xc8411f86bf120e 0x1ab402d80390a5a 0x1abc18784cb004a))))) (q (q (q (q (w 0xe241148869051e 0xe429683a30742 0x1b0401286ad00b6 0x14a40f042278686) (w 0x14b448089088687 0x94356805b0072 0x14b41d182270d5e 0x94356805b0072)) (q (w 0x204c45842279246 0x164640983a08a53 0x1ab401c852d044e 0xa92113c05b004a) (w 0xd041134599849a 0xe429683a300b6 0x9602d80250d5a 0x23c202dc36d0741))) (q (q (w 0x10d41df422787e2 0xefe2b488f08683 0x146435482270682 0x145435d85110d7e) (w 0x13221a0c50b0d82 0xefc21b895509d2 0x14643548341044e 0x145435d85110d7e)) (q (w 0x89e359850b0d82 0x1afa1a0c1e90d4d 0x1b0428383bf926e 0xcc440945cb804a) (w 0xe7a2fac3a30742 0x143c1df45fb9026 0x16421dfc0250d76 0x10d4123459184b2)))) (q (q (q (w 0x89c1d1859108ca 0x91e1df85cb004a 0x16ea2c8c69d104d 0x16441cf46798afe) (w 0xefc123882706ea 0x9601282270b96 0x1192113c52b03c1 0x992123c22f051e)) (q (w 0x242a1dfc22f05ee 0x131c2324591857e 0x119a2e5c43509de 0x116a34ec1610236) (w 0x83c1cb4387870e 0x1a860f483978d4e 0x9435088830439 0xe5c0f6894c8d43))) (q (q (w 0x8741cbc1650c1e 0x1a8635986a1004a 0x180e30181eb12a9 0x1a92350c0250d42) (w 0xf643cc46b980ae 0x183c25682bd0d6e 0x22cc10781650d4a 0x13dc0f681f90d4e)) (q (w 0x1e1608a813b0a02 0x1a9c256820f0d49 0x22cc3d081e90d6e 0x183c2fb81650f2e) (w 0x195c1b0808d1076 0x9427b84850f0a 0xaf41c34785822a 0x195c0b283610c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c0f481ed1166 0x1adc35283d9041e 0x1e1435e84a50952 0x4ec012850109ee) (w 0x1acc187821d022a 0x18ca1c3c6bb0d7e 0x1a923c2c08900ce 0x1a9c459820f0376)) (q (w 0x1e560c381ed03fa 0x195a2f2c5e51075 0xe1c01287950f0a 0xe1e35986c10d42) (w 0x1a86246848b0851 0x6a435cc6b90c65 0x12fc15d8429036a 0x1aac35a845b08ae))) (q (q (w 0x35c28084f70cee 0x35e27b83e5097e 0x1a94459820f0681 0x45426484a301ce) (w 0xf8c22d41b5843a 0xaee28084f70576 0x122c15d80d70d41 0x120c0da86bf091a)) (q (w 0x20d43cb84e509ce 0x165c2c985950b9a 0x13dc33b86ab0d6a 0x9410e813b09fa) (w 0x83c04486b881af 0x7a40fc86a70cae 0xaf430781651166 0x45427b80d70732)))) (q (q (q (w 0x22ca06bc025043a 0x4540da818b072e 0x35c2d88025043a 0x1acc36086bb0aee) (w 0x129435e40d7870e 0x12f41ec84850d6e 0x13dc2ca8797097e 0x46402441b5804a)) (q (w 0x18cc0e588b30577 0x23404482a90c1e 0x180c35f81b50732 0x86c0c387950cae) (w 0x15dc0ce802509ee 0x180c2d841b58d76 0x1b0406b8025036a 0x6cc36d40d78d66))) (q (q (w 0xd060468658836b 0x10a21c3c6550751 0x23f21cbc3e307ca 0x1b44174399887e) (w 0x164e26886c28aef 0x8ba2cac4cd11ed 0x22e22cbc37b06ee 0x20ba2d8c15d02b6)) (q (w 0x16c43674603800e 0x12ac36945b1826a 0x1b2a307c6cb089a 0x1eea32ac6d30956) (w 0x1b2433bc24d0456 0xa9436446b58c1e 0x1aee36a84490d73 0x1192301c0050c05))))) (q (q (q (q (w 0xc9436546bd898a 0x1af635d86bd0862 0x254308889f0d89 0x1b2c18e86350126) (w 0x17dc3cb84b907ae 0x13cc187835309c2 0x1b3a18ec48509f2 0x1b7417e831d0742)) (q (w 0x106c218842f045e 0xc7636c86bb0d6a 0x1b6c18e89310d95 0x1b0a18ec6b50d7a) (w 0x104c076810103c2 0x1b4c27c85010796 0xf2e22886a5089a 0x103435ec3cd0265))) (q (q (w 0x8bc1a682f70696 0x106c218845f09c2 0x178c29588350796 0xc3c24284b90bd6) (w 0x1b4c35a84f909e6 0xf5c22886a5089a 0x9841b985728797 0x10344ab85b08bd7)) (q (w 0x8bc17e82f70696 0x1a941e584650862 0x17ac36e86d908a2 0x1aec18e86cd0966) (w 0x1b4c24f86db0d6a 0x1b342e886c9089a 0x1ae218ec6bb063a 0xc7425286d3089a)))) (q (q (q (w 0x1b5c2208654863b 0x1b2a18ec31d0797 0x57409a45b19212 0x17ae0ad88b68ba3) (w 0x13141e680e107f5 0x4dc09a840d08ce 0xb2436782a70bd6 0x1ad418e82cd0c22)) (q (w 0x19521e6c60f0d92 0xf2c1e686a5089e 0xf3622286a48797 0x9e2206c1510269) (w 0xb0419e82a70056 0x1124364843f0dae 0x17ae18e83cb0daa 0xcea307c055105d))) (q (q (w 0x9c4255860f093e 0xb2422386d3054e 0x1ad418e843f0dae 0x112436485eb0d9a) (w 0x4e218ec3cb0daa 0xc7219dc8eb01a6 0x23fa18ec6cb060e 0x120425843cb85fa)) (q (w 0x1d441740df81be 0x104c14282748903 0xb2c1d045eb8832 0x1ad60e5821c8cab) (w 0x243235cc1f90c05 0x1aee15182a50506 0x11c02480e50029 0x1ae60fe86b8802b)))))) (q (q (q (q (q (w 0x18a1e9c3d301a5 0x1842186c019061a 0x7a43014785810a 0x454234479583d6) (w 0x7140e586028f33 0x20fe0bb84768f4f 0x21da434c41b080d 0x4e2441c0b302a2)) (q (w 0x3dc3e2488f8176 0xa0416e47c58732 0x34c0598106913f 0xcec01488c90676) (w 0x22c621284e2820f 0x22de05280a30271 0x199a45cc0f70eb1 0x187a475c61f0116))) (q (q (w 0x22e437448f18122 0x1a1e34381de9173 0x1042463c8c703b9 0x22089c4190226) (w 0x2fc45748f78126 0x51c30940bf818e 0x97420d8416818f 0x23fe462845a91fb)) (q (w 0x8de10f88e9046d 0x4aa341c1470d05 0x5dc0c848e98a8a 0x1e4e3c9812a9203) (w 0x240e2b088290321 0x126a486c5b50b4d 0x46c21e449b89d6 0x231e46381309247)))) (q (q (q (w 0x18a494c05d0fcd 0x229c27149358006 0x24f60628756926f 0x91211ec23d0e49) (w 0xddc2964725858e 0x32c19a839f0746 0x253602a87fa9293 0x19541d189570d75)) (q (w 0x254e06586558596 0x25563a784850ea5 0x16661ef85991025 0x1636234887b0b19) (w 0x32c1cf85910741 0x257620e84e28b23 0x1192122c24d0489 0xa1420c496587de))) (q (q (w 0x22432e42858826 0x25a615c845a92cf 0x1e7e3cf88450d89 0x104a422c93d0d9d) (w 0x24ca491c2851246 0x142c7493d89a2 0x5340024975800e 0x294099497782a6)) (q (w 0x140518007000a 0x72c0e28979800e 0x1c002880292f7 0x84c4bd88b292fb) (w 0x7140e581bd0c06 0x20bc107880292f7 0x1ec610987b092ff 0x1ec41d582110d49))))) (q (q (q (q (w 0x7ac0878135037a 0x2342cf497b92f6 0x86c4bd49818012 0x184c046865a8437) (w 0x13dc49b84ba92f7 0x143ff44fd89fa 0x1ffa07dc0fb01fe 0x13f249bc005000e)) (q (w 0x1c1a27ec41d07b2 0x1c2424284fd10ee 0x45438587030952 0x6740e089370236) (w 0x21020e0c21b030e 0x704362820f00aa 0x238c49b41c18436 0x70c0e8879f09fb))) (q (q (w 0x70610d81870382 0x70e32e808d0c29 0x1aa429d82110dbd 0x2102066c0cd01a2) (w 0x1e7c36280cf041e 0x3360e0821b019a 0x4e410780ff0dbd 0x1543cf86c50ffe)) (q (w 0x33610d80cd00ae 0x13f2068c11b0825 0x3fe10d81c903a2 0x24dc10781b90d89) (w 0x40407e80e30dbe 0x6e610d8139026e 0x6e406e80ff03a5 0x33438280570f3e)))) (q (q (q (w 0x37409940cd8436 0x86c47d40ff81c6 0x4dc07180fa8373 0x7d449b40fb8272) (w 0x74a07dc0fb01ba 0x86c0dc80b50392 0x1e7c066870d01f6 0x6e4362820f0dbe)) (q (w 0x15424040cd8436 0x33410582090d86 0xadc15e872c819b 0xd4c1aa867481f7) (w 0x70603a88008373 0x15c06641c98dd2 0x74e4a58656819b 0x86e31b80890cb5))) (q (q (w 0xade33983150c59 0x1f1c36f820f0d89 0x25f4107860289fb 0x1aa604286588caf) (w 0x1962385c0850cb5 0xa409a81590f0a 0x13f402f857712fe 0x84435280cd0c6a)) (q (w 0x119a2bbc20f095e 0x98c14b4785885e 0x210601480da8f3f 0x1ec4255805f12fe) (w 0x15de25785770d86 0x4d23d8c0dd026d 0x79c09a494b8052 0x82c29d815912ff))))))) (q (q (q (q (q (q (w 0x17c03a84810012 0x211a29dc0610aee 0x2142cf484780be 0x17c03a854100de) (w 0x14ee2bb853b019a 0x20ba4c1c02d0149 0x1d4a4c2c86f0426 0x6e60dc866506c2)) (q (w 0x189a479c8f30e5d 0x26124c3c62b090a 0x14ec02f8075095e 0x84c357453b8aee) (w 0xa3401945778d96 0x15da146c0450096 0x15de03a898500be 0x261602a805f0c7d))) (q (q (w 0x25da4c4c08d0c11 0x1d445b498b83d2 0x26164c28577131b 0xe8a2f5c1010bd5) (w 0x211c365498f861e 0x264410586fa9323 0x40420c4847908e 0x15dc4c588469323)) (q (w 0x224c5c57712fe 0x26142bb8159010a 0x262c037859f108e 0x3fc4bc484780ea) (w 0x25fa07fc1eb03d2 0xe222bbc577108e 0x21fa423c2290456 0x211c48c41b98372)))) (q (q (q (w 0x21fe0e6821c908f 0xd344bfc30f073d 0x262e0678136930b 0xe7a481c9030431) (w 0xb5c1174993866a 0x5c09b499585a2 0x266628484e2932f 0x119a4cdc44508b5)) (q (w 0x38c3d8499d81c6 0x26861ec8456933f 0xd9e115882706cd 0xd121f4c3e908cd) (w 0xcc43f7434589ba 0x269622e84ee9347 0x8ba4d3c49709dd 0x10744b842d985b2))) (q (q (w 0x1eac0f049718a12 0x101a4d4c0f709b6 0x134428249ab81ee 0x17762ee848e935b) (w 0x21743b085110f01 0xe9c3d7850490bb 0x84434a47af89a6 0x18d4257863e8d2b)) (q (w 0xff612a83fc935f 0x26c639b83150c7d 0x54c4d9c1bb0439 0x8ac11682de936b) (w 0x26c64d88742936f 0x5644dcc2570041 0x26ee10e808302a6 0xe7a4dec05709f9))))) (q (q (q (q (w 0x1544de83a31376 0x24943f740cd819a 0x38409b49bb8452 0x59430140e181ce) (w 0xc8c365460382be 0x26fe18c852c937b 0x16c24e0c39f0742 0x112c3e645b186d6)) (q (w 0x270e18f83ca8f9b 0x32c14a85b11095 0x126e180849a8b63 0x1e9a4e2c0611251) (w 0x6c1e947a7837a 0xf4e02b860e8037 0xdc2307c8190195 0x14241cc43718926))) (q (q (w 0x206616389648733 0x1652155c5070555 0x3f420645958a12 0x259626781de81fb) (w 0x25a206bc0cb01ad 0x136c4d549698886 0x24c625089309357 0x1aea10bc4d3042d)) (q (w 0x143c3d946bb85fa 0x16ae00185aa8f67 0x251a490c5071241 0x14541a749478a12) (w 0x10a61dc8428869f 0x1a821cbc3b7072d 0x82449e46a18772 0x26e04d80be927b)))) (q (q (q (w 0x25c205fc3b70c19 0x111c3d7460d887e 0x1a5626e86948f5f 0x11ca3e2c44b0f89) (w 0x143c4b6447389aa 0x181e283860692db 0x85a4b8c44b1355 0x132c49042178a1e)) (q (w 0xd3e1c6834e9243 0x18321c6c50d1279 0x14243e2460d899a 0x87429d86ca8f8b) (w 0x184435c8340927b 0x844352815302b2 0xd060eb84fd041e 0x195c35cc10f0269))) (q (q (w 0xd0410e81870f62 0x75c10886a509fa 0xd0610786cf041e 0x54c32b81f90d51) (w 0x13f40ac8611029a 0x83c10886a503ae 0x332354c20f0c6a 0x84435286a9137a)) (q (w 0x24f40eb8341041e 0x33610781d709fa 0x1f2107c3a70789 0x107c40443418006) (w 0x6ec0db8978883f 0x1aa648583a289fb 0x332404c5a30141 0xa9a47dc20911f6)))))) (q (q (q (q (q (w 0x1aba392c2a30e4a 0xc9c441493d8a76 0x23ea4d5c11b021e 0x43c27e49bd843a) (w 0x23ec0668133137a 0x15e62bc85e889fb 0xe8249fc34d127d 0x66427e49bd8706)) (q (w 0x66647d821d019a 0x13f63b683d90f01 0x8724c4c0891311 0x8440cc88fb127a) (w 0x104401681048333 0x97c066493d8826 0x17445b42118422 0x187c15c872684bf))) (q (q (w 0x2726081825e938f 0xa1620982850879 0x23b221ec3b31392 0xf643be419b8336) (w 0x10f40cd49c98ed2 0x114c10881d703f6 0x1ffa21ec0b7019a 0xecc0cd805d08fe)) (q (w 0x8240eb843d0337 0x22da21ec0cd0422 0x5340a98977000e 0x5340a9883c9397) (w 0x12bc1088199139b 0x75c0cd843d019a 0x66e10880cd0412 0x5344bb80070b05)))) (q (q (q (w 0x1c2e2420982a6 0x9cc28e443d800a 0x1a8427349778006 0x1d042428744939f) (w 0x274e131840a93a3 0x56c4eac4af0e7d 0x3340cc82110336 0x7a44bc40cd91f6)) (q (w 0x12144ba419983d6 0x1400385c50ffa 0x1400380a88337 0x1dec24287768423) (w 0x236646c82a691f7 0xe624ebc3d90975 0x27662ca88c5918a 0x246e28384cb1235))) (q (q (w 0x20a0a4c4cf0291 0x276e10e839f01ca 0xa8a4eec1770325 0x18fc18f89df8706) (w 0x18fa4f0c39b1132 0xdac48849e38956 0x32a4f2c63f0196 0x27841d149e78746)) (q (w 0x19324f0c9e50196 0x172441a82ab094e 0x279627f84f508b6 0x4dc00b80290145) (w 0x4ec0a38633026a 0x128432783d913ca 0x192c304863f0ca2 0xb1416482cb1026))))) (q (q (q (q (w 0x278c32389e10552 0x15024f0c0cb069a 0x18fc4f1c05f00ee 0x15024f0c9e11132) (w 0x1c2a049e580be 0x142ef49e9800a 0x1405249eb800e 0x1c002887293db)) (q (w 0x113c225876493df 0x9406686a693e3 0x7fc250883c93e7 0x136c0f049f583f6) (w 0x33410986c293ef 0x27ee169822e93f3 0x27d44fec16710fd 0x25c42e7819093eb))) (q (q (w 0x5dc10983a7018a 0x25c607681328b9f 0x27fe26b84d30dd9 0x280600380051001) (w 0x260600380051301 0x1e7a480c0cd1201 0x1c004479f8892 0x1c00285829407)) (q (w 0x23a64748534940b 0x281e36d80c50ed5 0x26b2504c2cd08d5 0x166a4d6c0cd0a12) (w 0xf04480459b819a 0x14341c34a0b8976 0x145c2898778870f 0x31440f896c941b)))) (q (q (q (w 0x1b8a40fc44507b2 0xe8a507c0cd0aee 0x1a12508c2a5049a 0x11a2509c5090572) (w 0xd1a50ac42f02d6 0x15ba1a1c4dd0686 0x1b43f3456f86b6 0xd6c2b84a1780aa)) (q (w 0xd7c2b74a1986be 0x15be05b828486bf 0x286e0d481a10a45 0x12de22b84b709c5) (w 0xd341a987b50e69 0x1d044e8883e943b 0x4d241fc74509a2 0x16e42034a1f8206))) (q (q (w 0x133421f86849443 0x288e13882a28d0b 0x26b2512c9250745 0x134421f841d1442) (w 0x288616d8468935b 0x105a113c2270a69 0xe8a513c43104d6 0xddc4ca4a298596)) (q (w 0x28b61d18a2b873e 0xb2431f80950e6d 0x25dc3f388a500aa 0x1cec43884410e7e) (w 0x2772517c6fb094a 0x28ce0668a319052 0x4ec09b89970145 0x28e51985610752)))))))) (q (q (q (q (q (q (q (w 0x1c94208846111b1 0x1c9246cc26f11ce 0x1cdc1c5825d00aa 0x77c2ad858b0fca) (w 0x18fc19788d90e6a 0x99c25880a3034a 0x21c4220873f12ee 0x1344066873b0b4a)) (q (w 0x28e365874102ee 0x99e066854b13b9 0x138c07683a51085 0x175441a81dd107e) (w 0x22ec45a82670fea 0x143426884df019a 0x156e1de874102ee 0x28c2ad849f1065))) (q (q (w 0x1bec365873d145e 0x774201883e8147 0x69c13387f50baa 0x129445188bb02ee) (w 0x33405184470e76 0x1bec26884df0d96 0x33444b80da8147 0xea409d899684cf)) (q (w 0x36c2b081030fce 0x1bec26882670f56 0xa43f342678dca 0x23b406d80170807) (w 0x20ca133c2670ab7 0x99e2528267093a 0x1f9c2a480551091 0x156c23f80ed0b36)))) (q (q (q (w 0x1b94365817701b6 0x1694372850d09a2 0x27722a4c7410df6 0x33445d81a7109a) (w 0xef43a0817709a2 0x1b2c05182670a92 0x100a051c6e50df6 0x198a133c135132e)) (q (w 0x22c201c63f142e 0x7f441e45498122 0x7f40e5883c8ab7 0x2732392c1f9043a) (w 0x156a392c72503f2 0x129439d455b83f2 0x1f9c29288ec9087 0x54c252805501a6))) (q (q (w 0x156c33140d38146 0x34c424c63f010a 0x28c0a981590c36 0x213c014888e81a7) (w 0x213626880550fce 0x5dc42688490c35 0x54c0ac80d30e82 0x34e05186e50d96)) (q (w 0x212610e87b10ab5 0x137c42488e3040d 0x28e05180d30a9a 0x152430d815d04cd) (w 0x80c102883c81a7 0xae440b87369093 0x24941cf42bd857a 0x21361ec88a2902f))))) (q (q (q (q (w 0x136c39e8433102d 0x22d61458924912f 0xe7a424c1551091 0x186a46cc27d0656) (w 0x1bec13385491092 0x23ba424c0a30e8a 0x2652471c0cd09ae 0x239e1cf83a1065a)) (q (w 0x1524047861b0e6e 0x23be42486630df6 0x198c47780870c7d 0x1cda477c6fb1092) (w 0x24d403e4997811e 0xdb416b87e3126b 0x23bc05187451026 0x21244cb866291df))) (q (q (w 0x22c30d49978df6 0x2124331899711de 0x152430d48498df6 0x7ec41e48ef82ba) (w 0x28c3a28153029a 0x267c10e49979092 0x7fc3d8883c939b 0x28c3a2854d043a)) (q (w 0x1d02051c9971092 0x7fc41e484989ae 0x7341fa84c8932f 0x7ec0ff84eb107a) (w 0x22ea1fac8130662 0x2542014a17889e 0x1dc0894403811e 0x3140ca411384de)))) (q (q (q (w 0x5dc4514a2f819a 0x28d60ba859a9467 0x3d4077803f115d 0x4ac09781a3033e) (w 0x33429a8545070e 0x134428680c5146a 0xe1c0c7812a915f 0x143426885350a8a)) (q (w 0x1cda0c7c38d019a 0x17921c3c6fb0806 0xe8c1d0830f069a 0x14343a1883313a2) (w 0x1d0416487450df6 0x1cec39184a5093e 0x111422784510e7e 0x20a40ca438d8d5e))) (q (q (w 0x3341d484038ac2 0x16341d145e5818a 0x1cfc30d82db12ae 0x163609d81450286) (w 0x210c06689dd0e81 0x17941d485611052 0x1bec41983870b1a 0x1b2c05186af0e8a)) (q (w 0x1e4c1d44a378dca 0xa3c1174793819a 0x21ee234887b1473 0x255c13e8a3b8746) (w 0x186c51fc2db147b 0x1cfc3c9813b0286 0x3dc3a280c5076a 0x26a42b043b58e7a)))))) (q (q (q (q (q (w 0x9f23c9c0cd0752 0xb6c23489571472 0x50c39f861b06ce 0x1cec3c9813b028a) (w 0x20cc51b873d076a 0xe1c1c686af0d96 0x1b9405187450df6 0x147c01b861a876b)) (q (w 0x1c8c09780ab1452 0x22bc2a280f501de 0x1c4429a8a35031e 0x134406686890e72) (w 0x22f201bc0c50a1a 0x14fc3fa81dd02ee 0x63e26880cd0256 0x1f9441383691029))) (q (q (w 0x198a3c9c39f0746 0x28a44a4861b0116 0x15bc02948af866a 0xda4117825702fa) (w 0x1e4c457881506de 0xe7c01b818f01da 0x18fc19a88ad0746 0x6740d1819f034a)) (q (w 0x16343a280c50bca 0xde25986cb1176 0xe8448582910091 0x1cfc30d82db0746) (w 0x67e09d81450286 0x63c0d1c0c51175 0xdc39e80f7033e 0xe1c1c683b50966)))) (q (q (q (w 0x28c35786cb0df6 0x64201bc6e50e8a 0x210a0c7c0cd0f96 0x28c3578387889e) (w 0xed606288a2871b 0x15be0d480bd0321 0x23d4232830f12b5 0xaac271834d0836)) (q (w 0x155c3d587970be2 0xb2426880cd03ba 0x30c05e86308b1b 0x210a05ec0ef01ea) (w 0x1fd40f040c3818a 0x13441c382268bcb 0x33439b850b0196 0xe2c47e84e68f27))) (q (q (w 0x20d4302858b06a6 0x8721c5c50b125e 0x4bc3e5c13b1042 0x1c442cd80bd1043) (w 0x15442a286890e72 0x32c26883870a6a 0x1b2c06687370a16 0x1abc3728745006e)) (q (w 0x15431f48af8146 0x1dc0ca87e70356 0x1344066838a91fb 0x22bc09388fd0e6a) (w 0x1e4c07680f70e7a 0x3341c385350aa2 0x134405186af0d96 0x1cdc28580cb0dca))))) (q (q (q (q (w 0xaaa1c5c7430e8a 0x17c423c82e1143a 0x13442ab87ab111a 0x1d040bb89d10e8a) (w 0x1144391844b0e7a 0x1d0c3a0873711c6 0x24bc3fa88e28f27 0x3341c587410f26)) (q (w 0x134405186af0d96 0x1cdc28580cb0dca 0x1e4e24e838b8e8a 0x33422580f71265) (w 0x252624f873a915f 0x32c2688a170b35 0x5dc25987370a16 0x1b941c587930e82))) (q (q (w 0x1d1405186af0d96 0x35400586308717 0x1ce4388855b0fce 0x97420b47938d12) (w 0x3405083c892b7 0x6a450d86310b46 0x20844d4c0cd032a 0x3bc05e84a50e76)) (q (w 0x16a40f080f701ea 0x166c3fa85450aa2 0x1c4449785350c02 0x134406686890e72) (w 0x1d0c283838708de 0x28c3578745006e 0x64a410c6e50d96 0x4f410e89a9033a)))) (q (q (q (w 0x22ac09580350276 0x155c40d87ad0fe2 0x31406681e10ab2 0x25dc3c9807c9157) (w 0x213c01b86cb0dca 0x186c45580f501de 0x1ce4388881512a6 0xe1c23784d10d12)) (q (w 0xffc37287450e86 0x129439d80c51042 0x28c35786cb006e 0x155c3f888fc8f27) (w 0x208606280cd03c2 0xf82343c0cd0d0d 0x5d431880011012 0x213c00587ad02eb))) (q (q (w 0x23f403b87e70a9e 0x33434487390e22 0x1e4c41080f501de 0xffc252873b018a) (w 0x1d0c1c3846f09a2 0x1b2c05186af0e8a 0x1f2c09543e18dca 0x1fc445180c50f27)) (q (w 0x7842ac85571036 0x3341f0873d01ee 0x11bc37284d10d96 0x28c3578037070e) (w 0x1fd44fb43e18e8a 0x3343c9854b0f97 0x14b4354479381ee 0x1644404c37706f6))))))) (q (q (q (q (q (q (w 0xe8c1bd890a8b23 0x12741f048218742 0x12c61de84b087c3 0x20fc29085370171) (w 0x15442fe817f0ade 0x5842fc85f1107a 0xd3443d82ab02ce 0x16344ab83a101de)) (q (w 0x1cfc39182c90fca 0x1a2439c844508a2 0x141c3a08177019a 0x22bc2cd89d10e8a) (w 0x141c3a0817709a2 0x237c25e45218e8a 0xe7c11c830f124a 0xaac19f834d0e6a))) (q (q (w 0x1e5c44685f108f2 0x1cf447185570f56 0x141c3a0817709a2 0x12f419688de867f) (w 0xe8439f830f104e 0x138c1a6841d073e 0x1eac3cb85f10556 0x33407b81dd0aae)) (q (w 0x11e6283817709a2 0x12c423c833f0a41 0x27443a286cb0e82 0x314427433f8e86) (w 0x1d040bb874509a2 0x1b9435783e10d96 0x5dc2cd44798146 0x12cc23c88ba8963)))) (q (q (q (w 0x1b9435783e1067e 0xde05180370716 0x33429a8551145d 0x198a19fc44f0a32) (w 0x22a439a438b80e2 0x32c419833f09ba 0xcfe36586fb0e6e 0x12743a08177032d)) (q (w 0x32c06685350aa2 0x31422787370a32 0x12743a043e18d96 0xcfc1f0847989ae) (w 0x1b9405186af0df6 0x15440908534867f 0x5dc4808903031e 0x1b9406684a50e82))) (q (q (w 0x32c05186af0d96 0x862090c7370a32 0x33409181290fb6 0x77408f82188247) (w 0x24bc29a87f50aca 0x210c3a081770246 0x1b2c37280cd0242 0x146406580a30d5e)) (q (w 0x228a090c73b0e6e 0x20cc090812389ae 0x48619f86fb0dca 0x482094c4950969) (w 0x20f2090c33f1292 0xcfe0fd81ff0d6a 0x1e120f0c0cd03c1 0x3439f812f0276))))) (q (q (q (q (w 0xf141e483d707b2 0x65450d85a30142 0x78407a80ef02ea 0x1a2439c87110e7a) (w 0x36062844f019a 0x5d606680f713ed 0xf8606280cd032d 0x5d41f081770019)) (q (w 0x1fd42a285510b52 0x113c49785350c02 0x7ec4cb43e1819a 0x1cf4217855d0a43) (w 0x1abc222844b0e7e 0x14de09080370146 0x210a19fc13b067d 0x11da2b7c51107c2))) (q (q (w 0x168405580b90912 0x2e647187408157 0x14dc49787f50ade 0x1b9406683e10e76) (w 0xdc05186af0d96 0x1cdc3a185110196 0x93c1b889fa8a6f 0x1cfc30d842f08d2)) (q (w 0x4f609d813f027a 0x3143a180cd11f9 0x1cfc0b38784849f 0x15be29083d707b2) (w 0xc442b585db091d 0xf1425d84bf0142 0x1eb42f0848f8a22 0x137c127854f1052)))) (q (q (q (w 0x15ae0b780c50e86 0x1cf411a81130e45 0x1b9426e873509b6 0x137412787348b1b) (w 0x1b2c37280a30d5e 0xf1409e8580849f 0x153c40d87ad0256 0x7642b581a9049e)) (q (w 0x334344873902de 0x137439a84f90e6e 0x28c35786cb018a 0x1cf426b87410ade) (w 0x4843a186e509b6 0xcfc09541d9806e 0x14428f424f819a 0xb9c12780f50b1a))) (q (q (w 0xc440c185a10aea 0x123c1d280a11362 0xf141e384bb097e 0x20a440d87ad0bc2) (w 0x1c440c8854f0a96 0x144426f80cd0d12 0x31426e84f90e6e 0x15bc05186af0d96)) (q (w 0x1b9426d873d09ae 0x76401b81210e86 0x25042d740518a6e 0x286c2d180a1078a) (w 0x1a2439c812b027a 0x3143a0873d019a 0x14fc3fa81da827b 0x23f209ec0cd027a)))))) (q (q (q (q (w 0x2841e285af0aa2 0x4f40778a1b0b46 0x3142b781d900a2 0x1b2c06686890e72) (w 0x48401b80a30d5e 0x136c39e84f90e86 0x14dc26b84dd0e6a 0x48c37240518dca)) (q (w 0x2e2028c53700a2 0x33449787f5093a 0x1cfc28a84450d96 0x1abc06586e513ea) (w 0x48401b80510146 0x1b9402884790e6e 0x286217846880a3 0x28205cc5510329))) (q (q (w 0x50c39f861b05b6 0x862090c13b028a 0x33439e81210806 0x204a091c0c50a26) (w 0xe8c1d0804b04b6 0x60e2f2853e827b 0x1cfc30d82db0279 0x1f5409d81450286)) (q (w 0x144c066812301ee 0xe820ecc0c5089e 0x76451941db85b6 0x1443a186fb1066) (w 0x1b2c05186af006e 0x20a40c9424f8dca 0x1cf409082190ac2 0xe82090c513019a)))) (q (q (q (w 0x186c16d846b10ca 0x4ec0a281430e7e 0x7743d585610432 0x334127812101ee) (w 0x20cc0ec873b0a26 0xdc02887430df6 0x1b9436580a30d5e 0x60e06681828243)) (q (w 0x10bc0508951104d 0xfc01e863083b3 0x186c09e82cb0e46 0x1cfc09f81470282) (w 0x4c4095813b03b2 0x1a2439c87110306 0xf60bb8741019a 0xfe36583e11145))) (q (q (w 0x4ae0ec81670a41 0x20a43d587910019 0x263a006c1770f3a 0x178422d85d30552) (w 0x1cfc2b7800d0b8e 0x5dc3a0873d0256 0x148c17a85dc827b 0x17840a085d30976)) (q (w 0x228c2b7800d027a 0x3bc01f812b0e7e 0x1ce439e83b5007a 0x1d040b784df0d12) (w 0x6c6cb02ee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(2,98967590600839),(3,98967590600843),(4,79174099320848),(6,189337630846513270707292753076859263147542489055256623),(9,109962371203209),(10,936858134101762188),(13,109413622153383),(14,954875282531164297),(18,95663820357678),(27,138552827920566),(28,1013427025824710702),(40,123159665131702),(41,65289816507438526236926088),(45,139103322202320),(65,995414277253963912),(77,2089335797133173826439968242941962),(80,1139543212648169648),(81,117660227911855),(82,11476746374),(83,12483739827),(84,15234842758),(85,4505254168279410255556399132841752717999538210),(86,11342528646),(87,11610964102),(88,12147835014),(92,1950092727270432806),(94,2028404386284037923464322595741730),(95,2454431560583041301546289728946210),(97,1094492360886575143),(99,6862837375892594237487),(101,1835103),(102,516155),(104,129207784284330),(105,132505513877569),(107,9298240000218438680622),(109,126456052441258),(111,614092012594657280801826586802),(112,15637799081),(125,1080977166776803345),(126,132506923163821),(127,7121285487298843369642),(130,837765199746654346),(131,8634112156677162000518),(132,132505110683753),(134,1053944579265749130),(137,8670987648569691291822),(144,9150548936445794893946),(145,344403144202106444495159596879029605949487),(148,9335174032310597722319),(149,76473524293741836056051905),(164,316950433269060380278733365310),(186,172630506692655),(189,11289920813158069854226),(190,2040035),(193,166584199372842),(194,9298244509318241714379),(199,36874414466278706613927974),(204,869297544232296616),(205,76171477310752275358351477),(207,9187491976275621716015),(209,65974389039143),(218,9150404751430072582169),(220,1135030266030686301),(224,123157852766304),(225,864776900026572864),(228,123154295685178),(233,783712107270774830),(237,132506252443793),(240,172631513325610),(260,8486371567602402451558),(263,108203104102101054196080678),(264,124806650757288),(267,114852565094406983399596124),(269,837755302799220794),(275,38690127728669758939684906),(283,30226244894692669781499910),(284,8929282601297611768013),(286,132505044328583),(288,13893189767),(290,1035947225669755014),(291,8892375600151817486536),(293,132506990485703),(296,1121528813870252208),(303,12282355850),(304,1139543212648243404),(306,8634067138824709456076),(307,14362738863),(308,120410483581133),(310,1085496717980950733),(315,1135037413930541228),(318,132506252443860),(319,132506252443863),(322,9298240006267967209642),(326,6494028618853308776584),(336,1013423729169449105),(341,1711436585998639196),(343,139103053611165),(347,9150287705671201398812),(349,114361021866129),(350,9335016355737513893905),(364,1085484072456257681),(372,124826313759667768529502267),(375,623994928667413969166757707983),(381,1103511116020621519),(390,13356155032),(398,119309226336310),(402,136903762043084),(403,1040432131049119914),(407,136903761952921),(411,136902151110809),(413,1035927981598785670),(416,119859250954375),(417,28413151371721600345268266),(418,12765570287955625001019),(423,36876406899306595483246654),(424,132504104665233),(430,73148720008360226878767308),(431,122408351372412926619615298),(435,9298244509318174744777),(440,1139544312226996437),(441,139103053766856),(447,9298240006267967611082),(448,1139544862318362829),(449,121510599155912),(450,1135030266232520860),(451,133605024981039),(453,14698594332),(454,1094492369678942319),(459,2535600816102142132265419658395682),(460,13577366650333239574576),(468,11806479192865622130736),(469,869296443176206390),(470,1094504467595583690),(471,16242262243),(472,1859799),(473,1859767),(474,62675854155815),(479,70730278001255868154872008),(485,1013431426891849928),(486,819750797277257782),(487,133055336497266),(489,10268786742),(495,14832836817),(496,42041176119302672697185207837482475567),(499,129206509478033),(500,1121528814205984944),(501,8892389116998885998797),(506,9335174021314139308225),(510,1117024664621293736),(512,2454451368833296749082463522988049),(518,132502896615594),(527,153825742750172195952898288667683769876514),(529,623996742093032377856596467912),(531,1058460275534569670),(532,2535581007851665260734022372622370),(534,13429788193594314162220),(542,1116991675178483832),(568,2596450521700091462463364203692094),(569,517286693199637728055689100903967705489437),(575,15772434571),(576,102816552108086),(584,1139547611231781084),(588,9335169527061367455956),(589,16443654365),(600,38690127751196555317043255),(602,132505379938511),(603,517290344804090521748420257034299343577136),(638,9298276032309361516649),(642,15643415502335595233342),(653,14351864145614343323654),(654,1035945575932575878),(656,139102583791784),(658,129204361674891),(659,12885680192),(660,76473708765686172778922184),(661,3547451),(662,123709286916303),(663,13893157003),(665,3350817),(666,15938563407514948059198),(668,14647165200672710262850),(669,14429921343),(670,138554573168849),(672,83572145831960),(673,11179303436497883742270),(674,3547439),(675,3186995),(676,14361829393),(678,12953493680),(680,3547447),(681,13825409102),(682,2744635),(685,117660697559197),(686,1085497268072095913),(687,9262121027),(690,3547457),(691,316949526353262665233697529906),(692,1085497268139204777),(694,9335137998015416770772),(695,76473229024216370039824487),(696,15052993570294320398402),(697,9335169527061703000269),(699,12550848575),(700,113950002831892620136742992),(702,3481935),(703,3514703),(705,126453099315302),(706,3383643),(707,3416411),(708,3039579),(709,3514715),(711,133050169081970),(712,1121520016166199391),(713,837769594638655542),(714,1711436585461702748),(715,123709890822301),(716,1139534415615697103),(717,4722915982503632658482),(718,131950657454192),(719,85771169087516),(722,16242229475),(724,3449191),(725,62871522186868501603516555),(728,8154438261760695328822),(729,3383659),(730,3416427),(732,3481963),(737,13466573562360965169186),(738,136348703965304),(741,76473745654662473696542925),(742,3481969),(743,284758853980834193189330411567),(744,132502896590993),(745,113643491664804369251631160),(746,3416435),(747,14020520861914041892980),(751,128652122570858),(755,127008023109834),(757,71032730812578761746538634),(758,114363102478407),(759,136904298914000),(761,2596457951153752797660602337820734),(762,139104932864208),(765,139103322177736),(766,3383667),(767,15200693646216638922860),(768,15495841549745918820414),(769,7121262966551994310710),(770,15790989454925271646270),(771,309521886523477858789484118078),(774,37783101309060161110409278),(775,1139528363737342043),(792,16616688732438838669006218255830958086),(810,15101190289),(811,6863008549519725232191),(827,14564319433),(828,2974031),(830,118209714929718),(832,896305464738883709021490470959),(833,2454451367624186462040841685164049),(834,316950433158366405036788400176),(835,4501271297153162428454),(837,3121467),(838,1139544862318485724),(839,123159731847264),(841,76473708761179823231574216),(842,316945898985499019732339613743),(844,1058466323519676623),(846,132506721984685),(848,2535600817311215543840439949131810),(849,1135006073687965820),(852,136904298856652),(858,106114684625049),(860,11812593837),(861,121510599196879),(862,1049465718582927530),(901,837755296490397713),(914,963876434874704025),(961,1117012568180719711),(962,1139543212648366256),(963,126457662546031),(964,1612349146718330947),(965,1612349146718330915),(966,76473745650166570851860680),(967,131956831797359),(968,3383655),(969,747774118457931705712264994854),(970,869297544634892342),(971,3449209),(972,132506990543021),(973,2596448045819939104729817162383408),(975,100949253964441708053258310),(976,13872496542763753201752),(977,15237587132713985097790),(978,3088695),(979,869296444452053046),(980,2596450523211285630467598665105464),(982,3481959),(983,316947410622438425180156444710),(984,101716638163113),(985,302093943871829718097587798078),(986,1058466873409683663),(987,1053925882802741313),(988,119311240405195),(989,119311240388806),(990,8154442781860312916155),(991,13614273654227544555582),(992,129205167055014),(993,747749032988717620942231429162),(994,2535581007247054731934273276076046),(995,102266795728959),(996,131956831281259),(997,1878059872646815786),(998,91277847263391892245962766),(999,8486466158589753491595),(1000,932354533937168400),(1001,11437526296992653131814),(1003,131957302051020),(1004,309521583996834513706558095408),(1006,1139543212648366288),(1007,13872496542762679066649),(1008,9187491964736656015496),(1009,123709018415257),(1010,132506252411087),(1011,14362427526),(1012,309520072913306434920503533623),(1013,9335174027361318961352),(1014,132504104665257),(1015,132506252411081),(1016,3449143),(1017,1135026965348048954),(1018,3416379),(1019,1008911882130563130),(1020,1008926176184377434),(1021,119856029548634),(1022,138547727220860),(1023,105562378387520),(1024,123154564431968),(1025,102263843504186),(1026,1135009372759793820),(1027,9298028310144627409052),(1028,1121520017106133149),(1029,123709756735695),(1030,139103322177743),(1031,1040449725382910154),(1032,139103322103961),(1033,139103322218696),(1034,119861130412127),(1035,123709823746201),(1036,1121528814205788361),(1037,3481903),(1038,9335169527061367455961),(1039,262718094128568068106354203088832474505230),(1040,136904298856605),(1041,1013426478418354376),(1042,981897977726550111),(1043,132506252378321),(1044,3383607),(1045,9335065931624279081170),(1046,626472622208433566263493066932),(1047,100064820248630),(1048,2596450519885927753590051581509646),(1049,1117010368218447929),(1050,3416445),(1051,963876435008110638),(1052,8301854572422441320502),(1053,14020102025498824958044),(1054,117659825176744),(1056,126456052441227),(1057,16309207142),(1058,8486511180284925698087),(1059,1135030815786868892),(1060,133055269265467),(1061,981897980679020598),(1062,66528104816745),(1063,549471593823617062),(1064,138552827453561),(1065,138555109851265),(1066,136352327803005),(1067,136353804197953),(1068,9298172437973059895374),(1069,136352327802993),(1070,138555109933185),(1071,136355549806721),(1072,136354475802753),(1073,1117015865105063990),(1075,8301989710653403234502),(1076,109416530981314513498554410),(1077,127005875364010),(1078,927847088032440384),(1079,95666773737518),(1080,126458200178799),(1081,113258959781966),(1082,1117019166458519654),(1083,9150670557827942449320),(1084,131957099716711),(1085,8892326058356893155504),(1086,1053965469784858720),(1087,136902151110825),(1088,1135039063399211180),(1089,9150670557827942441133),(1090,2535600816102068336287974356025400),(1091,117657408643097),(1092,127007553347719),(1093,1116994424628682904),(1094,3449203),(1095,11745443879),(1096,9298244509318241452204),(1097,76171219020309195453202601),(1098,123708816728209),(1099,626469297035240328622890770491),(1100,981897978665754648),(1101,1135009373095297180),(1102,15200693644016407478328),(1103,8265082710607321956496),(1104,14429339750),(1105,933990),(1106,13960339591),(1107,3121529),(1110,15101264077),(1111,38690127715158959856173103),(1112,114852675792889672658411565),(1113,810743601982406702),(1114,1067476821309268121),(1115,11745181830),(1116,8634085135073625366571),(1117,983142),(1118,2039922),(1119,14362796146),(1120,933942),(1121,2941243),(1122,14056981996249687916592),(1123,2474726337194673720415315109920782),(1124,1053944579131490442),(1125,123709555384477),(1126,1116976274834137143),(1127,1044962122311188519),(1128,9150422825756194070571),(1129,129206576603275),(1130,1139543212648317098),(1131,108202919603130169624551471),(1132,136905372737756),(1133,123160000913504),(1134,14020592919508079820916),(1135,963853891261636663),(1136,2039862),(1137,172631043563575),(1138,111830139837875022511693879),(1139,123709823328401),(1140,2596450519885927753590051581542438),(1141,1008892088102420545),(1142,128655344132262),(1143,1085485169820164161),(1144,1008885487811174425),(1145,9298248997517256466510),(1146,1085491220020134095),(1147,648594221637050393),(1148,9150449786876590481433),(1149,9298249016208954138736),(1151,115154907193743536548347952),(1152,11437499272096421175334),(1154,1058469622188753101),(1155,9150670557827942711496),(1156,123709622509772),(1157,136904298930380),(1158,2974055),(1159,123708951339206),(1160,123709488234700),(1161,123709890977992),(1162,1117016417008984216),(1163,12953518253),(1164,15101296841),(1165,37783396492997436017180734),(1166,114852565058373787126030365),(1167,123709823754385),(1168,309521584070634995852476137528),(1169,1135039063265132714),(1170,123709622419609),(1171,9298244509318241820880),(1172,14362796170),(1173,990912328639324365),(1174,106115221495953),(1175,15348267597156242407486),(1176,1085497266998477000),(1177,316949526353262665233898815530),(1178,8043744288724418265240),(1179,864790096045736000),(1180,12953452601),(1181,128106058088617),(1182,8707921672960638042284),(1183,15100256337),(1184,1950092727203282982),(1185,130307229155533),(1186,108203325476542386793103430),(1187,2535603292889062664220725840937040),(1189,11812593803),(1190,119857036214362),(1191,8707921672962785788108),(1192,1139544312227045589),(1193,13892722783),(1194,9298249004114326233178),(1195,15101239504),(1196,1139544861982859464),(1197,129758144053323),(1198,114852675792889672658460779),(1199,12952477745),(1200,579425459663930110651060027592),(1201,100616992014382),(1202,11585118278274960023602),(1203,864776896872185881),(1204,111225898279992691517685777),(1205,104576584884156252092588111),(1206,1020120927506570785450281861200),(1207,8855306451275415355536),(1208,96768768655403),(1209,9335151511563212128460),(1210,1089970077414260850),(1211,1058472370632253579),(1212,810744701695393960),(1213,837755302262349882),(1214,837768498281513018),(1215,15101296729),(1216,6641602578040793202785),(1217,13624500358),(1218,15100256345),(1219,9298248963432396005392),(1220,83572548182045),(1221,127005405601927),(1222,12550791302),(1224,1058470170803527855),(1225,136904298954905),(1226,123709286916241),(1228,14020088513050675388524),(1229,111225898279992691584794671),(1230,1085497268139139241),(1231,12416573609),(1232,911162559004888583535338512432),(1233,136905372737737),(1234,9335151512112900833489),(1235,1139547610761887925),(1237,9150670528687260426413),(1238,37783101309056862575353898),(1239,10200989720),(1240,1117015867252736089),(1241,106115154444457),(1242,106115154436265),(1243,1080981022584717456),(1244,941344690761965702),(1245,132506252288153),(1246,1013429227130282184),(1247,1013429227600093391),(1248,123709823836367),(1249,1013431426891849943),(1250,1499274),(1251,8265069165717538734161),(1252,9150675058121249792105),(1253,106114953126063),(1254,106114684674217),(1255,4237315833064344105112890494180186472870903842),(1256,1135040161366614133),(1257,896305464738879200475201789994),(1258,16107626608),(1259,113643749955257346237980728),(1260,4612194984015327526960),(1261,8302007716804031750297),(1262,11437499273745889951799),(1263,995414828620832968),(1264,121506236194840),(1265,120410952892440),(1266,118207701663768),(1267,14497218655),(1268,810742502202212376),(1269,1053941280395296874),(1270,810742502403670154),(1271,927840490828922958),(1272,128658296397871),(1273,102266259095598),(1274,139104932995265),(1275,1414189111027654698),(1276,102266795712559),(1278,136905372475561),(1279,128655343706227),(1280,1008905284121591904),(1281,6641602578039987814416),(1282,1035926881885814886),(1283,9150620988537844391975),(1284,1085495067438088337),(1285,511836190030376160359003292279129674022967),(1286,136355549028417),(1287,113261912113215),(1288,123709018464457),(1289,20771662167918654304475664884731084817),(1290,9335137998013805895825),(1292,123315045737123898500644930),(1293,123617129618052973334986786),(1295,129204428857483),(1296,1085497267669303441),(1297,120410483581067),(1298,123709018439833),(1299,1085496716705767594),(1300,123709555335313),(1301,1013428677441200273),(1302,123709554925713),(1304,15237528552930057584695),(1309,8892344074954425893040),(1310,132506252345520),(1311,132506252083345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed407b81830f25 0x363658177001a 0x1e4c06687cb0a7d 0xbf443d403d81ee) (w 0x1cf4061803c807f 0x34287873f0256 0x1d0c36581770e82 0xec40f88a2801b)) (q (w 0x1cfc30d830f057a 0x4ec0b3816513b6 0xf6066821d0a42 0x18fc4088723033a) (w 0x171c4b440c38356 0x340bb80c2827b 0x1b940bb8741071a 0xdc05186af0d96))) (q (q (w 0x36090874300a2 0x11bc36583b5031d 0x104c276839e8187 0xf142e983a5061e) (w 0x153c41487ad0bc2 0x3141f0856f0322 0x1cfc28784a50e76 0x3b407b873d0256)) (q (w 0x30e36580cd0186 0x1c8c0ce846f0079 0x30c0d5863f1022 0x1abc372838d0d96) (w 0x1d0c02880370146 0x1b2a01ec00d0242 0x22d440e40c38d0e 0x4fe1b683a1073e)))) (q (q (q (w 0x238a0a0c7f10325 0x1b2c06681410aae 0x143c39f41418e82 0x148440a859b02ce) (w 0x1c8c228821d027e 0x6740d5863f1022 0x484006803d0282 0x1abc36586e50e86)) (q (w 0x3602880370146 0x2442fa82db0c35 0x48624e800c807b 0x33410c8a310ac1) (w 0xcd44dd85fa8283 0x5bc01e863e82df 0x67c0a085170e7e 0x166a01ec6cb0d5e))) (q (q (w 0xdb42288517102a 0x5bc1cf87230e7e 0x69431f83351022 0x4843a08177007a) (w 0x1abc36586e50df6 0x3402880370146 0xcd41fa839e807b 0x5be042861a8283)) (q (w 0x68c061418382ca 0x1d0436581770966 0x198c0c185208187 0x30c0ce821d0402) (w 0xf409081410c7e 0x28c35786e5001a 0x210a006c051006e 0x136c26b87410246))))) (q (q (q (q (w 0x1bec36587431066 0xdc02886e5001a 0xe7a01ec0a30d5e 0x124421980a39216) (w 0x1d0426d873d007a 0x1cd401b836d09ae 0x144372800d09ba 0x13c442684be807b)) (q (w 0x1d0401e812b0e7e 0x3426d873d09ae 0x30e01b80510dca 0x1ee4415847d0821) (w 0x24641d0895112b2 0x136c39e8897073e 0x1cd41b684d70e82 0x15e44a8412189ba))) (q (q (w 0xce4154856f0186 0x24641d0873b061e 0x1d0c0d584a5073e 0xdb427c84f10d96) (w 0x4ac39f84dd0e6a 0x136c39e84d70e82 0x3401e81210c7e 0x1274372803700a2)) (q (w 0x1b9400684d70e82 0xde16982d8801b 0xf60b481631079 0xba2028c3a71359) (w 0x114439140c3889e 0x48e2e1842c8243 0x254095c0570c7d 0x50637d8737001a)))) (q (q (q (w 0x8ba0b1c9571475 0x98c340418387e6 0x28a0c7c45109ba 0x204a0c8c3a105a2) (w 0x6462fa819105ae 0xf5c31f83eb1249 0x1e5c1d484b90366 0x20ec2fc85f70aca)) (q (w 0xe1c39e874113a2 0xc3c3a2850d0896 0x64c48d88c08327 0x1d140c680cd0e86) (w 0x1abc006834d0dca 0x1f944ab887b11de 0x1bec0a082c90742 0x242c14182a28327))) (q (q (w 0x1f9416483a10326 0x24431f41938282 0xe7c13e861b065a 0x246c45f419f83b6) (w 0x114400686e5019a 0x1d0c251800c8347 0xd3406986af0346 0x1bec3a28141033e)) (q (w 0x18fa0c9c1930e46 0x58a0d1c0870fc6 0x1abc0a1861b05b6 0x64c09d819f01a6) (w 0x68a069c6fb0282 0xdf4409866305aa 0x50437d80d3033e 0x1b4043866281a7)))))) (q (q (q (q (q (w 0x239c0b1c9c50c7e 0x1bec0a085490c36 0x15c0064193801a 0x12a41558740833f) (w 0x6cc1d48563106a 0x1bec372819f0c7e 0x1f8a0cfc34d001a 0x22c31f861b132a)) (q (w 0xdac331822f010e 0x1aba0d1c36f06d2 0x67c09d814504ce 0x340c984a30e86) (w 0x1d14069873f0df6 0x67e16b87e281a7 0x21c045863f0c36 0x64c1be88130cc6))) (q (q (w 0x34e0a086fb01a6 0xafc045838b1029 0xe8447389250c36 0x1eea0b1c163073e) (w 0x28a41bb8081002a 0x21c30d86630596 0x205402b863f0122 0x3406981630346)) (q (w 0x1482040c1410df6 0x3404080d38376 0x8740b285208283 0x1d920a0c0810282) (w 0x1d3a0b1c7c910f2 0xfb450441938996 0x64e26781928347 0x76626684cb0ee1)))) (q (q (q (w 0x3ec30c82b50c49 0x1d4c26a877e81f7 0x132c2c741dd8326 0x11442278728849f) (w 0xad6266875884cf 0x52215ec5090eb5 0x6d431a414986a6 0x23e431c41b5919a)) (q (w 0x1c4f642d3919a 0x135426c877085b3 0xbd63df899a85cf 0xc4622780c51061) (w 0x21f4222842f0eb5 0xd4e26a8534867f 0xe1e22884450e59 0xe2e37c803b0c29))) (q (q (w 0xe36437820d0ffd 0x1bea1d4c51b0b7d 0x1d4a1dac7370a32 0xedc25c43e189a2) (w 0x134c3a743bb8776 0x1f9a173c2e70e96 0x14501407380e6 0x100e010806a87eb)) (q (w 0x1dca1f0c4dd07c1 0x5a40d1443391a2 0x68e1cb899a82d3 0x11e604780970c15) (w 0x11f6395841d0e59 0x123e00380050b3d 0x124600380050b39 0x147e233811b1121))))) (q (q (q (q (w 0x1dc2291c41d128d 0x14de4ff86f109b6 0x1dca2a4c4d30ee9 0x152e3ba876f13ea) (w 0x1d943b789d70ee5 0x1454285877a8a9f 0x1bbc07b876e8ac7 0x15be0a3862a8ad7)) (q (w 0x5b605a80b702d9 0x1bba2bac0f7118d 0x27e44f940c7818e 0x135c25845798aee) (w 0xf861f087f28963 0x160626b84d10efd 0x1bd42c6c4cb0de1 0xec30d45a18b02))) (q (q (w 0x170e222859c8b47 0x174e0f481eb1079 0x176e32580950e0d 0x177626a84dd0de1) (w 0x177437384d70e9d 0x190426e86368bbb 0x190426a864c8bcb 0x1b3426e86c28bef)) (q (w 0x1c00287fa8d03 0x1a26217855c8d0f 0x18fa39cc4d912d5 0x24c3054793910e) (w 0x123a3cec9890c5a 0x184a3d5c9e90112 0x5ac24847bb8126 0x6ec3f647bf82be)))) (q (q (q (w 0x18f404486608f93 0x1f5649089748f97 0x1f6e32580890cdd 0x13923f6c0cd0dc9) (w 0x1fce3a2874313a2 0x1a1a2c0c5810b19 0x24f22c6c1fd03f2 0x15243bf481f885e)) (q (w 0x1f5421e41d983b2 0x27443d945498d46 0x26c439f873b0b02 0x1dda2c0c7450e86) (w 0x1dd23eac77b1242 0x1de2414c6f501ee 0x1dac3b9843300a2 0x14637987810efa))) (q (q (w 0x20ae25784a30e85 0x22723eac7d50ef1 0x20ce1ec88318f46 0x2cc0b383ed1121) (w 0x11140d184589077 0x160c06185f08347 0xf6417a40c389c6 0x189420e89a085eb)) (q (w 0x257241fc62b0c46 0x1db43b48765090a 0x212437248438ece 0x17ce20e85f29093) (w 0x30a03dc07b03b9 0x33420d8007000a 0x1a8c4ba819b127a 0x8740fe816712fa))))))) (q (q (q (q (q (q (w 0x16942d0811d03f2 0x12a425684a30f3a 0x524038858c8187 0x25f4351819b019a) (w 0x7e410e81fd02ce 0x30c4f884a30f3a 0x18da061c4a9095a 0x4120a4c0cd0f76)) (q (w 0xe442c041058052 0x12b425180610292 0x86a061c4a90186 0x12143d94149819a) (w 0x17144d885830437 0x33425784a3095a 0x163c401859d0ffa 0x1741c8835100da))) (q (q (w 0x163625485a10186 0x33422283611235 0x16743fe859f0b8a 0x1f2a3ddc58f1006) (w 0x14743f687db069e 0x1eec03b802b0372 0x12b410e89b102d6 0x16842c684af0946)) (q (w 0xe44061805d0952 0x95c01140c380ae 0x24822c6c0450092 0x171440187fd019a) (w 0x1b42e1884d8b1e 0x6f425787928b87 0x113c2c147938186 0x213602e806d109a)))) (q (q (q (w 0x226c432c11b10ed 0x12b425789b1109a 0x6f40ce839102d6 0x12a406181bb037e) (w 0x12bc4d8484d8f26 0x15222e1c05d0b86 0x16340af87bf088a 0x1744d887bb004e)) (q (w 0x1e4c42685c30292 0x12a41c881b70376 0x30c0ce81bd037e 0x1644f240c3895e) (w 0x77e06681de8a93 0x25920f1c0cd03c5 0x3343e645c3819a 0x1eee06689f68f27))) (q (q (w 0x1aca3cfc38f0f3d 0x334174433f867e 0x1efe0e589da85d3 0x1f123e6c50f1341) (w 0x3341a147c5819a 0x213626d88ae8687 0xc4205ec09f0179 0xee409143118426)) (q (w 0x21be06689328247 0x89a04fc09f0c61 0x112c2ba4227819a 0x11ce06684728aeb) (w 0x20fa318c4491425 0x764421483f90f2 0x68e28381a29087 0x2512281c5030af1))))) (q (q (q (q (w 0x3344ee45798882 0x1f3622087cc90f3 0x168239cc38f0e71 0x1424342407b80f6) (w 0x15d626d85748d0b 0x1e82318c4cd0c61 0x1e86396872911e6 0x1e7243dc0750fcd)) (q (w 0x17443d488780ae 0x221a061c4af0186 0x221e10e820102ca 0x7ec44380570f55) (w 0x221e06181ff0402 0x6dc0de82010f55 0x30c0ff88870376 0x168e2d187228187))) (q (q (w 0x1cf439f81470f25 0x26ca2d1c5a30c36 0x1f2441e488782ca 0x10743ac489783fe) (w 0x12e41cb84e2913b 0x6bc3cb883506c6 0x2484300892f1236 0x6be24284cb019a)) (q (w 0x1e5e32684d70c6d 0x22a632484db0c6d 0x22ae30984dd0c39 0xe9c20381250789) (w 0x171c3c885b30f46 0x1114265841d0f9a 0x16ce0368800824b 0x492400c0c30e6d)))) (q (q (q (w 0xaa447f412587b2 0x8bc1ac89570fe6 0x7740f688470cc6 0xf6439a873f0e8a) (w 0x186c39d873f028e 0x1e440089150e86 0xce2457c11d0f1e 0x22ba19cc3a312ae)) (q (w 0xce2457c057095a 0x2b216fc91505be 0x49439e48b580da 0x4963a2873b0e7e) (w 0x5b4103805d1169 0x22bc10e896f022a 0x231410b48b5823a 0x246c4c28920917f))) (q (q (w 0x494460c0c7019a 0x20043c788b5033a 0x1d14457811d00a2 0x226c0878412918b) (w 0x15c42383390a7a 0x22bc40088c50ab6 0x231645a81bb0b4a 0x14409288c10add)) (q (w 0x14608e878f0e7e 0x342092c7ed1235 0x24641b7889b021e 0x231402882ef05be) (w 0x1694457880100ae 0x1463a088b5033a 0x111406683591235 0x1b9439a855b0cc6)))))) (q (q (q (q (q (w 0x3463a287430e7e 0x174a028c4ad00a1 0x3422b7c051110e 0x146028856f110e) (w 0x34637383590cb5 0x15be02e80770fcd 0x1462b780510e81 0x4823f3c7c90ba5)) (q (w 0xd6419c81250592 0x1cd42ad8663108e 0x1f243a087450e86 0x200402887e700ae) (w 0x49603b80b08243 0x81a400c369104d 0x17408a8071024a 0x12b443b4115843a))) (q (q (w 0x6dc41e81610236 0x1f243f38121022a 0x248427e405180a2 0x6ec41e41159062) (w 0x7ac0f4843c8243 0x7ac0f48974836f 0xdac4ca8a2489fb 0x24f23f3c8e706d2)) (q (w 0x9f21d9c0b30766 0x14243bc39f065a 0xd404d40518946 0x1084474817902e6) (w 0x1d6407b884d0f26 0x206c3e6841b0766 0x141430f87570b8e 0x135c44384ad0f46)))) (q (q (q (w 0x1ba45008445019a 0x1d7c3aa875d0eb6 0x4ec061811d0e2a 0x166440e4035843a) (w 0x25dc056409b8872 0x174256880d0136 0x7bc372409b83fe 0x13b41d985a28187)) (q (w 0x47404d82df1232 0xb7e0f78915110e 0xb7a1d9c0770159 0x33426b85051036) (w 0x474256878f0186 0x7ec0f781ff006a 0x4f439740c380a2 0x4ec2ee809b0f46))) (q (q (w 0x221c313878f043a 0x1ddc4e486f1019a 0x30c1d981ef095a 0xd448a811d00ba) (w 0x1440fd81ef03fe 0x204c41683a08137 0x26c3df8333065a 0x7ec0f781ff006a)) (q (w 0x34c028852100a2 0x1440fd889700a2 0xae43e240358946 0xd6254803480a3) (w 0x1d743ad821b0ead 0x1134396409b8ec2 0x2722061c7870ece 0x1fca069c831022a))))) (q (q (q (q (w 0x116c154839d069a 0xf643d185c70be2 0x45618780cd0882 0x4f6066897b0dd1) (w 0x27cc0f481eb1165 0x3340a486e88437 0xb7e3d58a008293 0xb7a196c1530ba5)) (q (w 0x153410e81eb0376 0x20dc10e42df865a 0x75c06b82df037a 0x26a16fc03503da) (w 0x26e2d0813d0f3a 0x56404d879d0ebd 0x26e25680571362 0x43c19381490b01))) (q (q (w 0x153410e8207037a 0x3343d9409b8136 0x124421e819b0412 0x16844d881f912fa) (w 0x12b40a681530136 0x48209ec09b0e4a 0x4f42a6821d03fa 0xd406b82df0136)) (q (w 0xcb401a86ae8137 0x8740dd85d281af 0x284419c40d781ae 0x25b44b482a90f42) (w 0x4862f085c707b2 0xd941b18425017d 0x23ec15584e30972 0x1c6c3bd866f0ede)))) (q (q (q (w 0x58c09087770d2e 0x4f62f888430bc2 0x1ddc3bd834d0555 0x4f41878115073e) (w 0x171c2f88843107e 0x58c37280cd0f46 0x4844c341158b42 0x1d32090c7a30f66)) (q (w 0x19bc3778473024a 0x161c09087770ef6 0x1e8c49785f10fea 0x53410381590b42) (w 0x12b402e813b0fda 0x35c04d803513e6 0x30c4bb88b68243 0x19ac0d786ea824b))) (q (q (w 0x1db43b487670c8e 0x49409086910e2e 0x81c0bf811500ba 0x4ec0ac84ad029a) (w 0x26c06b803513e6 0xd342d087f2822b 0x1cfa090c30f073e 0x17c43d181258882)) (q (w 0x45439d81218242 0x12b42d0809b0fda 0x54c2ad874301ae 0x45601a80d713e6) (w 0x4f61d189b900d5 0x1f5208ac0570229 0x48409280d381a6 0x1d0c39d87ed0b42)))))))) (q (q (q (q (q (q (q (w 0x8740ce80d70136 0x25e204dc4ad022a 0x1f2410d815b0a9a 0x7ac4d589f281af) (w 0xd404d80d702c2 0x45622088328137 0x17342ca893f08a9 0x12fc2f185e9106a)) (q (w 0x26a090c3d9083a 0x214314409b8952 0xf140078236824b 0x58e21489988293) (w 0xd2a028c14700a1 0xd64155419b85da 0x6ee2248728835f 0x7bc04dc4af0135))) (q (q (w 0x27cc25780348413 0x26d441e40358412 0xd404d81fb03fe 0x1ba426d8758806b) (w 0xd625780348413 0x86e31080930c8d 0x163211bc0a50509 0x93a088c1350222)) (q (w 0x24c30a407b80f6 0xa8c08b8880849f 0x40c1398135082e 0xa160808922822f) (w 0x18e216fc06f0b3d 0x134c384424f849e 0x1b42e243278e0a 0x1c0c2238704865b)))) (q (q (q (w 0xce6349822e8667 0xd8e40f810f11a9 0xd9611682c10671 0xa7a0ddc1bb0ec9) (w 0x113439543b3896a 0x14720ddc1bb088e 0x25430444218056 0xb344694425812e)) (q (w 0x70e23c81c28853 0x24a221cc80b0195 0xe3c39444738006 0xe3c39644798e92) (w 0xe3c30e44bf8e9a 0x23cc1c789548a43 0x11ce25784728b03 0x99417587d70931))) (q (q (w 0x32a2d1c0cb06da 0x12bc2b745d3873e 0x271423984208adf 0x12bc40a4473895e) (w 0xce2239c56f08e6 0xc842b7c319063e 0xe8406545e38592 0x108c12c81848c3b)) (q (w 0x1b9a0c2c2a304de 0x1cca211c6e3071e 0x1ac2348c753071e 0x186234bc6ad071e) (w 0xe3c33245218a42 0xa2c40e46ad8cc2 0xe7c358c3211212 0x1b96484880c8dc7))))) (q (q (q (q (w 0x992239c4ad08e5 0x250c2d146e79256 0x126641380cb0932 0x168e48483051209) (w 0xe7a392c4730019 0x242234cc52d0d32 0x10c4484426b84d6 0xc7c135880f120e)) (q (w 0xc841cf473b91ea 0x6ac04189e08e9b 0x8bc12b839b033a 0x1e1e065836906d6) (w 0xe8a3c9c7a510f1 0xec02847a1863e 0x18a435f86f30ef2 0x14639887810ee6))) (q (q (w 0x1afe043808b0c11 0x1afc30580910c59 0x11cc2d886c88d7f 0x1e964e180ca8b63) (w 0x10743a5c38f0e95 0x1caa23ec4bf08fa 0x12fc090872b8e96 0x12ac498841108f2)) (q (w 0x2424348828f0762 0x1e0c1c181ab1026 0x18744f085b10f4a 0x13fc27a830f0646) (w 0xe82090c9e70196 0x48440a85b19226 0x24430541218196 0x54150461d810e)))) (q (q (q (w 0x18744f040158196 0x9ac183829e8543 0x8de057823684d7 0x48406589df0741) (w 0x17c412412193ce 0xe3c3a7429f902a 0x1e8440a43078e5e 0x32a1c7c0cb0242)) (q (w 0x149a3a5c1210f42 0x186c3de87a18122 0x3431f891912a6 0x11cc06587e30e96) (w 0xe3c090822b0452 0x8de05482368243 0x11cc1c7c0790019 0x4863a581210f4b))) (q (q (w 0x198c148801502dd 0x205440483831216 0xe844f083310642 0x48406583a3066a) (w 0xe8c19885b0802b 0x5600a80cb0242 0x12fc23e83d9128d 0x5415484fb09fe)) (q (w 0x16404288988243 0x1ab409082db0a42 0x204c2cb86910b02 0x1e0c00a80cb069a) (w 0x20542558479094e 0xcc623988408243 0x16434b84011131 0x12fc290829f0662)))))) (q (q (q (q (q (w 0x11e409082d505ae 0x1cac40a87830956 0x5406584731096 0xe7a090c8150942) (w 0xc3c442429f8646 0x6ac13f839f097e 0x205400a82a90196 0x1a443c184731096)) (q (w 0xa7e14f80ca8803 0xa7c44c86e30801 0x32c25384ab08f2 0x4843958815002a) (w 0x48440a80cb0e9a 0x484165861c8243 0x32a14fc0150196 0x232a200c015137e))) (q (q (w 0x22c31f8663124a 0x203223cc0cb0122 0x198a17fc97305fe 0x11f645f835903da) (w 0xe7a25fc0750b39 0xb1415f89090b2e 0x2782290c0150196 0xe7c290829f00b2)) (q (w 0xa7e06581210802 0xafc484880d0195 0x12fc37745b1802a 0x1dec47d805f0fd2) (w 0xe9c2e9880d069a 0x1de43b787671212 0xafc23987770dae 0x12fe06580150592)))) (q (q (q (w 0x87435b87b103a9 0x22fc09d81470a9a 0x22843b687650c42 0x16425f82cb08e6) (w 0x32c25582a9069a 0x129c20085d3002a 0x172441a891c8c3b 0x1d3c3bf841d08aa)) (q (w 0xaa427f84f50ce2 0x11cc0834697802a 0x5415486828d5b 0xcec03a80a48d07) (w 0x148a356c4730d5a 0x13ec27f862b130e 0x1b7227dc0150552 0x13ec0a38683117e))) (q (q (w 0xaa42398697074e 0x1e6a27dc3d9002a 0x1dd40d58147090a 0x13ec36a87710c46) (w 0x11cc27f861d07b2 0x278429084bf0596 0x17c356803900b2 0x174c1a6852d09ea)) (q (w 0xaa414f85270802 0x32c09084ab094e 0x51c4ec429f802a 0xa7c3b986290f02) (w 0x14b402f86ad0072 0x13d420085d3069a 0x32c00a82cb0552 0x48425384ab097e))))) (q (q (q (q (w 0x32c09082bf0dca 0x1ec40cc4039802a 0x4ec0a3821d0d5e 0xb2439f8473001a) (w 0x5406582cb0c36 0x11e4293847d0333 0x1d0c15f82a91146 0x1cf4239800d0e6a)) (q (w 0xb2c30d82c90e7e 0x5406581210a5a 0x165214fc0390e8a 0x237c3ec4401869a) (w 0x10041cf830f124a 0x20d423c85270332 0xa7c1ec84550b92 0x13fc27a8745083a))) (q (q (w 0x1b2c3a182bf0552 0xb2439f873d08e6 0x48429682cb0c36 0xe600a80390196) (w 0x14b401c881305fd 0x48416282c9057e 0x128401cc0150196 0xbfe2c880ca853f)) (q (w 0x22c293819913b1 0x1cf439a82a906b2 0xb2c30d82c90e7e 0xbfc33180150196) (w 0x66614f81210072 0x6643a288130f19 0xb241628039053e 0x540658121057e)))) (q (q (q (w 0xb54489827e8073 0x1dec090c0150196 0xa7e18286e68333 0x1e437742d5873e) (w 0x11cc36b834d0fd2 0x1ddc2558767074e 0xe4090876f094e 0xa7e14f85d285ff)) (q (w 0x4843bc88fb05fe 0x66401c84a7002a 0x16415041218072 0x32c1b4836f132a) (w 0x32c16a8039002a 0x163a0ccc039002a 0xa8601c84a700ee 0xb5610e888b1135))) (q (q (w 0x1b5437687930a9d 0x13d416a813b117e 0x114c00a82a908e6 0x1e401c42ff890a) (w 0x1e1c45f86d4860b 0xd3400a82a905fe 0xe41b782d50276 0x171217fc4730196)) (q (w 0xc1417f80510662 0x265402f80590542 0x484229801506d2 0xe406581990a4e) (w 0xe400a829f0956 0x1b0419887fc80a3 0x2654315868300be 0x1b7400a80cb06d2))))))) (q (q (q (q (q (q (w 0xa7c255876d08e6 0x1dd43bf876d074e 0x129c25580510f02 0x1460908039002a) (w 0xbb417586b10931 0x32c028836d0dce 0x10e2028c039002a 0x5406582bf1212)) (q (w 0x146250803900a2 0xe602887a50071 0x21e2028c4a71029 0xaac2fc81218aa2) (w 0x1a441a68051060e 0x108c0d584731096 0x666239884b0f06 0x104c1bf805f1305))) (q (q (w 0x209c29e80390762 0x1c940658369002a 0x20520ccc9e10332 0x26540b7429f8942) (w 0xda41b784a10cc6 0x32c4f08199053e 0x1e4c25e416f802a 0xc1c2c085d3061e)) (q (w 0x13d43c181ab00a2 0x11cc425889902de 0x32c40a874d0846 0x168c2e9405182de) (w 0x14401c80cb0e4a 0x11fc412405182de 0x205401c83b100be 0x146028807902df)))) (q (q (q (w 0xdfc02f8273046d 0x32c1648039073e 0x5415f8909002a 0x66602883b10196) (w 0x198a139c473001a 0x186c31f806f010a 0x32c13981990596 0x2052028c01500a2)) (q (w 0x1420ccc05100b2 0x1e4392827380b2 0x1d411b41998332 0x11cc02a8273001a) (w 0x664164803900a2 0x253a028c0150196 0x1b8c00a4199885e 0xe3a11bc0510196))) (q (q (w 0x9ce0b78473094e 0x32c028836d046d 0x11cc1c7816f04e6 0x16c4028416f82de) (w 0x1e8211bc0cb02de 0x186c307863f03de 0x11cc11b8735001a 0x32c0b782cb00a2)) (q (w 0xdb434c4237802a 0xe4028816f046e 0x1e8c00ac0cb002a 0x14616986c48073) (w 0x32e28785070ef5 0x5be28385090ef1 0x1c1211bc7ef0b2d 0x1992139c7590f6e))))) (q (q (q (q (w 0x541a1429f810e 0x132155c2630543 0x23c432142bf82ca 0x112438242eb884a) (w 0x150c09842ed8df2 0x1c0a17fc015018a 0x241a182c6f9089a 0x119a183c289051e)) (q (w 0xb5c1d143319276 0x6a406081948687 0x32e06587808183 0x1c1a0d4c89d0eb5) (w 0x8621c7c85b141a 0x14643834401828a 0x93c37f44238a2a 0x143c396424f85d6))) (q (q (w 0x143c3b744258e62 0x144439844398ee6 0x144421e44738e4e 0x14443ac44799402) (w 0x75c4f980f70866 0x14443a341d7802a 0x143c3b3447d8ea2 0xc7c40944998ed6)) (q (w 0x199c04386fe897f 0x1e04289870c89eb 0x5bc06544fb90aa 0x5be19183a28197) (w 0x13fe393850b0e65 0x1d820d4c1a90ec1 0x1cc215ec563057a 0x1a2c2e1451391e6)))) (q (q (q (w 0x541a341af835e 0xd2600a8348868f 0xa6a14cc0150531 0x5414b429b802a) (w 0xa7600a829c852f 0x159a290c0151241 0x543d44523802a 0x150e00a86068a4f)) (q (w 0x180229ac0150a69 0x54302454f802a 0x141600a85048ac7 0xba22b3c01510dd) (w 0x5401242e9802a 0x160600a8694804b 0x18321a2c0150689 0x543d74591802a))) (q (q (w 0x11c600a84708b47 0x27ca2d8c0150f65 0x5448d45c3802a 0x166e00a859a8b93) (w 0x21322e9c0150c61 0x5434245f9802a 0x181600a88e88c03 0xc421a9c01506a5)) (q (w 0x541134311802a 0x12c600a84b0844f 0x452069c01501a5 0x542f94115802a) (w 0x35e00a80d68be7 0xd2303c0151061 0x5404d4035802a 0x5600a82f48137)))))) (q (q (q (q (q (w 0x128437d850d0e89 0x38c13b846c85eb 0x268c489450d8166 0x7340e389788c1b) (w 0x124428486a28c1f 0xf3a0e3c1cd038e 0x10dc3cc41cd80da 0x187602c8740879f)) (q (w 0x7343a046318c9a 0x19c40448630839b 0x24243a04631839a 0xfa341c895145a) (w 0x128c01a468582ce 0x3342bb86f08d17 0x1dc424f835c8d23 0x1a4401c85f10b2a))) (q (q (w 0xb4439784430946 0xd3426f84530a7a 0x26541cf83690326 0x73433880850c4e) (w 0x14f6318875d0c9a 0x115418b80c10d41 0x1da44e480d30976 0x137c229869b0e3a)) (q (w 0x14d42a8877d0356 0x30601c85e10b8e 0x304069c3bd1145 0x14f401a86d90d22) (w 0x110c1cf83690326 0x189c4ca82a90e5e 0x19340e68671010a 0x1d02060c6310eba)))) (q (q (q (w 0x265406081938632 0x21431386310eba 0x30632681cd0ce2 0x96c01982bf09f9) (w 0x7ac1e5807706d6 0x21431385a103ba 0xe8c0e6864d0ce2 0x96e318875d0742)) (q (w 0x17c41f283e3139d 0x6ac01c86070a4e 0x1df401a86d90d22 0xafe221869b0e3a) (w 0x96c15f83210e81 0xe8c1d0830f069a 0x18c43ae84df0182 0x1d02060c72f0c9a))) (q (q (w 0x1d741d183a1097e 0x64c1cf425b8c62 0x1d7412d899506ea 0x19c404286270c62) (w 0x3043bf864d039a 0x1df40c8877e8183 0x18c43ae850f0a12 0x64432a80c08323)) (q (w 0x21431386310eba 0x30632681cd0ce2 0xe8c34282bb12e9 0x5ac16d81db0a9a) (w 0x21431380c10eee 0x1d7432681cd0ce2 0x2f409740c18c62 0x14d42cd82270a8a))))) (q (q (q (q (w 0x4f602a813c825f 0x19c2060c61d0181 0x24404386270d06 0x304384861d0c9a) (w 0x159a060c6310eba 0x16241a4419181ee 0x12bc2bb419388f6 0x96e02f87fe839b)) (q (w 0x33436f81cd0df5 0xfac1f68338839b 0xafe114822d059e 0x10b20c1c1830ad9) (w 0xa0c13a43178752 0x1c00288b68673 0xbd427d400781fa 0x24dc28c8a0081fb))) (q (q (w 0x1d6c28b86fe85eb 0x7d417a43a98846 0xa921e5c0fd03e6 0x178c47a88130476) (w 0x1284430838f0592 0xf2a11dc0fd0956 0x146438143cb87e2 0x145c39f43e58eae)) (q (w 0x146438244238df6 0x8ec1da44558eb2 0xfc4071846a88f7 0x10d41f7896081c7) (w 0x284234825108d6 0x13ee3f2847a84a3 0x13f636785190d89 0x13ec1d4880d01f9)))) (q (q (q (w 0xfc407184c889f7 0x1d7428c870881c7 0x14f633b84fa8a2f 0x8ec1da82c90545) (w 0x17d441183a88477 0x8ec1c783a90656 0x8ee29e84fb01fa 0xcac1c782c912ad)) (q (w 0x208a2b6c47b09f6 0x26f42b6847b0a7a 0x13ec29e823b08f6 0x10d419283b48477) (w 0x13ee42b86fa88f7 0x8ec37c85190e4d 0x14e4159861e8a7b 0xd2417983950446))) (q (q (w 0x942e0815d0e72 0x274c07980f7085a 0x15fc2c585b50f3e 0x13c41e185ad0b4e) (w 0x3f426f84f709e6 0x14f413183a908a6 0xd22159c3b9074e 0x10b42df851b05ca)) (q (w 0x274c04e80f901e6 0x16b42d3858b0b6a 0x5e40c9439584c6 0xc5a0bcc4f105ca) (w 0x1eea079c0f901e6 0x3cc4e985bd0a56 0x137c27984f102f2 0x8d41ca878b04c6))))))))) (q (q (q (q (q (q (q (q (w 0x13cc27882b3043e 0xea422980fd09be 0x1c02079c3a70a7a 0x1eea0c9c7550a32) (w 0xb8c1a440f981f2 0x3e40bc80010ae2 0xf141e1800f0466 0x16a42c587890f16)) (q (w 0x16f42db85bb0a56 0x11941eb80f3080a 0xc9413d843508d2 0x13cc27883a7076a) (w 0x64c43083a901fa 0x145a000c53d04c6 0x21843fc8001093a 0xea423d84648003))) (q (q (w 0xefa007c0fd10c2 0x3a079c3730b96 0x115400080f304b2 0xea4430823b01fa) (w 0x13143ee400187ca 0xea443080fd0002 0x21841e584648003 0x43fb847b0752)) (q (w 0x127c1d4886101fa 0x146430f400190c2 0x14f411d803b0716 0x118426184ee801f) (w 0x21841d480fd07be 0xc6c1da40f38002 0x41d48861006e 0x1e40ba87f681f3)))) (q (q (q (w 0xe9c23a85d90a56 0x13bc22a82e10906 0x227c278826d0696 0x127428b82dd0516) (w 0x218407e83a90476 0xa6433c840a82eb 0x11541d3826301ee 0x13cc27887f706c6)) (q (w 0x47429e83a901fa 0x5c425784fc82f3 0x11dc04e80f10246 0x16d42ea840b080a) (w 0xe9c13182990af6 0x131c06a878508aa 0x7d427782f50906 0x1fe41da817903e6))) (q (q (w 0xfa41f285a502ea 0x127413d828b0a2e 0x13c407980f905ba 0x8ec07e84df09e6) (w 0x14f41d4845310c2 0x412983df0552 0x27407c800e813b 0x55c4d382f4801f)) (q (w 0xea443080fd02a2 0x119c2638380813b 0x3e416e828b013a 0xf7c129800f004a) (w 0x13dc43083a90002 0x13ea000c23b01fa 0xcac27d400f9212 0x204ec0010632))))) (q (q (q (q (w 0x14204ec09d104e 0xde41d04051836a 0x3e007800081e3 0x3f400783790ae5) (w 0x17d407e400f8002 0x3e000800f013a 0x276000809d0741 0x22f404e84bf09f5)) (q (w 0x407e800f08de 0x2764ca83a0801f 0x3c1c783210845 0xdf41cf40018002) (w 0xe3c2508422801f 0x3e61a185fa81e7 0x2184091c7ef0bf5 0x5c6079800101fa))) (q (q (w 0x407e81230769 0x60b884a101e6 0xa62079c231119d 0x269426440fd8552) (w 0x25c4068a0082e3 0xb640f9808082eb 0xa0c1e7827911aa 0x117c15184ef0f9e)) (q (w 0x5f41f783f10982 0x13220bcc4a104a2 0x125c0bc8193830e 0x20f427480e2836b) (w 0x11940da84a1086e 0x168a0bcc49f02f2 0x160c2ef882f018a 0x125407141b58b1e)))) (q (q (q (w 0x38e11e8005045e 0x22dc1c681b50049 0xa8c118827101c6 0x128c24e8001054a) (w 0x5e424f842f04d2 0x5e451188a50162 0x6d640c87ea81c7 0x9a40da843701c5)) (q (w 0x267426440e382f2 0xabc4c0417987e2 0x15420141b59402 0x7ce16382cd0f3a) (w 0x7cc0fac8eb0dfd 0x6d40c382030312 0x5e416682c9058e 0x7d20bcc4ed09d6))) (q (q (w 0xb240bc82050386 0xc2104179859a 0x9e4120851c836b 0x240ba87fe8387) (w 0x5d621b82cd015a 0xbac038879d0dfd 0x70c0ba800503a2 0x5c40c382c90582)) (q (w 0x4a427784370942 0x12840da8179059a 0x5c4094868c82e3 0x38e24f80e302f2) (w 0x4a62088281129d 0x38e07184b30aa5 0x11a20b8c5cd0a09 0x3fc10e4175859a)))))) (q (q (q (q (q (w 0x26a07fc10102b6 0x8740df87430a0e 0x340a0816b0e8a 0x1a141d1409b8102) (w 0x22439b82db03b6 0x20f433181cb0c7e 0x7ac2a6821d03da 0x1cda0bcc09b02d6)) (q (w 0x5e437d8095147e 0x6fe02a887a836b 0x6d40e1c63f0136 0x6d40f8803c836b) (w 0x21c0e1403d8136 0x5e437d803d0cc6 0x14244708034807b 0x50404dc18d0e8a))) (q (q (w 0xf601e873f001a 0xcc022414183d2 0x22439b891500ea 0x72c07486630c7e) (w 0x59443f821d03da 0xf40f58141107a 0x21c0df863e807b 0x50601e86fb0102)) (q (w 0x198c01e806f0101 0x2714006403d8282 0x18fc042866300de 0xf430d800300aa) (w 0x198c100809a8283 0x186c02b863f010a 0x15e3e4873f007a 0x156c33180850255)))) (q (q (q (w 0x15e01e861b00ae 0x50402b887b0019 0x26ec2cb8876801b 0x22c039866280af) (w 0x50400680810df6 0x11aa006c03d0c36 0x16e4282403d87da 0x142401c85fe80e7)) (q (w 0x204a040c4cd083a 0xd1a04dc8e7033e 0x33c09c412b86aa 0x5e608088d48283) (w 0x204a0dac44f0f85 0x15dc36141bf8496 0x135437e41c3819a 0xab42b841d18e12))) (q (q (w 0x12ac00641f18562 0x118c07083fc83e7 0x32070c49f07aa 0xfc1d041f580be) (w 0x81648b80008407 0x32039c0730815 0x13b413b42338646 0x250429a42358236)) (q (w 0x8f60bb85668477 0x90630481ab0c51 0xd8a071c26101c5 0xbec34642518b4a) (w 0x94e16384b506e6 0x3f62be80fd0741 0xe82134c4a11091 0x7dc14f426d86fa))))) (q (q (q (q (w 0x17740f781d10bee 0x25340ee80c109aa 0x177403a80c109aa 0x7761ef803e83a3) (w 0x9c632884cb0c99 0x28e2cb88950145 0x1d6a106c20d0399 0x1aca07dc0fb138e)) (q (w 0x40420941d383a6 0x9e60ac821c84ef 0x10cc0eb85110dd1 0x11cc4fa84fe83af) (w 0xcec2f3800c853f 0x63400c88b70052 0x6342bb42ad854e 0xace00b88028563))) (q (q (w 0x1f216cc0cd0056 0xb4086826f03f2 0x7344e582d90272 0x334159410d8416) (w 0x43409a802d026e 0x63450782ad0562 0xb42bb86a6805b 0xb6066818d0426)) (q (w 0x1a9c352807512c5 0x1a2a086c02d019a 0x4340e1820d09ee 0xb40e1410d805a) (w 0x25dc081886a805b 0x252a09cc06104be 0x21ac210420d82b2 0x174030825f0052)))) (q (q (q (w 0x1c8a02ec02d021a 0xb6016805d095e 0x10f202ec3090489 0x4360ff84910a1e) (w 0x32c443824583f6 0xab6042867284bf 0x12bc39f850f1055 0x21433742b18d16)) (q (w 0xb6604286748567 0x10f416ec5070d45 0x58442381f905c7 0xa8c0c2803f0706) (w 0x217416487e50742 0xac425184ad0d16 0x61642e8034807f 0xfe15887c9007d))) (q (q (w 0xb9630f85110c51 0xbae0ff81fb08f1 0xbd601a89f50f92 0xbee158803f13ea) (w 0xb2440685990741 0xac401f82fb0613 0x7fc0fd89ee807f 0xac601f82b10f92)) (q (w 0xd417dc5070e61 0xfc15887330946 0xac60ad821c807f 0x6de0f482dd036d) (w 0x19b40f78087064d 0x134c0ec853703ee 0x4fc3ac42dd8182 0x7bc19382e7011e))))))) (q (q (q (q (q (q (w 0x14dc0ec81f70cda 0x30426982dd0c92 0x7bc0478326827f 0x76429b81f70cda) (w 0x264a18bc0c109a6 0x4fc18b875906da 0xb7432481d905ce 0x3209fc0c109a6)) (q (w 0xb7609f81d9894e 0xb7a173c22d07d5 0xa7c00042df80ea 0x97e12f8000853f) (w 0x6d20e3c1c70001 0x137409541b58426 0xc5e06685748257 0x274a03dc4df00f5))) (q (q (w 0xd64155431b89b2 0x6de0f781b68557 0xbfa192c2c90e75 0x8a418342ff889e) (w 0xc9e075850c860f 0x17ca071c9f501c5 0x143c00a432b8a12 0x4460598110802b)) (q (w 0x4d21a4c2cb0545 0x6402e434b8202 0x71e0e380ca80bb 0x218dc4490635) (w 0x143c08a41b7836e 0xbfe10982fe822b 0xcaa040c43f0101 0x111400a432b887e)))) (q (q (q (w 0x4460a78110802b 0x1d820a7c39b0d61 0x4d401242b5856a 0x1c6426d86e086ab) (w 0x217c17a818486e7 0xfcc2364185806a 0xdb4257885085eb 0xe064158185006a)) (q (w 0x32c1c0827f0e85 0x1d121c5c185006a 0xe2c283838104fe 0xe2e0c280350196) (w 0xe36314850f0c49 0xb3c17b826104c9 0x20b2130c05b04fa 0x98412f89b70952))) (q (q (w 0x16c1cf81fb1232 0xe2c01a803f052a 0x1d4a02dc381030a 0x18a2132c7510a0e) (w 0x1f217bc62b0a0e 0xb8c0db8201004e 0x5ac024854d0232 0x61412f888705b6)) (q (w 0x7ec1fa411980b6 0xfc06b803b05ee 0x9212fc7c90232 0xbdc01d810f081a) (w 0x13dc01f825f03fe 0x26d4086425f8232 0x32c01d81fb004a 0x13dc08c825f071a))))) (q (q (q (q (w 0xd2086c035007e 0x46c23441198232 0x141c37a416182c2 0xab4327425f8de6) (w 0x141c16c86508703 0x2dc40381bd0702 0x7ac01a811905ee 0x214a05bc1fd03fe)) (q (w 0x3f208cc035095e 0x7841508559069a 0x13744f5826301ee 0x8440f7897d103e) (w 0x61408c81fb0d0e 0x4743e4810d00b6 0xfc05b80d708a2 0x19cc287866e807f))) (q (q (w 0x1bbc28786f280b7 0x143c2578742816f 0x128c01f89d5006a 0xfe190800c806b) (w 0x232206bc1ab0a4d 0x129c0e840fd819e 0xd244de8a28821b 0xe7208cc8470596)) (q (w 0x1ffa0c2c907063e 0x17c37d41bd80ee 0x1062150c52f0ffe 0xa4292833b07a2) (w 0xa8400c87ff0056 0x112c0c840198272 0x1b0c26b86d88273 0xa86250800c8323)))) (q (q (q (w 0xe0636f84d70e11 0x1b7200fc01f00a5 0xf7c12340538b26 0x134431b424785fa) (w 0x134431542fd8ca2 0x134433a438b8c26 0x1274134438f8cb6 0x208416b80a284d3)) (q (w 0x24444848a2a8147 0x5dc0d74395912a 0x66425385a4835f 0x934406419990e2) (w 0xc24126c0c31026 0x6ec21781be8737 0x6ea0dfc24d0736 0xc241b683790332))) (q (q (w 0x204c16282a48333 0x30e0df81990186 0x26540ccc9110019 0x204a0ddc37906ea) (w 0x2d40e58925003e 0x7e1bc837506fa 0xfe20dfc0350d95 0x1dca0e5c25508c6)) (q (w 0xf6c34f871f083e 0x11641db83d907ba 0x98c14c424d88b6 0x59400e804a84ab) (w 0x12e0b3803c803b 0x60e21789510305 0x19bc33985b10cd5 0xea601a85768737)))))) (q (q (q (q (q (w 0x19720a4c1490785 0x6ac0d98659006a 0x2544b341b38c5a 0x190c0478638876b) (w 0xed427a43b78c5a 0xec420c43b5876e 0xefe2cb83a08773 0x1c0c06281cd0329)) (q (w 0x128402c82d30956 0x1bf2169c4af0d8a 0x734000835300f2 0x154416943538e12) (w 0x1c0c22784a706a6 0x31411d42d38956 0x113c0e680010702 0xb4c36f81770e06))) (q (q (w 0x129c25786c50e12 0x2f411342d38956 0x9643f240bd8b36 0x3212cc3f707f6) (w 0x142c2a54353895e 0x167a1c0c0010a22 0x12ac33543cb80ee 0x6c40b143cf8882)) (q (w 0x6040554163835a 0x138c20e842b072e 0x12e406c83e306be 0x197c32986690b62) (w 0x17c42f0835b090a 0x143c2a7888d0072 0x286c32c40ab8996 0x138c32e842b006a)))) (q (q (q (w 0x2ac1898a1902c6 0x194c33480390be2 0x1214265850f0cbe 0x12ac33140ab86b6) (w 0x2ac06cc4410cd6 0xe9425582ee8157 0x17f43da82e108ea 0x10fc2f086610cda)) (q (w 0xe6c29084bd0886 0x11bc26f850f08a6 0xe4c33984850996 0x137c1a681b90156) (w 0x1722055c6670ce6 0x58e3398663079e 0xd5c1cb40ab8156 0x12e411c81ad0cca))) (q (q (w 0xc3c49283230a42 0x204271866d073e 0xd34237865f0ca6 0x143c01c85f10bc2) (w 0x132c24280ab02c6 0x8e433240818ce6 0x10741cb866d06ae 0x684271865f0ca6)) (q (w 0x249419185210972 0xd34237839f061e 0x143c01c85f10bc2 0xd432c84cb090a) (w 0x58c05580810cba 0x25fc29040818ce6 0x2ac33980810366 0x20606c8163069a))))) (q (q (q (q (w 0x1522055c05f0b89 0x15da06cc05f11ee 0xaa4084416386a6 0x58c1a987c68213) (w 0xd42814163839a 0x200a0d0c1630303 0x33402f833b0206 0xea40f9800d006a)) (q (w 0x320d6c1630342 0x6ce10e81b18a76 0xd1a0dcc21d02c5 0x171c2c281f901a2) (w 0x25f430982b90732 0x4ec0a9814d02b2 0x58c267833d0372 0x6b437682630342))) (q (q (w 0x1bba068c02d019a 0x58c0d080d10562 0xd42bb81b1019a 0x7ac44840d182c6) (w 0x7ac07589788343 0x6860d0821d0a9a 0x8742a680eb0879 0x9fc400891081d7)) (q (w 0x11140b881a2835b 0x67405e81948363 0x1544097813b043a 0x244c43b40bd8a6a) (w 0x183446c412f9376 0x80e10187e48373 0x2224153840f01c1 0x262c12180cf0282)))) (q (q (q (w 0x3860ee8236819f 0x1a4a0a0c45f0269 0x9ac31e42378452 0x1eb42f685788473) (w 0x14b4016850f0a0a 0xc8432783190c7a 0x106c24285428487 0x111c1b289070ca2)) (q (w 0x92135c6470c9e 0x93409d811f0266 0x3b408580bb0492 0x1cc1e28579080a) (w 0x171c3d685b90292 0x1414244848704ba 0xf642d882430072 0xe9c135864b0a1e))) (q (q (w 0x111c25380c1027e 0xc7c18786450c8e 0x242413d83210c9e 0xc6431e852d005a) (w 0xc7c433410b8c92 0xc64296810b047e 0x18f429682390c7a 0x1e4320410b8632)) (q (w 0x16c406680d10c6e 0x14a43288271090a 0xc3c253864f0182 0xc843238319063e) (w 0xc1c218818481a3 0xc84068864b104e 0x34625583191212 0x18dc10583a90c71)))))))) (q (q (q (q (q (q (q (w 0x4ce4d7811f819a 0x1944409814f0741 0xc3c09985b1090a 0xc84327864b063e) (w 0x191c25380c1027e 0x13920a4c0d10956 0x11dc0b980bf05e6 0x17c444684b91162)) (q (w 0xe42a784710bc2 0x8dc3288507090a 0x18ec31780c1074e 0x334327864704f6) (w 0x209c31b88a9094e 0x112425581490632 0x242406886490216 0x15ba05fc30f0642))) (q (q (w 0x52441383210956 0x82c293414f8632 0x18e4257863500a2 0x141c32484cd0892) (w 0xc420b9c64f0ca2 0x4ec0ad86330076 0x11b20c2c0350c6a 0xf5c304818511ba)) (q (w 0x17c40ce84b906a2 0xea401c85270bc2 0x42c224830f02e6 0x52441384ab0c8e) (w 0x192426680bf0632 0x53c328850701a2 0x30205fc3210c9e 0x42e24280d1894e)))) (q (q (q (w 0x193c0a78651017e 0x42c32740bf8642 0x53e3f2863c8293 0xe7c32885070bad) (w 0x133405f80390be2 0x191c32484470292 0x4cc328864f0a0e 0xe420d85fe8267)) (q (w 0x3041388277090a 0x194428384a70762 0x5262578635023e 0xa64076825d0771) (w 0xb6c304803b05fe 0xc941ce863d0552 0x47c282857d017e 0x2004164812882e7))) (q (q (w 0x3b40da813b08d2 0xd34270841b0826 0xe42a285f102e6 0x129c1d882710a6a) (w 0x47c32786510a0e 0x18cc25786350253 0x1944085864f0292 0x11340a741498c9e)) (q (w 0x191c05f81330292 0x52605f87e48267 0x1443e983c10975 0x53e31a864f0c72) (w 0x53c0ad89391415 0x1784446802508ee 0xe42a781290aa2 0x52431e844d0a6a))))) (q (q (q (q (w 0x141c25380c102ee 0x18d4066864f0ca2 0x4cc31b82fd0c8e 0x17c42eb839e8253) (w 0x4a432484470072 0x193c3288507017e 0x18dc06682fd0c8e 0x193c328810b0266)) (q (w 0x48c25584a1095e 0x12bc31a410b817e 0x1d42a4411f823e 0x110425586468253) (w 0x18d425880d08267 0x4cc09486370002 0x4a6030810b0c96 0x194422185c90181))) (q (q (w 0xd34409863d094e 0x2fc1a1839f1452 0x4ce085864b023e 0xa1431981470029) (w 0x192425586470b4a 0x30413884850656 0x42c25386510c96 0xaa41cf834d023e)) (q (w 0x193c09986090746 0x128409481ef017e 0x19040d78650802b 0x18b41cf89131026) (w 0x18d405f822b1196 0x5431b8129006a 0x92099c4a10c9e 0x51c0f180dd12e2)))) (q (q (q (w 0x8742a6860903aa 0x14ac0bb8133132a 0x18d408f87970a6a 0x116c09d8129006a) (w 0x129c06082e90b8e 0xaa41ec80150c6e 0x143c25586470882 0x42c32584a10c9e)) (q (w 0x29200ac0bf0746 0x1b44f2410b80da 0x85408fc3b70c7e 0x193c4fa864a8253) (w 0x4ce32885110a2a 0x192431985110271 0x128423f80db0c9e 0x3040bb84ab0762))) (q (q (w 0xa401a86350c86 0x4ca06dc0750c6e 0x129c06d41338a16 0x17c2a080750bca) (w 0x36e4f181290c72 0x22e2099c1330c85 0x75c4fa856b0a2a 0x14541c041498b86)) (q (w 0x48c25f827e829f 0x53c3ac8173801a 0xc241308122830b 0x614414412386da) (w 0x47415084330a0e 0x6143b741af8ede 0x7ac0f489ea830b 0x1dd4283877313fa)))))) (q (q (q (q (q (w 0x43b781af030a 0x114c1508438830b 0x142c4144185830a 0x47400081490dd2) (w 0x24d20a4c18501ee 0x5cc05b41af806a 0x7bc150818501ee 0x141c15641d78002)) (q (w 0x11a40b582f705b2 0x209c13f837b051e 0x2fc18c80cb1212 0x75c00083210646) (w 0xbec39940bf801a 0x13240e583a28457 0x72e000821d0936 0x8de00081eb036d))) (q (q (w 0x128411b81670661 0x7ac00688ad0876 0x2fe05f81d70002 0x2fc11bc2a10195) (w 0xa8412f40bf83ae 0x61407b81d7017e 0x280428586a2817f 0x27d44fe818583d2)) (q (w 0x21720ebc00103d6 0x75e00081d703de 0x5240eb81ef0579 0x1b6a05fc001017e) (w 0x401a86d70a1e 0x1d5c285876c8293 0x40f5818483af 0x4ce0998000830b)))) (q (q (q (w 0x1b720a7c14f0eb1 0x401a86cf0a16 0x1b7428386da8473 0xf1c48684088487) (w 0xe841bc801c8493 0x29a126c001132a 0x90a053c001006a 0x29a121c001006a)) (q (w 0x144437940a783ca 0x142c37a41e58dd2 0x27f442e42618dd2 0x257c480426b8002) (w 0x155c40d87f1036a 0x13c40bb81e30ab2 0x22f4138c0c50002 0x98411c885d017e))) (q (q (w 0x75a0c2c26b030a 0x61642e8185093e 0xcdc2a6886505c5 0x75e1de80010d6a) (w 0xd40ea888b1125 0x75c0c382a10002 0x23620c3c001043a 0x141c3b541d783ba)) (q (w 0x6dc41d81dd8eda 0x28120dbc00103d6 0x7a40db89fd093e 0x20dbc00103d6) (w 0x75c3f242398a9a 0x11b41f88a0483af 0x19ac20d82a903fa 0xec155818f04aa))))) (q (q (q (q (w 0x16e411c81d70e52 0x1d240f185590afa 0x1b4c3b281b902ee 0x127c3b686210dd6) (w 0xd427984f1117a 0x61c0db80bf0002 0x3ac00041b9830a 0x99409782d481d7)) (q (w 0x3ac0fe86730556 0x97c05f80350456 0x147c0c28001036e 0x6e42838773030e) (w 0x3ac164820281d7 0x155414c40eb830a 0x216413181e10076 0x4bc0b082650552))) (q (q (w 0x13c42a682d505c6 0x114c000803509e6 0x7f4171412f84be 0x3ac3ba812f03f2) (w 0x6e417b81dd1076 0x2fc0008187036e 0x9fc00640eb830a 0x5860c28327025f)) (q (w 0xb6c17185ef0019 0x46c5104187830a 0x6140758239030e 0x40b0821c830f) (w 0x61c0c280eb05b6 0x1dd4283877281d7 0x96449383a082c3 0x76406041878592)))) (q (q (q (w 0x6e618d83a7036f 0x4bc400836b0331 0x61c11581b904ca 0x7740da853f0b6a) (w 0x2fc0c2813b02ce 0x58400080eb0486 0x1ce413241878542 0x161c097834d1226)) (q (w 0x13cc01d812d0a7e 0xbdc05f813b09ee 0x58400080eb02d6 0x6140c383670542) (w 0x1f9435d83a081d7 0xa84075822b0592 0x4b60b980eb830a 0xa9412e82310491))) (q (q (w 0x106c43a80c50546 0x11ac234804b07ae 0x53c05f84f309e2 0xd407589f510c6) (w 0x40b3812d053e 0x83c46181e28097 0x4be27984f102ee 0x4bc060849309dd)) (q (w 0x7bc43a884503ca 0x218c1eb83ed08ba 0x586000803513ea 0x7bc0f285cf036d) (w 0x3ac4fa8863029e 0x106c0968001006a 0x1ad409981ab10ea 0x584233803510c6))))))) (q (q (q (w 0xb044fa822f0a22 0x3ac0a7804b058e 0x59c096829f017e 0x22ea025c1f30002) (w 0x16e44344133877a 0x78c1eb855908ce 0x13c41d38177025e 0x6dc000816709e6)) (q (w 0x27d401a8863029e 0x7bc0f241618002 0x4cc43a8a0702c2 0x4b405f80350096) (w 0x12e00080eb13ea 0x12c099c2eb0001 0x407589f5025a 0x27d409681328097))) (w 0x37a0b0c0eb0002 0x11a425a830105f2 0xd425384a5046a 0x37e000816713ea)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(2,98967590600839),(3,1085496714893582504),(4,79174099320848),(6,214),(7,139103322177693),(9,109962371203209),(10,123709487775768),(12,1058459724771876928),(13,109413622153383),(14,7822356348138482376849),(15,9335065932722179743897),(18,11677450286),(22,639039),(26,1581239),(27,132505379938449),(28,1860057023036375102),(30,1085494517749383337),(31,16711950553),(37,8892384606795745312815),(40,1116998272919207993),(41,1135009372893569078),(43,132506251927705),(45,1117024659453255708),(46,15436816583),(57,316949526353321231821270663210),(61,133049900572795),(64,74959156763271189135605788),(65,995414277253963912),(77,139103321661585),(78,123709823811729),(79,2028404386284037923462673126735878),(80,1139543212648169648),(81,136904298438801),(82,11476746374),(83,1466497),(84,15234842758),(85,136353871380600),(86,11342528646),(87,11610964102),(88,12147835014),(91,1117024661466521658),(92,1950092727270432806),(94,262719257385623401127418973071407218810894),(95,128651517878315),(96,1982578),(97,1139537164663234671),(99,8855274904080005603375),(101,138555110064257),(102,516155),(103,1058472919918043271),(104,1761394),(105,1892466),(107,2596450523211285630464298385334297),(108,118207164792929),(109,123159731961880),(111,5132051341429380015489488445055105),(112,1085491220086915229),(113,9335174030111171772494),(117,1135039612953042991),(120,139103322112205),(121,1044962122310148135),(124,139103322177681),(125,1080987069696835665),(126,8634116660276319305863),(127,1085496715766096047),(130,102266259734699),(131,8634112156677162000518),(132,132498466873425),(133,11476902022),(134,14631493755),(136,788225052747374726),(137,8670987648569691291822),(138,36876702119275416187813944),(139,9298240006266692165771),(140,9298172442926432616593),(143,123158188458008),(144,1950121864529903671),(145,139104395993307),(146,1116971880478384153),(148,123155503390744),(149,12765583798203610259485),(150,1085496168157290543),(151,2616715597422704183514285128106022),(153,1139547060200341633),(156,4722915980852016332847),(158,68010047175517434285293712),(159,16242262139),(160,1085497817961980074),(164,136355549028406),(167,128657893892202),(176,1085496164332085295),(177,1572927),(180,1085494517682217105),(182,1080963428250927248),(183,123709488234649),(184,1661898639432073278),(186,1085497266461343889),(188,9335137998015013806255),(189,11289920813158069854226),(190,2040035),(192,12953436223),(193,76473524293741836055969961),(199,109411771653779054783848495),(200,1089973376619864118),(201,1121530463204868277),(205,1094495670428688586),(207,123708548259985),(208,76171219020313594237943983),(209,500916415749506919409726149589796422803490),(212,9298240005718076661856),(214,1085491219953017036),(215,8043744292572977397912),(216,11693407061300033432550324987017126742634235551778),(217,12953452607),(218,11142297321521979711530),(219,114),(221,139103322218641),(222,120409409241152),(223,14362878006),(224,123157852766304),(225,12214329398),(227,1135039059909247105),(228,123154295685178),(229,5050919223809816717704540844261505),(230,12885426239),(232,16242131067),(233,1008901984512835630),(236,243),(237,132506252443793),(239,172631513325618),(241,1414197357163462698),(242,1117015865373499450),(248,123314603015258981840576578),(249,231),(250,135),(258,12349448321),(260,1053965470590263392),(262,106114617319563),(264,124806650757288),(267,114852565094406983399596124),(269,1035911486843437153),(275,576527829895176234),(281,15101272217),(282,15906717917),(283,16913399937),(285,38690127728652166283804710),(286,38690127751196552968200234),(288,9150269686871960772624),(290,9335169525958969720961),(291,1085495068377948360),(293,132506990485703),(294,9335065927772766609537),(295,123158188458128),(296,76473487400253688972263598),(297,9335137998014544224463),(300,9150634525732053311656),(301,118210386018368),(307,126457662529583),(308,16711630971),(310,139103322112157),(312,38992100897611944984698922),(313,1053965470993154154),(315,1062978719843836079),(316,106115221545105),(318,132506252443860),(319,132506252443863),(326,6494028618853308776584),(331,12322920481182758551622),(333,12322920481182758518798),(334,12322920480632667160590),(335,1085490669324083278),(336,249),(343,139103053611165),(344,132504104665263),(345,1080949679992283153),(346,1135035763991208032),(347,9150287705671201398812),(349,114361021866129),(350,138554573062273),(351,76473708761182573151494313),(361,118210385412143),(362,623996740321928747607938793624),(364,1134992876326035473),(366,1917051),(367,12550455324),(369,9298276004824792498305),(370,1117015862554927120),(371,1085496718383653069),(374,1053955575388168256),(378,8892393607402762928297),(386,1035941176878686272),(387,1117025214175879373),(390,13356155032),(392,38690127697123120131727374),(395,3947868971642804027406),(398,119309226336310),(406,136349979033720),(407,136903761952921),(409,1053968769527701568),(411,136902151110809),(412,995415378242396298),(413,1035927981598785670),(415,9335119977565700087904),(416,119859250954375),(417,123709555286161),(418,1558296054712647739),(420,123708951314577),(421,129205167063215),(423,36876406899306595483246654),(424,132504104665233),(426,96768432259118),(430,73148720008360226878767308),(433,9335137998015013798062),(440,1139544312226996437),(441,128655343706179),(447,9298240006267967611082),(449,121510599155912),(450,1135030266232520860),(451,131955220668463),(453,1135009370343432208),(454,1117024658647949328),(455,1135009371148738588),(458,123709487816849),(469,869296443176206390),(470,1094504467595583690),(471,16242262243),(473,1085484072322023622),(474,123158188490904),(476,129207046324394),(477,1693423836756484184),(479,123709018407069),(485,120406993322012),(486,819750797277257782),(489,10268786742),(495,14832836817),(496,138553096355963),(499,129206509478033),(512,96718788444595699803684911),(530,1117024662808698958),(531,1058460275534569670),(532,1085496716705276043),(542,1116991675178483832),(568,316949526574718196101484789822),(574,1117015867520983130),(576,102816552108086),(583,810742502202245148),(588,1117024664419311718),(600,576523981604479031),(603,517290344804090521748420257034299343577136),(607,1139534415615697111),(641,12215238719),(642,1909596618937450558),(649,9298276038911934242894),(656,37783396492997435614281784),(657,38690127728652166350954546),(660,76473708765686172778922184),(661,3547451),(662,123709286916303),(663,13893157003),(665,3350817),(666,1945625415956414526),(669,14429921343),(674,3547439),(675,3186995),(676,14429536280),(678,12953493680),(679,1891582220427968574),(680,3547447),(686,1085497268072095913),(687,9262121027),(689,1927611017446932542),(690,3547457),(692,1085497268139204777),(699,12550848575),(700,13208413754460270772294),(702,3481935),(703,3514703),(704,38689684925745548155641903),(705,126453099315302),(709,3514715),(710,6494010602255776055430),(712,4612194984016132833342),(714,1711436585461702748),(715,123709890822301),(717,576527829895176242),(718,131950657454192),(719,85771169087516),(720,138554706968699),(722,16242229475),(724,3449191),(725,62871522186868501603516555),(729,123155839500384),(732,3481963),(738,136348703965304),(740,4612231017211601059902),(742,3481969),(744,132502896590993),(745,37783101309046415067316241),(746,3416435),(749,1080969473886650465),(751,128652122570858),(755,127008023109834),(757,71032730812578761746538634),(764,576519580135342127),(768,4612194984014522073136),(769,7121262966551994310710),(770,316949526353118542348436193318),(775,9187347845152077373612),(811,6863008549519725232191),(830,118209714929718),(832,981886985562972214),(836,9335137998015349399721),(839,123159731847264),(846,132506721984685),(849,1135006073687965820),(852,136904298856652),(858,106114684625049),(860,11812593837),(861,121510599196879),(862,1049465718582927530),(863,85772108693569),(882,1139534415212961996),(901,837755296490397713),(967,131956831797359),(968,3383655),(970,869297544634892342),(974,85772108693601),(979,869296444452053046),(981,6641602578040793268321),(982,3481959),(984,101716638163113),(988,119311240405195),(991,1013428676367556761),(992,129205167055014),(997,927827295346630734),(1000,932354533937168400),(1005,1080949682677350497),(1006,1139543212648366288),(1007,13872496542762679066649),(1008,9187491964736656015496),(1010,132506252411087),(1011,123709756219537),(1016,3449143),(1021,119856029548634),(1022,138547727220860),(1023,105562378387520),(1025,102263843504186),(1026,1135009372759793820),(1029,123709756735695),(1031,1040449725382910154),(1032,139103322103961),(1033,139103322218696),(1035,123709823746201),(1037,3481903),(1039,76473450479738993033724076),(1043,132506252378321),(1047,100064820248630),(1052,8301854572422441320502),(1056,126456052441227),(1058,8486511180284925698087),(1059,1135030815786868892),(1063,549471593823617062),(1070,138555109933185),(1071,136355549806721),(1073,1117015865105063990),(1078,927847088032440384),(1081,113258959781966),(1082,1117019166458519654),(1083,132506252443801),(1084,1396179110363332663),(1086,1053965469784858720),(1089,9150670557827942441133),(1092,127007553347719),(1094,3449203),(1095,11745443879),(1101,1135009373095297180),(1107,3121529),(1109,981886983012835344),(1110,15101264077),(1115,11745181830),(1118,2039922),(1129,129206576603275),(1131,108202919603130169624551471),(1133,123160000913504),(1138,111830139837875022511693879),(1142,128655344132262),(1155,9150670557827942711496),(1156,123709622509772),(1159,123708951339206),(1160,123709488234700),(1161,123709890977992),(1167,123709823754385),(1170,123709622419609),(1174,106115221495953),(1176,1085497266998477000),(1178,8043744288724418265240),(1195,15101239504),(1196,1139544861982859464),(1197,129758144053323),(1204,111225898279992691517685777),(1206,1020120927506570785450281861200),(1207,8855306451275415355536),(1212,810744701695393960),(1221,127005405601927),(1222,12550791302),(1224,1058470170803527855),(1231,12416573609),(1245,132506252288153),(1248,123709823836367),(1254,106114684674217),(1269,1053941280395296874),(1274,139104932995265),(1280,1008905284121591904),(1290,9335137998013805895825),(1295,129204428857483),(1296,1085497267669303441),(1298,123709018439833),(1299,1085496716705767594),(1302,123709554925713),(1310,132506252345520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7bc062812f03c9 0x15a42ae83d710ea 0x44fa803510c6 0x37c060814f046a) (w 0x4b414f804b02c2 0x12e05f80a701d6 0x401a827110c5 0x7942ae8875036e)) (q (w 0x3ac4fa80bf03de 0x3cc14d40a78002 0x1dc14640df862e 0xec172821d01d2) (w 0xfb401e82a901be 0x63c1d3847d10ea 0x15642be85b9080e 0x8040f2817703c6))) (q (q (w 0x218c27984f103de 0x59c059803513ea 0x76406083af0002 0x12c05f80a70836) (w 0x27d409980eb029e 0xbd201ec0eb0002 0xdd411a8813104e 0x3ac0b08167007a)) (q (w 0x9fc0d7404b8002 0xf400081670d6a 0x410081ef02c2 0xf409180eb0096) (w 0x7cc24c403d81d6 0x1092025c131018a 0xf5401d830d1022 0x12640b280e7071a)))) (q (q (q (w 0x67405d80c5043a 0x155c3f88879032e 0xd427b84f103c6 0x5dc23783af017e) (w 0x5240db81ef016e 0xf4150885f0002 0x156440d804a814f 0x52405f84f709e6)) (q (w 0x78c053803d0542 0x2dc0bb80bf09e2 0x5240db800103de 0x2025c03d0542) (w 0xa8402580a7848a 0xfc065404b807a 0x12c11b40bf857a 0x127c0e5403d807a))) (q (q (w 0x37e00a800c8097 0xb24253846106b9 0x9fc18381ad1222 0xf400684ab0196) (w 0x39e15080010a9a 0x2075c50f0c95 0x2882073c0e703f6 0x29a079c00102d6)) (q (w 0x7bc40f41238542 0xf408e80010422 0x409181ff025b 0x814171412f81ce) (w 0xd407381d5025e 0xce2073c2a10002 0x9fc0d683b90056 0x79c51e82c9059e))))) (q (q (q (q (w 0x3413f80e1040e 0x59c01e80b3016a 0x407382a10196 0x2d6075864e8167) (w 0x16c05a80850719 0x2cc34482a10402 0x16e000803d01ce 0xe7c05ac9090019)) (q (w 0x16c126822d06ea 0x6da02dc0b301ce 0x314278884f02ee 0x2dc0a4805b0932) (w 0x2cc150800103de 0x60c0f78250816f 0x2cc02d80b7057e 0x47400082a101ce))) (q (q (w 0x8cc1cf405b807a 0x32c000801f0167 0x29c065401f80b6 0x1534171401f803e) (w 0x451287bf08c2 0x59c35a40a7924a 0xb8c0e2813c816f 0x8bc07983030002)) (q (w 0x2dc0538877124a 0x4b2053c0011376 0xb9c34e80a703f6 0x7cc01e89bb07f6) (w 0x402d801f016e 0x95c0088020803f 0xe7c1d180830086 0x73c19a83370f7e)))) (q (q (q (w 0x46000805b003e 0x217400086890265 0x44150885f007a 0x40f78362803f) (w 0x217442f803d023a 0x1692008c0110542 0x4600f801103b2 0x940ff89cd12f1)) (q (w 0x40fd84f70022 0x56c0a98122803f 0x13dc0088025003e 0xac4065401f8002) (w 0x427b8011004a 0x940ad87b1003e 0x32c00084f70022 0x46c1714021803e))) (q (q (w 0x220a01ec021003e 0xf4087869d0d7a 0x40ad854d05c6 0x44012801f0196) (w 0xe7a010c02109ee 0xf6010849d0096 0x2fa01fc03f0579 0x5340e3803d003e)) (q (w 0x940ad82bd02a6 0x7c00084f70022 0x13dc00883548097 0x54c01e404b8096) (w 0x9408781c7043a 0x12c00084f70022 0x183a01ec01f057a 0x12c010821d021e)))))) (q (q (q (q (q (w 0x44012800102b6 0x4601e800189ee 0x8400f8001007d 0x4620080018022) (w 0x4221817108b5 0x8602c800c803f 0x8f40bb81270475 0x1b3a01ec0010426)) (q (w 0xd841a7403f8112 0x1b5c32c86dd0d9e 0x410c404b8d92 0x20e00084ba80b7) (w 0x115a053c00109cd 0x427140b78002 0x32e00084e4817f 0x148a070c46f0b49))) (q (q (w 0x401c40e78002 0x3ae00085348073 0x158a079c0010a9d 0x4282410f8002) (w 0x49e1b880c08247 0x14a2096c3ad0181 0x42c0412f88de 0x4ce00084708263)) (q (w 0x166a09ec00112d1 0x42fc41498002 0x5860008604829f 0xc420b8c0010775) (w 0x411341738002 0x61600084b08307 0x1ea0c3c46f0b41 0x66c060407b88de)))) (q (q (q (w 0x63e23785128183 0x742039c00100e5 0x11bc09f419988de 0x6462378190827f) (w 0x35a09cc0010271 0x40d840d78002 0x2f600080bc8337 0x732000c001096d)) (q (w 0x56c0d041af8416 0x6c602f898c8343 0xcea07ec0fd0ffd 0x92001c0030206) (w 0x4a2081c5010896 0x17c2d94129812a 0x4e60bb81388373 0x71e006806d0cf9))) (q (q (w 0x19620e5c06d07a5 0x19c10e41cd8112 0x18d4362861102d6 0x224047808d0dae) (w 0x19e18781c3069e 0xde425f89251269 0x1b2403386cf06da 0x19e1a681910cb2)) (q (w 0x1b7403383df0d75 0x70c1a686db0b92 0xfc31a4067863a 0x196403383290642) (w 0x19e02f8480807f 0x646042891f0c21 0x8b41148321025d 0x196401f8190825f))))) (q (q (q (q (w 0xc8c00a890900ce 0x19e0e686ce807f 0xd842e4403f807e 0xfc02c8634839b) (w 0x73e03b882e807f 0x18420e8c63500aa 0xfc006409b8136 0x75e18c800c807f)) (q (w 0x4da01fc1c7007d 0x19620aac0c902aa 0x19a0ecc6c50402 0x762033c2af1026) (w 0x6fa0ecc0950112 0x1b143088343097e 0xdf432c8087010a 0x18d403381d90d9e))) (q (q (w 0x8740fd860280cf 0x1b3a0dfc1ff0f4e 0x22e047808b0136 0x1b4a033c02100cd) (w 0x6fc362408f822a 0x22e0e586590116 0x1b3c07c891f0169 0x18d403386590112)) (q (w 0x34c047409b8116 0x1b6c02886d70d02 0x7dc187803f00e2 0x1b3c00780a303b6) (w 0x70c10086c5012a 0x26c045863500ce 0xf6406986d28117 0x52c340801f011f)))) (q (q (q (w 0xfc36b86db00e2 0x15c19a81f70552 0x18d41d0800f1072 0x1b1404b80910d9e) (w 0x19c26f81c30402 0x1b3a00fc08b0c22 0x21404686350166 0x22c308801f0cb2)) (q (w 0x23c2c8401f80ce 0x15e00f86dd0386 0x14c26780790d99 0x15c36a40538dba) (w 0x25b41ec86d3025a 0xcd436d80530072 0xaa414582810dae 0xc3c18e803f0c6a))) (q (q (w 0x22b40c883a104fa 0x1964116801f0386 0x1b544ad813080a7 0x29c2ca86c30836) (w 0x1b5c3ca86a5020a 0x8741a8892d02b2 0x23430883610f4e 0x17c436780890c6a)) (q (w 0x7c36e84cf0072 0x97409540578386 0x7ac08d86c30526 0x43c2c580570062) (w 0x1b3c04686110386 0x15e00f86dd099e 0xd440ac83cd0dad 0xc40244067843a))))))) (q (q (q (q (q (q (w 0x19c0e287a70c06 0x73c36680570063 0x18d4046861100aa 0x196402986cf0112) (w 0x1b2c0e680d080af 0x1b740e183370db6 0x1b3c0448635003e 0x1e9c0c4806a80cf)) (q (w 0x19c0af86030086 0x1b5c221804b061e 0x15c16180370d92 0x1540e786cd099e) (w 0x22404686350c22 0x70c11680530d9e 0xde32c801f0dba 0x1b3c04e81d7073d))) (q (q (w 0x196401086350112 0x18d440b86ce8097 0x12c3088085011a 0x74201bc0370cb2) (w 0x7c36783850112 0x1f82025c659006e 0x1aa029c3370086 0x10e0af80430f4e)) (q (w 0xd14246804f02f5 0xeac06585c90292 0x14c36d8043043a 0xe408785f10b16) (w 0xb6c18186d70886 0x70c5128925045e 0x1b34267819f069a 0x1b2400f86dd0fce)))) (q (q (q (w 0x19404c85310a8e 0x10e10a83910082 0x13610e80690099 0x32c24581f10335) (w 0x56436b817f0d4a 0x13409d816b0c06 0xcd401c86db0be2 0xa2414888ad0062)) (q (w 0x14cc26786c90086 0x1f9c04c86cd0232 0x1b1c33d86d100ca 0x85400f86dd0386) (w 0x12c1c88037069a 0xfc0db40318082 0x1b2a01fc04b115a 0x1b5c22185c901a2))) (q (q (w 0x70c1c4895705b6 0xdc1a6801f0dba 0xa8436d803f0096 0xb5c00e40418d92) (w 0x10200ec91306d2 0xa840ea801d0232 0xdc00f821d0a9a 0x7601f80310096)) (q (w 0xbc44ab82a90335 0x19ec3668389099e 0x7c36e81c30d8e 0x4ec01f804b006e) (w 0x180c0bf816b0dae 0x1b6c00e81590d4a 0xd0c18f800c8083 0x12c01b80411226))))) (q (q (q (q (w 0x18c48983408083 0x1aa425081e905ae 0xfc00e86030082 0x7602580370062) (w 0x214018c0210c69 0x7632c801d0c22 0x7436280870061 0x3a410e401d8cb2)) (q (w 0x760e3801c8063 0x165c1bd82c51221 0x6c400640379382 0x34036825a807f) (w 0x10404a81b88083 0xdf40068201023e 0x185405a83428083 0x197431c8813010a))) (q (q (w 0x10e02083b506f2 0x10c35f80b501f1 0x10e02083b506f2 0x12e066817701cd) (w 0x30c12081ef0c26 0x21400684ab0942 0x6640218035003e 0x12c32d404d86da)) (q (w 0x30c33981ef0356 0xd400f84ab0942 0x1041b681990086 0x37c0dd800d009a) (w 0xc601880448097 0x9c0fd87ab02ca 0x2240ff805f0b3e 0x1160218041001a)))) (q (q (q (w 0x105c19f803d0179 0x7c0e981390eb2 0x33438a8755006a 0x7c0ac8134803f) (w 0x1a3c01580290392 0x3402f88db0332 0x10c020804b008a 0x7c06d800c803f)) (q (w 0x214333401f8096 0x7c3ce861f0c86 0x8400fc0410096 0xf60fd8a008043) (w 0x4a020c88d01e5 0x163414680330452 0x4e4c581370222 0x10e075856500b5))) (q (q (w 0x287c09a810b0025 0x4e0ac81551316 0x32022c0771005 0x7f44bc404b81b2) (w 0x8a42cb827c809b 0x7cc422404f845a 0x9443e80f702c2 0x8243ac813b02b6)) (q (w 0x14e3748035019a 0x1d640db8177029d 0xd436780cd004a 0x153435c8a0080af) (w 0x1ba402b899f00ae 0x14e029821d00a6 0x1fc447680bb0329 0x3343ad843f01e6)))))) (q (q (q (q (q (w 0x1d6410486e900a6 0xfe01f80350d9e 0x7fc10e81530079 0x201ec03f033a) (w 0x17c40ce821d0276 0x6a421f80390b8e 0xad43b087590eb6 0x601f875f007a)) (q (w 0x14e01e81a100a5 0x15e06685770dd1 0xd402b80530001 0x127c02e84c88003) (w 0xaa41eb818b054a 0x180405b80fb1402 0x4ec0a98159029a 0xe42e38001043a))) (q (q (w 0x1d6c0d4843f00ae 0xf43b082b500a6 0xd43ac803f033a 0xf60f781a08003) (w 0x1c4201fc18b0325 0x3b409a40538956 0x894110837300e6 0x239202bc44907fe)) (q (w 0x176111822509ae 0x1762031c0d10e21 0x18c033c05d0242 0xa9400d87c080d3) (w 0x55c19e80030bd6 0x38413b814108d6 0x1b84080805300c6 0x10a001c18d00d2)))) (q (q (q (w 0x1c4c137870f089a 0x4ec0ad86f70006 0x504390846b0996 0x4044c8827702f2) (w 0x38438b80690dc2 0xd2a001c05300c6 0x6e070827708c2 0xc00d80670dc1)) (q (w 0x16ba001c05300c6 0x87c11283c90172 0xc355844f018a 0x185a001c0530e2e) (w 0x7bc0ba86f70286 0x1c4a033c13b085e 0x19c39084cf00f2 0x1eb42a28123036a))) (q (q (w 0x113c06283c90b5e 0x14c38b8225043e 0x1a6250871080cf 0x1bdc035c1a70e3e) (w 0x1aac045c34b02b6 0x4ca033c00300ce 0x22f4002848300f6 0x18ec197803f0992)) (q (w 0x1bdc0d381a50e3e 0x5440ad81570862 0x1f7423584650e42 0xc0ce8223044a) (w 0x69c0be871e800b 0x5040ad82770dee 0x34201fc101026a 0xfc00287110036))))) (q (q (q (q (w 0x14c38b844d0006 0x69c45e871e800b 0x87439086f70996 0xa5c09d82a90142) (w 0x15142bf8123036a 0xf242d785ad0f5a 0x113400286ab018a 0x88410f80670e1e)) (q (w 0x6740298717044a 0xd4437b40058006 0xfe02c87108037 0xfc31d81a50035) (w 0x88414e803b0c2e 0xf242d6857f033a 0x894355844f018a 0x6e0298717043e))) (q (q (w 0x38c45e84cb0e41 0x18ec02a855e807f 0x234c01f871f0356 0x3b43878a270e1e) (w 0x1eb4091801b000a 0x87c11280c50792 0x14c38b86ab089e 0x23432f40558006)) (q (w 0x1c7c0d386f703da 0xb2401f86170e2a 0x1c3c5138055059a 0x48c00d800501da) (w 0x89406283c90f5a 0x1c5c355844f043e 0xc045800300a6 0x69c15886f6800b)))) (q (q (q (w 0xc0ce80690e3e 0xec50a86168037 0x87c14b829d0552 0x92c483403f8442) (w 0x1c3c129826f0766 0x1c4c2178127007e 0x134426e86f70e42 0x48c035805d04d2)) (q (w 0x169c3d6857f0baa 0x113c06283c90b5a 0x14370801b0d56 0x1c5c112821f0006) (w 0x3fc355400380a6 0x33410981af0dc2 0x1601e80038006 0x1437080cd00ad))) (q (q (w 0x16001871902b6 0xf0c14b81090809 0x48c2d4857d0b72 0x894110821f01e6) (w 0x4fc031401b888e 0x1c5c00281af0036 0x16001871900a6 0xf2200dc00305b9)) (q (w 0x1cc2d480ed111e 0x88410f801b01e6 0xc38c8447044a 0x1401680530e2e) (w 0x1eb416e8122800b 0x1aac10980c50792 0xc38c8447000a 0x89410f80530e2e)))))))) (q (q (q (q (q (q (q (w 0x89410f88d68007 0x16001871b088a 0x1e4400280530e2d 0x1c7c0d3805b0ac2) (w 0xc38d81450426 0x1425587168037 0x1424f8716807b 0x111410980f30b52)) (q (w 0x662002c0030e36 0x1bdc00d800500f2 0x6e45e80058d56 0x15e42d785650021) (w 0x1c6c1098225043e 0x1c5a008c1a70006 0x1aac38f801101a6 0x1600286f70036))) (q (q (w 0xf2008c4cb01a1 0x111410980f30b52 0x1c8400880030e36 0x14355871103de) (w 0x17426b8040800b 0x111410980d10023 0x1b84001871b0d56 0x42002c711000a)) (q (w 0x11043708063019a 0xe001871b0e2e 0x1c4400181b10009 0x12bc363400380a6) (w 0x61a001c7110006 0x1ff2002c19900f2 0x17c196401180be 0xf648f89088037)))) (q (q (q (w 0xd4281815b0365 0x1060d88180807f 0x8740fd81530cad 0x14ec0c081ff006a) (w 0x4f430940538082 0x1bbc016813b02b2 0x173410e803f019a 0xf640d580830bd2)) (q (w 0xfc37786f3090a 0x1bac31b80350d86 0x14ec25584a1019a 0x16406680530dea) (w 0x6dc00681810082 0x564383402d82c6 0x1060c280d0807f 0x65a029c0f11221))) (q (q (w 0xb42904055805a 0xe6016803880af 0x9202dc02d01d5 0xb42e44025805a) (w 0x18e01685d280bb 0x452033c003013d 0xc0d14069805a 0x1ae01680d68007)) (q (w 0x10a039c02d0101 0xe44094402d805a 0x1ee01a82d48087 0x1b4040c017116d) (w 0x42a041c0650f3a 0xa542a683051316 0x554003408b826a 0x19417683050bb6))))) (q (q (q (q (w 0x1e2218295012a 0x37406483510ecd 0x2540458007009a 0x1e221844d0106) (w 0x19b201fc15d007d 0x1c32e866b0026 0x11242268443007e 0x20c04a808900ca)) (q (w 0x19741068080800f 0x752009c0950112 0x8742a680dd0c1e 0xd40ac80170222) (w 0x1bc07e8332802f 0x5c37c801900da 0x19404180070026 0x6437c4007812a))) (q (q (w 0xfc21f844304e6 0x86a009c13702b2 0x23b43128441019e 0x1b40ad88b700de) (w 0x93c0498619026e 0x25400380130f3a 0x4da00bc0650722 0x5c221862502b6)) (q (w 0xe440038013049e 0x1e04a809300ca 0x63c05f88a70fbd 0x34c20d87330e62) (w 0x1940ea855d02d2 0x1534100849f006a 0x1672009c16b06a2 0x13e4009806d03ea)))) (q (q (q (w 0x4e012844508a2 0x5ac166807f0091 0x1144009878f0e52 0xca009c025089e) (w 0x10a41f380490576 0x1f6c33682cd02d6 0xd400e80130f96 0x1144081808900ca)) (q (w 0x4e0038025088a 0xb3421488890ffd 0x21b438382730e06 0x40c04a80650026) (w 0x1c012844f088a 0x1b402540078722 0x1e00380650f3a 0x4e43984430b39))) (q (q (w 0xf2a00bc4430c31 0x1214035401980be 0x1b400d87fd062a 0x74100800500be) (w 0x6e0688007006a 0x15440f788790cb5 0x66402b805b0cea 0xadc33980190356)) (q (w 0x22400380d10036 0x152003c035003a 0x1284003401982ee 0x15440628018800f) (w 0x1c1c880da8033 0x6e00a8642800f 0x702019c0070371 0x104374403f80be)))))) (q (q (q (q (q (w 0x287c000404b888a 0x12c3ad400182b2 0xc42c6404b82d6 0x9c00080250096) (w 0xfc02f8035003a 0xcc33380850c3e 0x1c34780070036 0x3e425f803c8003)) (q (w 0x160c00c805a8063 0x44c43984ab08a2 0x34426b81390bbe 0x47400e80450152) (w 0x641ca807c8033 0x6602f8001006a 0xd6402e84a10b89 0x464439845101a2))) (q (q (w 0x1e43fd81ef0ffa 0x6402f82df00de 0xee437640198002 0x1bbc37a85f10b2a) (w 0xd3406881850072 0xb441c38909073e 0xf8442385ab05b6 0xd2403a8029004e)) (q (w 0xac03680770062 0x401a801d0032 0x9e38586128033 0xa630c87d10a5d) (w 0x21433585e70cc1 0x1b4228844f0052 0x1b401380410056 0x1c00d8035003a)))) (q (q (q (w 0x12ac13340298032 0x8fc21389108057 0x19bc336866b0592 0xdc01540338cc2) (w 0xb2448789108057 0x21430c86250fa2 0x40c227802b0066 0xae08e8451088a)) (q (w 0xe0c0b3880f04b1 0x28f418f8321048e 0xce16487e504fe 0x188201ec2b30c49) (w 0x203c314824100d2 0xe2c141830f0642 0x14c48883a10746 0xc64405807c807f))) (q (q (w 0xfe01f80418a5a 0x19cc33581ab00d1 0xa0c1878321101e 0x24441d083a3071e) (w 0xfc042804100a6 0xd400e8033007a 0x6400080070036 0x34c335403f8052)) (q (w 0xe3c33a817300e6 0x19b201dc03b028e 0x3440bb812f029e 0x182c19089090076) (w 0x128401d40418cc2 0x1041cf80d10042 0xd400e860b0cc2 0x6c00c80270002))))) (q (q (q (q (w 0x18a201dc03f000e 0x84250862b00ba 0x861cf834d01a2 0xfe03d816d1009) (w 0x30424188ab00d5 0x53c311404192b2 0xa2c0208177025e 0xfc25f80530f72)) (q (w 0xc7c19089090c52 0x214010830f0632 0xd400e84530076 0x9c000802b023a) (w 0x86003801b0032 0x24241ef828f1261 0x6b403e4027863e 0xf413f8027115a))) (q (q (w 0x4003801b0042 0xa010c0290032 0xe377848d0916 0x4744b7805f0159) (w 0x3bc07a8066804f 0x16c29581df0306 0x19fc06380028077 0x2b4005803b0dea)) (q (w 0x1ac01381d501aa 0x17842e3803502e2 0xea001c3e10072 0x1d8c21e800b01aa) (w 0xf8400185c50de6 0xaa410081f903fa 0x242403883bf009e 0xe187831f0642)))) (q (q (q (w 0x1284008805d0155 0xe7c007834d01a2 0xa401580210006 0x1c00d8035003a) (w 0x18aa001c0190002 0x21416f400b85b2 0x6c03a805f0012 0xe0018019000e)) (q (w 0x18a00cc1250ce5 0x1a8c4f5821d0276 0x2420a820103aa 0x29443980b1015a) (w 0xa0402f859d0152 0x24241df804f0516 0xdc01a831f0642 0x177a010c1fd00da))) (q (q (w 0x17143fe85f1042e 0x1674009803906fe 0x14070805f0942 0x12ac1b78275104e) (w 0x3c1a680d106ee 0x841cf88ad0746 0x172002c03700da 0xf40398085002e)) (q (w 0x128400c807b02b6 0x14068801f0016 0x6c00180250362 0x41cf834d000e) (w 0x41c08b88b6800b 0xcc37284ab00be 0x401a88ad000a 0xc2c00180250362))))))) (q (q (q (q (w 0xc435c889a800b 0x1413c8159072a 0x400180250362 0x21432e400180b2) (w 0x1522001c6bf0c2a 0x1c40de859f010e 0x1602f800100ee 0x1e00080590769)) (q (w 0x10c12d400b8372 0x1b4005800100b2 0x3940114007800e 0x52005c0470092) (w 0x1522001c0010006 0x43ff80090122 0xa004c06d00be 0xe003800900b2))) (q (q (w 0x114400985d10049 0x342004c873014a 0x9b4008800900ae 0x2ac02880870b3e) (w 0x17c000806104b6 0xe8c190830f002a 0xa1c005400980b2 0xe8c02f831f1212)) (q (w 0x2602c80090692 0x2b40438a2d091d 0x43ff80b1015e 0xb44484801500be) (w 0xc00380590012 0x12bc25588408013 0x19bc0a2802c801f 0x741698087034a)))) (q (q (w 0x12bc036801505b6 0x2400780250002 0x941c380070006 0xc16d8009001e) (w 0x2a000c059000e 0xe8c18f8909005e 0x2005c05f02de 0xc004800b0596)) (w 0x140864001800e 0xd0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h16 h43 h71 h79 h94 h95 h97 h111 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u94 Z1542 94),Z2707,Z3883⟩,⟨(R u77 Z706 77),(R u98 Z1932 98),(R Z2963 u125 125),Z3986⟩,⟨Z1064,(R u98 Z2160 98),(R u63 Z3245 63),Z4071⟩,⟨(R u18 Z1290 18),Z2375,Z3697,Z4167⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1666 1) 34),Z2757,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2006 u71 71) u111 111),(R u127 (R u123 Z3050 123) 127),Z4014⟩,⟨Z1133,Z2255,Z3327,Z4101⟩,⟨Z1398,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773,Z1398⟩⟩,⟨⟨Z353,Z1790,(R u63 Z2811 63),Z3930⟩,⟨Z926,Z2040,(R u123 Z3099 123),Z4033⟩,⟨Z1189,Z2281,Z3539,(R Z4121 u43 43)⟩,⟨Z1428,Z2598,Z3813,Z1428⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z1855,Z2901,Z3949⟩,⟨(R u82 Z1000 82),Z2064,Z3198,Z4051⟩,⟨Z1223,Z2345,Z3614,Z4140⟩,⟨(R (R Z1471 u13 13) u30 30),Z2656,Z3858,(R (R Z1471 u13 13) u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u63 Z1557 63),Z2724,Z3895⟩,⟨(R u16 Z790 16),(R u98 Z1942 98),Z2969,(R Z3995 u43 43)⟩,⟨(R u18 Z1077 18),(R u75 Z2205 75),(R u63 Z3266 63),Z4076⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2380,Z3737,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u98 Z1735 98),Z2767,Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u127 (R u123 Z3057 123) 127),Z4019⟩,⟨Z1142,Z2259,Z3337,Z4108⟩,⟨Z1403,Z2511,Z3787,Z1403⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u34 Z1800 34),(R u63 Z2820 63),Z3935⟩,⟨Z950,Z2045,(R Z3123 u128 128),Z4038⟩,⟨Z1197,(R Z2302 u13 13),Z3572,Z4127⟩,⟨Z1436,(R Z2620 u59 59),Z3827,Z1436⟩⟩,⟨⟨Z611,Z1880,(R (R Z2909 u119 119) u128 128),Z3953⟩,⟨(R u82 Z1010 82),(R Z2086 u43 43),(R u94 Z3221 94),Z4056⟩,⟨Z1227,Z2356,Z3632,Z4155⟩,⟨(R u94 Z1527 94),Z2678,Z3862,(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R u63 Z1568 63),(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨(R u16 Z794 16),(R u98 Z1949 98),Z2992,Z4005⟩,⟨(R u82 Z1108 82),Z2235,(R u63 Z3270 63),(R Z4081 u43 43)⟩,⟨(R Z1363 u59 59),Z2435,Z3758,(R Z1363 u59 59)⟩⟩,⟨⟨Z289,Z1746,Z2782,Z3921⟩,⟨(R u82 Z903 82),Z2017,(R u123 Z3068 123),Z4024⟩,⟨Z1155,Z2266,Z3469,Z4112⟩,⟨Z1412,(R (R Z2538 u97 97) u114 114),Z3794,Z1412⟩⟩,⟨⟨(R (R Z429 u11 11) u13 13),(R u98 Z1829 98),(R u63 Z2826 63),Z3939⟩,⟨Z963,Z2052,(R u63 Z3128 63),Z4042⟩,⟨Z1212,Z2331,Z3579,Z4131⟩,⟨Z1440,Z2636,Z3831,Z1440⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z1893,Z2920,Z3958⟩,⟨Z1027,Z2117,(R u63 Z3232 63),Z4062⟩,⟨Z1239,Z2361,Z3641,Z4159⟩,⟨(R u94 Z1532 94),Z2691,Z3873,(R u94 Z1532 94)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1628 u30 30),(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R u16 (R Z802 u15 15) 16),Z1982,(R Z3015 u114 114),Z4010⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2250,(R u63 Z3274 63),Z4093⟩,⟨(R u123 Z1376 123),Z2456,Z3762,(R u123 Z1376 123)⟩⟩,⟨⟨Z307,(R Z1770 u43 43),(R Z2802 u114 114),Z3925⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2021,(R Z3092 u59 59),Z4029⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2273,Z3495,(R Z4116 u43 43)⟩,⟨Z1423,(R u34 (R u18 Z2560 18) 34),Z3806,Z1423⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1839 98),Z2883,Z3944⟩,⟨(R u18 Z985 18),Z2056,(R u63 Z3138 63),Z4047⟩,⟨Z1216,Z2339,Z3594,Z4136⟩,⟨Z1465,Z2652,Z3841,Z1465⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),(R Z1903 u97 97),(R Z2935 u59 59),Z3982⟩,⟨Z1043,(R u98 Z2148 98),(R u63 Z3238 63),Z4067⟩,⟨Z1254,Z2369,Z3680,Z4163⟩,⟨(R u94 Z1538 94),(R Z2696 u114 114),Z3879,(R u94 Z1538 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1545 94),Z2713,Z3884⟩,⟨(R u94 Z716 94),(R u98 Z1936 98),Z2965,Z3988⟩,⟨Z1065,(R u98 Z2161 98),(R u63 Z3246 63),Z4073⟩,⟨(R u18 Z1308 18),Z2377,Z3704,(R u18 Z1308 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1668 1) 34),Z2761,Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4016⟩,⟨Z1136,Z2256,Z3328,(R Z4103 u43 43)⟩,⟨Z1399,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3774,Z1399⟩⟩,⟨⟨Z398,Z1791,(R u63 Z2814 63),Z3931⟩,⟨Z934,Z2041,(R u123 Z3100 123),Z4034⟩,⟨Z1190,Z2297,Z3540,(R Z4122 u43 43)⟩,⟨Z1430,(R Z2615 u59 59),Z3817,Z1430⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z1866,Z2904,(R Z3950 u43 43)⟩,⟨(R u82 Z1007 82),Z2070,(R Z3199 u30 30),Z4053⟩,⟨Z1224,Z2348,Z3615,Z4149⟩,⟨(R Z1473 u13 13),Z2664,Z3859,(R Z1473 u13 13)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1560 63),Z2726,Z3896⟩,⟨(R u16 Z791 16),(R u98 Z1943 98),Z2977,(R Z3996 u43 43)⟩,⟨(R u18 Z1083 18),(R u123 (R u75 Z2206 75) 123),(R u63 Z3267 63),Z4077⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u63 Z2385 63),Z3739,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u98 Z1736 98),Z2768,Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,(R u127 (R u123 Z3061 123) 127),Z4020⟩,⟨Z1151,Z2261,Z3339,Z4109⟩,⟨Z1404,Z2513,Z3789,Z1404⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 Z1826 98),(R u63 Z2821 63),Z3936⟩,⟨Z960,Z2046,(R u63 Z3125 63),(R Z4039 u43 43)⟩,⟨Z1202,(R (R Z2323 u111 111) u125 125),Z3574,Z4128⟩,⟨Z1437,(R u123 Z2622 123),Z3828,Z1437⟩⟩,⟨⟨(R Z617 u80 80),Z1881,(R (R Z2910 u119 119) u128 128),Z3955⟩,⟨(R u82 Z1011 82),Z2091,(R u94 Z3222 94),Z4059⟩,⟨Z1228,Z2357,Z3633,Z4156⟩,⟨(R u94 Z1528 94),Z2679,Z3864,(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1571 63),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨(R u16 Z795 16),Z1955,Z2997,Z4006⟩,⟨(R u82 Z1109 82),Z2240,(R u63 Z3271 63),Z4083⟩,⟨(R (R Z1364 u11 11) u59 59),(R u16 Z2448 16),Z3759,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨(R Z298 u66 66),Z1752,Z2787,Z3922⟩,⟨(R u82 Z906 82),Z2018,Z3071,Z4025⟩,⟨(R (R Z1177 u95 95) u119 119),Z2267,Z3475,Z4113⟩,⟨Z1413,(R (R Z2539 u97 97) u114 114),Z3801,Z1413⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1836 98),Z2859,Z3941⟩,⟨Z967,Z2053,(R u63 Z3135 63),Z4044⟩,⟨Z1213,Z2332,Z3589,Z4132⟩,⟨Z1442,(R u123 Z2640 123),Z3833,Z1442⟩⟩,⟨⟨(R u77 Z652 77),Z1894,Z2922,Z3959⟩,⟨Z1032,(R u34 Z2122 34),(R u63 Z3234 63),Z4063⟩,⟨Z1242,Z2363,Z3644,Z4160⟩,⟨(R u94 Z1533 94),Z2692,Z3874,(R u94 Z1533 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z1643 94),Z2753,(R Z3907 u43 43)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1983,(R Z3016 u114 114),Z4011⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2252,Z3317,Z4095⟩,⟨(R u123 (R u75 Z1387 75) 123),Z2472,Z3763,(R u123 (R u75 Z1387 75) 123)⟩⟩,⟨⟨Z310,Z1777,(R Z2804 u114 114),Z3926⟩,⟨Z917,Z2028,(R Z3093 u59 59),Z4030⟩,⟨Z1182,Z2274,Z3496,(R Z4118 u43 43)⟩,⟨Z1425,(R u34 (R u18 Z2561 18) 34),Z3808,Z1425⟩⟩,⟨⟨(R u75 Z548 75),(R u98 Z1840 98),Z2884,Z3945⟩,⟨(R u82 Z997 82),Z2057,(R u63 Z3139 63),Z4048⟩,⟨Z1217,Z2341,Z3595,Z4137⟩,⟨(R (R Z1468 u13 13) u30 30),Z2653,Z3847,(R (R Z1468 u13 13) u30 30)⟩⟩,⟨⟨(R u77 Z664 77),Z1905,(R Z2938 u59 59),Z3983⟩,⟨Z1051,(R u98 Z2151 98),(R u63 Z3239 63),(R Z4068 u43 43)⟩,⟨Z1259,Z2370,Z3682,Z4164⟩,⟨(R u94 Z1539 94),(R Z2697 u114 114),Z3880,(R u94 Z1539 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1546 94),Z2721,Z3885⟩,⟨(R u16 Z788 16),(R u98 Z1937 98),Z2966,Z3991⟩,⟨Z1070,(R u123 Z2199 123),(R u63 (R Z3247 u59 59) 63),Z4074⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2378,Z3733,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1669 1) 34),Z2762,Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4017⟩,⟨Z1140,Z2257,Z3333,Z4104⟩,⟨Z1400,Z2488,Z3784,Z1400⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z1796 u97 97),(R u63 Z2815 63),Z3932⟩,⟨Z935,Z2042,(R u123 Z3105 123),Z4035⟩,⟨Z1191,(R Z2299 u13 13),Z3543,(R Z4123 u43 43)⟩,⟨Z1432,(R Z2616 u59 59),Z3823,Z1432⟩⟩,⟨⟨Z565,Z1867,(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨(R u82 Z1008 82),Z2083,(R Z3200 u30 30),(R Z4054 u43 43)⟩,⟨Z1225,Z2349,Z3619,Z4153⟩,⟨(R u94 (R u77 Z1479 77) 94),Z2665,Z3860,(R u94 (R u77 Z1479 77) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z1562 63),Z2736,Z3899⟩,⟨(R u16 Z792 16),(R u98 Z1944 98),Z2978,Z3998⟩,⟨(R u82 Z1103 82),(R u123 (R u75 Z2216 75) 123),(R u63 Z3268 63),Z4078⟩,⟨Z1341,(R u63 Z2390 63),Z3745,Z1341⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z2779,Z3918⟩,⟨(R u82 Z901 82),Z2014,(R u127 (R u123 Z3062 123) 127),Z4022⟩,⟨Z1153,Z2262,Z3341,Z4110⟩,⟨Z1407,Z2525,Z3791,Z1407⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1827 98),(R u63 Z2823 63),Z3937⟩,⟨Z961,Z2047,(R u63 Z3126 63),Z4040⟩,⟨Z1210,Z2329,Z3575,Z4129⟩,⟨Z1438,(R u123 Z2629 123),Z3829,Z1438⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),Z1886,(R Z2911 u128 128),Z3956⟩,⟨Z1023,Z2102,(R u94 Z3223 94),Z4060⟩,⟨Z1231,Z2358,Z3635,Z4157⟩,⟨(R u94 Z1529 94),Z2680,Z3866,(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1606,(R Z2749 u119 119),Z3903⟩,⟨(R u16 Z796 16),Z1958,Z3003,Z4008⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2242,(R u63 Z3272 63),Z4085⟩,⟨(R (R Z1366 u11 11) u59 59),Z2449,Z3760,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨Z303,Z1765,Z2793,Z3923⟩,⟨(R u82 Z907 82),Z2019,Z3085,Z4026⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2268,Z3488,(R Z4114 u43 43)⟩,⟨Z1414,(R u34 (R u18 Z2551 18) 34),Z3803,Z1414⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1837 98),Z2880,Z3942⟩,⟨Z970,Z2054,(R u63 Z3136 63),Z4045⟩,⟨Z1214,Z2333,Z3591,Z4133⟩,⟨Z1444,(R Z2643 u119 119),Z3835,Z1444⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R Z1900 u97 97),(R Z2933 u59 59),Z3960⟩,⟨Z1037,(R u34 Z2131 34),(R u63 Z3235 63),Z4064⟩,⟨Z1247,Z2367,Z3649,Z4161⟩,⟨(R u94 Z1535 94),Z2693,Z3875,(R u94 Z1535 94)⟩⟩⟩,⟨⟨⟨Z186,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2755,Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),Z1984,(R u127 (R u123 Z3045 123) 127),Z4012⟩,⟨Z1129,Z2253,Z3318,Z4097⟩,⟨Z1394,(R (R Z2482 u111 111) u128 128),Z3765,Z1394⟩⟩,⟨⟨Z316,Z1779,(R Z2805 u114 114),Z3928⟩,⟨Z922,Z2031,(R Z3094 u59 59),Z4031⟩,⟨Z1185,Z2276,Z3536,(R Z4119 u43 43)⟩,⟨Z1426,Z2594,Z3809,Z1426⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z1852,Z2897,Z3946⟩,⟨(R u82 Z998 82),Z2059,(R u63 Z3140 63),Z4049⟩,⟨Z1218,Z2342,Z3596,Z4138⟩,⟨(R Z1469 u30 30),Z2654,Z3849,(R Z1469 u30 30)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R u34 Z1910 34),Z2946,Z3984⟩,⟨Z1053,(R u98 Z2154 98),(R u63 Z3240 63),Z4069⟩,⟨(R Z1282 u73 73),Z2371,Z3684,Z4165⟩,⟨(R u94 Z1540 94),(R Z2699 u114 114),Z3881,(R u94 Z1540 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u94 Z1551 94),Z2722,Z3886⟩,⟨(R u16 Z789 16),(R u98 Z1938 98),Z2968,Z3994⟩,⟨Z1074,(R u123 Z2204 123),(R u63 Z3265 63),Z4075⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2379,Z3735,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u34 (R Z1729 u2 2) 34),Z2763,Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4018⟩,⟨Z1141,Z2258,Z3335,Z4105⟩,⟨Z1401,Z2499,Z3786,Z1401⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1799,(R u63 Z2817 63),Z3934⟩,⟨Z936,Z2043,Z3111,Z4036⟩,⟨Z1192,(R Z2300 u13 13),Z3553,Z4124⟩,⟨Z1433,(R Z2619 u59 59),Z3826,Z1433⟩⟩,⟨⟨(R u75 Z601 75),Z1877,(R (R Z2907 u119 119) u128 128),Z3952⟩,⟨(R u82 Z1009 82),(R Z2085 u43 43),(R Z3201 u30 30),Z4055⟩,⟨Z1226,Z2354,Z3620,Z4154⟩,⟨(R u94 (R u77 Z1481 77) 94),Z2670,Z3861,(R u94 (R u77 Z1481 77) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z1566 63),Z2745,Z3900⟩,⟨(R u16 Z793 16),(R u98 Z1948 98),Z2990,Z4000⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2223,(R u63 Z3269 63),Z4079⟩,⟨Z1343,(R u63 Z2396 63),Z3756,Z1343⟩⟩,⟨⟨Z277,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z3920⟩,⟨(R u82 Z902 82),Z2016,(R u127 (R u123 Z3063 123) 127),(R Z4023 u43 43)⟩,⟨Z1154,Z2265,Z3403,Z4111⟩,⟨Z1410,(R (R Z2537 u97 97) u114 114),Z3792,Z1410⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1828 98),(R u63 Z2824 63),Z3938⟩,⟨Z962,Z2051,(R u63 Z3127 63),Z4041⟩,⟨Z1211,Z2330,Z3577,Z4130⟩,⟨Z1439,(R u123 Z2634 123),Z3830,Z1439⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z1892,Z2912,Z3957⟩,⟨Z1025,(R (R Z2114 u73 73) u97 97),(R (R Z3224 u125 125) u128 128),Z4061⟩,⟨Z1236,Z2359,Z3639,Z4158⟩,⟨(R u94 Z1530 94),Z2690,Z3868,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u16 Z1623 16),(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨(R u16 Z797 16),Z1979,Z3004,Z4009⟩,⟨(R u82 Z1115 82),Z2243,(R u63 Z3273 63),Z4091⟩,⟨(R (R Z1367 u11 11) u59 59),(R u16 Z2450 16),Z3761,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨Z306,(R Z1768 u43 43),Z2794,Z3924⟩,⟨(R u82 Z910 82),Z2020,Z3086,Z4028⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2269,Z3489,(R Z4115 u43 43)⟩,⟨Z1421,(R u34 (R u18 Z2557 18) 34),Z3805,Z1421⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1838 98),Z2881,Z3943⟩,⟨(R u18 Z981 18),Z2055,(R u63 Z3137 63),Z4046⟩,⟨Z1215,Z2335,Z3593,Z4135⟩,⟨Z1447,Z2647,Z3837,Z1447⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),(R Z1901 u97 97),(R Z2934 u59 59),Z3981⟩,⟨Z1038,(R u98 Z2145 98),(R u63 Z3236 63),Z4065⟩,⟨Z1248,Z2368,Z3665,Z4162⟩,⟨(R u94 Z1536 94),(R Z2695 u114 114),Z3876,(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨Z187,(R u34 (R u1 Z1663 1) 34),Z2756,Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4013⟩,⟨Z1130,Z2254,Z3325,Z4099⟩,⟨Z1395,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3771,Z1395⟩⟩,⟨⟨Z319,Z1789,(R u63 Z2808 63),(R Z3929 u43 43)⟩,⟨Z924,Z2039,(R Z3096 u59 59),Z4032⟩,⟨Z1186,Z2277,Z3538,(R Z4120 u43 43)⟩,⟨Z1427,Z2597,Z3810,Z1427⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z1854,Z2898,Z3947⟩,⟨(R u82 Z999 82),Z2060,Z3177,Z4050⟩,⟨Z1222,Z2343,Z3613,Z4139⟩,⟨(R (R Z1470 u13 13) u30 30),Z2655,Z3854,(R (R Z1470 u13 13) u30 30)⟩⟩,⟨⟨(R u94 (R u77 Z705 77) 94),(R u34 Z1922 34),(R u123 Z2952 123),Z3985⟩,⟨Z1063,(R u98 Z2157 98),(R u63 Z3244 63),Z4070⟩,⟨Z1288,Z2374,Z3686,Z4166⟩,⟨(R u94 Z1541 94),Z2700,Z3882,(R u94 Z1541 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
