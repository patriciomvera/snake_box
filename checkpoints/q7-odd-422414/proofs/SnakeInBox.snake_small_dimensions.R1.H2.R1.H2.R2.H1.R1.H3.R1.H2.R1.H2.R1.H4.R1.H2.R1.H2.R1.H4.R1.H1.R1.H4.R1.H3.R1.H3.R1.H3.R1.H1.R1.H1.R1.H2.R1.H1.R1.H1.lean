import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2520818 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (lf 53328528793625) (lf 11953940565911115726914) (lf 123710025179297)) (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 819747502366670982) (lf 15906480331) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 14362632278) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 16443449557) (lf 16577650871)) (node (node (lf 85232590957988797898440714) (lf 131954281152576) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115288719541) (lf 121510733439131) (lf 3490079))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (lf 106113677910173) (lf 127007083520135) (lf 893029)) (node (node (lf 43433863667727) (lf 136349643374616) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 1712209) (lf 876591)) (node (node (lf 47830836371463) (lf 12885426222) (lf 47830836371463) (lf 47830836371463)) (lf 3959873587) (lf 9076798002144061571270) (lf 1121530463204868280)) (node (node (lf 120409073868939) (lf 16107044942) (lf 120409073868939) (lf 120409073868939)) (lf 7084382990303170461848) (lf 68725718605853) (lf 3211569))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (lf 123708011454617) (lf 14564270279) (lf 135805190037671)) (node (node (lf 114910844690577) (lf 126454307012636) (lf 114910844690577) (lf 114910844690577)) (lf 3020251149) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 7896026205551489900678) (lf 12214452278) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416622771) (lf 66526963769369) (lf 3162371)) (node (node (lf 990879889489084564) (lf 131956025983066) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738222026781) (lf 139103053766813) (lf 3375425))) (node (node (node (lf 5033385995) (lf 86871082516496) (lf 5033385995) (lf 5033385995)) (lf 1482915) (lf 120410282221707) (lf 8855486620552901755048)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 119861130453138) (lf 68727597867093)) (node (node (lf 7969822190145161576596) (lf 12483076154) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1107986675685277862) (lf 136903761928345) (lf 3522833)) (node (node (lf 122606352326799) (lf 16644874360) (lf 122606352326799) (lf 122606352326799)) (lf 35737953509409) (lf 14967070935) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 18143888220177) (lf 1745101) (lf 1013431976714764496)) (node (node (lf 1171471) (lf 10200924184) (lf 1171471) (lf 1171471)) (lf 3288670247) (lf 14027432077) (lf 139104396091597)) (node (node (lf 954862087519248530) (lf 15033720928) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833297) (lf 16443416725) (lf 1693419988130267224)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 999920078253867210) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 123705863954585) (lf 126457260597382) (lf 1941733)) (node (node (lf 86871083442314) (lf 10940022812) (lf 86871083442314) (lf 86871083442314)) (lf 8560118009301034123400) (lf 53331750412305) (lf 13503521123394619293742)) (node (node (lf 118207768879251) (lf 14630469678) (lf 118207768879251) (lf 118207768879251)) (lf 100617462112403) (lf 9076798002144061472918) (lf 1711436585663037500)) (node (node (lf 8043618171440365453450) (lf 123159664394326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 32439015923739) (lf 53332555702301) (lf 3359031))) (node (node (node (lf 756688309946753158) (lf 3539321) (lf 756688309946753158) (lf 756688309946753158)) (lf 319523) (lf 15638077641) (lf 1108013067185733798)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009357) (lf 50033618231379) (lf 132506722107568)) (node (node (lf 48932092911641) (lf 12214640694) (lf 48932092911641) (lf 48932092911641)) (lf 16443187381) (lf 123709622509769) (lf 3293443)) (node (node (lf 1302559) (lf 15369764960) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (lf 1482925) (lf 128656552321162) (lf 7315742795)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 7852433491) (lf 139104933028021)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 9150562459341049888920) (lf 3375385)) (node (node (lf 8191075032088930599054) (lf 131956831289446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1441187618644951072) (lf 1843297) (lf 3162451)))) (node (node (node (node (lf 89070240874630) (lf 3539297) (lf 89070240874630) (lf 89070240874630)) (lf 53328528777233) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 43431850270727) (lf 10201186328) (lf 43431850270727) (lf 43431850270727)) (lf 7046832169) (lf 8707854109071898132620) (lf 9298226494919463764140)) (node (node (lf 17044108140551) (lf 16107044899) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607889) (lf 48934106488855) (lf 136905775554745)) (node (node (lf 120407060603019) (lf 16912449603) (lf 120407060603019) (lf 120407060603019)) (lf 136901614297241) (lf 999919527894007962) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 4899528713) (lf 57731273252903)) (node (node (lf 44533509398543) (lf 105563585773596) (lf 44533509398543) (lf 44533509398543)) (lf 102815948431499) (lf 53331750363153) (lf 7584194609)) (node (node (lf 100615582834823) (lf 15435874350) (lf 100615582834823) (lf 100615582834823)) (lf 837768498751226002) (lf 66526426882133) (lf 139104597410012)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414162721943142426) (lf 123709890978005) (lf 3522871))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (lf 1368227) (lf 15638012041) (lf 136905372803303)) (node (node (lf 1812111379) (lf 100066161770526) (lf 1812111379) (lf 1812111379)) (lf 11611234445) (lf 5839151123) (lf 203417436569650)) (node (node (lf 88520954929289) (lf 131953610063926) (lf 88520954929289) (lf 88520954929289)) (lf 31339772796951) (lf 119311441666201) (lf 3449251)) (node (node (lf 1288047087694594070) (lf 136354475212896) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723839311917) (lf 9298167940976811344076) (lf 3195205))) (node (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (lf 1368103) (lf 6241787981) (lf 129758144512202)) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 5973385237) (lf 1135043461982748852)) (node (node (lf 50029859676187) (lf 12885540928) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 50033349713947) (lf 3244315)) (node (node (lf 999886538786652302) (lf 136355146301546) (lf 999886538786652302) (lf 999886538786652302)) (lf 12953518240) (lf 1585320401323098144) (lf 3408215)))) (node (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (lf 53330676293657) (lf 56630687948871) (lf 126459139874978)) (node (node (lf 25840603750411) (lf 15369175064) (lf 25840603750411) (lf 25840603750411)) (lf 12416524455) (lf 5302214727) (lf 925775)) (node (node (lf 47832447000599) (lf 16912449571) (lf 47832447000599) (lf 47832447000599)) (lf 1080969475564863632) (lf 1540278906820018198) (lf 1121531563521933528)) (node (node (lf 102815008776331) (lf 827470) (lf 102815008776331) (lf 102815008776331)) (lf 106115288604825) (lf 68725987057755) (lf 3359023))) (node (node (node (lf 22541666230281) (lf 3539315) (lf 22541666230281) (lf 22541666230281)) (lf 123705863938193) (lf 7047159881) (lf 128108608643239)) (node (node (lf 97316511015053) (lf 119857237147676) (lf 97316511015053) (lf 97316511015053)) (lf 1053944578930204834) (lf 132505178579089) (lf 62129454063665)) (node (node (lf 118208171532435) (lf 16912449582) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 66526426882121) (lf 139104597410012)) (node (node (lf 121506572230805) (lf 14630559834) (lf 121506572230805) (lf 121506572230805)) (lf 12550750362) (lf 139103053766869) (lf 3473723))) (node (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (lf 368675) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 3422740499) (lf 117658348077086) (lf 3422740499) (lf 3422740499)) (lf 15906218125) (lf 118211795902611) (lf 8389599349)) (node (node (lf 119307817394325) (lf 12482887738) (lf 119307817394325) (lf 119307817394325)) (lf 1396146124410372118) (lf 136903762026649) (lf 3260681)) (node (node (lf 88521357615255) (lf 15705350250) (lf 88521357615255) (lf 88521357615255)) (lf 1581121) (lf 9298154428528259072156) (lf 3342661))) (node (node (node (lf 9887797121270329483274) (lf 15369109520) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 88859811084653856798556166) (lf 6241755149) (lf 1941613)) (node (node (lf 10182981059645553156114) (lf 12886237248) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 14832804051) (lf 16712130775)) (node (node (lf 32437673615371) (lf 12885729344) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 1558295504352788506) (lf 3359007)) (node (node (lf 35736342749213) (lf 138555109113976) (lf 35736342749213) (lf 35736342749213)) (lf 614467) (lf 123710025212121) (lf 3359067))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3244381) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749201) (lf 1679561) (lf 123710025113761)) (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 1035927981128999074) (lf 13758980237) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 14630469667) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 14564368533) (lf 1117028512710705334)) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974297) (lf 121510733373595) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (lf 123705863954589) (lf 127008023044231) (lf 958565)) (node (node (lf 87420906365067) (lf 138548666662936) (lf 87420906365067) (lf 87420906365067)) (lf 15637815465) (lf 53331750412365) (lf 843855)) (node (node (lf 47832447049751) (lf 548910) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 8191327264458147414166) (lf 2072701)) (node (node (lf 8043492070650799079562) (lf 16643981390) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 9150418326558640242840) (lf 68725987057749) (lf 3162419))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454609) (lf 15638012103) (lf 1108013067185963206)) (node (node (lf 6493974569610265067656) (lf 128653330300956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234859) (lf 1008921229187940496) (lf 132506990739664)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 123709622509781) (lf 3187075)) (node (node (lf 990879889489084556) (lf 136354072559706) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723839311931) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 9597722763) (lf 9663963152) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 129206375243915) (lf 9150634525732254580904)) (node (node (lf 10403094675) (lf 128653464518686) (lf 10403094675) (lf 10403094675)) (lf 26941189316623) (lf 1744981) (lf 68727597867061)) (node (node (lf 7969822186296669536392) (lf 15369453626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1107986675685277846) (lf 9150593986187843240136) (lf 3178773)) (node (node (lf 122606218076311) (lf 16912449637) (lf 122606218076311) (lf 122606218076311)) (lf 1441187618913452080) (lf 14967070879) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (lf 35736342732825) (lf 1876173) (lf 1013431976714764448)) (node (node (lf 17043571204107) (lf 100065759117336) (lf 17043571204107) (lf 17043571204107)) (lf 3825541159) (lf 15906611405) (lf 139104396091565)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 9003002018649834406036) (lf 1693419988130267192)) (node (node (lf 102814874558611) (lf 14630469699) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 999920078253867162) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (lf 106113677910161) (lf 1646665) (lf 2007269)) (node (node (lf 86871083442310) (lf 10469359644) (lf 86871083442310) (lf 86871083442310)) (lf 1400875) (lf 62127843434513) (lf 1974385)) (node (node (lf 87421443301511) (lf 15033172014) (lf 87421443301511) (lf 87421443301511)) (lf 102816485367955) (lf 9076798001593970114710) (lf 1711436585662906428)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272303001642) (lf 68725987057693) (lf 3408183))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 352291) (lf 14027399305) (lf 1108012517094375590)) (node (node (lf 7674638256168252833928) (lf 10603487262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 5839167571) (lf 1085497268139327664)) (node (node (lf 84628054144109948558278664) (lf 15369420854) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16443154581) (lf 136904298930391) (lf 3326211)) (node (node (lf 18144022421519) (lf 126458870415456) (lf 18144022421519) (lf 18144022421519)) (lf 35738221977629) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 10403045515) (lf 102264245534736) (lf 10403045515) (lf 10403045515)) (lf 1876141) (lf 1679437) (lf 130307900334283)) (node (node (lf 12013723795) (lf 376867) (lf 12013723795) (lf 12013723795)) (lf 3154468879) (lf 5704933397) (lf 136905641074869)) (node (node (lf 17044376608787) (lf 136351925076026) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558581) (lf 9150593986187843141784) (lf 3424537)) (node (node (lf 999887088878043286) (lf 136354877866086) (lf 999887088878043286) (lf 999887088878043286)) (lf 106115288670369) (lf 53332555735073) (lf 3277139)))) (node (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (lf 53330676293661) (lf 47834058006599) (lf 1859683)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (lf 3825541129) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 30238650343447) (lf 16107462768) (lf 30238650343447) (lf 30238650343447)) (lf 864788446778294416) (lf 1540279456911474758) (lf 136905775456441)) (node (node (lf 120409073885339) (lf 14362001486) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 1810525) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 5973352521) (lf 6913024071)) (node (node (lf 44533509398537) (lf 10469531676) (lf 44533509398537) (lf 44533509398537)) (lf 129205167038635) (lf 62128917192721) (lf 7584161873)) (node (node (lf 118207768879239) (lf 15704342574) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 53332287348809) (lf 16980541676)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102816351084699) (lf 123709890977997) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (lf 1400995) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 6107586579) (lf 203417436438578)) (node (node (lf 101715631349911) (lf 136351656640566) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674501828646) (lf 136903762043033) (lf 3514795)) (node (node (lf 1288047087694594062) (lf 138553498501216) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723839311901) (lf 8265136760400524181660) (lf 3227973))) (node (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (lf 30239724216359) (lf 7315529805) (lf 129758144512170)) (node (node (lf 14161436819) (lf 12482723875) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 6241820693) (lf 1117027413064843444)) (node (node (lf 50031738724379) (lf 117660629778496) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 1558296054712647754) (lf 3391773)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 12953452704) (lf 1585320401323032608) (lf 3424599)))) (node (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (lf 53330676293649) (lf 47834057990151) (lf 128658163130530)) (node (node (lf 43432789794827) (lf 126454038577176) (lf 43432789794827) (lf 43432789794827)) (lf 11342766217) (lf 5302214671) (lf 925743)) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (lf 1080969475564830864) (lf 122610110881991) (lf 1121531563521933496)) (node (node (lf 120407194820747) (lf 1876046) (lf 120407194820747) (lf 120407194820747)) (lf 136902151184553) (lf 53332555816989) (lf 3408175))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 40133852274697) (lf 40133852274697)) (lf 123708011454621) (lf 5973286921) (lf 135805324288199)) (node (node (lf 114910844559503) (lf 123155772080156) (lf 114910844559503) (lf 114910844559503)) (lf 1053936882281627786) (lf 132506252353737) (lf 132507057856721)) (node (node (lf 118208171532423) (lf 102266795671606) (lf 118208171532423) (lf 118208171532423)) (lf 4094107701) (lf 66526426882073) (lf 139104597410012)) (node (node (lf 121506572181645) (lf 15369715802) (lf 121506572181645) (lf 121506572181645)) (lf 102816283967642) (lf 121510733455517) (lf 3506491))) (node (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (lf 10773348927599370633250) (lf 50033081278475) (lf 136905372803273)) (node (node (lf 3422773267) (lf 119857371365406) (lf 3422773267) (lf 3422773267)) (lf 1062946280693907596) (lf 120410953375891) (lf 8121131093)) (node (node (lf 119307817394313) (lf 117660227125306) (lf 119307817394313) (lf 119307817394313)) (lf 101717107957911) (lf 136904298930377) (lf 3178765)) (node (node (lf 88521357615247) (lf 16107044965) (lf 88521357615247) (lf 88521357615247)) (lf 35738222010417) (lf 15101321435) (lf 3162439))) (node (node (node (lf 9887797121271134789642) (lf 128652524994576) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 100616656707719) (lf 7315496973) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 639011) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 16443416787) (lf 16712130743)) (node (node (lf 50029859659787) (lf 15369502784) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023593) (lf 122610379350219) (lf 3408159)) (node (lf 53328528793629) (lf 680003) (lf 123710025212113) (lf 3391835))))) (node (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (lf 53328528793617) (lf 1745097) (lf 123709890961569)) (node (node (lf 918828891648401546) (lf 86871619387416) (lf 918828891648401546) (lf 918828891648401546)) (lf 1035920284480454790) (lf 14832771277) (lf 139104127639757)) (node (node (lf 954848893111279762) (lf 14631067738) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766673) (lf 16443482325) (lf 2039929)) (node (node (lf 87421711769739) (lf 138551351017536) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297269) (lf 122610245066907) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 126458200129735) (lf 1876195)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 12416524425) (lf 53331750412361) (lf 843823)) (node (node (lf 87421443301523) (lf 639022) (lf 87421443301523) (lf 87421443301523)) (lf 92484965266054652776169490) (lf 9076798002144061571222) (lf 68727329235005)) (node (node (lf 8043618172539944263826) (lf 16912449614) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1531963) (lf 53332555767837) (lf 3277107))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (lf 8264866511433774596240) (lf 13490512009) (lf 1108013067185963174)) (node (node (lf 7674566190327676371080) (lf 131951865233436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 1080978823225868432) (lf 132506990739632)) (node (node (lf 1253401) (lf 119858981978166) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 136903762043093) (lf 3227907)) (node (node (lf 990878240020267148) (lf 138553095848026) (lf 990878240020267148) (lf 990878240020267148)) (lf 33539064438813) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (lf 1482921) (lf 129207314768011) (lf 1925227)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 5973385299) (lf 112434676557187076642734132)) (node (node (lf 7969822190145161576584) (lf 126456320278586) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1107986675685179542) (lf 8265118743802991411352) (lf 3277077)) (node (node (lf 122606218076303) (lf 16913309820) (lf 122606218076303) (lf 122606218076303)) (lf 1441187618913452064) (lf 14967038111) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (lf 53328528777241) (lf 1876181) (lf 1013431976714698912)) (node (node (lf 43431850270731) (lf 102264782405656) (lf 43431850270731) (lf 43431850270731)) (lf 3825606697) (lf 14832738445) (lf 132507057627309)) (node (node (lf 17044108140563) (lf 15436374118) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 1761367) (lf 1693419988130136120)) (node (node (lf 120407060603027) (lf 16107044931) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 999920078253801626) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 5436416071) (lf 1892455)) (node (node (lf 86871016292486) (lf 100066027552796) (lf 86871016292486) (lf 86871016292486)) (lf 32438747504683) (lf 62128917192781) (lf 7584194665)) (node (node (lf 100615985504407) (lf 827438) (lf 100615985504407) (lf 100615985504407)) (lf 102816619585683) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 15369683030) (lf 1286173) (lf 1286173)) (lf 1414163272303001626) (lf 68725718491165) (lf 3424567))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 417827) (lf 15638143177) (lf 1908841)) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (lf 7315234829) (lf 6107603027) (lf 7852417075)) (node (node (lf 84628054252200188107210772) (lf 126456051843126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1098979476296319124) (lf 123709622509721) (lf 3350935)) (node (node (lf 17044242358287) (lf 128657893703776) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311925) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 11476787339) (lf 105562780467216) (lf 11476787339) (lf 11476787339)) (lf 1876149) (lf 5436448843) (lf 130307900334251)) (node (node (lf 14161207443) (lf 1335342) (lf 14161207443) (lf 14161207443)) (lf 3154436111) (lf 6241853525) (lf 139104664330421)) (node (node (lf 17044376608779) (lf 138550948364346) (lf 17044376608779) (lf 17044376608779)) (lf 66524279136309) (lf 9150593986187708924056) (lf 3490073)) (node (node (lf 999887088878043278) (lf 138553901154406) (lf 999887088878043278) (lf 999887088878043278)) (lf 106115221553312) (lf 53332287299617) (lf 3342675)))) (node (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (lf 35736342700049) (lf 43435608825863) (lf 7181492323)) (node (node (lf 43432789811215) (lf 119856968712216) (lf 43432789811215) (lf 43432789811215)) (lf 7046897705) (lf 5436465223) (lf 925803)) (node (node (lf 47830836387863) (lf 16643981347) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564863656) (lf 1540279456911474710) (lf 136905641238745)) (node (node (lf 102815008776339) (lf 14630469710) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 53332555817045) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3473779) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 7047094345) (lf 6912794663)) (node (node (lf 82209907429036952849072140) (lf 10469621788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167022219) (lf 132506252353741) (lf 7584161841)) (node (node (lf 118209782161559) (lf 16107044910) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 66526963769431) (lf 16980541660)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 12550815914) (lf 139103322218715) (lf 3391803))) (node (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (lf 1466531) (lf 1663051) (lf 132506789404841)) (node (node (lf 5570207763) (lf 105563719991326) (lf 5570207763) (lf 5570207763)) (lf 11879686285) (lf 102157552558725185994768402) (lf 203416228479026)) (node (node (lf 119307817394327) (lf 138550679928886) (lf 119307817394327) (lf 119307817394327)) (lf 1396146674501828630) (lf 136904298930389) (lf 3547567)) (node (node (lf 1288047087694561294) (lf 15435874405) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3260741))) (node (node (node (lf 7453250302387237781643) (lf 123154966773776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724199943) (lf 5436448781) (lf 129758144315562)) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 7852433429) (lf 1135041811574325428)) (node (node (lf 32437673615379) (lf 119859653066816) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136297) (lf 1558296054712647706) (lf 3490077)) (node (node (lf 18144022470681) (lf 136355548954736) (lf 18144022470681) (lf 18144022470681)) (lf 106115221553312) (lf 1585320401054597152) (lf 3490135)))) (node (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (lf 88521357631641) (lf 98531217785703672605851654) (lf 827491)) (node (node (lf 25840603750407) (lf 128653061865496) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 5302181903) (lf 876647)) (node (node (lf 47830836371475) (lf 12214255662) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827363070096) (lf 122610110881943) (lf 1121531563521802424)) (node (node (lf 120409073901723) (lf 15435874382) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 68725718605909) (lf 3506479))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677861009) (lf 7047028745) (lf 135805324288167)) (node (node (lf 97317584773257) (lf 10469810204) (lf 97317584773257) (lf 97317584773257)) (lf 1417261) (lf 123709085524113) (lf 132507057856689)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852204085) (lf 66526963769429) (lf 2023647)) (node (node (lf 720662262378037388) (lf 126458467762266) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026805) (lf 139103053766861) (lf 3522875))) (node (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (lf 1384611) (lf 99740291179273090748661770) (lf 136905372803241)) (node (node (lf 5570256915) (lf 123155906297886) (lf 5570256915) (lf 5570256915)) (lf 26941189349415) (lf 117661972979858) (lf 8121131061)) (node (node (lf 6789122479188201341064) (lf 119859250413626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 123709622395033) (lf 3244301)) (node (node (lf 122606352326811) (lf 16108003440) (lf 122606352326811) (lf 122606352326811)) (lf 35738222010401) (lf 15101321431) (lf 3211591))) (node (node (node (lf 86321394720907) (lf 131951059927056) (lf 86321394720907) (lf 86321394720907)) (lf 127005875314855) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 1335374) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 14295916693) (lf 16577781975)) (node (node (lf 50031738740763) (lf 126456722931776) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 122610379350171) (lf 3440927)) (node (lf 18144022437905) (lf 811075) (lf 123710025212065) (lf 3440987))))) (node (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 53330676293663) (lf 1876169) (lf 123709890896033)) (node (node (lf 918828892453707914) (lf 10939990040) (lf 918828892453707914) (lf 918828892453707914)) (lf 1384489) (lf 15906513101) (lf 139104127639725)) (node (node (lf 954862087250813074) (lf 15033172003) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607917) (lf 14832803989) (lf 66528305946681)) (node (node (lf 102815008792731) (lf 639043) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 122610245001371) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 106113677910169) (lf 117661167575174) (lf 1908965)) (node (node (lf 79174434898054) (lf 10469269532) (lf 79174434898054) (lf 79174434898054)) (lf 15637881001) (lf 62128917192783) (lf 647215)) (node (node (lf 100615582834835) (lf 14362001454) (lf 100615582834835) (lf 100615582834835)) (lf 102816619602099) (lf 9076770979996205891734) (lf 1711436585663037532)) (node (node (lf 8043618172539944263818) (lf 119861129461846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 33539064487963) (lf 68725987057741) (lf 3309875))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (lf 8265006124671624773776) (lf 14564335817) (lf 1044962122311188646)) (node (node (lf 7674638247921714299016) (lf 136349911810076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 1728595) (lf 132506990543024)) (node (node (lf 31338296188951) (lf 123157516910646) (lf 31338296188951) (lf 31338296188951)) (lf 12416622741) (lf 119311441764505) (lf 3260675)) (node (node (lf 990879889489035404) (lf 15033213024) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723570860077) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 11476770955) (lf 9664053264) (lf 11476770955) (lf 11476770955)) (lf 1876137) (lf 119860459298954) (lf 7315742819)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (lf 3288719375) (lf 6241820755) (lf 139104933028053)) (node (node (lf 7969822190145161560200) (lf 128655343566906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1107986125593821334) (lf 9150593986187843240088) (lf 3326229)) (node (node (lf 720663361889681550) (lf 128658296356966) (lf 720663361889681550) (lf 720663361889681550)) (lf 1441187618913386528) (lf 1008928926708973726) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 125358554317000) (lf 1013431976446263456)) (node (node (lf 17043571204103) (lf 105563317338136) (lf 17043571204103) (lf 17043571204103)) (lf 3288670217) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 47830433718291) (lf 15704809578) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 48934106587159) (lf 1693419987324829752)) (node (node (lf 102814874558603) (lf 16643981379) (lf 102814874558603) (lf 102814874558603)) (lf 136901614297257) (lf 990912328639266970) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 123708011454623) (lf 7047028807) (lf 7047274595)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (lf 90068884478223274941366282) (lf 53331750395921) (lf 7584194641)) (node (node (lf 118208171548823) (lf 1876014) (lf 118208171548823) (lf 118208171548823)) (lf 819754100241744018) (lf 53332287348821) (lf 139104664527069)) (node (node (lf 51131384569883) (lf 126458199326806) (lf 51131384569883) (lf 51131384569883)) (lf 1414163272302936090) (lf 105180088500219139439820828) (lf 3506487))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (lf 811043) (lf 14564270217) (lf 108807456308923179341512744)) (node (node (lf 1543675923) (lf 10603577374) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 6107619411) (lf 203417436569682)) (node (node (lf 84628054252200188107210760) (lf 128655075131446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 136903762043081) (lf 3416479)) (node (node (lf 10551681742394114621454) (lf 131956428636256) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 35738221912093) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 11476885643) (lf 9664315408) (lf 11476885643) (lf 11476885643)) (lf 1026919682631073954) (lf 7315497035) (lf 130307900137643)) (node (node (lf 12013756563) (lf 12214255651) (lf 12013756563) (lf 12013756563)) (lf 11142049619144025096206) (lf 7852466261) (lf 1135043461982748884)) (node (node (lf 32437673631771) (lf 12885450816) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558569) (lf 1794139) (lf 3522841)) (node (node (lf 999887088878010510) (lf 131957099724906) (lf 999887088878010510) (lf 999887088878010510)) (lf 12953518256) (lf 1585320401323098192) (lf 3359063)))) (node (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 53328528744465) (lf 47833655336967) (lf 106993846205060452603936802)) (node (node (lf 43433863553039) (lf 123155503644696) (lf 43433863553039) (lf 43433863553039)) (lf 11879653543) (lf 5436465167) (lf 925799)) (node (node (lf 47830433718279) (lf 16644333688) (lf 47830433718279) (lf 47830433718279)) (lf 1080961228892078224) (lf 1540279456911376406) (lf 136905641238713)) (node (node (lf 120407194820755) (lf 15033172046) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 53332555817037) (lf 3326251))) (node (node (node (lf 13745036271623) (lf 3506547) (lf 13745036271623) (lf 13745036271623)) (lf 106113677893777) (lf 5436416009) (lf 135805324288227)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 837764100167843978) (lf 123709085556881) (lf 7583965233)) (node (node (lf 100615985488019) (lf 16643981358) (lf 100615985488019) (lf 100615985488019)) (lf 3557187605) (lf 53332287348761) (lf 16980476124)) (node (node (lf 121506840682651) (lf 123159932829786) (lf 121506840682651) (lf 121506840682651)) (lf 12550815898) (lf 123709890977949) (lf 3440955))) (node (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (lf 1859747) (lf 50033081294923) (lf 136904835915977)) (node (node (lf 1812127763) (lf 10603839518) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 120410953392339) (lf 2007157)) (node (node (lf 101715631349909) (lf 105565599039546) (lf 101715631349909) (lf 101715631349909)) (lf 1396146674501730326) (lf 123709622493337) (lf 3383707)) (node (node (lf 1288046537603203086) (lf 15436914790) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3293509))) (node (node (node (lf 24740957921293) (lf 9664503824) (lf 24740957921293) (lf 24740957921293)) (lf 56628540203047) (lf 7315628109) (lf 129207784521898)) (node (node (lf 10182981059645284720658) (lf 12885426211) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622097) (lf 14564368595) (lf 16712130791)) (node (node (lf 50029859659795) (lf 123158187999296) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136281) (lf 1558296054712582170) (lf 3522845)) (node (node (lf 18144022470673) (lf 138554572243056) (lf 18144022470673) (lf 18144022470673)) (lf 581699) (lf 12986944727638820388896) (lf 3539287)))) (node (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (lf 88521357631633) (lf 127008023060679) (lf 860261)) (node (node (lf 43432789794823) (lf 131951596797976) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 12322785372643846045710) (lf 876623)) (node (node (lf 30238650327047) (lf 12482723886) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 122609976533143) (lf 1121531562716496056)) (node (node (lf 120409073868947) (lf 15704342606) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 68725718605901) (lf 3522863))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 123705863905425) (lf 14027399367) (lf 128108608413863)) (node (node (lf 114910844559497) (lf 15369207836) (lf 114910844559497) (lf 114910844559497)) (lf 3288703019) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 7896026205551489900690) (lf 12214362166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4094074901) (lf 66526963769417) (lf 2015454)) (node (node (lf 8117288054694580748428) (lf 128657491050586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026797) (lf 121510733389981) (lf 3350935))) (node (node (node (lf 2885902347) (lf 85771570872336) (lf 2885902347) (lf 2885902347)) (lf 1417379) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 5570453523) (lf 15369224222) (lf 5570453523) (lf 5570453523)) (lf 26941189349391) (lf 119860996235410) (lf 8389566549)) (node (node (lf 7969714099905612644488) (lf 123157785346106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 136904298930329) (lf 3457297)) (node (node (lf 122606352326807) (lf 16643981413) (lf 122606352326807) (lf 122606352326807)) (lf 35738221944865) (lf 15101321375) (lf 3342663))) (node (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (lf 127005875298439) (lf 14832738507) (lf 139104396091627)) (node (node (lf 117108257235091) (lf 14362001443) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 14832836821) (lf 16577781943)) (node (node (lf 50031738707979) (lf 128655746220096) (lf 50031738707979) (lf 50031738707979)) (lf 66524279021593) (lf 121510733439179) (lf 3473695)) (node (lf 35736342749209) (lf 630857) (lf 123710025179345) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbee17d83011241 0xbec43382f910d9 0x27ee34c899c85f7 0x27a24fec447081d) (w 0x1a9449a49e993f6 0x1de234bc9e90d2e 0x27a63e0877990b6 0x150444d49fb83a2)) (q (w 0x280642d87c093ff 0x27d44e78541113d 0x28160be81d09407 0xfa43e5c7550f95) (w 0x27ac4ff89ca940f 0xfa43a987c893ff 0x21144214a098f02 0x1c2c506c7c51417))) (q (q (w 0x5f44af4a0f87d2 0x284e223856c9423 0x1e6250ac551081d 0x1de441f479990b6) (w 0x2866422880a942f 0x1c342fa8a1b9086 0x287e10385f4943b 0x20fa510c779100d)) (q (w 0x216c4034a2390b6 0x1ece42d87b2944b 0x289e3868a0d07d1 0xd8a511ca230f51) (w 0x11f44fe4a2986d2 0x28b650d870c9457 0xfa23c1c7550f05 0x166c4624a2f85f2)))) (q (q (q (w 0x48c5024a319382 0x28d61e088c49467 0x28de1f283c11171 0x74a51cc1330a51) (w 0x28f61038a3b82fa 0x28fe103820310e9 0x224c2cd821d116d 0x17cc29a8541134e)) (q (w 0x1e8a520c1f30bea 0xdcc1a947a39096 0x29161e183e29487 0x291e100811303a9) (w 0x1f02524c2d30e65 0xf941d58a4b8f66 0x7ba526c2070786 0x752527c5df045e))) (q (q (w 0x16d44c24a518efa 0x1b0a529c97512ee 0x13dc5154a558cfe 0x16342c5860b0c1a) (w 0x20f43e94a578bb6 0x16be2d784011006 0x752401c5530e3d 0x296e1f38a5993d2)) (q (w 0x202252ec39304dd 0x1cfa52fc85110a6 0x4bc0f54a618dfa 0x213a531c8cf124e) (w 0x203c4064a658eae 0x17cc534c7c914cf 0x1f9e41687e694d7 0x183a536c30d07e9))))) (q (q (q (q (w 0x1d443d64a6f8976 0x17ca538c3570f5b 0x214c3e14a739442 0x29de1f38a7590a2) (w 0x29e60c681910021 0x201c53dc85b0ff1 0x1ed642987b494fb 0x29e44ae4a7f8ef6)) (q (w 0x24140084a7991ea 0x64c0c5818f120b 0x29ec4274a7994f2 0x29ae53583e69503) (w 0x42541c91b0021 0x242400848f991f2 0x23d647a80109213 0x1e34200874d0fb1))) (q (q (w 0x171c2e1840e950b 0x2a2616b83f2950f 0xe6452e4a8b8e6e 0x28562a38a1494bb) (w 0x692546ca6907cd 0x1ea20d2c1a70016 0x283438641a790b6 0x2a460d387c0951f)) (q (w 0x1eba549c70106c5 0x18ac3984a958ea6 0x21143f94a978c52 0x145c54dc77d1533) (w 0x2a7e42d87ee953b 0x1eb43be4aa1907e 0x2a9607481429547 0x1e7a478c8f10021)))) (q (q (q (w 0xdcc4d9479f8eaa 0x103a553c9731286 0xc841ac4aa98b7a 0x250c29a89529557) (w 0x2a7c4034aad928e 0x2ac64298850955f 0x1c723c0c7530f01 0x28043f74ab38aa6)) (q (w 0x25dc1b989d08fdf 0x20342f94ab5928e 0x2a740e747538ea6 0x26b4480826e839f) (w 0x24063e78400901b 0x2ade12982550769 0x2ae6314862b0e65 0x9ba55bcab714ba))) (q (q (w 0x2adc48dc9e51236 0x235a55dc3930732 0x193a55ec8e50d32 0x25c255fc69b0d4a) (w 0x1e32560c9810d32 0x7aa3a6c25b0e9a 0x2b0e0ca878d824a 0xed2562c5dd0e7d)) (q (w 0xed2563c3ef059e 0xeb2564c3b700de 0x216c3f14acb8642 0x2b3625d8a868fc7) (w 0x1fc4567c8530ff5 0x27b432889f695a3 0x2b56267857495a7 0x2b5e49886511269)))))) (q (q (q (q (q (w 0x75256cc30707e5 0x233c4938adb953a 0x2b7e34f893295bb 0x2b8647086a311ad) (w 0x2b8e46b869f11c5 0x2b961e183c11191 0x2b9e45583d31271 0x2484574c6a712e1)) (q (w 0x2bb650481d495d7 0x2bbe57086511579 0x422578c8ed0021 0x6e607185070372) (w 0x25c4579c6a312f9 0x264c35189ae95eb 0x23f647e8010935f 0x42230ac61511c5))) (q (q (w 0x5c44db4af78686 0x13642924af99176 0x94414244d98a8e 0x1b142248662850b) (w 0xc9c1da4afb8d8e 0x189c315871a95fb 0x49c196836295ff 0x111c22686c89603)) (q (w 0x27bc35089349607 0x1a6c34a893293df 0x19d430d49ef93de 0x14d449b4b0580e2) (w 0x1a844e64b07924e 0x16844db4b099256 0x1a4a585c8bb13a6 0x1c32349c629090e)))) (q (q (q (w 0x1d444218b0d8db2 0x98c13483a2961f 0x2c4e17b83e89623 0x20ba419c8451065) (w 0x2c5e3e08b1590b6 0x1b2436284870d21 0x11a258cc267054e 0x2c6e2c5859108fe)) (q (w 0x214458ec6d90e55 0x21463e1874f8e9e 0xa7c1894b1f87ca 0x1cac53a83e49643) (w 0x2c9653a872a9647 0x20c4593c8530f55 0x2cae18f83b49653 0x17da532ca65105d))) (q (q (w 0x60c0f545f79436 0x1cac3a88854965b 0x4e400847519086 0x18a434848438276) (w 0x2cbe1a083b68d23 0xc841f28a4b0759 0x2cce42587409663 0x2cd612d80030f0a)) (q (w 0x1c3236dc6db0e19 0x214c4184b378a82 0x2ce658a883e9063 0x20be3ab882f0da1) (w 0x1d040014b3b863e 0x1b6436947418e86 0x2cf619083548e87 0xf943e087570f52))))) (q (q (q (q (w 0xdcc45047578786 0x292c1d74b3f86e2 0xa0e12882829683 0x2d0e48e83731241) (w 0x2cda3aac7550f79 0x15042fb87bd86ee 0x95c31286188bef 0x2d163d9884e966f)) (q (w 0x16ac3934b47875a 0x1bc03886769693 0x2d1e5a3872a9697 0x2ad41bb8227112d) (w 0x130a5a6c9d1069e 0x2d3e36286c70892 0x19ca5a8c37307d1 0x1b5c3684b538cfe))) (q (q (w 0x14142e94b558e66 0x2d6636b873496af 0x23525adc67f0e61 0x1bdc30c4b5d86e6) (w 0x2aa62dc8aa896bf 0x4a42914b618b12 0x164c5ac4b63942a 0x2d9e1a286f296cb)) (q (w 0xfba5b4c4fb09b9 0x194c3614b6b870e 0x2dbe282873696db 0x26923f4c84b0fd1) (w 0xbdc43e4b718db2 0x2dd617c8b73926a 0x260a17dc2fb16e5 0x16cc2074b7386ee)))) (q (q (q (w 0x2de61e488b096ef 0x198a5bdc4ff081d 0x2df636186c70546 0x2dfe2a18549081d) (w 0x1fea5c0c55b081d 0x2ce43694b27964e 0x1bd25c1c6d90e1a 0x2e1638c871f0692)) (q (w 0x1c325bbc5b116ed 0x2e2636c8b878a76 0xc6618d82630631 0x1c7a18dc4f909bd) (w 0x2a243494b8b8546 0x221e44380108d27 0x10040018b330f9d 0x97612e80108f9f))) (q (q (w 0xe8a544c0f109bd 0x2cce1f983f1053e 0x2e125c6c4bb081d 0x7b25c7c7190c56) (w 0x12143054b918146 0x10242b48b938c1e 0x2a1412d4b958806 0x1834223860a950b)) (q (w 0x2e662808730972f 0x17c25cdc441084d 0x10242eb4a8d951a 0x12cc2fa45d58baa) (w 0x28e650a8a388baf 0x2e762ef82291585 0x2e7e38c82a70e39 0x7445d0ca210be1))))))) (q (q (q (q (q (q (w 0x2e9608a81d09747 0x1dea194c32906c5 0x29fc0e94ba790a6 0x2ea61e18203075a) (w 0x2eae12184b70c19 0xe601c837f029d 0xd521bfc6fd0c31 0x133c1908575164e)) (q (w 0x115c22d87ce8c33 0x112421f8648964f 0x16240388468975b 0x2a8c0ea4baf8b16) (w 0xf4c1f24bb186aa 0x2ed654783e49767 0x250a5dbc19d076d 0x178c2f28945099e))) (q (q (w 0x2eee18686c49773 0x17d25dec6510d91 0xfc25dfc517155e 0x2e9c3fd4bc18466) (w 0x5f42bb8a05174f 0x2f1637b871a9787 0x2f1e2ae8557081d 0x2e025e4c64d0d91)) (q (w 0x12d45c64b818aaa 0x11640b88576971b 0x2f361a283b49797 0x74c5e7ca210be9) (w 0x7425e8c0950952 0x14dc54e4bd382de 0x119a5eacba5022a 0x220a5ebc40f09ae)))) (q (q (q (w 0x15da5ecc85d03ee 0x29f42f84bdb8b32 0x203c41b4bdd8aea 0x1c2a5efc7ff0d9e) (w 0x1efc3f04be18d6a 0x1176001845d0e96 0x79a3f0c18903d9 0x1fd2051c0a3044a)) (q (w 0x2f8e1aa8a95952a 0xd525f2c3b7123d 0x2f9e0e88aa39546 0x1fce3f98a190be1) (w 0x145450cca9b03a9 0x2fe05f815c97d3 0x7425f5cbcf03a1 0x17d254ec123153a))) (q (q (w 0xe341b24bed894a 0x1f642004bef84f6 0x2fc60b088888fb3 0x1ea25f9c1351111) (w 0x1ea61aa85f1144a 0x1c62512ca750e59 0x297c3934a758d76 0x1fd640787f497eb)) (q (w 0x2eca52eca5d07e9 0x1ec25fbc8110f96 0xc429247b18f9a 0xf0c4904bf98a42) (w 0x2ff61e483ac97f7 0xfba5ffc24107e1 0x1ec41ac4c01861a 0x17cc51081d29807))))) (q (q (q (q (w 0xd8c0178284980b 0x81c4674c0786c2 0x302e0e088aa9813 0x2482606c12303a1) (w 0x303e0f9820707e6 0x219c444831114b9 0x81c10282011242 0x297649788ed03e6)) (q (w 0x202c608ca990a29 0x191414c871e9827 0x1f4c2004c158cb2 0x191401984268fa7) (w 0x30663268c178c86 0x222260dc6510e31 0x2d0c1bb8c1d8482 0x5a46054c1f923a))) (q (q (w 0x308657389209817 0x308e22f85b30b11 0x1c9a330c29d0cc1 0x5f42bb4c258dae) (w 0x1f5e3eb8400984f 0x1b5c2f78a1b0e11 0x30a639b87330b26 0x150429281291111)) (q (w 0x2940084c2b8a5a 0x61442181ef0306 0x298c46788ab10ce 0x7cc10382130436) (w 0x219a421c50d11da 0x81c10289210622 0x1ffe40787fe91db 0x1fe2531c1a10b21)))) (q (q (q (w 0x48c1aa4a019402 0x2fde5fb85f0985b 0x19cc338807308cd 0x2d0c1be8bf2985f) (w 0x28341f24bf39242 0x183427f860e9863 0xeda61ac73d1867 0x19343844c37830e)) (q (w 0x24dc60b8b071873 0x30f632886c29877 0x30fe0f5806b03dd 0x219a620c37d1769) (w 0x2b9c04a89210486 0x213c3bd872b03a6 0x1fe43fd885b10a6 0x24e445581710aea))) (q (q (w 0x2540e947f983e6 0xd8c01783608ff7 0x310e04a886690b7 0x2bda622c38b0e39) (w 0x95419840e581ca 0xa0612882808663 0x1bca377c62b0ddd 0x18ac37a46f38c56)) (q (w 0x186e12b861a8deb 0xada197c255065d 0x94c15c42b784a6 0xaee12982ba8573) (w 0x1a3a378c62b0de1 0x189c331468f8c52 0xbee1ec82fa8cc7 0x2d9a57bc25716bd)))))) (q (q (q (q (q (w 0x95c1bf4b5f8c56 0x2d9e37b8c1a86ff 0x193a157c24b055d 0x188c372464f8c3e) (w 0xc9612683248dcb 0x135233ec6210cf9 0x92413c44d587f6 0x10761fb841c84f3)) (q (w 0x2afa127c24f0c2d 0x4a426c46178c3e 0x2afe0988bee89b3 0x11725f7c6f71829) (w 0x95c582445d87f2 0xfe61fc8b26960b 0xa3a4c7490005 0x1d14001474b8e96))) (q (q (w 0xe3a380028e8b 0x96a3a3c78504b5 0x1e2412d47858f0e 0x96e3c5825a8f0f) (w 0x10023c4c7d10801 0x20ac35444018faa 0x1dce42987728d53 0x1d7a3b5c8450ed5)) (q (w 0x203c3b6475f905a 0x1dd640787748edb 0x1dba3b0c7cd0ec1 0x1f343bb476f8f9a) (w 0x1e2e42588128eef 0x1e3a3e6c84b0fb5 0x21343c2478f9096 0x1e2642687888f0b)))) (q (q (q (w 0x1d123e8c83d1039 0x20f43c34745907a 0x1f4e41e87d28f0f 0xa3acc8290eb1) (w 0x20a420040039052 0x1d2640287488803 0x1d9a3eac8050fad 0x1efc3cb47678f7e)) (q (w 0x1d2e3df874a8f2f 0x42128c2510021 0x95c008426184c2 0x94e129801084af) (w 0x4212ac2550021 0x2334008425f84be 0x1f5e48680108f7f 0x423edc9130021))) (q (q (w 0x245c00848059152 0x204e4878010901f 0x9ba008c8650021 0x3413740098012) (w 0x3e007826e801b 0x93e30e83fd049d 0x2d7a137c6250c35 0x1bc58243fd89f6)) (q (w 0x20761028bd08c37 0xada414c20117a9 0x1ed41d6482b860e 0x20f60b98bfc905b) (w 0x2116006800904a9 0x1b1a425c3c107c9 0xfc4490484d8916 0x219603782ba90a7))))) (q (q (q (q (w 0x1452454cba703a5 0x48c466c70d1542 0x1dea486c91d183e 0x282c387482d905a) (w 0x5c4606490f8efa 0x1b2416b86909227 0x4743a549178d86 0x1d32582c1d50242)) (q (w 0x28941f34b2787a2 0x2f463098c1896bf 0x1c7c590c2d71641 0x2f563288bbd0d86) (w 0x172425b82390c19 0x305617883e697fb 0x30661f48a0d0e1d 0x1b1c36182f10c9a))) (q (q (w 0x3c0048af09837 0xe4c1838c47801a 0x24bc1f883f30732 0x6a600381a89893) (w 0x222445581711749 0x312e0f982410476 0x2d7a514c31f1451 0x1b0c364867905e2)) (q (w 0x19ec49a4b5f8ca2 0x1df429d8c10989b 0xf0c0c9891e9823 0x313e5d983e51156) (w 0x7fc4558189119d 0x31461be8c4f0416 0x15dc629c4d307f1 0x1a8c4924c558aea)))) (q (q (q (w 0x19e43934c579262 0x316e540857498b3 0x31762ba8ad10a29 0x317e267853b022a) (w 0x318641b87ff0ae9 0x184c0f686cf02d2 0x2ee2628c2f0176 0x1ff450586ad0e15)) (q (w 0x2ec46781710aea 0x24cc1f883f306d2 0x22ac2c987270cf6 0x1a4c37e8927099e) (w 0x315c49a85fb0e7e 0x24a449b89390db2 0x103c2e185c50b62 0x2f9205dc607125e))) (q (q (w 0x5a40b986ad863e 0x29ec58a85750da6 0x22ac2c980bb109e 0x1cfc37e8927099e) (w 0x24dc49c86d90bf6 0x24a462b85c30b8a 0x2ee497840f0b62 0x1f2c5058be107c5)) (q (w 0x2b9c395885910aa 0x1bfc05d89211686 0x17142c985fb0e7e 0x170c49c89370db2) (w 0x24d462b892f081e 0x222429d890c8177 0x24361178241119e 0x2b9c592cb251765)))))))) (q (q (q (q (q (q (q (w 0x7cc267890d1242 0x1bfc61a8927183e 0x171445585930dfa 0x24e436c85b11252) (w 0x30bc499490d8b86 0x1c9c30986790cf6 0x29ec419884f0d9e 0x133c0b885750ffa)) (q (w 0x17742ef8927119e 0x164c05d890d0e7e 0x16c449485c51156 0x170c49c89370db2) (w 0x24d462b892f081e 0x184c33c8c2e8177 0x20cc42786cf0e4e 0x19ee2ba87fd14f6))) (q (q (w 0x14ec466c1191199 0xfc462483691112 0x2c925f0c4cf0db2 0x24845a18ae7041e) (w 0x1bfc493891d17c2 0x1304433873f0dfa 0x22ac2c985fb0c0e 0x2c9649c86d91252)) (q (w 0x133c0b8867b15bd 0x177c4938925119e 0x2c94486873f0bba 0x24dc36c8c570176) (w 0x22ac2e189390b26 0x103c2d889290b8a 0x1bdc39f40bb925e 0x24d434c89248cf7)))) (q (q (q (w 0x24345b38c56921b 0x24bc207850509fe 0xe6c62340bb8176 0x15d2592c92f072a) (w 0x5c45d28be1974e 0x8bc12088cf1112 0x316c3954c6383e6 0x1b1a62dc3c902e6)) (q (w 0x14240e04c658d06 0x5a40b887351156 0x31a61908be698cf 0x16841e98a770e55) (w 0x31ae1078a778db2 0xda45f9837d17e1 0x4546084bf19242 0x233c2678c4b17e7))) (q (q (w 0x30461208889045e 0x2332625c1190a29 0x1d4438648cd86ee 0x106c2cf87ce8ea3) (w 0x1464395817b02ee 0x1e0c3fa885503ae 0x133c41c88371066 0x30bc35d8c168b3f)) (q (w 0x4741fc849e98db 0x167c3f381210a22 0x31b430986cf106a 0x1a8c34f89311266) (w 0x23ac491892d0db2 0x15bc497840f09c6 0x219c04a84cf0942 0x249c29c89250982))))) (q (q (q (q (w 0x184c36b86ce8a23 0x20c433f8c6d0e62 0x1a7c3bd89311266 0x2fa22cfc1d30d46) (w 0x20d629d811503fa 0x25441a8c491111 0x130443384cf124a 0x249c2ef88cf0c22)) (q (w 0x31be05d860b0bba 0x21428582690de1 0x71c0c5818f09c2 0xf0c081891f0382) (w 0x15bc391851115ce 0x103c41a88890e7a 0x133c4928095125e 0x233c30884c110ce))) (q (q (w 0x182c2ee89270bbe 0x243463789210176 0x319c2cf4511926e 0x24942b7892f081e) (w 0x20822cfc927099e 0x104c1bd864f0e96 0x1c24090811d02f6 0x7540e985130e1a)) (q (w 0x20c43c187f51082 0x184c3678839106e 0x1a7c498893318da 0x24e436c85110d46) (w 0x31bc49082030b3e 0x233c43384cf012a 0x17742ef84c1124e 0x182c30889250e7a)))) (q (q (q (w 0x24dc05d88eb1246 0x144648686ab0ade 0x167e3678bd10e11 0x167c36c8b5b1271) (w 0x1a8c34f89311266 0x1fc454f8831107e 0x249446781150a2a 0x133c296873f0bbe)) (q (w 0x19fc56f459f924e 0x319e49c873117a3 0x2474637c6ff1261 0x31c636c88cd0d46) (w 0x133c2cf892518ce 0x155c28089271112 0x103c288852d0a86 0x243449b80bb125e))) (q (q (w 0x167e33f8c2e8a23 0x1464090811d07f1 0x2b3c54c85790932 0x5c40e9877b0efa) (w 0x219c46788ab012a 0x222411f8229046a 0x23ac496853b0a72 0x12642894c7383e6)) (q (w 0x1df45678a990af2 0x2540b881d30ef6 0x8d443388cf1156 0x31cc0f9823f0452) (w 0x31de08a851498eb 0x20fc2ef8a9f119e 0x1b64638870d0e7e 0x2d643864c7186fa)))))) (q (q (q (q (q (w 0x1cfa5acca9f107e 0x24c42ef8c798dfe 0x46420c88cf123a 0x2d6428a8513022a) (w 0x22241be8c711272 0x30444908c7318ea 0x24c25acc925099e 0x31ce2ee86a314c2)) (q (w 0x31d633e87d51049 0x1a8c4984c7b8596 0x249a63fc6fd18fb 0x24942718b5918e6) (w 0x138e497840f0176 0x319a5acc81b0c9d 0x138c2884c8198e2 0x2940f744e3926e))) (q (q (w 0x106404a81ce8a23 0x3a40388af0839f 0x14945fc85890b16 0x1b34386441989ae) (w 0x247460f8c8386aa 0x24c43d68a0b18f2 0x2e940e788350efa 0x233c29d8115012a)) (q (w 0x7cc120822f1112 0x32162ed873e839f 0x313c3518c6f183d 0x31be0f987790f82) (w 0x2b9c444853b1881 0x1fec46782230452 0x7cc39186d918de 0x19fc39b4c6f82d2)))) (q (q (q (w 0x31bc644c939190f 0x5a40e78921190a 0x182c492858b175e 0x2ec30484c110ce) (w 0x25441a4c6f8bb6 0x8bc44488cf1917 0x14ec6404c8d8482 0x29645d94c8f9112)) (q (w 0x1bfc48e8c1f0246 0x7cc35189310e7e 0x8d44558c8d1242 0x249411488cf012a) (w 0x249463384c110ce 0x13ec6468921191e 0x24bc2078c6f098e 0x1304433860b124a))) (q (q (w 0x29662ed80bb0c12 0x29644938c7f0831 0x24bc207890d124a 0x24a42ed89370176) (w 0x31e448e441989c6 0x319e0fe8ba494b3 0x233c190819d123d 0x1e0c3d88c6706aa)) (q (w 0xddc08c870d1092 0x1a8c4988c79123a 0x5a42ed84c110ce 0x90c0e7886698cf) (w 0x5a42ed8c670c1a 0xdf45478c50839f 0x24e436c81cf1242 0x162c4928baf16b6))))) (q (q (q (q (w 0x222448681cf8bb6 0x13dc2ab8501124e 0x24a420c852d0a86 0x2ec497840f09c6) (w 0x4cc5784419926e 0x11bc22e44e396c6 0x2a3e2d08c5a88df 0xfd25b1c6991269)) (q (w 0x2b64592871f0d82 0x182c39e8611121a 0x103c20c85550176 0x302c3fd4c51925e) (w 0x20e43e587831766 0x1c7c30983690d9e 0x194463686d70a12 0x80c351893116ce))) (q (q (w 0x248448684c110ce 0x233c492861118a2 0x249c2ed8929099e 0x182c39e85df0bba) (w 0x103c20c85550176 0x2d6c5b14c0b925e 0x249460589390dce 0x24bc20784190176)) (q (w 0x1cd2605c92515be 0x16846314c518dce 0x31f262dc23b1156 0x22ac57385a116be) (w 0x2c843614c639272 0x1a8c5ea89309643 0x316c4908c630472 0x180c49384cf121a)))) (q (q (q (w 0x314449c873f0bba 0x103c20c85550176 0x24a460581f3125e 0x1bdc63e40bb924a) (w 0x106449280bb17ab 0x302e0b481d08177 0x162a628c6f70d2d 0x321405d4c5b82d2)) (q (w 0x2ec37b8c568177 0x194460b40bb8832 0x315e34186c48833 0x24844998c491899) (w 0x1cac3098ae70ce2 0x20cc42786cf0e4e 0x15d444487fd14f6 0x24e40b886d918be))) (q (q (w 0x11fc2e48a871156 0x2ec49785930916 0x16842ba4c4d899e 0x12d45b14c6382e2) (w 0x233c626861118cf 0x2e4c2ee85df124e 0x313649b89250176 0x2ea636c5fd0e7d)) (q (w 0x322c4444c6f98ce 0x8e611c823510ce 0x1c8c36c85a10ff1 0x1a2439b47f99156) (w 0x24e434c8935190b 0x233c26782390ff2 0x18242ee85df124e 0x249405d8c6d18de))))))) (q (q (q (q (q (q (w 0x31364948c4d126e 0x29dc4938c111241 0x2df445582f10dfa 0x182424585c90d8e) (w 0x24bc34c8935096a 0x24dc39e8b9303e6 0x31bc3044c6d8176 0x1cf463689390b8e)) (q (w 0x24a449280bb189a 0x31b618f83b6989b 0x15ca637c8330ff9 0xb42954bdf97be) (w 0x1c2432686c29917 0x1cfa647c7fd1416 0x319c3064c918bf2 0x319e05d89251922))) (q (q (w 0x15cc40a859d0fa9 0x1b3c24c8413049e 0x20fc54f8b150a26 0x2df4326862d0e12) (w 0x19943408c8f0d86 0x167626786d908d6 0x17fc493890d15be 0x24b44978c670bba)) (q (w 0x14b449280bb1246 0x323c2b94c67926e 0x24cc2c9848b08b2 0x2d8c25a859d0c1a) (w 0x248c496892f099e 0x1cf449b86d90176 0x324463f89269923 0x319e4928c670a5a)))) (q (q (q (w 0x2ec342868913dd 0x24e405d85c70e6e 0x319e626892918ce 0x311a63fc47f0ce1) (w 0x84c5464c47925e 0x324e2c987369923 0x325e4928c9597a2 0x202428984950bdd)) (q (w 0x32663fe8acf1532 0x12642f78aaf0a25 0x2abe64c85730926 0x249c267890d192e) (w 0x1cfa64bc9251256 0x24ca64cc8cf0bca 0x24d464dc69f190e 0x249464ec5930d32))) (q (q (w 0x328614a864e993f 0x323c651c6d70e65 0x2b3c40485ef0942 0x1b3a652c699126a) (w 0x184c4038b151946 0x115424986710bde 0x329e34f89330ae6 0x130c283831117e1)) (q (w 0x1b0c6438485081e 0x1c24386864d0d8a 0x328c33f8937125e 0x2222651c80b1416) (w 0x179410c8525025e 0x23b418888cf1242 0x128425486c710ce 0x131c65185ef0be2))))) (q (q (q (q (w 0x24cc33f8ca5194e 0x327c34c89350d3e 0x24e4492892b192e 0x133c5574c97926e) (w 0x24c437e8927155f 0x24ac64b8c9f0d46 0x325e49c8929124a 0x327e2f2812f0a49)) (q (w 0x328e2e685cf081d 0x32a64558ca58e6e 0x1cca655c92f03f6 0x24841f48bf10696) (w 0xc3c1888309188e 0x12a4363886705e2 0x32625f8c5f30942 0x32b633f86fd1956))) (q (q (w 0x32a649781711951 0x15dc657c49b03a5 0x1a7c499867f1952 0x20443c18699126a) (w 0x3264658c80714f6 0x1a8c49886fd1967 0x32a464f88ce996b 0x29ec2b98577098e)) (q (w 0x2fc42f987c10926 0x1bf433f8cad196a 0x1a7c49889351266 0x249464e86a30d32) (w 0x15044448b071252 0x24e44958c97126e 0x2f465e8893897e3 0x2f925ccc4ff1731)))) (q (q (q (w 0x323c2bb816902e6 0x30a436b83450926 0x311c361864d0e66 0x1b1c36182cf0caa) (w 0x11fc24288ab0cea 0x2e6420787370b9e 0x1a8c34f89311266 0x24dc495892f17a2)) (q (w 0x311a5e8c52d1272 0x2f444924c978612 0x32544948bf1121a 0x243649c8925121a) (w 0x2f0439983930de5 0x179446782071242 0x148407684de97a3 0x107c5e885218a52))) (q (q (w 0x1cdc59b837f0ba6 0x19fc2018405185e 0x17a44978939121a 0x15044448b070a5a) (w 0x31244904bd1926e 0xb2c33e48439086 0x31525f8c7270e56 0x190a62ac1d30032)) (q (w 0x325620f86fd0ca6 0xeda64ec6fd16f9 0x247c3798ca9868a 0x1fec0be81690e66) (w 0x219c29085e5119e 0x20443618783097e 0x17cc202841f0ca6 0x15bc2f48bd1121a)))))) (q (q (q (q (q (w 0x19fc58386fd0a5a 0x9a43794bd19272 0xa5c11987330626 0x1b0c32485d30182) (w 0x107c32987370d8a 0x17cc65a8403080a 0x15bc2f48bd103e6 0x1a8c4988b070dfa)) (q (w 0x19fc49b85411112 0x2f4634f89331272 0x233c0b888a90aed 0x243411882251156) (w 0x12a436188670ca6 0x12842f68493092e 0x17a449c867f17a2 0x24c434c89350ade))) (q (q (w 0x222434f89330d46 0x233a5e8c9370a82 0x184c3684cad94ba 0x24842f28c08996f) (w 0x2812421cc491086 0x2f6a604c17d18aa 0x11ac3ea4c49995e 0x184c1278c2f102a)) (q (w 0x5a41db831f0da2 0x233c604891f1892 0x1c9c33c873f0bca 0x1e0c53d8b151562) (w 0x17cc40888071012 0x23ac491892d1086 0x1bf434f89330ade 0x210e36c86a31262)))) (q (q (q (w 0x302436881690d59 0x1e0c53d8b1503a6 0x233c5f88859109e 0x93c5ef84c7193e) (w 0x1f4c3ea8823102a 0x17b424984970946 0x1a7c4758923125a 0x1a8c49886fd0a5a)) (q (w 0x8741138c208bdb 0x149c208849e8d5b 0x1b4c08584c70ae2 0xedc04a831f03aa) (w 0x5c4455823110ce 0x3024624891f02d2 0x2ac439586ad119e 0x1e0c3f18a7b162a))) (q (q (w 0x17cc40888071012 0x1b642f6884303e6 0x23ac4968bd10e46 0x14fc2968699126a) (w 0x24c458386fd0a7a 0x24dc2a088890d46 0x17b609a82808ae3 0x2eb42938297005e)) (q (w 0x1b0c4768cb5083e 0x1a7c499867f0d8a 0x24c437e8c9f119e 0x32ac65a46ad8d46) (w 0x327c46786ad0ca6 0x1bf434f89330cfe 0xc4a356c6a31262 0xa8c1678225044e))))) (q (q (q (q (w 0x1b1c3618675119e 0x7cc242847f1962 0x154450a890d0e6e 0x15bc2f4892f0d5a) (w 0x201c53d8ca7098e 0x15c434c89350cfe 0x154649c869f1266 0x219c356c31107e5)) (q (w 0x7cc10c82171242 0x233c62181d49087 0x1b0c2f2810b097e 0x107c32985210a4e) (w 0x1a8c49886fd080a 0x24e433f856f1966 0x24c437e869f1266 0x2f4640887830d46))) (q (q (w 0x2e642b68a1316d9 0x1544444884317a2 0x201c53d8ca7098e 0x24e433f85710bd2) (w 0x1a7c4998699126a 0x24322a8c6a31262 0x12840f986c30ca6 0x19fc2f485ef0be2)) (q (w 0x24d42b789390aa2 0x24cc35189310d32 0x15c455789270d3e 0xa543c48b588aa3) (w 0x15cc384870d099a 0x213c42a8a7b1416 0x1f4c26685729087 0x2fc433c8823191e)))) (q (q (q (w 0x129425188430e4e 0x1a7c35184a10926 0xffc5f848438db2 0x1d3441088270c9e) (w 0x1c3416582950676 0x282c393872b0e12 0x17bc404880b1562 0x154436c8843104f)) (q (w 0x24dc4758923125a 0x1a7c3518699126a 0x93c36845518ae2 0x166464d89388ae3) (w 0x1a6449a85510b26 0x110c21f86c28aa3 0x1b1c22486c49087 0x284e1e8825a921b))) (q (q (w 0x1b225acc3e91241 0x107c3244bd18622 0x222408a88ce97bf 0x30261f88bc10442) (w 0x233c2f1818903d1 0xf7442941cb8396 0xf76240846883d3 0x42c0f980890395)) (q (w 0x214e2c98c888397 0x30863848ca10e19 0xf0c1f483510649 0xcd417883111242) (w 0x30245fd83249887 0xcd619a836906a2 0x2f961e18c4f17c9 0x2f94490823707e5))))))))) (q (q (q (q (q (q (q (q (w 0x1344621831f066a 0x17ac43385130a2e 0x16ac45584950952 0x2f962f18cac866b) (w 0x64c48f832114b1 0x131c5fdcbe50b16 0x1ca419a86cf0bea 0x2c545588a670da2)) (q (w 0x210442387cb153e 0x93c6108849107e 0x1f5440d88150f4e 0x164c491892d0f12) (w 0x1b642d389310d56 0x1a0c33c85ab1156 0x163a19ac69f1266 0x30ec0c98c498cd6))) (q (q (w 0x2d0c1e186ff123e 0x1c341b48c091242 0x202c5588a0b0e52 0x2c1c49389371012) (w 0x6246564c4f8cf2 0x313c2fa8be50b16 0x145c2638683160e 0x313e58389270a26)) (q (w 0x1c340f9836903d1 0x202c41f87290bea 0x1fc454c8a9f1562 0x10ac2528413189e) (w 0x249c2c98679066a 0x22ac49b86d9160e 0x24cc49488530b56 0x154435189310d3e)))) (q (q (q (w 0xf9c62186d083d3 0x212441f87cb162a 0xc44384824f1242 0xbc426888150f4e) (w 0x145c3ea88670c9a 0x17ac36186c70a26 0x128424a84a50952 0x169c34f8923125a)) (q (w 0x303c46743358db2 0x162433a85e3059e 0x145c0e5849e8bd7 0x247c0c483b68397) (w 0x1e9e10383c3119e 0x1ca43d38ad91241 0x7cc5fd82bd0cfa 0x1b3c2fa831f098e))) (q (q (w 0x2c545588a670da2 0x93c41f8841108e 0x206c41188151842 0x24b43c487d30faa) (w 0x1a7c49886ab1246 0x32da33ec8ab0db2 0x1bfc1b18c3b063e 0x42c4938c091686)) (q (w 0x1b64583870d06d2 0x202c58a8a0b126e 0x1e9e58385f5100e 0x17ae2c485eb17c9) (w 0x22242618103017d 0xda40a386c30d8a 0x282c384870d0c9a 0x117c0e5840f0fca))))) (q (q (q (q (w 0x1e9c0f985eb08aa 0x144c28b84c70216 0xcd433e842b0826 0x249c2c985e9125e) (w 0x24dc36c85a7160e 0x24a442985ab1156 0x1a8c498869f1266 0x308205fc1e90aa2)) (q (w 0xada0a3c7891036 0x184c33982cf186e 0x119436986cf063e 0x6242c5858d098e) (w 0x17d447688cf0bc6 0x193436186c50942 0x20c4405883f0e12 0x2fc3f88a99153e))) (q (q (w 0x16ac36c88ab03d2 0x2c1c2c9893710a6 0x1544494869f1266 0x2fc2d18c88817f) (w 0x2fe2c9869f1266 0xd4448e86ff06c5 0xda408586d3063e 0x2fe05f8b628397)) (q (w 0x1b4436780df09a9 0x1a0422f867083d3 0xd462f0873e866b 0x1a8c49884138dfa) (w 0x2fc2a8867d9252 0x1ca416383e6817f 0xc441fa478987a2 0x2ac45f847a7846e)))) (q (q (q (w 0x1f4c0a388231082 0x1f4441141478db2 0x2ac441f8bf11842 0x132c28987f1153e) (w 0x125425284a3028e 0x209c36c869f0d46 0x51e34f86a30db2 0x24b434f89331912)) (q (w 0x24d449b88eb1246 0x1f4605f8699124e 0x1d2a0e5c1cb0a29 0x134405a8091011a) (w 0x20843a681cb00ee 0x1c346108333052a 0x30a439986d70de6 0x1d8454f8b151416))) (q (q (w 0x2044403880b0422 0x128425f85ef10ce 0x24344558a5505e2 0x2aa42e0842b0ca6) (w 0x24cc49c867f0b72 0x1a8c34f81471262 0x23ac491892d125e 0x249c2a88929126e)) (q (w 0x1f4405f8699126a 0x17c203bc5510cfa 0x17c2046c72b14be 0x2d1a048c3e514d2) (w 0x22ac48f83c90642 0x16440b481910342 0x2bc409a8465123a 0x14b4615852517f2)))))) (q (q (q (q (q (w 0x1b642a088890bc2 0x2fc453281e8828f 0x205441287e9049e 0x219a0e5c7d51202) (w 0x17cc46784bf040a 0x11c533812f08a6 0x1b3c09a8281106e 0x184c51c85290c92)) (q (w 0x103c64a841f0ca6 0x135c0e5846b0946 0x24bc3328147098e 0x14fc2968923125a) (w 0x24a42f0853d0a6a 0x1b6435585411112 0x31f456f86fd0c5a 0x1dc2a88b07017e))) (q (q (w 0xa5c2f640bf926e 0x243451c85290c92 0x2aa42de841f0ca6 0x178449786fd190e) (w 0x138c29141478cfe 0x24bc39b8aa91086 0x15fc39b41cb8bc2 0x19c422f84650396)) (q (w 0x2b7c33f8147166e 0x15044448b070a5a 0x1544494893700ee 0x1de5b180bf1272) (w 0x9e205fc0430551 0x160c1db41478f22 0x192c22186448397 0x51e3a4814689c7)))) (q (q (q (w 0x32422a8cc130be1 0x108c294457f8782 0x29cc0e845ed8dfa 0x111c2268a548cfb) (w 0xad40c783b88fa3 0x163407884dc8fcb 0x16cc22f8c230fd3 0x2222411c5db0812)) (q (w 0x1824296855d039e 0x10142ed892f171a 0x90c6468866839f 0x15744448c711242) (w 0x2e3452b86090a5a 0x176c4938937125e 0x209620280771256 0x12d4626852d0b39))) (q (q (w 0x24dc491892d125e 0x1dc49580bb1252 0x88c11c88ce8b3b 0x209e5c6860c8473) (w 0x131c26e80f11049 0x21063218930904b 0x2ec49388230b39 0x167656f80771256)) (q (w 0x24ac49b8825039d 0x1014201892700ee 0x22241bb8a58839f 0x2096296855d0e1a) (w 0x1c34490853b1839 0x7cc63c8c1f1766 0x1f2c50588250c1e 0x19e4393885910aa))))) (q (q (q (q (w 0x31f425d86530d86 0x73c2c985b71156 0x1b6403b892b124e 0x167420286ef126e) (w 0x320444441cf9272 0x3044296855d1242 0x24dc49788270c12 0x1dc49584bb080a)) (q (w 0x31e463e4825899e 0x157444488cd123a 0x176411c860f0a5a 0x73c49484cf104a) (w 0x100c49b86d9124e 0x1bbc03b892b0976 0x73e49c859d080a 0x176c63386011899))) (q (q (w 0x1a8c30988408b3b 0x14543f888310d9e 0x11042268889022a 0x1fe2300c52d0aba) (w 0x1dc49589370472 0xfe211cc927099e 0x146429880d90242 0x15cc36984990a26)) (q (w 0x213c54f8a7b162a 0x194c36186790e4e 0x18442c986a31262 0x10ac25d86010472) (w 0x233c49484cf0b3a 0x73c39e85df0bb6 0x24dc475892d0db2 0x1dc49589271272)))) (q (q (q (w 0xacc1dc40d996c6 0x209c2a1860a839f 0x12d405d42398bba 0x1482298c6090976) (w 0x14822a1c405087e 0x180620286fd083e 0x18262018653122d 0x1dc4958c7301b1)) (q (w 0x2ec243873681b3 0x29ba377cb970c1a 0x1a7c4998b630fa2 0x2a1c06c80771256) (w 0x24ac06c892f0dde 0x321406c46ef80ee 0x1dc49580bb16c6 0x20962988b628ff3))) (q (q (w 0x2b7a234c4690b19 0x24ac06c85310fa2 0x14c63fc8b6300ee 0x29546178653166d) (w 0x24cc5b187f98cfe 0x171c2da86070d3e 0x24bc3778531150e 0x14c603b892b01b2)) (q (w 0x100c25d87f915bd 0x14c42ed80d90b3a 0x1de5b180771256 0x24c4499865314a9) (w 0x42206cc6a30d3e 0x3860b2816701c2 0x36634c80d91269 0x233c2f18bd50e7d))))))) (q (q (q (q (q (q (w 0x16ec207453180ee 0x1b5c5e2459d8b7e 0x2ac41f2872b06d2 0x17cc40888090f96) (w 0xaba377cb5f0942 0x17b23c3c7870f26 0x194437747938276 0x14c629889288ddf)) (q (w 0x129c49a865b14a9 0xe2c1f748418942 0x190c01982809087 0xd0419848538c8a) (w 0x215613f836706ca 0xfa248bc52d0e39 0x325c261493786d2 0x28e636286c3053e))) (q (q (w 0x103a52cc65b081d 0x1da52fc54f0a8a 0x10444144a658cf6 0xa640b488890c92) (w 0x19ac623858f073e 0x13ec60b8a390d06 0x1c7c37584050812 0x24bc3288b67170a)) (q (w 0x20a649386f71256 0x24740e78321123d 0x2d8a48fc38b164a 0x178403b85311052) (w 0x305a414c92914ca 0x24da5a1c6430882 0x204438d89210f96 0x130c2fa85010622)))) (q (q (q (w 0x23b425084471456 0x19ac36286c305e2 0x24ac03b892f08be 0x156420749378a5a) (w 0x4544448b478ac2 0x1b0c476868115ba 0x128424a8497177a 0x14b449381c9125e)) (q (w 0x4545f54b5f8ca2 0x163c44481690402 0x2f9629684f70ab2 0xd8c5f8c3450de9) (w 0x222448e8391178a 0x1bdc08581150246 0x297434185ea97f7 0x17ae2c7816917d6))) (q (q (w 0x1b5c490891f0e35 0x202c36786d5143e 0x14543f88a991062 0x2fec2f584c70b0a) (w 0x178449386f717ca 0x24dc5af86510a5a 0x24ac3288b430c26 0x2d8c2f080770dee)) (q (w 0x14c44948a651052 0x131c62d8c0c8b0b 0x16162c28c7c8bd7 0x45424a849715b9) (w 0x14b452f8889124e 0x16ec2ce8b850ac2 0xc4449086ef15ce 0x1b24433848b11da))))) (q (q (q (q (w 0x24bc25084a90d86 0x1bdc2c989390392 0x2e12414c0770ca2 0x194437b8b670a0a) (w 0xda45928b58923f 0x1b5c581871b05e2 0x122c3418727081e 0x13fc2c9892f0cf2)) (q (w 0x13fc24289fc926f 0x1b24476893693fb 0x1f2c55889fd0d86 0x14b42f788111012) (w 0x1bdc3288829123e 0x1dc2c98939125e 0x101432d8b849053 0x20a64148c7c91db))) (q (q (w 0x2e1249bc6810d85 0x1bd438e4a5d8cae 0x24ac4148b6295bb 0x161649485310b0a) (w 0x1cda3f4c7e90b11 0x321c5b148298d0e 0x2d661ce871e95cf 0x2482573cae70b09)) (q (w 0xa7c1f48c47060e 0x2d7e1b4890d05e2 0x1c7c374872f16c6 0x2aa432b86f70e32) (w 0x3625f2c077125e 0x31f25fdc92f13fa 0x20443e58bfb17ca 0x210445581fb0be6)))) (q (q (q (w 0x2b9c2c98aa90b82 0x24a403b892f0b0a 0xf92298c5311256 0xf0c1f345858786) (w 0x1ba41c2871a9083 0x14c62988ade95cf 0xcba5f2c6e90e69 0xed45fdc3b901de)) (q (w 0x80408a8bbe9813 0x10142248b84981f 0x14c42ed88249823 0x1bdc52e4c139252) (w 0x16c42d980bb18fa 0x1dc29889291826 0x16d44124a5d925e 0x24a429885db14ba))) (q (q (w 0x152c4118ade904b 0x24a429888251702 0x311a298c077125e 0x1bac51c839f0d06) (w 0x2d9c4768b850e3e 0x24c449a86f70ca2 0x209649786a30d32 0x102437b86511709)) (q (w 0x1a644128931126a 0x1dc412c92f0d46 0x166455785371112 0x297649585311272) (w 0x28e2609c6f90e7d 0x1b5c375840918b2 0x19445b38b850e3e 0x249a60ec939125e)))))) (q (q (q (q (q (w 0x304e03b8a5d1826 0x17cc14f84a11779 0x215c3418a67188e 0x1bac60e84091472) (w 0x23b41008b850e3e 0x24d4444865116ce 0x1a8c34c88251262 0x209639e892b125e)) (q (w 0xd9427d863f0a4d 0xe4409a871f0e3a 0x24c619383b689f7 0x249c2f28825119d) (w 0x166403b8c1314ba 0x209649585311272 0x86c2f98a6916bd 0x12fc18388671242))) (q (q (w 0x12842428a39188e 0x164c38f86e9053e 0x19445b386c50d86 0x1bdc495867f190e) (w 0x20964128b6300ee 0x1974362829f0e3d 0x193452a4a398cfe 0x20964128c7c94bb)) (q (w 0x31f25afc2cf0625 0x2ec2048b850ca2 0x1dc412892f11da 0x101420480ba970b) (w 0x2f545c28b628177 0x1a6456b4b8580ee 0x2f5603b8ad78d46 0x2d8c609cb8d14a9)))) (q (q (q (w 0x209405d8b8517aa 0x52a412cadf125e 0x1543e7414b81f2 0x127c05a80370862) (w 0x25464c4055816e 0x15cc26684d300aa 0x23ac491892d17b6 0x85c4978a5f08d6)) (q (w 0x2abc49385531112 0x1f8c408876100ee 0x16642f7880714f6 0x156412852d0a62) (w 0x19c2218c4cd18a5 0xfe2235c92f1456 0x1b3c36a86df01b6 0x184c23543f98862))) (q (q (w 0xec218857507f2 0x15424d80b7006e 0x85c3b08a7b162a 0x17bc4338811100e) (w 0x1b1425084b905e2 0x1a7c49986810d86 0x194437b88eb125a 0x24bc52f8699126a)) (q (w 0x249c2a988890a8a 0x14c42cc852d155e 0x2a3202ac82500ee 0x27f464343f98786) (w 0x24bc34c893514aa 0x15449c8bd5104a 0x10c60188b9a80ab 0x190a235c593190d))))) (q (q (q (q (w 0x1541378b430a36 0x1dc37b8bd514ca 0x15663e892b104a 0x2d8c269cb8d126d) (w 0x1544978b810176 0x2b7c5ea882500ee 0x1de18486ca80ab 0x17d205dc3c30ddd)) (q (w 0x44c0e8453194d2 0x1b7e34587328d97 0x10723b0c681081d 0x1d2c22e87df07fe) (w 0x15d4010806101ae 0xffe28a85130ae6 0xc0e18187850f41 0x1a0c3d0c3090d8d))) (q (q (w 0x209629b8c4a8fbf 0x1cda475c59d0b19 0xffa496c40f0d0a 0x1ad41f443ff899e) (w 0x286c2f846b58e1e 0x24ce20285d2925f 0x75249ac6cd06a9 0x128452a49378246)) (q (w 0x28ae1c583f09437 0x19fc3e88b99081d 0x281e503881094cb 0xfca56fc29f0d91) (w 0x19545dd4b638442 0x2a7c53d83fe970b 0x15d21ffc5f1100e 0x1e9419248a99152)))) (q (q (q (w 0x1176236845c8f4b 0x17d25ccc6570e31 0x1bc42854b9b8a6a 0x2f5627b84de8a17) (w 0x1c7a60ec2970c91 0x307e37b8659073e 0x1452611c4090d1d 0x133c2894c29899e)) (q (w 0x30ae36c8bb48a27 0x30de08a84cf17d1 0x24b261dc11503a9 0x154492492d950e) (w 0x310e374871c80ab 0x1cc639889fd0e31 0x183c306855b150d 0x31360898bb09897))) (q (q (w 0x313e207848b0d85 0x1c7a629c1190c31 0xd241f84c558736 0x17c43a7880898b3) (w 0x316e28086f48e9f 0x1bec39f4c678e36 0x17c4587880a98e3 0x120c0424b0f8b56)) (q (w 0x31f60b9857498e7 0x942640c6fb0e3d 0x2502644c02f01da 0x25024a7c94f0d3e) (w 0x323e48e8c8d8d4e 0x17d21fcc59907f1 0x16ac5fb4c91940e 0xf4c2d58a8c992b)))))))) (q (q (q (q (q (q (q (w 0x32662678bdc992f 0x254a64dc6991281 0x1bc1294c9f86fa 0x329e1e4872c9943) (w 0x3de3a0876301ed 0xeea655ca251081 0xdf40484cad856a 0x5e43a540918a82)) (q (w 0xf341f24caf82ea 0xcf43954cb186f2 0x1d1a659c3cd07ca 0x210265ac2f305ea) (w 0x1d2265bc3c31682 0x103a0bbc17702f6 0x15fa65cc5c90b8a 0xbd412d457f8b36))) (q (q (w 0x6742c84cbb85e6 0x25343518940997b 0x3c00688f0997f 0x1b6461048f19296) (w 0x330e0c983b89983 0x23c248ec6a71239 0x2abc4a048f18012 0x2544a04cc58b32)) (q (w 0x21a42548940998f 0x326e64d89509993 0x30e2557c599155d 0x2a7c2894c398db2) (w 0x16642f74ccb900e 0x2b6e08a8ada8bdf 0x33362aa84d31701 0x15ca667c5930be1)))) (q (q (q (w 0x119a53ec5f114fa 0x334633b86730902 0x159e2b384050ad5 0xfd22b5c94b11e1) (w 0xe4c1f848f18732 0xee407783b49297 0x335640385f099a7 0x229266bc17103a5)) (q (w 0xc843684cd98422 0x33761a2832e99b7 0x337e075802904a9 0xf9a670c47d0985) (w 0x2f542944b419682 0x3396075825499c7 0x339e09d81391209 0xf9a674c32106a5))) (q (q (w 0x7aa675c3c1041e 0x170445a4ced8272 0x224c09c888699df 0x338e671852a99e3) (w 0x1cd4399848b0ba5 0x33d619086d299e7 0x14a267bcaff13c1 0x1e2221c44d0886)) (q (w 0x210203cc7450eba 0x13e426e475d85ee 0x298e5318cf98b1a 0x191267cccf90b21) (w 0xf445424cfb8ca2 0x1d86581876099fb 0x1b2267fc63f0509 0x6140f64b219642))))) (q (q (q (q (w 0x19cc24086769a03 0x25c05088609a07 0x235c049886e812f 0x109401a4097812e) (w 0x34160918514884b 0x25dc46a820510d9 0x235c0b788b49a0f 0x16ac2f84d0992b2)) (q (w 0x343634186729a17 0x7cc0658a3f1a0d 0x34460918bb09a1f 0x344e4b880a111a9) (w 0x258c006800911e9 0x1e360cb878c91eb 0x23d268aca67106d 0x160418d48f5801e))) (q (q (w 0x2400687be8637 0x160646f800f11be 0x345e39985050de5 0x2cdc3394d198e6e) (w 0x3400788f89a37 0x1a4268ec97b0012 0x347e36286c9090e 0x3486092819503e1)) (q (w 0x1c32547c6d9151d 0x3cc2c84d23925e 0x138e27184269a4b 0x345e3438d171051) (w 0x192a693c2250a21 0x2dbc3794d298822 0x1a1e343867296df 0x1bc2695c3410769)))) (q (q (q (w 0x12cc4d046f196de 0x166c4644b6f8952 0x2b3c56a4d2d8b32 0x22ac10688889a5f) (w 0x270c2a088949a63 0x34d65c686c89a67 0x1b1269bc0f30661 0x60c6764d398cfe)) (q (w 0x17940ca8cec8307 0x12a42d585f699db 0x34ee25485f48bef 0x7c269ec19d0771) (w 0x338a69fcce5014e 0x16ac4e24ce3805a 0x22026a0cd2d1172 0x1b41dc4d438db2))) (q (q (w 0xeda6a2c19903da 0x30a266fc1ed19be 0x122404347f38fe6 0x337a6a3c0c30192) (w 0x122c3474cdf9a8a 0x65409281e69a8b 0x352e13786469a93 0x18942038627182d)) (q (w 0x100c20285d89a9b 0x2c2e6a08b0a9a9f 0xfd25cbcd4f172d 0x351439a4d4f8736) (w 0x12f42074d458e66 0x2aa42e944b7896e 0x14146518485150e 0xb4c39b8a491aa3)))))) (q (q (q (q (q (w 0x354e13f8ae09493 0x1c6c38e844d0cc1 0x1014330871e9aab 0x355e6aa86f50a02) (w 0x356623281910b19 0x130a6adc4df0a4d 0xa7c3624d5d8812 0x2f3403783b69abf)) (q (w 0x129c2f9406f868a 0x10145c686089ac3 0x1ccc6a887368c13 0x358e32886c49aa3) (w 0x233e46b86a7119d 0x2eba6b2c6a711ad 0x1ba43994baf8bb6 0x35a634e88e09acf))) (q (q (w 0x174c27f8d6b96ce 0x6b42f488e30ade 0x35b454388dc9adb 0x2aa465188db114a) (w 0x1ba446f86c90cb6 0x359c33f8be50916 0x237c4fe8d6a9adb 0x35a637b8d689ad7)) (q (w 0x235410c8a070be1 0x2d1c1b48395110a 0x35a438c871b0a5a 0x35be2c986e911be) (w 0x1c8459788651a55 0x35bc46e8a870ab6 0x35ac6b682f10d7a 0x359c245867f11c6)))) (q (q (q (w 0x156e46f86e917ca 0x2e7c38f872f1abd 0x197456f4b9f8cba 0x1b0a6afc8df13fa) (w 0x27f46af871b0e5e 0x2e7e32e88df173e 0x2b826afc69d11c5 0xfba5cfcb9f0dee)) (q (w 0x19fc5714d6b8736 0x2b826b6cb9f0e6e 0x1c7c14c826f0c8a 0x35b42c04d719472) (w 0x35c22adc55b1adb 0x1cc15b4d718cba 0x19fc15bc6730ce2 0x1bdc4708d5f1ae7))) (q (q (w 0x156c46f8d7115ee 0x19fc6b488e29ae3 0x35a637487190e66 0x357a6baca870e69) (w 0x5cc5984b5b96b6 0x328c46d88a50782 0x237410c8b5b1552 0x235444288d11aea)) (q (w 0xda41ca8397070a 0x1ba45b388e111be 0x19fc3994b318cb6 0x20cc36a86151abf) (w 0x22942678c7d0ffa 0x164c5548ca311b6 0x23641908b5b11be 0x1c7437d86f911a2))))) (q (q (q (q (w 0x23846b4865b1662 0x35c42c086e916ce 0x2d6a2adc55b11a6 0x185632888e10e2a) (w 0x13fc20786890e65 0x237c32d87150c2a 0xbc46b746158ab6 0x1a245c088dd0d92)) (q (w 0x237c4fe8a5511c6 0x1c5646f89fd0d86 0x156c38a8b9f0b01 0x1a84471455b8c2a) (w 0x156c5f28d6c8c2b 0x1c5622c85768ab7 0x2332598c4bf081d 0x194c20748cd8a76))) (q (q (w 0x195c2074b5b8d02 0x1cee651873a973f 0x24aa6b4c38b06c1 0x14ec4464b07960e) (w 0x133c63e4d6d92d6 0x35c61c58c809adf 0x35d629a853b112d 0x35d4450853713a1)) (q (w 0x26a42a088929aef 0x34de1a28d369af3 0x35ee20284090989 0x35f66bb8d791365) (w 0x35fe44885371325 0xcc26c0c34506c1 0xcc61b2836101d6 0x360e207844b0c1d)))) (q (q (q (w 0x36162018bc714dd 0x361e18683070b01 0x1d826c4c4c1012d 0x1c7c68f871b0a02) (w 0x362e32e8d1e8ec3 0x279a365c1f50d95 0x35f26c6c6f70d46 0x23726c7c52d0e3e)) (q (w 0x28fe51f88610436 0x364618683070ad5 0x295a6c9c6eb081d 0x2dfc3074a578b6e) (w 0x365e08081669b2b 0x3d418f86d70699 0x2ac40d883ad0e56 0x3d61e487730f6a))) (q (q (w 0x29aa6ccc6ed081d 0x365a6cdc3c10426 0x15926cecb47072e 0x36862018d9f8812) (w 0xdfa57bc62515ed 0x3c418d437f8c4a 0x1a60348c728637 0x2b5a330c6270cc1)) (q (w 0x1bec5734ad78d4e 0x28fe51f8d0695cf 0x35e2639c2331295 0x1a9c06c4d079aea) (w 0x1f862f187e081b3 0x3112422c00f1089 0x4ac6934c458df6 0x1e362f1878c9a4f))))))) (q (q (q (q (q (q (w 0x150a30dc6250c35 0x101c4764543888e 0x345e1348d1691db 0x32725adc62916b5) (w 0x14dc6074c9d8df2 0x343e0e48d0e981f 0x325a6aacaff1aa9 0x9ac39d4c978426)) (q (w 0x35d61318d8a8e77 0x13ea6bcc26d1b39 0x8242fb44fb8a8a 0x2a400280aa8bef) (w 0x4fc00381408153 0x4fe38084fa8157 0x2420a0c4030ff1 0x258c47a40918432))) (q (q (w 0x1fe60148c8a89f7 0x6a247ac4870985 0xe041f741a9800a 0x269425488809917) (w 0x217c25488b49b17 0x1a4620186909b3b 0x119a09bc1370651 0x367c2614da388fa)) (q (w 0x102c3148c2e8987 0x1b126d2c6251b3f 0x198a6d3c6270c52 0x4dc00746638d22) (w 0x1a4609681ea826f 0x15c26d4c27d0661 0xfc22b8c7470f16 0xa5c1984dab8442)))) (q (q (q (w 0x21d425589968663 0x36b61a283628957 0x2c726d7c6fb0e36 0x35bc5294db18792) (w 0x3c4074db38b26 0x36d64f08009001a 0x26a2271c4e30c95 0x1c3a325c9b71852)) (q (w 0x3a40d1492f925e 0x318c540872a9b6f 0x136228804c9503 0x210a6dcc48f010d) (w 0x319c6b84dbb860e 0x36fe07483b69b7b 0x9a457e8865076d 0x2dae1868b6a9b83))) (q (q (w 0x1b3a549c1351525 0x1c041a84dc3899e 0x1a2c37886de86a3 0x1c0616983b48dbf) (w 0x317a2e4c5c916fd 0x27926e2c1710b42 0x2a0a4f0c9e10db2 0x34007880f0db2)) (q (w 0x95a4f0c9e10012 0x1894004800d001e 0x372619388449b8f 0x68a6e5c00f04a1) (w 0x1c666983b900e2 0xeda6e6c1151851 0x17ca692c19f1a4a 0xc2c6e444b38966))))) (q (q (q (q (w 0x37241b14dcf860a 0x2dea6e8c02f04f6 0x374e292852b0882 0x30a26eac6050acd) (w 0x34ac6044dd78a76 0x346461186f29bb3 0x35141a48c239a8a 0x37762c180709bb7)) (q (w 0x377e015802906c9 0x378622484470e3d 0x34626f1c3270de9 0x379e6118de585ae) (w 0x3722331c6631a3d 0x1bfc1b1836504fa 0x55428e813c9bd3 0xa8c14b8d7106ca))) (q (q (w 0xedc42183f11b92 0x19746de4deb8df6 0x37b662d871e9b7b 0xe6c37b8659178a) (w 0xe6412083f49bdf 0xd7401782809be3 0x147c38f86490532 0xd7632886f90a3a)) (q (w 0x14761c2838f1b8d 0x33c228fc85107cd 0x221a428c50d0276 0x2444c800d001e) (w 0x14bc54248879132 0x11e416482930876 0xf9c1f48a1f0be6 0x1f0440380b5016e)))) (q (q (q (w 0x2de3bf87790ebe 0x3c00680091025 0x24129429393b2 0x17844ca42c9801e) (w 0x3400488fc8877 0x204a3bfc99b001e 0x1a844f349d98d42 0x37ce02a8cf18d4a)) (q (w 0x28ec6fac16f1171 0x1a841494df783a6 0x1a846c6899e9bf3 0x19fc35e871b00aa) (w 0x214a6c6c3ef0e66 0x2d4c6fc4dfb8ca2 0x340048c4704a6 0x18ac3748dc7001e))) (q (q (w 0xfbc1838c011b1a 0xa4c3508c469803 0x37d60be8df49b1b 0x1a2c14986a11649) (w 0x30041cd83950cfe 0x300438887330527 0x116622c8bc28e23 0x275a592c6a50fad)) (q (w 0x2c940048df98d4a 0x2c96600839b072a 0xe6c5928df90019 0x3a592cc01072a) (w 0xe541cd8b251bf2 0x1c441c58dfb1802 0x30041ca839b1b8e 0x30041cd8395188e)))))) (q (q (q (q (w 0x1c5e38b86c48e23 0x224e09181131125 0xc1c60087170e65 0x26f2149c2930e22) (w 0x194467847118d4a 0x1a944f547178d8a 0x3c0048908964b 0x83442e4c01801a)) (q (w 0x1940424c478422 0x22426fcc1c70382 0x268a6fec89d0d3e 0x22926ffc9f10d3e) (w 0x2652700c17302fa 0x5c44574e038d3e 0x234c08a895a9c0b 0x4544a14e07911a))) (q (q (w 0x21d2704c8931116 0x42705c1fd0402 0x27246004e0d801a 0x3c00487d69803) (w 0x267a707c9d7001a 0x384e3538e118d42 0x15270ac6a113e1 0x48c1ab4e179c26)) (q (w 0x386e0b786ca9c33 0x1a1a70ec22b07e5 0xa40f546878566 0xa2c19e825a9c3f) (w 0x4cc129428b8c46 0x196462a433d8252 0x388e35389969c43 0x36fc1284e259256)))) (q (q (q (w 0xd841b1802f00de 0xbe1a2873d0692 0x7040de80830ba1 0xbdc0498aec8ba3) (w 0x33d62678cf49c4f 0x1cac2f886d7122d 0x18ac3138718922f 0x28965128a449c53)) (q (w 0x2a02715c29f0629 0x1dfa540c3d30b42 0xfca716c397073e 0x1de40e84e2f860a) (w 0x5f404981d29c63 0x38d62d187d49c67 0xf8a593c3cd164d 0x7aa506c70f141a))) (q (q (w 0x168c3ec4cdf99be 0x14fc5f64e378b4e 0x38d62d38e3497db 0x38e613f813106c9) (w 0x1d3213cc01f04f1 0x1b4271dc37506da 0x1d2c71b4d159a2a 0x38fe2d588b69c7b)) (q (w 0x31d2720c0a103a5 0x6145c84e438962 0x61c1108cde9723 0x391e0bc87409c8b) (w 0x1c72724c6511789 0x5bc45b4e4b8abe 0x393e26086c69c9b 0x728c46d0fb1)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(23,1103504516803125429),(28,693282995252667918627511648273),(38,1049431082355728518),(42,46),(52,111611974123661),(55,134702725243019),(56,8043694749677467713692),(59,8892393620597372199057),(60,1541626551262151097847801211600902),(70,37783211944482009621430304),(72,4464548965583463874585),(75,86871082655759),(81,5866758253904959512715),(84,10604380303),(85,963870386419859607),(91,214768032062890090241803503869556212477074084810858510),(93,5050916748228279694518374927654944),(95,70124486732194071539032209),(108,139102181204047),(112,534854176828936409132123234440),(114,116560246309013),(122,8458220421365709024671167666167834),(123,1703885830509216127492984450138118),(155,609135414889351201539526746259),(159,9187518998433074962585),(160,9335137998014477107401),(163,2068969201561778894192116961984518),(165,381162111102365693441758055586132855504904),(187,122407096840658888262115334),(193,8191322730618527391891),(210,981886983952629915),(211,3383607),(212,981886983818403975),(220,121508115734677),(229,995415927796752562),(231,129205167038618),(244,111838108835818465202454612),(284,8892357587952868188320),(295,194620672491619),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(301,14905419600110310195234),(302,92918531571846),(303,95117554827398),(304,99515601338502),(311,1917155),(316,10847144907794660253719),(320,100066833784966),(321,126456052383911),(322,126455112851590),(325,14905496164052754554914),(329,139104932995265),(343,10994736874783114616842),(347,1062978719843827884),(348,128655344107691),(349,128654404575370),(356,8412526040113959207050),(381,131951059542065),(385,2271877479334687806636249575604240),(396,131954281685136),(397,14832787611),(402,11289668611578937106450),(404,9076626847213997441171),(407,100067639189650),(408,74355800923858063028789417),(410,1085496717980950733),(414,968367938397724810),(424,14698602679),(430,9187564043226113040535),(447,16577749207),(494,130307833028746),(508,309514329630174497402702397472),(510,136355885244595),(511,144296673199045706213600313230392679481376),(512,14794739153262386675778),(521,15503941847),(524,75264709154589450182508744),(526,12027736546106405347334),(530,569517102982069618609310728327),(536,119311374540951),(541,122609975640142),(545,9076847545038497456278),(556,264946977058585753522872246294),(558,262467771954377678683050688518),(564,70730351792736861997449354),(565,139104396075101),(567,269902967976462551764787347462),(597,1008885488952279121),(601,12987016787981905428497),(603,1026944424327389329),(609,67707852749232456374354064),(617,72846451646456524242059469),(618,12470404365078758055954),(620,9076798001594171072659),(625,9076838540038198575238),(637,837768498281513018),(645,623996741318188052621787824276),(648,8191075032088662122631),(649,1540281106246066246),(654,1121521114201645228),(655,37783396389389903293972512),(656,74357129242571901738057926),(664,1445708812606111776),(673,9076798003243573190857),(680,29319845722928921511723030),(685,9335174030106943537182),(691,1117015867454570648),(693,819754099772031030),(696,61479147827040502342054075154961858594),(703,29319808829428677921341469),(704,810742502202261534),(706,11806479192865622130720),(718,1026942225773822109),(719,9335137998015014060236),(727,2028478672963555933725056765018140),(740,8412728729038313152669),(744,5111721883152100106344667381137553),(746,1135030266232520860),(747,12987016787981636993041),(757,5801318858520820594658659476439071),(758,8523395679932774531207),(759,12987070831177367224400),(763,2535600817008393658009086796701713),(768,8523395681032353800393),(772,76171219020334487710736585),(778,128653464035358),(779,1621353595046060072),(780,227808473500905415388657041430),(781,129757607059595),(805,103371422700298189270614038),(807,13282160193960348811304),(816,1080992019110232231),(817,5111781311226231937892171847663784),(829,16711999710),(830,29319845686869884500394006),(835,1139539913509134509),(839,1080994218401956012),(840,8191178615430451511449),(841,9298240007366338158752),(843,1966310),(852,14905473672996545216558),(854,132504104468625),(858,931027628072796158036596424736),(869,10551785325185745502233),(877,1693419986251063352),(879,1139547061341290669),(882,13724936103172250435636),(887,5050916748228279694518374927663136),(888,136355885449396),(889,136355885252788),(890,138554908508340),(896,130304678707373),(904,126458467663919),(906,12765628834750780792858),(907,9187564045975629987887),(920,626472924587570522097203314897),(925,9335151509361906786461),(928,14351864145614343323654),(929,1666400589724663858),(930,14647012050793696149510),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,37783396411922746716946464),(936,37783396497491139636985912),(937,1932097572630560800),(938,3547451),(939,37781330205429911982964758),(940,3285257),(942,96718677547955175890878481),(943,3481873),(944,41875732796355505116246013331098697900),(947,3350805),(949,3449113),(950,3514649),(951,3547417),(953,3416349),(954,3514653),(955,3547421),(956,3383583),(959,98967590600782),(960,3514655),(961,3547423),(962,14499591230488700059682),(963,2150183021712667094620374800023562),(964,114859759342610675168288800),(965,3187043),(966,986376289995923603),(967,3186983),(969,8523395679932774604935),(971,3350827),(972,3383599),(975,3547439),(976,1085497266528428177),(977,3186995),(978,14757656497436332810258),(979,1085473625417687185),(980,240188176162094098593387642902),(982,3449143),(984,3547447),(985,3383611),(986,3416379),(990,13872496542762679066649),(991,711649014735487006),(997,3547457),(998,3187015),(999,2028448957264014187361744988487686),(1000,1139543212648243401),(1001,14647165200672710262850),(1002,14942313105852063088706),(1003,1035908187906162790),(1004,15052993570294320398402),(1005,1080944184179867760),(1007,1085496716772614289),(1008,986376289995956366),(1009,3383631),(1010,129205166907531),(1011,3481935),(1012,8191345281055948701898),(1015,2810177),(1017,29319845736440270485192726),(1018,3514711),(1020,9076798001593969664135),(1021,10551893412126692425745),(1023,3514715),(1025,9187586561773468582041),(1026,702641815480746012),(1030,963869287847886934),(1031,1116972981198831736),(1033,1053922586415644778),(1038,3579064710499651502097),(1041,1058469622188785869),(1042,12618009843415447429145),(1043,72846193360510996046315680),(1044,139103993299117),(1045,8892199940522547437706),(1046,1292566082363998234),(1047,227056936566834),(1048,3416435),(1049,3449203),(1050,36573216146123571549315086),(1054,11585118278274758623261),(1056,11806479192865622065184),(1057,136902151168176),(1058,1026919683100868776),(1061,11806208973589243494429),(1062,1085489020191482032),(1064,7932816107608877383704),(1065,9076843046387410452648),(1066,74357461139831894129655943),(1069,1107986675685277831),(1074,128654404575387),(1091,810742502202212376),(1097,963853886832238615),(1108,27808651527870649867649038),(1126,4464634531228745654297),(1127,1294366),(1141,68916963058801972490772634),(1142,9298280544712934490313),(1144,869291496448458905),(1146,1067476271016509584),(1148,864771402066083904),(1150,80273610948686),(1152,14315123807345938333762),(1154,981864992377716826),(1156,1008886590141939808),(1158,132506990485680),(1159,1292599620488855608),(1161,86441553801710807428620317),(1163,63145469824532484641910563800802099232),(1165,1135006073687965820),(1166,12214460470),(1167,76171514199764864455123160),(1174,9335110972568891982024),(1175,36573843403009611417452576),(1176,102816619602074),(1177,8265136760399987286172),(1178,11437508292489815449622),(1179,10551929453568162258958),(1189,106115020095641),(1191,15704965174),(1239,15436791894),(1260,1053922586415644719),(1264,9298276004824792498293),(1268,2629919),(1271,1966314),(1277,1445673074652561430),(1278,125359158403281),(1279,9150621011629736509529),(1280,2842945),(1281,9150666047626010296409),(1282,10551947470165694996502),(1283,1589806406348177440),(1284,1292568830941724704),(1285,3449209),(1286,36573843362462369485094960),(1287,36574286156377732283760672),(1288,8264979067335235330075),(1289,1000293334364091801536485982242),(1290,1026940026482163865),(1291,3088671),(1292,1544752266454679566),(1293,1139543212648366161),(1294,36574286124865180886564896),(1295,12986944725439260139551),(1296,2892063),(1297,3088695),(1298,309517654212968340240143417392),(1299,36574286084320138245832736),(1300,1107986123713880115),(1301,136902151168160),(1302,1589837196700614712),(1303,11806425149669892284448),(1304,8855419025868775497821),(1305,86441553801713007995387935),(1306,8855139778499468304443),(1307,792347517355601883927392223264),(1308,76473745677192017913512105),(1309,10551947470165694996494),(1310,86441775180659589822799886),(1311,1008911880251637793),(1312,871575682010008341325995057232),(1313,11437526296992653131814),(1314,11806479192865622130736),(1315,10551974489564368805902),(1316,9335079436924461883563),(1317,2629947),(1318,309514328670813196232205615135),(1319,1013416029701980302),(1320,1891529437762207758),(1321,8154325639884241059904),(1322,1139543212648366288),(1323,8412728727934975844506),(1324,9187564044325960188108),(1325,19647258394216945615552526),(1326,1139543212648169577),(1327,1121521666105204940),(1328,15503966423),(1329,549711574027449036489616408715),(1330,9335137998015148269772),(1331,3514721),(1332,2892097),(1333,29319845686888028388589600),(1334,1085473625417785504),(1335,8892344075504450085024),(1336,1896046233139855382),(1337,1292586425543950368),(1338,75264709168105747360973009),(1339,37783396384886302861164573),(1340,707150362641645626),(1341,3383643),(1342,29319845736440270149992480),(1343,2580767),(1344,37783211917454912755327005),(1345,1134987379708313724),(1346,2028448957264014187371642338213922),(1347,1139536065151606984),(1348,119860996235419),(1349,1139531664957218976),(1350,29319845722916825407553568),(1351,4612231004015582208029),(1352,2629943),(1353,968375087236792473),(1354,2810167),(1355,16980418780),(1356,3449175),(1357,2810143),(1358,26599578080272879938953242),(1359,3383639),(1360,3088727),(1361,1292563883072307222),(1362,7896026205551691227270),(1363,9150548936445525671993),(1364,1139536064883155144),(1365,1396148323769171990),(1366,9150593984536427307062),(1367,4612122917624928198735),(1368,3416445),(1369,9187586568370538348697),(1370,9150593972441799458873),(1371,9334921798841869369497),(1372,2072805),(1373,7121285487298574753916),(1374,16107421726),(1375,1107986124989735047),(1376,16107700288),(1377,8191196629828960985235),(1378,16510623959),(1379,869297544769192109),(1380,12550815883),(1381,1414163272303042586),(1382,9335137994166656278737),(1383,3416411),(1384,2842967),(1385,9298280537558256320614),(1386,1558296054712688666),(1387,16712015951),(1388,132504104575136),(1389,26599578080260235488075790),(1390,76171514222274615180722356),(1391,1085495067505270953),(1392,15436333086),(1393,15704768542),(1394,1134992872366907451),(1395,1139547610493149365),(1396,12885426223),(1397,1572928),(1398,19647110820264355939139598),(1399,136904835317790),(1400,80273610948654),(1401,126456722743360),(1402,15436611648),(1403,16712130787),(1404,8265123215508995563547),(1405,74962293209726508034556072),(1406,102816619602090),(1407,136905708314808),(1408,9076640358562769608851),(1409,132505715417264),(1410,8296213655892576140887563882840074),(1411,1117015867252219950),(1412,15705309280),(1413,1135030266030686301),(1414,1693422187488935992),(1415,37783396411920545545977885),(1416,1116994424628682904),(1417,11806208971939372072977),(1418,3383667),(1419,3039553),(1420,76171219020309195453202601),(1421,8634076146023963771018),(1422,1711436585998450748),(1423,37783396389389903294038048),(1424,8892375593003649540240),(1425,37783211921949166198521888),(1426,136354877866031),(1427,123617277192009961460531234),(1428,3039543),(1429,12550750259),(1430,8191075032089131925651),(1431,102816753819802),(1432,8892357580805304320145),(1433,9150454355355659141272),(1434,2028404384168011861222355525255174),(1435,1884387),(1436,3088755),(1437,227061164572770),(1438,1396148323836420118),(1439,1116976274834137143),(1440,19647258443765338347929626),(1441,9076843046387410739414),(1442,3121467),(1443,1121521666105114777),(1444,14020088509751603503133),(1445,129207784136843),(1446,74961665682618988334882871),(1447,8892393616199057277072),(1448,11806461178466844147744),(1449,1139543212648317098),(1450,1666470966186491954),(1451,9039913523944877555868),(1452,9187586561773535764633),(1453,8892398125847945208020),(1454,7084261359569871495198),(1455,864788446711185552),(1456,76472970805842434749710536),(1457,106114684543133),(1458,16979501149),(1459,1121530463808970968),(1460,134704537428114),(1461,132504104657065),(1462,1085497268072218825),(1463,131947905556497),(1464,138546586230862),(1465,9150449786876590481433),(1466,1080943079768596527),(1467,1026944424931451080),(1468,7084252354570109820987),(1469,1026942225639637192),(1470,74962293209726508034818248),(1471,1026944424662982860),(1472,1121521666642092236),(1473,4612231002366314741810),(1474,1085497268072095913),(1475,13872496542762007986201),(1476,13872514559909296537625),(1477,9187586552975295127721),(1478,1085492869623087313),(1479,9298280544712330510548),(1480,8191075032089131884683),(1481,1013431976446238880),(1482,74961702850856956909060248),(1483,76170628670473784838586524),(1484,9187586568371612352713),(1485,12987052816778589241376),(1486,1013412731167121555),(1487,9187528014429429596364),(1488,1292586425544015904),(1489,29319845722898681519357974),(1490,10551929440923711389721),(1491,2842911),(1492,309504657042854804172140847118),(1493,8302034753246612430993),(1494,1108012515953549478),(1495,8634089657373206134988),(1496,16926990841650492131688462),(1497,11806479192865420607517),(1498,36574286084320138514333728),(1499,120409074057375),(1500,1004402783132737590),(1501,1085497268139204777),(1502,1121528813870252208),(1503,29319698144468883111936022),(1504,106115221397657),(1505,27808651491856696322809878),(1506,1121530463204991160),(1507,1026944424662892697),(1508,132505111232617),(1509,104576031414278396255133725),(1510,134702725243050),(1511,1292586425275514912),(1512,1085495067505336465),(1513,10551803340134145040406),(1514,119861331779730),(1515,68916704768357243251392650),(1516,5756068777307792465944),(1517,12765709902292852490266),(1518,29319845736440270149648410),(1519,9076843046386672410790),(1520,1292583676697788442),(1521,1544765462205054998),(1522,139104932823221),(1523,16926990841650492131721238),(1524,26599578134303431016497166),(1525,29319698112917294823981078),(1526,12987052816778052313120),(1527,1121523315976634537),(1528,138554908508339),(1529,10588976081698453446681),(1530,1589839395724034140),(1531,309514329667067985549920043037),(1532,9076798002144061571207),(1533,842273197957472426),(1534,1013431975707648145),(1535,123708011643033),(1536,1008905284121591904),(1537,1950088878576943126),(1538,29319845686869884500393998),(1539,9076834013346746745000),(1540,102816552485034),(1541,1288114707726852118),(1542,10551929453568162258970),(1543,3579060207452397232153),(1544,76171514222281212519129289),(1545,76473450479742294387597524),(1546,1441249191900184608),(1547,9076843046387410714824),(1548,36573843362462369216593952),(1549,596758433233301074223644999712),(1550,9076843046385531363497),(1551,1121523315305160857),(1552,931039717331005828323848421448),(1553,9335169525961721282732),(1554,1711502556964683868),(1555,12765561280205473407007),(1556,1540281106246066198),(1557,37783396371375504784556064),(1558,11437373169657520209951),(1559,1062978719844090060),(1560,1697892797673570336),(1561,1013431976244936864),(1562,1112512817314529440),(1563,27506309415020548453507086),(1564,1693481561385541720),(1565,10551929440923711381518),(1566,1121528814205984976),(1567,999887088878010507),(1568,36574286084320138514137113),(1569,9335174032858675609781),(1570,1121530462130938039),(1571,684626314707345437),(1572,71637525804319498481320090),(1573,76473745596118427655340192),(1574,16926990841650492131713038),(1575,72846340947973834312122568),(1576,16712130800),(1577,227808473500905415388657041433),(1578,9187586561773535764649),(1579,1085496718383251629),(1580,134703127896224),(1581,138554908549300),(1582,27808651554922487624187926),(1583,36573400654127492019470361),(1584,1670886045396910106),(1585,12765709898993713274909),(1586,1085496716772638893),(1587,76171514222283411609288884),(1588,17833722122367609568706582),(1589,37783396384886302861139985),(1590,12550619187),(1591,3039579),(1592,16711925943),(1593,106115020071065),(1594,2271899778577775247328590166507564),(1595,12617969311018800898073),(1596,15503966391),(1597,2271899778577775247328590166507581),(1598,12765561280206010277917),(1599,1062978719844114637),(1600,1121523865061097655),(1601,931024605758134528723592339478),(1602,139104395952333),(1603,139104396075228),(1604,116009685147786),(1605,106115154485424),(1606,12214255663),(1607,1490998),(1608,29319698112935438443741216),(1609,16980475997),(1610,37782510927659966457446429),(1611,4612122915974116933661),(1612,29319845736440270485192730),(1613,16107618358),(1614,74660061754821750357098696),(1615,9150404751430072582169),(1616,94018647244934),(1617,1139536064882999453),(1618,1139540463399272605),(1619,14020088505352482938909),(1620,134702725243034),(1621,309517654212968340240143351840),(1622,1058448728715903115),(1623,123615100291544634567647238),(1624,11806479223652350337056),(1625,114859759342597481028821024),(1626,117269494144196338226946082),(1627,37781330205425513064038426),(1628,1026944424931295389),(1629,122105197422654854925770786),(1630,8191340772507713495199),(1631,15436529718),(1632,931039717478602298911661686856),(1633,120409073991837),(1634,55010736915383252377329718),(1635,819684821075894287),(1636,819734303528853558),(1637,1589820702147141702),(1638,75264524660127665212891353),(1639,1585388571379564576),(1640,1058470171877130378),(1641,12550750355),(1642,1855536378965327904),(1643,10551947455322220896270),(1644,5829873742162616893457),(1645,1666395640378646583),(1646,134702389682322),(1647,999901932352168090),(1648,1008921229120831632),(1649,609133602755144479699985621127),(1650,98416425255046),(1651,8043748777478558138458),(1652,1396148323836420134),(1653,11806208973588706598929),(1654,968376734960574611),(1655,1139532216457084956),(1656,15705358383),(1657,9335151502766045298844),(1658,13651113082135461191735),(1659,135255299653752),(1660,8191340774706736480402),(1661,9187586566722344992934),(1662,170157800514327138535910310766060564185122),(1663,1049448125859946630),(1664,8191075032089131860107),(1665,129207784546474),(1666,12617969311018801094687),(1667,1008923974476701785),(1668,837756402579128347),(1669,12987070831177165439005),(1670,1085496717980573866),(1671,554660008826812758685718421535),(1672,26296202859679909463449614),(1673,864777994169081871),(1674,194071587733554),(1675,139104865837229),(1676,139104865845428),(1677,129758144544938),(1678,864790096045736000),(1679,9298244509318241452204),(1680,8191196629278802469006),(1681,36574286124867380446691360),(1682,999919527357014163),(1683,999886538719502471),(1684,1108012517094113351),(1685,102816753819818),(1686,1134992874514653275),(1687,1878051628255993882),(1688,702645111263445025),(1689,9150566928848098377817),(1690,8892375604000980631728),(1691,134704335896755),(1692,1139543212648366256),(1693,12986944725439192760337),(1694,120409073991839),(1695,67101987639147320027725958),(1696,1135026963334570077),(1697,1134986279055695888),(1698,1139544862251368620),(1699,435806883542358030672054009992),(1700,6899802946929194852494),(1701,1053969871657287846),(1702,135255434240214),(1703,1121502421899878560),(1704,1139540463399346376),(1705,824250551634026526),(1706,75264709168105197135134887),(1707,5111783788617578445619952887431335),(1708,8670969634721742692491),(1709,609132393755537922864322887826),(1710,1008923428546740368),(1711,139104597450987),(1712,12987016787981905813536),(1713,1121528814205984944),(1714,10603585566),(1715,139104932954293),(1716,9187586540330844307622),(1717,136902151110825),(1718,9150422813659485626426),(1719,12765561280206345822237),(1720,1121523865061171383),(1721,9335137998015013798060),(1722,9298280541963685331113),(1723,1117015863091470423),(1724,75263159357832243644145800),(1725,131955691233424),(1726,1117015867252736089),(1727,963853889651286094),(1728,9076901567341157327014),(1729,564568668182813991053554876553),(1730,72846193360510994770821273),(1731,8892199937224012447774),(1732,8892344068353730928655),(1733,1134986279256858705),(1734,128654941454504),(1735,74357498204473872100819033),(1736,8892199938323725557814),(1737,9187582055974079889589),(1738,68917073752784360993030304),(1739,65288783476248604570755208),(1740,9335156008563756302517),(1741,29319845686888028321480733),(1742,702640713217220636),(1743,129207986045146),(1744,1008925627905581208),(1745,119860794843274),(1746,15772459226),(1747,16175112368),(1748,74357461139832446100340905),(1749,106115221414045),(1750,9076901567341157326998),(1751,9187523484988258820246),(1752,14020088512499308519453),(1753,7018260950393856671193131991392285),(1754,1116991675178483832),(1755,8043492070650799120522),(1756,1067447680156934282),(1757,1121528811319910573),(1758,5111783788617615172450724770906281),(1759,102816283811987),(1760,1053945129424298162),(1761,1666395640378908759),(1762,37783396384898396348194841),(1763,124806650757288),(1764,8412557571359201657000),(1765,68915413320611904489603206),(1766,12617982822367774367769),(1767,68915893003520062491336849),(1768,609135415000036175628993880199),(1769,609135416291474911569611686038),(1770,9150580475388960710808),(1771,12618117932005862875158),(1772,102816753828010),(1773,9335169525961721323692),(1774,66800641754068787391594651),(1775,1107986675684991111),(1776,1121531561172869304),(1777,9298262511619103187123),(1778,1139547057247625389),(1779,9335169525961721282737),(1780,69823878640316744065187990),(1781,2776753151791839827603102284889675144583331974),(1782,76171514222290559441502388),(1783,9298280536463375761577),(1784,1013416030842986649),(1785,1917158),(1786,981870484633411611),(1787,86446239585456102966550542),(1788,66498447125093785481150608),(1789,75264709154589450182246568),(1790,15704719384),(1791,16644915320),(1792,711654509138894875),(1793,14630608986),(1794,6862891406993494630427),(1795,7896044219949998620695),(1796,963870386016215063),(1797,1008885483583037465),(1798,564555065922452710034360025104),(1799,1035926881885814886),(1800,15704113199),(1801,1916975),(1802,136355146301487),(1803,234),(1804,11437373169657520111647),(1805,10551803352778528759833),(1806,106114684543121),(1807,8191075032088930541703),(1808,9187586561223779950761),(1809,15033172015),(1810,1835104),(1811,19647110815760756311769105),(1812,136905708314840),(1813,1080969476101775532),(1814,1121498023584800846),(1815,106114483224721),(1816,1860004240370647062),(1817,86441553675605619815735313),(1818,122408351372412926619615298),(1819,123315045737123898500644930),(1820,9076838516946373910663),(1821,123617129618052973334986786),(1822,20771215915288153484462596383238602758),(1823,7895909093815544946774),(1824,10551893420373096783898),(1825,152464613262206036424844822986513319297041),(1826,999905232698990749),(1827,963137300016918435382201303046),(1828,1121530463808970936),(1829,9187586568371209437337),(1830,7895909072372517560347),(1831,1085497267669303441),(1832,123314123327853821684154434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520818,get4 s2520818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d226ac4d50da9 0x1842729c68108be 0x171425b4e558b26 0x2ff45e3860f0c16) (w 0x1e5e3cb82ae97fb 0x36aa72bca7f03ad 0x47c3a04e59872a 0x10ce21987ce9cb7)) (q (w 0x14c27a80cf0032 0x17c42f9872b08ea 0x6cc0d881d303a2 0x1dd43c08a67109e) (w 0x16ac1d687bb0f66 0x34e200cc3c902de 0x112c3644e5d8caa 0x2e9c5e5444b88a2))) (q (q (w 0x397e4868aa89797 0x1b92730c59b18f9 0x1e3c3a344e989d2 0x1e3e2ed858a8dcb) (w 0x155641385550c15 0x12da731c59b1b35 0x3996305860d0aae 0xf9c3e087b31595)) (q (w 0x39a61c98bfe9ccf 0x264a478c22711e1 0x128461e4e6b8d4e 0x39ac4934e6d8cf2) (w 0x1a0425c8c3c924f 0x2c0c245840e9cdf 0x1b5c66d4e718d8e 0xdd413983529ce7)))) (q (q (q (w 0xdd60ba8e4684e7 0x2cf2723c11b1cb5 0xe541f84e5b9446 0x39de5c08a6e9ceb) (w 0x39e63a3878b049d 0x1c3438584390c2d 0x1b5230bcb15107e 0x20ec12786d109d2)) (q (w 0x13a63a3874d0f16 0x1b4241dcbad16d9 0x205412d824f0dba 0x27404c87488dbb) (w 0x39ee33f86c6975b 0x39f611684c10c19 0x39c273fce0911b1 0x2a1c3054e7189fe))) (q (q (w 0xb3c16b86749d03 0x1b243468a589d07 0x12e45984a598d8e 0x355a598ca590973) (w 0x1cca6aacd55068a 0x12fc5b64d578692 0x194c25f86c89d0b 0x32967428ca49d0f)) (q (w 0xe4432b85611901 0x3a2e0508a3a9d13 0x3a3654385fb0281 0x365a732c23f1cc9) (w 0x1d843624e8f8706 0x15c16680788ec3 0x1cb4086811108f6 0x2ac45e981b3075e))))) (q (q (q (q (w 0x20243c187770eaa 0x15e0b783c91022 0x1bec1c58651180d 0x44636c88c880f3) (w 0xbdc45a8c971349 0xb3602a8aeb0d4e 0x25fa23dc37307c9 0x22b23bbc9710d3e)) (q (w 0x1a9c5834e9186e6 0x143416685351346 0x3a5635389a49d27 0x270a74bc6a71345) (w 0x58a74cc9f90b32 0x14342f34e9b804e 0x3a7e25489a29d3b 0x24dc3bc88070bea))) (q (q (w 0x2e82750c95311ce 0xbf412d4ea38b32 0xf941f3836b06de 0x1d3417f80b69d4b) (w 0x38d475283d1079a 0x201c3e085f31c6e 0xffa752c9370ef2 0x3a9e2cc86a10d4a)) (q (w 0x235a5a8c2f716a1 0x299c49b85f50952 0x3aa63e087c90ef2 0x25c449b84a9179d) (w 0x25c7548b5111aa 0x3a82756cc8d1d57 0x3abe75688e70126 0x12bc1b5836f19f9)))) (q (q (q (w 0x48c7528aed14b6 0x239c17b809319fb 0x277c48a898313f2 0x14cc2978aad131e) (w 0x143402a8eaf0a6a 0x3a96749821d03e6 0x152757c4cf0da5 0x2544d14ead9d5a)) (q (w 0x3ab44738ea11d63 0xaac13882ee9d5b 0x5a408583b906ca 0x1e7c3c181d303aa) (w 0x30e4364479f8e7a 0x21242fa84a116de 0x15417b879f1022 0x3ace35380549873))) (q (q (w 0x15261ccc39119d 0x2bac61c8eb5812e 0x3ade17b879e9873 0x2542fa881100aa) (w 0x260c47389a30952 0x362c2fa4c399872 0xbdc75cc79f1022 0x261447480550126)) (q (w 0x346c6784c399872 0xc4c13f82cf05ae 0x1cf40988abf06ca 0xdec5094d1b80aa) (w 0x1f041f483e71962 0x24140288b050ef2 0x270c71b8e351a36 0x2c044dc898b1206)))))) (q (q (q (q (q (w 0x262e2cc82f10e7a 0xc4c509c2cf0771 0x308431986d09a37 0xc7c08586d90a2e) (w 0x346c14b836106ca 0x26644c38e35103e 0x12c44c581931346 0x21242f885f50952)) (q (w 0x1e7c3fb88111072 0x154178873d0126 0x1546b283190d56 0x24c75c498b9872) (w 0x154178898b11d2 0x1524c5caeb1872 0x262c29a8c219d2e 0x7cc749821d1d4a))) (q (q (w 0x1c9639285f09873 0x201c749c70d07ca 0x1df43bc8a0b0f82 0x1f0441f8e929d73) (w 0x3a4e3d781a714ce 0x178c42f8b0b17ed 0x2fde44081f3043a 0x3aee1aa816918d9)) (q (w 0x2fdc4308123181a 0x21a41b98eb91d26 0x14d4436888103e6 0x21bc35388669d7b) (w 0x3afe1e9874e90cf 0x21fa61ccc3910cd 0x3a967528ebd9d7a 0x12842548b211341)))) (q (q (q (w 0x1c3c2eb85f50c9a 0x1f143e48a0b14ce 0x7cc02a82f707d2 0x9441b34b2186d2) (w 0x37240078009001a 0x14d459043678e7a 0xee416881c49643 0x1de40e981691d83)) (q (w 0xbdc04983e90f82 0x2c844738db500aa 0x3b0e123836903e6 0x64c0e98ea312e9) (w 0x1540498ec102d2 0x26144c18d1d0a6a 0x7cc1238ec311aa 0x12a44f08a1c9d47))) (q (q (w 0xda46da877f0a6a 0x17cc29a8e9e93c3 0x14d41664e9f8be2 0x20443e58b131306) (w 0x178c58580551d3e 0xda40f98ea3043a 0x3a941c1838d02ae 0x64c74e42cd9872)) (q (w 0x2fdc1238ec11d47 0x21fc43683670a6a 0xe341c182cd10f2 0xda40a981571d4a) (w 0x6bc1f242cd9872 0x299c3e08c0d0be2 0x6be3d781a70f02 0x27da5fbc5ab1d7d))))) (q (q (q (q (w 0x193435c82f10d92 0x282c3e0870f07d2 0x2fac3be87790942 0x12744b846b983a2) (w 0x1e0c54f89370a2e 0x48c2f88811100e 0x22c449e85350b56 0x30e646a89851306)) (q (w 0x48408e816d0e91 0x250405081d503a6 0xde4408825b0f06 0x32542f882f505e6) (w 0x24fc45685ab192e 0x23be29a894911de 0x24fe3a287710301 0x3a4c70c82ed03a9))) (q (q (w 0x25261b981231d72 0x3252477c53511de 0x23bc46888a506e6 0x3aec35c48ef8a6a) (w 0xdcc0d7c123035e 0x23bc4aa88c911d2 0x5ac5d64e938a6a 0x32ec3c18937181a)) (q (w 0x32542f8836b1022 0x268a752c5ab192e 0x1cb275dc9370142 0xdac65d87d508e6) (w 0x201c1f385f31766 0x1dec3bc8ab10f82 0x3a94299852f1d76 0x254c47385ab07a6)))) (q (q (q (w 0x277c48a89f9118e 0x30e402a8e93131e 0xb34112823103e6 0x302e0858c0a9d27) (w 0x15475fc6a71169 0x2fde29a8bf71d87 0xee2762c2d30771 0x3a5402a4ec7856a)) (q (w 0x2c925fbcbf71d93 0x1cf4098836504fe 0x203c7638e14964b 0x15439e8b01164a) (w 0x2c960f9823117ee 0x1943e08c15018d 0x203c3bc84a100d6 0x54409881d10cfa))) (q (q (w 0x89447381f30216 0x1a744f8415182d2 0x161c4f58b370cee 0x19de40781a304fe) (w 0x1e0c1f382e703a5 0x133c63188010f96 0xecc33b81a11386 0x5a40a8836306ca)) (q (w 0x239c2d583d3164a 0x1545fb89f9118e 0x2c04112823103e6 0x18bc73c41518e7a) (w 0xf5c1ea8667052a 0x2d2438686d10e12 0x25e418f86d9163a 0x2ac44038b1511ee))))))) (q (q (q (q (q (q (w 0x17c44058a0b1012 0x302c1db42958b56 0x1e0c39e829506c6 0x16ac29a85f11022) (w 0xa564c189851162 0x7cc749815111aa 0xf5616682250462 0x14d464a88ef1155)) (q (w 0x306c4f743d786d2 0x12841dc82d30566 0x18be64a8111143a 0x202c50581110e19) (w 0x129471e467786d2 0x17c42fa88b50136 0x74c090811d0cee 0xd9c317816903a2))) (q (q (w 0x22941eb838d0706 0x22cc45e88a7117e 0x14d41b48c951d72 0xf5c58788b087af) (w 0x6ba1ebc53506d2 0x23244c2853506d2 0x15435089f2835f 0x19de1dc82b30c5f)) (q (w 0xa4412d8bad1271 0xfa40e9870f0796 0x1f2c3c18a0b07ca 0x278c4c888111016) (w 0x74a34ec2bd1232 0x1b2404d864d121e 0x1f644fb874b0612 0x12844d284a5094e)))) (q (q (q (w 0x17c42fa85a50b52 0x1ae4090811d0d3a 0xe0c1b3867702d2 0x23a40d78955071a) (w 0x26144f289191192 0x14d41eb899113c6 0x3aec583411d86d2 0x27d20d7c50d12a6)) (q (w 0x1cb433c86af0f42 0xe0c6da83d78942 0x299c2f981af071a 0x1f0c3e487791562) (w 0x16ac1e98c950f82 0x27e446388e71766 0xda40a9811d1306 0xb34118822507aa))) (q (q (w 0x24c02a41af83e6 0xf564f481d2859b 0x2c7a0d7c1af1c49 0x25dc1e989d1156a) (w 0x1b8402980f68cef 0x2c8c0d981b10dc6 0x2ecc3e1877307a6 0x3de173805480a7)) (q (w 0x323c546869d926e 0x1ae639e871d0a5a 0x1b862b5865d12a1 0x14b435b871f0d3a) (w 0x299c1f385f10be6 0x1cac42c88570f96 0x1ae639e86b90dae 0x1b8643483010dc1))))) (q (q (q (q (w 0x1dec558873d122d 0x96a3b9c779100e 0xb1c3638e351222 0x1e8639486790c42) (w 0xfde1fb83fb0a31 0x1d14126824906b1 0x7426881810ee2 0x34141fb851700b2)) (q (w 0x323c0918937181a 0x21ba3a2c1a7153e 0x332449b80b1092e 0x1f0440383e70bea) (w 0x36c36947458e8a 0x1f4c3b8818109a2 0x1f0c55887290c42 0xfdc02c80f707ce))) (q (q (w 0x323c0918937181a 0x1b8207bca9f162a 0x3dc3e083e70d3a 0x14cc38e871f0dae) (w 0x168c2cc87450a5a 0x3de39e86b90b4e 0x1f3401186350839 0x188c366890106b2)) (q (w 0x1adc24a842d0f42 0x17d468285170942 0xfdc17885a30b4e 0x93436841818246) (w 0x38dc63a874d0cce 0x1ca431082c70d62 0x14b4299871d0dae 0x48c1b583f70302)))) (q (q (q (w 0x168c1f38c8f051a 0x2a643e088070b4e 0x1dcc4188ab10f5a 0x3dc3bd877d0ef2) (w 0x36c49f40f78e7a 0xfdc02c82490036 0x24dc6068e1906aa 0x1ae42cc8c8f0246)) (q (w 0x1f043bc81a7153e 0x15206dc0f707ca 0xbdc02a40f785c6 0x27bc6fd8cf08303) (w 0x5640818adc849b 0x36c1dc82d1038a 0x8c40d6873d074a 0x163c2f340db83e6))) (q (q (w 0x1c74034855909ba 0x4041a2832b038a 0x143406d826905c7 0x87411883b70e7a) (w 0x197434b40db835e 0x1cf438f8c1f0ccf 0x1f744dc87848d3b 0x131c034841d0b1e)) (q (w 0x125421680230c6a 0x145c28a85f5038a 0x92434e852d02b2 0x1eb454c880706b2) (w 0x7cc49b877d0ef2 0x8e14381230462 0x8a034cded0e35 0xc7c10e82311d6a)))))) (q (q (q (q (q (w 0x8e39e8aff108a 0x1de4358c52d19a9 0x179a370c9370d3a 0x143401187458ade) (w 0x33f2011c1af043a 0x168c2cc88731372 0x17c42fa8249085a 0x201c1ac83f70a2e)) (q (w 0x1df43bc87ad1532 0x8a3b8c123126e 0x6bc39e850d05c6 0xf341e8821d0462) (w 0x71407d832e8047 0xedc011826905a2 0x253a011c0db0772 0x8c64740db8566))) (q (q (w 0x14bc25787d88047 0x21ca171c5f30a66 0x1dcc1f385990302 0x38da3d0c7790f82) (w 0x1f4e2f885f50962 0xa1c34e874d0a5a 0x21cc4dc89030012 0x1cf457f83a514f2)) (q (w 0x166456a42878326 0x27ba143c169050e 0xb3c15980550e2e 0xf441e6828705a6) (w 0x2b3c0c983b50f42 0xfdc3bc88070ef6 0x5a4606877d1532 0xb9402a42878246)))) (q (q (q (w 0x17cc23987268e2f 0x14cc2978e370fb2 0x62c19782868f43 0x22401a8a78850f) (w 0x145c3b885990822 0x14b40aa815b0be2 0xd6438e82710e2e 0x1cf41d2831f068a)) (q (w 0x1eb409181930462 0x1de4403877d1532 0x56e0f98169181a 0xdbc3b8c2ff07d1) (w 0x1d343d087d28fbb 0x21cc4dc89030fba 0x19a43578c749157 0x11b4299852f0c42))) (q (q (w 0x2f6c2f885f30e4e 0x1b5c3c488ab0b32 0x64c118815b069a 0x1dec5588acf036a) (w 0xfdc3bc88070f82 0x5a4606877d1532 0xa1c199812303e6 0x8c647823103e6)) (q (w 0xacc5714023835e 0x6d610e8ea282b7 0x1a2143c6a100a9 0x1c6a034c73d15de) (w 0x1a41db834515de 0x8c0d7873d036a 0x2a8c6064023843a 0x143c2f840698246))))) (q (q (q (q (w 0x299c0e8850f8aea 0x1f043e4877914f6 0x25142cc818107d2 0x5a418f806910d2) (w 0x1abe697877a8cd3 0xfa206dc0db0ad5 0x1eb43e08e190e2e 0x36c606877d0ef2)) (q (w 0x64c0b48669076a 0x102c042456b83e6 0x7141688067108a 0x15ac334c3b70772) (w 0x299c28783548ad7 0x1f043e481a714f6 0xed40c0831f07d2 0x64c46d859902b6))) (q (q (w 0x23442c08ec102d2 0xe7c0ab856b10c2 0x7cc0118369072e 0x8e118821d035e) (w 0x14b438f869915a5 0x1de440386a30bea 0x26946c58095126e 0x22040d7873d03e6)) (q (w 0x255410e88e90462 0x55c33440238046 0x6d40118397073e 0x1c42011c231035e) (w 0x4c41b2805504fe 0x55e39e8b01120a 0x74a0c0c5990d5d 0x55a0dac169059a)))) (q (q (q (w 0x6d40b483910302 0x63c0c981f310ce 0x9fc67841578462 0xd941dc80550566) (w 0x1cf40988abf0012 0xa747608dc88303 0x1c6c0aa815906ca 0x1cf41c88aff0e3a)) (q (w 0x2afc760800882b3 0x19c0e241b58e7a 0x6d412a80678772 0xc9c0ac8de30206) (w 0x1cf41c88b0115fe 0x8c0d78157076e 0x4c46a9836482af 0x1cf4580818f0f7e))) (q (q (w 0x15ae32c86668a1f 0x40c0da80670f7d 0x87419381591bc6 0x1cf41c88b0115fe) (w 0x8740ab850f076e 0x55e0d780230722 0x15413f86a513d9 0x63c541813106ca)) (q (w 0x143e39e83911602 0x2a0a333c09314b5 0x378c08181b500ce 0x2c0457f832702b2) (w 0x143c1db873d0722 0x8e0d7802302ae 0x1ae2033c3d31169 0x19743b041578ee6)))))))) (q (q (q (q (q (q (q (w 0x30920dac30f02b3 0x1a7c251871d18ea 0x14b4299852f0d32 0xfdc2f888bd116a) (w 0x2a6440383d307a2 0x1df43bc87731562 0x48c606867d0ef6 0x16ac761450f8e7a)) (q (w 0x3be0778cdc8cd3 0xf44310874d0f41 0x1dec55887730e4e 0x17c4296871d0dae) (w 0xf4639e8779100e 0xf443d6836f06a9 0xa1c46143d18efa 0x1d1a388c2b30d73))) (q (q (w 0x1b5c591836f06d6 0x27429687410e3a 0x1cf415e80551d4a 0x1c5e1e98773126e) (w 0x2a3440880f71805 0xd1438e852d0be2 0x55c1db873d063e 0x55e050805481ef)) (q (w 0x261c47d89990e2d 0x24fa38bc0550142 0xf423c4c09b013e 0x1e240ea8bb106d6) (w 0xedc197831f019a 0x229c4598123074a 0x201c54f8d04819b 0x14b43c485f101ba)))) (q (q (q (w 0xd141e8871d126e 0xccc091873d063e 0x229c45a80cd076e 0x33628783a51166) (w 0xf4c3b98717126d 0x5ac3b9893701ee 0x143c06683d302da 0x1bbc4a840cd8246)) (q (w 0x25043518699129a 0x22b41e985ab01ef 0x211438883b887a3 0x69c3e08bb3117e) (w 0x143e18f812306aa 0x268207bc3d301ed 0x1a9434d899d0dde 0x3acc1e980550ddf))) (q (q (w 0x1bba388cec303e6 0x19444ce46ef8d4e 0x1bbc02a47179342 0x22942f188b88ee7) (w 0x26923c4cd2d0b56 0x24da3d0cd1102ae 0x16ac3b948a79742 0x1dce0f98ec307a6)) (q (w 0x8e0d780231d92 0x2542f98a21126d 0x8c57541af8952 0x199e17b86668047) (w 0x2d62011c0231c49 0x24dc32887790d62 0x25044ce89a10b56 0x1a9c352869b116a))))) (q (q (q (q (w 0x15404b8e950e7a 0x89c11e823303e6 0x17c2358c227119e 0x16ac74f48ab8a6a) (w 0x22d44d2886f100e 0x22ce49b86a70ef2 0x21fa45ec097191a 0x3a7c2f889038a6a)) (q (w 0x1a7c34a89a0921f 0x231c6ce8b9a8d2b 0x27e46c58b9a922f 0x24e648789170b56) (w 0x8cc0f988bd00a9 0x233c3588227047a 0xc340ac46b1844e 0x22f60b88ad482b3))) (q (q (w 0x2dbc43784a710f9 0x36ec32e8dc8929f 0x1524f2cb591323 0x284c1f749f18d36) (w 0x944037800c93e7 0x4c45ac8c45053a 0xd8c1b08ac702aa 0x253c29689e494f3)) (q (w 0x37aa4f2c5f30be2 0x89c4f98dc9157e 0x1cf41c48aff1602 0x5a475a81d29547) (w 0x279440887831546 0x2bfc113823d03e6 0x23124f2c73d0712 0x19a44f24aa38d32)))) (q (q (q (w 0x2c0453c8ec90466 0x1cf4358838915fe 0x1a944ce46698046 0x15453cc6a713cb) (w 0x5a44f98de9158f 0xb340ea81d30216 0x305c35189d6859b 0x189420386271336)) (q (w 0x275c166886693af 0x143449c88110f06 0x5c45d142cd8e7a 0x7cc33482cc95a7) (w 0x1ac41c4823d0466 0x361c55e46698046 0x4c46504add864e 0x2b741b183b7076a))) (q (q (w 0x2c04113866907de 0x8c358873d0712 0x56639e81588047 0x273a011c0231c49) (w 0x9bc12646698d32 0x98c15980550e7a 0x24c3708c8e849b 0x14b44538c8e8dc3)) (q (w 0x1b8442283450e3a 0x1b8639e8aff0126 0x3741248635028d 0xfdc28b808f0116) (w 0x24dc60683591a0a 0x1e0c3d88a9f0fba 0x48c40888070f96 0x51e2968c8f0be2)))))) (q (q (q (q (q (w 0x51c38e850517e1 0x93418f873d0dc2 0x7cc57588670b26 0x8c12381b70772) (w 0x93625787ce828f 0x24547508b2705c5 0xdbc403898f13be 0x24dc688877906e6)) (q (w 0x25c402a80930cce 0x164c0f98123035e 0x2ab475641af8046 0x7cc28681af05c7) (w 0x1ea20d7c147063e 0x27e4091853506e6 0x6bc1fbc98512aa 0x8c2c9831f028e))) (q (q (w 0x51e0a38ebd03e6 0x8c40f980cd15d5 0x3341e8893c819b 0x15bc2c9823103e6) (w 0x51c11885d50afa 0x3a5a066cec90046 0x8c461c805511de 0xc7c06683f7028e)) (q (w 0x233c0f980230b26 0x51e7558054819b 0x6be10e85e30ba9 0xeda1e8c1b7076d) (w 0xf442ea83f78afa 0x8c0d780cd07a3 0xb4c36382fa819b 0xbc40588879108a)))) (q (q (q (w 0x1f042f983e90942 0xd543d781a714ce 0x36c18f81231a22 0x91c57581b70772) (w 0x8c0d7859303e6 0x3341cf839706d2 0x34440ab89708163 0x22b206dc31f0a1e)) (q (w 0x36e06d893d01ee 0x15f406d87a112a9 0xc7c05882310baa 0xda4011859303e6) (w 0xf44066839f072e 0x24c48140b18046 0x1ebc53380550be2 0x36e0918d1106aa))) (q (q (w 0x8c406d82e310d1 0x6bc2c981f30a1a 0x2c418f83690046 0x55c68840db819a) (w 0x91c08e89531346 0x6bc0f9831f01b6 0x3340a983690046 0x14d40a340b18162)) (q (w 0x56c2c0839f11ce 0x8c40db83b910c2 0x1c4447340db83e6 0x36c4528c950a6a) (w 0x2c447488d511a2 0x3341b483d10682 0x8c0d7859303e6 0x3362828de28163))))) (q (q (q (q (w 0x1a840498eb712fd 0x1542f8881110ce 0xd9414e8dc90566 0x1c7438d852d02aa) (w 0x7cc382839119ee 0x2c406685930e7a 0x8c0db83b90462 0x1e7c408890e81b7)) (q (w 0x14d443f809305ee 0x7cc4c5886681ef 0x8c40588023035e 0x14d407b8982828f) (w 0x8c402a8593028e 0x3de0f980230162 0xc9c6da82b31bfd 0x17c46a18a2c828f))) (q (q (w 0x7cc0a385351642 0x6dc1dc82310b26 0x3dc1c683690046 0x1dda0a3c0b101b6) (w 0xc9c0a38d1d0566 0xe3401181b70772 0x36e05880db01ee 0x36c764877315d5)) (q (w 0x7cc0a8829481ef 0x6bc06d82470162 0x17ca0a3c0f70046 0x1f245588a6707ae) (w 0x231c1e98bb30f86 0x4746da898313f2 0x51c1b48153071a 0x2c4193859303e6)))) (q (q (q (w 0x8c0d780db048e 0x2c601183d101ee 0x2c401181af119d 0xd946f486608163) (w 0x2bfc0aa85611322 0xe2439e871d0e36 0xb3456e83ee81b7 0x6bc0f980cd01b6)) (q (w 0x17542be89f3047a 0x1ac41c480230466 0x17542be83b70162 0x8e01180b10466) (w 0x3892058c3451c91 0x15ac38f40238046 0x16642548994819b 0x35fa06dc5f10bea))) (q (q (w 0x11342b240f78d4e 0x47638e871b09fe 0x51e32e830f0d91 0x1a9c0a8c69b1341) (w 0x227a0abc6c702a7 0x29a4520415b8d36 0x2cfc64f888a835f 0x2cfc5b9888e852b)) (q (w 0xb8e2cc892e859b 0x143470481191109 0xf46353889085f7 0x392464085011bc5) (w 0x3a9c4ca43d78ca2 0x752287c98711f6 0x175608a856b8142 0x154353850f1349))))))) (q (q (q (q (q (q (w 0x18d639e885a8a1f 0x1c72164c00d0591 0x198639e86e9072e 0xaec0e286850109) (w 0xcbc169800b01f6 0x1cf471446b18e6e 0x244c2cd8ba08dc3 0x3c00681a28e23)) (q (w 0xed456482528e37 0xd1468c47738c6a 0x2d942f847778e66 0x1f245058a670e1a) (w 0xda458947a18f8a 0x1e7e17b87cb0f3e 0x1ea643e867f10f5 0x1a844c0867f12fd))) (q (q (w 0x19fc47147dd8d36 0x216e34d86a111ca 0x229e1c6838306cd 0xd8a477c02f0e65) (w 0x2b4a453c73d114e 0x164c69149038b36 0x244e39987370dae 0x5ec29e853f0499)) (q (w 0x299c0e985f10be6 0x1f2408f811b0ef2 0x24c5a88e270f82 0x14fc25687ce849b) (w 0x17cc04c811b0a7a 0x299c66b81d10be2 0x28bc3e087c90ef2 0x38c2256c1710b36)))) (q (q (q (w 0x28bc25687c1023e 0x1ac41db44ad82e2 0x330c2e0819317ca 0x30469c46b1848e) (w 0x2674328867f0d86 0x1a9c70986a502a6 0x24be54d89368183 0x263e13482d317f5)) (q (w 0xcbc00582bb19a5 0xfde1fb87369323 0x19ce6e382c90ce5 0x14342f380c10d61) (w 0x2682358c0550046 0x1a9c709869b0cfe 0x384a517c055145b 0x14b41ff4a41839e))) (q (q (w 0x268451c8ad38b36 0x261c47d8995116a 0x1a6c35286a1108a 0x1cf44eb86a71c26) (w 0x28bc6b38a410a1a 0x2b4c34e4add80aa 0x23ec4ca88b51c5a 0x1a9435082c9130e)) (q (w 0x143439e89d70d4e 0x2b4e2508e7a8d3b 0x8c0f98add076d 0x1ac40ee85e3043a) (w 0x2aa2358c0551c46 0x2b765f286610ac2 0x9a4577cec51a31 0x243c2cd8916960f))))) (q (q (q (q (w 0x243c5348b50921f 0x25044d1899510de 0x28bc3bb83b6921f 0x8c28685e703ba) (w 0x19bc15d49178d62 0xff4762858f00e6 0x64c39a83b70e6e 0x244a1feccc30b82)) (q (w 0x25044d183730a6a 0x15451781f30d4e 0xaea587c05515d2 0xed4564867f0e02) (w 0xc7c17c89cf07ee 0x2840918bb115da 0x25dc4cb8947156a 0x245c2f18b0f11ba))) (q (q (w 0x15401181f30d62 0x1cc33783dc8d63 0x1cd439b8b690b1e 0xf7666185c10326) (w 0x342c7c25106c1 0x30412349178012 0x1cf41c88b0107ba 0x15428685e70d62)) (q (w 0x73c34e4b0f8046 0xc9c02a83b91c26 0x77c1b180551c46 0x2c3c10e85e303ba) (w 0x1ac40f9873d0722 0x2c3e5168d188d3b 0x1cf41b1832700aa 0x1a946f4899c963f)))) (q (q (q (w 0x2c8639e89d70d4e 0x2ae41db8aef1089 0x10342e98a9695df 0xe0c5774b258816) (w 0x7740ef8b1f071a 0x1ac4011850d0bce 0x28b439b4aef8d3a 0x2c3a59fc57d163f)) (q (w 0x15459f83b7064e 0x2cfe35388fc961f 0x1dfc4ce830f1cb9 0x1a9c70986a502a6) (w 0x1a7458780229693 0x1bba34ec6b115de 0x26944b888b507a6 0x2bbe1598c088d63))) (q (q (w 0x1c5a5b7ce1704d2 0x21ca38bc69b0d4a 0x29aa5b9c8810b32 0x2c2c1e984a905ee) (w 0x264c4da8871116e 0x17942f189a912e6 0x14240724a6b848e 0x1ac635386b08a13)) (q (w 0x17ca5d0c5e11cd5 0x299c36b87271cda 0x1f244ce8b671562 0x2c4c35289a10f86) (w 0x25c443785990d36 0x68a5d1c43b134a 0x1ac2063c0c700d6 0x1a9c38b46b19616)))))) (q (q (q (q (q (w 0x15439e88030e2f 0x211416483b4975b 0x2eb41cb839f17e3 0x2dbc2f385530dc2) (w 0x15434e8ba1043a 0x15434e81f314d6 0x3c4214852694d7 0x10a60d180070252)) (q (w 0x8c47118ba10d61 0x15434e81f314d6 0x9361b9824c8d63 0x23ec4cc886f0b32) (w 0x25044b889a3130e 0x179421d89a511ae 0x7cc7358e230d4e 0x47c25187ce94d7))) (q (q (w 0x7542f9816b02da 0x14fc3bc8a6703a6 0x32543e087c90a7a 0x22dc0508bb30b56) (w 0x26d446c89b3154e 0x23fc4b989931286 0x14a0b5c9891356 0x74c0e8809d0236)) (q (w 0x5c45d987c10ef2 0x261c47d88b506e6 0x235c4a089711346 0x2c2c353843b134a) (w 0x19da029c16b0bc2 0x274c45d85e11616 0x8c411280531352 0x7cc0a286b114d6)))) (q (q (q (w 0x39aa029c0550d3a 0xc4a0b5c0550d3a 0x358c51c81b7039e 0x28b40a9899d0e6e) (w 0x19de39e8e130d4a 0x17941238eb300aa 0x1ac6029816b0aa6 0x93447fc593163d)) (q (w 0x261c47d899910de 0x235c4a089711346 0x179c353824d8876 0x1540f9824707fa) (w 0x12a40d78b509313 0x264c4a188711366 0x26242f285e312e6 0x15434e81f30d62))) (q (q (w 0x6be02a8e2300a6 0x2d244ce83091ac5 0x1ac63528a2d02a6 0x335a4a1c5530cc2) (w 0x1c6c1dd49899796 0x1a9c4a1471b8592 0x397c39b49439cd6 0x16a42d287d894d7)) (q (w 0x2f419e81628b4b 0x355c0378bcd0696 0x14b46a88d190d8e 0x267448987331d0a) (w 0x268c0f986a5145a 0x8c44cb85e1164a 0x22d41b984ad1342 0x268c4c388fb1332))))) (q (q (q (q (w 0x265c46b894112e2 0x89411881f30876 0x6bc4a189270d4e 0x14e34e805500a6) (w 0x4fc0818e9b0509 0x4d41b2829d0aa6 0x2f61c8873d1006 0x1c7405e86771bc5)) (q (w 0x17945498553048e 0x14c1c8869d1326 0x2f675980550e7a 0xa1409f863f1ab5) (w 0xa742848163007e 0x4d4401871d06ca 0x5ac2f08a930aa6 0xe4458080bd0462))) (q (q (w 0xc9205ec0530e7a 0x1b4436783cd01be 0x1a8412786d90a3e 0x268c1a783a50d4a) (w 0x24043c587a3134a 0x17cc29e853f095e 0x1e7c408883901b6 0x235c4d282f70b32)) (q (w 0x261c4cc886f0876 0x179404b85e11346 0x15471180550d4e 0x28b44778d1881b7) (w 0x36c0d7c055027f 0x5ac05e805303e6 0x1e0c66b40db95d6 0x29dc58e82e710b2)))) (q (q (q (w 0x235c45a89a507a6 0x2c2c2f289a30876 0xcf635382858bc2 0xcf2256cdc9114d) (w 0x2f402a81f3035e 0x36c118805302d6 0x48c333405395d6 0xe7c06640bd8786)) (q (w 0xba41d840cd8e7a 0xb841f340db86b2 0x1de43da87c1075e 0x2f44d2416b8ef6) (w 0x2f64a0895910de 0x25620d7c9270d4e 0x1e2405d433d8d4e 0x235c4d2899d043a))) (q (q (w 0x7cc35386a502a6 0x6bc19e8e230a13 0x170458f451f83e6 0x18fe2f382470b53) (w 0x265233bc51f0392 0xbdc25088b51cc6 0x267461e821d0bc6 0x28b40a988cf10de)) (q (w 0xcf434ec6a70d4a 0x14c02a851f0cee 0x1bba28fc0551c46 0x1a9c4d288b50b56) (w 0x30419e8ae50cef 0x388c118805503e6 0x306029851f00aa 0x6ba28fc4a11835))))))))) (q (q (q (q (q (q (q (q (w 0x6be0f981c90c7e 0x237429a8ea916a1 0x18fe04b88e710c2 0x178c71186a7121d) (w 0x18fe0f9863f043a 0xbdc456857f1289 0x21a4556821d0bc6 0x18fc4a3893b11a2)) (q (w 0x14c4938055035e 0x5ac5e940c18182 0x22d41e088b51a12 0x3234091833d0d4e) (w 0x8946b281af924e 0x1540f980c10462 0x152060caeb00a6 0x1e26029863f867a))) (q (q (w 0x321242cc16b03a5 0x36bc37a85bd8b7a 0x32040aa8559168e 0x54c4ce86511c92) (w 0xe4457f86a70d4a 0x7242f381558e7a 0x1a72060c0c100aa 0x1a9c28488d7044a)) (q (w 0x26540b988b48a13 0x1e2406085088ab3 0x34e2060ce2500aa 0xadc18983610c72) (w 0x1bc41328269068a 0xffa284c73d0e66 0xbac1d7469d8b26 0xbac65b46f58f66)))) (q (q (q (w 0x5f40b58a3b05ce 0x32bc3e947898786 0x4843bc8a6703a6 0x1d7433387c10f92) (w 0x1704643475d8786 0x21bc3ae89a5114f 0x179c0f98247012e 0x54c709833d0392)) (q (w 0x14d44cc88fb130e 0x30402a86a71346 0x2d02123c053124e 0x5ac0e982e705d6) (w 0x8c445a8d090782 0x7240f986a7048e 0x91e0298055067a 0x243e4d08e7b133d))) (q (q (w 0x244e311861f0e11 0x91e02a82471c45 0x265443782f70afd 0x8742f18225116a) (w 0x268c46b89590a6a 0x14c49380550d4e 0x15471182470182 0x243467040c195d6)) (q (w 0x87633f86751cf6 0x1dec36b883119b5 0x37ec51e8b670c26 0x3344a0843b133a) (w 0x1cf435386a502a6 0x91e2f280970aa6 0xa74293803319fd 0x200c38e83651a6e))))) (q (q (q (q (w 0x91c09a83911526 0xce02a873d0aa6 0x21bc5a889e91479 0x25c4a089a30876) (w 0xa7635382478bca 0x1f0458983690a11 0x28f44d28779145a 0x10ec437899d0f12)) (q (w 0x1a9c70986a502a6 0xa74284c5e5012e 0x1540f9833d0066 0x15471180c100a6) (w 0x269437486b0853b 0x10ec4ce878916ce 0x15fe35386a502a6 0x1eec1f382df075d))) (q (q (w 0x11d421942df8f92 0x17cc2f884f1019e 0x299c0d881b3140a 0x166c16f87750f02) (w 0x10ec2ac88b50782 0x2644c388fb1332 0x33e2f0809d0142 0x5aa0d8c6a70875)) (q (w 0x37dc45a81b38782 0x1a9c067c5e1019e 0x7cc19e81b102fa 0x8c4060805300aa) (w 0x359402a8e23053a 0x2bac06085e500aa 0x1eb4636835880a7 0x194438f40c18efa)))) (q (q (q (w 0x1f9471c87da853b 0x1cf4580869713de 0x279c3f287d685bf 0xedc19383d70302) (w 0x1a84352869b05be 0xe4457f8b0100aa 0x48c4a241818e7a 0x19b432242df934e)) (q (w 0x253c61e86511c26 0x2dc4d1899d0942 0xdcc13882770772 0x199c71380c10676) (w 0x1cf44a08123126e 0x266447d8987040e 0x21bc17b81c9012e 0xf740c981808183))) (q (q (w 0x60639e83911602 0x12843878d1b1791 0x287c1b4838d1342 0xff429a898b0bae) (w 0x204442481811346 0x21bc0c980c10f3e 0x7242f38993012e 0x17c2060c20700aa)) (q (w 0x12c42d287d50a5e 0x2dc3a6825b095e 0x201c1e583cf06de 0x48c3bc86671c4e) (w 0x22d44a0893705ee 0x23ec4cc809710de 0x81c0e48993130e 0x287a05bc0c100aa)))))) (q (q (q (q (q (w 0xbc2968c5b1436 0x26743288e490e3e 0x1cf470986a502a6 0x1543cf88110722) (w 0x23fc49c4181840e 0x1e7c40881811d3e 0x2dc4c9809710de 0x81c02a81c90182)) (q (w 0x1cac2398c7a816f 0x1c0416440c18e4e 0x263c4224181876a 0x38620c0cab90302) (w 0x2bb43be82e50f5a 0x9de1038123126e 0x19ca19dca911c31 0x19840c0c18115de))) (q (q (w 0x2d1a1e5cab9183e 0x7040de871d091a 0x4041cb873d1952 0xcee19d83e8879f) (w 0xb9453843dd840e 0x81c0ea8aed0efa 0x1cf46f68e488867 0x73c71644758ca2)) (q (w 0x64c1e786b108ea 0x26740a98e131336 0xf4c4d243cf8d4a 0x1ac2246c8b50cee) (w 0x266c1e7848d15ba 0xb9c17683dc879f 0xf3c4d1837304ee 0x179c4a08993040e)))) (q (q (q (w 0x14c02a80b70392 0xf7639e8e3884ef 0x68a257cd1713dd 0x392278c005000e) (w 0x140e0b2815d0a06 0x30a2acc8450e35 0x30e1dc8081059e 0x24c41dc82b10efd)) (q (w 0x377c06180088baf 0x24c439e803f157e 0x195413e82a88187 0x1a940a9899d061e) (w 0x30c47e85d70086 0x64c4cd873d1602 0x1dfc1598e108087 0x24c4021838d0772))) (q (q (w 0x23f2021c0550326 0x179a061c1a1033e 0x15410380b7079e 0x2fda154c0530392) (w 0x10c15489a3161e 0x81c05b82771326 0x10e0e485e700a6 0x2de1bc86e31769)) (q (w 0x3832021ceb30085 0x211213bc009001e 0x9c28142a9868a 0x1cf4098863506ca) (w 0x81c05e8054879f 0xf0c0b58c0c817b 0x81c4ac8941134a 0x5a4021892700aa))))) (q (q (q (q (w 0x1146c9871c82d7 0x140e39e8d79168e 0x7022ebc30918ad 0x175c71684750202) (w 0xf0c37786510b26 0x25644d28e13133a 0x14c35280bd02a6 0x10c493820700aa)) (q (w 0x16a42f340bd82d6 0x16a602a81c902d7 0x20c0df40bd817a 0x2f675980bc8cc3) (w 0x2d1c207865b0e3d 0x197438f46678e7a 0x197c4228c068dc7 0x1cf41c88aff1d12))) (q (q (w 0x40c28281c08cbf 0x320438e865f081e 0xe4457f8503168e 0x194453c465f8e7a) (w 0x1d7429681531902 0x1540e4809710de 0x266447d8987040e 0x2792377c9a512b2)) (q (w 0x6440c688fd07ba 0x54402a47018722 0x16ec08181be82a3 0x2bfc33381508b77) (w 0x70a38dc73d0722 0x1c042dd871b0b7e 0x9722ddc0550102 0x1dfc0c8818d157e)))) (q (q (q (w 0xe4457f85030cbe 0x4040ae465f8e7a 0x4c455f803f0012 0x70c0c8818d11fa) (w 0x16ec32f85bf0106 0x72402985e70dde 0xe4457f8043124e 0x245a05ec73d017a)) (q (w 0x2f20c8c73d108a 0x2f602a81c902d6 0xd920b5c2550b1d 0x3acc05e429b8536) (w 0x22d40d98c0c817b 0x7244ac8d091282 0x249c02a86a7040e 0x12322c7c0bd0086))) (q (q (w 0x16ee02a86a7040e 0x342445a81b303a5 0x81c0e486a712b2 0x6ce02a81c9012e) (w 0x54c4ce86e91c91 0x6cc35386a50d62 0x2f42c783910b76 0x252205ec04300aa)) (q (w 0x25044d289a30a6a 0x249c02a82070d4e 0x1540e481af0b52 0x1b341d541af840e) (w 0x1c3c384851507b6 0x1df43da8a0b1532 0x14d410381d50ef6 0x163e10388588367))))))) (q (q (q (q (q (q (w 0x1f022d4c7a107d1 0x81c1f3858f0dea 0x10b46578e368b77 0x2a3452d8517013a) (w 0x299c50f87c1153e 0xf0c10383e70f92 0x96c15683aa8cbf 0xde41bd8363063e)) (q (w 0x283212dc73d06d2 0x32bc71b825b086a 0x197c08581210e92 0x5d43d98a67143e) (w 0x16ec3e087c902f2 0x14d410383e7151a 0x105c28b425b8786 0x6cc3be864f1532))) (q (q (w 0x1d2440d812103aa 0x1a6c1038cbb0f0a 0xbd417985350d4a 0x5d405b82e105ce) (w 0x96c173858f02f2 0x2de29a82070786 0x4861e08cef0e6d 0x384c103846b1519)) (q (w 0x29aa0d9c05502a6 0x28b409081b305e2 0x268c29a80b7134a 0x25644c388fb1332) (w 0x1cf4353815313ae 0x6bc2f3892700aa 0x10e0e48043017a 0x38b42eb81811745)))) (q (q (q (w 0x200c1b48391072e 0x1cf42a98651019a 0x26744cd81531c26 0x2de02a86a70d4a) (w 0x14f405ec6d90181 0x16642f885f30a7e 0x1f0c5588999130e 0x1c2a060c7c914ce)) (q (w 0x3a1436b8d5114ba 0x268c4cd824d0e66 0x282c06089a5145a 0x1a8434d81c90f8a) (w 0x267421d81531c26 0x33635389a30d4a 0x14f42bb8e510be5 0x3ae456788070a7e))) (q (q (w 0x5dc0e9877b0ef2 0x16641e68b271976 0x243a090c2f5040e 0x4844d28a2d1aa2) (w 0x21bc7438433023e 0xfa458982f105ce 0x25041b980cd07ca 0x54c350869b040e)) (q (w 0x266447d89870876 0x268c352899d1336 0xf7447e40cd8d4e 0x3041f483691602) (w 0x4fc14289a50fca 0x384c350869b0e7a 0x268c352899d0876 0x60610380550d4e))))) (q (q (q (q (w 0x185c00083250da1 0x1e8c36c83db0242 0xbd43c2881b196a 0x2cec549412185e6) (w 0xf943958369109e 0x1b643c5824f0242 0x16640608cb1196a 0x604173813f134a)) (q (w 0x2dc4d180cd069e 0x10ec4c388fb1332 0x1a9c34d86a50d42 0xe94021820700aa) (w 0x1b1c7628dc8816f 0x12b41c68de88183 0x154c2bf8032819b 0x15435389591346))) (q (q (w 0xce05b8043040e 0x26740a98a2d1949 0x33c4d286a50243 0x266c123817d0786) (w 0x6c4382820712b2 0xb9c2dd413f8d4e 0x1a9c4ac817d0b1e 0x1540d8813f0303)) (q (w 0x1a940908508827f 0x33c4d2899b040e 0x6c40be8705040e 0x18fc35383c300aa) (w 0x10c05b8033027e 0x1540d8818100aa 0x2422019c043016e 0x388a021c18f0316)))) (q (q (q (w 0xb6a019c0550066 0x2de04082b30d06 0x1cf415382990c89 0x235c2f18994819f) (w 0x15409fc6a70243 0x23f20d7c0330303 0x61c3f281e70256 0x84c24641b19a92)) (q (w 0x384c4ac81b1116a 0x325c45a41b38d4e 0x26944d181b10a6a 0x79e3538e131326) (w 0xacc71680b108e9 0x1a9c7098153133a 0x6cc0f283b70772 0x133c5c140b18d4a))) (q (q (w 0x25044d1853506e6 0xedc18f86a71326 0x1d1405881e703ca 0x3a540d7805300aa) (w 0x2c602a833d00aa 0x25120d7c2130b51 0x217a123c8d10bc6 0xf2a126c2130436)) (q (w 0x267461e873713fa 0x1a9c3528153145a 0x96e02a8e131572 0x14d41b981af1169) (w 0x1a9c4c989a30362 0x28b43bb41af9c26 0x96c0d781e5076e 0x14c0198055119e)))))) (q (q (q (q (q (w 0x2c419e8055191a 0x15bc09f40b180aa 0xf5c4ce41af8bce 0x6c635386a502a6) (w 0x96e1e7825719a1 0x6bc09681b106c5 0x37220d8c73d0722 0xcb41598253157e)) (q (w 0x179c0c983b70772 0x325c45286150fca 0x237c47488e70a6a 0xa160d8873d11b2) (w 0x1dfa0f3c1e503cd 0x4b43538b21071a 0xee419382b3055b 0x384c0f382db876e))) (q (q (w 0x96a0d8c1b1050a 0x178c0c381990766 0x1cf409683631602 0x154467839105b6) (w 0x79e70b80530066 0x345c25682650559 0x233c0968e1703ce 0xcc02a81b11572)) (q (w 0x154058833d00a6 0x6c62f28d648163 0x2c601980550162 0x1b8a0f3c033119d) (w 0x57a12dc73d073e 0x305a142c4ff0a0e 0x358c74383b90cda 0x21bc4ce81e50ca2)))) (q (q (q (w 0x1cf435386a50366 0x19fc2248d508367 0x1d420f2cd391cf6 0x14d41ff83df07c2) (w 0x26944d185990db2 0x264c4ca898711f6 0x1994156c6a70d4a 0xbc417b81b30bc6)) (q (w 0x6bc0a98e17067a 0x14c01980550162 0x369c0f28e16835f 0xbc402a81af02a6) (w 0xcc02a81b10162 0x6be6e38cd08163 0x6ba0d9c15300a9 0x6be2f182c9001a))) (q (q (w 0x268a16dce91118d 0x2012170c94106e6 0xbce0068009001e 0x140a192c1b100a9) (w 0x175c71684751cde 0x194405d821b10de 0x26544d2899d0b32 0x1a944eb8e1302a6)) (q (w 0xcf62f1873d0d4e 0x6d639e8aff0369 0x34004800f0fb5 0x14c19e8054873f) (w 0x22d2029c0b103ce 0x2b9435386770426 0x14e058805500a6 0x1b0c53384a10bdd))))) (q (q (q (q (w 0x289432687c90cf2 0xf0c2cc8a0d07c6 0xb8429a82ad067b 0x54c4ca89a51346) (w 0x1b521e5c6a70d42 0xf2a1e7c321099e 0x249c0f385e300a6 0x2c4a1e5c0550162)) (q (w 0x21bc1b487cb0436 0x33d435886671072 0x1b5c37486e7090a 0x26743998737187a) (w 0x28b40a989951282 0x1cf435386a513ae 0x276c4c68a8487af 0xf5c02a43df9222))) (q (q (w 0x79c2f180b1124e 0x2ce467a43d78796 0x1ccc29a86d70e1a 0x26544a089a305c2) (w 0xf2c1eb86a7145a 0x249c02a81e70bc6 0x5fc22e43cb8162 0x15cc2f7802101ae)) (q (w 0x299c2898c290aea 0x213c42b8a9f14f6 0x4842cc8b1d099e 0x14d446586a70d42) (w 0x8647488e70786 0x35e3d9884f1639 0x175c09b417f8b32 0x28c66882550c72)))) (q (q (q (w 0xeb41d581690556 0xd8c1ee827d063e 0x86c1b4886f06ca 0x178c39e83f9067a) (w 0x5fc15683c3025a 0x26944ce85350786 0x384c0a981211346 0x1a9c35286a113ae)) (q (w 0x14c01085e30e7a 0x2c4493803300aa 0x3a246a840218796 0xe0c6d64053987a) (w 0x267439980530de2 0x1a944eb8a2d02a6 0x79c096873d0d4e 0x8602a83cb0042))) (q (q (w 0x82029c73d1565 0x8601980550362 0x30bc338847f0e6d 0xe3414d81648067) (w 0x860108e248147 0x194433f873114a9 0x1a944be40b18e7a 0x860108aea825b)) (q (w 0x75a09bc2711a51 0x1cda0bfc8390f06 0x22c20d8c6710af6 0x6c401941e783f6) (w 0x6c616782c88067 0x12a4430429b8546 0x5bc0e942ad91ae 0xf2e36f8de6867b)))))))) (q (q (q (q (q (w 0x21ba1ebc39d1005 0x37da1eec8d71c66 0x236c45c80a103f6 0x371a1f0c95d132a) (w 0xfc41cc839315b2 0x166c5398cd687f3 0x7ec102885e882f 0x112666b83e08867)) (q (w 0x11764b68a3b11d1 0xc5a0c8c00f0321 0x218223ac26504d2 0x234a246c43319b2) (w 0xd92281c9590142 0x89c1f84509852e 0x25a22bfc3890ae7 0xfc4010458f8d32))) (q (q (w 0x19fc1fc80328b53 0x16ee0fd8bd287f3 0x1cca2f7c449115d 0x19fc01986131ce6) (w 0xb0c721461592b2 0x17cc2f884ef08e6 0x16ac395872d075e 0x201c30a89a50792)) (q (w 0x1de43da88311562 0x342443781d30ef6 0x26644a088d7116a 0x1a6c0a98959130e) (w 0x7cc70b86650d4e 0x89c11e80970466 0x388c01080550b52 0x2434524447380aa)))) (q (q (q (w 0x18946e3821d1cf6 0xfe4019823d07d6 0xfe61c983990cfe 0x371c0d78629056d) (w 0x89c1f98307056f 0x249a2d4c3930732 0x22cc20b86158876 0x8cc11e88b5012e)) (q (w 0x1b1c25083f303e6 0x235c3bf83070d06 0xe6402a86a71282 0x16a41ce83f90726) (w 0x388c0108e1708e6 0x265a1fcc1b300aa 0x11fc5ab44738cd2 0x8f435645a98e66))) (q (q (w 0x18e611383f28c2f 0x87232fc23307e5 0x185c1f78ab70566 0x369c5778558843b) (w 0x8c577880c8ccf 0xe4c33385e107e6 0x197c10e83ef0732 0x371c6cf421d8c72)) (q (w 0x89c2f1894b035e 0x196c21483b68c73 0x154c1a2806f0ca2 0x179c2ac80531006) (w 0x14e39e8aff1782 0x17841f880231cd5 0xc1c31c829300a6 0x3592029c21d061a))))) (q (q (q (q (w 0x154e3c1842983a6 0x14b42a988110be1 0x100c6df804b02c6 0x5a427885d30346) (w 0xd140f983b707ee 0x389403786ed0696 0xfc455c86730b26 0x25c33f87370e66)) (q (w 0x87418683070c72 0x1541fc8bc10c2e 0x1562037c0211c2e 0x2f21fbcdc71b3e) (w 0x201c2ba85f109ca 0x1dec3bc8acf1562 0x105c66b81710962 0x269445a886f0876))) (q (q (w 0x1a9c4c389991346 0x2c2c71180971aca 0x7cc0118ba10bce 0x2f04029806f07e2) (w 0xc1c31c86ab0cca 0xfe430b821d061a 0x14e01080551c2e 0x371c6688d9f0591)) (q (w 0x2f6353877e80df 0xc3418380530726 0x8402a8e17043a 0x24e44c9405387f2) (w 0x1540298152843b 0xfe60fb88ba80a7 0x19fc59282a90e65 0x112441e88d2882f)))) (q (q (q (w 0xf8422e85f31b3a 0x1e743da878114ce 0x22d221dc0970f36 0x235c224c9a50032) (w 0x92c4ac89871332 0x25c21d82ef0d4e 0xf244168df68877 0x237457c89d31176)) (q (w 0x25c585843b12be 0x105e18384168877 0xb5c74185a90e6d 0x9c421d8417062e) (w 0x4d45498365063e 0x15fc02a873d0bce 0x8f40f98bc11c2e 0xe241f782f107e2))) (q (w 0x1e7209ac02100a6 0x9c417784a10ea6 0x2cdc1b082ab16da 0x2aa471283450cea) (w 0x18946e385930af6 0x19fc01987370e66 0xfc40f980550e7a 0xce1f7830705e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,20771215915279992755492794126762762269),(16,123160269160601),(17,76170591781472191932211287),(23,1103504516803125429),(25,344405803084283667017043716615155943276558),(28,693282995252667918627511648273),(33,8264983604474263158880),(38,1049431082355728518),(41,123160269078681),(42,46),(43,480499473145944359174848778923432426545168),(51,702630266581557309),(52,26296202859679909463449626),(55,8670951598329846628490),(56,8043694749677467713692),(59,8892393620597372199057),(60,75264524651099022461124776),(70,37783211944482009621430304),(72,4464548965583463874585),(75,86871082655759),(81,74356907723991188050747542),(84,10604380303),(85,963870386419859607),(88,626472924513770034453660074207),(91,72846451443765950217953425),(93,5050916748228279694518374927654944),(94,98967590600751),(95,70124486732194071539032209),(96,4888625278009009232078075929624730),(97,986391133134307406),(99,36225682062139169238487847251502792840),(102,571997215149653851487989866646),(103,1040455773703315625),(107,1418702610219368508),(108,139102181204047),(109,777520038599202472565867233302),(112,534854176828936409132123234440),(114,116560246309013),(119,134702389682331),(122,8458220421365709024671167666167834),(123,963853889651286063),(136,1134992876125462556),(142,616568497505045712391198146712),(144,122601586933790),(150,126456722620463),(154,8265145767598033797273),(155,1108012517093335079),(159,122601586679838),(160,9335137998014477107401),(163,1121528812326428817),(165,381162111102365693441758055586132855504904),(168,1966158),(169,1966127),(170,75263860505256475099340847),(171,129756332163119),(172,5111783787105978417699458544664745),(173,131951596265496),(181,9076626847211648532614),(187,122407096840658888262115334),(191,1670852505929695246),(192,14966013982),(193,8191322730618527391891),(200,68916999794653686249390248),(210,981886983952629915),(211,3383607),(212,981886983818403975),(215,71032804622058760063746207),(216,1026919682966642856),(217,240),(218,623997044324437716626805432465),(220,121508115734677),(229,995415927796752562),(231,129205167038618),(242,1139543212648333488),(243,7084252339176946802719),(244,111838108835818465202454612),(270,7140032177226484546099251348357152),(284,8892357587952868188320),(291,1004402778501988382),(294,702640713217089569),(295,194620672491619),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(301,9187564038827596390553),(302,92918531571846),(303,95117554827398),(304,99515601338502),(311,1917155),(313,11437526291494759424041),(315,8412526040113757683728),(316,10847144907794660253719),(320,100066833784966),(321,126456052383911),(322,8154420235271450837128),(323,107),(325,14905496164052754554914),(329,139104932995265),(330,1116992773347090489),(333,1049464069583937707),(334,9187586566722344911032),(340,1103507265045233832),(342,711647912471961630),(343,10994736874783114616842),(347,71032619987984836755521695),(348,128655344107691),(349,128654404575370),(356,1026919682631098536),(358,1116998270905163831),(365,9150404801458388541468),(367,8043744286519219970071),(368,1116992768381034553),(369,309521583664748077786442694688),(377,8412526040113757782044),(381,6715326495140123959319),(385,2271877479334687806636249575604240),(396,131954281685136),(397,14832787611),(402,14967037982),(404,9076626847213997441171),(407,100067639189650),(408,74355800923858063028789417),(410,1085496717980950733),(413,215421213946507966182341214239),(414,10551803340134145040398),(424,14698602679),(430,9187564043226113040535),(435,564568062428483462197262221462),(442,117570471193471488694116358),(447,16577749207),(463,8855464075063215849584),(485,9335169522659562496173),(487,13651032017342168522807),(488,10200932376),(490,1445673074652561422),(491,9187586561773468655769),(494,708149460354184458774054821920),(495,594245071879327059109264850984),(496,708167595791306964461815545903),(507,581897711821190752562184437916),(508,8264843959342521901073),(510,1139547059864952989),(511,144296673199045706213600313230392679481376),(512,14794739153262386675778),(521,15503941847),(524,75264709154589450182508744),(526,12027736546106405347334),(530,569517102982069618609310728327),(532,10552249204743659012110),(536,119311374540951),(537,702640713216827423),(545,9076847545038497456278),(548,343030547830704921339880353139820037668895),(549,132504641470601),(556,264946977058585753522872246294),(564,70730351792736861997449354),(565,139104396075101),(567,269902967976462551764787347462),(569,16107962464),(570,131953543487632),(573,11806461178467179749408),(582,711654512695975969),(597,1008885488952279121),(598,564568062428483457798947152022),(599,139104865878189),(601,12987016787981905428497),(603,1026944424327389329),(604,1085492868750647441),(609,67707852749232456374354064),(617,72846451646456524242059469),(618,916177786918906049288787607570),(620,9076798001594171072659),(625,9076838540038198575238),(628,503638508511075218679651362702857299361826),(632,981871590655615111),(637,837768498281513018),(641,837756396002205711),(644,9076626847213729161366),(645,623996741318188052621787824276),(647,9298140851200601022496),(648,8191075032088662122631),(649,1540281106246066246),(654,1121521114201645228),(655,596758430023418982762189094944),(656,74357129242571901738057926),(664,1445708812606111776),(673,9076798003243573190857),(680,29319845722928921511723030),(681,15975591962414267187214),(682,75264524628598619127906464),(684,564566551271195428713596698780),(685,9335174030106943537182),(691,1117015867454570648),(693,10551893420373096783894),(696,61479147827040502342054075154961858594),(697,106115221414041),(703,106115154305177),(704,810742502202261534),(706,11806479192865622130720),(711,131953878229050),(718,1026942225773822109),(719,9335137998015014060236),(722,123314123386407213708361757),(727,2028478672963555933725056765018140),(733,10551974491763392094230),(734,139104395944141),(740,8412728729038313152669),(744,5111721883152100106344667381137553),(746,86441406191725022686732313),(747,1085496718383227025),(757,5801318858520820594658659476439071),(758,8523395679932774531207),(759,389319252993358163642947953220848860782606),(763,2535600817008393658009086796701713),(768,8523395681032353800393),(772,76171219020334487710736585),(778,122601586999374),(780,227808473500905415388657041430),(781,129757607059595),(791,16913350780),(794,1004403884255756423),(799,1523770),(805,103371422700298189270614038),(807,13282160193960348811304),(816,66498483964537087903039633),(817,5111781311226231937892171847663784),(829,16711999710),(830,29319845686869884500394006),(835,1139539913509134509),(839,1080994218401956012),(840,8191178615430451511449),(841,9298240007366338158752),(842,1966187),(843,1966310),(846,300827226698099719283340290475021444595744),(852,14905473672996545216558),(854,132504104468625),(855,1292583676697829402),(856,9335173996570026295343),(858,931027628072796158036596424736),(860,15704752156),(869,10551785325185745502233),(877,1693419986251063352),(878,67133518578305132504567109716080394274),(879,1139547061341290669),(880,136904567415000),(882,10884029392041627942946),(889,136355885252788),(904,240187873930778806523334483997),(906,12765628834750780792858),(907,16712015919),(914,106390084339080283384422432),(925,9335151509361906786461),(928,14351864145614343323654),(929,1666400589724663858),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,37783396411922746716946464),(938,3547451),(939,37781330205429911982964758),(940,3285257),(943,3481873),(944,5111783788617615348115299561242796),(947,3350805),(949,3449113),(950,3514649),(951,3547417),(952,11806208971938969419793),(953,8228090131172130439314),(956,3383583),(959,98967590600782),(960,3514655),(961,3547423),(963,2150183021712667094620374800023562),(964,37782289463144991374442527),(966,986376289995923603),(967,1013430877135978650),(969,8523395679932774604935),(971,15089914059146635075594),(972,3383599),(978,14757656497436332810258),(979,1085473625417687185),(980,9335119933581074186256),(982,3449143),(984,3547447),(985,3383611),(986,3416379),(990,13872496542762679066649),(991,711649014735487006),(997,3547457),(998,3187015),(999,2028448957264014187361744988487686),(1000,1139543212648243401),(1001,8276094665860160089353457924046865),(1002,14942313105852063088706),(1004,15052993570294320398402),(1005,1080944184179867760),(1006,1139541010738053167),(1007,1085496716772614289),(1008,986376289995956366),(1009,3383631),(1011,3481935),(1012,8191345281055948701898),(1015,2810177),(1017,29319845736440270485192726),(1018,3514711),(1020,9076798001593969664135),(1021,10551893412126692425745),(1023,3514715),(1026,702641815480746012),(1030,963869287847886934),(1031,1116972981198831736),(1033,1053922586415644778),(1038,3579064710499651502097),(1041,1058469622188785869),(1042,12618009843415447429145),(1043,72846193360510996046315680),(1044,139103993299117),(1045,8892199940522547437706),(1046,1292566082363998234),(1047,227056936566834),(1048,3416435),(1049,3449203),(1050,36573216146123571549315086),(1053,9076883581533171556518),(1054,11585118278274758623261),(1056,11806479192865622065184),(1057,136902151168176),(1058,1026919683100868776),(1061,11806208973589243494429),(1062,1085489020191482032),(1064,7932816107608877383704),(1065,9076843046387410452648),(1066,74357461139831894129655943),(1069,1139541008456212510),(1074,128654404575387),(1075,1179664),(1091,810742502202212376),(1097,963853886832238615),(1107,1139543212648259741),(1108,27808651527870649867649038),(1109,12987052816778924843040),(1118,12765561280206345592861),(1126,4464634531228745654297),(1127,1294366),(1141,68916963058801972490772634),(1142,9298280544712934490313),(1143,9335115473417189908661),(1144,869291496448450713),(1146,1067476271016509584),(1148,864771402066083904),(1150,80273610948686),(1152,14315123807345938333762),(1153,29319808829410534100279318),(1154,981864992377716826),(1156,1008886590141939808),(1161,206716307021912),(1165,1135006073687965820),(1166,12214460470),(1167,76171514199764864455123160),(1171,1753174),(1174,9335110972568891982024),(1175,12654858277971051143182),(1176,102816619602074),(1177,8265136760399987286172),(1178,11437508292489815449622),(1179,10551929453568162258958),(1180,871585959133831136440144814112),(1183,1825580289944514897476308764278790),(1189,106115020095641),(1191,131951059804241),(1220,264946977058585738679398146062),(1224,8633918499694027628716),(1239,15436791894),(1259,16510656726),(1260,1053922586415644719),(1264,41875712362898778154645040768324206609),(1268,2629919),(1271,1966314),(1272,113),(1273,869297544769151130),(1277,1445673074652561430),(1278,125359158403281),(1279,9150621011629736509529),(1280,2842945),(1281,9150666047626010296409),(1282,10551947470165694996502),(1283,1589806406348177440),(1284,1292568830941724704),(1285,3449209),(1287,36574286156377732283760672),(1288,8264979067335235330075),(1289,102816216883354),(1290,1026940026482163865),(1291,3088671),(1292,1544752266454679566),(1294,36574286124865180886564896),(1295,12986944725439260139551),(1296,2892063),(1297,3088695),(1299,36574286084320138245832736),(1300,1107986123713880115),(1301,136902151168160),(1302,16980484143),(1303,2072813),(1304,8855419025868775497821),(1305,86441553801713007995387935),(1306,8855139778499468304443),(1307,792347517355601883927392223264),(1308,76473745677192017913512105),(1311,1008911880251637793),(1312,102815948292143),(1313,11437526296992653131814),(1314,11806479192865622130736),(1315,10551974489564368805902),(1317,2629947),(1318,309514328670813196232205615135),(1319,1013416029701980302),(1320,1891529437762207758),(1321,8154325639884241059904),(1322,1139543212648366288),(1323,8412728727934975844506),(1324,75264524628591471362441389),(1325,19647258394216945615552526),(1327,1121521666105204940),(1328,15503966423),(1329,549711574027449036489616408715),(1330,9335137998015148269772),(1331,3514721),(1332,2892097),(1334,1085473625417785504),(1335,8892344075504450085024),(1338,75264709168105747360973009),(1340,1884207),(1341,3383643),(1342,29319845736440270149992480),(1343,2580767),(1344,37783211917454912755327005),(1345,1134987379708313724),(1347,1139536065151606984),(1348,119860996235419),(1349,1139531664957218976),(1350,29319845722916825407553568),(1351,4612231004015582208029),(1353,968375087236792473),(1354,2810167),(1355,16980418780),(1356,3449175),(1357,2810143),(1358,26599578080272879938953242),(1359,3383639),(1360,3088727),(1361,131951864963100),(1362,7896026205551691227270),(1364,1139536064883155144),(1365,1396148323769171990),(1367,4612122917624928198735),(1368,3416445),(1370,9150593972441799458873),(1371,9334921798841869369497),(1372,2072805),(1373,7121285487298574753916),(1374,16107421726),(1375,1107986124989735047),(1376,16107700288),(1377,8191196629828960985235),(1378,16510623959),(1379,230),(1380,12550815883),(1381,1414163272303042586),(1382,9335137994166656278737),(1383,3416411),(1384,2842967),(1385,1139543212647907409),(1386,1558296054712688666),(1387,16712015951),(1388,132504104575136),(1389,26599578080260235488075790),(1391,1085495067505270953),(1392,15436333086),(1393,15704768542),(1394,1134992872366907451),(1395,1139547610493149365),(1396,12885426223),(1397,1572928),(1398,19647110820264355939139598),(1400,80273610948654),(1401,126456722743360),(1402,15436611648),(1403,16712130787),(1405,74962293209726508034556072),(1406,102816619602090),(1407,136905708314808),(1408,9076640358562769608851),(1409,132505715417264),(1410,8296213655892576140887563882840074),(1411,1139547057717354650),(1412,15705309280),(1413,1135030266030686301),(1414,1693422187488935992),(1416,1116994424628682904),(1417,11806208971939372072977),(1418,3383667),(1419,3039553),(1420,76171219020309195453202601),(1421,8634076146023963771018),(1422,1711436585998450748),(1425,37783211921949166198521888),(1427,123617277192009961460531234),(1428,3039543),(1429,12550750259),(1430,8191075032089131925651),(1431,102816753819802),(1432,75264524628591469214933137),(1433,9150454355355659141272),(1434,2028404384168011861222355525255174),(1435,1884387),(1438,1396148323836420118),(1439,80273610948655),(1441,9076843046387410739414),(1442,3121467),(1443,1121521666105114777),(1444,1139509673315147823),(1445,129207784136843),(1446,74961665682618988334882871),(1447,8892393616199057277072),(1448,96718529974000387191210001),(1449,1139543212648317098),(1450,1666470966186491954),(1452,9187586561773535764633),(1453,8892398125847945208020),(1454,7084261359569871495198),(1455,864788446711185552),(1456,76472970805842434749710536),(1457,106114684543133),(1458,16979501149),(1459,1121530463808970968),(1460,134704537428114),(1461,132504104657065),(1462,1085497268072218825),(1464,138546586230862),(1465,9298140877039728304144),(1466,1080943079768596527),(1467,1026944424931451080),(1468,7084252354570109820987),(1469,1026942225639637192),(1470,74962293209726508034818248),(1471,1026944424662982860),(1472,1121521666642092236),(1474,1085497268072095913),(1475,13872496542762007986201),(1476,13872514559909296537625),(1477,9187586552975295127721),(1478,1085492869623087313),(1479,9298280544712330510548),(1480,8191075032089131884683),(1481,1013431976446238880),(1482,74961702850856956909060248),(1483,76170628670473784838586524),(1484,9187586568371612352713),(1485,12987052816778589241376),(1486,1013412731167121555),(1487,9187528014429429596364),(1490,10551929440923711389721),(1491,2842911),(1492,309504657042854804172140847118),(1493,8302034753246612430993),(1495,8634089657373206134988),(1496,16926990841650492131688462),(1498,36574286084320138514333728),(1499,120409074057375),(1500,1004402783132737590),(1501,1085497268139204777),(1502,1121528813870252208),(1503,29319698144468883111936022),(1504,106115221397657),(1505,27808651491856696322809878),(1506,1121530463204991160),(1507,1026944424662892697),(1510,134702725243050),(1511,1292586425275514912),(1512,1085495067505336465),(1513,10551803340134145040406),(1514,119861331779730),(1515,68916704768357243251392650),(1516,5756068777307792465944),(1517,12765709902292852490266),(1518,29319845736440270149648410),(1519,9076843046386672410790),(1520,1292583676697788442),(1521,1544765462205054998),(1522,139104932823221),(1523,16926990841650492131721238),(1524,26599578134303431016497166),(1525,29319698112917294823981078),(1526,12987052816778052313120),(1527,1121523315976634537),(1528,1026923531458674856),(1529,10588976081698453446681),(1530,1589839395724034140),(1532,9076798002144061571207),(1534,68917073752754121000296593),(1535,123708011643033),(1536,1008905284121591904),(1538,29319845686869884500393998),(1540,102816552485034),(1542,10551929453568162258970),(1543,3579060207452397232153),(1544,76171514222281212519129289),(1545,76473450479742294387597524),(1547,9076843046387410714824),(1548,36573843362462369216593952),(1549,596758433233301074223644999712),(1550,9076843046385531363497),(1552,2031736),(1553,9335169525961721282732),(1555,12765561280205473407007),(1556,1540281106246066198),(1557,37783396371375504784556064),(1558,11437373169657520209951),(1559,1062978719844090060),(1560,1697892797673570336),(1561,1013431976244936864),(1562,1112512817314529440),(1563,27506309415020548453507086),(1565,10551929440923711381518),(1566,1121528814205984976),(1567,999887088878010507),(1568,36574286084320138514137113),(1569,9335174032858675609781),(1570,1121530462130938039),(1571,684626314707345437),(1572,71637525804319498481320090),(1573,76473745596118427655340192),(1574,16926990841650492131713038),(1575,72846340947973834312122568),(1576,16712130800),(1577,227808473500905415388657041433),(1578,9187586561773535764649),(1580,134703127896224),(1581,138554908549300),(1582,27808651554922487624187926),(1583,36573400654127492019470361),(1584,1670886045396910106),(1585,12765709898993713274909),(1586,1085496716772638893),(1587,76171514222283411609288884),(1588,17833722122367609568706582),(1589,37783396384886302861139985),(1590,12550619187),(1591,3039579),(1592,16711925943),(1593,106115020071065),(1594,2271899778577775247328590166507564),(1595,12617969311018800898073),(1596,15503966391),(1598,12765561280206010277917),(1599,1062978719844114637),(1600,1121523865061097655),(1601,931024605758134528723592339478),(1602,139104395952333),(1603,139104396075228),(1604,116009685147786),(1605,106115154485424),(1606,12214255663),(1607,1490998),(1608,29319698112935438443741216),(1609,16980475997),(1610,37782510927659966457446429),(1612,29319845736440270485192730),(1613,16107618358),(1614,74660061754821750357098696),(1617,1139536064882999453),(1618,76473450484245344258597009),(1619,14020088505352482938909),(1621,309517654212968340240143351840),(1622,1058448728715903115),(1623,123615100291544634567647238),(1625,114859759342597481028821024),(1628,1026944424931295389),(1629,122105197422654854925770786),(1630,8191340772507713495199),(1631,15436529718),(1632,931039717478602298911661686856),(1633,120409073991837),(1634,55010736915383252377329718),(1635,819684821075894287),(1637,1589820702147141702),(1638,75264524660127665212891353),(1639,1585388571379564576),(1640,1058470171877130378),(1641,12550750355),(1643,10551947455322220896270),(1646,134702389682322),(1647,999901932352168090),(1648,1008921229120831632),(1649,609133602755144479699985621127),(1650,98416425255046),(1651,8043748777478558138458),(1652,1396148323836420134),(1653,11806208973588706598929),(1654,968376734960574611),(1656,15705358383),(1657,9335151502766045298844),(1658,13651113082135461191735),(1659,135255299653752),(1660,8191340774706736480402),(1661,9187586566722344992934),(1664,8191075032089131860107),(1665,129207784546474),(1666,12617969311018801094687),(1667,1008923974476701785),(1668,837756402579128347),(1669,12987070831177165439005),(1670,1085496717980573866),(1671,554660008826812758685718421535),(1672,26296202859679909463449614),(1673,864777994169081871),(1674,194071587733554),(1675,139104865837229),(1676,139104865845428),(1678,864790096045736000),(1679,9298244509318241452204),(1680,8191196629278802469006),(1681,36574286124867380446691360),(1682,999919527357014163),(1683,999886538719502471),(1685,102816753819818),(1686,1134992874514653275),(1688,702645111263445025),(1689,9150566928848098377817),(1690,8892375604000980631728),(1692,1139543212648366256),(1693,12986944725439192760337),(1694,120409073991839),(1695,67101987639147320027725958),(1696,1135026963334570077),(1698,1139544862251368620),(1699,435806883542358030672054009992),(1701,1053969871657287846),(1702,135255434240214),(1703,1121502421899878560),(1704,1139540463399346376),(1706,5111783788617578445619952887423143),(1707,139104060121269),(1708,8670969634721742692491),(1710,1008923428546740368),(1711,139104597450987),(1712,12987016787981905813536),(1713,1121528814205984944),(1714,10603585566),(1716,9187586540330844307622),(1717,136902151110825),(1718,9150422813659485626426),(1719,12765561280206345822237),(1720,1121523865061171383),(1721,9335137998015013798060),(1722,9298280541963685331113),(1723,1117015863091470423),(1725,131955691233424),(1726,1117015867252736089),(1727,963853889651286094),(1728,9076901567341157327014),(1729,564568668182813991053554876553),(1730,72846193360510994770821273),(1731,8892199937224012447774),(1732,8892344068353730928655),(1733,1134986279256858705),(1734,128654941454504),(1735,74357498204473872100819033),(1736,8892199938323725557814),(1738,68917073752784360993030304),(1739,65288783476248604570755208),(1740,9335156008563756302517),(1741,29319845686888028321480733),(1744,1008925627905581208),(1745,119860794843274),(1746,15772459226),(1747,16175112368),(1748,74357461139832446100340905),(1749,106115221414045),(1751,9187523484988258820246),(1752,14020088512499308519453),(1753,7018260950393856671193131991392285),(1754,1116991675178483832),(1755,8043492070650799120522),(1756,1067447680156934282),(1757,1121528811319910573),(1758,5111783788617615172450724770906281),(1759,102816283811987),(1760,1053945129424298162),(1761,1666395640378908759),(1762,37783396384898396348194841),(1763,124806650757288),(1764,8412557571359201657000),(1765,68915413320611904489603206),(1766,12617982822367774367769),(1767,68915893003520062491336849),(1768,609135415000036175628993880199),(1769,609135416291474911569611686038),(1770,9150580475388960710808),(1771,12618117932005862875158),(1772,102816753828010),(1773,9335169525961721323692),(1774,66800641754068787391594651),(1776,1121531561172869304),(1778,1139547057247625389),(1780,69823878640316744065187990),(1782,76171514222290559441502388),(1783,9298280536463375761577),(1784,1013416030842986649),(1785,1917158),(1786,981870484633411611),(1787,86446239585456102966550542),(1788,66498447125093785481150608),(1789,75264709154589450182246568),(1790,15704719384),(1792,711654509138894875),(1793,14630608986),(1794,6862891406993494630427),(1795,7896044219949998620695),(1796,963870386016215063),(1797,1008885483583037465),(1799,1035926881885814886),(1801,1916975),(1803,234),(1805,10551803352778528759833),(1806,106114684543121),(1807,8191075032088930541703),(1808,9187586561223779950761),(1809,15033172015),(1810,1835104),(1811,19647110815760756311769105),(1813,1080969476101775532),(1815,106114483224721),(1817,86441553675605619815735313),(1818,122408351372412926619615298),(1819,123315045737123898500644930),(1820,9076838516946373910663),(1821,123617129618052973334986786),(1823,7895909093815544946774),(1824,10551893420373096783898),(1826,999905232698990749),(1827,117570471175457090184601610),(1828,1121530463808970936),(1829,9187586568371209437337),(1830,7895909072372517560347),(1831,1085497267669303441),(1833,1085496717511073962),(1834,1013428677374115933),(1835,1418650926796947470),(1836,1121502422235340957),(1837,1697889498870243350),(1838,9335137998015349260457),(1840,12765583798204147130397),(1842,8412728729588269785233),(1843,19647258443769187041280026),(1844,123708011618457),(1845,14362001455),(1848,8892357585753643548848),(1850,136902151151776),(1851,616566985757479887894736347296),(1853,1139543212648169648),(1854,8892344075504718176401),(1855,7896026205551489368087),(1856,76472970819354883301900448),(1857,129206173704365),(1858,1085497268072161425),(1859,1085494517279621265),(1861,86441553765684210439553055),(1862,626470506330030859575287849178),(1863,65288746582760457151651976),(1866,16912449583),(1868,9298276025712023183453),(1870,1008928926708514903),(1879,1666395639909113906),(1880,1116958680366063631),(1881,79),(1882,10604380175),(1887,10469367836),(1889,1277980),(1890,130304678666394),(1891,129205166882955),(1892,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520818 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7542d580f50ef5 0x1dfc4d288b51a12 0x388c353895911ae 0x2f0439e83630216) (w 0xcc1f7830703e6 0xfc411e8097026a 0x14c1c4857f00aa 0x87207ac0211c2e)) (q (w 0x1de440386a702aa 0x25c0f98d6503aa 0x20b20aac5e1047a 0x22ec1e481d502de) (w 0x5544af88dd13a6 0xe2439e83650216 0xc7c11e809703e6 0x2d1c59b833482ab))) (q (q (w 0x8761c48e49188a 0x872155ce4d12b5 0x1cf457f8845068a 0x24e4155421d8712) (w 0x105e3c08a6703a6 0x25644c389990891 0x1e7417786a70496 0xc7c04b8d65082e)) (q (w 0x554138821d1c46 0x2f04183803301ea 0x25c1f782f103e6 0x15fc1c483f1047a) (w 0x1540108e1700a6 0x1540a981350bc2 0xacc0388e828067 0x179c549832707ee)))) (q (q (q (w 0x30c3538af080e3 0x30e31a83b71592 0x37244068ab90045 0x161c7414023864e) (w 0xd440618023039e 0x15cc1f883ef00e2 0x1cf40198b011782 0x8402983891c2e)) (q (w 0xce19883ee8047 0x8c1f7830d0365 0x8601080530712 0x1df43da87ad01b5) (w 0x7ec38840238ef6 0x1c634d87da80a7 0x36e1db8ac90345 0x1cd207ac30707dd))) (q (q (w 0x8644c04135823a 0x8044474155913e 0x86444241a3840e 0x3a2c442421d840e) (w 0xcc64488895111a 0xc1418583811b69 0xd4611b83f307e2 0x3c00680091209)) (q (w 0x2174182888687ef 0xd8a20bc2050402 0x373c1db8ac91b6e 0x1cf41f783f1048a) (w 0x8040fd88828877 0x221410688a48893 0x19fc5c244498892 0xfbc188824488bb))))) (q (q (q (q (w 0x24c61b44e587e2 0x15ee34e8c868ae7 0x2f3a1cfc9dd073d 0x39022bfc5d5094e) (w 0x36fc06142ab8556 0xfbc39e8dcf06c6 0x22442a089a28187 0xa4c36f877e8b0f)) (q (w 0x1a94353899d170a 0x13922d4c153145a 0x840a985a90702 0x8dc71746178bd2) (w 0xfde4dd83f68c6b 0x217231cc54112d5 0x161c254887f0a82 0x38ca32fc5f10be6))) (q (q (w 0x256432f89951442 0x23bc2c985c110de 0x266c6438293194a 0x54c51685a9133a) (w 0x8435286a71c26 0x105a30bc6170bd2 0xfc41f98381070e 0x17a4010861703e6)) (q (w 0x310a30bcaeb1aca 0xc1470e4667870a 0x19ce6f283f28cd3 0x4846bf857b1325) (w 0x384c0a988fb130e 0x15ee35286a70d42 0xfc41f781df0a11 0x15ea284c3870e7a)))) (q (q (q (w 0x17a401081c90bca 0x16a61c085a88af7 0x311c441821710bd 0x7cc2d483f08cef) (w 0x15ee30b8ae90af6 0x16a62c0863510c1 0x2dcc2cc86351235 0x15bc2fa85f10952)) (q (w 0x1a762cc89a48c2f 0xf743bc88070be2 0x1a9c3bf863512b2 0x221c31a885c8dc7) (w 0x228c2a089f88ddf 0xd442a088868de3 0xd461c583810c6a 0x1b8c37ac6a70b0d))) (q (q (w 0xe2c1c085e90042 0x234c28185ee8dc7 0x23ec71980568bdf 0xfec45a88d7134a) (w 0x17bc7008bdd0d4e 0x17c440887830662 0x15bc2f48b0b0042 0xcc631c888c80af)) (q (w 0x15c2f480210de9 0x21ca02bc38b0dc6 0x21c22f7c3f70c6a 0x17bc2f0880d0c6a) (w 0x18e635386148bdf 0x45431a809703a9 0x1a9c09088910efe 0x384a371c8110f06)))))) (q (q (q (q (q (w 0x18d44a7830718ca 0x17d425086a70efe 0x17a401086390dc6 0x34ca371c0570702) (w 0x1bd62f48d7d0bc2 0xf842f082ab11b1 0x38fc4da42ab8c2a 0xf862f48b0b0bc2)) (q (w 0x17c440887830555 0x34245d242ab87c2 0x1a9c09083e19122 0x1bd415588110f06) (w 0x2692155c5e90042 0x1a9c380c8b50b56 0x1b8c15585f10e13 0x17a401080570dea))) (q (q (w 0x16a445240578716 0x105c442820d042e 0x15c0f983f30557 0x15e2f480210702) (w 0x1e0c35383dd12b1 0x16646c544179022 0x105c371c5f50be2 0x105c2cc865e8e23)) (q (w 0x17a401087110de2 0x1e41a281908e23 0x35c439e8aff060e 0x14b40a98079988a) (w 0x1c4420b871b8dc6 0x48461d8890882f 0x1e0c04b86390d4e 0x75408a83d08c73)))) (q (q (q (w 0x8431c47118f06 0x21c231cc8110bd2 0x185425488730bc2 0x207c3528cc08e3b) (w 0x26644c384b11c6a 0x2124353886f1346 0x8437a81f30e22 0x1c744a786ab0bd2)) (q (w 0x362c15683f1046e 0x8437a865f0bea 0x8dc04b81f30bd2 0x17844e042ad87e2) (w 0x1a6c29680791362 0x52a398c71d0bea 0x145c20e8001006e 0x7543be876b0d4a))) (q (q (w 0x240408a87670f9a 0x22444c387d30962 0xccc353886f1332 0x362c18385a30322) (w 0x17d42f88471129e 0x1c443fb873d15fe 0x8407b85e90042 0x34ea000c50d0bd2)) (q (w 0x221443088d70a6e 0x25c15687310002 0x18e40d685e90042 0xfc40f98237082e) (w 0x54a000c05707de 0x8402b800109ca 0x253c2fa40018bd2 0x9941c38032806f))))) (q (q (q (q (w 0x21e2000c73d0002 0x24c40c8877f0952 0x1c7428685e70326 0x1e437a40338bd2) (w 0xc1c01985f50a5a 0x64c74e87308067 0xc5c01b89f30dea 0x17a401082450066)) (q (w 0x30c25389dc8067 0x17d42f88b0b0e02 0xc441f882370bd2 0x30c21d405787de) (w 0x15c29686f50dc2 0x17a40108033046e 0xce1f783f10002 0x15e32f85990de1))) (q (q (w 0x17a401086e30e36 0x266c6b089dc80f3 0x8dc1888d2d0876 0x84019856f00f2) (w 0xfbc1f880010bd2 0x1e66d380c08067 0xc1c4f0887906cd 0x64c1db835b00f2)) (q (w 0x1c7428689390bce 0xe2c1c085e9006e 0xe7a01bc5f50942 0x1dfc2bf80798622) (w 0x1bbc2d485ef07e6 0x17a401082370c6a 0xc1403c40c1815e 0xdc060870880f3)))) (q (q (q (w 0x17a401086f50be2 0xcc1c583810002 0x15e02b86e2806f 0x34b42cc86171349) (w 0x13406340c18be2 0xb4c16c84f119a6 0x369c36385591d8a 0x280c03c84a117a2)) (q (w 0x161c6968d610be6 0x15bc02b80c106a2 0x42f48021006e 0xce019838b0702) (w 0xde1f7831102a5 0x13649881690aa5 0x1340a983070179 0xde1f78037012e))) (q (q (w 0x1dfc2f085d51019 0x1361fb8581110e 0x2f452081690851 0x204401b83810f06) (w 0x15e04b80010066 0xdc1c086350179 0x15c00080331022 0x224408a861480af)) (q (w 0x35940e981d10142 0x840268a4102d2 0xdc1c087830bd2 0x13600080331022) (w 0x19d203cccd71d7d 0x384c0a982b30d06 0x22d40b8857708aa 0x359469680790142))))))) (q (q (q (q (q (q (w 0x1e0c02b804d017a 0xdc1c0880714f6 0x600080331022 0xfbc019c30d02a5) (w 0xaaa000c001070e 0xfc41f98381070e 0x17a4010800103e6 0xde35389948003)) (q (w 0x2212026cde91aa9 0x217202bc205042e 0x15e02b88610402 0xd14724850f135d) (w 0x77c18383630322 0x17942f183f11086 0x439e838b15fe 0x17a42f2802101ee))) (q (q (w 0x143c73540798002 0x179401080791afa 0x54c00085e30bd2 0xe7a03cc0010a12) (w 0x83445a40c18d32 0x7cc1f840c39122 0xadc70940c780f2 0x7cc1f98153060e)) (q (w 0x1e400080c70702 0x19dc0c383b8818f 0xe0405e8669059e 0x31c0f983f107e6) (w 0x1e400085e90042 0xe1c01983f48003 0x2bac03c81f30002 0x64c49840018af6)))) (q (q (q (w 0x74c5d387148067 0x70c283810680f3 0x31e44ce40bd837a 0x1592063c6a70d4a) (w 0x8dc35641078dd6 0xf6400080c68297 0x83613486de8387 0x8de6148a9b1409)) (q (w 0x2712155c30d1ae9 0x2652156c96d02fa 0x36a215bc95907ba 0x3702199c2650dfe) (w 0x9946de4351864e 0x246e54367870e 0x5f44ca439f801a 0x7540e880a10a06))) (q (q (w 0xc3432a8d1e87bb 0x31cc13b441784c6 0x9de102843310f2 0x2572214c2d7062d) (w 0x74c6fb88af02e2 0x10ee350889c8867 0x22e2194c1270651 0xbca253cbd3140a)) (q (w 0x14dc4d842f3917e 0xb646dc44b1913e 0x139637d8d6885b3 0x2142281c6f71c41) (w 0x9241454509825e 0xa2e1a782fa8493 0x39f217dc4070c11 0xa4c106450d8bbe))))) (q (q (q (q (w 0x15ee10f8b908a1f 0x36ba269c40b09a5 0x3ac6df457f870a 0x17be1328dee8b53) (w 0x2da304c6a70d61 0xa4c1b340b78612 0x18566d38afa86cf 0x31d230bc4071821)) (q (w 0x1bdc6fd46358c42 0x1ac61188bfc8c73 0x6d236fc2031c4d 0x7ec00c41b584c6) (w 0x1b8e1358a588033 0xee2377c26b1661 0xa4c0ac46f19bba 0x1bd66d3876082b3))) (q (q (w 0xd9a384c4071b09 0x111c30b43678df6 0x1c466d38e708c2f 0x240a377c3090ddd) (w 0x84c64a471583f6 0x56613381588e37 0x11a238ec4051ab9 0x2c6c26e84f90812)) (q (w 0xb4e16982c888d3 0x2aa439a8c851b31 0xb3c15d473184da 0x1d461c083f08e8b) (w 0x388a3a9c6a3132d 0x4545e941c38386 0x183c61985688ebb 0x21cc0fe88948ad3)))) (q (q (q (w 0x7f442f476191b6 0x1dd65ec88848ecf 0x1dde47281f51189 0x1d9e3ba81f50ecd) (w 0x1e163058557104d 0x34007825109c5 0x138e6e382518012 0x1e2e46081731379)) (q (w 0x1523cdc5b50c19 0x1d4c4e540c7818e 0x95619682548ea7 0xcb64ad853512bd) (w 0x2312001c0030f49 0x1e7644f88e50eba 0x329a331c6630c29 0x1a8c4d2479f9562))) (q (q (w 0x112e225804a8f43 0x123443a83f911b9 0x26c43ce896887f3 0x1dde3bb889e891b) (w 0x26f23cec1f51175 0x5bc1d647a38b32 0x70c02a47a58792 0x1f162d08db08387)) (q (w 0x21823d0c7a113d9 0x1d9c3ba88a50412 0xbcc0fa85808ecf 0xc163b38305110e) (w 0x23523bac32d12d5 0x21b210ec1a3043a 0x89456147d3842e 0x1f5e2cd87f2844b)))))) (q (q (q (q (q (w 0x163426385930aa1 0x1f4c44745518b22 0x79e0f388d48b23 0x202c3e58a0b0d69) (w 0x1acc60c46b59022 0x1ad635a85f50d6e 0x79c10982071149 0x25c410388d683cf)) (q (w 0x1f6e02280c48d6f 0x35ca1bdc37b0ee1 0x1a9402a4771841a 0x200e1a287348fcb) (w 0x58a406c77119e1 0x1d3a222c441088a 0x86442e481b8792 0x844436481f8436))) (q (q (w 0x25ea126c24d1162 0x27aa416c8df040e 0xeb2421c9a30d46 0x1f243dd83e51452) (w 0x215e0ff889090a3 0x298a42cc00719c5 0x1fa20d0c00b0342 0x1312240c4090902)) (q (w 0x18a436148718c2e 0x2c5c36748b38c4e 0xa2e1458e7e9197 0x1442164c3070591) (w 0x93c0f445118276 0x23be29d889083d3 0x1b2422982a10091 0x23fe16a80868093)))) (q (q (q (w 0x194432282971ae9 0x8bc30549038c72 0x5941a38108921b 0xb3449e490f82be) (w 0x80c0fc885e859b 0x246e0be8574922f 0x246a4a1c0951101 0x23724a4ca05174e)) (q (w 0x15e02b88971c16 0x25fa35bc6b7132d 0x21ba4adc9cd040e 0x262e4cb89710436) (w 0x22e24c6c21b10f5 0x23524c7c8db03f2 0x26d6458888f03ea 0xfa24e5c1ff1105))) (q (q (w 0x26344e649dd9402 0x225c10a8874931b 0xc346a74215903e 0x278670189be903f) (w 0x2df2426c4851099 0x1e4a4f2c4850916 0x2e2c6a747938bca 0x7e44e549e78736)) (q (w 0x27ce25e860e9397 0x280625e823f0c1d 0x25c446b820310dd 0x99c31388529407) (w 0x7e446e46258c4a 0x79e0f389771176 0x365a313c4031265 0x16444bb4933808a))))) (q (q (q (q (w 0x90c4f94591842a 0x15262a48a8693e7 0x2292506ca351301 0x26d44e588850416) (w 0x19e03389a4936b 0x22424e5c37d1129 0x1b2a50dc8b503ea 0x231c473895302e2)) (q (w 0x318c46b4a219142 0x62c12b4a25916a 0x62c47e4a29831e 0x8cc1d1418f831e) (w 0x28ee34c8980946b 0x28f6458898912fd 0x290625e822d0c1d 0x2926452820f10c1))) (q (q (w 0x235a164c30d0591 0x292252cc97115da 0x2dc44d14917922e 0x1f145a2883c9493) (w 0x32e42e486008f8b 0x35e06b83ac8b93 0x124e24d84931809 0x201c0e984970be5)) (q (w 0x15dc4008a7b0f06 0x1a2c6f644938926 0x29766b18e490ca2 0xe6c633865d18a9) (w 0x298e14982650cba 0x2342535c5df18e1 0x1462145ce090516 0x8ec56c4a719536)))) (q (q (q (w 0x259c4c488ae94e7 0x30ba4b3c95d12b2 0x28924c4c4b50d76 0x264c4d28995099e) (w 0x7445028e04944b 0x2a1604a81d494ef 0x150a42cc02910b1 0x16dc2e44a918b6a)) (q (w 0xe861a483a08b93 0x33aa549c9e90b09 0x183a1eac16f07aa 0x39c0e247118e22) (w 0xe146c08e4881cf 0x14005813c838b 0x139c06e87ce9537 0x13cc06887ce81bb))) (q (q (w 0x19541c680be89cf 0x1b9c5b340bf84fa 0x30f416b8bbc871b 0x14c62988b1289e7) (w 0x4340a680d103a1 0x328c25c87da81a3 0x6e40af410d8b9a 0x66465641b98c16)) (q (w 0x1f6e24386748f9f 0x18422f5c5eb1a09 0x7aa553c23f178e 0xe245ff4aad844e) (w 0x2b0e0fe888e9567 0x375c36c8aa1170d 0x2b7600089769593 0x2a641ac81370a31)))))))) (q (q (q (q (q (q (q (w 0x262209bc73d0f5a 0x358c36286c7166e 0x5bc03449898bb6 0x156c4734aef8642) (w 0x2bc62ed8e8c8ab7 0x2d0a2bccba70af1 0x119a57cc6510dee 0x5a42ba4afb88fe)) (q (w 0x31f2580c3b7159e 0x2e62587ccf518de 0xc844b44b178dee 0x634073858a9637) (w 0xaec03981a081cf 0x223c08c893c80e7 0xb2c16183ae831b 0xa5614a82cc8343))) (q (q (w 0x33d2165c5c71909 0x3a02166cdb318de 0x3a02520c22d1482 0x31843694b1f94de) (w 0x2e32590c31f02d2 0x1d32592cc3d0c56 0x181c0a0474d85fa 0x1062598c5b5150e)) (q (w 0x1cc15c44198dee 0x2fbc51c826e80e7 0x1b9c37742b98dee 0x148239dc68b0e76) (w 0xe3459245218df2 0x324c2f94a3996ce 0x249458987c914ce 0x128443789971316)))) (q (q (q (w 0x1a2c27986ef1472 0xae41c689710efe 0xa741b48b670dd2 0x2aa439a438d8dee) (w 0x129c53b895c8ddf 0x262e33f8d50894f 0x29de338847d185d 0x2492333c6fb0ccd)) (q (w 0xe361c6892594f2 0x190a520c5df1481 0x33221fcc17087e 0x90c1fa4127824e) (w 0x2c9617089708c87 0x190a59cc53b18ed 0x7fc5d246438616 0x2d0608a88909677))) (q (q (w 0x15d25a1c1f91169 0x8ec3a84b458b26 0xd94218871e96af 0x10fe137843e8863) (w 0x1e125b7c1b10771 0x17c25b9c7091972 0x28240e94b838b32 0x2e4632a86c89717)) (q (w 0x114a0dfc0fb037d 0x842b24b998062 0x1c641d0871e9743 0x2e8e1ca83ee8743) (w 0x825d3c2410041 0x3cc1974bad8bbe 0x28062ae8a0081e7 0x37625d9ce65150e))))) (q (q (q (q (w 0x2f343994bc9859e 0x2f3e6ab8d189797 0x2a1c2e186531a69 0x2dce11a8b7297a3) (w 0x1b0c178864d141d 0xddc6914a0f8d8e 0x392462d829c97b3 0x2fde3368dd897df)) (q (w 0x2192376c6ed0e65 0x355c6958b2f0cfe 0xedc43283b497f7 0x2cf43838cf490cb) (w 0x20043d881231a0a 0x133c3fe88331532 0x28de51b897497fb 0x14be29785330fb1))) (q (q (w 0xfcc1f8829f0361 0x2a1c30284528a67 0xcfc59a44538c0e 0x5341478013058a) (w 0x7540a783e901a2 0x27ec1f242c587ca 0x27ee6338c80867f 0x25d259ac4cf17e5)) (q (w 0xdcc4ab498f931e 0x263c51b4bf392d6 0x5f44b44a3792ba 0x68c4bb4c039382) (w 0xa7637b829c8347 0x1c4e362871307dd 0x3016131868b0c29 0x1452210c4210c8d)))) (q (q (q (w 0x282c54c870d0d9a 0x44c03486cb0efa 0x29fc3d246cb8a76 0x302e1908e1b180f) (w 0x2cf201ec28f0079 0xa3e08c8517152a 0x29941c64a958a76 0x305624e85169823)) (q (w 0x21a60cc2810c91 0xa8c52a4c1f80c6 0x2cbc2994c259cf6 0x61c1dc82211b56) (w 0x172c11a860c985f 0x2aee55d8bc09867 0x2f061f883410a65 0x5740b0844f16f5))) (q (q (w 0x155c2ae892c889f 0x24b627f8cf28abb 0x24da5bdc23d0195 0x27ea61cc12314e2) (w 0xa4c34b49fb8df6 0x68e0ff81a29877 0x87610e889711ba 0x2b1c32486510365)) (q (w 0x954018835f0df6 0x95623e87da8063 0x1bec1378cfb1be5 0x299414e47db86be) (w 0x19fc33a8b3708c6 0xc43ed82b516a6 0x1f6e1ad86fb15fe 0xac402a8d0d19e1)))))) (q (q (q (q (q (w 0x2fbc32e8b37108a 0x2bfc19387db13f6 0xc6018835b0df6 0x4f23edc4b1139d) (w 0x6ca09ec0210bc2 0x20b44e440318062 0x253c25589ce905b 0xe3c32e89fa8957)) (q (w 0x253c0268364929f 0xc9c37d8845071e 0x34c4495404d8062 0xad42d482609257) (w 0x33dc0c88afd06a2 0x6461c5873d0e0a 0x256215ac7f31381 0x264a382c9690d32))) (q (q (w 0x14d4685494f8bca 0xe442af8c8093f7 0x2c0c5c6856495fb 0x392414e8bbd0a02) (w 0x46428b4bef9b4e 0x2a7c28c4c458a6e 0x31565c0871e988f 0xee440181b70de1)) (q (w 0x301c5e946f1876a 0x301e08a894897a7 0x268c1c48c5f1121 0x264c3018a2b07ea) (w 0x235c4ac817d0bba 0x22d44d285a10bbe 0x31c0e185db132a 0xf843cf877a8713)))) (q (q (q (w 0x19e41f98ab303e6 0x26942d083890d8e 0x26544ac85df11ae 0x22d42ee89930bb6) (w 0xe2606381c314e6 0x30143458bd10e6d 0x70c4cd83890526 0xe245b5877e8713)) (q (w 0x17f464343899916 0x28941f0c1c30ea2 0x1a843bd899f159e 0x2d5c45a81f7067a) (w 0x154437877f012e 0xe241838311061a 0x176c2ee88d712b2 0x54406381c30bbe))) (q (q (w 0xc601883648713 0xd961c586fb09ca 0xd8c1b381910e7d 0xd946dd804d1ba2) (w 0x1bec1c58aff0526 0xd42026c1510712 0x143c5b5877f07c2 0x646063838902a2)) (q (w 0xe041b185a90ee5 0x266c39e877f1b92 0x371444843518712 0x2b645398ba7116a) (w 0x1cf4562899302a2 0x177c46b804d1346 0x6444d285db132a 0x20d20c8c0c70386))))) (q (q (q (q (w 0x154448886f012e 0xe1c1868df10c86 0x2654267819106a2 0x176c4c989a311ae) (w 0x1cf40e185df158a 0x1360268151018e 0x2cea063c85711ad 0x9a460441919412)) (q (w 0x101437386ee8387 0x1bec018836086a3 0x9ee13d838f0063 0x4f21b0c5a903e1) (w 0xb4a09ec5e30bb6 0x7dc43642d38c52 0xd8e48b88b111aa 0xe321b2c40909a5))) (q (q (w 0x5140d143678526 0xe061598d0c8347 0xca21c3c1f50eb9 0xc3c05f43298706) (w 0xe262ed879a817f 0xd421c5c5e31979 0x122c2404351881a 0xc1618289b4871b)) (q (w 0x30220e2c6fb0389 0x2ae46a843e18df6 0x5661cd8158881b 0xf721cdc7770919) (w 0x100c4f243dd8392 0x123637b8a5c8903 0x3652269c24b0f0d 0x7e41ea44e58bba)))) (q (q (q (w 0x16861348bfa87ab 0x3042314c3771529 0x1bdc48146438526 0x3761fd80dc8dcf) (w 0x10c2086c2310219 0x98c0ac44318df6 0x102e205848082b3 0x22240c2690919)) (q (w 0x24da246c3990726 0x333a377c93f00b2 0x14d46914751900e 0xd605480348ebb) (w 0x28723b9cb5d11a1 0x18c420e47778942 0x13dc5328bae8c63 0x176c54b8827096a))) (q (q (w 0x3acc02643898712 0x13de55c8bf0809b 0x1be0378da50019 0x1ba05ec0630179) (w 0x250c47447879a2e 0x1e7e34c887c8f37 0x225a42bc9cb1385 0x21123cec4490f3a)) (q (w 0xa6c36148459006 0x340c3408a770d8e 0x69403281c68537 0x8f402540658356) (w 0x2562025c16302c2 0x58e46b899502fa 0x239a035c06b0355 0x2fcc49d41a58ee6))))))) (q (q (q (q (q (q (w 0x26041b989f48ee7 0x1a644fa48e992a2 0x16161b985849207 0x245e472830110c1) (w 0x2b9445783d312d9 0x19603281c087a7 0xfe234ec69d1329 0x32aa49fc05718e6)) (q (w 0x8d430849438786 0x20663e68818933f 0x2d624e5c04701c1 0x27f462749e5968e) (w 0x83c43a4a0989fe 0x83e12688bb12ee 0x17c42fa84a51c6d 0x32cc1638746849b))) (q (q (w 0xf9c1f2828d0e5a 0x17c15f84d287cb 0x16ba269c3ad0756 0x282448f447788ee) (w 0x380430c45af8ca2 0x1f1619087c48c33 0x6941bb8bff1109 0x69647388d106d2)) (q (w 0x167a515c4cf1199 0x133c4544a5d966e 0x171c52e8df2952b 0x2a1a52ec6970b6a) (w 0x99c1cc8bc71396 0x171c2e185cb04ca 0x2a5e16b87369397 0x171c2e1826b173d)))) (q (q (q (w 0x2ace54b8a5d152e 0x22d44a084cf161d 0x6ca562c99512b2 0x2bbc46d4ae58526) (w 0x1bdc52e4aff928a 0xe8259dc71f161f 0x1cf46c14b0f961e 0x25425abc71f01c2)) (q (w 0x2b1434c89c119ea 0x1f0458a8a5d1472 0xbc45ab836907c6 0x172c2c9826b04d2) (w 0x2a5c2da85c70b86 0xf8e1d282d71566 0x1c7c1b48d6f15fd 0x29743e086f714f6))) (q (q (w 0xf8c0f9822907ce 0x16d42c982f10782 0x294a1f1cab3152e 0x17a41f1893d059a) (w 0x2c3c39986d70e46 0x98c54b82d71566 0x231434c8ac4859b 0x164c1668a5d1472)) (q (w 0x1b5c54b85b50b96 0xb361d282d70e66 0x220c1828c071149 0x9a445c84cf14d6) (w 0x16d42e5859304c6 0x2acc1668afd152e 0x28e44f8839a87c7 0x200452e878314d6))))) (q (q (q (q (w 0x172c2c984cf18fa 0x236a1cdcafd074a 0x1f043bc8a6b070e 0x22544ba820b1096) (w 0x32041b483e30736 0x2acc57282cd15fa 0xb3654b85b505ae 0x29ac4ba819111b5)) (q (w 0x25d41dc820b02d2 0xb3c178895d112a 0x13457e8a970b6a 0x6465598c8106d2) (w 0x5a40b883b911a5 0x3abc5958956870f 0x1ff43e5883307d2 0xc141c385751002))) (q (q (w 0xbc40c884cf14d6 0x164c167826304d2 0x2a5c39986d70b96 0xda40268afd05ae) (w 0x2c820c8cab31902 0x22e41dc83b5099e 0x164c1678191115e 0x1ccc36b85b50b96)) (q (w 0x22ba0c8c2d7152e 0x27742ba43058386 0x70a1c3c17103f2 0x19ec52e439b859e) (w 0x164c1c388d30bbe 0x255c1498704870f 0x133c1cd82f1070e 0xb3c54b85cb060a)))) (q (q (q (w 0xda459d43058322 0xc1654b8ab3060a 0x64418281c312b9 0x2a5c2da82cf059a) (w 0x107c52e42cd924e 0xb342ee8521150e 0x2a5c2da85c304d6 0x265434c89c0859b)) (q (w 0x8340c886e2860b 0x42c16f80a3095a 0x1cf42198df703aa 0x17f42fd85c30b96) (w 0x269c2ef88db0bf2 0x6462ed89bb0bba 0x59c07280fd01b5 0x29544f0438781c2))) (q (q (w 0x25741b4838708a2 0x25417883d507d2 0x25d44c786991382 0xe6e46d89951172) (w 0x1f041cd8bd114b9 0x1a644e081910ef2 0x17f42fd85c3012a 0x263c4ca88db0bf2)) (q (w 0x26ec54385df0b96 0x1a2c60f439b8bb6 0xf8e72780c90196 0xda41e0838712b9) (w 0xbc4290c3e907ce 0x6443bc87c107c6 0x17f42fd85c70b86 0x263c4ba88b90bf2)))))) (q (q (q (q (q (w 0x21cc02285df0b96 0x176c4dd8a870736 0x25d429088b88323 0xe445834521931e) (w 0x5a40b280a3095a 0x7540e9810b05be 0x28e4dd873d0866 0x1f0429082f91251)) (q (w 0x6444e080a30ef2 0x17e42fe85c30bba 0x172c4c7897511b6 0xe6c43980450bbe) (w 0x28e2ed89bb150e 0x265405180a11251 0x28e2ef85db11b6 0x6460b2834702bd))) (q (q (w 0x164c4528d6f11a5 0x22f44b942df94f6 0x172c2c985dd1162 0x50446242f98146) (w 0x176c45a8a870d32 0x1cf44eb85fb0b96 0x29ec45e439b8bba 0xe6c34f88c2895b)) (q (w 0x172c2c984ad116a 0xb5414f800e8737 0x3240b28191121e 0x744044810b018a) (w 0x12b60b881f919ae 0x22da290c39b0145 0xbe429089ad095a 0x17ec2e185cb0bba)))) (q (q (q (w 0x1de405185f90bfa 0xbe62ef88cf14f6 0x233a256c5a901b5 0x19d44f746e38bbe) (w 0x21c16c83e305a2 0x176c03180b915f6 0x17f42fd85c70b96 0x22bc5978b6e8173)) (q (w 0xa7c0b481711c02 0x164c35781d685a3 0x1c00580ac85b3 0x42c16c40ad921e) (w 0xb4404488b7015a 0x2b60fc83e88113 0x22405680d912e1 0x177405c80cb05e2))) (q (q (w 0x17f42fd85c30b96 0x1f0405185df0bf2 0xda420386e305f2 0x243c1c181428113) (w 0x23fc002800b001a 0x314064829f05aa 0x172c2ee85df0112 0x17f42fd85c70b86)) (q (w 0x1cca044c4070bf2 0x59c070834b145e 0x17f42e185cb0112 0x275c54340898bf2) (w 0x177439e80890173 0x9ac459831c8113 0xe1c2c740c584ce 0x2b41f383690782))))) (q (q (q (q (w 0x36666b87790f82 0x170c06c80950f3d 0xd8c17885f90bfa 0x176c2ef80a30b96) (w 0x54451d81510112 0x2540a08a3c81b3 0x164c2ed886d12e2 0x172c2ef83630bf6)) (q (w 0x357c4b342d5950e 0x59c07083870696 0x2b41f383690782 0x3ad466b87790f82) (w 0x164c2ed80d905aa 0x28c2fc85fd0b86 0xbc42e585df06c6 0x2b62fd8089018a))) (q (q (w 0x22bc6af84591185 0x3841c3834b0216 0xfa41b4816702ca 0x177429088b681b3) (w 0x36455140e18b96 0x22d445880e10f82 0x170c2c985db015a 0xd8c05185f90bfa)) (q (w 0x22417885cb0bbe 0xb7c3e08cea815b 0x36646a88a511a6 0xd041ad8bc90b01) (w 0x334a070c4ad053e 0x3840c8890f0362 0x218406c8387053e 0xbc406280ad11b2)))) (q (q (q (w 0x172c2ed85dd0bbe 0x17e42fe85fb0b86 0x55a044c0890146 0x22402a8a2d0bf6) (w 0x168415385588113 0x21e436386c90d16 0xd8c1f48b1316ea 0x22da056c05506d2)) (q (w 0x1f043bc8cd70736 0x15404b8aeb015a 0xd8c2fd85db0bba 0x3632056c5cb0bbe) (w 0x1f0442540c580de 0x235446982df01c3 0x3ad42194157914a 0x172c2ef85db0ef2))) (q (q (w 0x22d42258aa282cb 0x1f041f4884b05e2 0xa941b485cb02ca 0x1a64609896882cb) (w 0x22ba152c09512ce 0x38216cc1711c02 0x25ec54340e18736 0x172c45f8a8685bf)) (q (w 0x177c07088ce85f3 0x258c543431d85f2 0xd6c0fc831c86b7 0x177c46782df05f2) (w 0x28ea18ec5dd124e 0x5944b882d585aa 0x249c1b4836302ae 0x5962ef85cb0bba))))))))) (q (q (q (q (q (q (q (q (w 0x2564152c2a510d5 0x1041b1815702ca 0xc742038451008a 0x172c2c985db06d2) (w 0x22405185df0b86 0xa920b2c5dd124e 0x234c1ad8451008a 0x164c2ed896312b2)) (q (w 0x2242ef85c30b96 0xdec1bc874c854b 0x27d442583d50fb2 0xc7646289db1222) (w 0x295417883d51185 0x309c22b831d0d92 0x1a643e083fb0992 0x1de403c88a9159e))) (q (q (w 0x10ac3fd80950ef6 0x38042c98a9480f3 0x21a218ec5cb0bbe 0x1ffc085812310a2) (w 0x126c39e85771786 0x1e442f83c1063a 0x28c70085fb0b26 0x11422885cb0bbe)) (q (w 0xe6c3e040798112 0x21bc36482f119d6 0x172c03c88b502a2 0x11422880a30bf6) (w 0x112c48b40798112 0x1e443080d905e2 0x114402280410e3e 0x172c2ef873d008e)))) (q (q (q (w 0x249c04480a30bf2 0x2e415281650bba 0xb5203cc5dd0e7a 0x25c446a82df008a) (w 0x28c2ef807912f6 0x7e417c40798112 0xd8c02288cf05be 0x1cf44eb40b98b96)) (q (w 0x59654380d98bba 0x97e130825f0ab1 0x2b4169871f1a31 0x17e439e8cd316be) (w 0x97c02284510146 0x59420380470082 0x172c04480b900f2 0x2b2152c5df0bb6))) (q (q (w 0xe6c3e083e905e2 0x16a4493816106d2 0x177412f82a501fa 0x17e42fe85cb0bb6) (w 0x177c05c80790146 0x1040228047080e 0x113a07ec08902ca 0x3946e483410286)) (q (w 0x12ba06dc26901b6 0x17e439e871f041a 0x2c06d855908a2 0x170c2e385fd0082) (w 0x172c02385db0bba 0x2e403c8165080e 0x2b2072c5df0112 0x28c1c88d170796))))) (q (q (q (q (w 0x11c2ed8559008a 0x1e40b284070b96 0x70c04485df0172 0x36c2ac82b101ca) (w 0x176c2ee80fd0016 0x17f42e385c30b96 0x101c2ef80b900f2 0x2240b28041008e)) (q (w 0x238c6098abc808f 0x114420385c30d3e 0x59402385df11ae 0xb5446a40478112) (w 0x101c022804712e2 0x177c051808902ca 0x39a42ed8786808f 0x1cf44f285fd1396))) (q (q (w 0x243a03cc0470b8e 0x134007848d0286 0x1e603c8e168113 0xfc41ce86730111) (w 0x17742ef807908a2 0x39a42fc85c30b96 0x2a1c2fe80471396 0x37d416c895c808f)) (q (w 0x11e06c804680f3 0x9a41f982cd1665 0x279c5994089809a 0x13439e85810147) (w 0x234c58087f0815b 0x14ec26786191852 0xda41ca834111ce 0x221446880ad07e2)))) (q (q (q (w 0xa2c493859311b6 0x28444440ad809a 0x7440eb8b391436 0x20043fe87831532) (w 0xa2c49385930aea 0x11c04480ad009a 0x176c2e585fd0bf2 0x249c26785df0bba)) (q (w 0x1abc51040b98bba 0x13449385930172 0x9b41f882d1072a 0x17e40238089015a) (w 0x17f41f985dd0bb6 0x252205cc5df0b96 0x5a436540db83ea 0x7d457f895d076e))) (q (q (w 0x22e44a289c3112a 0xda41ca83410172 0x2b4026892707e2 0x17f42fc80470112) (w 0x177c2ee85db0b96 0x13405183f68173 0x3f660f80c881cb 0x11c05c804d0145)) (q (w 0x28e39e85fd0bf2 0xbcc27d84cf01b5 0x39405184f7110e 0xa2c04480ad0172) (w 0x177c39e804d124e 0x172c2c985db0bba 0x22602385f90bfa 0x249c16c86af094d)))))) (q (q (q (q (q (w 0x2244da85930bba 0x176c2e580470bbe 0x2b65f081d08147 0xbcc34f81cf1185) (w 0x2b40b48171116a 0x17740518927099e 0x177c04489b50b26 0x249a05cc5cb008e)) (q (w 0x50444f40db8bba 0x2a1c34f889d0d32 0x36c08a88991122 0x176c02385fb0172) (w 0x270205cc5df119e 0x2a1c4f086990282 0x17ec05c89951376 0x309470940b98bb6))) (q (q (w 0x2e42fd805502a6 0x2e41368af08173 0x5c435c40db8366 0x278457184cf015a) (w 0x2b64da89270516 0x1774056832710c9 0x177c04485930bb6 0x2e413485cb008e)) (q (w 0x55c46d40ad81b6 0x2514577895c81b7 0xda406d80a31172 0x1cf43338c430516) (w 0x2244da85f90bb6 0x2e42e580470bbe 0x2e62ee80ad124e 0x22544e186cb1289)))) (q (q (q (w 0x36c03c80a31172 0x26d42ed828b052a 0x172c02385df0112 0x2e42ee80ad124e) (w 0x129c4f48a3681cb 0x2244da85db0146 0x2b42e580470bbe 0x223c070888282af)) (q (w 0x55c08a8e07112a 0x177c04489b50bb6 0x2b449385cb008e 0x1ffc42840e18bba) (w 0x220c26785750782 0x4547038895111e 0x1e449389b50216 0x28c42b897480f3))) (q (q (w 0x177c39e80e100f2 0x11c2e585930bba 0x2e42ed80ad0112 0xdf406d407981ca) (w 0x26d444288d511ce 0x2b449380b900f2 0x177c2e580470112 0x2652023c5db0bba)) (q (w 0x3acc44840799d66 0x22d41e089708113 0x2b651787368147 0xc345c84047808e) (w 0x36e34c889e8173 0x37ca070ceb302c5 0x7e446240e58832 0x2dfc300415791ca))))) (q (q (q (q (w 0x10743e6876282c3 0x13ac19b803b01f2 0x37c3b5814d029e 0x14ec0ea88350efa) (w 0x5c3b5814e8077 0x31340ea803b0efa 0xee1bb853b0226 0xdf4456804d1161)) (q (w 0x1bfc71c40df86ee 0x31e063897082cb 0x1cd20b8c39102c9 0x240c4d141f98692) (w 0x145c24a8a1e84bf 0x1de4403877d1532 0x30a45688c7c854b 0x37c44142b1899e))) (q (q (w 0x69c49a851481bf 0x121c5de42cd953e 0xcd414d42d19ac6 0x295435989808537) (w 0x1c3c36c864d130a 0x12842a088490f7a 0xb6621b84e685ab 0x5341ab801b0132)) (q (w 0x1ec452381d1029e 0x11c416a87830ede 0x25bc4bc85f50be2 0x17a40d1854111ee) (w 0xbb41ab40998226 0x20443c187b1148e 0x223c08980550132 0x26614a893d1306)))) (q (q (q (w 0x68e094813311f1 0xb5673d8c250625 0x167a16fca0116ed 0x4b2179c67f18fe) (w 0x80c472412d8dfa 0x2b0a18ec98110fa 0xc9e4bd886d16e6 0x80c42e887916e5)) (q (w 0x246a101c32703fe 0x2952193c4cf17fa 0x26446a43359316 0x178c70f87e08133) (w 0x370c4d543378312 0xd6e311861d1372 0x270c4508dcd11cd 0xacc4f743799366))) (q (q (w 0xe1e5ea852a86f7 0x2eca1c8cd071881 0x2e24441439b808e 0x4bc55640df81be) (w 0x142410b8010873b 0x33ea1e5c1390276 0x183a1f1c39f1b8e 0x2b7c38f43f78a96)) (q (w 0xdf456443fb8cba 0x107629b8a7c880f 0x2c32215c2290d21 0x226c4f589ff06ee) (w 0x17940c14433929a 0x7c411081a88307 0x6a62f2813b03de 0x249a225c2210305))))))) (q (q (q (q (q (q (w 0x4640f884518bca 0x150417144578216 0x744047837485c7 0x176c010408f83aa) (w 0x116673a853286eb 0x2e12243c3470379 0x64c1db449b8cde 0x18c440c864e894f)) (q (w 0xd5c1718275085e 0x4641bb8039188a 0x20443d8876f0a6a 0x16644558807153e) (w 0x1c245bb87848073 0x39dc5bb42e38bb6 0x10be2ed85550b66 0x8641be85410a61))) (q (q (w 0x12be388860c895b 0xb52264c1bb02cd 0xddc1ab42d5841a 0x1e9453f833c89d7) (w 0x142624a8a9c867b 0x2482290c2a31839 0x2f40f6452b809a 0x14c637781d0817b)) (q (w 0x297206dc0db1121 0x17742e3816182c2 0x21c454884c48aeb 0x163e24286f90bba) (w 0x167e361866b0c89 0x16a629683a11aed 0x16ce2ca85971201 0xc8467482dd0755)))) (q (q (q (w 0x36e35680da85bb 0x21fa2fcccc710d1 0xdec0e145fd9d62 0x4720e1c04d0a1e) (w 0x2bdc026873317ee 0x9bc59b867b008e 0x140c2208ba086f7 0x141427b8d6b0a42)) (q (w 0x19ec023837b0dd2 0xdee0e18b3715ee 0x159422085210d2d 0x1414149871f0c0a) (w 0x13dc6b582a3053e 0x13460485330386 0xa4c62886e91572 0xa8c5e286968a07))) (q (q (w 0x140c27b8d6b053e 0x4722b2c2930386 0xfc4214824318a2 0x1594132834107de) (w 0x159614985030e66 0x38e28380e30209 0x912082c3950699 0xa8c18587210c0a)) (q (w 0x41427b8d6b053e 0xed422c81b701c6 0x2ae42818565076e 0x13fc39041b78386) (w 0x33cc6b5829f0546 0x1164082822f09ee 0xedc1da8bb701c6 0x24b2071cab9185e))))) (q (q (q (q (w 0x19bc11787210716 0x14cc6b5829f0546 0x13427b8c0901e6 0x35143998ab9185e) (w 0x8ac21440f38526 0x9941a083ef07e2 0xa4c39980e301e6 0x3ce2f18d3e81c7)) (q (w 0xaec0798c7f0ba5 0x33741d980070016 0x109412940f38a0a 0x76c0ec86270cf6) (w 0x2edc3e7819503ba 0x8ac07983b710ca 0x35ac14b82a1045e 0x1cbc27b8c090a66))) (q (q (w 0x6dc61780e30dd2 0x70c55c804d06f6 0x3ce37b864481c7 0x1cdc432866d1876) (w 0xa5c151804d1812 0x38c5f284f71ad6 0x3cc34b41058386 0x337400582bb0cda)) (q (w 0x35ac1518297020a 0x1cdc5f284f71812 0x13414980e30e6a 0x11d41f740e38386) (w 0x3ce0268c091bb2 0x1341f984751665 0x227c08c8950820b 0x766352894c836f)))) (q (q (q (w 0xd06049803b15b5 0x219461183451a89 0xdee0268940869b 0x10960ce8d2519f1) (w 0xdee1bd804d1239 0x1fd428b84111a95 0x219418f83550f5e 0x303442d44299cba)) (q (w 0xd5418f83b702d2 0x145c3fb87830f62 0x2f3c33686470822 0xa9c2148ddb1bb2) (w 0xc2c1f783690532 0x1bc2185c04d00aa 0x72c2e945038cde 0x1ccc376847f068a))) (q (q (w 0xfba0e5c5030e6e 0x13dc0d983110b42 0x8ac6be828b0616 0x38c0e189270486) (w 0x7cc1bd8ac7009a 0x28ac5b287f28487 0x156c46e88db0617 0x1ea43994503910a)) (q (w 0x30dc35086d70126 0xd0443945659456 0x15cc4e143418aca 0x28621a0c34110fe) (w 0x225442e8c290126 0x24c35383408127 0x1540d683fd0a06 0x18b40e18927048a)))))) (q (q (q (q (q (w 0x90c0f9837b158e 0x24e0718d7d0d56 0x916463830b1171 0x1b5c16687510e69) (w 0x164c64389be8617 0xddc1858d230d42 0x1f5c49487d71386 0x91655c8c2f048a)) (q (w 0x91444187d71129 0x321a122cab9185e 0xedc4328169168a 0x1ec45678355063e) (w 0x26dc3fb87f1099e 0x249c1228b4d0c96 0x35f40f9837b0386 0x1cca122c09301c6))) (q (q (w 0x10941a280730cde 0x9145db8d3d0bc6 0x10a2049c1c30126 0x19541f783690532) (w 0x249c04984f7061a 0x35f4563837b0386 0x397421d409381c6 0x326444a4245861a)) (q (w 0xd141db8bb702d2 0x37f46438d5f0b26 0x225c444824509ee 0x35f4049828b0232) (w 0x13407181c3124e 0x24e0f9837b158e 0x91655c8b31190d 0x6941aa430b8126)))) (q (q (q (w 0x6963c187b1126e 0x133c44a853b1385 0x1221a0c5170a32 0x181c5438453004e) (w 0x1fdc1a084111a96 0x1ccc35e8097034a 0x21141a28dd50b6a 0x249c13285a107de)) (q (w 0xdec12181f31572 0x134117828b00aa 0xc7c0718093158e 0x26440e1830b10ca) (w 0x70c026830b10ca 0x192a013c05502a6 0xad2024c8970232 0x24e4e781b71462))) (q (q (w 0x13459985a10365 0x9e01383f101c6 0x38e33f81cb0ce1 0xc5c39f86411c26) (w 0x2aec14b84f70506 0xfbc02680550e46 0x2e9c113823d0482 0x9c0e18ab707e2)) (q (w 0x13c42108730834b 0x1114504804a8397 0x1af432381cb154a 0xecc40183431796) (w 0x13dc38180e310ca 0x2ae40268293061a 0x9041f787231576 0x2e9c39f81a5044e))))) (q (q (q (q (w 0x9c0e18ab707e2 0x1c0c213864681c7 0x1bcc67941cb8e7e 0x1a3c5a5825d033e) (w 0x31440e58403080a 0xc5c15184750e7e 0x16243978720833f 0x1d1426e8b470cde)) (q (w 0x2ae41f08351071a 0xc5c1518475174e 0x2adc1f783f1047a 0x1cd20e5c1c3004e) (w 0x10845548b6116d2 0x1cfc55c804d0e06 0x70c55b83f1174e 0xa8c3378007004e))) (q (q (w 0x1c27881cb062e 0x89c0d2819f000a 0x2aec1f78241047a 0x1cfc071804d0e46) (w 0x70c55b83f1174e 0x11d40268c09004e 0xfc411e83ef01c6 0xd3401381c3156e)) (q (w 0x1400384f10396 0x1c8c55d804d033e 0x89c11e824107de 0xfc45d3873f034a) (w 0x38c01381c3156e 0x11fc313840e81c7 0x3bc43286710b06 0x38c39b87330a0a)))) (q (q (q (w 0x1c8c55d8ab9009a 0x70c55b83f10482 0x17cc71140e3804e 0x25c2a984a11022) (w 0x34642c9847514aa 0x7cc1f780550e6e 0xfc4113823d0482 0x3be01381c3156e)) (q (w 0x3bc33f866d01e5 0x9bc57b8b370c6e 0x2e9c11e873f01c6 0x9c0e18ab707e2) (w 0x13fc02540e382d2 0x142e986270286 0x357c344874500e6 0xd1419583430e66))) (q (q (w 0x6cc18682c9108a 0x2e9c07183b9076e 0xfbc1f88241044e 0x70c0138abb156e) (w 0x9e391804d1572 0x11c58f85490471 0x11c1c48b1e8097 0xa405340738b6a)) (q (w 0x13413786e681c7 0x3ce31582a881df 0x1b1a0cfc1130111 0x17741fb41a5881a) (w 0x72e34189888387 0x90e18884c1095d 0xf3a12ec123124d 0x5fe091817d02fe)))))))) (q (q (q (q (q (q (q (w 0x1922141c30d1be1 0xaa637b86570882 0xad6293873d0a45 0xb2637c8a5f1885) (w 0x24da185cb4312e1 0x201c3c18a9f182a 0x256218bc1231022 0x1a9c4d289950f12)) (q (w 0x9de13b85808657 0xd061cb86eb1c95 0x10142ee826f01c9 0x72c03740e59af6) (w 0x1cf41a085db01ca 0x1be2ff8d7b04b6 0x176c59b8a771be5 0x142138c1881cb))) (q (q (w 0x10641378e8308ce 0x1afc2ed831301ca 0x2d642ee873d0d82 0x96c03786c115fa) (w 0x1cf420284091af6 0x1b845c6406f8bfe 0x2b5c0a840e58bfe 0x11c2ff8b8f01ca)) (q (w 0x6ca037c06f0e7a 0x1be03780e58982 0x72e2ee873d09c5 0x1b0412dc9891be5) (w 0xd0638c8b6714ea 0x235c1a1c6df10dd 0x9ba1a6caeb0d4e 0xd4620c8d630d06)))) (q (q (q (w 0x249c1a68b4111ad 0x177c2ee80550d4e 0x27ba037c36900de 0x95618384c504aa) (w 0x25044ac8c0b1169 0xd3646b89a51122 0x1b8422c825507e5 0x1cf430180470c2e)) (q (w 0x279c062806f0bfe 0x17fc2ed873d00de 0x6ca037c0e50c06 0x1cf403783490682) (w 0xa7412d406f8bfe 0x17fc38f86c10d76 0x1c7a12ac06f0e7a 0x1cf42ff806f15ae))) (q (q (w 0x152037c25502a2 0x23944c0831d0656 0x71c2448df884ab 0x1a6412a425b868e) (w 0x177c02385db02a2 0x36606c8b8c84ab 0x2540bf425584aa 0x25a443e89510c26)) (q (w 0x27bc34c8a771382 0x1342ee89270bb6 0x95406c869302a2 0x36455e80470c06) (w 0x2a4c0e840d98bbe 0x9565018b2512e2 0x29cc1a0c1031bf1 0x28ac45a83899122))))) (q (q (q (q (w 0x95452484cf151e 0x3acc4d189410246 0x17ec2ef804702fa 0x1774493806f0c06) (w 0x1b8c06c8d7b0812 0x4da06cc5db00f2 0x133c190817f0c26 0x48c04a81d70efa)) (q (w 0x269444089c5055a 0x176c06c87a112aa 0x1b8c2ee8927008e 0x25c43c4805481b3) (w 0x26542ef804d1406 0x18fc06c85db1d66 0x3660238ec90dc6 0x375c512838912e1))) (q (q (w 0x2b3c54c87c116a2 0x24dc3bd877d0ef2 0x268c43386030bf6 0x12d42ed899500de) (w 0x2504091899b171a 0x362446b85dd124e 0x3acc0a8804700aa 0xd0445a41378bbe)) (q (w 0x7f40fb8ad91122 0x12d45c681371406 0x3acc4cd88d702a2 0x180c2fd85df10ce) (w 0x180c2fd8340826f 0x266c0a88b8d096a 0x7de08a840682ff 0x22d452484cf1501)))) (q (q (q (w 0x11c4d285df11ae 0x17744c985db132a 0x138428541fd92e2 0x40c13481c10316) (w 0x7dc44881fd02fe 0x264c4d18971171a 0x235c4d2899502a2 0x11c2ed85df1336)) (q (w 0x180c2ff85fb0bba 0x4dc02680d900de 0x1a9c295406f9d66 0x1be072806e81b3) (w 0xa34190836b09a5 0x127424b8bbe81cb 0x45429b82a503aa 0x7c45d68890826f))) (q (q (w 0x22420bfc10b08ae 0x62e5d6894f0232 0x7f6524869d1a45 0x7f412ac6d71abd) (w 0xab63808d22854b 0xb7c73243419492 0xe2610c87d285bf 0x2c621cbc5e50a51)) (q (w 0x1a7c47e43b384c6 0x27bc3288df2879f 0x22aa1fbc66507c3 0xff62cd85351996) (w 0x222202c241033d 0x2cd45d244078432 0x2c7423b87288843 0x1bc73244258db2)))))) (q (q (q (q (q (w 0x13243084427954e 0x12fc03b4429978e 0x154353836680ef 0x196c36189fd0877) (w 0x1cdc345826b1552 0x2baa220c20d0d16 0x2b3462544458436 0x37ca229c1f30aaa)) (q (w 0x83c18481e51ac6 0x1a2c106829304d6 0x1cec32d8076841f 0xa1c4c640778d16) (w 0x10ea22bc0771052 0x10ee22b85cf168e 0x83c13582190112 0x8341498aeb041a))) (q (q (w 0x25dc21d821488af 0x9ac107807708ae 0x114a03bc20d0526 0x9ac1068077008e) (w 0x83e131863880ef 0xd3c414826f1be6 0x2cdc1798df2842b 0x85422084f30877)) (q (w 0xa040028da288a7 0x328c137883b1d06 0x10ec6b186f7041e 0x9ac131834f08a6) (w 0x83410a868b0882 0x90431381a4842b 0x9a439b80f50746 0xc1c149868b04c6)))) (q (q (q (w 0x14c46940f595b2 0x22bc4ae895f065a 0xd3c07a4053924e 0x37ca07ac2150882) (w 0x2cdc3f289650d0e 0x27ac1fb86c4834b 0xdbc1b982f109d2 0x1f0442583e706d6)) (q (w 0x2b2c3db87b31066 0x25f448589d50782 0x1c8c3f2878b1182 0x85403b868b057a) (w 0x694190844101ea 0x1cdc25d862680ef 0x194461e826f066a 0x834345826b041e))) (q (q (w 0xd3c03b8441042a 0x3d6618870a80ef 0x69659289a312e2 0xd4a07ac37301e9) (w 0x28fa107c35504f2 0x5046f94215927e 0x2b8c34f895a84c7 0x98a135c67f0d6e)) (q (w 0x328c2e684b90b82 0x3292131ca3f105a 0x98e51f826304d6 0x204065426b905a) (w 0xe6400740818612 0x2ae4065c44f0726 0x21407d81bd01d2 0xa4c10686ad00ae))))) (q (q (q (q (w 0x2c0f985cf04d6 0x237c0fd88be84d7 0x1145bd42799392 0xa0618884b9081e) (w 0x22dc0138327115d 0xaf614988c70252 0x22e415e80ff0195 0x164c04382810b72)) (q (w 0x121436342bd8016 0x14a196c3110d12 0x4a44938027064e 0x16e44db89d10196) (w 0xaf414081fb01fe 0x21c13c85930f3a 0x2c0f983f9065a 0x1346478293041a))) (q (q (w 0xac215ec26b03ce 0x249c01380530a6a 0x32c46d810b0252 0x112414080ff0b72) (w 0xaf42ad88dd114a 0x83413c832d010e 0xfe40268293191e 0x7cc005826b03ce)) (q (w 0xfc0b340538b26 0xe6400640cb891a 0x3fe1f6800d8726 0x13fc28380cb0f7e) (w 0xa0402280fc8197 0x112406584b9081e 0xc4413c805311ba 0x8340f983f9065a)))) (q (q (q (w 0x2012065c1e70526 0x351a07ec90903f6 0xfc14082850052 0x1e7407f808701fa) (w 0xc44196820d0196 0x79c1fc82790526 0x276201fc05303e6 0x7941f68055091a)) (q (w 0x81400840878622 0x29b400440119212 0x6f40808011091a 0x7cc0d58087010a) (w 0x2aec2e785c100a6 0xa4c1068723007e 0x4400683f08023 0x36149820d03e6))) (q (q (w 0x460f986ad00ad 0x2bcc35b400d801a 0x2161038a3f1d0e 0x355a043c7d11c25) (w 0x40404381670fba 0x21418780551a3a 0x8740228081040e 0x2160f9803f147e)) (q (w 0x1f40af81331211 0x10c03540878376 0x4040c881bd0266 0x343c086830f1802) (w 0x11404085c1010e 0x12e404281f3043a 0x173c029840f147e 0x10e006803f0b9a))))))) (q (q (q (w 0x355c0a186bd1731 0x300474781911b2e 0x1140408053061e 0x2422035c1f3007e) (w 0x6ec03e815f0052 0x10c0358d0f0192 0x21410e804503e6 0x14c2078a3f0972)) (q (w 0x3401f85cd0b9e 0xa43e88b088053 0x28fc20784b9010a 0xfc2e785cd001a) (w 0xa6131803e801b 0x1efa021cc731b0d 0x10c07f83ed091a 0xa41498011041a))) (q (q (w 0xfc02981f3001a 0x4655e800d9572 0x7242e5800d08e5 0x22bc19388c68053) (w 0xac444a403f9172 0x14b401f81f5111a 0x7cc25e89f31896 0x323c0cf80470ece)) (w 0x9c493879d009a 0x164c54381c9136a 0xfe0e4879d0b6a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1004403328727646255),(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,9335137991967364071457),(7,1026919682631073939),(8,9335061429120202448926),(12,2535548817783202240660741470543901),(16,15034212505),(17,86742604520875811462660118),(19,139102583791803),(20,9335047883132787499039),(23,1103504516803125429),(24,1121499123901980838),(25,986391135013740701),(26,59847953101607829880504455),(27,14630469679),(28,11419330889195640156312102913899290736802249515025),(29,1349333934173743100870158449731975586219433998),(30,9740205157030922625030),(31,626466576804545189633901994015),(35,16980386015),(36,6937138747480824195413878281789495),(37,9335137994166656229536),(38,1581239),(42,46),(43,1008893188151312417),(50,544759510605645776477924524178),(51,1134992873239355453),(52,26296202859679909463449626),(55,15101321425),(56,1080944184179867695),(57,9335137994166656262304),(59,139104395567159),(60,1785946),(68,1245208),(70,37783211944482009621430304),(71,7890565457472423925014783756255249),(72,4464548965583463874585),(73,39881383673095563170576201195463565344),(75,86871082655759),(76,614089290961820442122248790080),(81,864776895597092923),(84,10604380303),(85,963870386419859607),(86,2072796),(88,626472924513770034453660074207),(91,8892389092256384262289),(92,1085494517749522601),(93,5050916748228279694518374927654944),(94,4503140638787713127365674190127243),(95,8892371075658583056529),(96,1080962878159519823),(97,702645111263707169),(98,119858848432296),(99,864778000074915873),(102,571997215149653851487989866646),(103,1040455773703315625),(104,708186330525489717430808944659),(107,37783396389387154447810586),(108,12281569344),(109,869282699214463000),(110,2028471242300489109506482273075206),(111,113644783112542010760421404),(112,119859250970651),(113,83022792745098),(114,52174349017583590204059190791487496238),(115,8191345281052122964108),(119,9298280541963685781697),(121,134702188298408),(122,36574286156377732552253472),(123,963853889651286063),(130,9150666030584117264528),(131,616568194535689516738900566168),(136,1134992876125462556),(142,616568497505045712391198146712),(144,122601586933790),(147,571997215149653851487989866643),(150,1112507318345924655),(154,626472924587570515498925228184),(155,29319661214943689786515481),(158,1004423123561496710),(159,122601586679838),(160,9335137998014477107401),(163,1121528812326428817),(165,132504104444049),(168,1966158),(169,1966127),(170,8855301930079440609313),(171,8855148809891133005857),(172,1121528813333258409),(173,131951596265496),(176,5132014198392055453771005540532425),(177,981886983951990811),(178,1040432681274515591),(181,9076626847211648532614),(184,1121523313090437255),(187,122407096840658888262115334),(191,5866758247852812984343),(192,14966013982),(193,968361891486474387),(197,1004390133312970775),(198,7084369463005371957271),(199,842259452384034894),(207,83566574952471),(208,1414190210337841178),(209,7932964726946336424000),(210,614076294640027436117242904608),(211,3383607),(212,65894390138245978464043143),(215,71032804622058760063746207),(216,1026919682966642856),(217,240),(218,76171514199760463455395985),(219,8855256894083166822423),(220,4564091871487704361947860422541448),(223,66496823744058005826723980),(225,1121520016703488160),(226,9187564043223428407462),(229,69823878811474970180681896),(231,129205167038618),(236,126456051449903),(242,1139543212648333488),(244,7505368117057443985594019069214804),(251,37783396384898398629912601),(252,139102986379445),(254,5111781304270628213411732624179232),(257,596755109204125761569277878303),(263,767611684168065468537604784168),(266,1008905832937685025),(270,1008911880251703329),(274,8191196629278802469009),(283,27506309415035391927640086),(284,8892357587952868188320),(289,8892344075502906245265),(290,1139543212648308897),(291,1004402778501988382),(292,1819518574713471015),(294,8276094665860160089353458796740640),(295,194620672491619),(296,609136323207223068872374845608),(297,94018043199622),(298,139104396075125),(299,124804368777350),(301,544756790485752738703819907216),(302,117651435413527),(303,16644964472),(304,99515601338502),(311,1917155),(313,11437526291494759424041),(315,3914950763908924189811467533164577),(317,1121499123834757255),(321,1085491218207809689),(323,107),(325,963870386419859479),(327,26599578080275080573018137),(329,139104932995265),(330,1116998272919207993),(333,8892389114799929794740),(334,1121528813870317752),(338,337600155745850011635932831540793252970528),(340,1121523315372531878),(341,9298280541963685470377),(342,5111553493986764110345656603181088),(343,10994736874783114616842),(344,27808651554922486080708630),(346,972895731106496662),(347,708167595791306957863470358560),(348,9335174030110903435433),(349,128654404575370),(354,239478555724302879372056982676053456799775627191435274),(356,76473745596112928889045173),(357,139104395993293),(358,124825907809688310046449686),(360,1121528813870227632),(361,130304208887976),(362,76473708761182572010537104),(364,136128400686889749762659555718424179056646),(365,9150404801458388541468),(366,777520038636113978410867761199),(367,8412728729588202676369),(368,1116992768381034553),(369,8892357587952800628889),(377,9335137998015014084826),(380,1139534415615557660),(381,9298244509318174744777),(385,2271877479334687806636249575604240),(386,16107913306),(389,864776895596863519),(395,106690950599804599530684447),(396,131954281685136),(397,14832787611),(398,8855301933380123099169),(402,14967037982),(404,1107986125795041427),(405,76170370253843043344187423),(407,100067639189650),(408,9150422813660022513722),(409,1040433780853498025),(410,9335137998015416795336),(411,986376289995956359),(413,215421213946507966182341214239),(414,37781108803955435071840270),(415,19647258430245742634549270),(416,5111781285532278009384980416233504),(417,43524207490966914238504982),(422,76169189644259062029942862),(424,75264524642103369219309741),(429,203424282624101),(430,9187564043226113040535),(432,8191196629278869577870),(433,864778000343892001),(434,1085496718383653069),(435,1139547611097399374),(442,14967070873),(444,846825948315760488369074667608),(445,1581110),(447,16577749207),(448,1085496717980688557),(451,609133602755153522636857983122),(452,864770299802165273),(453,986403780672577695),(454,1067475172176085197),(456,4543789635498434097596882393235481),(459,9076770979995400265878),(461,1139536065151049873),(462,8191322748760469225625),(463,1026919682631073959),(464,616568497062287809880083726488),(473,9298244509315087335593),(485,64985629549024475609833505),(487,80273610948715),(488,10200932376),(489,1135009371148263485),(490,19647221500728248306376718),(491,9187586561773468655769),(494,86446239720557494717898774),(495,594245071879327059109264850984),(496,16712024297),(497,616568497394396776992341328040),(498,64475265903537215234865257122017591328),(508,1008893188419747873),(509,9187586566721338212521),(510,36573585121568231732281373),(511,144296673199045706213600313230392679481376),(512,14794739153262386675778),(514,8301904116411758010391),(515,83569393803297),(517,1117025214175879373),(518,139104060317896),(521,15503941847),(523,9298244509318174482601),(524,9187564043226314358984),(526,240188176272914189469111025689),(528,36573363742594709521121305),(530,517249969361679782842093185660525251887132),(531,8412728728487684415633),(532,37887561937075642352244911182900732040),(533,8302034732902559989913),(535,9187564041576979849376),(536,75264192524140601371189414),(537,931005871429933254021657632870),(543,9076852054136756814033),(545,9076847545038497456278),(546,105559626096657),(549,968380033428332691),(552,14966579286),(558,9335137998015349399721),(564,70730351788230510235500682),(565,139104396075101),(567,269902967976462551764787347462),(569,16107962464),(573,11806461178467179749408),(576,9187564043223495475373),(579,6826110546776555733132),(582,8412584594056007590023),(585,29319845736435318991872026),(589,72846451641939178571522217),(595,120409074057373),(597,131956428898385),(598,36573585072016539659739153),(600,8855401009271242760281),(601,12987016787981905428497),(603,1026944424327389329),(604,1085492868750647441),(609,67707852749232456374354064),(618,916177786918906049288787607570),(620,9076798001594171072659),(626,8412728725739174199456),(627,16617236399593237087901235419493253126),(629,11437526291493953937430),(633,1121528813870252205),(635,1139513522142937256),(637,837768498281513018),(644,217903744039531901117022855194),(646,1085491220019667089),(647,139104395731117),(648,8191322730618527293575),(649,1540281106246066246),(654,1121521114201645228),(655,596758430023418982762189094944),(656,1108012515215155369),(661,12281446446),(663,123314123386405015691821122),(664,26125345419253054536899987026500122338348176130054),(665,1026926829993549984),(673,9076798003243573190857),(676,9335079445721964552407),(680,4503237210804313755287719671758870),(682,75264524628598619127906464),(684,564566551271195428713596698780),(686,9335110972568892022937),(691,1117015867454570648),(692,614086269754220192650973413528),(693,10551893420373096783894),(696,61479147827040502342054075154961858594),(698,76472970819354333680427209),(700,1292583126337929242),(701,999886538987937931),(703,1121523862846480534),(706,96718677800160054364004384),(707,1116976276981882958),(711,75264487721597473333584016),(712,1008911879848984609),(718,1026942225773822109),(719,609139345780053553422737694886),(722,123314123386407213708361757),(724,4990047234383469608629616620806231),(727,76171514199764864455123144),(729,117269494288334069109948482),(733,10551974491763392094230),(734,139104395944141),(740,69823878811474423176683677),(744,5111721883152100106344667381137553),(746,86441406191725022686732313),(747,1085496718383227025),(757,56830298138663674387236916285111795743),(758,8523395679932774531207),(759,1135044010798751913),(763,2535600817008393658009086796701713),(764,819734300642762767),(766,1116971880478400527),(768,8523395681032353800393),(772,1139547607003177007),(778,9150670557827942449320),(779,1135044011805515977),(781,129757607059595),(786,135255434240182),(788,4464503917492159569945),(791,16913350780),(794,277331515939597768003812868140),(796,9187564043226314096808),(799,1523770),(801,76473745654670720771915854),(807,13282160193960348811304),(815,106394622395774242019573792),(816,66498483964537087903039633),(817,623996742093032377854448730280),(820,106114483216529),(827,702645114417979425),(829,16711999710),(830,29319845686869884500394006),(842,1966187),(843,1966310),(846,1135026959375114318),(852,14905473672996545216558),(854,132504104468625),(856,8412728729584041926801),(858,36574175444400737622622240),(859,1008911880251097121),(877,1693419986251063352),(878,67133518578305132504567109716080394274),(879,2398328957001978265617),(882,10884029392041627942946),(889,136355885252788),(890,623997044508986248546278047916),(898,16107651130),(905,9187591070322307637424),(906,3579078226246335963158),(907,16712015919),(909,4612122915974116999197),(910,123159598211216),(914,106390084339080283384422432),(928,14351864145614343323654),(929,1666400589724663858),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(935,37783396411922746716946464),(937,15436873824),(938,3547451),(939,37781330205429911982964758),(940,3285257),(942,36574286124867380379582496),(943,3481873),(944,8043492068451037167649),(947,711654513233231905),(950,3514649),(951,3547417),(952,9335169526511544582330),(953,9150449853955188408377),(954,9150593984536695742522),(955,63170838709401101084852256),(956,3383583),(959,98967590600782),(960,3514655),(961,3547423),(964,37782289463144991374442527),(966,986376289995923603),(967,1013430877135978650),(969,1040450275608092807),(971,15089914059146635075594),(972,3383599),(973,9297870661063897899023),(974,8264852999535111446559),(976,16913318012),(977,8486484127351483146333),(979,1085473625417687185),(982,3449143),(984,3547447),(985,3383611),(986,3416379),(990,13872496542762679066649),(994,4612231004014038671389),(997,3547457),(1000,1139543212648243401),(1002,14942313105852063088706),(1004,15052993570294320398402),(1005,8855446079355061403737),(1007,1085496716772614289),(1009,3383631),(1010,103),(1011,3481935),(1012,8191345281055948701898),(1015,2810177),(1017,29319845736440270485192726),(1018,3514711),(1020,9076798001593969664135),(1023,3514715),(1030,76473708761179824439377967),(1031,1116972981198831736),(1033,1053922586415644778),(1037,309521583406471141105158324253),(1038,3579064710499651502097),(1039,1121528811319795872),(1041,1058469622188785869),(1042,12618009843415447429145),(1043,72846193360510996046315680),(1044,139103993299117),(1045,8892199940522547437706),(1047,227056936566834),(1048,3416435),(1049,3449203),(1054,11585118278274758623261),(1056,11806479192865622065184),(1057,16644882552),(1062,132505983885488),(1065,9076843046387410452648),(1066,74357461139831894129655943),(1068,9076798003243572650119),(1075,1179664),(1097,963853886832238615),(1107,1139543212648259741),(1108,27808651527870649867649038),(1109,12987052816778924843040),(1125,176479401689170),(1126,4464634531228745654297),(1127,1294366),(1140,9150666030035837517881),(1141,68916963058801972490772634),(1142,9298280544712934490313),(1143,684613669787197518),(1144,869291496448450713),(1146,1067476271016509584),(1148,864771402066083904),(1150,80273610948686),(1152,14315123807345938333762),(1153,136355548954703),(1154,981864992377716826),(1156,1008886590141939808),(1158,8302034753247350628511),(1159,534854175943384603354314457224),(1161,206716307021912),(1167,76171514199764864455123160),(1170,1884238),(1171,1753174),(1173,1008892088638881825),(1175,12654858277971051143182),(1176,102816619602074),(1177,534850852282936972501587271825),(1179,10551929453568162258958),(1180,871585959133831136440144814112),(1185,37782916774043986778521632),(1189,106115020095641),(1221,9335137998015148204232),(1231,8302025743848535466137),(1239,15436791894),(1242,864778000343957537),(1268,2629919),(1271,1966314),(1272,113),(1277,106390084357094681826557981),(1281,864777999538044961),(1282,10551947470165694996502),(1283,1589806406348177440),(1284,8892375604000712237256),(1285,3449209),(1286,8855301932278463569979),(1287,596758433233301089616807788576),(1288,8264979067335235330075),(1289,102816216883354),(1290,1026940026482163865),(1291,3088671),(1294,36574286124865180886564896),(1297,3088695),(1298,104581381537580950341517390),(1299,36574286084320138245832736),(1300,1022419930287661190),(1301,4464634533428104454169),(1302,16980484143),(1303,2072813),(1305,86441553801713007995387935),(1306,614076596982460083579682824349),(1309,131954280882240),(1311,1008911880251637793),(1312,9335079445721628532881),(1313,11437526296992653131814),(1314,11806479192865622130736),(1315,10551974489564368805902),(1316,138555109056590),(1317,2629947),(1318,309514328670813196232205615135),(1319,1013416029701980302),(1320,1891529437762207758),(1321,8154325639884241059904),(1323,8412728727934975844506),(1324,475416730533405106881914126350),(1325,19647258394216945615552526),(1326,139103657795805),(1327,1121521666105204940),(1328,15503966423),(1329,1121531563320287401),(1330,9335137998015148269772),(1331,3514721),(1332,2892097),(1334,1085473625417785504),(1335,8892344075504450085024),(1336,1292580927314640918),(1340,1884207),(1341,3383643),(1342,29319845736440270149992480),(1344,37783211917454912755327005),(1345,1134987379708313724),(1346,10551893412126692392977),(1347,1139536065151606984),(1348,119860996235419),(1349,1139531664957218976),(1350,29319845722916825407553568),(1356,3449175),(1357,963857191877664907),(1358,26599578080272879938953242),(1359,3383639),(1360,3088727),(1364,1139536064883155144),(1365,1396148323769171990),(1367,4612122917624928198735),(1368,3416445),(1370,9150593972441799458873),(1374,16107421726),(1375,1107986124989735047),(1376,16107700288),(1379,230),(1380,37783396384898398025883670),(1381,1414163272303042586),(1383,3416411),(1385,1139543212647907409),(1386,1558296054712688666),(1388,132504104575136),(1389,26599578080260235488075790),(1390,8265145753304180457519),(1392,15436333086),(1393,15704768542),(1394,16980582593),(1395,1139547610493149365),(1396,12885426223),(1397,1572928),(1398,19647110820264355939139598),(1399,26296313544650700127199261),(1402,15436611648),(1403,16712130787),(1404,9187564043226314383574),(1409,132505715417264),(1410,8296213655892576140887563882840074),(1412,15705309280),(1413,1135030266030686301),(1416,1116994424628682904),(1417,11806208971939372072977),(1418,3383667),(1419,1121530463137759433),(1421,1080966172666945587),(1422,1711436585998450748),(1423,76473450448213248302579872),(1425,37783211921949166198521888),(1426,1116998272918601785),(1427,123617277192009961460531234),(1428,3039543),(1430,8191075032089131925651),(1431,102816753819802),(1433,9150454355355659141272),(1435,1884387),(1438,1396148323836420118),(1439,80273610948655),(1443,1121521666105114777),(1444,1139509673315147823),(1447,8892393616199057277072),(1449,1139543212648317098),(1450,1666470966186491954),(1452,9187586561773535764633),(1453,8892398125847945208020),(1457,106114684543133),(1459,1121530463808970968),(1462,1085497268072218825),(1464,138546586230862),(1465,8892357587953001930905),(1467,1026944424931451080),(1468,7084252354570109820987),(1470,74962293209726508034818248),(1471,1026944424662982860),(1472,1121521666642092236),(1473,12987070831177367224352),(1474,1085497268072095913),(1475,13872496542762007986201),(1476,13872514559909296537625),(1477,19647110820264355939172366),(1479,9298280544712330510548),(1480,1085494517749383337),(1481,1013431976446238880),(1482,74961702850856956909060248),(1483,76170628670473784838586524),(1485,12987052816778589241376),(1486,1013412731167121555),(1489,136902151151792),(1491,122608499826841),(1492,309504657042854804172140847118),(1493,8302034753246612430993),(1494,14966579353),(1496,16926990841650492131688462),(1498,36574286084320138514333728),(1500,1004402783132737590),(1501,1085497268139204777),(1502,1121528813870252208),(1504,1026926829926441120),(1506,1121530463204991160),(1507,1026944424662892697),(1510,134702725243050),(1513,37781108803955435071840278),(1515,68916704768357243251392650),(1516,299616551934913580619228512281),(1517,12765709902292852490266),(1518,29319845736440270149648410),(1519,9076843046386672410790),(1521,1544765462205054998),(1522,139104932823221),(1523,16926990841650492131721238),(1524,26599578134303431016497166),(1525,29319698112917294823981078),(1526,12987052816778052313120),(1527,75264524642103368145567896),(1530,1589839395724034140),(1532,9076798002144061571207),(1536,1008905284121591904),(1537,8855419042361449373723),(1540,102816552485034),(1542,10551929453568162258970),(1543,3579060207452397232153),(1545,76473450479742294387597524),(1547,9076843046387410714824),(1549,596758433233301074223644999712),(1552,2031736),(1555,12765561280205473407007),(1556,1540281106246066198),(1557,37783396371375504784556064),(1558,11437373169657520209951),(1559,1026926830463213725),(1561,9335065933272942092441),(1562,1112512817314529440),(1564,26297162157928485549760526),(1566,1121528814205984976),(1567,999887088878010507),(1570,12618009843414642122777),(1571,1860034480363323414),(1572,71637525804319498481320090),(1574,16926990841650492131713038),(1577,227808473500905415388657041433),(1578,75264709114055404201541816),(1580,134703127896224),(1582,27808651554922487624187926),(1588,17833722122367609568706582),(1589,37783396384886302861139985),(1590,12550619187),(1593,106115020071065),(1596,15503966391),(1601,931024605758134528723592339478),(1602,139104395952333),(1603,139104396075228),(1604,116009685147786),(1606,12214255663),(1607,1490998),(1608,29319698112935438443741216),(1613,16107618358),(1614,74660061754821750357098696),(1617,1139536064882999453),(1619,14020088505352482938909),(1623,123615100291544634567647238),(1625,114859759342597481028821024),(1628,1026944424931295389),(1629,122105197422654854925770786),(1631,15436529718),(1633,120409073991837),(1634,55010736915383252377329718),(1638,75264524660127665212891353),(1640,1058470171877130378),(1643,10551947455322220896270),(1647,999901932352168090),(1648,1008921229120831632),(1650,98416425255046),(1651,8043748777478558138458),(1652,1396148323836420134),(1654,968376734960574611),(1658,13651113082135461191735),(1660,8191340774706736480402),(1661,9187586566722344992934),(1664,8191075032089131860107),(1668,837756402579128347),(1669,12987070831177165439005),(1672,26296202859679909463449614),(1673,864777994169081871),(1674,194071587733554),(1680,8191196629278802469006),(1681,36574286124867380446691360),(1683,999886538719502471),(1685,102816753819818),(1690,8892375604000980631728),(1692,1139543212648366256),(1696,1135026963334570077),(1702,135255434240214),(1707,139104060121269),(1708,8670969634721742692491),(1711,139104597450987),(1713,1121528814205984944),(1714,10603585566),(1718,9150422813659485626426),(1721,9335137998015013798060),(1725,131955691233424),(1726,1117015867252736089),(1727,963853889651286094),(1733,1134986279256858705),(1734,128654941454504),(1735,74357498204473872100819033),(1736,8892199938323725557814),(1741,29319845686888028321480733),(1744,1008925627905581208),(1745,119860794843274),(1747,16175112368),(1749,106115221414045),(1763,124806650757288),(1768,609135415000036175628993880199),(1769,609135416291474911569611686038),(1771,12618117932005862875158),(1772,102816753828010),(1776,1121531561172869304),(1785,1917158),(1788,66498447125093785481150608),(1799,1035926881885814886),(1801,1916975),(1803,234),(1809,15033172015),(1810,1835104),(1813,1080969476101775532),(1818,122408351372412926619615298),(1819,123315045737123898500644930),(1821,123617129618052973334986786),(1826,999905232698990749),(1827,117570471175457090184601610),(1828,1121530463808970936),(1833,1085496717511073962),(1834,1013428677374115933),(1835,1418650926796947470),(1836,1121502422235340957),(1837,1697889498870243350),(1840,12765583798204147130397),(1843,19647258443769187041280026),(1844,123708011618457),(1845,14362001455),(1850,136902151151776),(1857,129206173704365),(1858,1085497268072161425),(1859,1085494517279621265),(1866,16912449583),(1868,9298276025712023183453),(1879,1666395639909113906),(1881,79),(1889,1277980),(1891,129205166882955),(1892,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520818 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e44c81f5117d 0x10c01f84b709c9 0x1d9c3ce85c30b8e 0xa201fc1c903e6) (w 0x340ad803f0402 0x72401f85cb00aa 0x2c2410b887a8053 0x1ab41a48d5f050e)) (q (w 0x341498dab1666 0x172c044804d03e6 0x30a41b48be2801b 0x27043ed8dab0642) (w 0x27c401388e512d2 0x249c0268c8f0232 0x172c2e08089001a 0x12e40a0400d8052))) (q (q (w 0x1a6434f815512fe 0x389201fc97b12e2 0xe22021c5cb080e 0x25ec4bb840f007e) (w 0x172c044800d0086 0x362e785c10b9a 0x60c2bd851111f1 0x2244bb83890bca)) (q (w 0x342e581f3043a 0x1ab40388054807f 0x112c2f2857b0a22 0x15440681048087) (w 0x14e1e58908808b 0x17940f981a903de 0x1be437e804480d7 0x1fe4029404586fe)))) (q (q (q (w 0x30bc03580451ba6 0x137c2f285cf0b96 0x10c2e085cd0896 0x21e2022c1f3001a) (w 0x14e4e48899042e 0x340403184870179 0x10c0298045030a 0x7cc2f2844b1b56)) (q (w 0xa4008800d0b96 0x864712400d8b96 0x172c0068089007e 0x54c6098e12801b) (w 0x82c044401180aa 0xfe0068aeb1d86 0x2a1c520844d0021 0xac2021c5c30023))) (q (q (w 0x5cc08c8c530292 0x297437e8624808b 0x13ec0228927009a 0x99c44c88bf09ee) (w 0x323c006859304da 0x10c01f8669009a 0x10c4dd80108087 0x2252008c5b50b86)) (q (w 0x10e43988b90412 0x249c013804510d5 0x584104804d191e 0x164c1048879150e) (w 0x10c2e38047007e 0x15d2022c00d0b6a 0xbe400688bf0b6a 0xda41f84053808a))))) (q (q (q (q (w 0x14b436b8b1680c7 0x375c6148eaf118e 0x1ebc3d587f51062 0xc8452e8063167a) (w 0x249c0138119115e 0x7cc02282f900a6 0x10c01f804d191e 0x22400685b50022)) (q (w 0x24aa008c029119e 0x1a9c49540298d36 0x10e00680110186 0x7cc3568029139d) (w 0x340088043007e 0x225c10488ba8053 0xa401fc67710ea 0x3172006c00d0022))) (q (q (w 0x840444011899e 0x179428840298bbe 0x1164c383fe8087 0x1a64029c99511f6) (w 0x35fa031c6950126 0x249c03184b10d32 0x18b4035c47300c7 0x89c0f985e5009a)) (q (w 0x177c2f182211616 0x14e353805280e3 0x3bc6c78e250cca 0x2c2c038865100aa) (w 0x178c2ef86f70c5a 0x8840f985e5124e 0x4d2038c395044e 0xe54038807d8dd2)))) (q (q (q (w 0x89c2ef85e50dee 0x5fc2c982b080e3 0x22d44ca89591282 0x54c70986a7190e) (w 0x179449385e300aa 0x177c0138ae51afa 0x89c11085e5009a 0x17da040c1dd03c2)) (q (w 0x257c435888d0db2 0x25ac4b688af12b2 0x107424c83fc810b 0x251c4a988ad1116) (w 0x7241238bb91282 0x177c58585e5124e 0x2c2c03540878bc6 0x23b4183835080d7))) (q (q (w 0x1aa049c5ef07c6 0x177c2f185e5009a 0x1b1422388f480d7 0x19442798093060e) (w 0x1c42f7806b07c6 0x7cc2ef85e50c5a 0x1894113822b0442 0x1ae02680810e7a)) (q (w 0x269443780391345 0x1a6c4ca89971122 0x15403580870d4e 0x88411582270102) (w 0x177c2f1862d03e6 0xe62f2804d124e 0x3dc493828700a5 0x15471180551616)))))) (q (q (q (q (q (w 0x178c2ef85e50c5a 0x6ba01fc5df007e 0x14e01c85ef1cea 0x2744035c6d91199) (w 0x1a7c4e6866900a6 0x265c4e98897099e 0x249c4e489b700a7 0xfc2f185df0bca)) (q (w 0x30a038c04d191e 0x268a038c0711d66 0x1ab403140818682 0xe42f2804d0c5a) (w 0xfc2f185df1616 0x14c4a3407180e2 0xfc03889c9136e 0x177c2f2804d124e))) (q (q (w 0xfe2ef80210bc6 0x228c4fc862912d9 0x2924515405392aa 0x1c635389951346) (w 0x21e49383d1191a 0x24e0a98ad90189 0x15404385ef1cb2 0x177c2f1803f0042)) (q (w 0xfe01c85e5009a 0x164c0068063112d 0x360268a8b0042 0x36ac031ca2f1aad) (w 0x2f40498054817b 0x178c6d58b63053e 0x36287800c8127 0x2f670b845d0365)))) (q (q (q (w 0x19dc2678d7d17b9 0x36c1ca859b02e6 0x220c44b8895111a 0x2f4062894b07e2) (w 0x177c3168093001a 0x9c01c89270bc6 0xfc2006c5e5007e 0x2f41d1406380c6)) (q (w 0x514031804d15ca 0xfc401c803f001a 0x10fc5de400d8072 0xe66d3865103ca) (w 0xfe2b182d1081d 0x16a438e82b9171d 0x249c6be8651177a 0x1c7401c8b8e80c7))) (q (q (w 0x265a01cc651177a 0x2b7429540939afe 0x1f6c34c8092817b 0x32639e8d7d0072) (w 0xffc2568ad30d39 0x261c448886f1346 0xa1c709899511f6 0x164431681530d4e)) (q (w 0x54c01c8e23017a 0x114402a80c90e7a 0x345d685e30bca 0x1a6425840398bbe) (w 0x2c4a031c0630126 0x62c1b88c290fde 0x25c4448894110de 0x388c03186a7132a))))) (q (q (q (q (w 0x1cf401c892700aa 0x2eb42c885e30bca 0xfa01cc5df001a 0xfe5818bbd0e3a) (w 0x159c39e8d4d0366 0x177c5d685e50072 0x164c643869c8073 0x384c47d898707fe)) (q (w 0x4fc31682870d4e 0x39aa031ce230b22 0x1a9c04940c98bca 0x72418c80c900c6) (w 0x345d685e30bca 0xe602a80390bbe 0x384c30486e90161 0x86434e87f280c7))) (q (q (w 0x265c6bf806315d6 0x353408c813f0d4e 0xf4402a89270e7a 0x2eb42f185df0392) (w 0x3402a85e50072 0x18e02a8c8d0366 0x1cdc10c85930fe5 0x1a9c5168995132e)) (q (w 0x249c646811915d6 0x21c0148d7d00aa 0x177c2f2805500c6 0x18e5d6800d0bc6) (w 0x8641be840d1835 0x28b44cb89a31d0a 0x2c66be81530d4e 0x1d72065ce9913a1)))) (q (q (q (w 0x292410c869d06fa 0x2c435389971346 0xc245f740b19cd6 0x54c743835081b7) (w 0x17945d680390162 0x177c0068063017a 0xc240a940ef8bc6 0xcca077c03901de)) (q (w 0xc5471582970062 0xf4c6a08a8c81ef 0x1404017834b0ba2 0xa7472481df03c6) (w 0x8641c28ae70afe 0xc3c71283e30a6e 0x353417880f70ca2 0xe403180bd0162))) (q (q (w 0x17942ef800d175a 0x3bc064873d0bc6 0x3a1c28e84188193 0x147412840f797de) (w 0x3f66a6838f070a 0x3bc06480f702a5 0x2eb42f185e50162 0x3403180bd0072)) (q (w 0x2eb402a83d10bbe 0x37640ed83f0801b 0x23b201cc04d0772 0x18e37b841915f2) (w 0x2c61e98b791309 0x1ad2064ceb31335 0xe6a077c3730a6a 0x2a8438740f78192))))))) (q (q (q (q (q (q (w 0x5f42bc40ff8a2a 0xf4c4ab4101940a 0xdc43ab40b18162 0x4ce1cc8a6c821b) (w 0x4d630a86810cc5 0x96c0e3848f1939 0xd1c0a5813507d6 0x321437e84030746)) (q (w 0x32437c804d1622 0xecc3408bba826b 0x383a09fc2a7061a 0xe4c56c81418fca) (w 0x1bf409f81350466 0xc340a04135990a 0x8cc6398ad907ea 0x285c219413f8dfa))) (q (q (w 0x23844f6811303aa 0x1340ec86a51136 0x5046d58215012e 0x1be41f783070f4e) (w 0xa6a0a0c0550dfa 0x9946f981438192 0x321409a813f0282 0xfba09ac6fd06fe)) (q (w 0x36341838ad9146a 0x13437b8c85082e 0xc1c3468712827f 0x5041558d8c8283) (w 0x13409f87030526 0x371c18386c4827f 0x50c59b8b850c6e 0xd209fc13f0d02)))) (q (q (q (w 0x33144a240358156 0xf44038894712aa 0x1fa20a0c0550157 0x5040a1c40908be) (w 0x249c56386f71afa 0x4fc6398c85009a 0x1340a089268293 0x31cc37b8d7d190a)) (q (w 0x18ec0c4803482ab 0x1b0c13084690c7a 0x120c230847d01ce 0x1340aa838d0fd2) (w 0x52c639804f0812 0x524201813f04ca 0xd40a48df2806b 0x35f40a04035826a))) (q (q (w 0x37cc37b8d8d18e6 0xc1c18685bf0b9e 0x121464e8927109a 0x324026848b0806) (w 0x2bdc31b8b7c809f 0x11fc361804f0ce2 0x100c01a848b090a 0x8ec5c940358192)) (q (w 0x13c01a873e809f 0x13e064840e806b 0x2aa2073c0c91429 0x3245bf41358192) (w 0x5060648bd6827f 0x2f1a0a4c0c91701 0x32400741558192 0x260648008801f))))) (q (q (q (q (w 0x297a0adc0c9123d 0x324532415f8192 0x59e064823882c3 0x16720b9c0c9104d) (w 0x3245a3417f8192 0x6160648ccc8307 0x34d20c4c0c91945 0x3246e8418b8192)) (q (w 0x6ae06486b08323 0x23aa066c0c90199 0x3242a441af8192 0x6f60648b768377) (w 0x12e20ecc0c91971 0x3242ac41db8192 0x77e064898a83bb 0x109a0f0c0c91481))) (q (q (w 0x32458f41e38192 0x7be0648b7283cf 0x1392093c0c9024d 0x32429941f58192) (w 0x6c606481b08413 0xe7a105c0c90c85 0x32452b420d8192 0x91e064855c8473)) (q (w 0x2822128c0c90919 0x32462a425b8192 0x98e06485ae84c3 0xf8a133c0c90669) (w 0x324171426b8192 0x9e60648bc084db 0x1552140c0c9085d 0x32402542858192)))) (q (q (q (w 0xa6e06482de8097 0x17220e5c0c90395 0x32403942a78192 0x79606481e480e7) (w 0x10a2155c0c90591 0x32401f42b18192 0x100c0ec8172807f 0x46427540c98812)) (q (w 0x53416c814e82e7 0x34ac39042b988e2 0x64401842bd979a 0xc613486fb070a) (w 0x7920c8ca61004d 0xb261b983e905e2 0xb6649186a7130d 0xb7e4e9802712ed))) (q (q (w 0xb8e04d817b03a5 0x1922004c27b0011 0x17b464481410ca6 0x50637e8bf90846) (w 0x1cf4037818507f5 0x10c4324427b8cba 0x196439e838f04fa 0x16645fa8b8284fb)) (q (w 0x86c50384b285f3 0xc565d5813e8613 0x22179c2f3190d 0x343a940098062) (w 0xc6629b85f48063 0x3112193c5ab1035 0xcb63be8a99092a 0xcce2fa83171579)))))) (q (q (q (q (q (w 0xcd637e844317bd 0x193a14dc5db0535 0x288c38643419042 0x26c409b889e86a7) (w 0x227a1b7c9cf040e 0x7fc3ab437f83fe 0x125c52343858226 0x1344a88333065a)) (q (w 0xdbc3ed82011302 0x26c447289a1113e 0x24bc28b432d939e 0x24da199c495092e) (w 0x33d21b7c47b13d2 0x300c63443899062 0xb643a4438d92d2 0xe4e16c874a871f))) (q (q (w 0x10021ccc2d91609 0xb643ea439b85b2 0xece16c8900873f 0x1d021e0c2d90fb1) (w 0xb640bb43cb85b2 0xf4616c8cae82ef 0x38d21e9c2d90c69 0xb6471b43e385b2)) (q (w 0x6616c801887d7 0x16921f7c2d91c8d 0xb6427343f585b2 0xb1616c82c487ef) (w 0x9321fdc2d90a5d 0xb64001424d85b2 0x23e16c808e8007 0x16ca1fec2d90a61)))) (q (q (q (w 0xb6421243ff85b2 0xae616c82b88803 0x30ca16cc04d1b21 0x1bdc67d4407808e) (w 0x103e2ef842a881b 0x243205ec04d0179 0x11c0f344178bbe 0x9ae37b826a83cf)) (q (w 0x4da153c5dd054d 0x1bec07e41378402 0x12602489a881fb 0xd8a20cc6ff10a9) (w 0x3032101ca3f0406 0x303a20ec12314e2 0xeca212c6490822 0x1b6c19183b38796))) (q (q (w 0xdcc641432386aa 0x362c10d8c90884f 0x8a4136421b815e 0x10ae0238ec88853) (w 0xcac20c8131018d 0x13402a86a715d6 0x177c2ed8047000e 0x15453c85df119e)) (q (w 0x36606c8970800f 0x280c5074419809a 0x384c45a8683016e 0x54446b8b711502) (w 0x177c02386a71346 0xda474a84cf00de 0x5c409880cd02ca 0x10640038047009a))))) (q (q (q (q (w 0x268c2798008816f 0x54446b889103ee 0x11c05b8e950d4e 0x1064003806f0bbe) (w 0x176c01b85dd1cd6 0x7dc4d1400780aa 0x26944c989951122 0x260268aeb0ad6)) (q (w 0x1e02a800714f1 0xeb201bc69906fd 0x227a02fc3ab00be 0x81c0ff89cf0356) (w 0x26044728157063a 0xdc4089838c816f 0xf1c0d0872c819b 0x145c00b83fc8263))) (q (q (w 0x1e043fa814f01a2 0x44c61687af0eda 0x4c2cb83f681a3 0x5342f885f5086e) (w 0x1ebc3b68a67029e 0x31341aa8be700b2 0xae202cc1130402 0x17c42fa801302f6)) (q (w 0x299c0a781d1148e 0x44c100876d0f02 0x165c3668bdc8027 0x1d941e5839b02f6) (w 0x34c27a80f90ec6 0x53c0a6843d002a 0xc8a00ac3390402 0x5ec00d8597086a)))) (q (q (q (w 0x74452385f10bea 0x1da43b787791022 0x1ef43878357002a 0x16400988470f5e) (w 0x4e2a082010226 0x5621b80b30079 0x6e4d183771121 0x268201ec5db0c19)) (q (w 0x15434d86a70296 0x15435381450186 0x1a9c437821915d6 0x23c2059c21700aa) (w 0x2b64639877f061a 0x22402a86a702a6 0x9da061c0b303e6 0x7cc56c8c730266))) (q (q (w 0x2392069c5e900ae 0x34c4f8887d040a 0x84443740c38186 0x30c02a86a7116a) (w 0x30c22288668187 0x1a9c59688b482af 0x49609280550042 0x22d20b2ceb311f9)) (q (w 0xa402a86a70af6 0x2240f9812502ca 0x4940148d26824b 0x2cc0448aeb0426) (w 0x1ada014c1570bd2 0x395c1d841259d66 0x68672d870c82e3 0xaaa0d5cb1b12a1)))))))) (q (q (q (q (q (q (q (w 0x2d9a0fbcbe50b9e 0x1bd2102c2d102be 0x1cf40d986510902 0xa72103cac70e46) (w 0x8460d982d102be 0x2cdc3d082f30d2d 0x178410382111be6 0x194469c8ec8840f)) (q (w 0x33c345820c8423 0x844137862f081a 0x17cc4048ab10e4e 0x128433c86d70692) (w 0x2b1c5de8d63040a 0x44c5f340cf840e 0x33e06781b2840b 0x1a7445a81f903ed))) (q (q (w 0x1e8a0fbc5930bc2 0x7e634e87a10d46 0x29e434e82d10415 0x1543538e1302a6) (w 0xaf2067c5e1019e 0x1b0c2f8866d0a5a 0x19f43bc84a1100e 0x18e44a0811303a2)) (q (w 0x194470980c50afe 0xa72103c05514f2 0x1cf414f85210a36 0xee430d8da28417) (w 0xb5c741838109e6 0xd741058207059e 0x847098a791122 0x17742f0849300aa)))) (q (q (q (w 0x81e0d980cf064a 0x2b1c14e851b0c91 0x1cf414f82970546 0x3cc7248ac68417) (w 0x82c0628b2f076e 0x33c50985e10366 0x382079c20702d2 0xada070c5e50bc2)) (q (w 0x204461e878303b6 0x15140af85f10d02 0x57e2f085e50a5a 0xcac062830712e1) (w 0xa745b383670692 0x124c02a8e1302be 0x82c19285e101c2 0x2b1c07980cf0366))) (q (q (w 0x3ce2f0807881c3 0x1a740fb88290189 0x164c2f086a71c26 0x3cc070859b00aa) (w 0x389406781b30416 0xddc10240c58bba 0x3862ee8e24819f 0x11ea067c321019d)) (q (w 0xffa079cacb1496 0xb8c5f6815f87de 0x24644f1878114ce 0x14fc1d941f78b32) (w 0x17cc236805d099a 0x74c6138e610be2 0x166c3c087ff14ce 0xcc45ec888c80bb))))) (q (q (q (q (w 0xa94691420592d6 0x384c448858706fa 0x17742f080550042 0x25c406289a301c2) (w 0x81e0d98eb3009a 0x6c08987150025 0x250401088910b0e 0x266447d89a3040e)) (q (w 0x31419285dd1d66 0x4e2f0807901c2 0x164c75980ad0d39 0x4e2f080e10026) (w 0x2e4436382d30771 0x177401040ad9262 0x3841008088818b 0x2212103c013018a))) (q (q (w 0x38406282070166 0x2162009c5e50026 0xc52062c0130dfa 0x38600981e10376) (w 0x29e20ddc4c102a5 0x4c39f41e18dfa 0x82e1398570840f 0x3002106c1571c45)) (q (w 0xc341fc830701a6 0x84620f804e81a7 0x78602a81e1040d 0x81e0098387072d) (w 0xd8a109c54d0c15 0x388a10bc9b50536 0x150c0ec42198166 0x4fe009813f0c16)))) (q (q (q (w 0x137a139c6990639 0x10242428489037e 0x4c53041bf9512 0x13c078866084ef) (w 0x4a407d84d90a4a 0x4fc0fa40fb8026 0x4fe21182068253 0x17d20facbad1a4d)) (q (w 0xfac1fd8517085a 0x299c18c42078b4e 0x2b6a151c4a10537 0xc5c18c8495092e) (w 0xaae4038d0a854b 0xe44048846b1491 0x2464d18891132e 0xade33f8e8504cd))) (q (q (w 0x2041e1803312b1 0x265c04882b7134a 0xdf42ed80130126 0xce1ba88911346) (w 0xc3c5c88a490eed 0xcc5a480918efe 0xdf436f886f0bae 0x54c7098a791346)) (q (w 0x224410080130126 0x176c4cb800106ea 0x2db42c98c488067 0x256402781db0176) (w 0x368401786eb01d2 0x9fc54d813d1912 0x7142bf829d178a 0x29e4009800101fa)))))) (q (q (q (q (q (w 0xdd470981530bae 0x31b2000c5db132e 0x22d4017c0d10326 0xdc43ab871b12b2) (w 0x265c100856f11f6 0x4c4c981150bb6 0x2bac1888ba28177 0x18c00089410176)) (q (w 0x7244d2815314f2 0x176c4cb82010126 0x600983751122 0x51c14c84a10849) (w 0x1cf4000877f036a 0x175c53c80131326 0x176c4cb8e1302a6 0x242000c3751122))) (q (q (w 0x264c4d185350bae 0xaac01d40918026 0x21bc0ea8adb0ef2 0x250400d8091012e) (w 0x18b470981530066 0x268c29a81c9134a 0x176c4cb8201028a 0xce0098993022a)) (q (w 0x2b2416c837d12e1 0x179c03786c900e2 0x26940a98033132a 0x4c4c981150392) (w 0x1d412b40339346 0x2afc11a82b11452 0x22d44a08959024e 0x30e433687891122)))) (q (q (q (w 0x280c4d1803318d6 0x1044322859f12e2 0x15404b886f0152 0xa8414f827b06ca) (w 0xc3c29082970172 0x1cf43bf8e17158e 0x177c46b8047134a 0x264c2ed8995099e)) (q (w 0x1b2416b82f10026 0xce0a8806f0d86 0x78c45a893303b1 0x25c41898a81047e) (w 0x554132804d0706 0x1c9c11a8e548077 0x2c543ff884f144a 0x214c30986cf106e))) (q (q (w 0x384c1b281550076 0x235c02389a50e7a 0x176c4ca84cf0bbe 0x1b2416b80131326) (w 0x54403786c30cf2 0x305a01dc03304ca 0x1cf41378df305f6 0x106203ac0470026)) (q (w 0x1ac564894106fa 0x29e401d8891022a 0x26944d18a4900aa 0x133c2ef88d7008e) (w 0x4c4c985db132a 0x9841a487188077 0x1d41b2803b0292 0xce39e81510066))))) (q (q (q (q (w 0x1cf438c86eb171d 0x25643d68aaa8077 0x1341da8a511282 0x25c189866d04e2) (w 0x29e400080630552 0x9a4132801300aa 0x1cf430b86c30076 0x48408a80918bc6)) (q (w 0x224405982f9132a 0x4c4c98997134a 0x19e401d852d0066 0x2a639e86170d86) (w 0x24a05cc013124d 0x1072068c0131d66 0x133c0be81010932 0x222074c9c31346))) (q (q (w 0x40605c8c210a76 0x54401986511249 0x34608080d11d66 0xee01d871700a9) (w 0x25da080c5d500a9 0x4c2f340998132 0x4f60068842824f 0x516093800d158d)) (q (w 0x260c4d1813711cd 0xdf45178c1a828f 0x1b5c6af8e168293 0xdf40a484a1143a) (w 0x52602685e3028e 0x5c00a87590ec9 0x145428b80d501f2 0x168c1f4814d029e)))) (q (q (q (w 0xf343e5876f153e 0x212441f8d23143a 0x2e2436c8c2b0e36 0x51c1be81491d92) (w 0x60200ac04d0bc6 0x1ad41968015022a 0x51c2b7801306fa 0x34405c81450bc6)) (q (w 0x5605e8e25009a 0x9c18f829500b1 0x28140b4896b076e 0x1fcc3c180cb181a) (w 0xde447381190fee 0x277c48a8953027a 0x5449380d11386 0x3acc0fe40178026))) (q (q (w 0x1a5c65f82f306ee 0x49c0068b371be6 0x5e00a80d1002e 0x1da43c182c505bd) (w 0xb343fb895f0f82 0x124035817d02f6 0x1084515828b06ee 0x23744e88947099e)) (q (w 0x241c4e389b70062 0x5449380d1002e 0xa944d140178026 0x323a024c95311ce) (w 0x5c2f1804906ee 0x3440098015124e 0x24ec152895880b3 0xc6415c85f0817b))))))) (q (q (q (q (q (q (w 0x5e43b68a67003a 0x266447d87af1762 0xa3c59e8321019e 0xa2c05e8c8f054a) (w 0x249c00b85e30092 0x1640688013002a 0x306c15187c8803b 0x2f670b867f0592)) (q (w 0x250405e80bb1d91 0x12435a8137065a 0x5449380170bc6 0x12602c80d10026) (w 0x9c04081ad005d 0x323c15288fb12e2 0x34400e83a50092 0x15bc0098015124e))) (q (q (w 0x1eba00ac059002e 0xa3c59e84950536 0x178c00a88ce803b 0x12745d84015802e) (w 0x389200bc28f0642 0x86402a4015802a 0x1e0c0804015802a 0xde447389a30fee)) (q (w 0xdf406c8294805f 0x30a45c489c48093 0x235a02cc7f71092 0x176c00986a70012) (w 0x1e0c02a85df008e 0xbc023804900b2 0x542ed85df0172 0x26026801301a2)))) (q (q (q (w 0x323c0048115119d 0x2600a80b90bbe 0x176c017c07100a9 0x5405c8009008e) (w 0x12675980c68013 0x16600a85df009a 0x176c02c802f191d 0x4c4938015008e)) (q (w 0x1452004c0890012 0x282c3d68a99084e 0x15f4597811c802b 0x4c39e8be50dd2) (w 0x130a017c5db0012 0x13cc06d829d1bc2 0x16600480130e7a 0x2baa038c1c9024d))) (q (q (w 0x99a040c0550656 0x41c14e40bd8fa2 0x1d44f740cb9c92 0x1944019407587c2) (w 0x2402a86a702a6 0x25c2038cac700e2 0x4344af40bb8176 0x3b2405d82a512ee)) (q (w 0x19441d080bd191e 0x176c00480d10e7a 0x4c493811500e2 0xd7c04840bb84ca) (w 0x2b9c2bf80cb0dea 0x9a405d81c501fa 0x249c08a85db0e7a 0x19443538e130026))))) (q (q (q (q (w 0x24038805502a6 0x175c1b483428123 0x166004865100b2 0xe1443786091d91) (w 0x9f44a083710dbe 0x2564048805904d6 0x2bac3538e1302a6 0x4c493811500aa)) (q (w 0x24603885db0012 0x19440008313007d 0xec02a86a702a6 0x4c1328269005e) (w 0x2017c5db0012 0xdc436f886f0c12 0x164135827d1282 0x54c4c98651022a))) (q (q (w 0x15457586a71c26 0x240098091005e 0x656380710bb6 0xbe000800d119d) (w 0xee3518aaf1379 0xf2c00183a707c9 0x45c31980610daa 0x29f456a8825021e)) (q (w 0x26742678c290a26 0xd6c01d88fb0242 0x29ec58a8ab11966 0x201c40487cb153e) (w 0x7e43d085f11022 0x177c2f1803105e6 0x26bc6f98af50d2e 0x2cdc00080d115c2)))) (q (q (q (w 0x872000c013005e 0x122001c001001a 0xe00080030bbe 0x177c57081ff15e9) (w 0x400180b30ea6 0x1cf41ca807c8003 0x2a2001c0090026 0x1b5c1a280550d4e)) (q (w 0x39240658bef04de 0xe54009865100c6 0x40d980030012 0x1dfc13580c08007) (w 0x240ac81b2801b 0xc1c30b8350805f 0x4c39e829309e6 0xbc00680138366))) (q (q (w 0x2b1c00080090006 0x19440c2829c8007 0x2400180750366 0xe5400981ca801b) (w 0x11c00485ef001a 0x22456380010006 0xe50889b68003 0x2e6a004c3db01c9)) (q (w 0x2006c3170666 0x48c55540138042 0xc60918236805f 0x184201dc52d0c21) (w 0x4a01fc55f02b6 0x6c405640498856 0x22d40c783b91262 0x19543288a491502)))))) (q (q (q (q (q (w 0x2bac04086a70066 0x11c03785db00aa 0x1c02480b9099e 0x25aa024c1b30026) (w 0x267a02cc12301d2 0x2d6c29680670b8a 0x268c50780ff034a 0x19440918b251492)) (q (w 0x25c401989410c9a 0x11c03780011d66 0x12405c84cf0026 0x1e45638e170366) (w 0x1242024c0130bb6 0x5ac340846300fe 0x7641c1832903c6 0x1f7c05f86530396))) (q (q (w 0x54c50180330616 0x439e80550d4e 0x1c02485df00de 0x1e5638e170026) (w 0x268c07f81d90075 0xfc3268653164a 0x1a9c0a980330616 0x4c023806f0002)) (q (w 0x1c647812303e6 0x133c02a80b90092 0x176c03c8ac70172 0x4c2ef88cf0026) (w 0xa0c56c81ca800f 0x1544a581530002 0x40038ba70042 0x2ea443f4001958e)))) (q (q (q (w 0x83a003c96b11ce 0x244c4ef40138dca 0x27e41e18aca8043 0x4a019c98312a6) (w 0x1ebc1f48ce90512 0xefc1de81f70f92 0xc841b980f317ce 0x166448c89e312aa)) (q (w 0x4e0be86a70926 0x251c01dc3c301e5 0x4e0be801313a6 0x1f0443587791509) (w 0x11e0008c78807f 0x25c44d182c91281 0x25042c289a48093 0x1864b889591346))) (q (q (w 0x249a031c0010e7d 0xc84034806f84ee 0x25640b18941164a 0xc2038ceb30392) (w 0x11c03840758a6a 0x1adc0f7830a80e3 0x1e600081c9018e 0xf7a038c0711d66)) (q (w 0x20745c5853f05fe 0x13f4032407d812a 0x149430080fb09be 0x1fe00082310dfa) (w 0x1ce40e3834b0de5 0x39c2a386850106 0x1f443e823100fe 0x124c2c985950b2e))))) (q (q (q (q (w 0xefc1de810b124e 0xe34034889f141a 0x6ac06680f313de 0x5f40e4895111d2) (w 0x4c34c80711206 0x4e038862d1206 0x2e2c184808b02bd 0x62403f886f0602)) (q (w 0x14b429f810b0c02 0x22440518927134a 0x3bc01d86b517ce 0x2c9419080cf01e6) (w 0x266447d89a31282 0x5f40e480131342 0x403880470e0a 0x1c4182807108e6))) (q (q (w 0x13146bd81be8027 0x3dc37e86010a4a 0x249c2038247046a 0x227c50689f70216) (w 0xec4f7838d00d2 0x23a40d580cd01e6 0x11c382817d12a2 0x1a6400080710026)) (q (w 0x84a03ec0711206 0x269449385cb046a 0xec03480a31122 0x2c9419080f3019e) (w 0x5f403e89a31282 0x4c03880470e0a 0x4e03883050002 0x4c03881c9016d)))) (q (q (q (w 0xe22009c9f10002 0x28cc034877b0e0e 0x4c56040318062 0x169c2f9401380e2) (w 0xf441f540698946 0x218c43b81d117da 0x2543bc8a670be6 0x1f043e48497013e)) (q (w 0x1c61e1884114b6 0xbbc40a801f071d 0x1b4c36783a9049e 0x5e40ba858b098e) (w 0x19940e98a5b02d2 0x1f0458a87990ef2 0x7a200fc00107ce 0xf4440b87ed040e))) (q (q (w 0x27417583af039a 0x1cac2c985a3003e 0x2a7c58a8ab114ce 0x1f043e187c90f66) (w 0xf0c332856f07ce 0x1f608f838e803f 0x164c4cb8d9b1169 0x229c2508c870d4e)) (q (w 0x2d3c178805505aa 0x18fc00985bd0cfe 0x1d6c160807a80ff 0xfbc1d580b500d2) (w 0x5e43d9875f14ce 0x296c3e087c70f92 0xf541e18841000e 0x17f44fc83210952))))))))) (q (q (q (q (q (q (q (q (w 0x72448a895310fe 0x2d423c85f280f7 0xf443af8a670782 0x1f1c3e4853f0a7a) (w 0x2bb41f4821b023e 0x22046c583731716 0x2064aa891913c6 0x1fac1cc881503d1)) (q (w 0xe6c1e0839f04b2 0x5e42d1862107a6 0x2c74394806917da 0x2c545588a6703a6) (w 0x1f043e187c90ef2 0x2041e186d91082 0xec0e680708103 0x1ec04085f90f36))) (q (q (w 0x5d403e40718392 0x1aa43d9805f00f7 0xc8401d87570786 0x250459289a50f82) (w 0x1c447d89a300c2 0x1c6009856f0c5a 0x1d1c3c083ef011d 0xbf4004836b0f76)) (q (w 0xe3c3ca407d85fe 0x2934040c11f055e 0x5e40ba807d0eae 0x27e419082fd000e) (w 0x24544a9887f0bfa 0x83a003c1c913be 0x1f63c886dd1652 0x17b429284db1505)))) (q (q (q (w 0x1440bc881d0a5a 0x47c37e807d071e 0x2ec4493810b0236 0xdcc17e82ff1a22) (w 0x24644f188810642 0x146000862d12aa 0x1f2041c047191d 0x10e412582bf07c6)) (q (w 0x30ac591861f0522 0xc841b980f5149a 0x1441e186d90106 0x1c400380130c5a) (w 0x11c31f807f0d56 0x7343ab40518cca 0x17e43cd83730076 0x1c400381c900a2))) (q (q (w 0x11c31f807f0d56 0x5e403d40518cca 0x269401d87570d52 0x14447d8941164a) (w 0x19943168071000e 0x1fc31f80470d56 0x10e45588400800f 0x3d4028c7c309da)) (q (w 0x161419e8c2b1646 0x2541e186d90642 0x21d44e98947156a 0x1c64e389d1132e) (w 0x29244d282f7003d 0x1a9c4cc88fb10de 0x18fc03f8071000e 0x11c009856f0c5a))))) (q (q (q (q (w 0x3a1409a8c86800f 0x3cc647401f8cfe 0x129420a849e80e3 0x20541c783e3013e) (w 0x131c22a86d5049e 0x19942c9858b0b1a 0x12941e9407b8002 0x250c2f984ef0586)) (q (w 0x1a403d8a8d0e56 0x2c545588a670756 0x5e40ba87b30fc6 0x1f043e187c902d2) (w 0xc8433288411cce 0x1ec396407d8786 0x1f9c419884f058e 0x1ee43db87b30606))) (q (q (w 0x1994146800906d6 0x5e40b483c30642 0xafc040400982ea 0x5d40048a4d0eae) (w 0x1f4190866502f2 0x168c12784d48013 0xe4c2f988170fda 0x26c04f84970236)) (q (w 0x20cc0e981d1181a 0x1eec3db878114ce 0x19942b780090066 0xc844fc891513be) (w 0x264d186a712a6 0x1d0c29f85a701b9 0x30ac5918179023e 0xf0c01d8757162a)))) (q (q (q (w 0x29244d287c10642 0x23ec0308941164a 0x18b40048eb31332 0x18fc00f80af0d56) (w 0x260098047000e 0x3d4591816f00a1 0x1b6401d85851856 0x274c4a38ab50786)) (q (w 0x7c00489c713a2 0x15bc02380070c7e 0x1d5a003c1b30026 0x48c00a40098246) (w 0x5a42848bea802b 0x249c29a81230aa2 0x2ba4295893d04ee 0x25c44bb89830026))) (q (q (w 0x23e2019c001000e 0x68c0a0852509b6 0xee00086fd01ce 0x249c29a81230019) (w 0x14ac49e80990076 0xcc22f846515d2 0x25dc4c180130392 0x25c451d800712e2)) (q (w 0x104c0094007800e 0x23240b780f2801b 0x2ac458e896d12aa 0x62c17883e70f86) (w 0x16dc2da86530162 0xce2c981bd0b62 0x14e42d680dd188d 0x5b404f849d0f82)))))) (q (q (q (q (q (w 0x11ec19f8c2b1646 0x258405888af06de 0x25b436c812311e6 0x30340b4878e8077) (w 0x54035877d098e 0xec0f78d6d111a 0xfa00ac00112da 0x48c00a82c9003e)) (q (w 0x249c4ac893b0ee6 0x11c2098c210066 0x232200ac013000e 0x2645682db0012) (w 0x2c4004816f00e1 0x269424e80528013 0x224c19087571a22 0x240f78c8f052a))) (q (q (w 0x30840198015190e 0x4c0038413124e 0x260d98001008e 0x2f4c458401595d2) (w 0x15bc2db8a53003f 0x14ec00b40338bd2 0x48c4c1888f052a 0x7c4c24017927a)) (q (w 0xc840198c8703de 0x28ec0008957127a 0x344938123002e 0x4c00a852b127a) (w 0x244b88957000e 0x1c0e48124800f 0x80c260803c8013 0x3600081f30392)))) (q (q (q (w 0x16dc00682731405 0x4c00381c9042e 0x3401b40158012 0x4c00482170b6e) (w 0x78a006c0070392 0x3406340178b6e 0x72410b8015002e 0x4c00381e11046)) (q (w 0x932003caeb0012 0x1a45f683c10a7a 0xf1471d83f48013 0x1ed44038acb1156) (w 0x2fac3bd8779085a 0x5bc57785bb153a 0x7ba006c1230a6a 0x16c23740138002))) (q (q (w 0xec45ed8727023e 0x1ffc42781d103a6 0x20dc58a87830eaa 0x154200ac5991072) (w 0x5e00081d102d2 0xf0200fc0010cf5 0x153c0ad403387a2 0xb3c0f2403784c6)) (q (w 0x23b201dcb531ae6 0x13e42ec403d8a9e 0x14943058b930252 0xfe000810b080a) (w 0x842028c23b0471 0x1bf4292852909ae 0xcc1d840538002 0xba413a842d08e2))))) (q (q (q (q (w 0xbc28b85f51156 0x1ed43d68a99100e 0x1dec3be87790996 0xc84091893717d2) (w 0x1fd42f540338a6a 0xd640bf87af0f02 0x25c17683111d0e 0xc8429a88b50066)) (q (w 0x25044d1800d0246 0x1a9c0a9899911f6 0x15400081c9009a 0xccc2fa400d924e) (w 0x24ec3ba83170246 0x1342f4800d12b2 0x904136400d924e 0x5a40288d088067))) (q (q (w 0x265c0198891019e 0x72435381531346 0x16e47789a280a3 0x1461bd805100a9) (w 0x1df43668a0b170d 0x48c49b8be91762 0x14431f406986ee 0x93c68a400d801a)) (q (w 0x14a004c8170012 0x2984006405181ce 0x8ec0b3400d8002 0x4cc3bf4053854e) (w 0x1ae1198c7315b2 0x20441e387b10415 0x17c43a7801506da 0x1a7452489a503fa)))) (q (q (q (w 0x26544d188fb1332 0x1ac44840158642 0x7240b180cf00e3 0x268c0268941001a) (w 0x154353815312b2 0x256401183dc80f7 0x8e0e486a702c6 0x174309883716a9)) (q (w 0x5445a867f05e6 0x384c143862d00f6 0x26544d188fb1332 0x46c0a981c902c6) (w 0x25641908023023e 0x1543538941001a 0x13e40324015809a 0xd402784d90206))) (q (q (w 0xd600085250466 0x1eec032c2eb0761 0x22d42cd805d1152 0x180429284c7006a) (w 0x46c08f80150a5a 0x224437e80230216 0xc8403a80cf124e 0x25044d1899502c6)) (q (w 0x54c4cc895911f6 0x72402680550d4e 0x16200ac001001a 0xc60be83210062) (w 0xd601f854d033d 0xc140188a61124d 0x40268c9b001a 0x1f1445d40318e0a))))))) (q (q (q (q (q (q (w 0x54712403f93a6 0x48c0118054802b 0x1661bd8321001a 0x8c01a84050095) (w 0x16449386fd00aa 0x3400a837b0642 0x50a006c63f0062 0x2d640c1856104b6)) (q (w 0xc4467040158002 0x19ac61e8d630c2e 0x1b42018c2930dee 0x20c44038acb0e4a) (w 0x5a43bd87790f6a 0x24c0188551002e 0xa4c4d28613132e 0x1344a081230642))) (q (q (w 0x8ec14040178002 0x2f4c45a8015002e 0x194442989270246 0x269470986f714c6) (w 0xc8400681b30526 0x1a9c4ac804d1282 0x20ac729401580aa 0x135c6ac804f05a2)) (q (w 0xc400c8589116a 0x269447d8999132e 0x256402689410642 0x1bdc149803d006e) (w 0x14c1a640178002 0x384c00a80170066 0x13402a88530d4e 0x298c32882930392)))) (q (q (q (w 0x5600686f70366 0x44c49383d71121 0x250419080230246 0x15402686a712b2) (w 0x1bdc0d98651002a 0x7cc0e0400d801a 0x1940eb40158206 0x1ebc3d587810f6a)) (q (w 0x2cf41b483ec802f 0x540b48019802e 0x3a1c0bf8143009e 0x30c0fd8311116a) (w 0x7cc10c89971122 0xc840f089270246 0x154353804d191e 0x400681b31c2e))) (q (q (w 0x48c0f98018802b 0x323c19081e1124e 0x31cc0694019809a 0xfe40ab80030032) (w 0x340d981c900ae 0x62001c01500aa 0x54001831102c6 0x6cc0e480550d4e)) (q (w 0x682001c63f001a 0x268c524801b00b6 0x5603982810066 0x323c0f0892703e6) (w 0xbb40b84019809a 0x48c00b802f05d2 0x640b180550642 0x323c09181c91d66))))) (q (q (q (q (w 0x340f08927009a 0x2b1c31f80030366 0x3600082428007 0x1dc200bc78d101d) (w 0x14d402240198526 0xb601682b48047 0x2af2017c001187d 0x31646af40318006)) (q (w 0x1dc22e80191b8e 0xd600188ce8033 0x5e6be8535002d 0x2c0cd846519f1) (w 0x3acc00d40378002 0x17c440887b1167a 0x42c076858b0b26 0x5943c6819703d6))) (q (q (w 0x5e0008927002e 0x268c45a8535064d 0xcdc02a86a7134a 0xd401b863f002e) (w 0x6453089270cf6 0x38940008ac70366 0x442c81a8802f 0x22e41e480d6807b)) (q (w 0x7ac22581691616 0x270c4e28ce7120a 0x1a9c3cb404f8002 0x44445a845b0012) (w 0x15dc0988021118e 0x2ac4505883d0762 0x2024405875514f6 0x3b242f88811100e)))) (q (q (q (w 0x14942968b0b0642 0x4e40f5816901e2 0xc8402781650896 0x6c0fe40098002) (w 0x4bc75989a30b0e 0xf431f8009005e 0xd431686650dfa 0x5c0d98ac70032)) (q (w 0x268c34e80228013 0x249c75988fb132a 0x5c31686650012 0x2656381b30032) (w 0x207c56c8e7504d5 0x5c0048e24802f 0xdec70b8ac70366 0x46416687bc8013))) (q (q (w 0x72010c8910036 0x227c0db802386ee 0x202c50580210d32 0x35f412f85f5100e) (w 0x1c1433d8a61124e 0x12ac113804d0d2e 0x400480310456 0xc84417402188e6)) (q (w 0x1b5c32f8205100e 0x184c6438d5f0b26 0x8ac11382930076 0x8601a80210012) (w 0x27e44d281190045 0x37c46340239146 0x13441c78248805f 0xd6420d805f003a)))))) (q (q (q (q (q (w 0x4644128c450586 0x22844d1808d0756 0xc9c1e48ca7122a 0x282c011802f0b56) (w 0x1ec43aa8a9f1562 0x204440388091016 0x29844938d7d1272 0x8ac11380850642)) (q (w 0x2b1c01080090442 0x2b1c33d8001006a 0x430740098002 0x86000858c803b) (w 0x1492011c00103e1 0x40f5402f8002 0xf600081ec8063 0x2e4a027c0011729))) (q (q (w 0x453740578002 0x1760008cde80b3 0x348202fc001172d 0x43fc40658002) (w 0x1d6000856880e7 0x89203bc001035d 0x4722407b8002 0x1fe00081b880fb)) (q (w 0xa12040c00106c1 0x406440838002 0x2260008190810b 0xe72045c0010669) (w 0x2470b40018002 0x163c20b40099c4a 0x236117854b0386 0x1060958041121d)))) (q (q (q (w 0x592047c1e1124d 0x22440ab878d03ea 0x7cc3538219132e 0x15400481e1006e) (w 0x2cc0384037806a 0x26da038c009132e 0x1ab40ab89d1007e 0x6cc00c895900e2)) (q (w 0x240f980370d4e 0x54a01bcac700aa 0x240f98037002e 0xdec70b8055158e) (w 0x249c08c80148013 0x8bc01982771122 0x249c5158890802b 0x1f1445a805300d6))) (q (q (w 0x29244d28015132a 0x15435389591346 0x8bc0d98ac70032 0x5670b8009006a) (w 0x1a9c0ad841711ad 0x19441498055030a 0x2b8c11780828033 0xa4c00c82fb04c6)) (q (w 0xc0d98015158e 0x2e6a001c37b0012 0x249c53485350a3e 0x2633f82c904ee) (w 0x1ec43aa82dd1489 0x2baa00ac3c30f96 0x95436840198006 0xc8416487c1162a))))) (q (q (q (q (w 0x6401d86131346 0x1540d986a712b2 0xeac1748a42806b 0x1f041e181a70f66) (w 0xd3c0018061134a 0x268c02a83210d4e 0x1a9c00c8959006a 0x164c591401980aa)) (q (w 0x1adc0148996806b 0x64014c0550d4e 0x5840f340378006 0x54424403b8596) (w 0x10a444889a51712 0x3abc4ca403f86e6 0x269436c80151072 0x235c5748373007e))) (q (q (w 0xec3538321011e 0x18fc35389a303e6 0x1c0d98019006e 0xe02a8003158e) (w 0xc003c01f158d 0x5609689268007 0xe02a80031c25 0x323a00ccb270681)) (q (w 0x11c56340038006 0x11c53c40038006 0xfe6618002806f 0xa029c2b30005) (w 0x6640014061833a 0x20e0c3800280e3 0xa048c1950005 0xeec0014093876e)))) (q (q (q (w 0x2665ce8002812b 0xa04dc1cf0005 0x194001405d80ba 0x276676800280cb) (w 0xa04fcb2f0005 0x1f4001407b80f6 0x28e0ee800280fb 0xa054cc090005)) (q (w 0xe2c00140ad9d8e 0x2060408002815f 0xa058c3b90005 0x9c00140b3894e) (w 0xe601c8002804f 0xf3a001c0890005 0x62044c09100e2 0x11ec385870d0872))) (q (q (w 0x661b987c1107e 0xfa204fc09f07e1 0x2d638580190522 0x12200cc6d90031) (w 0x75435387790f82 0x124091806e8093 0x233c56380550006 0x1b5c50740499c2e)) (q (w 0x3a1433f8d5f03be 0x344c04b89a3164a 0xc02a80490142 0x385c33f88cf158e) (w 0x1540a98ac7003e 0x14ec0344049991e 0xcc4fd899680d3 0x201c0358a25116a)))))))) (q (q (q (q (q (q (w 0x1dec3bc8891159e 0x9dc493893700d2 0x2ba435389a51346 0x1240d9801f00aa) (w 0xbd400c4033958e 0xf640ea8a590ef2 0x2d200cc8fb1332 0x1df43bc8a0b0f82)) (q (w 0x84033803480d3 0x144201845f00ee 0x232c1f44021934a 0xf340178cbb098e) (w 0x16640fe8b230a5a 0x2054009824f132e 0x265466b8177116a 0x18b402a86fd0042))) (q (q (w 0x269447d89990cca 0x74c0b489a31492 0x47c448806904ba 0x268c00c810b0226) (w 0x23ec4d282e11492 0x7c01986a71332 0x124563862d00aa 0x1546b281b30d56)) (q (w 0x25c4592833a8033 0x14ec1bb83528043 0x8f41f9402f82e6 0x84188802f1122) (w 0xbb41738277124e 0x1c52489a30366 0x25c0248ac70142 0x1546b280550032)))) (q (q (q (w 0x11c64780551c26 0xfa00cc05514f2 0xfe2010c0b304f2 0x1d9a019c1f30d5a) (w 0x84019826d001a 0x8600c81f315d6 0x52c1f9821501a5 0x28a019c1f30066)) (q (w 0x2b643b382831cd2 0x5a4008403583e6 0x76402c852d013e 0x1d841a38df90b26) (w 0x2141f8830d0746 0x3401a83f30026 0x2bac56c80170066 0x323c09181f30042))) (q (q (w 0x360d98019011e 0xf64008c6a700f1 0x6402a81b3001a 0x6ca006c05514f2) (w 0x13400c80550022 0x2c2006c8cf001a 0x38c018401184a6 0x33940114013807a)) (q (w 0x9a415d4017814e 0x6604980b1065e 0x29c00881390045 0x192010c00d015a) (w 0x2e005807b014e 0x2aa008c0ad0021 0x4fa019c9271afa 0x4ec04880610dfa))))) (q (q (q (q (w 0x289c172802e806b 0x240058a491122 0x14d44a082e10022 0x7c4d182771326) (w 0x1a9c53c8e13001a 0x29e44cb804700aa 0x15435381b315d2 0xcdc10f886e805f)) (q (w 0x1c6c51388b505ee 0x240fe89a51492 0x7c4d1894105c2 0x264c29a802f008e) (w 0x7c4d18ae904ee 0x29e40d98e13001a 0x2602a86a7132e 0x265445a859b0089))) (q (q (w 0x14d400480610106 0x7c4d182771326 0x3453c88fb132e 0x15435386a10d4a) (w 0xbe03680b08013 0x272004c0290011 0x4400680210456 0x2bc24d80948043)) (q (w 0x27c07680eb001e 0x24a007c09b0062 0x6cc007822b002e 0x2b400f80030066) (w 0x3402680110016 0x29e4004802100aa 0xe02a8e1300aa 0x31403984d70ad9)))) (q (q (q (w 0x7c37e87930116 0x8c53c802b0276 0x3402a80010276 0xf2000c0030012) (w 0x3e115800b814a 0x268c524801b0559 0x35f435389971282 0x29e40268027003e)) (q (w 0x4c113800100fa 0x1540018005001e 0x385a000c00d0012 0x1c4129825719a2) (w 0x4001c0610122 0xd453c400f801a 0x3c006800100aa 0x2b6412883f0802f))) (q (q (w 0x29e200dc22702a6 0x6c00fc033003e 0x1840078017004e 0x13400680550002) (w 0x17400640018012 0x62007c00103e6 0x13400f4017805e 0x1c459f4019804e)) (q (w 0x7d4106401b8122 0x78403080190036 0x4006800f00aa 0x339404940018012) (w 0x2b4000822d0062 0x29c0404009801a 0x3400880ad0012 0x25d456489828013)))))) (w 0xa544478985031a 0x1540048e12801f 0x2e116800a8013 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,10671579270),(3,249),(4,1261702),(5,1013397337668722823),(6,158),(7,623996741244292972889569419328),(8,129202952224902),(9,720663361889632394),(10,1112494666848665647),(11,1053942378698784911),(14,123709555343520),(19,16980295873),(22,7969961829221199372423),(24,87971601793174),(27,1499183),(28,106114281889935),(29,1139543212648308896),(30,87971601793166),(32,4381525421719843922705979519680647),(33,968361891486376071),(37,1139543211977138336),(38,1581239),(39,9150598488137598763160),(41,15772000427),(42,46),(43,123709555318944),(45,1116976276444995662),(46,10738720922),(47,9298172442926029996188),(48,14698143899),(49,246),(51,1134992873239355453),(56,10671579275),(58,74961702814824861019668632),(63,557138306314228841378277933192),(65,10671595675),(67,76171477202684576670089263),(68,87421577379947),(70,75264487721594173321896080),(72,10671579283),(76,123705729687699),(84,12215287978),(112,9335065929423644778641),(123,139103321661585),(130,9150666030584117264528),(169,1966127),(179,1085491220020125856),(221,123709085065263),(240,215),(243,1139543211977146528),(250,87421443252359),(260,106114953076896),(290,1139543212648308897),(291,1139539913442271385),(296,869296444452053127),(297,94018043199622),(299,124804368777350),(315,1892567),(330,1116998272919207993),(397,14832787611),(517,1117025214175879373),(519,1013410532143874201),(646,1085491220019667089),(1033,1053922586415644778),(1171,1753174),(1316,138555109056590),(1319,1013416029701980302),(1396,12885426223),(1498,36574286084320138514333728),(1562,1112512817314529440),(1589,37783396384886302861139985),(1640,1058470171877130378),(1725,131955691233424),(1801,1916975),(1844,123708011618457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520818 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x4c00cc24502a5 0x4004800b000a 0x2ed200dc055001a 0x268c02d8a4900ce) (w 0x88c00d86a715d2 0x2c00280550026 0xa540f089270002 0x384c0068009000e)) (q (w 0x1602a803700aa 0xc40958011002d 0x103c114803d0132 0x16002800d0002) (w 0x34000822f00b9 0x140f9805c8013 0xc002c009001a 0xec0a94003801a))) (q (q (w 0x4116800980aa 0x30d42ec400b801a 0x1434260804f00c6 0xc021800b02a6) (w 0x14030808300aa 0x1c0068001045a 0x6400480008017 0x52004c00100aa)) (q (w 0xbdc635400f801e 0x21bc4d189a5132a 0x3c3538011916a 0xdc041806100c6) (w 0x15400580070012 0x204a004c00d000a 0x2e04880710112 0x2602a80091c25)))) (q (q (q (w 0xc6bd80410989 0x91c0f38057003a 0x14048808301ee 0x400680090452) (w 0x1a9c0088ae8801f 0x1c007800303ea 0x14030808300aa 0x154709800d0012)) (q (w 0x12c04681048013 0x34117802701c2 0x3342007c0010012 0x6ec03a401184a6) (w 0x17c02a80030086 0x4004822f001e 0x34002808300c2 0x95c0084013800e))) (q (q (w 0x14048806100e2 0x8bc0824011801a 0x13fc0168a4e802b 0x4ec18d840b0bb2) (w 0x20c030827702ce 0x4006822f000a 0x4c0088015010e 0x24007804d00aa)) (q (w 0x3400280610002 0x1e02a8e13000e 0x57412880530151 0x9403f85570212) (w 0x20c001812b149e 0x8bc02680050122 0x40038e69001a 0x82401c40038012))))) (q (w 0xc005812b149e 0x2411780071cd2 0x680050002 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h55 h57 h59 h61 h87 h94 h95 h97 h103 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520818 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,Z784,(R u34 (R Z1729 u2 2) 34),Z2468⟩,⟨⟨Z287,Z3917,Z287,Z287⟩,(R Z964 u87 87),(R u98 Z1937 98),Z2782⟩,⟨⟨Z497,Z3996,Z497,Z497⟩,Z1202,(R u98 Z2157 98),(R u127 Z3063 127)⟩,⟨⟨Z643,Z4075,Z643,Z643⟩,Z1421,Z2309,Z3465⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,Z806,Z1782,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z320,Z3938,Z320,Z320⟩,(R u82 Z1008 82),Z2011,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z530,(R Z4019 u87 87),Z530,Z530⟩,(R u57 Z1248 57),Z2217,(R Z3123 u128 128)⟩,⟨⟨Z664,(R Z4110 u103 103),Z664,Z664⟩,Z1441,Z2339,Z3546⟩⟩,⟨⟨⟨Z176,Z3859,Z176,Z176⟩,Z822,(R u98 Z1827 98),Z2635⟩,⟨⟨Z399,Z3955,Z399,Z399⟩,(R u18 Z1082 18),Z2057,Z2904⟩,⟨⟨Z563,(R Z4038 u103 103),Z563,Z563⟩,(R u82 Z1316 82),Z2242,Z3317⟩,⟨⟨(R Z720 u94 94),Z4129,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1503,Z2365,Z3614⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3897,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z903 82),Z1887,Z2696⟩,⟨⟨(R u65 Z434 65),Z3975,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u55 Z1133 55),(R (R Z2116 u97 97) u121 121),Z2977⟩,⟨⟨Z614,Z4057,Z614,Z614⟩,(R Z1389 u95 95),Z2269,Z3399⟩,⟨⟨Z759,Z4150,Z759,Z759⟩,Z1623,(R u127 Z2420 127),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z788,(R u98 Z1739 98),(R Z2482 u128 128)⟩,⟨⟨Z300,(R Z3922 u87 87),Z300,Z300⟩,(R u18 Z971 18),(R u98 Z1944 98),Z2793⟩,⟨⟨(R Z510 u66 66),Z4000,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1224,(R u98 Z2163 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z648,Z4081,Z648,Z648⟩,Z1426,(R Z2323 u125 125),Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z810,(R (R Z1795 u97 97) u103 103),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3942,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1021,Z2020,(R u55 Z2829 55)⟩,⟨⟨Z542,(R Z4024 u87 87),Z542,Z542⟩,Z1264,Z2221,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z669,Z4115,Z669,Z669⟩,Z1464,Z2344,Z3572⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3864,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z2645 u119 119)⟩,⟨⟨Z404,Z3960,Z404,Z404⟩,(R u18 Z1093 18),Z2065,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z584,Z4042,Z584,Z584⟩,(R u82 Z1329 82),Z2254,Z3325⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1510,Z2370,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3901,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),(R u55 Z2703 55)⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u55 Z1142 55),(R u34 Z2125 34),Z3004⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1394,Z2273,Z3432⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,(R (R Z1631 u31 31) u64 64),Z2435,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3764,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z792,Z1746,(R Z2487 u128 128)⟩,⟨⟨Z307,(R Z3928 u103 103),Z307,Z307⟩,(R u18 Z983 18),Z1955,Z2804⟩,⟨⟨Z517,Z4009,Z517,Z517⟩,Z1228,Z2179,Z3101⟩,⟨⟨Z653,Z4101,Z653,Z653⟩,Z1430,(R Z2328 u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,(R u34 Z1803 34),Z2604⟩,⟨⟨Z363,Z3946,Z363,Z363⟩,Z1057,Z2029,(R u55 Z2863 55)⟩,⟨⟨Z546,(R Z4028 u87 87),Z546,Z546⟩,(R Z1286 u121 121),Z2226,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z694,Z4120,Z694,Z694⟩,(R (R Z1473 u31 31) u61 61),Z2356,Z3579⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2678⟩,⟨⟨(R u1 Z411 1),Z3964,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1108 82),(R u57 Z2080 57),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z596,Z4046,Z596,Z596⟩,Z1344,Z2258,Z3333⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4139,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1515,Z2376,Z3633⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3907,(R u65 Z238 65),(R u65 Z238 65)⟩,Z917,(R u34 Z1916 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R u34 Z2132 34),(R Z3013 u121 121)⟩,⟨⟨Z622,(R Z4067 u103 103),Z622,Z622⟩,Z1400,Z2294,Z3445⟩,⟨⟨(R Z776 u95 95),Z4160,(R Z776 u95 95),(R Z776 u95 95)⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2458 u47 47) u64 64),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,Z796,Z1763,(R (R Z2538 u97 97) u121 121)⟩,⟨⟨Z314,Z3933,Z314,Z314⟩,(R u82 Z998 82),(R u55 Z1970 55),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,(R Z1232 u87 87),(R (R Z2196 u47 47) u59 59),(R Z3118 u128 128)⟩,⟨⟨Z658,(R Z4106 u103 103),Z658,Z658⟩,Z1437,Z2332,Z3536⟩⟩,⟨⟨⟨Z158,Z3841,Z158,Z158⟩,Z818,(R u34 Z1813 34),Z2624⟩,⟨⟨Z382,Z3951,Z382,Z382⟩,(R Z1071 u87 87),Z2053,Z2878⟩,⟨⟨Z551,(R Z4033 u87 87),Z551,Z551⟩,(R u18 Z1297 18),Z2231,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z704,Z4125,Z704,Z704⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2361,Z3594⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3879,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z886 18),Z1866,Z2682⟩,⟨⟨(R u1 Z420 1),Z3970,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1121 82),Z2094,(R u57 Z2966 57)⟩,⟨⟨Z604,(R Z4053 u103 103),Z604,Z604⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3355⟩,⟨⟨Z751,Z4144,Z751,Z751⟩,Z1606,Z2380,Z3641⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3911,(R Z270 u2 2),(R Z270 u2 2)⟩,Z940,(R u34 Z1923 34),Z2753⟩,⟨⟨(R Z484 u2 2),Z3988,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1191,(R u98 Z2148 98),(R u127 Z3050 127)⟩,⟨⟨Z632,Z4071,Z632,Z632⟩,Z1407,(R (R Z2302 u47 47) u61 61),Z3460⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,(R u34 (R u1 Z1666 1) 34),Z2462,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3745,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z785,(R u98 Z1735 98),Z2470⟩,⟨⟨Z288,Z3918,Z288,Z288⟩,(R Z965 u87 87),(R u98 Z1938 98),Z2783⟩,⟨⟨Z498,Z3997,Z498,Z498⟩,Z1205,(R u98 Z2158 98),(R Z3068 u121 121)⟩,⟨⟨Z645,Z4077,Z645,Z645⟩,Z1423,Z2311,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,Z807,Z1792,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z328,Z3939,Z328,Z328⟩,(R u82 Z1009 82),Z2013,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z531,(R Z4020 u87 87),Z531,Z531⟩,(R u57 Z1251 57),Z2218,Z3177⟩,⟨⟨Z666,(R Z4112 u103 103),Z666,Z666⟩,Z1444,Z2341,Z3553⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,Z823,(R u98 Z1828 98),(R Z2641 u119 119)⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R u18 Z1083 18),(R Z2059 u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,(R u82 Z1322 82),Z2250,Z3318⟩,⟨⟨(R Z721 u94 94),Z4131,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1504,Z2367,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3898,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),Z1888,Z2697⟩,⟨⟨(R u65 Z437 65),Z3976,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1135,Z2117,Z2978⟩,⟨⟨Z615,Z4058,Z615,Z615⟩,(R Z1390 u95 95),Z2270,Z3412⟩,⟨⟨Z763,Z4151,Z763,Z763⟩,(R (R Z1628 u31 31) u64 64),(R u127 Z2424 127),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,Z789,(R u98 Z1740 98),(R Z2484 u128 128)⟩,⟨⟨Z302,Z3923,Z302,Z302⟩,(R u18 Z972 18),(R u98 Z1948 98),Z2794⟩,⟨⟨Z512,Z4005,Z512,Z512⟩,Z1225,Z2166,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,Z1427,(R Z2325 u125 125),Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,Z811,Z1799,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z3943 u87 87),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1023,Z2021,Z2859⟩,⟨⟨Z543,(R Z4025 u87 87),Z543,Z543⟩,Z1267,Z2222,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,(R (R Z1469 u31 31) u61 61),Z2345,Z3574⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z2646 u119 119)⟩,⟨⟨Z405,Z3961,Z405,Z405⟩,(R u18 Z1094 18),(R u57 Z2067 57),(R Z2911 u128 128)⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,(R u82 Z1334 82),Z2255,Z3327⟩,⟨⟨Z729,Z4135,Z729,Z729⟩,Z1512,Z2371,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3902,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z912 82),Z1905,Z2732⟩,⟨⟨(R u65 Z446 65),(R Z3981 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u55 Z1145 55),(R u34 Z2126 34),Z3007⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1395,Z2274,Z3434⟩,⟨⟨(R Z773 u95 95),Z4156,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1649,Z2450,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,Z793,Z1751,Z2488⟩,⟨⟨Z308,Z3929,Z308,Z308⟩,(R u18 Z984 18),(R u55 Z1961 55),Z2805⟩,⟨⟨Z518,Z4010,Z518,Z518⟩,(R Z1229 u87 87),(R (R Z2191 u47 47) u59 59),Z3106⟩,⟨⟨Z654,(R Z4103 u103 103),Z654,Z654⟩,Z1432,Z2329,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,(R u34 Z1810 34),(R u55 Z2606 55)⟩,⟨⟨Z372,Z3947,Z372,Z372⟩,Z1058,Z2031,(R u55 Z2865 55)⟩,⟨⟨Z547,(R Z4029 u87 87),Z547,Z547⟩,Z1288,Z2228,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,Z1490,Z2357,Z3589⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R u65 Z862 65) 82),Z1850,Z2679⟩,⟨⟨(R u1 Z414 1),Z3965,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1109 82),(R u57 Z2083 57),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z597,Z4048,Z597,Z597⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3337⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4140,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1516,Z2377,Z3635⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3908,(R u65 Z239 65),(R u65 Z239 65)⟩,Z922,(R u34 Z1917 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3985,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,(R u34 Z2135 34),(R Z3015 u121 121)⟩,⟨⟨Z628,Z4068,Z628,Z628⟩,Z1401,(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2459 u47 47) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,Z797,Z1764,(R (R Z2539 u97 97) u121 121)⟩,⟨⟨Z315,Z3934,Z315,Z315⟩,(R u82 Z999 82),(R u55 Z1974 55),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z524,Z4016,Z524,Z524⟩,(R Z1233 u87 87),Z2201,(R Z3119 u128 128)⟩,⟨⟨Z659,(R Z4107 u103 103),Z659,Z659⟩,Z1438,Z2333,Z3538⟩⟩,⟨⟨⟨Z159,Z3849,Z159,Z159⟩,Z819,(R u34 Z1814 34),Z2628⟩,⟨⟨Z389,Z3952,Z389,Z389⟩,(R Z1072 u87 87),Z2054,Z2897⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,(R u18 Z1299 18),Z2233,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z715,Z4126,Z715,Z715⟩,(R (R Z1499 u95 95) u125 125),Z2362,Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R Z900 u2 2) 18),Z1867,Z2690⟩,⟨⟨(R u1 Z423 1),Z3971,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1126 u94 94),Z2103,(R u57 Z2968 57)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1370,Z2266,Z3372⟩,⟨⟨Z752,Z4145,Z752,Z752⟩,Z1617,(R u127 Z2411 127),Z3642⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3913,(R Z272 u2 2),(R Z272 u2 2)⟩,Z951,(R u34 Z1924 34),Z2755⟩,⟨⟨Z486,(R Z3993 u103 103),Z486,Z486⟩,Z1192,(R u98 Z2151 98),(R u127 Z3051 127)⟩,⟨⟨Z633,Z4072,Z633,Z633⟩,Z1412,Z2304,Z3462⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2463,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,Z786,(R u98 Z1736 98),Z2474⟩,⟨⟨(R Z296 u66 66),Z3919,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z966 u87 87),(R u98 Z1942 98),Z2787⟩,⟨⟨(R Z507 u66 66),Z3998,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1222,(R u98 Z2160 98),Z3071⟩,⟨⟨Z646,Z4078,Z646,Z646⟩,Z1424,Z2315,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,(R (R Z1793 u97 97) u103 103),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u82 Z1010 82),Z2016,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z539,(R (R Z4022 u87 87) u103 103),Z539,Z539⟩,Z1256,Z2219,Z3196⟩,⟨⟨Z667,(R Z4113 u103 103),Z667,Z667⟩,Z1447,Z2342,Z3559⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,Z825,(R u98 Z1829 98),(R Z2642 u119 119)⟩,⟨⟨Z401,Z3957,Z401,Z401⟩,(R u18 Z1087 18),(R Z2060 u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R u82 Z1323 82),Z2252,Z3321⟩,⟨⟨(R Z722 u94 94),Z4132,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1508,Z2368,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3899,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z907 82),Z1898,Z2700⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u55 Z1136 55),(R u34 Z2119 34),Z2991⟩,⟨⟨Z616,Z4059,Z616,Z616⟩,(R Z1392 u95 95),Z2271,Z3417⟩,⟨⟨Z765,Z4152,Z765,Z765⟩,(R (R Z1629 u31 31) u64 64),(R u127 Z2427 127),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,Z790,(R u98 Z1742 98),(R Z2485 u128 128)⟩,⟨⟨Z304,Z3924,Z304,Z304⟩,(R u18 Z981 18),(R u98 Z1949 98),Z2795⟩,⟨⟨Z513,Z4006,Z513,Z513⟩,Z1226,Z2170,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z651,Z4095,Z651,Z651⟩,Z1428,(R Z2326 u125 125),Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,(R u34 Z1800 34),Z2594⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3944,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1025,Z2025,(R u55 Z2860 55)⟩,⟨⟨Z544,(R Z4026 u87 87),Z544,Z544⟩,Z1273,Z2223,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R (R Z1470 u31 31) u61 61),Z2349,Z3575⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2647⟩,⟨⟨Z406,Z3962,Z406,Z406⟩,(R u18 Z1095 18),(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨Z588,Z4044,Z588,Z588⟩,(R Z1337 u94 94),Z2256,Z3328⟩,⟨⟨Z735,Z4136,Z735,Z735⟩,Z1513,Z2374,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3903,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z914 82),(R u34 Z1906 34),Z2733⟩,⟨⟨(R u65 Z447 65),(R Z3982 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u55 Z1148 55),(R u34 Z2128 34),Z3010⟩,⟨⟨Z620,Z4064,Z620,Z620⟩,Z1398,Z2275,Z3437⟩,⟨⟨(R Z774 u95 95),Z4157,(R Z774 u95 95),(R Z774 u95 95)⟩,(R (R Z1653 u94 94) u95 95),Z2453,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,Z794,Z1753,(R u57 Z2499 57)⟩,⟨⟨Z309,Z3930,Z309,Z309⟩,(R u18 Z985 18),(R u55 Z1964 55),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,(R Z1230 u87 87),(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨⟨Z656,(R Z4104 u103 103),Z656,Z656⟩,Z1433,Z2330,Z3524⟩⟩,⟨⟨⟨Z139,Z3839,Z139,Z139⟩,Z816,(R u34 Z1811 34),(R u55 Z2613 55)⟩,⟨⟨Z377,(R Z3949 u103 103),Z377,Z377⟩,Z1069,Z2051,(R u55 Z2866 55)⟩,⟨⟨Z548,(R Z4030 u87 87),Z548,Z548⟩,(R u18 Z1293 18),Z2229,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z698,Z4123,Z698,Z698⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2358,Z3591⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3876,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 (R u65 Z864 65) 82),Z1852,Z2680⟩,⟨⟨(R u1 Z415 1),Z3966,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1114 82),Z2086,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z598,Z4049,Z598,Z598⟩,(R (R Z1364 u31 31) u59 59),Z2261,Z3339⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4141,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1519,Z2378,Z3637⟩⟩,⟨⟨⟨Z244,Z3909,Z244,Z244⟩,Z934,(R u34 Z1918 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,Z1187,(R u34 Z2137 34),(R Z3016 u121 121)⟩,⟨⟨Z630,Z4069,Z630,Z630⟩,Z1403,(R (R Z2299 u47 47) u61 61),Z3456⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,(R (R Z1657 u95 95) u128 128),(R (R Z2460 u47 47) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,Z804,Z1769,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z317,Z3935,Z317,Z317⟩,(R u82 Z1000 82),(R u55 Z1977 55),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z525,(R Z4017 u87 87),Z525,Z525⟩,Z1234,Z2203,(R Z3120 u128 128)⟩,⟨⟨Z660,(R Z4108 u103 103),Z660,Z660⟩,Z1439,Z2335,Z3542⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3854,(R Z164 u2 2),(R Z164 u2 2)⟩,Z820,(R u34 Z1815 34),Z2629⟩,⟨⟨Z396,Z3953,Z396,Z396⟩,Z1076,Z2055,Z2898⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,(R u18 Z1303 18),Z2235,(R u127 Z3258 127)⟩,⟨⟨(R Z718 u94 94),Z4127,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1501,Z2363,Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3895,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z901 82),Z1875,Z2691⟩,⟨⟨(R u1 Z424 1),Z3972,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1130,(R (R Z2114 u97 97) u121 121),(R u57 Z2969 57)⟩,⟨⟨Z612,Z4055,Z612,Z612⟩,Z1375,Z2267,Z3375⟩,⟨⟨Z754,Z4146,Z754,Z754⟩,Z1618,(R u127 Z2414 127),Z3644⟩⟩,⟨⟨⟨Z275,Z3914,Z275,Z275⟩,Z952,(R u98 Z1932 98),Z2776⟩,⟨⟨Z488,(R Z3994 u103 103),Z488,Z488⟩,Z1196,(R u98 Z2152 98),(R u127 Z3061 127)⟩,⟨⟨Z634,Z4073,Z634,Z634⟩,Z1413,Z2306,Z3463⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z2465,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,(R u98 Z1737 98),Z2476⟩,⟨⟨(R Z298 u66 66),Z3921,(R Z298 u66 66),(R Z298 u66 66)⟩,Z970,(R u98 Z1943 98),Z2788⟩,⟨⟨(R Z509 u66 66),Z3999,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1223,(R u98 Z2161 98),Z3087⟩,⟨⟨Z647,(R Z4079 u103 103),Z647,Z647⟩,Z1425,Z2317,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,Z809,(R (R Z1794 u97 97) u103 103),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3941,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u82 Z1011 82),Z2019,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z541,(R Z4023 u87 87),Z541,Z541⟩,Z1262,Z2220,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,Z1453,Z2343,Z3560⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,Z827,(R u98 Z1836 98),(R Z2643 u119 119)⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u18 Z1089 18),Z2064,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z571,Z4041,Z571,Z571⟩,(R u82 Z1328 82),Z2253,Z3323⟩,⟨⟨(R Z723 u94 94),Z4133,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1509,Z2369,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3900 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z909 82),(R (R Z1900 u97 97) u103 103),(R u55 Z2701 55)⟩,⟨⟨(R u65 Z441 65),Z3979,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u55 Z1139 55),(R u34 Z2122 34),Z3003⟩,⟨⟨Z617,Z4060,Z617,Z617⟩,(R Z1393 u95 95),Z2272,Z3420⟩,⟨⟨(R Z771 u95 95),Z4153,(R Z771 u95 95),(R Z771 u95 95)⟩,(R (R Z1630 u31 31) u64 64),(R Z2430 u103 103),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2486 u128 128)⟩,⟨⟨Z305,Z3925,Z305,Z305⟩,(R u18 Z982 18),(R u98 Z1950 98),Z2802⟩,⟨⟨Z516,Z4008,Z516,Z516⟩,Z1227,Z2174,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,Z1429,(R Z2327 u125 125),Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,Z813,(R u34 Z1802 34),(R u55 Z2595 55)⟩,⟨⟨Z353,Z3945,Z353,Z353⟩,Z1046,Z2026,(R u55 Z2862 55)⟩,⟨⟨Z545,(R Z4027 u87 87),Z545,Z545⟩,(R Z1285 u121 121),Z2224,Z3220⟩,⟨⟨Z681,Z4118,Z681,Z681⟩,(R (R Z1471 u31 31) u61 61),Z2351,Z3578⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2670⟩,⟨⟨(R u1 Z408 1),(R Z3963 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1103 82),(R u57 Z2076 57),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z590,Z4045,Z590,Z590⟩,Z1341,Z2257,Z3331⟩,⟨⟨(R Z746 u47 47),Z4137,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1514,Z2375,Z3632⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3906 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z2736⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1150 u31 31),(R u34 Z2131 34),(R Z3012 u121 121)⟩,⟨⟨Z621,Z4065,Z621,Z621⟩,Z1399,Z2276,Z3439⟩,⟨⟨(R Z775 u95 95),Z4158,(R Z775 u95 95),(R Z775 u95 95)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2456 u47 47) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,Z795,Z1755,Z2511⟩,⟨⟨Z310,Z3931,Z310,Z310⟩,(R u82 Z997 82),(R u55 Z1968 55),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,(R Z1231 u87 87),(R (R Z2195 u47 47) u59 59),Z3112⟩,⟨⟨Z657,(R Z4105 u103 103),Z657,Z657⟩,Z1436,Z2331,Z3525⟩⟩,⟨⟨⟨Z146,Z3840,Z146,Z146⟩,Z817,(R u34 Z1812 34),Z2622⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,(R Z1070 u87 87),Z2052,(R u55 Z2869 55)⟩,⟨⟨Z550,(R Z4032 u87 87),Z550,Z550⟩,(R u18 Z1296 18),Z2230,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2359,Z3593⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R u65 Z866 65) 82),Z1854,Z2681⟩,⟨⟨(R u1 Z417 1),(R Z3969 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),Z2091,Z2965⟩,⟨⟨Z603,Z4050,Z603,Z603⟩,(R (R Z1366 u31 31) u59 59),Z2262,Z3341⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4142,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1520,Z2379,Z3639⟩⟩,⟨⟨⟨Z261,Z3910,Z261,Z261⟩,Z935,(R u34 Z1922 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z483 u2 2),Z3987,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1190,(R u98 Z2145 98),(R u127 Z3049 127)⟩,⟨⟨Z631,Z4070,Z631,Z631⟩,Z1404,(R (R Z2300 u47 47) u61 61),Z3458⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,(R u34 (R u1 Z1663 1) 34),(R Z2461 u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,Z805,Z1780,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z318,Z3936,Z318,Z318⟩,(R u82 Z1007 82),(R Z1980 u47 47),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z529,(R Z4018 u87 87),Z529,Z529⟩,Z1235,Z2214,(R Z3122 u128 128)⟩,⟨⟨Z663,(R Z4109 u103 103),Z663,Z663⟩,Z1440,Z2337,Z3543⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,Z821,(R u98 Z1826 98),Z2630⟩,⟨⟨Z398,Z3954,Z398,Z398⟩,(R u18 Z1077 18),Z2056,Z2901⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,(R u18 Z1305 18),Z2240,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,Z1502,Z2364,Z3613⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3896,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z902 82),Z1886,Z2693⟩,⟨⟨(R u1 Z426 1),Z3974,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1132,(R (R Z2115 u97 97) u121 121),(R u57 Z2971 57)⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,Z1381,Z2268,Z3395⟩,⟨⟨Z757,Z4149,Z757,Z757⟩,Z1620,(R u127 Z2418 127),Z3651⟩⟩,⟨⟨⟨Z282,Z3916,Z282,Z282⟩,Z963,(R u98 Z1936 98),Z2781⟩,⟨⟨Z489,Z3995,Z489,Z489⟩,Z1199,(R u98 Z2154 98),(R u127 Z3062 127)⟩,⟨⟨Z638,Z4074,Z638,Z638⟩,Z1414,Z2307,Z3464⟩,⟨Z783,(R u34 Z1719 34),Z2466,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
