import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2517773 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3391851) (lf 141838208024582) (lf 141838208024582)) (lf 127005875298439) (lf 58829979623499) (lf 1612345848116297798)) (node (node (lf 97316510998665) (lf 131951596797976) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 53331750363153) (lf 1080994218401956012)) (node (node (lf 118209782210711) (lf 128656685744206) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 12617996333166656897046) (lf 25636356158)) (node (lf 18144022454287) (lf 139100905971869) (lf 68725987057755) (lf 3211577))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 129207314768011) (lf 66527500754985)) (node (node (lf 3422773267) (lf 100066161770526) (lf 3422773267) (lf 3422773267)) (lf 62125695688749) (lf 132506252353681) (lf 7852548179)) (node (node (lf 119307817394327) (lf 138553095848026) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 66526963769431) (lf 3416479)) (node (lf 18144022470681) (lf 1745097) (lf 139103322218715) (lf 3211591))) (node (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (lf 10994736874783114616842) (lf 14832771277) (lf 59930565173323)) (node (node (lf 117108525703317) (lf 113261912113206) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 118211795902611) (lf 13724936103172250435636)) (node (lf 50029725442067) (lf 136901614280857) (lf 123709622509769) (lf 3408159)) (node (lf 88521223381137) (lf 113812943986823) (lf 6510338127) (lf 3473751))) (node (node (node (lf 918828892453707914) (lf 126453501706256) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 114363102478534) (lf 62129722712109)) (node (node (lf 47832446984199) (lf 131953878499386) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 14564368595) (lf 1121530463204868280)) (node (lf 51131384602653) (lf 103366643826858) (lf 51133398212635) (lf 3244331)) (node (lf 56628540153895) (lf 5436416009) (lf 12986944728738332016672) (lf 3440993)))) (node (node (node (node (lf 9799024774) (lf 3178861) (lf 9799024774) (lf 9799024774)) (lf 1035927981531652230) (lf 58829979607051) (lf 128108608643271)) (node (node (lf 792721505079361672) (lf 100066027552796) (lf 792721505079361672) (lf 792721505079361672)) (lf 25841409253391) (lf 132505178595533) (lf 62129722695729)) (node (node (lf 7896026205551489900690) (lf 119861129461846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11437260579666835947558) (lf 119311441649815) (lf 2040049)) (node (lf 34636696870927) (lf 1135011022429847708) (lf 68725718605901) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3342709) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 1679437) (lf 13282196222757367775272)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 11216124826914660876304) (lf 8855446076609772716176) (lf 203417436569682)) (node (node (lf 119307280490633) (lf 136354475212896) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136309) (lf 66526963769429) (lf 3547567)) (node (lf 53328528793625) (lf 47834058006599) (lf 139103053766861) (lf 3342667))) (node (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 14832738445) (lf 1630362445917274154)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 117661972979858) (lf 136355885252788)) (node (lf 50029859659795) (lf 1116994424494424216) (lf 119311441666201) (lf 3522847)) (node (lf 1008894837821505688) (lf 118211393151111) (lf 6376087583) (lf 3211609))) (node (node (node (lf 25840603766799) (lf 138548129792016) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 13893189830) (lf 68727060930605)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (lf 4094107701) (lf 14832836821) (lf 68727329235005)) (node (lf 121508719763613) (lf 12550815914) (lf 12765570287955624935450) (lf 3440943)) (node (lf 56628540137479) (lf 15638012103) (lf 15101272225) (lf 3162467)))) (node (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 129206509478091) (lf 127558852821158)) (node (node (lf 936845490254913672) (lf 117658213859356) (lf 936845490254913672) (lf 936845490254913672)) (lf 11142112670088899641358) (lf 114912858284177) (lf 1657386792259289136)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 118761685926038) (lf 3162371)) (node (lf 86441664369572614550765582) (lf 4228341791) (lf 68725987057741) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 6241787981) (lf 132506789404841)) (node (node (lf 14161436819) (lf 128653464518686) (lf 14161436819) (lf 14161436819)) (lf 132503030849705) (lf 6107603027) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 53332287234073) (lf 3277079)) (node (lf 53328528744465) (lf 47834057990151) (lf 123709890863261) (lf 3457359))) (node (node (node (lf 111062084059275) (lf 85771570872336) (lf 111062084059275) (lf 111062084059275)) (lf 129205167055019) (lf 44535523139599) (lf 129758144512202)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 5973385299) (lf 66528305946681)) (node (lf 50031738707987) (lf 33539064422427) (lf 123709622395033) (lf 3227941)) (node (lf 160532187676712) (lf 1035941177416278150) (lf 1843297) (lf 3473755))) (node (node (node (lf 43432789794827) (lf 102264782405656) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 53331750412361) (lf 13429788193594314162220)) (node (node (lf 100615582834823) (lf 1917034) (lf 100615582834823) (lf 100615582834823)) (lf 12685058227) (lf 16443416725) (lf 1711436585126035516)) (node (lf 846764701413179532) (lf 33539064438813) (lf 120960977617098) (lf 3244337)) (node (lf 100617059377319) (lf 14027399305) (lf 7181492323) (lf 3359079)))) (node (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 129206375243915) (lf 66528037642343)) (node (node (lf 1812111379) (lf 128653330300956) (lf 1812111379) (lf 1812111379)) (lf 11812593834) (lf 123709085556881) (lf 16175145137)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 1777753) (lf 3260675)) (node (lf 1310879) (lf 630857) (lf 105180088500219139439820828) (lf 3260741))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 14027432139) (lf 136904835670185)) (node (node (lf 117108257235091) (lf 100067235512366) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328744) (lf 5839151123) (lf 8389566549)) (node (node (lf 17044376608779) (lf 138554169589866) (lf 17044376608779) (lf 17044376608779)) (lf 136901614297269) (lf 103972048137830297449857048) (lf 3277083)) (node (lf 123705863954589) (lf 12027736546106405347334) (lf 9298154428528259072156) (lf 3342675))) (node (node (node (lf 112710479093899) (lf 1179664) (lf 112710479093899) (lf 112710479093899)) (lf 1053937981860438154) (lf 12322848423588720623630) (lf 129207784521898)) (node (node (lf 47832446984211) (lf 119859250413626) (lf 47832446984211) (lf 47832446984211)) (lf 102816485367955) (lf 7852466261) (lf 1693419987324829752)) (node (lf 1286173) (lf 11584834534455803985946) (lf 8265118743802991411352) (lf 3211559)) (node (lf 12081004712) (lf 5973286983) (lf 53332287299617) (lf 3342685))) (node (node (node (lf 43433863536647) (lf 119856968712216) (lf 43433863536647) (lf 43433863536647)) (lf 12684992653) (lf 53331750412305) (lf 139104127639757)) (node (node (lf 118208171532435) (lf 117661569302606) (lf 118208171532435) (lf 118208171532435)) (lf 12416622741) (lf 48934106587159) (lf 139104664395965)) (node (lf 990895282651824268) (lf 139100906021045) (lf 14698561738) (lf 3408183)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 1892455) (lf 3211625))))) (node (node (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (lf 819750800968704134) (lf 58829979639883) (lf 1612345848116297766)) (node (node (lf 114908697043081) (lf 136349643374616) (lf 114908697043081) (lf 114908697043081)) (lf 26941189349415) (lf 62128917192721) (lf 1135037413930401964)) (node (node (lf 118209782145159) (lf 131955220676686) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796951) (lf 12617996333166656798742) (lf 2072825)) (node (lf 18144022421519) (lf 139100905906333) (lf 53332555816989) (lf 3277113))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 981897982156300426) (lf 66528037642313)) (node (node (lf 5570256915) (lf 102265185058846) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 8855446076609906966728) (lf 7852548147)) (node (node (lf 101715094462601) (lf 126458870415456) (lf 101715094462601) (lf 101715094462601)) (lf 100617260679318) (lf 53332287348761) (lf 3449251)) (node (lf 18144022470673) (lf 1745101) (lf 123709890977949) (lf 3342663))) (node (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (lf 10994736881380184383498) (lf 15906513101) (lf 59930564976683)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 32439284441139) (lf 120410819158163) (lf 136905641074869)) (node (lf 32437539397643) (lf 136901614182553) (lf 136904298930391) (lf 3440927)) (node (lf 123705863938201) (lf 127008023060679) (lf 6510338079) (lf 3490135))) (node (node (node (lf 918828892453732493) (lf 128652524994576) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315234859) (lf 114363102478534) (lf 68726792478797)) (node (node (lf 84023517546404981246148614) (lf 136351925076026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639475) (lf 14832804051) (lf 2072701)) (node (lf 85837127663781805736280084) (lf 12617998514) (lf 50033349713947) (lf 3309867)) (node (lf 30239724199943) (lf 7047159881) (lf 15101305041) (lf 3490145)))) (node (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 12175328513094859710474) (lf 128108608413863)) (node (node (lf 936836693155217544) (lf 102265050841116) (lf 936836693155217544) (lf 936836693155217544)) (lf 34637770711055) (lf 114912858316945) (lf 1657386792527921232)) (node (node (lf 7896026202252887867526) (lf 123159664394326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579666835947542) (lf 118211661586583) (lf 2040033)) (node (lf 34636696838159) (lf 1135011022027194524) (lf 68725718605853) (lf 3506491))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 5436448843) (lf 13282196226605859799080)) (node (node (lf 14161191059) (lf 119857371365406) (lf 14161191059) (lf 14161191059)) (lf 97318524526737) (lf 1728595) (lf 203417436569650)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 53332287332377) (lf 3383707)) (node (lf 53328528793617) (lf 56630151028807) (lf 121510733389981) (lf 3359055))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 15906480269) (lf 1630361895557480490)) (node (node (lf 17044108140563) (lf 128655075131446) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 119860996235410) (lf 138554908508340)) (node (lf 32437673615371) (lf 1531963) (lf 136903762043033) (lf 3277089)) (node (lf 1008894837821505680) (lf 127007486173319) (lf 6376054863) (lf 3359067))) (node (node (node (lf 43432789811215) (lf 85772107743256) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 1712209) (lf 68726792233005)) (node (node (lf 87421443301511) (lf 1785946) (lf 87421443301511) (lf 87421443301511)) (lf 7852204085) (lf 14564368533) (lf 1711436585663037532)) (node (lf 121506572181645) (lf 1548349) (lf 12765570287405265141786) (lf 3457327)) (node (lf 10846928735012546469894) (lf 13490512009) (lf 15101206689) (lf 3228003)))) (node (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 113813212455051) (lf 127558852591782)) (node (node (lf 7674638256168252833928) (lf 119857237147676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11142112669538808283150) (lf 132506252353743) (lf 16175177937)) (node (node (lf 48932092846103) (lf 136353804124246) (lf 48932092846103) (lf 48932092846103)) (lf 101717107957911) (lf 972895731106496662) (lf 3187075)) (node (lf 86441664369572064459407374) (lf 4228309039) (lf 53332555702301) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 7315529805) (lf 136904835915977)) (node (node (lf 945853788350218387) (lf 131951999451166) (lf 945853788350218387) (lf 945853788350218387)) (lf 132503030849681) (lf 5704933395) (lf 8389599349)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11511025036863824265240) (lf 66526963769369) (lf 3326231)) (node (lf 10625756950164750401552) (lf 56630151012359) (lf 139103053717661) (lf 3490127))) (node (node (node (lf 86321394720907) (lf 86871082516496) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 44535523106831) (lf 129758144512170)) (node (node (lf 47832447000599) (lf 1523770) (lf 47832447000599) (lf 47832447000599)) (lf 11289668611578937106450) (lf 6241820755) (lf 1693419988130267224)) (node (lf 50031738707979) (lf 32439015923739) (lf 136904298930329) (lf 3309861)) (node (lf 1417385) (lf 1035945575462789254) (lf 53332555800657) (lf 3490139))) (node (node (node (lf 43433863536651) (lf 1245208) (lf 43433863536651) (lf 43433863536651)) (lf 12685025453) (lf 62127843434569) (lf 139104396091627)) (node (node (lf 118207768879239) (lf 1966192) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 9003002018649834406036) (lf 16980549853)) (node (lf 990879889489035404) (lf 68723570860077) (lf 14765744338) (lf 3277107)) (node (lf 96218610196615) (lf 15638143177) (lf 194620672491619) (lf 3424615)))) (node (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 11812593830) (lf 132505178579089) (lf 132506789224625)) (node (node (lf 84122774184073) (lf 128657491050586) (lf 84122774184073) (lf 84122774184073)) (lf 101167352135846) (lf 53332287348821) (lf 3293443)) (node (lf 10738720918) (lf 696397) (lf 105181121517887267174711324) (lf 3293509))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 14832738507) (lf 1080992019110232232)) (node (node (lf 117108525670547) (lf 1425454) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 6107586579) (lf 8389566517)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 101717107875993) (lf 123709622509781) (lf 3326235)) (node (lf 88521357598865) (lf 12027736550504451858438) (lf 9298167940976408625308) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 113259361976336) (lf 95118293082253) (lf 95118293082253)) (lf 1053944578930204810) (lf 12322848423588720590862) (lf 1941613)) (node (node (lf 30238650327047) (lf 123157785346106) (lf 30238650327047) (lf 30238650327047)) (lf 102816619585683) (lf 7852499029) (lf 16712016089)) (node (lf 33537319477275) (lf 11584834533905444192282) (lf 9150593986187708924056) (lf 3309863)) (node (lf 1368103) (lf 7047028807) (lf 12986944728738600517712) (lf 3318163))) (node (node (node (lf 43433863667727) (lf 123155503644696) (lf 43433863667727) (lf 43433863667727)) (lf 15906349229) (lf 62127843434513) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 119860592590926) (lf 118209782145171) (lf 118209782145171)) (lf 12685058197) (lf 48934106488855) (lf 139104127525053)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 1810525) (lf 3424567)) (node (lf 100617059360903) (lf 1663051) (lf 57731273482311) (lf 3309929))))) (node (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 50033081278475) (lf 1612345848116068390)) (node (node (lf 97317584773261) (lf 138548666662936) (lf 97317584773261) (lf 97317584773261)) (lf 26941189349391) (lf 101553901350691461298487368) (lf 1135039063399170220)) (node (node (lf 6715326495144419672198) (lf 136353267253326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 12617996332616565440534) (lf 2072817)) (node (lf 17044242358287) (lf 1135011022429913260) (lf 68725718605909) (lf 3309881))) (node (node (node (lf 891803995751907463) (lf 3473779) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637815465) (lf 1053955576194228362) (lf 66528037642281)) (node (node (lf 5570453523) (lf 1294366) (lf 5570453523) (lf 5570453523)) (lf 62125695688721) (lf 8265082710607389065360) (lf 7852417075)) (node (node (lf 119307280507017) (lf 128657893703776) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 66526426882121) (lf 3482023)) (node (lf 53328528793629) (lf 14228750536) (lf 139103053766869) (lf 3162443))) (node (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 14027432077) (lf 1630362445917470794)) (node (node (lf 954862087250813074) (lf 119858981978166) (lf 954862087250813074) (lf 954862087250813074)) (lf 3691421747) (lf 120410953375891) (lf 138555110105300)) (node (lf 50031738724379) (lf 833265998702641304) (lf 123709622509721) (lf 3473695)) (node (lf 123705863938193) (lf 118210990497927) (lf 6376087639) (lf 3539287))) (node (node (node (lf 17043571204107) (lf 131951059927056) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 13960339658) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 4094074931) (lf 16443416787) (lf 68727329366109)) (node (lf 85837127663781805736280076) (lf 12617998506) (lf 12765570287955625001034) (lf 3326251)) (node (lf 56628540203047) (lf 14027399367) (lf 15101304993) (lf 3514795)))) (node (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 12175328519691929477130) (lf 127008828350631)) (node (node (lf 936845489248239752) (lf 1277980) (lf 936845489248239752) (lf 936845489248239752)) (lf 11142112670088899674150) (lf 123709085573321) (lf 1657386792527921200)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579666835849238) (lf 118761685926086) (lf 1974497)) (node (lf 86441664369572614550798358) (lf 4228341815) (lf 68725987057749) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 6241755211) (lf 136905372803303)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 50033618231379) (lf 203417436438578)) (node (node (lf 7969714099905612644488) (lf 128658296356966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 66526426865689) (lf 3162383)) (node (lf 53328528777241) (lf 56630687899719) (lf 139103053766813) (lf 3408207))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 8707854109071898132620) (lf 130307900137643)) (node (node (lf 17044108140551) (lf 131953610063926) (lf 17044108140551) (lf 17044108140551)) (lf 3959873587) (lf 119861130453138) (lf 2039929)) (node (lf 50029859659787) (lf 33539064487979) (lf 123709622493337) (lf 3178789)) (node (lf 1008894837821472912) (lf 127008023044231) (lf 6376054815) (lf 3391835))) (node (node (node (lf 43433863553039) (lf 86871619387416) (lf 43433863553039) (lf 43433863553039)) (lf 12684992683) (lf 53331750412365) (lf 13429734148749316948012)) (node (node (lf 100615985504407) (lf 1835104) (lf 100615985504407) (lf 100615985504407)) (lf 7852236853) (lf 16443482325) (lf 1711436585663037500)) (node (lf 121508719730837) (lf 33539064504349) (lf 121510733439179) (lf 3506479)) (node (lf 10847144907794660253702) (lf 14564335817) (lf 1013430876934635680) (lf 3309923)))) (node (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 129207314784459) (lf 127008761233574)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 123709085573265) (lf 16175177905)) (node (node (lf 48932092911641) (lf 138552827412566) (lf 48932092911641) (lf 48932092911641)) (lf 101717107859607) (lf 118761685827734) (lf 3195139)) (node (lf 10738720918) (lf 4228309023) (lf 68725987057693) (lf 3195205))) (node (node (node (lf 900803498022609030) (lf 3539321) (lf 900803498022609030) (lf 900803498022609030)) (lf 58827831877675) (lf 5436448781) (lf 136904835915945)) (node (node (lf 86321931657363) (lf 136350046027806) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 6107619411) (lf 8121131093)) (node (node (lf 7969822190145161560200) (lf 131957099724906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511308765289616048152) (lf 66526426767385) (lf 3522841)) (node (lf 88521357631641) (lf 56630687883271) (lf 139103053652125) (lf 3211601))) (node (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (lf 129205167022219) (lf 43435743043599) (lf 1062978719843958954)) (node (node (lf 30238650327059) (lf 113262180548666) (lf 30238650327059) (lf 30238650327059)) (lf 102816619602099) (lf 7852433491) (lf 1693419988130267192)) (node (lf 85232590831888008332066826) (lf 11584834534455804051498) (lf 136903761928345) (lf 3326245)) (node (lf 1482921) (lf 1646665) (lf 53332555800609) (lf 3539291))) (node (node (node (lf 25840603750407) (lf 113259898847256) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 44535523123217) (lf 132507057873101)) (node (node (lf 118209782161559) (lf 2031736) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 1761367) (lf 16980484317)) (node (lf 990895282853224596) (lf 68723570860061) (lf 14765744330) (lf 3326259)) (node (lf 127005338443943) (lf 14564270217) (lf 1884387) (lf 3457383)))) (node (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 120410416439435) (lf 62129454243881)) (node (node (lf 3422740499) (lf 136349911810076) (lf 3422740499) (lf 3422740499)) (lf 11745444006) (lf 123709085524113) (lf 16174948529)) (node (node (lf 119307280507029) (lf 131956025983066) (lf 119307280507029) (lf 119307280507029)) (lf 101167352135830) (lf 66526426882133) (lf 3326211)) (node (lf 1302678) (lf 178126521466952) (lf 123709890978005) (lf 3342661))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 15906480331) (lf 1117024664621220008)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026295952) (lf 12470404365078758055954) (lf 68727597867093)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297257) (lf 136903762043093) (lf 3490077)) (node (lf 123705863954585) (lf 118211393167559) (lf 6510338139) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 119856431841296) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 12322848423038629232654) (lf 68727060930667)) (node (node (lf 47830836371463) (lf 126456320278586) (lf 47830836371463) (lf 47830836371463)) (lf 100067639189650) (lf 6241820693) (lf 16712016057)) (node (lf 51129505521691) (lf 103916399648939) (lf 1794139) (lf 3326247)) (node (lf 30239724216359) (lf 5973352521) (lf 12986944728738600517664) (lf 3375457))) (node (node (node (lf 81605370723237347941498886) (lf 126454038577176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218125) (lf 62128917192781) (lf 130307900154029)) (node (node (lf 100615985488007) (lf 123159127523406) (lf 100615985488007) (lf 100615985488007)) (lf 16443220149) (lf 47834326425623) (lf 1139544861982818492)) (node (lf 1302559) (lf 139100906021037) (lf 53332555817045) (lf 3506487)) (node (lf 127005875364007) (lf 50033081294923) (lf 57731273482279) (lf 3342697))))) (node (node (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (lf 1035927981128999046) (lf 58829174300683) (lf 1612345298024710182)) (node (node (lf 114910844690577) (lf 86871887822876) (lf 114910844690577) (lf 114910844690577)) (lf 26941189316623) (lf 123709085573325) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 138552290541646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 119311441748119) (lf 2072801)) (node (lf 34636696870935) (lf 1135011022429913244) (lf 51133398294557) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 3506547) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 1053962173263995018) (lf 13282160193960348811304)) (node (node (lf 10134659219) (lf 113260301500446) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 8855378520966094717072) (lf 6644457523)) (node (node (lf 101715094446217) (lf 131956428636256) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813337) (lf 66526426882073) (lf 3514795)) (node (lf 18144022437905) (lf 1630279) (lf 121510733455517) (lf 3244363))) (node (node (node (lf 5033385995) (lf 3441023) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 15906611405) (lf 1630362445917470762)) (node (node (lf 954862087519248530) (lf 123157516910646) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 119861130461395) (lf 138555110105268)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 136903762043081) (lf 3490079)) (node (lf 123705863905425) (lf 127008023109831) (lf 6376087631) (lf 3178841))) (node (node (node (lf 43431850270727) (lf 136349106503696) (lf 43431850270727) (lf 43431850270727)) (lf 7315267629) (lf 13960339654) (lf 68727060930637)) (node (node (lf 100615582834835) (lf 1687630) (lf 100615582834835) (lf 100615582834835)) (lf 7852171315) (lf 14295916693) (lf 68727329366077)) (node (lf 121506840682637) (lf 103366643826858) (lf 12765570287955625000986) (lf 3359023)) (node (lf 56628003266567) (lf 14564270279) (lf 15101272273) (lf 3539297)))) (node (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 120410416455883) (lf 127558852821190)) (node (node (lf 936845490254913676) (lf 113260167282716) (lf 936845490254913676) (lf 936845490254913676)) (lf 11142112670088899674126) (lf 132505178595529) (lf 1657386792527724592)) (node (node (lf 7896026205551422750854) (lf 128657222615126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579116744491030) (lf 972895731106496662) (lf 138555110064352)) (node (lf 86441664369572614550798350) (lf 4228341807) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 7315497035) (lf 132506789404873)) (node (node (lf 14161207443) (lf 126454441230366) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 5839167571) (lf 203416228479026)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 66526963769417) (lf 3244303)) (node (lf 53328528777233) (lf 56630687948871) (lf 123709890928797) (lf 3440975))) (node (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 1695823) (lf 129207851638955)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 1744981) (lf 66528306077785)) (node (lf 50031738740763) (lf 33539064487963) (lf 136903762026649) (lf 3195173)) (node (lf 1008894837687255184) (lf 963883583378350214) (lf 6375989279) (lf 3440987))) (node (node (node (lf 25840603750411) (lf 100065759117336) (lf 25840603750411) (lf 25840603750411)) (lf 11611234445) (lf 62127843434573) (lf 13429788191944845393964)) (node (node (lf 118208171548823) (lf 1884262) (lf 118208171548823) (lf 118208171548823)) (lf 12416622771) (lf 14832803989) (lf 1711436585662906428)) (node (lf 121508719730829) (lf 68723570860085) (lf 120960977617098) (lf 3522863)) (node (lf 10847144912192706764806) (lf 15638077641) (lf 1859683) (lf 3342691)))) (node (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 120410282221707) (lf 1908841)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 96768768688294) (lf 132505178595473) (lf 132507057660081)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617327796375) (lf 118211594469526) (lf 3227907)) (node (lf 10738720918) (lf 4228243487) (lf 68725718556701) (lf 3227973))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 7315628109) (lf 132506789159081)) (node (node (lf 99516071190675) (lf 138549069316126) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 50033618214931) (lf 8121131061)) (node (node (lf 17044376608787) (lf 136355146301546) (lf 17044376608787) (lf 17044376608787)) (lf 101717107974297) (lf 103972048106303450790821912) (lf 3244315)) (node (lf 88521357631633) (lf 12027664488512367419398) (lf 9298167940976811344076) (lf 3162451))) (node (node (node (lf 112709673787531) (lf 102264245534736) (lf 112709673787531) (lf 112709673787531)) (lf 837765199746654346) (lf 12322848423588720623686) (lf 129758144315562)) (node (node (lf 47830836371475) (lf 117660227125306) (lf 47830836371475) (lf 47830836371475)) (lf 100617462112403) (lf 6241853525) (lf 1693419988130136120)) (node (lf 85232590957988797898440714) (lf 11584834534455804051482) (lf 9150593986187843240136) (lf 3162407)) (node (lf 1482925) (lf 5436416071) (lf 53332555735073) (lf 3244381))) (node (node (node (lf 43432789794823) (lf 117657945423896) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 100615985488019) (lf 2064508) (lf 100615985488019) (lf 100615985488019)) (lf 12685090997) (lf 48934106587207) (lf 16980484285)) (node (lf 990895282853224588) (lf 103916399665309) (lf 120960977617098) (lf 3359031)) (node (lf 100616656707719) (lf 15638012041) (lf 1917155) (lf 3178857)))) (node (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 129206509461643) (lf 66527500755017)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 101715631349911) (lf 136354072559706) (lf 101715631349911) (lf 101715631349911)) (lf 828762948696850582) (lf 53332287348809) (lf 3350935)) (node (lf 1318945) (lf 1679561) (lf 123709890977997) (lf 3162439))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 10994520702001000833034) (lf 13758980237) (lf 1925227)) (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 1080961228892078224) (lf 120410953392339) (lf 68727597867061)) (node (node (lf 32437539397651) (lf 138555109113976) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297241) (lf 119311441764505) (lf 3359007)) (node (lf 123705863954577) (lf 127007486189767) (lf 6510338135) (lf 3424599))) (node (node (node (lf 918828891648401546) (lf 123154966773776) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 114912858300615) (lf 62129722712141)) (node (node (lf 47832447049751) (lf 128655343566906) (lf 47832447049751) (lf 47832447049751)) (lf 102266662445202) (lf 7852433429) (lf 136904835801273)) (node (lf 51131384569883) (lf 103366643826858) (lf 51133398278171) (lf 3162411)) (node (lf 56628003282983) (lf 7047094345) (lf 12986944728738600452128) (lf 3408225))) (node (node (node (lf 1187857) (lf 128653061865496) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 62128917192777) (lf 1135039063399416012)) (node (node (lf 118208171532423) (lf 126457662455886) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 778303)) (node (lf 18144022454295) (lf 139100906021021) (lf 53332555817037) (lf 3522871)) (node (lf 127005338427527) (lf 58829174317131) (lf 57731273252903) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x250642c82a51175 0x250e23b85c108ad 0x11924a2c3ed0749 0x14324a3c46907ca) (w 0x25043484949874e 0x2536034828e9297 0x1cfa3f8c8430fe1 0x20cc3b4473f9086)) (q (w 0x248c30c89288ed3 0x2546299887c929f 0x24ec49385331101 0x2556245846492a7) (w 0x254649889511245 0x20524abc8331061 0x1a4440ac8311066 0x256e0a788da92b3))) (q (q (w 0x1d9a4aec5490749 0x20cc3f047679086 0x1784418c83112bf 0x1b4a4b1c6d712c3) (w 0x1cfc3ee49658c32 0x1c024b4c19112cf 0x20b24b5c72b1082 0x210c3ee496d9086)) (q (w 0x25c6421884092df 0x25d638089738fba 0x1fc441649778bc2 0x1e1e421878692f3) (w 0x181c3fac7250fe9 0x25c64b8882c92f7 0x20b436a497d8e02 0x25b43bb497f8e56)))) (q (q (q (w 0x260620d856e92db 0x25124c1c21f0c79 0x261e23389858872 0xf241d284130011) (w 0x210c4094989877a 0x12441d2498b9082 0x1ca43a4498d8916 0x1e5c415880a931f)) (q (w 0xa72337c39d0cde 0x794146499184a2 0x25664ac89649327 0x226a3b3c7671025) (w 0x1c0244dc91d0b06 0x1ca442649959096 0x1d123a4c7490e02 0x11a23a2c76b1032))) (q (q (w 0x3ac0cd4997874e 0x266e1c788ba9333 0x22fc4cec3951149 0x26860798514933f) (w 0x11a24d1c14f031d 0x10742344987930e 0x184c114831a934b 0x18644a549a783f2)) (q (w 0x26a611c828e9297 0x236c471852112ed 0x7fc30949ab91ae 0x24241e38918935b) (w 0x26c624a8466935f 0x1bb24d9c1010339 0x1a324dac6bf06de 0x14524dbc2a30c4a))))) (q (q (q (q (w 0x6424dcc3e507da 0x26ee1ca81a9019e 0x23da4dec1c311d9 0x26fe47588ed0b42) (w 0x18424e0c4e11309 0x23bc31689c383fa 0x23d447988bb117e 0x2716382892a8c5b)) (q (w 0x234a4e3c70d11e5 0x1f7a4e4c8f706fe 0xd8a4e5c83d107e 0x1cac41d49cd86fe) (w 0x27463dd8502939f 0x1f8a4e9c33b0255 0x20643d849d58fca 0x1ece3f287b28f63))) (q (q (w 0x1c8c3bd476d8eda 0x275e4b385de8e47 0x1f744ecc8430f95 0x2776393878a93b7) (w 0x1d043c4c83f0f11 0x27764ee87d293bf 0x1e724f0c9d91075 0x278e3aa839d0e3e)) (q (w 0x11824f2c48d0749 0x167c4f249e7878e 0x211e423870093cb 0x15d24f4c41d11cd) (w 0x27b62d489eb881e 0x1daa4aec53f12b9 0xc9418649ef8e4a 0x23b42df88e893e3)))) (q (q (q (w 0x27d624383a493e7 0x173447449f791ce 0x210c3bb49f9914a 0x27f641987be93f7) (w 0x1eea4ffc5030e86 0x280641687bb9086 0x22923a1c7230e85 0x20644244a038722)) (q (w 0xa443b5c7010ed6 0x1dbe394876e940b 0xa623d7c9fd0f5d 0x7f41914247848e) (w 0x28262d483a4940f 0x233a505c2cd061d 0x283646388c30a42 0x20f2507c7bb0fb9))) (q (q (w 0x1c9c3a34a11907e 0x1d1e1c68a0a8e4f 0x7443c088390e9d 0x28563c9839c9427) (w 0x1c7e0e8871f0ea9 0x1d5639088210d59 0x10742ba4a178f7a 0x286e28584689433)) (q (w 0x235a50ec9750bbd 0x2250fc8db0b7e 0x13142884a21849e 0x28961c988ba9447) (w 0x1eaa513c0f7032d 0x28a63ee87ab9086 0x1ef4515c83f0f99 0x28be3538606945b)))))) (q (q (q (q (q (w 0x1814518c7f50f81 0x1da43bd4a338a06 0x13bc0b680c68ed3 0x27fc0c8416d85f6) (w 0x104c24384648ef7 0x15ba4ffc009074a 0x7f43094a35883a 0x28e60fe829c946f)) (q (w 0xa7251dc4b51231 0x18644794a3d849e 0x28fe385870d11ea 0x22ea520c4b511d5) (w 0x27fa521c8a5072e 0x18124ffc4bf098a 0x17c44584a458c32 0x29262f88924948f))) (q (q (w 0xa62525c2f3018d 0x13042884a4d849e 0xb7a528c53f149f 0x1f944254a5385ea) (w 0x29563a481909097 0x39c52bc2db0639 0x1c96392881694b3 0x2254495858b122d)) (q (w 0x9b413d8656902f 0x296e2218684912b 0x29761d083a30951 0x1ffa52fc6b30dad) (w 0x205436c47ff9086 0x29861e58466902b 0x298e1ba823906b1 0x15e252fc82d14bd)))) (q (q (q (w 0x20cc4114a658956 0x299e21c84269047 0x65a534c04b0111 0x29b60778a6b836a) (w 0x29be0e981d7068d 0x15cc2bc843b0849 0x29ce35986ee94e3 0x92390c721107a)) (q (w 0x79448c4a758792 0x20fc3bc4a77918a 0x273c40f4a799042 0xfe611483f8903f) (w 0x224e7c82d0db1 0x29f607f8a7b81f2 0xd8a53fc46b08cd 0x20ba540c2ef05ee))) (q (q (w 0x1da4184482f9422 0x1bfc16682390526 0x2a0e41b87108ed3 0x2a160e880010e9a) (w 0x1b5a543c2330476 0x20fc4104a898a66 0x1aac53c830a9043 0x8e41494a798dfe)) (q (w 0x2a360ed86069517 0x1c4638987110001 0x22389c3e507a5 0x2a4607e8a8f81ee) (w 0x1ab2549c02108cd 0x1c4c2324a958d66 0x17c4325471388d2 0x2a66135825a952f))))) (q (q (q (q (w 0xe9254dc2cd0615 0x1ca43c64a9d891e 0x1e361968a888e53 0x20ea544c0c90339) (w 0x16543754a9f8f0e 0x2a8e20d84689543 0x2a9624182a50d21 0xa72339c6730ca5)) (q (w 0x8c14d4aa7845e 0x205640a86909553 0x2822555c6fb0ca1 0x28262b785a58b4a) (w 0x1da2556c4c50af1 0x2064402476983ca 0x9b41398298900b 0x2abe10c82989033))) (q (q (w 0xbd43644ab1840e 0x2ad611c86489567 0x1322400c83f1001 0x123c2334ab789ca) (w 0x3ac07280089573 0x2af639483549577 0x1e923dbc8370f6d 0x16744f247a5906e)) (q (w 0x2afe20d857893cb 0x1192560c65d0de1 0x16742cf83a5091a 0x172c47389f30aea) (w 0x2b0e47485c511d6 0x6742f280af0ae5 0x2b1e0048ac58332 0x8c0cd85eb08cd)))) (q (q (q (w 0x27e44f98ac7003e 0x172c4738ac3083a 0x2b1e47485c511d6 0x672564c32d11e9) (w 0x14ec1d24acb803e 0x2b3628b8511077a 0x10742078009098a 0x2b3e45285c911d6)) (q (w 0x242e4841d11d5 0x2b4608080fb114a 0x145c28883e707a1 0x2b564d988a495a7) (w 0x2b5e56388e70b9e 0x239c4528ad10339 0x145256cc5c10b86 0x2b762a08adb877a))) (q (q (w 0x2b5c56889b3159d 0x2b3e5638ad911da 0xe94002840f0995 0x145428b84e10a82) (w 0x2b3c00f8ac70046 0x2b5e0ce88a495a3 0x2b2c4524ad98b9e 0x239c56888ed0b86)) (q (w 0x2b3e567801f15b2 0x66a568c02308d2 0x170445288ed0bd2 0x145456888e70b9e) (w 0x17a6563801f0046 0x2b460cb85e50ae9 0x2b4256fc65d0d1d 0x22942e088ed0202))))))) (q (q (q (q (q (q (w 0x2b3c2e388eb0b9e 0x20cc3f94ad1958e 0x20ce4d98ac68fe7 0x2b86102821b0639) (w 0x27da571c3c708d1 0x11944fbc8e7091a 0x2b9e47384bf15cb 0x167c23183bd0749)) (q (w 0x167c1d24a35946a 0x2bae2ce856e95d3 0x3ec566859f0add 0x28d65758a350012) (w 0x2b9c51a8aeb13ed 0x170c2e488ed11d6 0x2b444738833114a 0x17a65638acf0bd2))) (q (q (w 0x662419c3751119 0x17244528a358bd6 0x27dc57588eb159f 0x8c28b4ad1889e) (w 0x13a41d24ae7803e 0x2bb62bc88ea95d7 0x119456888ed0b7a 0x2bbe2f8897a95a3)) (q (w 0x2b4447385c715d9 0x2bb656e88e695a3 0x239c4fb83bd08c1 0x2bce2f5819a95e3) (w 0x229423284690a16 0x23ac2e385c911ce 0x2bd65688ac7097e 0x2b9657a8ae511cd)))) (q (q (q (w 0x15d457ac5e50331 0x171c47585cf114a 0x1c1c47b4ae595ca 0x67257cc6b315ef) (w 0x239c45284690a16 0x2b9447685c10b86 0x672568cac715a2 0xa640278ae594fa)) (q (w 0x15ca57dcad1158e 0x103c57ec3a50b3a 0x172447688eb13fe 0x86457d88a50b86) (w 0xf1c1de8209040e 0x8c56885e9158e 0x2ac6558820893ff 0x105c55883c315f9))) (q (q (w 0x6742858a7d009e 0x171c45288ed11d6 0x27fc47385cf0b82 0x8c56885e9158e) (w 0x2bee21d857293ff 0x239c29d840f0749 0x22942e185cf11da 0x131428b850d01f2)) (q (w 0x23ac4ff8ad1158e 0x2b945634afd8b92 0x2bfc57e88a495ff 0x27dc2334afd8012) (w 0x173c4768aff91ce 0x119a580c9ff0b86 0x15042874b039372 0x108c2e084c511da))))) (q (q (q (q (w 0x229453e8b0311ce 0x2bf41cf83a11602 0x27fc5688ac70012 0x1ddc359897e8a1f) (w 0xcb4383830d11ee 0x183c30b863311ea 0x22fc0ed86ff1562 0x67407788730192)) (q (w 0xe8458088a50bee 0x23b44ff85e9009e 0x23ac2108ac70b82 0x1dde2878ad10b8e) (w 0x123447585bd11d9 0x1ddc4738467083a 0x1dde28789ff15a2 0x16f42e089e911d5))) (q (q (w 0x2bf60eb82be92ff 0x183c10f870b0c79 0x107c2498ab10bee 0x13c4ff85e908ce) (w 0x143c4bf88ed0eee 0x14ec28645e995a2 0x23ac20b83a5097e 0x1ddc4ff8ac70b8e)) (q (w 0x2b44287897f11da 0x143c2f488e68a1f 0x17a629d85148a1f 0x2b9c3bbc9c10a29) (w 0x7c4ff8ad1158e 0x27064ff84670a1e 0x173c4528acb0a1d 0xe92287c9c111ce)))) (q (q (q (w 0x22fa4e0c53b0a82 0x27fe192832d0642 0x23ba558c3c90a2d 0xfd453a4ac78c2a) (w 0x26241d280090a2a 0x103c20e84bf098a 0x23b42e18ad687eb 0x143c1fa8acd1313)) (q (w 0xfd656c88e7081e 0xfd61fa819d13f1 0xfd447585c915ad 0x29d6160832287eb) (w 0x234a568c1d30691 0x195c4784ad78472 0x2c0627183a495b3 0x22944fc85cf15d9))) (q (q (w 0x2ba62ce8ae895db 0x1acc581c70b11e9 0x2bb42f28196960b 0x23ac2ce859f074a) (w 0x2bb61fa88eb0aea 0x2bb42e3846511cd 0xd8c46943f587ea 0x2c1e29386d695db)) (q (w 0xaee15e81d30575 0x2b3215ecaf307e9 0x239c4fb8487097e 0x27e42e485cf11d6) (w 0x26241fa82bd114a 0x29f44bf8a1a857b 0x170447385c3114a 0x25fc2bc82bd11da)))))) (q (q (q (q (q (w 0x23b42e188a514fa 0x15b457843f5857a 0xe9422783bd0a1a 0xfd42cf89c10b3a) (w 0x234c160836892ff 0x23bc2f888f09313 0x229457a83f493ef 0x25fe4bf88e70b9e)) (q (w 0x1da44c44acd8ae6 0x1acc03685f114f2 0x23dc45d88ef065a 0x1c1c14e861511ea) (w 0x6640df88590e16 0x40407788bf10e6 0x23c42fb85cf114a 0x1074027842111ce))) (q (q (w 0xfd4064850f0aea 0x2b3415e850b12fe 0x22942e78afe8ed3 0x142c25f876914fa) (w 0xfd615e83f5159a 0x1a3418689fb1025 0x250432e8a3f03ca 0xa7447888ef1176)) (q (w 0x13c20f83c7065a 0x119c47a88f311ee 0x1c2c386870708ca 0x143c37f85ed037e) (w 0x16f447688e70192 0x40445f85c714fa 0x172445280ef10e6 0x17244528af5057a)))) (q (q (q (w 0xfd447585bd11da 0x270420984628a1f 0x23b4473850f0a12 0x22942e38a7d0b7a) (w 0xaf41fa88eb0b92 0x23ac2de88ed159e 0x1c2c47643f587ea 0x1da6129829c8a1f)) (q (w 0x15ca4bfc8050c91 0x23ac4f9898995ea 0xfd44fc88e90b8a 0x27cc51a846694f3) (w 0x29e4057810b0042 0x239c20e8a911576 0x23a42e288eb0b96 0xaf615e83f513f2))) (q (q (w 0x2b0a4f9c57511d5 0x27d215ec2bd07ea 0x86c10243f5891a 0x27e6570832293eb) (w 0x1cae395883b0de1 0xe740008a830f25 0x278e4f181d08f27 0xf3a51ac1bf0331)) (q (w 0x120c2f04a7987ce 0x206e3f2881a9507 0x16a4561c4150ae9 0x2b364ae89a08b53) (w 0x2152567c41b08c1 0x15e245cc8b900d2 0x3440c64af195f6 0x18342fa4af38b9a))))) (q (q (q (q (w 0x2bfe16b831c95f7 0x1b5a584c83f0e81 0x1acc4b8c70112e2 0x2c364ba85dc9617) (w 0x1594587ca2b1089 0x16f42c08b118e02 0xff420287929627 0xfbc1f28612962b)) (q (w 0x192c1a986ae962f 0x159439587ca86a7 0x1f2e32e86448e57 0x2c6600e83eb0071) (w 0x2c6e2818a0f0bc1 0x2c760a783910319 0x1e4a3e6cb090f99 0xe92256c4b7095a))) (q (q (w 0x1782584c5510a9a 0x4ec0c6496792ce 0x258436c4b1f8722 0x24a24b0c6190a66) (w 0x662590c92b0e06 0x12fc2114b23836e 0xf1c28b4b25874a 0x2ca62c08568964f)) (q (w 0x1c02557caaf0539 0x276c2ee4b2b908a 0x89c01b4b2d8ace 0x1c743c787a8965f) (w 0x1942598c0010816 0x2cd62088b338cf2 0x1f8a59bc1bb0335 0x103c4aa47e39036)))) (q (q (q (w 0x186c23f868a9037 0x1efc4af85dc9673 0x257e23b868a8f7f 0x14259dc5831619) (w 0x18c43084b3d80a6 0x11c42f04b3f83f2 0x2d0e10c82049683 0x212e380884b0f85)) (q (w 0x16545864b458a06 0x210e42189d0968f 0x27460fb833b0641 0x21125a4c5811619) (w 0x20f6380883d107e 0x1e741ce483f8dd6 0x211641d86ec8f3b 0x2106420896f0bb5))) (q (q (w 0x2d123e1c7e50f85 0x42a4b7c0df072a 0x1ca44264b45837a 0x2d36380835b1697) (w 0x21343bfc7910efd 0xcb45a7c7010616 0x842884b5181a6 0x11ac2304b538a1a)) (q (w 0xdd41ab4b55874e 0x2d663bf830e96af 0x2d6e5a983d10a19 0x8124bec97d12c9) (w 0x2d7618d831d003e 0x6325afc5190bb5 0x262c3804b6181be 0x2d8e30c86009317)))))))) (q (q (q (q (q (q (q (w 0x14025b2c2210641 0xc725b3c7e113fa 0x7e43084b69815e 0x1e5e3cb839c96d7) (w 0x183c3088023079d 0x2dbe1e5861496db 0x260e30789830c29 0x18ea5b8c33f0641)) (q (w 0x53c2b44b73843e 0x145c07a855a96eb 0x1e6c1ce4b778a1a 0x2de62e487008f37) (w 0x18aa337c2670cdd 0x18ae30086070422 0x1f4a420c8410e01 0x2d2c38047d38fca))) (q (q (w 0x2dee06f830a9697 0x108a5bec0c109e5 0x2dfe3298651009e 0x177a5a5cb4b06ad) (w 0x25ce2c08b7912e6 0x2c3e3808b0f0acd 0x14325bcc3af1285 0x1ac0c74b81878e)) (q (w 0x292e0548a4a9707 0x29424ddc5c31375 0x172458e4a5181d2 0x274607889d0963b) (w 0x2d82594c5bd1651 0x6644cf4b61872a 0x2c6e2df8b1a970b 0x2cb25a4c5bd1691)))) (q (q (q (w 0x170c4b94b2d8b7a 0x1c6e38d800092e7 0x238ec71d0001 0x1c5c00047158e2a) (w 0x638c80008e2f 0x74238cc74d03a1 0x1d440e8474d8e9e 0x7463a981d08e9f)) (q (w 0xe723a8c7950739 0x2134380439d8f32 0x1c0642487008ea7 0x1cd239ec7e50e79) (w 0x20dc3f447358f22 0x1e5641b879e8f23 0x1d5a396c8370e59 0x20dc3af4757906e))) (q (q (w 0x1c5641c87148ebf 0x1d423a6c8390e99 0x20ac3f547519072 0x1c5e41587168f33) (w 0x1e5a3a7c82b0e9d 0x204400047979056 0xe76408839c8003 0x1e6a38dc7db0e35)) (q (w 0x1e3c399479b8fb6 0x1cee3c7873a8e67 0x1d923aec78f0eb9 0x1e3c3ba47658f1e) (w 0x1c763c7871c8eeb 0x2d823c7c4e51565 0xe3c531479f8b9a 0x1f962e6896e8fb7))))) (q (q (q (q (w 0x1e6a3f4ca1f1355 0x11823f5c5250a3a 0x61422e4811874e 0x27f43d8856b0a0a) (w 0x2cac42387011456 0x20de51587ac9057 0x81241cc14516ad 0xf744f148498036)) (q (w 0x187c31089e2909b 0x1405789f892df 0xd8c13682589357 0x298e0038a1f86d2) (w 0x1192559c98b0d1d 0x4f43cf4b57881e 0x37406b871c96c3 0x15a25c4c191170f))) (q (q (w 0x162c0a286f113c2 0xea43c94b8b86ea 0x1c743f74b8d8762 0x2e460ed8612971f) (w 0x6525c9c3a70c2e 0x197455941958192 0x2e5625585729567 0x2e5e4ca87270319)) (q (w 0x2c525ccca110ddd 0x27842b34b9b8976 0x159c516850093c3 0x2e7625a852701a2) (w 0xdd40a289e10ddd 0x2e665cc8b2a93c3 0x159435486410dd5 0x1ec422e4b9f9422)))) (q (q (q (w 0x20e435285669743 0x1a943774ba38dde 0x2e9e1388684974b 0x14525d4c6510cb2) (w 0x34c2804bab8192 0x2ebe32d868a975b 0xec45d8c3a91629 0x2ed641086a89767)) (q (w 0x9a4336879b1019 0x2e3e5c785f2901b 0x66a579c1a715e5 0x162c4f04bb781fa) (w 0x19a433389e293c3 0x2eee4c5868a9773 0xee25dec65d0d15 0x2ea25dfc71d0f46))) (q (q (w 0x12ac2884bc18836 0x162c0a28ba29787 0x4f42c585669747 0x26ae05889aa978b) (w 0x2c425e3c8230f9d 0x441dd4b118806 0x210623b88409793 0x14425e5c2170c4d)) (q (w 0x16d41d24bcd81de 0x1c7c40745b58b66 0x1a4410986d4901f 0x19743754bcf8c4a) (w 0x143405784ca97a3 0x18bc3074bd38a2a 0x17bc3554bd58786 0x2f662f986aa97af)))))) (q (q (q (q (q (w 0x14525edc3c30c1d 0x2f2422b4bdd81de 0xf344d04bc988b2 0x2f7e07a85149343) (w 0x115a5f0c3c30c25 0x1c725f1c431085a 0x116c22b8043001a 0x2f9e21e842497cb)) (q (w 0x2f2e3698bcb0dad 0x225ebc2c117ad 0x1f5c2cd4be9815e 0x1fb42f9459b8f2e) (w 0x19d420a86508faf 0x115c021840c97d7 0x10fc0454bed88b6 0x2fc6262800897df))) (q (q (w 0x1a2c34884370cdd 0xe9c28a466f8c32 0x10dc216864497e7 0x2fde38f87fc97eb) (w 0x272e37789cb0bb9 0x15d25e8c6b317a1 0xc41164bf98842 0x2ff6525813097f7)) (q (w 0x2ffe30a83e90c21 0x30061b4837d04b1 0x14525b3cb670bb9 0xbc416e4c03879a) (w 0xda4603c365180b 0x302e1e285149813 0xd924ebc9d70319 0x3a40044c0d84aa)))) (q (q (q (w 0x167c5614c0f81e6 0x304e1d784fe9823 0x1324531c0b114c5 0x305e333868a982b) (w 0x30661d083c317a5 0x1ab260dc0c91785 0x15d260ec2c10956 0x10942ba4c1f87f6)) (q (w 0x308e1be81d89843 0x30962d585a70749 0x194432c8447174d 0x1d3c3b08240974f) (w 0x1d8607f8c028483 0x309e5f687a51429 0xc8c19082ef05bd 0x3f4615c2011853))) (q (q (w 0x30be255856e985b 0x30c625c80d70a09 0xe9233ac6750ca1 0x183a619c5470a7a) (w 0x18cc5ed4c358c66 0x30de0818c0297b7 0x30e62c6851b0bb5 0x30ee30783e716d9)) (q (w 0x30f62aa854f0749 0x251627484411289 0x2cca61fc6790749 0x34458d4b33882a) (w 0x1c743d44c418352 0x116c5f6807100ee 0x8fa621c3af1862 0x1aa2622c7190ebe))))) (q (q (q (q (w 0x183a623c8471046 0xb6c1914c498c2e 0x1b2a626c0fb1897 0xc40994c4f85fa) (w 0x2e6e2588b9a98a3 0x314e2ee89db0ad1 0x212c609c4b51825 0x161e2c387929097)) (q (w 0x15ba62ac0cf0319 0xe9262bc447087a 0x11dc5de4c598882 0x316e02d8088977b) (w 0x2e8a408c3fb1021 0x20442b24ba386ea 0x31763dd89d909fe 0x183a62fcba70ae9))) (q (q (w 0x13844c04c61878e 0x318e20883a49303 0x1802632c27104ad 0xf242334c678be2) (w 0x28543d2840a98d3 0x1e962918bac8817 0x119a5d6c2cf0e39 0x106c62f4c6b878e)) (q (w 0x31be3f1868e98db 0xee2638cc250ae9 0x31ce28084ff002a 0x31d61d083bd17a5) (w 0x260263bc41f08c9 0xefc230498189d2 0x31ee3c786fc98f3 0x15d233ac4110ce9)))) (q (q (q (w 0x2e40594c7d8836 0x20c641885dc8173 0x1d4400b87a1076d 0x1d443d04c7f8c06) (w 0x18840f086029903 0x320e352830a83c3 0x3172642c0df0321 0x141c3704c5d896a)) (q (w 0x32261fd8464990f 0x2552645c43b15d5 0x10442304c8d8822 0x2a762448a9c991f) (w 0x155a648c65b0d3d 0x10ec580455787e6 0x1dce3b982d29603 0x29fa649c5210bc1))) (q (q (w 0xf2c2344c95874e 0x32662618572992f 0x2dba64dc6c709e5 0xf2c3094c9d8402) (w 0x13842654c9f8402 0x14540578b809943 0x14bc3374ca3878e 0x183c1f98982994b)) (q (w 0x32a63e18826994f 0xe92655c3bf1869 0x18740f54cad8886 0x2a0c3f1869083d7) (w 0x12d42804caf8906 0x2f764ae8bdc9963 0x1a42659c4b509fd 0x28b42824cb58c32))))))) (q (q (q (q (q (q (w 0x32de25a8a2d8aca 0x1e7265cc9dd06b1 0x32ee16987758eea 0xd625dacbb50f79) (w 0x1c843ef4cbd8e52 0x31bc54147218bba 0x16544e54c6f8906 0x3306076819a997f)) (q (w 0x18f24acc61912b1 0x2ee2661c3f3044a 0x17a35fc6bf0d7a 0x5142b34cc5887e) (w 0x332600f8be8998f 0x2c32665c3c90a29 0x93c1b24ccd8af6 0x33462a28514999f))) (q (q (w 0xda2669c0ef10dd 0x14cc6694cd584a2 0x334e2e888cf141a 0x335e234848b084d) (w 0x261a66cc3750de1 0x2ac41e4851509c2 0x188c3128bb899b7 0x337607f8cda8c47)) (q (w 0x233a66fc25506d1 0x52c38e4ce18d66 0xbac3774ce3828e 0x5240a6871a99cb) (w 0x16c42d783a499cf 0x33ae178836899d3 0x1acc3544ced86ca 0x2cb62c18b2c99df)))) (q (q (q (w 0xd92678c2b30531 0x17d432c4cf384a2 0x1a5e34b829899eb 0xa6267bc6b30da5) (w 0x3940ce4cf9855a 0x1f743dd8cb299f7 0xa7267ec5810bb6 0x94c67fcaaf040e)) (q (w 0x340e0218b309a03 0xa72682c0230539 0x1dea683c29b1532 0xacc14d477b81a2) (w 0x342e0fa86109a13 0x1592686c1b90331 0x343e2c185dd13b6 0x1964329843d0845))) (q (q (w 0x344e51484589a23 0x34564ca87c31961 0x22c04782231631 0x1b644bc86049a2f) (w 0x346610f820692f3 0x17a68dc1f5052d 0x34760b9817504f2 0x347e09e85c9031d)) (q (w 0x1852690c3bf0749 0x2a7c5604d238bee 0x15ca3edc3750fb6 0x13a42b94d258b4a) (w 0x40c0044d27874a 0x180a695c0fb1a53 0x1ac43704d2d8fe6 0x34c620e80089a5f))))) (q (q (q (q (w 0x34ce2868cc90a29 0xa3a69ac69b0531 0x1f2c4954d378ede 0x34ee07c819c9a73) (w 0xda269ec2f10715 0x2269fc29d062e 0x138c62c4d41815a 0xf9462cc5790aea)) (q (w 0x351619f831c9a87 0x299e2348a6708cd 0x30e06183370261 0x73a3bbc77708cd) (w 0x19943764d47811a 0x352e2628ad29a93 0x349a6a6c24f1811 0x59c0314d2795e2))) (q (q (w 0x35460fe83209a9f 0x11941e3804f19fd 0x1c2415f4d5388ce 0x185410f82029aab) (w 0xb3418442038c1e 0x2ac427085149aaf 0x125c42f4d598792 0x16ee22385ba9ab7)) (q (w 0x19426aec4470d09 0x1852632c65918ca 0x350c2324d5f878e 0x20143254d4388d2) (w 0x2c5e0ed8b169ac3 0x1aba6b1c3c70405 0xb7c18e4d658956 0x30a410281d50436)))) (q (q (q (w 0x1a4e34986569acf 0x35a60f381df1509 0x2ac46ac80050995 0x1ab616686ac9ad7) (w 0xeda6b6c5f50ca9 0x11042544c819902 0x35c63b7828c9adf 0x2c9a6b9c41f0bed)) (q (w 0x1dde1e38ae30eee 0x1426bac3c70c25 0xfa428a416782ce 0x1be46274d7787e6) (w 0x313e31d86e08df3 0x35e6138827d00a1 0x2fca6bdc27b0d09 0xb0454a4bf38a32))) (q (q (w 0x14441e18d269afb 0x36062628d7f8a2e 0x15d26c1c0af0339 0x8430a4d858b5a) (w 0x15d427184c89b0f 0x30041b14d898af2 0x362e235868e9803 0x42a6c6c41d1a85)) (q (w 0x32226c7c003000e 0x3f46a04d9188d6 0x1bb26c9c3210636 0x794491482f905e) (w 0x2ae61e08ab89b2b 0xd526cbc48f07a5 0x36661c682c306de 0x12163a887b50909)))))) (q (q (q (q (q (w 0xf4a3dac1db14e9 0xbc416f4a7587d2 0x1c543ac81ee9b37 0x194c21e86589b3b) (w 0x1b403d88529b3f 0x229c034885a9b43 0xebc22d4da19b42 0x369623d86909b47)) (q (w 0x2952512ca25117d 0x36544634da780f6 0x11dc68985e09b2b 0x36a606f85009a27) (w 0x23b445281ab10b1 0x36b62ca85dc9b57 0x11626d7c6770ca5 0x11dc4734db188ee))) (q (q (w 0x194c6bd83649b67 0xfbc3704d7b9b3e 0x2af43a94db587da 0x239c03d88a4957b) (w 0x1814145896a9b6f 0xebc3d587f108b6 0x36ee38d87629b73 0xb741af4dbd847e)) (q (w 0x37062fa86529b7f 0x762417c82f0da9 0xc4414e4dc3848a 0xcdc19d8dc306c2) (w 0x267c50188d31486 0x33e667c88f29b8b 0x280c469837d1b89 0x267c19b833b03b2)))) (q (q (q (w 0x197430c882e9b8f 0x23d43598cf9105f 0x33e647b832511de 0x7f467c8dc111e1) (w 0xdac139827b052e 0x370c0ec8dc71b8a 0xcdc19f833b11a6 0x33e65018a43133e)) (q (w 0x1654355881f14e5 0x1c3419188ed0582 0xe3c469837b111a 0x20bc47982971176) (w 0xdac47786b30be2 0x9cc13680ed11ea 0x9b41b4481f83b2 0x370614c88ba905f))) (q (q (w 0x9b441788d3071e 0x207c18881d904e6 0xbdc67c83250676 0x88410d829a903f) (w 0x207c5128347105f 0x20640ec481f85ee 0x207c19f8343144a 0x370c14e481f85ee)) (q (w 0x22fc1c688d3144a 0x88414d8a249b8b 0x3726075819c9b8f 0x371c6e282ef06c5) (w 0x207c45f838d11a6 0x371638688ec903f 0x3b40ce4dc78a42 0x207c6e6ccf91b97))))) (q (q (q (q (w 0x33e46e48206903f 0x1b5a40fc81f0436 0x373440f48319062 0x373e0fd88ba903f) (w 0x2bb26e8c52111d1 0xe34576c2ef05ee 0xd1e45f83471ba7 0x234c1b4826d06c5)) (q (w 0x7f40ec88bb071e 0x86c1a383370622 0x375608f819c871f 0xe3a6ebccf9170a) (w 0xe3e40f8dd7067e 0x9240fc99b11a5 0x375467c4dd78796 0x37665ff83ce9bab))) (q (q (w 0xa741c6824f11a5 0x39451288bf0012 0x37540cd80ed01d6 0x33e21c7ccf9071e) (w 0xebc4744dd5833a 0xd944694ddb91de 0x7641c682491032 0xcfc1a08343117e)) (q (w 0xe3419b88be9bbb 0x92411088d303b2 0x377e14e829b04a2 0x377c10d8ddd068d) (w 0x23c46ea80ed144a 0xd821a3ccf9071e 0x86c14b438f85ee 0xdf41b24cf98442)))) (q (q (q (w 0x37761d386149bab 0x374e6e68dd3117d 0xa7414d82211b85 0x7646e18dd49bbf) (w 0x28946e98ddf0436 0x373445f838d11a6 0x4b21a3c34711ee 0x924683402f805e)) (q (w 0x19ec3294dcd853a 0x20641b24dd38492 0xbbc1c74de1848a 0x11e42418902871f) (w 0x16042c1889e9bc7 0x37960fd829c913f 0x30a26f3c1bd0335 0xe842654de983f6))) (q (q (w 0x37ae650851507a2 0x37b648f853310f1 0x23d46f7c70311ed 0x37ce05882de9be3) (w 0xc8a616c0051859 0x207c1a481fb05de 0xe3445f4df5868e 0x222a6fcc8d31bef)) (q (w 0x115a6fdc8db0b06 0x26cc6fc4dfd8806 0x33e41c783449bff 0x3fc0808009049e) (w 0x34ec0ce8dff068e 0xe3e07f819c868b 0x15941d38ba10fa1 0x33e60fd83229743))))))))) (q (q (q (q (q (q (q (q (w 0x7626ffca7b0339 0x26cc5124e01867a 0x2a040ec4345868a 0x381626585109c07) (w 0x227c44985951241 0x381e1d788c0913f 0x38261af80ad1b7d 0x23223dfc7bf1961)) (q (w 0x12d45964e0b8be2 0x383637f8b66965b 0x12b620283fd0959 0x23b2688c2511a21) (w 0x94432c4e0f8e0e 0xe7c1d085b89c23 0x205e44f88168b73 0x384e2bc80b106c5))) (q (q (w 0x22c252fc7bb14bd 0x2d4c0824e158cba 0x7fc14d4e178a22 0x7ce0f9829a9c33) (w 0x386e24c849d0749 0x76270ec01f0535 0x9246d74e1f855a 0xba4218884c9c43)) (q (w 0x1bac34582650426 0x1942426c68d0dda 0x1292711c653009e 0x11dc2ef4e258746) (w 0x38a630c868c9c4f 0x38ae15a82b703b1 0x115a716c0330259 0x22aa3d7c4ff0f5e)))) (q (q (q (w 0x100c2b44e2f8806 0x38ce24f83a49c63 0x132c5e9800507a1 0x2eee32e8bba9c6b) (w 0x1b7c11483f30c79 0x38de11c86468dbf 0x184271cc5811155 0x106c2324e3b8c6a)) (q (w 0x38fe24a84649c7b 0xe1e1c381d70711 0xe262f8897b0e01 0x25ee467852710dd) (w 0x21ea720c3ef0c79 0x24a2721c5210a4e 0x390e72188830a46 0x21de485853310ed))) (q (q (w 0x37ca722c53310d9 0x34d431d4df385ea 0xe8c2534d3587de 0x21dc4894e478742) (w 0x100c49c48779c86 0x21d429188f89227 0x14446f9831c9c93 0x2494291887e9be7)) (q (w 0x392e27284ca90ff 0xc8418d80ad05bd 0x1b841f48b729c9b 0x14541908df303fa) (w 0x23a41a287090202 0x23b4299852311ea 0x23a21a2c51910e6 0x23d42938df39366))))) (q (q (q (q (w 0x22941a2870b10e6 0x207c6fb83910696 0x372c45f43458696 0xda1a2c38d068a) (w 0x1484454438d87e2 0xe441a288a49c9f 0x39461298298868b 0x394e24984a11b41)) (q (w 0x12d46588ca90d5d 0x89410f829a9953 0xe7c21389469cab 0x31560d08c549caf) (w 0x28ea72cc3af1635 0x396e2808503075e 0x12d43038a310a09 0x3502518c6ff0be2))) (q (q (w 0x39761b18365049e 0x397e2bd8573102d 0x398646684771181 0x4d2731c04d00c1) (w 0x1bc38e4e65817e 0xd047324e678f3a 0xe8c2ac4e65987a 0x13b437c4559873e)) (q (w 0x33160268cc48df3 0x36a25bac5c916e9 0x17146584da98b9a 0x39a60758b369963) (w 0x2f1267cc10319f1 0x173c5c14bc58b92 0x30e62df8c389707 0x304a4d1c5c91345)))) (q (q (q (w 0x17346184c138b8e 0x32162e68c849863 0x31025cec5c51739 0x171c4254c418a46) (w 0x354e0018d529097 0x1dea516c5c51459 0x172c3d7477b8b9a 0x17362e68b888f5f)) (q (w 0x310a415c5cf1055 0x140864b898b9e 0x16fc3d241098212 0xe461c889a2821b) (w 0x31d23d2c5c51965 0xe5464249a38a8e 0x31d62e08db09887 0x344a642c5c11c4d))) (q (q (w 0x1c6a64cb38b82 0x21062e088409a27 0x32da588c5c71621 0x172c6dc4cb78b8a) (w 0x31762e28c5c9a9b 0x1f26d8c2710d01 0x1e926dcc7170e5e 0x843094a5f94be)) (q (w 0x39ae2bd85729c4f 0x350a736c5f10c05 0x182c68c4e6f8836 0x11e44344d198046) (w 0x11e44474e71920e 0x100c5c5485190a2 0x39ce1c382fe9717 0x2273ac0f715fd)))))) (q (q (q (q (q (w 0xa6c14c81fb04a6 0x39e60cf819a9cef 0x2ffa73dc0f70339 0xf3e69183cf0bee) (w 0x11a2691c19d1405 0x8126cbc4651b2e 0xc7273ec2df000a 0x1bfc65f4e7f85e2)) (q (w 0x23dc32e8646997f 0x3a0e0cf81989d03 0x280c1a280c91636 0x2bbc4784e8591d2) (w 0x3dc2818e770f82 0x1bfc1d78d230192 0x23bc0ed8a03068a 0x207c6fb829b03fa))) (q (q (w 0x37dc5018df30696 0x299c72b83d295df 0x3a1e02787129cef 0x348c07b81010012) (w 0xa645018aef11ce 0x37dc14d81fb03fa 0x366a577c34b103e 0x366e190831b015a)) (q (w 0x23b2744c1d51c99 0x6b44464e8b8bd6 0x28ce37f8a329d1b 0x3a3e3088bff0c79) (w 0x3962748c47708b5 0x1e041994e9388ee 0x186449f474d8e9a 0x26cc1e94e959266)))) (q (q (q (w 0x3a5e0278469128e 0x95a74cc1f91c99 0x3a6e3298651009e 0x1e4638c879117b1) (w 0x22314cbf70c51 0x314a5eccd9303f6 0x23ac0a28bf78b06 0x6dc4468bd9083a)) (q (w 0x1bfc73a8199033e 0x280c4738df7068a 0x266c15782ab03b2 0xa72629c3fb15de) (w 0x13c0ce8e75862a 0x3f46fa4e9d88ca 0x37d65018df70696 0x37d474fce7b0011))) (q (q (w 0x76462983391d3a 0x239c15782ab08ca 0x2bbc6fb8a0310b2 0x11ac24184771336) (w 0x3a76548819c98a7 0x28fc5194ea19bee 0x32447488ef03b6 0x6744d98a39053a)) (q (w 0x119c23283a7009e 0x6fc42c847b11ce 0x37dc1a288ed0332 0x3a844cd8c5308d6) (w 0x217c23d88fc9467 0x3a860108d4098a7 0xc6a519ca331405 0x1eec6584ea385ae))))) (q (q (q (q (w 0xdd45394ea58fba 0x194c6cf86849d4f 0xa7c1a289589d53 0x2052755ca3315de) (w 0x28cc577829f068a 0x266c73a8d22902b 0x37dc19c81d904d6 0x185273acaef0442)) (q (w 0x100c56c4dd99bb2 0x39d447a4ead87f6 0xc20f87129ceb 0x9dc3818a5a9d5f) (w 0x3a5c20f8d6d08ca 0x1bcc47b4eb18006 0x3146da865d02f2 0x73c52e84a918de))) (q (q (w 0xa7c1a286ff11da 0x67c74e80070d0e 0x280c6fb819d01da 0x1c2c577808710b2) (w 0x21c15f81d704e6 0x104c026868715de 0x1bce6fb8a031d3a 0x119c1d38b1b0a1d)) (q (w 0x6740cf80c90de6 0x26cc47487130332 0x3a5c5578eb111e2 0xd144738e9d0006) (w 0x1a1c4cd8aef1bee 0x37da379ca031466 0x23da6daca031366 0x1c2c38188ed19fa)))) (q (q (q (w 0xebc51983450dfe 0xa541298d9299fb 0x36d467e88e89d63 0x1bce47585f90de6) (w 0x37dc0fe844f079d 0x3a1428743cf9336 0xf3c4738469074e 0x4043b48a39009e)) (q (w 0x7f46a88d9301fa 0x266c6fb86f311de 0x3a721e7ca031466 0xafa379c8e71b1a) (w 0x39644768a351d12 0x67c2fb8dd911de 0x26cc0cc80c911d2 0x9ac54c83210006))) (q (q (w 0x28cc1a2834b052a 0x280c1e786f3089e 0x37dc577899b0d0e 0x115c32086069533) (w 0x1c943d887f50d1e 0x76c06485030f82 0xd1437f829d033a 0x28cc4cd8aef053e)) (q (w 0x2f6267ec3af1406 0x23ba6dace9f000a 0x1bcc54c8a3919fa 0x37dc1e789b311d2) (w 0x1bce4788a031336 0x9d404284491a9d 0x108475880510aea 0xf3c6da81990de6))))))) (q (q (q (q (q (q (w 0x266c5778df711ea 0x242a042ce751406 0x15aa1e7c9171962 0x5c444646f38806) (w 0xe9c58d819f035a 0x23bc51a8a3711da 0x185c30c82bf0096 0x75c17b82f9053a)) (q (w 0x8841a48315102a 0x1a1c5778345064a 0x21436680c91466 0x244cd80ed10e6) (w 0x40447480f701fa 0x6b65018df71a46 0xb7a40ac5f71d1d 0x1a1c1a5881503aa))) (q (q (w 0x21436681ad0636 0x3dc07e80090ed2 0x266c6fb8a031a46 0xebc4218812835b) (w 0x3a5c30c88e70d22 0x1bfc14e81ad11de 0x28cc577829f068a 0x244cd80850192)) (q (w 0x40447480f701fa 0x6b65018df71a46 0x1fc428086a10c05 0x186434888130f76) (w 0x76c0fe88ef1d56 0xd1437f88e9035a 0x28cc4cd8aef053e 0x348c08080c9010a)))) (q (q (q (w 0x2a3a042ca031bee 0xbbc19c83231bea 0xab40ec8df71b26 0x266c04288f30562) (w 0x1a6c23241ad95de 0x192a3f8c6111bb2 0x17dc3f848158806 0x1da414e804f1366)) (q (w 0x7f447981ad0006 0x2144cd8aef1bee 0x67c23c8e588fe3 0xd14386819911da) (w 0x21447982b310b2 0x26cc4748aef1336 0x1fc447788439bee 0x365c4738a339512))) (q (q (w 0x26cc3f8808511e6 0x210c4734a8f9bee 0x23bc0ce80c9083e 0x28c447448438fe2) (w 0x3a942f04a3191d6 0x119c235849311da 0x23ac0cf8a31074e 0x28cc473841d0332)) (q (w 0x13c478829d03b6 0x6740648a911086 0x1bfc4d988e9151e 0x1fc44778df7068a) (w 0x2164cd808511e6 0x23da1a2c6ff17ed 0x7ec0d646ff8e0a 0x266c6fb80850006))))) (q (q (q (q (w 0x92414b40859406 0x10f621e8682835b 0xc723f8c33113c5 0x16c44e0484381ea) (w 0x280e16a81d89337 0x230a518c4e50d95 0x186436a48c392f6 0x158e2b186ae92f7)) (q (w 0x4de09c81370e39 0x280a09cc0cd0e39 0x28ce1b4836506f6 0x2a3e1bb82d506bd) (w 0xc7254cc0210641 0x2bbe00f81f71406 0x144428b83e715d5 0x2fde23d8ade95d7))) (q (q (w 0x1b2a67ec5271961 0xde46114d2385aa 0x353e16a838a9847 0x36d675482770ca5) (w 0x15e26fac2a510a5 0x3ec18e4df787f6 0x39d60fe831a9cb3 0x1192735c4ab1cd5)) (q (w 0x7e45014e85809e 0x3762744c31d0642 0x20f45394e9783f2 0x3a960818320907b) (w 0x1b4a755c3af114d 0x188e5dc86230a4a 0xc6a5dcc3391c01 0xde41b14e019d42)))) (q (q (q (w 0x26543d9845c9d43 0x23fc0f288c09d63 0x3ad609d88929d67 0x3ade47e8403122d) (w 0x3ad275cc49b0749 0x3242884eb5829e 0x355e0428d569d77 0x3af60a2814f110d)) (q (w 0x21f275fc13d1115 0x217a760c1e5019e 0x355a761c1a70352 0x1db422c4ec583ca) (w 0xfec324476d851e 0x35c66b887529d8f 0x3b26642807b12d1 0xc32765c0850e01))) (q (q (w 0x4ec62a4ecd81be 0x2d2e0428b4a98ab 0x36d267ac25519e9 0xc8234ac6530d2a) (w 0x112c3424ecf95de 0x83c17581d08897 0x3b4e07980089da3 0x5d40b8805d0b6d)) (q (w 0x282e3918a0a9dab 0x1ab276bc7c3079d 0xe5c45246ad896a 0x3b6e4a088f29db3) (w 0xae276ec2210571 0xae6047808b0446 0x3b7e05880ad0a21 0x2aca568c1d715a1)))))) (q (q (q (q (q (w 0x32e42b44ee188f6 0x3b8e2bd81769973 0x305a772c58d0f35 0x1a5414c4c1788fa) (w 0x3aa2773c2510d2b 0x16343ce4ee984ba 0x108432c4eeb8b22 0x2d062978b409ddb)) (q (w 0xc82772c5911dc9 0x2dba777c20101e2 0xf7c3694b6f83fe 0x3bce3188d0a9de3) (w 0x7b277ac2d906c5 0x8c438f4ef78026 0x3bee72a8e8e9df3 0xca438f4efd8c22))) (q (q (w 0x3c063348eff8656 0x3bee4e181fd1df5 0x1aaa781c05302e1 0x12ac35446e78dce) (w 0x3c1e7518e4c9e0b 0x191a784c5831439 0x16042ef4f0b900a 0x3c3e3d183ba9e1b)) (q (w 0x3c46294852f1901 0xa6a67ac42119e9 0x10746644f1383f6 0x3c5e32785789e2b) (w 0x38ea78cc14b0e21 0x3c2c7654e3b83ea 0x32f43a94f1b8cba 0x1bc43218568997b)))) (q (q (q (w 0x167e2cf89ea9e3b 0x1c42786c4831e19 0x121c5844f1f81b6 0x341ee87929e43) (w 0x10d401e84df012e 0x6342ee85df0dde 0x20ec0b28163031e 0x1e1c39e872713aa)) (q (w 0x4ec2ca83570f16 0xf62e1808506ea 0x2140a7858113ad 0x135436040978b86) (w 0x5963ab871882c7 0x119221ac3710e31 0x2d2a26fc9471ade 0x1d245c145c3859a))) (q (q (w 0x1cf60428f088d83 0x1d2619581dd0611 0x1d5e1498185061d 0x1a323c3c1471e31) (w 0x1e1c38c478b8cba 0x1d5c1b981e303ba 0x1dbc5a683551b32 0x2143a987290efe)) (q (w 0x35be1958a8493af 0x176a784c0d51e3d 0x8e455e4f198a5e 0x58c3574abd810a) (w 0x58e41485f30d56 0x7442f986b70d55 0x1bc38d48298fda 0x1fbc0b14f1f80ea))))) (q (q (q (q (w 0x1d163a2828e82c7 0x14da791c40316e9 0x38ca29bc7510f92 0x8e41aa47c98936) (w 0xeac23884569c67 0x3c963d4879d081a 0xa6a793c05b011d 0x17c43574f2983fa)) (q (w 0x2dae1148b6a9e57 0x19c2796c0330261 0x2004325480f901e 0x3932797c5f11656) (w 0xbdc18d4f3183e2 0x1ec1c84f3385e2 0x3cde042896a9e6b 0x192255ac4031569))) (q (q (w 0xfc40964f399912 0x23dc5a488ea9e77 0x24fc2c0891e9e7b 0xddc1bd81d89e7f) (w 0x25a64b485e09e83 0x177c29084791209 0x9b41c54f438bba 0x55a7a2c36306d2)) (q (w 0x22ea39bc7170e6e 0x76c1438f478536 0x16043774f49853e 0x19f633e86569e97) (w 0x26427a6c0310261 0x93433e4f4f83b6 0x22ec6db8a549ea3 0x14844334f53914a)))) (q (q (q (w 0x324a7a1cf430bba 0x324a428c89d10a2 0x21442ca893f1ce2 0x11dc43248519e86) (w 0x348a42dcde310b6 0x1ac52a489d89da 0x3d0e05482dc9927 0x23ea7aac52310e5)) (q (w 0x17742f0858108f2 0x2e662c08b989eaf 0x9147acc2ab0531 0x2b2656488729eb7) (w 0x6427aecb4911f5 0x3d860688f5f80f6 0xabc7b1c1f10535 0x1f4c27c85669ecb))) (q (q (w 0x318e63186509ecf 0x318a7b4c98b0d21 0x7945024c3f987e 0x10ac03a8e66940b) (w 0x15a468f84bb09a2 0x28ac1ee898f0ace 0x2cac50e8753161a 0x2264631c13d0b06)) (q (w 0x26547b38b969ccf 0x157c2804f67961a 0x26545868b970f86 0x13c3268be69ed7) (w 0x2f9e21086568c9b 0x3db6473806d10b1 0xb727b7c97311d5 0x160442e4f7183ae)))))))) (q (q (q (q (q (q (q (w 0x38e445b4f7390d2 0x164c2c7879c9c73 0x164e0a78f668b1f 0x218a7b3c14f172d) (w 0x37c4624f758806 0x5243c94f779212 0x347e3938d1e9ef3 0x1bac37784331019)) (q (w 0x3c9e15a8f268dd7 0x2874515842b0ad1 0x28ca7bdc57f1656 0x8046eb4f7d8496) (w 0x5da6ebc02701e2 0x280c7504f7f80b6 0x2d244684f8183b2 0x3e160a788bc9f07))) (q (q (w 0x3dfa7c3c05d02e5 0x3040b94f7f8706 0x4aa7c5c5a71f13 0xcec6284f8d817e) (w 0x3e3e1e6861298a3 0x4ba3b5c76b0525 0xb6c1b14f91817e 0x3e56029808a9f27)) (q (w 0x16c126867704fd 0x15a45cd856684ff 0x3c662388f189737 0x240a7cbc5811265) (w 0x4ba7ccc9010cba 0x25da7cdc54f0182 0x1aba7cec51f08e2 0x17bc7cfc2cd096a)))) (q (q (q (w 0x3e8e14f808e9f43 0x15fc7d2c57d0f39 0x212610e88489f4f 0x3ea649c85811235) (w 0x3eae1c2827902e5 0x1c6a7d6c0530011 0x257a7d7c15102a6 0x2232624c3a71892)) (q (w 0x1acc6234fb19392 0x284e50983349f67 0x1e4a2bbc57b0aed 0x3dec3ce4fb5895e) (w 0x1d40c181850e3a 0x6944464fb780de 0x3eee2c1888c9f73 0x12d4658817f0acd))) (q (q (w 0x534204856a9f7b 0x3f0613581d89f7f 0x24da7e1c1e51cd9 0x3f16496893512f6) (w 0x2374470897b11c5 0x3f2600f812c9f8f 0x210a6facdf51165 0x228a5fec0f517fa)) (q (w 0x128a7e5c8d500f6 0x23c04484390066 0x3f3e0d488729f9b 0x3dae29180d11ed5) (w 0x259a7e8c38103b1 0x24ba4b3cf6108ee 0x1ec4b3877b075e 0x21d429989048ef7))))) (q (q (q (q (w 0x3d8623b897692cf 0x1a4414886251b39 0x14cc4714625854a 0x219c299884e9fa7) (w 0x17742ef896708f2 0x3f5e03488569fab 0x3f664428533127d 0x39c27e9cfd310e1)) (q (w 0x3f6e2f085dd0b02 0x3f667ea85811fb1 0x3f7644285231229 0x254a7eccfd91fb5) (w 0x17742ef896708ee 0x6c443649538ba2 0x6a442741b18356 0x21f20d8c1b110a6))) (q (q (w 0x3e6448349678a46 0x241c7cc86f09fbf 0x5dc27780c49f33 0x6a43bd4fe182e2) (w 0x37b47ab477b8a46 0x3f547ec8f731242 0x23940a789209eaf 0x3f6665385149fab)) (q (w 0x1a442e814f10ad 0x15c242bc191031a 0x1ec6594fe388be 0x3f661e38fd89967) (w 0x279a7f2c41f08d1 0x39045c08c191e2a 0xf1c6308ca71306 0x75474c4e419d1e)))) (q (q (q (w 0x25a623b89689d33 0x196278ac3c70a29 0x25ac4e74fe784aa 0x23627f4c619139f) (w 0xa840e84dfb9bf6 0x17846a687dc9fd7 0x142453c4d4d88ee 0x85c3a64a798042)) (q (w 0x2bfe0738afe9fdb 0x292a312c0130c49 0x210c288812f09ce 0x18645524a4b81ea) (w 0x3fbe0118204954b 0x3da2632c41b18c9 0x39f47264f698c32 0x51c3124b5d96ba))) (q (q (w 0x29540c782910296 0x6ac03482a50906 0x1dbc55289950e4e 0x18964b587531026) (w 0x224a73ec2a5195d 0x2a5a7f8cb1f163a 0x197441f4ff38472 0x7e411286109feb)) (q (w 0x317e20a8c5e9fef 0x24427fcc41f0011 0x243a488c8810a46 0x148c4484ffb90fe) (w 0xfc401c489190d6 0x112a1f8c089011e 0xa0476d427d84fa 0x3b6e1bb8ef48897)))))) (q (q (q (q (q (w 0xd5a123c2ab048d 0x2141ac4357810a 0xd6e042835a86b3 0x20e21aac08506a9) (w 0x2144d44839810a 0x172e2e58da29353 0x3efa6d1c5c71bf9 0x2b41b145c98b92)) (q (w 0x31561ca8c549bfb 0x3c325a0c5c11681 0xad413f4ef58b7a 0x39fe17b8e7e84ff) (w 0x281265cc0851971 0x2145a64a058726 0x3b262e08ec8969b 0x369a01ec1a50079))) (q (q (w 0x21465e4da78b9e 0x1efe2de87be997b 0x3ac25d1c0851745 0x173c3604eb18b8e) (w 0x16fe2df88508b9f 0x1d5a360c5c51f79 0x16f46314757872e 0x318e1ca8ecc90a3)) (q (w 0x1d2254dc0851535 0x170478c47498726 0x2dee1ca8b7a9d9b 0x38c213fc37b04fd) (w 0x2147194e318b8e 0x17162e28ca89c67 0x2e62654c3971d91 0xe5c6d345bd8b7a)))) (q (q (q (w 0x2fae5f58c5e9733 0x3c922e3c5c71735 0x69442845c18b82 0x2e6e1d08e2490a3) (w 0x132427183a31841 0x2f444314c2194e2 0x9c613881d898bf 0x32be1528619195d)) (q (w 0x13fa6d3c65d1249 0x20845cf4bb5976a 0x3aac4574b9f9456 0x24ac40b883c9c4b) (w 0x11ec2e54eab9252 0x1f6e0a287da9d93 0x22786c27b1d51 0x7f47474f1985b6))) (q (q (w 0x235c29088da9e4b 0x1dce000877291af 0x3ef649585211229 0x20f25d5c3a71755) (w 0x7547984fbf8af6 0x3f6410f8e409e63 0xd5a10fcc611abe 0x1f6a720c3750276)) (q (w 0x22c444388ab0b16 0x173a3edc8b31146 0x14645e145cf829e 0x3a9e2c58ea69787) (w 0x291246bc8d711c5 0x181a7fec3a703b6 0x12ac1d386af0f6a 0x341a3dac5110a2a))))) (q (q (q (q (w 0x2c7c44b4fff83b6 0xb6c72c5001915e 0x40160d58a82a007 0x1ed2803c3a716c5) (w 0x3ec51150098be2 0x403623b85caa017 0x2162807cfcf1149 0x22ec47788f3195e)) (q (w 0x23402981c8995f 0x87410250118122 0x876741900e840b 0x404e16d80fb13f1) (w 0x296a80ac5d10e1d 0xa646b6846504ee 0x16f252dc253083e 0x67c66050178d66))) (q (q (w 0x29644fa8c4aa033 0x30744fc49f581ce 0x23a435980f50a22 0x3076290851911ee) (w 0x30a2804c0f52011 0x3eea80dc3230162 0x40447487bf1646 0x2b84625501d8192)) (q (w 0x6745214ae185b6 0x3a4c4f48d88a03f 0x4074474800911d6 0x407c064810101ee) (w 0x3a0c52188ef195e 0x14846f94caf9486 0x280a657ca43195e 0x39741b4837d155e)))) (q (q (q (w 0x88414d4e93849e 0xda46e181f10636 0x3a4e7498d411d42 0x407e1b2837d1f01) (w 0x239a810c24f155e 0xe9c235847708ce 0x76c192897912c2 0x2416d8c4b063a)) (q (w 0x21cc30c8e932042 0x160c3df4961843a 0xda47508dc292f3 0x25864b088ee9d27) (w 0x408607390210011 0xc8412781f1203d 0xc640f88e92a047 0x4084811800905b6))) (q (q (w 0x3e4c0045021868e 0xdfc667cccf1f27 0x25868108960a047 0x7c40e5824703b1) (w 0x296452582d50012 0x3d41a3831d0642 0x14cc47488731b96 0x408c2e885190a42)) (q (w 0x210a4b0c9610397 0x14cc4748873068e 0x258465748438a42 0x23cc04288d3202a) (w 0x32be7b088e692c3 0x25e44758d89083a 0x2c8c446902191d2 0x32407b81010012))))))) (q (q (q (q (q (q (w 0x13c6668574a04b 0x40a62488462a04f 0x15e42ba850b0b4a 0x3247a9902b883a) (w 0x11fc03a8f78a05b 0x29545cb86b50afe 0x23ac4be8b0d12ee 0x186473e8859205a)) (q (w 0xec45280c91176 0x21cc2998009020e 0x239c55f88eaa05b 0x3004474877b1ed6) (w 0x1c16d80fb015e 0x216481288a5205a 0x14cc47786191cfa 0x40423bdc8bb10e6))) (q (q (w 0x27fc2358b43040a 0x21642e88fe912ee 0x14cc47786191cfa 0x240ce88bb10e6) (w 0x2aac2ba49ff8ef6 0x23ac60083630836 0x239c0ce88a51ed6 0xb6c80988e91a9a)) (q (w 0x1dec2fa89ff000e 0x14cc47786191176 0x5da3bdc21d10e6 0xdfc0e08053199a) (w 0x2aae81089ff911a 0x32407a80e70012 0x2fd423f879c9803 0x2c344bb88010d6a)))) (q (q (q (w 0x23c42f88b2b12fa 0x374473871d1d5e 0x23a45558d4d01ae 0x23bc30c8e7d10b2) (w 0x21444ff4aab8076 0x25740b6813093ff 0x32bc20e89ed0aea 0xd9480f833b0062)) (q (w 0x2aac4ff88eb204e 0x39f442c8c010012 0x22944fa88ef0c32 0x2a920b6c8bb1b96) (w 0x262e45d88591316 0x22341bf81c11e05 0x23ac265885109ce 0x2aae19d8f4c93ff))) (q (q (w 0x300680f824b1f01 0xc462881c117f9 0x27fc25f8c010676 0x3d428880091316) (w 0x146429088e913ea 0x22ec6e588a502da 0x251c473416d91de 0x5dc2bd85b51082)) (q (w 0xb6c0048053009e 0x22341bf836506c6 0x33044528dab034a 0x30024c5c19f0ba2) (w 0x27d407a800918a2 0x36ac28c852111d2 0x5b40cf8cc11316 0x258480a85d10ef6))))) (q (q (q (q (w 0x1dee32d86fc82db 0x21b4435885110f1 0x225c42889189317 0x27b41d249ff915e) (w 0x5b44794bfd877a 0x39f480e885882db 0x333645d88ef0c32 0x372e473857b1431)) (q (w 0x35364758d4d161a 0x22ec4778619199a 0x40443b810111d2 0x25a2666c9610ba2) (w 0x23ac81588e71b6e 0x14cc73e88591ece 0x234c43988a50c32 0x333408380c911de))) (q (q (w 0x5b44b088bb202a 0x3d9c6a64969800e 0x23bc46988a50c32 0x15ec5b34ccd8a42) (w 0x2d9e2bc85750956 0x3b407a8ccd11d1 0x258445d80c912d2 0x11fc7d2496982da)) (q (w 0x17842ee871d199b 0xae26a6c5330196 0x22340e080531efe 0x1774235857b0b06) (w 0xa245a64e7d8bc2 0x32047db8a45013a 0x39f429085290a5e 0x3cd403a8d4d10e6)))) (q (q (q (w 0x1c9c3f988590722 0x211c3128f7b0fba 0x53c7b3896b132a 0x23bc46988a511d6) (w 0x3dfa312c03b1176 0xae40198c818b6a 0xc043124e7d8116 0x5b44b48961033a)) (q (w 0x3d846e54625a02a 0x1ecc7484dcb961a 0x2ff44ca8db711ce 0x144428a84bf074e) (w 0x372c28c852111d2 0x40544b4819d0c4a 0xe92312c9611176 0x124424585b51f12))) (q (q (w 0x19ba4b4c0531cfa 0x2d7c28a4bfd8afa 0xeac2018bfd0192 0x116c63a83a71bb6) (w 0x36dc473819308ee 0x6940a7888d12d2 0x21640cc900f114a 0x204c39387b3154a)) (q (w 0x23ac4b589950fba 0x22ec37188ef11a6 0xa7c7b44aa5833e 0x15d44738fcd08ee) (w 0x22342d6805312d2 0x403c6d588a5034a 0x67c2e888ef1d06 0x258480a8625154a)))))) (q (q (q (q (q (w 0x33342f0462582da 0x1cc407185210b26 0x1bc6a6871d0002 0x1f74393839100ea) (w 0x3d9c4b589951ef6 0x3fcc4784731829e 0x15ec2ba83fb0836 0x20044b587dd0bba)) (q (w 0x3d451149699656 0x148429988e910e6 0x25a46574a238a32 0x229439888eb1446) (w 0x234c45d83011d3e 0x5d2398c009012a 0xcc2da8f7f1fa2 0xe0c0b849698062))) (q (q (w 0xcdc19d81d900b6 0x223405a89690256 0x36ac45280e7034a 0x1cc40cf8a27201e) (w 0x40542e888ef0012 0x5b6312816d12c2 0x189605a81c10255 0x19ba398c0b512d1)) (q (w 0x159c2e9868b0c82 0x14bc29486190ad6 0x2a9628888e88c83 0x22925afc5190a42) (w 0x8140464bfd9f72 0x5b447942059686 0x23ac5ca850082db 0x2c3468a87c30af6)))) (q (q (q (w 0x3b443b88e9132a 0x17440ce89b30192 0x2abc0ec4caf92c2 0xde41be824f199b) (w 0x28521bcc24f06ca 0x1f423f857d0e5a 0x3d844bb8b0d1506 0x401a396c96b0fba)) (q (w 0x23a425585150c82 0x1cb428c852116be 0x53c064800d1ef6 0x204c4698f670722) (w 0x26543e9872712d6 0x30a2320c8470fe6 0x21cc07a85151ffa 0x1464290853311d2))) (q (q (w 0x1fcc32088eb1b96 0x1b8c47788a5108e 0x37b2320c03b000e 0x3d44368fd3163a) (w 0xa04320472d8192 0x94c776437986f2 0x405465783788c83 0x23a21bcc16d12c2)) (q (w 0x2162626c521189a 0x7c46268a831eca 0x1f7400482db1d26 0x3a8c0ec4c4d92d6) (w 0xe9c52281db1b9a 0x239c42c8f6508ce 0x3d84541832508d6 0x25ac3ee8fe912ee))))) (q (q (q (q (w 0x406a657c8470fe6 0x3ec5af85151ffa 0x32bc28c852111d2 0x32be42387f30012) (w 0x23ba68ac1c102e1 0x258480a8c4d195e 0xda21bcc37902da 0x32be1288c4d85b6)) (q (w 0x2ff26a6cfbb11d5 0x87610e90192046 0x67c0cc8f0317f9 0x372e16f82f105e6) (w 0x37b62908a410a01 0x12ac73ec5ad0ae5 0xc7406485011bda 0x2ff42e88dab1b96))) (q (q (w 0x67c0cc88e90a42 0x3fa419289950f86 0x3fa26f6c8e90a42 0x76c192860517e6) (w 0x18646e58c29063a 0x762748c8470fe6 0xe9c28a85491902 0x67c0ed81f10c0a)) (q (w 0x3d45fe85d11b56 0x3d47484c81a01e 0x36ac807821d1bda 0x23bc2e8819f0332) (w 0xdfc7c9421d8012 0xc944b486249bdb 0x2d447485211fd2 0x2bfc640832092d3)))) (q (q (q (w 0x67c513900f01ce 0x320480d8b5e9d23 0x3a4419283371fd2 0x186442387f312d2) (w 0x39c5fe85d11b56 0x23bc0cf8a27201e 0x1c5138bfd1bda 0x5b44b09015043a)) (q (w 0x239a0b6c379033e 0x87647888eb0de6 0x1cbc7ce848100f9 0x35c38e87170f3a) (w 0xcc0454379801a 0x5b60b688f28903 0x159a379c50b0ae1 0x26543e98b0d1786))) (q (q (w 0x3aea4b0cb970192 0x5b447a49698a32 0x23ac544897882db 0x16044e4835e944f) (w 0x3242e287bf0582 0xd2c389819d009e 0x11e420187ae9787 0x17c45e188e71bb6)) (q (w 0x216447484b511de 0x160439547af9646 0x196c1b589c907f6 0x9543298c0d0cb2) (w 0x1ebc478472b8696 0x1484513888d0e56 0x17d447588e9096a 0x1ebe382889e8e57)))))))))) (q (q (q (q (q (q (w 0x3302513c4f102f1 0x13c69f4bc3836a 0x1cac4524c81833a 0x36bc6a7472b95aa) (w 0x954339836906ca 0x148409e8b2c95ab 0x2cea596c8e9111a 0x2cee474888d0a42)) (q (w 0x177438e83ad1f4d 0x32c406e80d70f4a 0x1f0c47788e90a42 0xeb43c94d3f93aa) (w 0x32c43d280dd01ae 0x15fc2be87c3075b 0x353e4ca89d50bba 0x37406b83d70f25))) (q (q (w 0x25dc3e18cb10f4a 0x27542ee857f0afa 0x1c1448a4e91932a 0x290c6e88b491d22) (w 0x33ba748c17d0076 0x12d42f888f7104e 0x23a447890231a7e 0xec0b68e9111de)) (q (w 0xec69f8994904f 0xa62677c17d1486 0x2a3c0ec8cef0562 0x2cb441382551b5e) (w 0x23ac2fa872b02da 0x14cc804898a904f 0x208c3d78b0d0a32 0x211c4ff8e670fe6)))) (q (q (q (w 0x1ebe0be8a431176 0x33c4156848900c5 0x239c526846500a2 0x18e12783fb0806) (w 0x208c3da80f510e5 0x1f3c28c85330fea 0x18c2b483450fa2 0x23c42f88583027a)) (q (w 0x17d456a88ef111a 0x225c804889880c7 0x1464299813d10d6 0x208c7dd8b0d12c2) (w 0x2b5403188470fe6 0x5b456a87af0bea 0x18e2fa88270e56 0x5f45218b490dfd))) (q (q (w 0x21cc3718c1c868b 0x208c1a285330dfe 0x5f40b68a43108e 0x402443943458e56) (w 0x387a244c8ef11e2 0x2a3c0b68a4d155e 0x18e0318345049e 0xd162998c1d10e5)) (q (w 0x1f7a031c06311d5 0x12d435985dd173e 0x23a447888f71086 0x223425a8d0e8e57) (w 0x3dc57047af91d2 0x223daca430012 0xd145a447d1a026 0x1adc65d482791ee))))) (q (q (q (q (w 0x25462386af07ae 0x242f884b509fe 0x15fc7d489151266 0x2c344bb8b490afa) (w 0x211c41189950f86 0x211c41188269087 0x21ae25a8f2a904f 0x1f4459d8ded104d)) (q (w 0x28723dac0630f6a 0x1caa413c5810dd6 0x2447b82db0b02 0x100c6cb88e68e57) (w 0x23c481187af07f6 0x5b43da80630e56 0x1ed4031872b0396 0xd1c5688e028397))) (q (q (w 0x3ec625900303e2 0x1ed403181cb0012 0x1cae65780088397 0xd2c3828dd11085) (w 0x5b439581cb0602 0x23da3d7c7b500c6 0xe2447848439616 0x22661d3889791de)) (q (w 0x76c42185190a2a 0x400c19280fb1896 0x72c3d780090e0a 0x18c0b687b50e56) (w 0x214469406391d6 0x304c1d688a68397 0x1ebe5a488f6875b 0x1ed64698f671149)))) (q (q (q (w 0x14cc6b381010e59 0x3240038d668e5b 0x14844ca87c31962 0x3d9c45b484391d2) (w 0x359c47280c90202 0x37ac56949158e0a 0x1c5a4891492c3 0x5b44ca87270e5a)) (q (w 0x18c0e58843000e 0x210e1d384668e5b 0xec4588389075a 0xde61bc8390922b) (w 0xeb40ed8e850539 0x1f0c01d8d4f122a 0x2c342bf857d132a 0xde446e43ad88d6))) (q (q (w 0x3240ce83ad115e 0x1f0c2be857f1962 0x265458689770e4e 0x23a429082810076) (w 0xeb606487b486f3 0x30a40ed889908cd 0x25dc23583ad12c2 0xeb61bc89b3000e)) (q (w 0xeb428c85330911 0xde442387f31046 0xde639680630396 0x3f6a1d6c33703b1) (w 0x23a42908eaf12ea 0x119434b86548913 0x21ca32ac253083e 0x3d43d786978a66)))))) (q (q (q (q (w 0x33c4244865512c2 0x1cb41bc82530ce6 0x18c0b685f50396 0xac47b14379800e) (w 0x195612986948913 0x1484339c1cb0f5d 0x18c0b6870511d2 0x19cc382816c8d2b)) (q (w 0x21444b467380c6 0x25ac41d88268e5b 0x14a430286cf11ee 0x21442387f30a5e) (w 0x1a1c396863f11de 0x3ec28c8515074e 0x76c469870502da 0x3ec3398b5f2036))) (q (q (w 0xde403186950012 0x7c414b406382da 0x18c47543798562 0x19ce0038d8880c7) (w 0xd947c98695809e 0x241d789e88e5b 0x15d42558a63176a 0xdac4e5857b0ae6)) (q (w 0x23a447885f10e5a 0x20941178d608f5f 0x7641fd86a906f2 0xdec1bb85750956) (w 0x272c446857b0ae6 0x1ebc667836b197e 0x311a3d7c8f10be2 0x290a3dacb0d1cd6)))) (q (w 0x12240ec48279366 0x32fc446837b06ee 0x1ebc4138ccf06d6 0x5b447885f10f6a) (w 0x48991de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(23,65289410570967669760229511),(30,4612122900030191558685),(49,5030607100016894820942516664909856),(66,516155),(75,309514329630138465305336471574),(92,7859258829188820549779),(97,65289853396423623583121544),(132,963870386419859607),(134,12618009843415447429145),(155,1841989291971141638),(156,15089576277628300705802),(177,1010270902270517678032560750642),(178,162181455118376),(179,8154370701173644828811),(182,74962256289190918019096670),(202,10738720791),(214,1058442681200779430),(216,711652313672720417),(229,1523775),(232,222104838832168),(240,13208413748962376736809),(245,727942899128487870845396770822),(249,96768768680071),(257,8523413684433464967302),(258,69520909257093994834395270),(270,104580717454789894455574554),(271,9150666051479267893455),(288,32038452888361113923944458),(291,96218878451851),(312,130304208887976),(318,138554573168781),(319,8892389092256384262289),(348,72543223806133317556904076),(349,131953275027600),(350,95),(418,7505115544650904808391197938425945),(419,12416393279),(425,916185040805901156987932467227),(426,1414163272303001642),(427,1414163272303001626),(428,1414163272302936090),(429,1414162721943142426),(444,1085468127255675049),(451,138551150198940),(452,3948067154217207840806),(454,941344690761965702),(455,14429708423),(456,10551947470165694996494),(462,220457719136328),(470,833266547921584281),(487,103371422700298189270614038),(504,53198934889711963091337350),(506,123709286916303),(508,65289669010057027776749704),(517,32039633624114613744893962),(538,14314948153214964662301),(542,1135037413930393772),(549,131951059410991),(576,7674750846159474008204),(578,33853465102418673280843848),(580,22655884878913392291976395485333651256608291487776),(598,27506272503543844001349638),(623,8855446083207043825808),(647,2039904),(667,36271058496239748084465688),(683,9150634522432981614804),(684,1008925627905581208),(689,13651032017341363142683),(699,120410617757789),(707,230284353173706338266110836742),(711,1837521980522823709),(713,1967626492090249233019706968113183),(717,37480131907821365445066780),(719,123709756661965),(722,139103053766856),(724,139103993290957),(730,139103053611165),(732,1135028616763613340),(733,9298226489421435928732),(734,4612208489316584243260),(735,7140032177226189398194071995605024),(736,67797402372312750923445173886997069834),(737,423371354281533466),(738,3615971714397513334806),(739,104575478007445987801645062),(740,12765628834200420605963),(741,12322888959833724805134),(742,1012721393541556220450100592650),(743,27505977261052074471448593),(756,1013428127954157718),(785,62476251402708055010567876863376916520),(786,55616380669045303061651592),(788,36271648864101102147436584),(789,891425031574052344718489616454),(790,8338468814851498491950),(800,1058470171944280203),(806,130305953980587),(810,1135036313881665675),(823,61147003124512628533347499552801423432),(825,120410886193291),(826,1085496717980852429),(830,1058458625931321514),(841,1085496716839960746),(842,120410885939339),(843,83571004678233),(854,13651113082135461191735),(863,37783396502006285545832488),(864,856757873737670986537629917215),(879,131957033476281),(883,13651153624428450390066),(885,7707625169460437423097580949741640),(889,8117553798961654456471),(892,16443482301),(895,1974396),(896,28454928446),(904,213856219643910),(905,1035945575932575878),(906,216055242899462),(907,218254266155014),(908,213308745809960),(909,222652312666118),(910,224851335921670),(911,224853617901608),(912,309521583406480150505382707232),(913,3449143),(914,3481969),(915,3514655),(916,3547451),(917,8670811988390866665606),(918,8080637777971684761734),(920,76470461755878146359566473),(921,3350807),(922,3547417),(923,27202970889757340920266758),(925,3350811),(926,29319919523412165397839901),(927,3383583),(929,2547999),(930,10588710347877613125646),(931,1396148323769171990),(932,11437526291494759424041),(934,2103172047373022330904),(935,218256548134952),(936,216059672625224),(937,28991799358),(938,229255959691314),(939,6288294709540321106910483858055195),(942,3350823),(943,3186987),(944,1040450275608092807),(946,3350827),(947,3023151),(948,129204361674891),(949,3468267134875634810894),(950,1906744597028558015456429025345550),(951,3547439),(953,17531416866987303042629638),(954,168780672630856),(955,127008023109782),(957,1139544860908814445),(959,3547447),(963,1751932692720738310),(964,3416379),(965,13577366650333239771184),(966,13872496542762679066649),(967,136355885244595),(968,916110691831119367050493263912),(969,3099395317538511470598),(970,3187015),(971,218258695880776),(972,3252579),(973,222656742391880),(974,224306009833544),(975,10551929453568162258970),(978,1540281106246066246),(981,3383631),(984,3481935),(985,3514703),(986,542252799671764123945762537504),(987,3187027),(989,3383639),(991,29319845736440270485192726),(993,3514711),(996,132505379938449),(997,13356005721448725102666),(998,2842911),(1000,69521167570066619963097222),(1001,3514715),(1003,222108463186019),(1005,4868357726708106529163214493966366),(1009,3023201),(1010,396364600662482975),(1012,614085967227491212646754500640),(1013,1824024375511933004),(1016,299606879753503323454850826265),(1017,3449191),(1018,3481959),(1023,3383659),(1024,3416427),(1026,3481963),(1030,33853944816845430664527933),(1031,37480832969660159670714408),(1032,114363101438023),(1034,13355924648408021327914),(1035,1135030266030686301),(1036,12685009069),(1037,120410416455825),(1039,12483674175),(1040,3416435),(1041,3449203),(1044,1000367381845491118793814278184),(1045,225331384312137681361747558431),(1047,12416573609),(1048,299616551934922590019721297952),(1049,85770296074299),(1051,2842959),(1052,11585118278274758623261),(1054,4612231005665520762940),(1055,4612208495364099768382),(1056,4169401060405654708286),(1057,13960339527),(1058,1855551773738893372),(1059,28186492990),(1060,126455515504777),(1061,3800439155134609088574),(1062,63145794036037720617211347521329856569),(1064,3579078211953758560285),(1067,47524322875161557932398246693529968662),(1069,1080977169931051089),(1077,13651072556336153288754),(1083,1117015867252736089),(1087,8634085116382599127127),(1096,7895909108658951888924),(1098,129206173802669),(1099,8634112106092110004262),(1101,8855419025868775497821),(1102,9298262516566905512115),(1103,1135026963334570077),(1116,6715398548333900587023),(1121,9150548930945954291766),(1131,9150593984536695742522),(1160,8855401009271242760281),(1161,9298212923638247186507),(1184,95667176218673),(1185,12322934001327489499206),(1186,14832836817),(1187,13893189833),(1188,118761685925959),(1189,111227595520068409375907920),(1190,91276186993368266130579473),(1191,9150621011627119288416),(1192,9150621011629736509529),(1193,7140022271288023457882377219178528),(1194,113813212446865),(1195,3449209),(1196,36574286196931021798768688),(1197,8264979067335235330075),(1198,119311441690777),(1199,13577312604388730871887),(1200,69521278376644494559953030),(1201,299616551934922587820161171488),(1202,13872496542763753201752),(1203,8486186877131357364311),(1204,118211593576471),(1205,27716730942),(1206,3088695),(1207,36573880323514957748928556),(1208,4464634535077439062072),(1209,37782510941179012079419423),(1211,3579091737048506679328),(1212,29319808829440770737152022),(1213,13872496542763753201720),(1214,36574286196931022201487422),(1215,1914089222441615402),(1216,1058466323519676623),(1217,9150666051479267770566),(1218,119311240405195),(1219,119311240388806),(1220,123709756686495),(1222,116562259992721),(1223,3547423),(1224,129205167055014),(1225,91277699689437103546294314),(1226,28723363902),(1227,13893189703),(1228,87971601784967),(1229,1013431426757615773),(1230,10603716663),(1231,12215107647),(1232,1040450275608043655),(1233,1121516168412782793),(1234,120410416398475),(1235,1040440377856114857),(1236,11142315338119512449038),(1237,1035943925054292115),(1238,1044962120431952007),(1239,8043712770668483002454),(1240,123708951281809),(1241,14429905055),(1242,14020088512500382261301),(1243,13577348635934796931113),(1244,118211527385238),(1245,10551974489564368805902),(1246,88521223381088),(1247,121504357154906),(1248,123709622509772),(1249,1044962122311065775),(1250,132506184548448),(1251,1843312),(1252,103914385932346),(1253,309520072249205632218914324512),(1254,139100771729565),(1255,4464580491881910616120),(1256,100616656593031),(1257,55314591967526261657600136),(1258,3514721),(1259,309513421755069538678564274207),(1260,3383643),(1261,2892123),(1262,2842939),(1263,2580767),(1264,37783211930970660580843549),(1265,3099395317540793450536),(1266,1013431426891784399),(1267,1040449725382910154),(1269,120960977592525),(1270,139102919450829),(1271,3481903),(1272,11437814525719537303574),(1273,14765604954),(1274,69520134534379144507187334),(1275,15705358435),(1276,8486326530506415587462),(1277,3383607),(1278,3449175),(1280,3088727),(1281,842273747646120104),(1282,3800452647788931833870),(1283,1040432131183337622),(1284,1139531116342493384),(1285,15532437765679623749654),(1286,9150593984536427307062),(1287,2892119),(1288,3416445),(1289,4427475311459307946008),(1290,213310893555784),(1291,188574029463602),(1292,120960977592459),(1293,968389932254576791),(1294,3579091739247529934880),(1295,1053945129088696458),(1296,842269349062525062),(1297,8080498143838818017369),(1298,12215238719),(1299,9039895505146307911820),(1300,2892111),(1301,3416411),(1302,27808651550416138681237526),(1303,13208332673172088709158),(1304,138554908500148),(1305,842273747042107549),(1306,15100797073),(1307,1044962120432017583),(1308,127005875364010),(1309,1035947767908458579),(1310,102816082608267),(1311,15100354663),(1312,14630445139),(1313,11678236735),(1314,13208413754460270542886),(1315,1053929181136314398),(1316,1053965465020031072),(1317,65289927187904618030137497),(1318,102816149790859),(1319,972895731307430035),(1320,118211795427475),(1321,134702658117778),(1322,3468267126628559273998),(1323,842274297670189203),(1324,842274297670213779),(1325,76171182131349388753494155),(1326,1080987070167130256),(1327,37783396384898949862441016),(1328,127007553347719),(1329,1053958323832209555),(1330,14698496083),(1331,1053962173465280650),(1332,6494024117452704669832),(1333,87421711753366),(1334,118208171581593),(1335,136351858475181),(1336,1053962723422486666),(1337,1711436585998450748),(1338,1049465171377447046),(1339,8486484158686758821927),(1340,119310837670039),(1341,968361341193633926),(1342,118208171532426),(1343,13893156945),(1344,12550873269),(1345,106389641527148872540094481),(1346,1918659564040838266886),(1347,32340684347767820887670790),(1348,1302551),(1349,91277847263391892178780174),(1350,1612380482732572742),(1351,842273747780321437),(1352,100615985488010),(1353,114363102060679),(1354,1666400589724663858),(1355,1630361895893024810),(1356,896317493198766215),(1357,1396148323836420118),(1358,132505379938511),(1359,3121467),(1360,14020088509751603503133),(1361,129207314800838),(1362,118761349890134),(1363,11745411115),(1364,109413219557511),(1365,65288746528713412862705809),(1366,120410953302163),(1367,11745444009),(1368,968389382498336903),(1369,37783101309054662612598832),(1370,109411771653779054783848495),(1371,134704537428114),(1372,132505044328583),(1373,87421443301514),(1374,3948026603128125538351),(1375,129207314825423),(1376,14020088508102268911676),(1377,129207382008013),(1378,123709756268691),(1379,124258102853734),(1380,136349642858551),(1381,11208482951),(1382,968386083359498375),(1383,1058466322915647686),(1384,136351858401432),(1385,8486470663288824971398),(1387,102261762416683),(1388,129755929460842),(1389,972895730905194646),(1390,1013428127551529110),(1391,13577366650333239574576),(1392,69520134534379144305860742),(1393,127008023109834),(1394,14429708426),(1395,118211594215559),(1396,123709890977992),(1397,995413729243398294),(1398,12416622650),(1399,6899911046515666509959),(1400,14698561741),(1401,86441406115155032525709329),(1402,15101304991),(1403,1843324),(1404,15100485749),(1405,15235342503),(1406,1080963428250878096),(1407,828762948898070675),(1408,121510196502728),(1409,1843320),(1410,15100518517),(1411,13872496542762007986201),(1412,123709622419609),(1413,4612231005665252327480),(1414,3579091739248066805792),(1415,3468402267056396288026),(1416,3948017612972844769342),(1417,4612122917624525439038),(1418,27506161805062804009533446),(1419,127007620407335),(1420,109412682498185),(1421,29319698144468883111936022),(1422,10551947470165694996502),(1423,86441664356061815668711446),(1424,123153624793184),(1425,10671595665),(1426,64987548258139110620332170),(1427,1040449725517127830),(1428,12765709902292852490266),(1429,27918057534),(1431,900821639964467334),(1432,32039412254177976394006534),(1433,1139539913509396685),(1434,1139539913509298381),(1435,87421443293329),(1436,13577312604388663763017),(1438,909820593754480779),(1439,1085494518957400233),(1440,12987052816778052313120),(1441,1035925232752582790),(1442,557137701925110516157045162118),(1443,37782510954694209008042013),(1444,4612122917624927993888),(1445,423371354281492506),(1446,423370803921633306),(1447,3468267139824309649430),(1448,36573474423075646063656985),(1449,118761685926023),(1450,113813010128967),(1451,120410483581133),(1452,15975159621249294188566),(1453,8486475169637500305608),(1454,69520097645399546329940136),(1455,945838393240854617),(1456,86441553801710807428620317),(1457,13208413754460270772294),(1458,824256049930616982),(1459,542278791539978836228115267606),(1460,950360688727310483),(1461,1040455771153162409),(1462,8560329705974331457736),(1463,1040455772629491847),(1464,1121496923670519958),(1465,1080992019110232231),(1466,12765561280205473407007),(1467,614085967264501865862003212471),(1468,100949475365906288218857546),(1469,11437373169657520209951),(1470,73752592536779443454320793),(1471,8707921672962785788108),(1472,1040450275608510671),(1473,86441110967250403264249873),(1474,12215124031),(1475,1842020078430904330),(1476,56831271407087194713720835609845137439),(1477,309517654766501283884396142621),(1478,26297235985448724523532298),(1479,3911169165215450349574),(1480,127558852591655),(1481,127000640020519),(1482,14765744211),(1483,3468267126628559306774),(1484,355810211233259542),(1485,1008923428546789520),(1486,36573400654127492019470361),(1487,1032479775975996668371545055314),(1488,492728548786953075409384194062),(1489,940939013525403954273120116765),(1490,14020088496555785945139),(1491,9298240006267967611082),(1492,9298240006267967471818),(1493,118761684787223),(1494,1842002487586930694),(1495,1657454962584387664),(1496,225331384385924658206408327174),(1497,27506272508047443628711954),(1499,100616052662407),(1500,136901614297260),(1501,37783101309060161110409278),(1502,111225787599529900205940815),(1503,30830486416546749686562822),(1504,76171182131347190535807180),(1505,100615985537177),(1506,12765709898993713274909),(1507,3039579),(1508,6775131975356348764950071230414920),(1509,931039717331005828323848421448),(1510,972895731106177177),(1511,113652604392412726822567977),(1512,14020088512500718198876),(1513,981903480452710598),(1514,1085494518957662409),(1515,203424886317172),(1516,6789226074074862731402),(1517,1121523315976626377),(1518,968386083359547545),(1519,972895730301067417),(1520,1044962121573015718),(1521,12322848430735546228806),(1522,1012735900909727103666564030482),(1523,1062978719373934731),(1524,116008611299462),(1525,1135036313882026189),(1526,6775141880085588885621298107613254),(1527,7674768884197953249416),(1528,986406530055225478),(1529,118207567044679),(1530,1630361895557636173),(1531,111225787599529898527817745),(1532,129207382007947),(1533,70124486732194071539032209),(1534,86871888371745),(1535,127008761258150),(1536,1139513522344231051),(1537,1040450275608019079),(1538,103916064104594),(1539,842273197890289810),(1540,102816552403090),(1541,972895730502123655),(1542,129205234262155),(1543,118207768879242),(1544,129207717552333),(1546,8634040113378721489070),(1547,13577366650333038387277),(1548,1040451375187288265),(1549,118761684885527),(1551,14765744203),(1552,8634062632476034089098),(1553,139100906021032),(1554,121510733349021),(1555,55497418992198156086805039802011418694),(1556,837770147146154130),(1557,8523233532199885226119),(1558,1040433780786192519),(1559,120960977551443),(1560,1540278906014392339),(1561,136903762043084),(1562,1121523315976511686),(1563,1040450275608289415),(1564,12987070831177098764368),(1565,8560329705974532849870),(1566,136903761952921),(1567,9335110971468507898056),(1568,3579060207452397232153),(1569,10551929453568162258958),(1570,17531343052985563827470346),(1571,522471439153643582),(1572,911193692718559914615343013959),(1573,842273746773524627),(1574,102816619511955),(1575,616567892894588971334980010152),(1576,65288746528717261354746001),(1577,8265069165717538734161),(1578,86441664356074460052430873),(1579,130306826453197),(1580,120410550649032),(1581,6494033124652764766344),(1582,124829265653040831970082903),(1583,940905157330561774439864434704),(1584,1044962122311327951),(1585,11437373169657520111647),(1586,71032730817082911062605962),(1587,1612347497450889286),(1588,118211460325511),(1589,127008023118031),(1590,9298240006267967594703),(1591,279807093454717274161278091281),(1592,120410080870557),(1593,6937391252185562137352696987500616),(1594,12322934001327489499150),(1595,129206576603275),(1596,1040445877025063113),(1597,76473708738656327737770163),(1598,129207382008015),(1599,59485062437019035034756677438475403335),(1600,7490220367673455534219),(1601,93696067932079866765565974),(1602,12987016787981905813536),(1603,75264635327071961598066839),(1604,13960339531),(1605,121510599155912),(1606,129206509478033),(1607,1058460275534569670),(1608,1085495067505197165),(1609,28412671625748202878320657),(1610,13892198471),(1611,127007486197895),(1612,120960977641619),(1613,623996741318188052621787824276),(1614,1040455772629557383),(1615,1044962121035997319),(1616,119861331779730),(1617,1040450275608486035),(1618,500916249596007452945182734355896176640080),(1619,9150666051479267909830),(1620,279803768724178316658479456278),(1621,1121523315976560841),(1622,130306356682952),(1623,1058448729051619475),(1624,1540281106246066198),(1625,279803768576604378913216659487),(1626,13577348635934461657136),(1627,3394610784962370650134),(1628,232760536037143348928926007322),(1630,423371354281426970),(1632,100616052662425),(1633,1117024664621359281),(1634,111611974123661),(1635,104575551798932480008347677),(1636,116009685147786),(1637,972895730904776839),(1638,98967791960234),(1639,846779546565206150),(1640,1013428126947156118),(1641,74960116147105199498666038),(1642,129205167079599),(1643,70730204169238078947467402),(1644,14020088505352482938909),(1645,118211392749703),(1646,118211392823431),(1647,129205167079563),(1648,1116992771535577142),(1649,1842004685268148230),(1650,14020088496554242416693),(1651,1824007878944710662),(1652,123709890822301),(1653,103916399665322),(1654,12550840490),(1656,132502896590993),(1657,129205234262191),(1658,1058472370967634059),(1659,1693422187489067096),(1660,968374537145409671),(1661,10671562899),(1662,12618117932005862875158),(1663,1035927981598785670),(1664,8671005642625087791238),(1665,32039412254177976394047494),(1666,109413152407687),(1667,1053944579131490442),(1668,132502896558225),(1669,1044962122311000233),(1670,15100797085),(1672,71032730812578761746538634),(1673,102816552444043),(1674,6936682920978861400204),(1675,7674741838960152158348),(1676,128106460790951),(1677,1040428282691272873),(1678,66498447071048940081250442),(1679,129660651740331165289259022),(1680,1040448076048335047),(1681,9298262511619103187123),(1682,139102919475400),(1683,120411087585480),(1684,968374535333232778),(1685,118209782145162),(1686,1896072624640639014),(1687,1121523865061097589),(1688,986402131471908998),(1689,972895730300936330),(1690,8597218681173656813736),(1691,15975159617400802197518),(1692,896344759033901351275193958474),(1693,14429708435),(1694,1135011021960085660),(1696,98416425255046),(1697,14698537162),(1698,1121496924475826326),(1699,554660008236449403129769853064),(1700,14020088509751536091181),(1701,69521315270132641979064454),(1702,119857237205085),(1704,1040432681274695830),(1705,7933036814229268979851),(1706,1121493625538412688),(1707,1396148323836420134),(1708,968391031765778567),(1709,8892339564757392293904),(1710,1135039063399309484),(1711,1040455773166624934),(1713,69823804979453883109982342),(1714,203423811911730),(1715,69520097640890996886749318),(1716,31131758528153741401669642),(1717,981902930159517831),(1718,1062978720112394410),(1719,299598718729367594470465421318),(1720,3468267135425726201894),(1721,124808462950539),(1722,1044962121573064870),(1723,128107534688406),(1724,130305685299339),(1725,9298240006267967332522),(1726,1666430276807368786),(1727,1040451924875952278),(1728,1040451924875460755),(1729,14161272979),(1730,139102919409821),(1731,1040455769877831815),(1732,120410886193298),(1733,1657439569421631536),(1734,14698537099),(1735,963870386017198219),(1736,13892198475),(1737,828762947891486858),(1738,8486511180284925698087),(1740,11585118260682304167978),(1741,851282596503937190),(1742,30829600828698431366184966),(1743,129207784546474),(1744,927828394320977935),(1745,12322906976431257542726),(1746,13577312602188029493265),(1747,8634085101539662078048),(1748,12617969311018801094687),(1749,123155906691105),(1750,106390084249006641569333277),(1751,1085496717980573866),(1752,1080994218401956011),(1753,113257281757265),(1754,9298240006267967250602),(1755,113260301246479),(1756,23575750664013640577925126),(1757,164378196393990),(1758,17531121683048928624328710),(1759,6936818044912748806290),(1760,11812552750),(1761,842272098110234792),(1762,1974368),(1763,132499272048727),(1764,10671562887),(1765,56221655204063914161348641),(1766,837765749569536138),(1767,100616522227758),(1769,1139539913509036205),(1770,139100771688618),(1771,8523328107792261324935),(1772,8523413693231168536710),(1773,126458199138375),(1774,127008760971335),(1775,842274847224881318),(1776,12550791341),(1777,1080977166776803345),(1778,100617059385479),(1779,123705729687702),(1780,6863013050369096958087),(1782,9334894775043202564230),(1783,2039932),(1784,1015928),(1785,12282224726),(1786,8855148803289835233310),(1787,14698561611),(1788,12483739711),(1789,8265123232005697019962),(1790,103366643605651),(1791,118208171425926),(1792,7342632904284292964490),(1793,102816753746088),(1794,8043753311868604825746),(1795,7600878270131204579382),(1796,6936818044912748806295),(1797,1035927977034801206),(1798,240188176162233725026115518486),(1799,2072672),(1800,1058470170803527855),(1801,986399381686542483),(1802,8633787863964255625246),(1803,65289927304997658451706002),(1804,127005405601927),(1805,123709286916241),(1806,96768768532615),(1807,1085466478122492072),(1808,1085496717980590253),(1809,129758144512139),(1810,8486430102296889712670),(1811,1044962118284271751),(1812,13577348635934797389872),(1813,132503232192657),(1814,65289410570967669760229521),(1815,8043492043707663343646),(1816,12765628834750780792858),(1817,11585037196439035723823),(1818,569518312498405754068423786696),(1819,13355929156955920621615),(1820,9298140884736309698590),(1821,1121523315976298665),(1822,129207314809039),(1823,123708951314577),(1824,11585118260681968443421),(1825,1117015863091470423),(1826,5829855740962542395422),(1827,1080981022584717456),(1828,7896134288640320413774),(1829,134704805863570),(1830,837770698043064486),(1831,7895918098815776399390),(1832,129204428857483),(1833,8892344068353730928655),(1834,15637799081),(1835,1053962173465305226),(1836,968375087236792467),(1837,846820508149031752095234646038),(1838,846779546028138630),(1839,1135030265493815389),(1840,8855364996965891448886),(1841,918845935957803149),(1842,75263159357832243644145800),(1844,87421443252359),(1845,14697603155),(1846,1612347497450889254),(1847,15772377295),(1848,9298086833846011830353),(1849,623995531137845708197954027668),(1850,1040432681274720431),(1851,70730646931632093517660294),(1852,10671538209),(1853,12282224787),(1854,139102919475357),(1855,103916131229846),(1856,13356577678601401155626),(1857,1302561),(1858,114363102224523),(1859,8486466158037581258886),(1860,8523238036351483216022),(1861,14027071584),(1862,85768416796697),(1863,9150666051479267508390),(1865,1139513522008744104),(1866,9298276032309361516649),(1867,69823804974949733793865862),(1868,1040433780853498025),(1869,8707921672960638042284),(1870,12282224778),(1871,100615985381510),(1872,139100771754162),(1873,828762948898177171),(1874,968375087236694151),(1875,14020088512499241410589),(1876,9298240006267967209642),(1877,5111781306087595876900753174413372),(1878,1062942976655351883),(1879,1058472370632253579),(1880,3357663246472329019406),(1881,8486430115490425069607),(1882,981870484633411611),(1883,8265123242997524987979),(1884,1085484072456224913),(1885,118761685925911),(1886,711654509138894875),(1887,6862891406993494630427),(1888,69518842685763405895426071),(1889,1008885483583037465),(1890,11437445228900892729391),(1891,1630414672786972714),(1892,100949475365900790123339790),(1893,28454928443),(1894,12987052816778924777545),(1895,6899911046515666370695),(1896,1819518574713471015),(1897,968358042658816138),(1898,5111721883152100232447106416279697),(1899,129665559276916373820473366),(1900,10603716655),(1901,102816485187731),(1902,1080965627274182828),(1903,118761685672083),(1904,309519165923775795572653817873),(1905,846764701413113949),(1906,1824026575072108616),(1907,1135036313881764015),(1908,9298240006267967193133),(1909,1837537373954220104),(1911,1040432681274515591),(1912,13872496542762075299913),(1913,1085494518957334697),(1914,106390084321065885076029457),(1915,10847144907794660253719),(1916,15089702393262884872232),(1917,9150666051479267631279),(1918,9150666051479267565734),(1919,1842038771873669164),(1920,123617277286611945135743031),(1922,203423812059234),(1923,837770698042949779),(1924,1751930493697449994),(1925,1914089222441812010),(1926,76171182140359338062487722),(1927,15053002578592818323462),(1928,299610809242095478857383075846),(1929,100617126535303),(1930,1040450275608486038),(1931,1058470721700380843),(1932,842273747645841542),(1933,37783101309056862575353898),(1934,63145347823023719496319548222385512474),(1935,1823983689688825871),(1936,1013429227197423769),(1937,104576031414278396255363103),(1938,74962256293718160435437736),(1939,8892267487368991449233),(1940,127005875372207),(1942,65289410679054060817121425),(1943,3948067154217476276266),(1944,837770698043023529),(1945,103916131229862),(1947,27716730939),(1948,13356379571894910541866),(1949,65289705903524282327285908),(1950,9298140851200600817696),(1951,9298276025712023183453),(1952,103916399558813),(1953,100067639189653),(1954,1135009922515615900),(1955,11812519982),(1956,3288653839),(1957,14020088509750865256508),(1959,129205167054887),(1960,1058458625931436205),(1961,62266099888711475753386006),(1962,83569393999959),(1963,58491143595840572172175143682689450016),(1964,96218878656657),(1965,102816082665617),(1966,539804121420258869233504993312),(1967,708130115142863273691581767702),(1968,34155733495850322625019936),(1970,100617059377297),(1971,28413114347620815381717014),(1973,240188780735823985785763520537),(1974,113259361722383),(1975,65891069291908865890451487),(1976,100067572031634),(1977,9298140877039728304144),(1978,8633724794875492786192),(1979,8043744286519219970071),(1980,225330477396380492665574211590),(1981,29319919523410516331724826),(1982,6899906537418212483211),(1983,9335043388333549133969),(1985,623976789503702350425024282656),(1986,6863008500583537827867),(1987,8117490718327281189009),(1989,8080633258976881090700),(1990,55617266144289887205113992),(1991,1044962121572728967),(1992,65288783476248604570755222),(1993,846779546564903046),(1994,7674566196924947456136),(1995,9298194897145512566875),(1996,940910601039015841510602686524),(1997,75263491412736369298186390),(1999,13651032017342168522807),(2000,13651612981694099316791),(2001,936836693155217457),(2004,9298212975316300472413),(2005,623988277693617491513454076052),(2006,707145415577936006),(2007,1824007880823758854),(2008,103912170799132),(2009,4612231007864678400062),(2010,26297199078447575642226694),(2014,9298167937122211668057),(2015,8154023897059805347900),(2016,98967926169768),(2017,13208350699117684908079),(2018,931005871798913197877985361976),(2019,931005871798895159290219675704),(2020,65288156192370657376403591),(2021,7600896314764337471503),(2023,83569393541151),(2024,1139514621117661341),(2026,9298140900131283918875),(2027,6862837345655286128655),(2028,74962256293718162583183510),(2030,9298122867041077305433),(2031,9298240005716868702286),(2032,56826155070416368893575308),(2033,8117553796213345214663),(2034,129206509420683),(2035,1058470170803527819),(2036,36574175471425635465281592),(2037,14905478146905801613352),(2038,3874072990348069928984),(2039,1035937327380496551),(2040,708167594684214036332414230550),(2042,37783212016547850399481918),(2043,1040455771018895529),(2044,1058459725509836934),(2045,8634085150470546735193),(2047,1053944579131260967),(2048,5801338646820774734523060243922966),(2049,968376736571383955),(2050,106389641527148872540086289),(2053,986407080079843475),(2054,100949475365906288218857486),(2055,86871619936289),(2057,69521167570066619963170950),(2059,4612231007314721095740),(2068,932356187030601873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517773,get4 s2517773 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517773 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc5fc8d830011 0x1cb41b589cb0af6 0x10846c447af9486 0x2266657872b104f) (w 0x1b4c25585fb09fd 0x15ec41687c30ae6 0x2c344b589950f6a 0x1acc47488990f5e)) (q (w 0x33d439587d08f5f 0x23bc03184890f5e 0x2a3419044898d66 0x311c41283470fea) (w 0x23bc47885f10d52 0x13140048cf50f5f 0x145428883a70956 0x14cc474887301ea))) (q (q (w 0x1acc24485190a42 0x3622244c06311ee 0x32423dac0071902 0x1f4636986ed0c2e) (w 0x1222412c007104d 0x23a2244c16d0e0a 0x23c427f842117e2 0x12ac62385f10bf6)) (q (w 0x1b4c2bd85730aea 0x3cdc41686b3161a 0x17ee4ca87c311a6 0x211c41188f7068a) (w 0x18c244881f11de 0x2142fd88ee868b 0x1eba2fdc8f711a6 0x145425583a70caa)))) (q (q (q (w 0x21cc00480f516be 0x14842998a2311d2 0x23dc35985fb0a32 0x2c45b445fb8bea) (w 0x12242fd83448f5f 0x18e0b6870500c6 0xd161f383eb0261 0x1182244cddb11cd)) (q (w 0x165444645fb953a 0xd141e9481f91ee 0x209e7418a42868b 0x23ac47b85810d81) (w 0x2cac4fe8a2b114a 0x23a42908705108e 0x18c4138e8302da 0x17447158daa9133))) (q (q (w 0xcdc6e5831e922b 0x23c1028915151e 0x258402984971d0a 0x17446d5819f0012) (w 0x3a0c80780f517fa 0x23ac80b88f6840b 0x36ac0cf8ed506d6 0x1c1448acbfd0ba2)) (q (w 0x226410280b514a2 0x209c741900f17fa 0x31da102c06302da 0x3efc4e44827892e) (w 0x1324396857306d6 0x105c63848998696 0x25d62a4895d12c3 0x25d46288f7d03b1))))) (q (q (q (q (w 0x226407a89f905aa 0x2452180531f16 0x67c80785d11b56 0x118244cce8317fa) (w 0xe9c2448497083a 0x3bac1b7883c92eb 0x1b4c10b861f0666 0x3cdc41686b31616)) (q (w 0x262e73e88f68667 0x1c5438e87810666 0x25d42818c3101ba 0xec47484c90a42) (w 0xcce469884713fa 0x229419980f513f1 0x23bc088816d0602 0x403c0298f8b1486))) (q (q (w 0x22646e58bfd033e 0x8147418dab0012 0x403a199c0630ba2 0x1f423c0ce8313ea) (w 0x5cc1b580830102 0x18940198c2502ea 0x23dc3598b0b064a 0x3cdc416883b0e0a)) (q (w 0x36ac0cf88d31446 0x2d40738a430ba2 0x1e047418bfd201e 0x5b403182050666) (w 0x8162f888148103 0x23ac478833391ce 0x72c24b8b2b1002 0x3944117824f011e)))) (q (q (q (w 0x2ff40cf8cf100a6 0x17446d582b311de 0xd1e1a38a588f03 0x23c447b85f11f65) (w 0x37b405984ab068e 0x39c477872b05b6 0x2ff48078009016a 0x2d7c4b786d2868f)) (q (w 0xdbc1b984ab085e 0x20f45948567107e 0x23dc26785810d66 0x23ac469814f122a) (w 0x28ac4b5882d114a 0x39c38281cb1656 0x2ff48078009016a 0x3a0c4778781068e))) (q (q (w 0x1e060b680630102 0x6be44681af10b1 0x3e2c04780331d71 0xacc678805314d2) (w 0x36ac5fe83470fa3 0x1e04741900f0ba2 0x5b4031819f0102 0xc471081d8868f)) (q (w 0xc942f8862511e2 0xb043598b0b0d56 0x39c05982d71316 0x125c2334899816a) (w 0x13fc1d38489122b 0x226425584c511d2 0x288c42389fd1046 0x67c3e880090bea)))))) (q (q (q (q (q (w 0x17446d58bfd11de 0x72c0b68081201e 0x18c3c08e83068e 0x20625c8fb480c7) (w 0x23d20e5c3a71229 0x7ec683434780c6 0xc7c74482de8f03 0x18f436f81d503a6)) (q (w 0x1b7e1278368863f 0x4b244cc5f116c5 0x3ec6a5491589ce 0x272e651800892eb) (w 0x129a4f4c4c50ae5 0x12fc1fa49f5962e 0x288e5b58e9893ff 0x356256ac41d0ce5))) (q (q (w 0x335445d4b179c3a 0x2cee0778b36965b 0x2445b4c27500c1 0x93c67f4bb58116) (w 0x30761f2850c9827 0x31a640c27d1ad9 0x31e096813305f2 0x22fa648c2bd12d5)) (q (w 0x38c44904ac99592 0x2e2a651c939120e 0x23c447388f70cba 0xaf4479888d11d6) (w 0xaf40a785669717 0x32ee58e87cd195f 0x6c443d8ec31159 0x21cc0d088a48363)))) (q (q (q (w 0xd4456041a1911a 0x1f4c41d86491c62 0x3b2c4ca896b100a 0x25ae15e865d010a) (w 0x32fe48e8f231165 0x16da677c0ff1a81 0x1daa67ac39f0742 0x25aa3b5c2bd03ca)) (q (w 0x3bd442c496b8806 0x34fe70a88b29a1f 0x24726a5cda7124d 0x24d26a7c8fb08ee) (w 0x100c3e54cbf997e 0x35860a788a49ab3 0x22fa6cbc3c51599 0x369e15e8ac9169e))) (q (q (w 0x4b26e5cbfd11d9 0x22ca6e8c0b501d2 0x302a6f5c8a708ee 0x21044794c0b8206) (w 0x2f144534e1591ce 0x79442a4bc5911e 0x1dac45f4e3190c2 0x399e76c8db711de)) (q (w 0x3a46029805b04b1 0x144428a84ab1741 0xf344d64ba1857a 0xf340ff8614935b) (w 0x352e6a5892a9d73 0x13a627184e916b5 0x3b060f28ec1115d 0x2332761cda1051d))))) (q (q (q (q (w 0x21ca776c92f03ca 0x1e644054bcd979a 0x2c3e15e8b0e8f33 0x38d2717ce2f1161) (w 0x20e271acb5b09d2 0x306254fcea7153e 0x20c2753cce91336 0x3ec0044831857a)) (q (w 0x632781c32319f2 0xaf40c8418d857a 0x13fe15e84fe8323 0x17722f0c2bd0bc1) (w 0xaf40c745dd857a 0x64e15e8192831f 0x159a2b4c2bd0ad1 0xaf42b24567857a))) (q (q (w 0x177e15e85de8acb 0x140a2edc2bd0bb5 0xaf42824503857a 0x140615e85008a0b) (w 0x11622b5c2bd0ad5 0xaf422d4459857a 0x115e15e845688b7 0x295222ec2bd08b9)) (q (w 0xaf45864a55857a 0x2a0e15e8a82961b 0x2c7a585c2bd1615 0xaf45a74b1f857a) (w 0x2d4615e8b50969f 0x25c24f0c2bd13c1 0xaf43a94971857a 0x211e15e88468ea7)))) (q (q (q (w 0x2652595c2bd1655 0xaf43804995857a 0x2fb615e8bec8e03 0x2f925e4c2bd1791) (w 0xaf45a64be5857a 0x2e5e15e8b96969b 0x2f8a5d1c2bd1745 0xaf46134be3857a)) (q (w 0x3c8e15e8f36984f 0x31ca637c2bd18dd 0xaf44bb4c73857a 0x331e15e8cc692ef) (w 0xe225ddc2bd1775 0xaf46234389857a 0x258e15e8962988f 0x25f250ec2bd1439))) (q (q (w 0xaf43b6497d857a 0x20fe15e883e8edb 0x2d2a41ec2bd1079 0xaf465c4b4b857a) (w 0x315615e8c549973 0x3b2a770c2bd1dc1 0xaf478d4ecb857a 0x3c7615e8f1c9e37)) (q (w 0x2aca55ec2bd1579 0xaf44eb4ab3857a 0x1cf615e873c93af 0x35c2795c2bd1e5d) (w 0xaf42c94d71857a 0x281615e8a048b27 0x3dea797c2bd1ea5 0xaf465e4f35857a))))))) (q (q (q (q (q (q (w 0x324e15e8c92997b 0x3daa4a9c2bd12a5 0xaf42e14f37857a 0x3d3615e8fe88b87) (w 0x3aaa7a9c2bd1fe9 0xaf472d4eab857a 0x3d8e15e8ff09cb7 0x36b242bc2bd10ad)) (q (w 0xaf47ab4dad857a 0x273e15e89ce9eaf 0x2e7a5a3c2bd168d 0xaf43904b9f857a) (w 0x18e15e80628e43 0x87244bc2bd112d 0xaf40b6421d857a 0x3d8615e8f6082db))) (q (q (w 0x3d7a7b3c2bd1ecd 0xaf45b34f5f857a 0x3da615e900496cf 0xd1a7b5c2bd2001) (w 0x347c4ca42bd857a 0x347e3e98994868f 0x140a7bdcae91c69 0x6e44464f7d8f86)) (q (w 0x3e260118a989f03 0x38ca7cec1a710b1 0x23c444688d306ea 0xebc2824fa591ee) (w 0x27764ee8cc69f4f 0x1d063a08a2b0acd 0x331e0c68b1d1d7d 0x279a75fc06b0321)))) (q (q (q (w 0x2eac22d4fb3881e 0x3ed602981729757 0x1e72753c5a31d4d 0x116a295c52b0a62) (w 0x338c2954531874e 0x396616b8e589f6f 0x1a3a527c0fb149d 0x1f7440985df086e)) (q (w 0x40c6654fb988fa 0x3eee03d845a9997 0x3efe236857f0bbd 0xc7428882f51461) (w 0x15ec56042f58e06 0x3f4e09d818e9f9b 0x6427edc2211e61 0x1c08347458e8a))) (q (q (w 0x1f742f04fe98006 0x11dc7f9c73f1fe3 0x28c3c94f5f9ebe 0x2643c94ff589a6) (w 0x131459344dd89ba 0x18c419d8bfa9ffb 0x28a42ef463183f2 0x144d58ad297f7)) (q (w 0x40160db8196a003 0x32c08b80990319 0xbd617a86e08133 0x14844ca89d50bb5) (w 0x5cc4a28134a00f 0x40464a28092a013 0x263c3a95015825a 0x195a80cc193202f))))) (q (q (q (q (w 0x2844595501b8886 0x9f413d817aa03b 0x4a4049501f8d0a 0x1b22810c05d02e6) (w 0x2d32811c6fd0e06 0x28a422d50258472 0x119a514c4770bc2 0x94414e865315f6)) (q (w 0xfb41f38ace95f7 0x3b64152894ca04f 0x704096494d82fa 0x4044bc88e8a057) (w 0x2234476819d0192 0x160c476502d9db2 0x20dc22e502f911a 0x113c0c3818b043a))) (q (q (w 0x11740c4821c830f 0x1f043de87b11456 0x61e22781870a0a 0x6640df81b7205d) (w 0x100c5168187114a 0x62631f855d075e 0x343444681410b0d 0x11e423a806711da)) (q (w 0x87401f818910b2 0x28ac6d1845d17c6 0x28b43e087bd0f62 0x61c452844f0a0a) (w 0xebc2ae863f0806 0x19c54488a480cf 0xebc31f8403030e 0xb042e240678aba)))) (q (q (q (w 0x143c47a414199be 0x5040c4c5270a46 0x21cc47480c90bde 0x2441288eb01da) (w 0x50608080fd01ee 0x62e076818910e5 0x35ea23ac10111d2 0x2412a870d0e0e)) (q (w 0x161e0a080f701fa 0xfec47b85810ac9 0x23b471186590dee 0x32c43de8a2b0b0e) (w 0x23ac25a814108ea 0x2412a8365104a 0x40407b80fd11d2 0x7ec4c841418192))) (q (q (w 0x290c5408dde88eb 0x23aa2c3c08511a6 0x21457645c59962 0x25e62918978906f) (w 0x28b61d38a371bb5 0x223251bc1a710e5 0x12d40334aed827a 0x28b41128f28a05f)) (q (w 0x100c0c34a2d9bb6 0x2294516899111e2 0x7c447484b50aba 0x214469899f1486) (w 0x28b65578a42830f 0x299c4e18a9907a5 0x9442fb8e551cae 0x61c4738a2d049e)))))) (q (q (q (q (q (w 0x267c52181f10aba 0xc820c3c08511a6 0x28b6521899f03e2 0x267c52181f11c01) (w 0x214469824f145a 0x1c0c47a4a2d9486 0x2b7c30c8df09533 0x192c3ff88130d22)) (q (w 0x350c23588f307f6 0x3c4c549829f0562 0xc6c19080ad0012 0x7c42f8824f045e) (w 0x214469899f1486 0x23ac516861511de 0x7c42fb88f1030e 0x3082516ca43133e))) (q (q (w 0x2bc5384ddb85b6 0x28b46ed831a9be3 0x267c52181f1049e 0x61c475808511a6) (w 0x28b60f8829c830f 0x2644521899f030e 0x290c0f8808511a6 0x93c5164187933e)) (q (w 0x267c521808511a6 0x400c19081030012 0x21446981f1030e 0xa720c3c99f1486) (w 0xda4516c24f062e 0x214469824f133e 0x1c2447a4e019486 0xc40c8ccea063)))) (q (q (q (w 0x290c700831d1406 0x2144698187133e 0x234c8018d28999f 0x40bc5634e01810a) (w 0xc844cf4ac78bee 0x7ec52b8008a007 0x2144698ccf2006 0x914501831a94af)) (q (w 0x267c0c381fb053a 0x333e04288d31486 0x370c4cf82951d45 0x61c04288d31486) (w 0x1b340318dc4a007 0x40ce7949031a062 0x3f3281ac99f1486 0x1cb42b98fcd86d6))) (q (q (w 0x1abc1da8772a06f 0x23ac25a85c90a0a 0x208c3e9883b206e 0x200c40387ff13fa) (w 0x40d4479865d0c8e 0x400c79488ef0be2 0x267c1178dc305c2 0x23c447488a5072a)) (q (w 0x3a4c47b8009012a 0x290c0c3808511a6 0x246a080af189a 0x21446980c9199e) (w 0x220c3c99f1c02 0x61c1288c4d1bca 0x267c521808511a6 0x234c36f8a42830f))))) (q (q (q (q (w 0x93c14e8317010a 0x290c04288d3030e 0x5b44764187933e 0x290c0c38a56876b) (w 0x370c41b8187933e 0x290c0f8808511a6 0x234c1918369133e 0x2c1a401c99f010a)) (q (w 0x377c52148079402 0x267c401831105aa 0xc460c3808511a6 0x12d40338d1111e1) (w 0x239c04288d30aba 0x200e35988f680cf 0x201e67e86b3100d 0x267c18883150b0d))) (q (q (w 0x94467f4187830e 0x23bc0338e770623 0x289427a808511a6 0x162c7c0406791d6) (w 0x169447b458791da 0x1a8423386ef0922 0x2844281864b074e 0x1f743ef87bb0ffe)) (q (w 0x73c29185dd1c1a 0x67c43985e511da 0x37c41b581690af6 0xfec117825111e2) (w 0x15cc2bc836906c6 0x2bc05680070192 0x3dc5c280e5144a 0x1f7e0c3808511a6)))) (q (q (q (w 0x1c2c446897911d9 0x19c71d81d91db6 0x289400380050bee 0x2144698b85033e) (w 0xda41228cd511d6 0x1ffe04288d3144a 0x23dc7498e551a15 0x2b242fb880700ce)) (q (w 0x1c00287ff11ea 0x289466a88eb10e6 0x161a033c08511a6 0x1f7c03345878b02) (w 0x61c07b80ad01ca 0x7c56340678192 0x240108a6711ce 0x344c47888eb00ce))) (q (q (w 0x1f7e04288d3144a 0x15b46128ab914e1 0xddc1b182f302f2 0x21446981d9057e) (w 0x19744e447ff998a 0xb74479836318de 0xa7c3ff81d50562 0x23c40cf8de11c3a)) (q (w 0x234c5c28d130012 0x73c42c8a25010a 0x2e14689800901d6 0x61c512808511a6) (w 0xe8c26447ff91da 0x21c2338a71084a 0x148c5b38e1d0ffe 0x67c06484f511da)))))))) (q (q (q (q (q (q (q (w 0x2407588730042 0x234c5c287df1a26 0x61c0338a25010a 0x242f58a92884b) (w 0x2144698b851a26 0x344c2128c21144a 0x1f7c512806709ea 0x3332212c08511a6)) (q (w 0x33523efc24f1bc2 0x28942128cf3180a 0x1096033808511a6 0x23aa0c5c1870316) (w 0x2427a902f0ce6 0x504478806701fa 0x61c04288d3084a 0x1ef451585648fff))) (q (q (w 0x32c42c384b50806 0x10940a088f10192 0x201e0c3808511a6 0x23bc47b8e971801) (w 0x17dc47387ff100e 0x19cc475818b0282 0x61c21280fd0012 0x21446984f500ce)) (q (w 0x11ac58d8e8a8fff 0x1ffc2348465074e 0x62e0cf80c90316 0x272445d87072059) (w 0x23dc6008365155e 0x1ef451585650b0e 0x21446980c91962 0x62c02783fb033e)))) (q (q (q (w 0x61c21280fd0012 0x21cc0c484b500ce 0x1ffe0c3842501da 0x1fd422e828b0c0d) (w 0x62428187c10f62 0x376447784890be2 0xda445d88e7062e 0x1ffc47587b5083a)) (q (w 0x17dc0c583fb009e 0x3f400480c909ea 0x23c4076887300ce 0x21446984250282) (w 0x6640c34067830e 0x283c281406780ce 0x61a0a0c5231b5a 0x19e033818b833a))) (q (q (w 0x12a2145c1fd0c29 0x19c6f94425810e 0x19dc6bd4607830e 0x29f40c346778ca6) (w 0x62c36f806711d2 0x2144698607144a 0x6746898cee8317 0x23a43038a250316)) (q (w 0x214469818700ce 0x61e25a8b0e80cf 0x62e0a7813d1f61 0x1162303c46b08ad) (w 0x12d42b547b580d6 0x1ffe2f889368f83 0x108a3e6c7cd0ad5 0xa4445d44238876))))) (q (q (q (q (w 0x9640018e86900f 0xd0c1a081d8906f 0x27261fd87c092f3 0x22fa34ac69504b1) (w 0xd62500c87301a6 0x1412512c26904c6 0xfc3884a43896a 0x2b1e5e3856694af)) (q (w 0x159a417c82f1175 0x331c46c4b07896a 0x148c4bb4b859ec6 0x194421c8b7e980b) (w 0x3316411884698df 0x32444094cc78d56 0x12d46394ccd8d22 0x3442804c738f2a))) (q (q (w 0x9247ac4ccf8a4e 0x64c27e845c99df 0x1d545954d0b8f66 0x3de26f8c4b50eab) (w 0x16242c2856b0b92 0x2c441d883a91456 0x12d4201882b1656 0x383603d81929c03)) (q (w 0x15ac0c984550a09 0x2b0680e8ac09d0f 0x3e1a4bfc97f0e01 0x3c44e945b18b62) (w 0x16042ee402d805a 0x17424d809293a7 0x3a4e40287009d17 0x211632e8c911089)))) (q (q (q (w 0x1194233840f1a41 0x2c416e4e97931a 0x3d8e24185de9eb3 0x15aa7bcc4770bc1) (w 0x7fc14e46a78d4e 0x3ec63d989949f03 0x25fa801c0270049 0x36c09b497f8806)) (q (w 0x2872816c18f0322 0xfec22c502f8b02 0x40de520821ca06b 0x12d481cc4030ad5) (w 0x40ee46288c11196 0x36a454d86d10d59 0x27f43ea877f01be 0x1b4625a87cf1046))) (q (q (w 0x1e723e7cb6311dd 0x1e7281ec51b0a3e 0x2872239c47308de 0x1acc4f0503f8b2a) (w 0x41067be899493c3 0x1acc41f5043875e 0x119c1f38c8aa08b 0x17c462343e788ca)) (q (w 0x41260338b2aa08f 0x32465bccb711d5 0xef409688e92097 0x15ec67485a30066) (w 0x2fc2d88b090bda 0xe9c71f83fb03b2 0x22a826c49508ce 0x16e4019841d00c2)))))) (q (q (q (q (q (w 0xbbc059504f8876 0x350417f5051825e 0x2bec1c390510246 0x119c00e84270012) (w 0x2bee1b48e72870f 0x2bec18b8d53021d 0x159257dc007025e 0x23a447584b51a3e)) (q (w 0xa7457d83371aa6 0x22c00e8387009e 0x13b427781d91cc6 0x1a145748b01074a) (w 0x15ec21d83e7209e 0x119c71f83fb0e0e 0x41340cc8067092a 0x2bee3e18994870f))) (q (q (w 0x23ac739c4b509fe 0x151458488e91036 0x19c1c385ed0a32 0xe1e24a8467074e) (w 0x17b240dce930c95 0x3ddc4554e939612 0x33a2826c7a50a06 0xacc1c3504f8902)) (q (w 0x22da1c3c2af0556 0xb047d247db8fb6 0x1ca427f84ab0166 0x19c4ca87530f86) (w 0x4a40bd83650a32 0x9ac1398009024a 0xae404583a7003a 0x151424a88e908ce)))) (q (q (q (w 0x1c34208843f1176 0x1c1c2a88b091916 0x33a40304125870e 0x119c04583c104ea) (w 0x222a828c495004e 0x221e443889316ea 0x1abc27c87a511d5 0x48c05982c1196e)) (q (w 0x265442388230f86 0x412c097505380ce 0x9ac32985ef20a6 0x2da415c808b04ee) (w 0xe942778a5111d2 0x15ec1fd8ce91602 0xe9c2f6843b084e 0x4d413a8edc84d7))) (q (q (w 0x16e401980b50116 0x4144004838704d6 0x4942f6843b0e1a 0x12542338707092a) (w 0x221c09e8568824b 0x1f6c5958a2b11d6 0x19c15c827306ca 0x17b4674857b1176)) (q (w 0x22c58480330e1a 0x13c0268413083e 0x1c1c24a8199024a 0x1202092c3fb070e) (w 0x17b42d18ae916d2 0x494207841d1612 0x2382092ce3f092a 0x23b2135c91d029e))))) (q (q (q (q (w 0xdac41e42779f9e 0x337c12a8c06870f 0x1f6e5ac87528903 0x2d32443c6b30d55) (w 0x6446fa4b59859a 0x2da63b7898f051e 0xb3462a89df1c81 0x301e1588d1a93bf)) (q (w 0x2fba62ac65d1d8d 0x14c428a4bef8872 0x298c53845318f66 0x7047164d1b800e) (w 0x38b6013812c9beb 0x2642763c41b128d 0x3f3e12882990432 0x11726fecdfd0339))) (q (q (w 0xb5418e504b80f6 0x34b44235051866e 0xde470f82969a5b 0x17c4663437985aa) (w 0x387e23b8ab2998f 0x3b0a50bca170a01 0x214a761c0670896 0x23e2429c8b31b4a)) (q (w 0x23ec48088ff10d6 0x403c13b88ac91f3 0x29265248922a0a7 0x27f439b80a30a01) (w 0x211c52a8b9700de 0x242448b8523168e 0x415676c88791156 0x23f282bca2b2091)))) (q (q (q (w 0x22da82cc8ad1732 0x22c445388b3177a 0x213e291884e977b 0x3d844bb8a7f114d) (w 0x3b6443688b30a46 0x2c34735850090db 0x3d5453fc84713fa 0x3c406488e9201e)) (q (w 0x3c6407e8ed90206 0x2b7c43f4ed991da 0x352c8078a7f1fba 0x2a4c392846b0d1e) (w 0x23cc14f8ddb0e02 0x1c24789870311d2 0x3b6403388bb1322 0x3c407e83170192))) (q (q (w 0x3f7243fcf190206 0x25dc3478fa90cba 0x1c948078477190a 0x19c4ca89d50e02) (w 0x24947008b209bb7 0x23e46ed88ad122e 0xa7c30a88471046 0x299c78988f30bee)) (q (w 0x2c8647480671322 0x5244e9871d2079 0x25cc4e9891108fa 0x26544ea8b9720aa) (w 0x19c8078a5500de 0x24847ee8cb09bb7 0x19c42389fd1bb6 0x22ec476900f10da))))))) (q (q (q (q (q (q (w 0x1c2438188e91642 0x3241a582c10d9a 0x40c078800b062e 0x3c6407e887f0042) (w 0x21fe1d78a4290db 0x23a221fc43f1cc5 0x214c45345c58b8a 0x290e21c901a90a7)) (q (w 0x41a436c70b10d9 0x348a590cc33187a 0x1402513c89d144e 0x265251dd0431476) (w 0x24444934ddb80ce 0x3b667be8dda9cc7 0x208c47c8a3b11d1 0x19c6ed88470f86))) (q (q (w 0x1f0c0c485c49477 0x32443988e91bb6 0x3d827bec0ed0202 0x21cc47388ed0312) (w 0x410c481501b80ce 0x376480d892f1cc6 0x324033870b11d2 0xc2fb80ed062e)) (q (w 0x1c2456a8199033e 0x21b40808f7d104a 0x1cb4283857895ab 0x106432b472d8006) (w 0x41567af88ec9efb 0x240a654cca911cd 0x38e4456505b9732 0x22945cc88e6a0bb)))) (q (q (q (w 0x418656a80c920bf 0x67c6e58fb51b55 0x28b6516886ca0c7 0x416a832c22d03b1) (w 0x348c3705055a0aa 0x47618980c1023a 0x314278853d0dc1 0xb5416d811d020e)) (q (w 0x2b5443680030626 0x5bc6458050823b 0x23f2833cdcb20c6 0x229482d8ca920aa) (w 0x160447d4ca980ce 0x417482a890711fa 0x419c654857b0ae6 0x31428c806706ca))) (q (q (w 0x3d428385470a7a 0x32a6381870b0192 0x13246bd8d271475 0x32a4083854f0aaa) (w 0x146453c86130bea 0x22ec38180030192 0x418427890628a9f 0x1c2c436889d1a46)) (q (w 0x2b5451688bb0e06 0x8ac1128088913b 0x372c6d58a3300a6 0x19c7974a79833e) (w 0x249a654c70b14f2 0x32a242dc85b18a6 0x21b456a8a2d0192 0x314c2a786e098a7))))) (q (q (q (q (w 0xc4c16a82db0582 0x2b54384886d062e 0x41922a7c89d145a 0x23f201ac2bb006a) (w 0x22945cc89071eba 0x3b546e542bb80ce 0x31401a82bb033e 0x28ec07a85470a7a)) (q (w 0x1b8430885190e5a 0x17dc45d80030192 0x67c0448daa806b 0x70444f8a1c8577) (w 0xe8c5e9810720b2 0x2342358c590946 0x13c02580c914d2 0x214a046c00307a2))) (q (q (w 0x36845b48745103a 0x89415d808d0896 0x76431c86350456 0x13c01a86170db6) (w 0xd7412582550096 0x22ec44e854f045e 0x1c2c3818067145a 0x32416a82db0582)) (q (w 0x1c2443683170626 0x2874476403595aa 0x3e5c4d7408d80ce 0x1fcc4768fa918ce) (w 0x19c04683a7108e 0x151e82e8a1c820f 0x18d453a84f5020d 0x350c0ec846908d6)))) (q (q (q (w 0x92c12a804f1d0a 0xd4436800305aa 0x41e30b87030e16 0x23cc4788ac111ed) (w 0x153e033836506d6 0x23ac31ccd310ae9 0x23dc47685810af6 0x1c0c38580030a9e)) (q (w 0x1cb630484688a9f 0x153c20f8fe70bea 0x1c2443682db020e 0x9f40284107806a) (w 0x21b412a841f0cae 0x153e38180350e12 0x14402c80530951 0x166385894708ca))) (q (q (w 0x16469e827900a1 0x1c0c384803510da 0x19cc5188c8680b3 0x247213cc7030af2) (w 0x352c7d485810cba 0x1ac480e86ef0dda 0x10742098b210dc2 0xc4c16d836b00b2)) (q (w 0x41c385886d0006 0x1c0c033854f11ee 0x1663848ad5006a 0x1b8451388170119) (w 0x1c4c13c846b0a12 0x12c0278e8508d2 0xc18982d506ca 0x153c08385f70c22)))))) (q (q (q (q (q (w 0x21b401a870b0e06 0xd7402c4107862e 0x25143704059820e 0xae408e90630df2) (w 0xc4c1ae837b14f2 0x67c51687030e12 0x1646e58dab00a6 0x41e4368ad50e16)) (q (w 0x3d427786950b6d 0x5c41258e850882 0xd9460681771fc2 0x372c6d58053020e) (w 0x1c0c5168059033e 0x21b416a82db0e16 0x2b8a01ac03515aa 0xfc202ccd5f1ae6))) (q (q (w 0x194a02ac00300aa 0x1efc48e410784a2 0x398c23b8e48823b 0xb5680b839084f3) (w 0x23c21c8c0851ecd 0x153e34588f70cba 0x116a2c9c5810b25 0x86c701467388f6)) (q (w 0x5f44ce90188437 0x50606981408ddf 0x2a4475782531471 0x10e423346f98202) (w 0x3fbc233474588d2 0x21b63058b7290a7 0x13fa44ec0350641 0x125442c499d8956)))) (q (q (q (w 0x23a443588ea935f 0x23ba513c8f111de 0x2592516c8f1198e 0x37543404a318a42) (w 0x3dc412c46819b62 0xf2420784689477 0x29e629085dc94eb 0xc6a56ac5210bc1)) (q (w 0xebc4ce489d913a 0x2c8607e819c933b 0x3c40fb833b0631 0x7dc19e889c96d3) (w 0x319e73e8dca98a7 0x223445281a310b1 0x9de08882768347 0x2bfa643c24d1b5d))) (q (q (w 0x148094aff866e 0x25d600289749953 0x264a318c2b70c61 0x7142d849938726) (w 0x2160428fd28b63 0x365a570c00515c1 0x71c0924cc7873e 0x1560e98054824b)) (q (w 0x2faa42bc39710ad 0x19c44b4b339666 0x13a61d084e8912f 0x3cda33fc6810cfd) (w 0x70481041a98352 0xe561ca902c8d03 0x12025f5c4f52099 0x19c5164481800e))))) (q (q (q (q (w 0x1f460e087d0945b 0x18a428c39710a1 0xe4c3b540638d9a 0xe5e1cb8f5e8ed7) (w 0x369a691c0fb2001 0x94433b4d2780ce 0xc7e1f9831e8cef 0x3e9a418c5211061)) (q (w 0x307c22c4d7381be 0x251c65684649b2f 0x32b61b98d48928f 0xaa2303c3fb0c0d) (w 0x1592154c74f0ee2 0xfa44364d499dc6 0x3f7481f889087d3 0x3ec4764486d92ee))) (q (q (w 0x368664887dc9123 0x369e4918a491a59 0x6826d7c68516fd 0x23126d8c19f02ea) (w 0x328a701c879019e 0x5d2651c8b71faa 0xcb44b84e499f56 0x3b260a790389cc7)) (q (w 0x151a10cc21916c9 0x244c4904547933e 0x24946a5897e9227 0x28724cfc91711fa) (w 0x16047a94b6588f2 0x234c58e88ea9dab 0x19c4ca8727114a 0x67c0bb8dca9dc7)))) (q (q (q (w 0x3cde7f9818e9e5f 0x37427aec0e90c49 0x151c4564f5f92ba 0x21642e788d28a8f) (w 0x19c45288eb11ce 0x3d9e2c089068b9f 0x341a7b8c0e90165 0x3d9c47d4f9783fe)) (q (w 0x3e9e1d784fe9ecf 0x1a4434684771fbd 0x17b44de888c9f57 0x3f4e476857b0b16) (w 0x3502205c42b0815 0x354473a81fd0ed2 0x194413886589fbb 0x14d419787f084e3))) (q (q (w 0x108c328432f8a5a 0x2baa211c5ed1c46 0x12ac25a88e9181e 0xfec20888730aca) (w 0x19a463b8651065e 0x25ec478865b0cce 0x1acc5e8904512fa 0x1c2c47b857b11ea)) (q (w 0x17e42fa87070bda 0x324441d882d11d6 0x14b60338b2b1456 0x3f4c2b48aed1149) (w 0x21cc1fd81bd0386 0x19a4478832f0ca2 0x174432d865d0cce 0x41142c2884c8a6b))))))))) (q (q (q (q (q (q (q (q (w 0x1acc4be897b0a6a 0x204c47585f90bea 0x28ac648883b105a 0x186429680671656) (w 0x31c2296caf711ea 0xaf44764535883a 0x107437984688fe3 0x23a41c78d3b0012)) (q (w 0x6d447588730a46 0x2874446857b0b0e 0x67c0338977207e 0x33ec00446f3833a) (w 0x11ac379484d9b92 0x169e2d385728de7 0x2469d814111d1 0x1bcc2338a93074e))) (q (q (w 0x67c0ce8d2511ee 0x2bb669d88e88283 0x21cc0a085a71119 0x4320a0c3a111da) (w 0x12ac25f88e915f6 0x23b443980670282 0x169e549819c8283 0x3fc45f81410991)) (q (w 0x360c004819d1522 0x73c379898a8283 0x21c2b989e511da 0x6644268a931c3a) (w 0x2a8c68341cf833a 0x23b42918a7e8de7 0x67c43988e91312 0x6644268d3b0192)))) (q (q (q (w 0x19c0e78009033a 0x21342f58140839f 0x73c6c180090b4e 0x1bfa0a0c1991b1a) (w 0x3a0c6d541cf8b02 0x67409081988b4f 0x232406f88ae8243 0x2324069887c909b)) (q (w 0x23b24c4cfa70a02 0x36cc47941af835e 0x2bde23b88e09317 0x349622b842d184d) (w 0x13fc6d48e071099 0x36ce27f8e250a02 0x17742f084711dd5 0x38406c8a849c0f))) (q (q (w 0xabc0ec4e258656 0x1c1c6e54fd38556 0x3fbe1928b0a9fc3 0x5c27f9c6b31089) (w 0xb3454f5001816a 0x404e28c87a4953f 0x23d280cc00314cd 0x32d647988ef196a)) (q (w 0x226280ec40308b1 0xbe40964899875e 0x3af444542f98266 0x222e75a88d9027a) (w 0x40da3a0c7410319 0x1c9c6854d1f9a3e 0x3ad611c8cbc9a17 0x246275ecf851189))))) (q (q (q (q (w 0x247c48d89091132 0x31fe63f86009f0b 0x2fda777c33f1ddd 0x2fde47988590896) (w 0x408611b80730ed5 0x1eec4fd8c830a01 0x10ac21986448f77 0x85c107860293f7)) (q (w 0x21cc74688ec9907 0x237c2f888dc9d1b 0x382e70588caa05b 0x406281bc52112ed) (w 0x406614e8cff0046 0xe9281cc2391325 0x234a826c981204e 0x2c741868f4f9e9e))) (q (q (w 0x1d4c033898f0efe 0x174413b8ac900ce 0x415643988bf019e 0x2a6c007803f0e6d) (w 0x26ec0c68099061a 0x20d44c787350efe 0x23dc3598dad0dae 0x9dc29980670e0a)) (q (w 0x3d3a04cc0cf0ba2 0x19c3bf830d1536 0x38f44c54f4f819e 0x1f9c2f0846b0132) (w 0x14cc82a88eb1e9e 0x9dc56488bf11ea 0x1d4a04cc8730ba2 0xf8426e4f4f80ce)))) (q (q (q (w 0x45c186800f00de 0x1dfc4dd818d0232 0x10c47a7898f0e6a 0x14cc03385e10bba) (w 0x368406785d104ee 0x21cc03380991176 0x26656488bf11ea 0x117208bc0671921)) (q (w 0x1c60441198f66 0x13763b1824287c3 0x1cd624a84930895 0x3f0a4ddc1991b55) (w 0xf1c7f24da18c32 0x39bc47549cb9396 0x416606f8b1d20ab 0x329e30786db194d))) (q (q (w 0x3fc282dc581200d 0x41644695061822e 0x418e2909060a0b3 0x11ac831506591ea) (w 0x11ac6d59064a0cf 0x4196384870d11da 0x23b4384906711e9 0x41a674190678e1a)) (q (w 0x3fbc0955065a0ca 0x23d403380271c3a 0x30942b94fef8182 0x416c475506b8986) (w 0x11ac033906b20db 0x23d43e490691b96 0x1c1447b870d11da 0x41be832849f0e12)))))) (q (q (q (q (q (w 0x41bc00487d120d9 0x67c6e590531fde 0x23dc34e846b00ce 0x1c2447a85210e0a) (w 0x41943e4870d11da 0x23d4290906120d2 0x11ac38688ed0e12 0x419604c88a49fdf)) (q (w 0x1c34834d06111d9 0x2aa4566506d88d6 0x13c62c8f6e9553 0x2294554800919e2) (w 0x14cc4398a511676 0x127c3e4849b20da 0x23b434e846b00ce 0x23dc38488f50e1a))) (q (q (w 0x3dbe7f788e90e0a 0x2f740648c931149 0x19c25283e51372 0x40ba252c85911ce) (w 0x324e2358bdd80ce 0x1c1447b870d11da 0x15d420b84a4a0db 0x2874299857b10e6)) (q (w 0x19c83688eb12ee 0x1c2447a88ed08d6 0x1c347b78fef11d2 0x2294035845a894b) (w 0x303c28a8a6b074e 0x1464299888d10e6 0x26544bb903f0f66 0x23dc42c88e700ce)))) (q (q (q (w 0x41b623588ed11ea 0x41b2837d02f11d5 0x1c243868f6f094a 0x12967f788e90e0a) (w 0x255c3c69033117d 0x23d429985e10fc2 0x1acc38688ed0e12 0x11ac0048a5110e6)) (q (w 0x1c2438288f711ea 0x23a42528a9d162e 0x41ba3f0c69d1fde 0x1f8414c804f1a86) (w 0x1a742358067094a 0x1c1447b870d11da 0x15ec2018cb8894b 0x5cc475814f06d6))) (q (q (w 0x234c478822f02e2 0x394467880530fa2 0x29445548009149a 0x22946e590530182) (w 0x1f2424d88e70332 0x12940cf85a7092e 0x1a743868fef11d2 0x19c1c381708937)) (q (w 0x14c7c588eb0b02 0x38b400443878182 0x14fc5288387181e 0x9c7e443878182) (w 0x11641fd8c58894b 0x416c47587010f62 0x372c829838711d2 0x23b423580671b6e))))) (q (q (q (q (w 0x20f21c3c8e7033e 0x3a0c1c3469d86ea 0x1c3424b849f0f92 0x1c1447b870911ea) (w 0x67c4dd849b1176 0x1f8683383878e1a 0x160428884bf11d5 0x19c4bb8a1d0a32)) (q (w 0x1c34476846b1377 0x2aa61c3870511ee 0x14d443985331e79 0x2e6c5548a7d01de) (w 0x23b438280670742 0xe1c38488f50e1a 0x21cc29989768a6b 0x29f647a806701de))) (q (q (w 0x25dc6ed85190a61 0x239c7b68a7d0a63 0x23b42358535153a 0x126c45d87090e1a) (w 0x23a229ac38700ce 0x19c29a8b17a06e 0x23d438688ed08d6 0x14c229ac3870e12)) (q (w 0x418c4748b990192 0x23b423588e70a63 0xe1c38488f50e1a 0x126c45d885900d2) (w 0x32452a4b9b80ce 0x2a743f088e91552 0x126c45d80691736 0x1f8642c838700ce)))) (q (q (q (w 0x11ac554c067207d 0x22341c3870d11da 0x23dc3f088a50a6a 0x19c58b45358e0a) (w 0x1f8453e89ba8fc3 0x14c23f0c8f711ea 0x239c3f088a51b6e 0xe1c29a84970f92)) (q (w 0x23b447a849b1176 0x19c38687090e0a 0xbec0bb438788d6 0x1c02980c50937) (w 0x21cc8298c048a63 0x23b40be806701e2 0x1f8613b8c048a6b 0x23dc34487031969))) (q (q (w 0x76c3e586450c06 0x9c47780250be2 0x20143f088731bae 0x324438088130fea) (w 0x14d447683fb00ce 0x280c1b147e191e6 0x7dc46981c11efe 0x53c0c5857b1a9a)) (q (w 0x9c2b58565004a 0x265447b88730fa6 0x23ac25a8b130352 0x19c3f088f10836) (w 0x125429a88ed07f6 0x11a4233846b092e 0x30c43940258012 0x13fc282851901a2))))))) (q (q (q (q (q (q (w 0x23ac25a89950f86 0x19c6468e3d074a 0x1f0c6188a868187 0x225c795899503be) (w 0x19c17080c311e2 0x1a7a061c8ef11d2 0x191430b865b1c56 0x1c043fa88050c02)) (q (w 0x304815418b8be2 0x34409e8873111a 0x1e94282856b0a32 0x12d44ca87c30fa6) (w 0x38f41d281a991d6 0x30c0c588f1191a 0x11941fd8d091176 0x23bc00588e9092e))) (q (q (w 0xfec0d440c380ce 0x62e03384651c7a 0x19ec0988aab0759 0x4134504865109ce) (w 0x23d2098c3a518da 0x23ac739852116e2 0x23b462088730262 0x62c235849508be)) (q (w 0x17d44748c8d074a 0x7401080c300ce 0xe9c1e583c10046 0x3440c485028263) (w 0x23d4190833f10e6 0x1c043e187f516c6 0x4c447885f1132a 0x8447780c311e6)))) (q (q (q (w 0xf2c1e08023003a 0x240338025074e 0x2c84452402591d2 0x9600480250187) (w 0x4c625a814f0ad5 0x112c56f8def1969 0x62e235838711e6 0x6a6479844b15bd)) (q (w 0x29520efc7811175 0x30a406480f1146e 0x19c59088a500d2 0x7dc0c58852875b) (w 0x324440983ad0402 0x23c442c80670502 0x30a0c5c00903be 0x2c8400441df829e))) (q (q (w 0xc6419b8fc0875b 0x21cc16080f116d2 0x263c3948af306b6 0x21640338753045e) (w 0x7ec14e829b11a6 0xc661d688a50012 0x2418c81df20a9 0x17d218cc18b11a6)) (q (w 0x204c3488617193e 0xe1c479844b1922 0x319420d846508d6 0x30a21d6c0671176) (w 0xfec23480230042 0x26543e984b50ad6 0x234c47581df00ce 0xe1e1c38a6083bf))))) (q (q (q (q (w 0x62c18c83ad03bd 0x112c666418b8012 0xe1c30b846b11e6 0x77e0338c9f14c2) (w 0xe9c38590130a59 0x11ac241846711da 0x40bc47b431991d6 0x1c2c38188ed0b4e)) (q (w 0x23ac42c8319196a 0x1f0c648881311de 0x112c4798067132a 0xf74242431991d2) (w 0x15943d28b130b12 0x1c141fd83a711ee 0x12d4235846508ce 0x19c4ca87d30f86))) (q (q (w 0x28721c3c687089e 0x37142e885a7039e 0x19d41d284cf070e 0x77c2fa83191572) (w 0x9400480671176 0x63a0e7c8eb11d2 0x106c6c441dfa02e 0x2423a81cf0633)) (q (w 0x73e47480250316 0x17746b486bb137d 0x295427e84f90712 0x15ec25c8c910fba) (w 0x169c2d181a2870f 0x157403388a5070e 0x15cc59088a500d2 0x3cac25582330476)))) (q (q (q (w 0xb041fd86af145a 0x208442c8a1f1b12 0x327447785f11656 0x19c45d80090bee) (w 0x23c447480250316 0x1a40614387839e 0x28406b81928187 0x2c8445285c90ee6)) (q (w 0x12d462382e70186 0x17c41c38a2711d6 0x1f4c4108c9d11de 0x17dc6ed8b2b0e4e) (w 0x2c18080671176 0x62c1a588590012 0x73c47888e9004a 0x2744cb85048187))) (q (q (w 0xfec20487c30ee6 0x32744778f2b132a 0x23a418080670bee 0x23ac478834b0016) (w 0x7ec14e822f05ce 0x32746628a26870f 0xe1e03383870bee 0x17dc64e904711dd)) (q (w 0x12d41c388f100ce 0x36221c3c8e911d6 0x23bc79583ad87f6 0x8bc1c385f7193a) (w 0x23c406181fb053a 0x24012818b039e 0x4b2061c06711d2 0x292469c418b89c2)))))) (q (q (q (q (q (w 0x22720e7c927124a 0x1a445943878dba 0x25dc76b43c190ca 0x2b544914409932a) (w 0x280a23ac90d1262 0x121619083230452 0x13e600180050185 0x37a2296c7c30a01)) (q (w 0x40c66d4535800a 0xc3f0c0c30cf7 0xcdc7c64853800a 0x216454188f29377) (w 0x139c0c54a0991da 0x1e0600187808317 0x2251bc1031561 0x2bc55f4a83989a))) (q (q (w 0x2bce0018c129563 0x7ec12282ad052d 0x1f4c7dd8bc4962f 0x91c45d89950f66) (w 0x229400488f703b2 0x12fc0c588eb003a 0x127424c83a514a2 0xe9c033846b092a)) (q (w 0x12ac0d18c5119a2 0x292c19b87070a22 0x372c2a2819f01ea 0x222c58742478342) (w 0x19c26580b11e8a 0xcdc25584e30af6 0x2ba447585111496 0x91c38385ed01ea)))) (q (q (q (w 0x372c0cf81a10a8a 0xf0c4ba80c69497 0x292c1de83eb0b72 0x17b4288870709c6) (w 0x91c07a8cd10a8a 0x91e0d08dcb033e 0xcc06380071769 0x67c1cf83a10aa2)) (q (w 0x15460d181a11b96 0xb6c54a888b158d 0x2b1e0598a4b8582 0x23a427184ef096a) (w 0x23d42bd870711ee 0x17b457488eb0e16 0x91c2a8819f1b96 0xc7409380b289df))) (q (q (w 0x23a426384b51496 0x372c38388f7048e 0x24c475857b0342 0x23d427783a50892) (w 0x67c2f6870b15d2 0x372c0d181250aa2 0x4a456341278342 0x23d44758093096a)) (q (w 0x154c5748449098e 0x49c2a88b090a9a 0x125412388e9033e 0x1c1c47b812501ce) (w 0x15ec0d181a11b96 0x20846be831c8893 0x1e9452f87bd064a 0x23a44f588eb096a))))) (q (q (q (q (w 0x26c40d080e7074e 0x1464584855311ea 0x1c1c47b81270892 0x125412381a101ce) (w 0x142093c1a31b96 0x14620980571d0a 0x494047804d08c9 0x67c24a8127004a)) (q (w 0x91c0d181a11b96 0x335469e8cf2804b 0x49e57d850480af 0x11262bd8575113d) (w 0x1842277c1d515f9 0x15360ff829b0d32 0x3bf22a8c01f1b0d 0x8a4747455383fe))) (q (q (w 0x8ac31e47bd8c22 0x2a04097422b87ee 0x3d121fbc0ab1e8a 0x2de1fb80b3016e) (w 0x194a1fbc0f10a69 0x2eec459489f9e1a 0x93c6754a4b916e 0x119a3efce5d0fbe)) (q (w 0x297e1e38c610d36 0x357c6b1801f19b5 0x2bf63a283a4958f 0x2c725adcc1d16b5) (w 0xf1c57e4b69819e 0x276e4ed856495fb 0x1fb435c85f3188d 0x1014201871b162a)))) (q (q (q (w 0x259e4b3892296e3 0x37645cdc0210339 0x36b25dac1fd0516 0x201479c4bc58a42) (w 0x27c2b54c058e02 0x26543e98149172e 0xebc29085029827 0x15ec5fd8458983b)) (q (w 0x2fee2bc857307f6 0x40fa620c01f1321 0xd0417f4c4d88ee 0x12dc06b8e8685ff) (w 0x11dc27d845a896f 0xbbc5034c659ec2 0x11a40278a66993f 0x1c4c0278e569973))) (q (q (w 0x7f462543d387a6 0x7ec0fe8062998b 0xa6c68c846699d7 0x34662438c8e99e3) (w 0x376269cc1fd1321 0x7f47818abf1e2e 0x28e41298009015e 0x36c458e4d3d940e)) (q (w 0x1f145ce898f0af6 0x229447585c5029e 0x34f447488730a4e 0x76419c8f3311ea) (w 0x39c053829b0442 0x94c78180091522 0x234c0fe8a390492 0x39d450380c91a72)))))))) (q (q (q (q (q (q (q (w 0x23d429389ce8f8b 0x21cc47486171772 0x3c467c8dcd0c26 0xc943e280030042) (w 0x7f40338a071cea 0x19c4e747c59a72 0xd541348718939f 0x204c39487870d1a)) (q (w 0x23cc7918753169a 0x185c4e783310d32 0x379414f8613045e 0xb840058e1d0042) (w 0x19c16f8c290012 0x1f1416088d303fa 0x86414d43319a72 0x2b472683498692))) (q (q (w 0x1f1469c81fd05ae 0x3fa41984b9d8222 0x7f40be8b9d1852 0xcc636681111a72) (w 0x35046c982ef0691 0xcc44528c2d0ed2 0x34e43e281fd0d9a 0x37340ec42ef8222)) (q (w 0x1c16b8e4d067a 0x23d469c87c503fa 0x1b9c1aa433185de 0x1ca441081630d1a) (w 0x1d4c5958ce31026 0x185c2f78b4d1e46 0x22943098615045e 0x2f6400580211bca)))) (q (q (q (w 0x23cc3b4829f0012 0xb8419c87091e52 0x23d419882df1852 0x7f42fc806705de) (w 0x1f1416088d30c7e 0x58e47481891a72 0x1f1416b8fc11471 0xbbe45d8d391fb6)) (q (w 0x7f417787690011 0x34e40b1887307ee 0x58e45d8f291176 0x3f0416b8d291851) (w 0x7f47ed8a3904a6 0x58c79487c51a72 0x25c47541639176 0x23b4829857908ee))) (q (q (w 0x1c0c452870b11ee 0x37644d980f50a16 0x32414581fd11ce 0x1a442358464812f) (w 0x18b404b8c911026 0x17e403383010d9a 0x58c2fb89c30c2e 0x22ec0fe829b053e)) (q (w 0x69c75f40978006 0x263c452887305af 0x37643a989b301ea 0x1a6c42c846511ce) (w 0x32404b8e8f0566 0xc003804f1852 0x234c511829b1a0e 0x17dc4e181fd00ce))))) (q (q (q (q (w 0x387204bc8bb02c6 0x280c2428e5d1fee 0x7f404b824506ba 0x22ec0b185f71386) (w 0x370c7998e5c812f 0x240738ad085df 0xb5c452433184b6 0x37643a989b3131e)) (q (w 0x2164232887311ce 0x3f04159869b066e 0x1ef4198829b009e 0xbbc06489c300ce) (w 0x281c73a802116d6 0x58c2fb828b012e 0xa6a145c8bb03fa 0x2dac0fe83391f82))) (q (q (w 0x58c2fb80971cea 0x22ec51c828b1176 0xa2e0a78192812f 0x223216bc5271db1) (w 0xfec1a942ef828a 0x15d47e683648663 0x1f2c32383fb045e 0x12cc35743498cba)) (q (w 0x202c38887970592 0x1a24338880f1012 0x10c0088267042a 0x39b41498d7107b6) (w 0x1c043fa87530ede 0x206c2178b2b1042 0x56c53942c98be2 0xa5c45d435d82ba)))) (q (q (q (w 0x10be033897c87ef 0x368a242c6b31105 0x132c70b44b39f62 0x19c62f88d588c5b) (w 0x20f42e1855f0ea9 0x115a373c6b3059a 0x141428f85d9095a 0x1f0c3d983af2086)) (q (w 0x15fc50a44ad932a 0x17468b45d98afa 0x275a3cbc48b0e8a 0x1f1616687bd8472) (w 0x20261668b950ea9 0x2412405c36b0b85 0x2332407c86700d6 0x247a440c88101a6))) (q (q (w 0x141425a88790a4e 0x226c08e497d8a06 0x3f5a08ec9271102 0x22065cb8a550276) (w 0xa2a44dc5a10ae5 0x1454474428b80f6 0x2b4614080969387 0x191458886e5188d)) (q (w 0x100c0338701100a 0x3f3c6f081d896d7 0x23ca5cec25119da 0x2ee647b88f11fe6) (w 0x2d2c587883b1749 0x1c346e54ba59922 0x17b42358bce97b3 0x165c5848623179f)))))) (q (q (q (q (q (w 0x29cc60886ed0af6 0x1c2c47a8bb90d66 0x2e8c12388eb11d2 0x1e2451582c7117e) (w 0x170c4ab88131076 0x211c6488b2b1696 0x67c0338bd911e6 0x23dc1ba88a50276)) (q (w 0x22346e581a10e0e 0x18f411481348b2f 0x1ec0ef42298456 0x8ae2cb88d283bf) (w 0x230446a89df111d 0x165e453890710ea 0x5da311c79f2075 0xd9213ac27504e6))) (q (q (w 0x1acc623463d849a 0x199c41f488f896a 0x10142b549578b12 0x52425b4405829a) (w 0x1f3e3e788f2896f 0x6b24efcbb308b1 0xa243ed41ad855a 0xe4e1c98b59059a)) (q (w 0x2ece718806d1d65 0x201a5ecce451169 0x155479648079282 0x1b6e36d8cc28aab) (w 0x8c6998ca115cd 0x23bc19988ea9283 0x2b9e28c86e08667 0x330e57289b31a25)))) (q (q (q (w 0x34a664887dd1411 0x2c8c2358c6b1715 0x23dc47982bf1566 0xa7c4788cc311a6) (w 0xd625c5c1d703aa 0x5142c583751e3a 0x11e46a988e6828b 0x161c47685df08d6)) (q (w 0x51444681990372 0x1f7441d87d30f12 0x37e464889951656 0x21641acccc311a6) (w 0x37e44758b8b0566 0x2e2e47888f71986 0x32416687091a4d 0x34e666180ef11a6))) (q (q (w 0xafc70f8a3511d9 0x5044738d3911e6 0x37e40ea81d71716 0xa7c4788cc311ee) (w 0x3b8469c88f283ab 0x330c6fc814111ce 0x23aa5c5c29f11e2 0x3f4c42c8b8b06b2)) (q (w 0x75647888f703aa 0xa6c0ed8a0b108d 0x234c6fc80c903aa 0x220eac19d1986) (w 0x330c0ea8d3b1f2e 0xd665d1888c83ab 0x16ea4eec9dd1071 0x15e432b84e30bca))))) (q (q (q (q (w 0x20e447584210aea 0x330c46988f7111a 0x59c2ba45bb84a6 0x272c47341678842) (w 0x274c2ef851908f2 0x23b40b388eb0b0e 0x16ec59181b910b2 0x664129800311ee)) (q (w 0x1df43bc89d50f12 0xb340ce80c9061e 0x1da40ed8cc311a6 0x330c6fc81d515ca) (w 0x7560018d0082cf 0x29c22c3cb6511cd 0x13c14c45bb898a 0x2b222f2cae30012))) (q (q (w 0xb345a747798e06 0x1c042f88f0a8efb 0x19c47f89011397 0x245c290891e9417) (w 0x3245038f7696cb 0x237c1c488dc940f 0x38cc17687549717 0x34063a98729058e)) (q (w 0x22f269cc6191cd9 0x34f646f88dd1f86 0x35a645f82cd1459 0x23bc4788fc3117d) (w 0x364e16690249b0f 0x171a6d6c0770325 0x26543e989d51d9a 0x36c62ca869c8b8f)))) (q (q (q (w 0x32c26e1c0ab0991 0x10c3e04afb95f6 0x375e70d85ec9b9b 0x375a6f2c2730709) (w 0xcc67480c10252 0x1740418e929baf 0x270a6f4c03319d2 0x1b9450e49c3874e)) (q (w 0x33c421e869e9bf3 0x281221ec49708ca 0x91414c4cf180d2 0xbbe17788ea9c3b) (w 0x176a335c66b0de1 0x3bdc1844e2b88fa 0x16c0494e2d8616 0x2ffc4574093856a))) (q (q (w 0x3d32722c1db03ca 0xe4c3774e4d8a42 0x224c0d289169ca3 0x17cc76886aa834b) (w 0x17fc30988ee9127 0x1ecc30b88070ce6 0x1d4c4ca8ccd0ede 0x22ec343844b00ce)) (q (w 0x319a2ffc85908f6 0x1c74295489b9136 0x319e3fd8bca8a57 0x136e25784db188d) (w 0x233c7728ce118cd 0x31ce63985d89cbb 0x19ca739c7110bb1 0x54c5ac4e75874e))))))) (q (q (q (q (w 0x3a1e72a81d89d0b 0xd8c0ba82f31e85 0x131e27084c685e7 0x19c0d78a1d133d) (w 0x472747c81710b6 0x19c4cf411d9222 0x287413c8b0c9223 0x247c1968b0a84f3)) (q (w 0x3a4e0698afb1242 0x1acc58583030ea9 0x221444184b515f6 0x2ffa181c86f10f2) (w 0x26442fb486f8bde 0x283e50785e097ff 0x267a427c84f10bd 0x23b213cc81704f2))) (q (q (w 0x267e47584b5021a 0x24a275fc4b50219 0x227474c4ecd9e7e 0x2ffc77d4ed783f2) (w 0x3b8638281fd0e06 0x3bf277bcf810011 0x22ec381870517fe 0x246118dfc9df7)) (q (w 0x344c77d81f503fe 0x32da770c8bb1dc2 0x11941fd8141102e 0xafc0df8b23010e) (w 0x6640ce80c90d32 0x184430a8225074e 0x351a0dfc5f70536 0x5a4030845f052a)))) (w 0x15e41b4836315ea 0x664003857315e2 0x2bc0fa8cfb1632 0x61833a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(18,7637776292119451017247),(22,6752269527285920596103),(23,65289410570967669760229511),(26,1121499123834839191),(30,4612122900030191558685),(40,936862535705043083),(42,6494033124652429222027),(43,9298217461878128738460),(44,1040449725315465355),(48,314457298850283296927560134190378385662099),(49,1035928528602734689),(51,63),(64,3210107309380807507974),(66,10551803340134145040398),(70,123151476981792),(73,72845455256526777952116872),(75,15503646766),(76,9150643506538129137695),(91,5111702066741042059649330818760851),(92,7859258829188820549779),(97,963884131992879242),(99,534854175943384603354314457224),(131,1062978719843836079),(132,963870386419859607),(134,12618009843415447429145),(139,413),(140,1932087675817869326),(142,326708295050078089514040086135690289143840),(144,14563926169),(146,1013423727491358865),(147,391858252256100374),(152,12765556774406822780959),(155,1841989291971141638),(156,15089576277628300705802),(160,120410416210079),(162,940939013525403961419945697309),(177,129208119910446),(178,162181455118376),(179,623991603198834106429224706080),(182,9150666050926625734753),(195,414381199336128538),(196,5973401625),(197,7859263322892843270280),(198,10551816850933027127318),(199,10551816850933027127310),(200,10551816850933027094542),(201,10551816850382935736334),(202,10738720791),(208,86871888822305),(209,86871888756769),(210,8265123215508592926751),(212,111230030490288337657135151),(214,1085496714558021798),(215,123155772473377),(216,1008893188151312417),(223,5111746645881710327819214639063127),(229,132505043869767),(231,896344759624742164817232265290),(232,222104838832168),(234,1058472368484507787),(239,2914864812663677116442),(240,13208413748962376736809),(245,727942899128487870845396770822),(249,96768768680071),(257,8523413684433464967302),(258,13355924651156800397354),(268,100617193595030),(269,102816753746087),(270,12766200861180406939674),(271,9150666051479267893455),(276,614090803631881119930512515220),(277,102265185861665),(288,32038452888361113923944458),(291,7932924197298803843103),(309,8855419042361449373723),(312,1058470170803470504),(314,990889236411711645),(315,123147517157401),(316,2810220604971565293024974859124534738839486496),(318,138554573168781),(319,8892389092256384262289),(325,708129208448498569317777137686),(340,4132304886632550826000),(348,72543223806133317556904076),(349,8264934065427111280673),(350,1117019163707097185),(356,2515288694123937369229563317796902),(362,3357586677029776121870),(363,544983388365463574),(375,119857236893723),(377,8117414171978700685469),(378,75264192533156596718952598),(380,7969808679346279465096),(383,75264635128894884081246356),(385,5111781304272878963886705298882584),(392,8671005645374336917638),(396,1058466323318300818),(399,5030631863352923613366808732680338),(407,4464512927989814886425),(408,916185044347716560333442605083),(409,13356478657140603314218),(418,569517102945257196904988704902),(419,3357586662186302021646),(420,940943845724080279005808124002),(425,916185040805901156987932467227),(426,1414163272303001642),(427,1414163272303001626),(428,114860719424504831897460795),(429,1414162721943142426),(430,14020088512495348850715),(444,72844680538322124993282214),(451,1121524412870746278),(452,481941789675601958),(454,941344690761965702),(455,14429708423),(456,409860003831472150),(457,2176963524517500731407),(458,123623216840921568749264910),(459,279803768576604364068803043350),(462,220457719136328),(470,120410885734475),(474,9150666050929377599622),(480,8855148803294063091727),(487,103371422700298189270614038),(489,579425459663930110100767072390),(496,102816552403083),(499,121510599196879),(500,131957033328807),(504,53198934889711963091337350),(506,123709286916303),(507,96768433111086),(508,65289669010057027776749704),(514,12765556771658379026443),(516,554663031952622184744351957014),(517,32039633637626512138633226),(529,4787230566592869173743951543910560),(530,72543814259587258091184289),(535,544999334170386520),(538,14314948153214964662301),(542,5111763977948954719381432126767249),(543,111611974221965),(548,1135018167241547869),(549,131951059410991),(555,1504246261309063238),(556,1504246261309063182),(557,1504246261309030414),(558,1504245711217672206),(569,1837530776011939919),(570,871584749544235018415329902624),(576,129205167112331),(578,1116976278861160472),(580,126458200178759),(589,8117382631936224305292),(594,65288156192370657376477319),(598,2089328377050015902959994136608774),(601,3948013103325702045758),(603,7018560560291902968517783527350291),(611,119861331804371),(621,441403896612167742),(622,14905446625006609326090),(623,8855446083207043825808),(628,1035949424760234190),(631,131953543487632),(636,117661637206151),(639,1540279456911474758),(640,1540279456911474710),(641,1540279456911376406),(642,1540278906820018198),(647,2039904),(661,29319734988387194570358790),(662,1932092624492707862),(664,544757696257672148603311890571),(666,837770147750133895),(667,36271058496239748084465688),(675,623989487689330235919275655198),(678,1085494518957334663),(679,13577938674006771957840),(680,127008760848519),(681,9150666051479267565703),(682,75263048690874751508447377),(683,9150634522432981614804),(684,1008925627905581208),(689,13651032017341363142683),(690,1558296054712647754),(691,1558296054712647706),(692,1558296054712582170),(693,1558295504352788506),(699,120410617757789),(707,7600495458113886093329),(711,1837521980522823709),(713,309514329630169992153807454239),(715,623984046342550349375679430734),(717,37480131907821365445066780),(719,123709756661965),(722,139103053766856),(723,15033565217),(724,139103993290957),(728,1013422626637512849),(730,139103053611165),(732,1135028616763613340),(733,8634062633025789911178),(734,4612208489316584243260),(735,7140032177226189398194071995605024),(736,67797402372312750923445173886997069834),(737,32989308706842),(738,1540350933690155030),(739,299610809352798461846593159174),(740,12765628834200420605963),(741,12322888959833724805134),(742,1012721393541556220450100592650),(743,8043708259925788590112),(748,1747449987975569480),(749,1585320401323098192),(750,1585320401323098144),(751,1585320401323032608),(752,1585320401054597152),(754,69823399115038421580660870),(756,1013428127954157718),(765,1085484072322023622),(767,59848248285538505636569102),(771,1504317188130594886),(785,57494912166266088324436131545224568858),(786,55616380669045303061651592),(788,36271648864101102147436584),(789,891425031574052344718489616454),(790,539807147055739804713724608658),(792,8892371075658583056529),(796,990912328437481606),(798,129205234262189),(800,1058470171944280203),(806,130305953980587),(810,1135036313881665675),(821,14020088496555383291949),(823,61147003124512628533347499552801423432),(824,109412398870107956376723535),(825,12322933991431280402446),(826,1085496717980852429),(827,9298217483319410811053),(829,118211393020039),(830,1058458625931321514),(831,1080994218401956027),(832,544759209186050283942687482001),(841,1085496716839960746),(842,8634062632473886818475),(843,83571004678233),(846,4612231004563995844637),(851,12765592805402864934938),(854,13651113082135461191735),(863,37783396502006285545832488),(864,856757873737670986537629917215),(872,104878779373510317423648799),(877,131957033476273),(879,102816284008587),(883,37783396384884654399250487),(885,7707625169460437423097580949741640),(887,247715023680618510),(889,66196326467762455615684746),(892,8670902060383414247575),(895,1974396),(896,3473470),(904,213856219643910),(905,1035945575932575878),(906,216055242899462),(907,218254266155014),(908,213308745809960),(909,222652312666118),(910,224851335921670),(911,224853617901608),(912,37783396411922746716946464),(913,3449143),(914,3481969),(915,3514655),(916,3547451),(917,8670811988390866665606),(918,1049465722005741770),(920,76470461755878146359566473),(921,3350807),(922,1013424829015400495),(923,27202970889757340920266758),(925,3350811),(926,3579078221850168524829),(927,3383583),(928,227808473316451472254693490710),(929,2547999),(930,13893214406),(931,1396148323769171990),(932,11437526291494759424041),(934,2103172047373022330904),(935,218256548134952),(936,216059672625224),(937,3539006),(938,63777177845810),(939,6288294709540321106910483858055195),(942,3350823),(943,3186987),(944,1040450275608092807),(946,3350827),(947,3023151),(948,129204361674891),(949,463901001343385614),(950,198094285300995605387404460046),(951,3547439),(953,17531416866987303042629638),(954,168780672630856),(955,127008023109782),(956,139100435972153),(957,1139544860908814445),(958,279255616248537110),(959,3547447),(960,1053944579668435079),(963,1751932692720738310),(964,3416379),(965,13577366650333239771184),(966,13872496542762679066649),(967,136355885244595),(968,916110691831119367050493263912),(969,3099395317538511470598),(970,3187015),(971,7637875372410832879761),(972,2990435),(973,222656742391880),(974,224306009833544),(975,10551929453568162258970),(978,1540281106246066246),(981,3383631),(983,116010826260627),(984,3481935),(985,3514703),(986,12322785372643845726225),(987,3187027),(989,1022573836776966639199118090262),(990,37782879731931553494065183),(991,29319845736440270485192726),(992,1558295504688332826),(993,3514711),(994,4612167936026800939039),(996,132505379938449),(997,13356005721448725102666),(998,1292583126337929242),(999,13208949747138566045766),(1000,72845861093901949281116299),(1001,3514715),(1003,222108463186019),(1005,279253416822489110),(1007,842269347720290438),(1008,932345737978658951),(1009,3023201),(1010,396364600662482975),(1012,614085967227491212646754500640),(1013,1824024375511933004),(1016,1117019166458962054),(1017,3449191),(1018,3481959),(1023,1117021358502240355),(1024,3416427),(1025,16912425077),(1026,3481963),(1027,91280319496422626523660302),(1028,8117553744526432493623),(1029,103907808698394),(1030,33853944816845430664527933),(1031,9150512881256066441231),(1032,114363101438023),(1034,13355924648408021327914),(1035,1135030266030686301),(1036,12685009069),(1037,481939041164967978),(1039,138548934877277),(1040,3416435),(1041,3449203),(1042,129207314858123),(1043,1085496716705276043),(1044,1000367381845491118793814278184),(1045,225331384312137681361747558431),(1047,12416524334),(1048,36574286124867380379582496),(1049,85770296074299),(1051,70730646913613844503167147),(1052,11585118278274758623261),(1054,563016480049315900),(1055,563013732344234046),(1056,4169401060405654708286),(1057,13960339527),(1058,4612208498113751007292),(1059,3440702),(1060,126455515504777),(1061,3800439155134609088574),(1062,8486322015906839584791),(1063,8264825971336050040848),(1064,436899194788372509),(1065,13893034119),(1067,708167595791243854139286085654),(1069,1080987069696835665),(1077,13651072556336153288754),(1078,623986463087249792682428973088),(1079,127007083249763),(1083,1117015867252736089),(1087,12618036867212570648598),(1088,460557218231275540829501104150),(1091,1666400589724794930),(1093,8043618172539943247899),(1095,4612231007864477114430),(1096,34155954825249060804501518),(1097,8195009662498192237714924686901287),(1098,129206173802669),(1099,128658296061990),(1100,108203325476540737525571663),(1101,1139531116342132769),(1102,1121499123901980838),(1103,9298240006267967348906),(1116,6715398548333900587023),(1121,9150548930945954291766),(1131,9150593984536695742522),(1148,916146359718113035518801985586),(1160,623994323983093688972834766890),(1161,9298212975317508284491),(1162,65289853522512868277403784),(1184,8043748781876269105287),(1185,12322934001327489499206),(1186,14832836817),(1187,130306356666570),(1188,118761685925959),(1189,111227595520068409375907920),(1190,11142342353119804121105),(1191,9150621011627119288416),(1192,9150621011629736509529),(1193,871584749913088801011032358944),(1194,113813212446865),(1195,4612208498112677388350),(1196,36574286196931021798768688),(1197,8264979067335235330075),(1198,119311441690777),(1199,13577312604388730871887),(1200,986401031759044747),(1201,36574286124865180886564896),(1202,13872496542763753201752),(1203,8486511163792654278743),(1204,118211593576471),(1205,37783101309053563839307835),(1206,3088695),(1207,36573880323514957748928556),(1208,544999332492329016),(1209,37782510941179012079419423),(1210,8486488680436113793171),(1211,436897547735777312),(1212,136901614207129),(1213,13872496542763753201720),(1214,103372308143979641864503318),(1215,3984978655114472964138),(1216,1058466323519676623),(1217,9150666051479267770566),(1218,119311240405195),(1219,119311240388806),(1220,846820506821127387566534443087),(1221,131955220553809),(1222,116562259992721),(1223,3547423),(1224,129205167055014),(1225,11142297321521979711530),(1226,3506238),(1227,13893189703),(1228,87971601784967),(1229,1013431426757615773),(1230,12618523262569463603279),(1231,12618581872586470645785),(1232,1040450275608043655),(1233,1121516168412782793),(1234,120410416398475),(1235,1040440377856114857),(1236,11142315338119512449038),(1237,1035943925054292115),(1238,1044962121572802695),(1239,123709085573136),(1240,123708951281809),(1241,14429905055),(1242,14020088512500382261301),(1243,13577348635934796931113),(1244,118211527385238),(1245,55315034689386229911437448),(1246,88521223381088),(1247,121504357154906),(1248,123709622509772),(1249,118757322833991),(1250,132506184548448),(1251,1843312),(1252,1558357077608030234),(1253,486447590540820522),(1254,139100771729565),(1255,66527433523256),(1256,100616656593031),(1257,12987070831177367224352),(1258,3514721),(1259,37781108826483329887191071),(1260,3383643),(1261,1589821252104241226),(1262,37782326473739374294351901),(1263,6774550139004043850762386988482574),(1264,4612231004015582208029),(1265,3099395317540793450536),(1266,1013431426891784399),(1267,1040449725382910154),(1268,120960977658003),(1269,120960977592525),(1270,139102919450829),(1271,3481903),(1272,11437814525719537303574),(1273,14765604954),(1274,72544072514005389804699687),(1275,15705358435),(1276,8486326530506415587462),(1277,1630361895557537869),(1278,3449175),(1279,8302021239699354034383),(1280,100065759387671),(1281,842273747646120104),(1282,463901001410535438),(1283,571994192503022884788084400151),(1284,12987588814957059964960),(1285,8634112167667311427626),(1286,9150593984536427307062),(1287,1544788004408262688),(1288,3416445),(1289,4427475311459307946008),(1290,213310893555784),(1291,4280040989702083723286),(1292,120960977592459),(1293,968389932254576791),(1294,436899746759032864),(1295,1053945129088696458),(1296,842269349062525062),(1297,1040455771220271273),(1298,1414190210337841178),(1299,13651644583316341571634),(1300,34155733468823776454246414),(1301,3416411),(1302,128658296438834),(1303,13208332673172088709158),(1304,113643491678320666228826199),(1305,842273747042107549),(1306,15100797073),(1307,968389382498607239),(1308,127005875364010),(1309,70728875868538639284846730),(1310,102816082608267),(1311,15100354663),(1312,14630445139),(1313,129206643695786),(1314,13208413754460270542886),(1315,1053929181136314398),(1316,1053968771675086944),(1317,623994321178661605931961794590),(1318,102816149790859),(1319,972895731307700371),(1320,118211795427475),(1321,134702658117778),(1322,279240771163570190),(1323,1751915099662180358),(1324,842274297670213779),(1325,76171182131349388753494155),(1326,1080987070167130256),(1327,8892371099301170503857),(1328,127007553347719),(1329,1053958323832209555),(1330,14698496083),(1331,1053962173465280650),(1332,6494024117452704669832),(1333,87421711753366),(1334,118208171581593),(1335,136351858475181),(1336,1053962723422486666),(1337,1711436585998450748),(1338,986406529787338887),(1339,8486484158686758821927),(1340,12987052816778924843040),(1341,968361341193633926),(1342,74961333632214064328998944),(1343,66192267688615847093600278),(1344,12550873269),(1345,842273747041861766),(1346,1918659564040838266886),(1347,32340684347767820887670790),(1348,1302551),(1349,91277847263391892178780174),(1350,1612380482732572742),(1351,842273747780321437),(1352,100615985488010),(1353,114363102060679),(1354,1666400589724663858),(1355,1630361895893024810),(1356,2072696),(1357,1396148323836420118),(1358,132505379938511),(1359,4612231004014038671389),(1360,14020088509751603503133),(1361,129207314800838),(1362,118761349890134),(1363,11745411115),(1364,563003285104230429),(1365,65288746528713412862705809),(1366,120410953302163),(1367,11745444009),(1368,1058466322848080019),(1369,4612194984014522073136),(1370,109411771653779054783848495),(1371,134704537428114),(1372,132505044328583),(1373,87421443301514),(1374,481918149437308975),(1375,129207314825423),(1376,4612194984015327379516),(1377,129207382008013),(1378,123709756268691),(1379,8523413693780991590574),(1380,136351656902713),(1381,11208482951),(1382,968386083359498375),(1383,1058466322915647686),(1384,15503646895),(1385,8486470663288824971398),(1386,12987052816778589241376),(1387,102261762416683),(1388,129755929460842),(1389,972895730905194646),(1390,1013428127551529110),(1391,13577366650333239574576),(1392,8486344547653704138899),(1393,127008023109834),(1394,14429708426),(1395,1121530463204606041),(1396,123709890977992),(1397,995413729243398294),(1398,10671513686),(1399,6899911046515666509959),(1400,14698561741),(1401,1035930730847658123),(1403,8855274878243026100282),(1404,15100485749),(1405,409875950441316374),(1406,1040449725651345608),(1407,100617461899411),(1408,121510196502728),(1409,1843320),(1410,15100518517),(1411,1558296054712688666),(1412,123709622419609),(1413,563016479780880440),(1414,436899747295903776),(1415,414381199000584218),(1416,3948017612972844769342),(1417,4612122917624525439038),(1418,27506161805062804009533446),(1419,8892172917275381571719),(1421,29319698144468883111936022),(1422,10551947470165694996502),(1423,10551803340134145040406),(1424,12282224775),(1425,10671595665),(1426,64987548258139110620332170),(1427,1040449725517127830),(1428,12765709902292852490266),(1429,3407934),(1430,129205167079470),(1431,900821639964467334),(1432,32039412254177976394006534),(1433,129207784661197),(1434,1139539913509298381),(1435,87421443293329),(1436,13577312604388663763017),(1437,118208171548817),(1438,909820593754480779),(1439,1085494518957400233),(1440,12987052816778052313120),(1441,1035925232752582790),(1442,557137701925110516157045162118),(1443,4612122915973915475997),(1444,4612122917624927993888),(1445,32989308665882),(1446,32438948806682),(1447,279253966913945622),(1448,4464503913093844582425),(1449,118761685926023),(1450,113813010128967),(1451,120410483581133),(1452,32439284351002),(1453,8486475169637500330190),(1454,69520097645399546329940136),(1455,945838393240854617),(1456,86441553801710807428620317),(1457,13208413754460270772294),(1458,9150593986729276547159),(1459,66196141545404274179309590),(1460,86441553675610017862246425),(1461,4612167957469693886543),(1462,8560329705974331457736),(1463,1040455772629491847),(1464,20771256465248756028669911070975082502),(1465,1080992019110232231),(1466,12765561280205473407007),(1467,614085967264501865862003212471),(1468,100949475365906288218857546),(1469,11437373169657520209951),(1470,73752592536779443454320793),(1471,8707921672962785788108),(1472,1040450275608510671),(1473,86441110967250403264249873),(1474,708167595791297905581151739926),(1475,1842020078430904330),(1476,56831271407087194713720835609845137439),(1477,70730646787437730873163814),(1478,26297235985448724523532298),(1479,3911169165215450349574),(1480,127558852591655),(1481,127000640020519),(1482,14765744211),(1483,279240771163602966),(1484,355810211233259542),(1485,13355966599),(1486,15772115119),(1487,126035128903319905672847442),(1488,534855082268526168386226962446),(1489,114860719424487787185266717),(1490,37782326473728379245256730),(1491,9298240006267967611082),(1492,9298240006267967471818),(1493,100953275899579284265820174),(1494,1842002487586930694),(1495,1657454962584387664),(1496,225331384385924658206408327174),(1497,69520835506133846053937167),(1498,69823804974949733793915039),(1499,100616052662407),(1500,9298240005711164063804),(1501,4612194984016132833342),(1502,7464550728467797728603775821422622),(1503,30830486416546749686562822),(1504,76171182131347190535807180),(1505,100615985537177),(1506,106390084357094681826557981),(1507,3039579),(1508,827042477460455760500823244872),(1509,931039717331005828323848421448),(1510,972895731106177048),(1511,62481180285764706409408955042008801321),(1512,14020088512500718198876),(1513,981903480452710598),(1514,1085494518957662409),(1515,203424886317172),(1516,9150296712870456139806),(1517,1121523315976626377),(1518,563003285842821152),(1519,972895730301067417),(1520,1044962121573015718),(1521,1504253408134668358),(1522,123624987840968476690931730),(1523,1062978719373934731),(1524,116008611299462),(1525,103371201177208931308200006),(1526,827043686533867342118183862342),(1527,923349534779777160),(1528,986406530055225478),(1529,118207567044679),(1530,1630361895557636173),(1531,111230030490288337657126959),(1532,129207382007947),(1533,66196436693305054948753422),(1534,86871888371745),(1535,124807120543910),(1536,1139513522344231051),(1537,1040450275608019079),(1538,7674777839166848221226),(1539,1085494515534741673),(1540,102816552403090),(1541,972895730502393991),(1542,129205234262155),(1543,118207768879242),(1544,129207717552333),(1545,3357640721874572009491),(1546,8634040113378721489070),(1547,13577366650333038387277),(1548,1040451375187288265),(1549,118761684885527),(1550,103367622153040725921095702),(1551,14765744203),(1552,8634062632476034089098),(1553,139100906021032),(1554,121510733349021),(1555,6774587278111916776881606179225670),(1556,837770147146154130),(1557,8523233532199885226119),(1558,1040433780786192519),(1559,120960977551443),(1560,1540278906014392339),(1561,136903762043084),(1562,1121523315976511686),(1563,1040450275608289415),(1564,12987070831177098764368),(1565,8560329705974532849870),(1566,136903761952921),(1567,9335110971468507898056),(1568,1058448728514551943),(1569,10551929453568162258958),(1570,17531343052985563827470346),(1571,63778251751486),(1572,911193692718559914615343013959),(1573,842273746773524627),(1574,37783101264010418793480221),(1575,616567892894588971334980010152),(1576,65288746528717261354746001),(1577,1121499123834757255),(1578,13356357008817132494890),(1579,130306826453197),(1580,120410550649032),(1581,6494033124652764766344),(1582,124829265653040831970082903),(1583,940905157330561774439864434704),(1584,1044962122311327951),(1585,11437373169657520111647),(1586,6774604611388197632482549650612238),(1587,1000369195234265582234898202696),(1588,118211460325511),(1589,127008023118031),(1590,9298240006267967594703),(1591,8707921672962785812686),(1592,120410080870557),(1593,6936836653536768132494457265832008),(1594,12322934001327489499150),(1595,129206576603275),(1596,1040445877025063113),(1597,76473708738656327737770163),(1598,129207382008015),(1599,7261360160768925175141195976376392),(1600,76171182131349388417908877),(1601,1612345298024603689),(1602,12987016787981905813536),(1603,1085496717980688557),(1604,13960339531),(1605,121510599155912),(1606,129206509478033),(1607,1058460275534569670),(1608,3383358),(1609,941321048107474976),(1610,13892198471),(1611,127007486197895),(1612,120960977641619),(1613,623996741318188052621787824276),(1614,1040455772629557383),(1615,8523229028602338467990),(1616,119861331779730),(1617,7018337715373481954060030612308060),(1618,500916249596007452945182734355896176640080),(1619,1080990919330308294),(1620,8486470650642897944723),(1621,1121523315976560841),(1622,14020088509751536082989),(1623,12765561280206010277919),(1624,1540281106246066198),(1625,279803768576604378913216659487),(1626,13577920662914648899632),(1628,1053962173465280683),(1629,27808651527885493341773846),(1630,32989308600346),(1631,7018308004812538888719964559761467),(1632,100616052662425),(1633,118210050777247),(1634,8523238035801190350995),(1635,118210990121095),(1636,116009685147786),(1637,972895730905047175),(1638,508963937866727472),(1639,12618117929806504124441),(1640,1013428126947156118),(1641,74960116147105199498666038),(1642,129205167079599),(1643,70730204169238078947467402),(1644,14020088505352482938909),(1645,118211392749703),(1646,118211392823431),(1647,129205167079563),(1648,1116992771535577142),(1649,1842004685268148230),(1650,14020088496554242416693),(1651,1824007878944710662),(1652,123709890822301),(1653,824254950284402785),(1654,12550840490),(1655,129204361732241),(1656,3800277003555106447377),(1657,129205234262191),(1658,1135030266232520905),(1659,1693422187489067096),(1660,968374537145409671),(1661,10671562899),(1662,12618117932005862875158),(1663,1035927981598785670),(1664,3947972561032108744751),(1665,32039412254177976394047494),(1666,109413152407687),(1667,1053944579131490442),(1668,132502896558225),(1669,8701369146621527943908864100089870),(1670,15100797085),(1671,106390785351392678063595552),(1672,71032730812578761746538634),(1673,102816552444043),(1674,6936682920978861400204),(1675,7674741838960152158348),(1676,1058469621383405766),(1677,8634062628076712738963),(1678,66498447071048940081250442),(1679,8634058124470373564442),(1680,1040448076048335047),(1681,8486470661088258408595),(1682,6774587279018832520536411041497158),(1683,1116992773346967574),(1684,8855446040867859054624),(1685,118209782145162),(1686,468430992672538662),(1687,1121523865061097589),(1688,986402131471908998),(1689,972895730300936330),(1690,8597218681173656813736),(1691,15975159617400802197518),(1692,13208413754460539248678),(1693,14429708435),(1694,886435798775119776134115835951),(1695,8855491084563197567006),(1696,98416425255046),(1697,14698537162),(1698,1121496924475826326),(1700,856711332602670283501880361034),(1701,9298240005718076661856),(1702,119857237205085),(1703,8855419053355559501905),(1704,1040432681274695830),(1705,7933036814229268979851),(1706,1121493625538412688),(1707,1396148323836420134),(1708,109412398870107956041179215),(1709,8892339564757392293904),(1710,1135039063399309484),(1711,1040455773166624934),(1712,86867525984283),(1713,69823804979453883109982342),(1714,203423811911730),(1715,69520097640890996886749318),(1716,1053968768856653883),(1717,981902930159517831),(1718,1062978720112394410),(1719,299598718729367594470465421318),(1720,279249568330498086),(1721,103366957998188231465033759),(1722,1044962121573064870),(1723,128107534688406),(1724,130305685299339),(1725,9298240006267967332522),(1726,1666430276807368786),(1727,1040451924875952278),(1728,1040451924875460755),(1729,14161272979),(1730,139102919409821),(1731,13208922725544895512623),(1732,120410886193298),(1733,1657439569421631536),(1734,14698537099),(1735,963870386017198219),(1736,13892198475),(1737,481917599413035034),(1738,8486511180284925698087),(1739,12323415953557894586382),(1740,11585118260682304167978),(1741,851282596503937190),(1742,30829600828698431366184966),(1743,129207784546474),(1744,108203325476540737525309487),(1745,12322906976431257542726),(1746,13577312602188029493265),(1747,70730646958593210692648998),(1748,12617969311018801094687),(1749,123155906691105),(1750,86441110967249853172858887),(1751,623994324019996184319509495980),(1752,4612231007312774914077),(1753,846820507706706249576388157522),(1754,9298240006267967250602),(1755,113260301246479),(1756,23575750664013640577925126),(1757,164378196393990),(1758,17531121683048928624328710),(1759,6936818044912748806290),(1760,11812552750),(1761,117661972979861),(1762,1974368),(1763,132499272048727),(1764,10671562887),(1765,123155906789409),(1766,12765556774403601195019),(1767,100616522227758),(1768,65289927079803932852248712),(1769,1139539913509036205),(1770,139100771688618),(1771,68007981018575742270840969),(1772,8523413693231168536710),(1773,428),(1774,127008760971335),(1775,842274847224881318),(1776,12550791341),(1777,1080977166776803345),(1778,1135011022429913265),(1779,123705729687702),(1780,68007981018575742002372745),(1781,8855364983771751915550),(1782,9334894775043202564230),(1783,2039932),(1784,522467590393020466),(1785,12282224726),(1786,65289410557456870878118033),(1787,14698561611),(1788,37783248892016100811194400),(1789,8265123232005697019962),(1790,103366643671187),(1791,118208171425926),(1792,37782879876064335702245407),(1793,8043600154838469697559),(1794,8043753311868604825746),(1795,123323420671523352985853984),(1796,6936818044912748806295),(1797,1053968768856514614),(1798,86441110967258649601458198),(1799,2072672),(1800,1058470170803527855),(1801,986399381686542483),(1802,8855364950236311781438),(1803,65289927304997658451706002),(1804,127005405601927),(1805,123709286916241),(1806,102816149790893),(1807,37783101309056311812931632),(1808,1085496717980590253),(1809,129758144512139),(1810,299607785746815195682787483658),(1811,1044962118284271751),(1812,13577348635934797389872),(1813,12987016787981905887309),(1814,6288274916705013683695291581448232),(1815,8634058098081557733406),(1816,8486322008206566809616),(1817,11585037196439035723823),(1818,69521389070625237620080840),(1819,13355929156955920621615),(1820,9298140884736309698590),(1821,1121523315976298665),(1822,129207314809039),(1823,123708951314577),(1824,11585118260681968443421),(1825,1117015863091470423),(1826,68311725110943160459386910),(1827,1080981022584717456),(1828,76170444040882567685316756),(1829,134704805863570),(1830,36574175471427284665614392),(1831,7895918098815776399390),(1832,2176963524517836308502),(1833,8892344068353730928655),(1834,15637799081),(1835,1053962173465305226),(1836,968375087236817043),(1837,103371644061157803948630038),(1838,511825889608668848169087311724323287924790),(1839,1135030265493815389),(1840,8855364996965891448886),(1841,4464634531777159290905),(1842,75263159357832243644145800),(1843,8486430115495793778730),(1844,87421443252359),(1845,14697603155),(1846,1612347497450889254),(1847,15772377295),(1848,9298086833846011830353),(1849,29319882629919617180581894),(1850,12323321319691535917070),(1851,70730646931632093517660294),(1852,10671538209),(1853,12282224787),(1854,139102919475357),(1855,103916131229846),(1856,13356577678601401155626),(1857,1302561),(1858,409860005375066123),(1859,128105185665196),(1860,8523238036351483216022),(1861,72845344589573134576918664),(1862,123155772538913),(1863,5111761502069503500065466437730346),(1864,8633859946850014077069),(1865,623996741243824546295480508441),(1866,9298276032309361516649),(1867,1040451924674601105),(1868,1040433780853498025),(1869,8707921672960638042284),(1870,12282224778),(1871,100615985381510),(1872,139100771754162),(1873,828762948898177171),(1874,968375087236694151),(1875,1040455223813529757),(1876,9298240006267967209642),(1877,623996741465770981066986209340),(1878,1062942976655351883),(1879,1058472370632253579),(1880,3357663246472329019406),(1881,8486430115490425069607),(1882,481918149437284378),(1883,8265123242997524987979),(1884,1040455773166362759),(1885,118761685925911),(1886,8043618185727237677083),(1887,12618009845614806229017),(1888,69519064483545852848431127),(1889,91282754745888277596069930),(1890,11437445228900892729391),(1891,129207314800841),(1892,104576031409769848825667615),(1893,3473467),(1894,9298276029017134923869),(1895,6899911046515666370695),(1896,1819518574713471015),(1897,968358042658816138),(1898,37783212016547850600800318),(1899,1121523313157791913),(1900,48384350666774),(1901,102816485187731),(1902,1080965627274182828),(1903,118761685672083),(1904,1139537711868403758),(1905,981886983951613974),(1906,1824026575072108616),(1907,1135036313881764015),(1908,9298240006267967193133),(1909,1837537373954220104),(1910,8855473083357954695207),(1911,1121523313090437255),(1912,13872496542762075299913),(1913,1085494518957334697),(1914,106390084321065885076029457),(1915,1040427732599718026),(1916,15089702393262884872232),(1918,9150666051479267565734),(1919,1842038771873669164),(1920,123617277286611945135743031),(1921,7932924208295196278922),(1922,203423812059234),(1923,837770698042949779),(1924,1751930493697449994),(1927,15053002578592818323462),(1928,299610809242095478857383075846),(1929,100617126535303),(1930,1040450275608486038),(1932,842273747645841542),(1933,4612194984015730008106),(1935,1823983689688825871),(1936,1013429227197423769),(1937,3383355),(1938,74962256293718160435437736),(1939,8892267487368991449233),(1941,481941789944037418),(1943,8265132240304597991457),(1944,837770698043023529),(1945,103916131229862),(1946,3579078220201102409754),(1947,240186966941153587736965496846),(1949,65289705903524282327285908),(1950,9298140851200600817696),(1952,103916399558813),(1954,1135009922515615900),(1955,11812519982),(1956,3288653839),(1957,14020088509750865256508),(1958,4464621029226359275576),(1959,432),(1960,1058458625931436205),(1961,4612208498113751253054),(1962,83569393999959),(1963,7140032177226632345236223594078240),(1964,116010692018355),(1965,102816082665617),(1966,64986551913254707258335368),(1967,64987289796530653948436616),(1968,4169401058206027333664),(1969,12987016787981905428497),(1970,100617059377297),(1971,9298140911124588765262),(1972,12987016787981636984849),(1973,708171221535739103332985470998),(1974,113259361722383),(1976,7933045805483658739859),(1977,9298140877039728304144),(1978,8633724794875492786192),(1979,8043744286519219970071),(1980,12987016787981637378080),(1981,69521536658088626178605256),(1982,1062978718434410635),(1983,9335043388333549133969),(1985,623976789503702350425024282656),(1986,7261716727097430492021553135042639),(1987,8117490718327281189009),(1988,109413756493959),(1989,8080633258976881090700),(1991,1044962121572728967),(1992,65288783476248604570755222),(1993,846779546564903046),(1994,7674566196924947456136),(1996,940910601039015841510602686524),(1997,75263491412736369298186390),(1998,79167052046361),(1999,13651032017342168522807),(2000,13651612981694099316791),(2001,936836693155217457),(2002,94909975052706117683920943),(2003,12618036865563303231567),(2004,9298212975316300472413),(2005,7464550728467797728579036809797680),(2006,707145415577936006),(2007,1824007880823758854),(2009,8523382168583667310797),(2010,8117288054694178070667),(2011,240187269025021027455676391430),(2012,15200626076826045120544),(2013,12322785372643577421855),(2014,9298167937122211668057),(2015,12986944727088460570656),(2016,98967926169768),(2017,13208350699117684908079),(2018,931005871798913197877985361976),(2019,931005871798895159290219675704),(2021,7600896314764337471503),(2023,129205167055017),(2024,1139514621117661341),(2025,98967926202513),(2026,9298140900131283918875),(2028,74962256293718162583183510),(2030,8671010147324763955334),(2031,9298240005716868702286),(2032,139098825392161),(2033,8117553796213345214663),(2034,129206509420683),(2035,1058470170803527819),(2036,963857191877664907),(2037,14905478146905801613352),(2038,3874072990348069928984),(2040,1855536378696826912),(2041,4612231016111887859772),(2042,28110587807869520008265734),(2044,1058459725509836934),(2045,8634085150470546735193),(2046,8523382168583599734931),(2047,1053944579131260967),(2048,6936696433977102327948),(2049,7305658334849832984711),(2050,87421711728785),(2051,4464548965584940433470),(2052,517514552912656480700996878472),(2053,986407080079843475),(2054,100949475365906288218857486),(2055,86871619936289),(2056,66801158213357756927279240),(2058,4482848325663525781442146834940040),(2059,2351166),(2060,70730646931628243549544618),(2061,8265069170115585171488),(2062,12322906976431257542670),(2063,623994324093756131316914692244),(2064,3800385095994014294027),(2065,9335115471769600229556),(2066,481917599077490714),(2067,1058466323519627465),(2068,932356187030601873),(2070,1053968769124950074),(2072,132506587684998),(2074,1504313881341321230),(2075,4464548962835691454496),(2076,91277847448039477437923375),(2078,1837521980254511180),(2080,396364600662540310),(2081,3800425643785434152982),(2082,563016481123303486),(2084,416),(2085,12322780866295170981919),(2086,1058466323519627468),(2087,557139818504521028891992793228),(2088,842273747780182166),(2089,123155906756641),(2090,15772278874),(2091,347),(2092,708172734500929640585205383199),(2093,37783396411922196894187582),(2094,9298167939323516395550),(2095,927828387811295254),(2096,53332220182560),(2097,544988887064903712),(2098,9150643506538532241505),(2100,123151208546336),(2101,986405429805555859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517773 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18447584b5024d 0x1c0ce80c91a82 0xe9c2fb8b6f00ce 0x184689800880c3) (w 0x1860df85f716de 0x66434d808709dd 0x23b2043c467149a 0x1674835819f10da)) (q (w 0x33ec0cc8d830ae6 0xe94043800914ce 0x1d1474383ef08d6 0x2dbc030860f08ce) (w 0x762030c0670bee 0x21e1288fcf19da 0x3314510406180c2 0x13e451c8a3d1522))) (q (q (w 0x18447441bf83fa 0x360c6104061837e 0x1b7c2b98cd5037f 0x20f42bd858b11d6) (w 0xbc447b88f5111a 0x184033836b06ee 0x17dc7798d28844b 0x6d40ec88771f9e)) (q (w 0x8941c58d0d036e 0x8960338199033e 0x38921c5cbb911e9 0x1e64336459d8086) (w 0x37f477b466d8be6 0x2234cc251181a 0x1b7e0ff869b9bfa 0x1f7418785bf118d)))) (q (q (q (w 0xb044238c910e46 0x67c0da81bd0376 0x6646c7835f0192 0x76c36f824f033a) (w 0x410236fc06711d2 0x2aec43b87999bba 0x1a642fb806711d2 0xd8a51ec29d049e)) (q (w 0x1e644618b4f0582 0x6623ccc8e91592 0x28f43cc88c3837a 0x32434c85f700ce) (w 0x18411286df033a 0x2e6c30a42259dc2 0x1a662fb80611bb2 0x6646c781bb1aa9))) (q (q (w 0x6ec13c46df949a 0x8bc38583771d1e 0x67c0338ced0d36 0x33240cc8a710e12) (w 0x1a640ff819d0dbe 0x1842fb8e3b03b2 0x21e7708225010e 0x21c0fe8bff1769)) (q (w 0x18645d8ee100c2 0x2c1a043c83311ed 0x1ba43aa42258b16 0xb3425a85c3030e) (w 0x1a6632e89ca84f3 0x15ca34dc2630485 0x40c29a46df8b46 0x35aa3ccc16d0dd3))))) (q (q (q (q (w 0xa9467848338206 0x28f620e84cc854b 0x29524edc9db0bbd 0x5cc0d14a4d80ce) (w 0x1a452a4af5833e 0x1f360a787cc9633 0x2ed60338b1910b1 0x2ed45dccf9d10e5)) (q (w 0x2ed606488a501ea 0xfd23e6c7cd1639 0x35240bc81cd09ce 0x15ac2b2888b0af6) (w 0xd7c47590570956 0x2ee477141cd86d6 0x2a3c3868eaa963b 0x1b840ec82bf057a))) (q (q (w 0xd7c6008e4b1032 0x34d402681cd163a 0xc5c18a8467155e 0x13c51c8299053a) (w 0x141c6658009083a 0x19c5da88bb015e 0x229423483fb01ea 0x332c5f441cd8192)) (q (w 0x1f3447543158a0e 0xc4c064836911a6 0x12ac233849520a6 0x7341fd80f5114a) (w 0x13c2348315083a 0x153a189c469062a 0x1c0c370826b0c2e 0x1abc524816d006a)))) (q (q (q (w 0x211c5cb88131046 0x16418d82c11922 0x332c25580c900ce 0x166272846b0a0e) (w 0x249c49186191b4d 0x2dcc37082bd1252 0x160446d426b83b6 0x6343e685651faa)) (q (w 0x204c4c789d911d6 0x1f344704315903a 0xda418a854f123a 0x87c63086170e06) (w 0x19c02c831704d6 0x141c66584ab0192 0x414c2fb84e508d6 0x12544c684970922))) (q (q (w 0xfec07a88a508ce 0x107c20e81cd0626 0x332c0048469009e 0x17da02cc0af0a0e) (w 0x30a0e6c6151546 0x5ca135c059015e 0x1f3446d4313809a 0x1642664315922e)) (q (w 0x16613589a5015e 0x2bc26484e31431 0x3ed2135c0590a16 0x71c2f643178382) (w 0x9ac266435f892a 0x9ae02c850b015e 0x22272c067024d 0x2bc02c802104d6)))))) (q (q (q (q (q (w 0x11ac39a8cb480b3 0x9ae64888130926 0x22047a347cd80ce 0x207603384ef1502) (w 0x20743e6882f03b1 0x347453781a3111a 0x124c27385eb026a 0x2794790849507ea)) (q (w 0x4240648a930e8a 0x8400c801f0006 0x229402c80af021e 0x43c010801f039a) (w 0x20763858059015e 0x21544308fc310c5 0x207438484a8905f 0x43c01087451526))) (q (q (w 0x2bc26483a100b2 0x215672a863a8953 0x1b8468383411bbd 0x287a42ac00310aa) (w 0x177a440cc091476 0xd047248dcb103e 0x39b208fc6e1023e 0x153c7b589351dda)) (q (w 0xd0c09a819f0382 0x47c30b863b1a7a 0x73c42a88bb1102 0x275440987f31002) (w 0x32444238b2b0e4e 0x12a424b8703132a 0x132455b83a109ce 0x7c00180c900ce)))) (q (q (q (w 0x11ac40e8aa30032 0x11a42b683fb1526 0x843a28109187a 0x47e02c80af021e) (w 0x23d21a1cfbd127d 0x234a254c8ed206e 0x19c2544087810e 0x2a4c23588e90953)) (q (w 0x47c02c80af021e 0x14022a7c81d1b56 0x24dc4928521141e 0xdfc29081ce8c77) (w 0x235c6e588f502ea 0x67c09a83251536 0x1fa20e7ca0d11d2 0x8bc35782cd1812))) (q (q (w 0x18ec23a8f2b0be2 0x20042808a0d039e 0x1f743e1877f1046 0x26543a988471656) (w 0x263427084e71922 0x19c08f854f092e 0x42447484ab0192 0x11ac40e8aa30032)) (q (w 0x11a42b683fb1526 0x164057810f0042 0x43c010801f039a 0x177a084c059015e) (w 0x276a087c85f1ee6 0x2a4c234846b07f6 0x424266411f8042 0x160408f4109815e))))) (q (q (q (q (w 0x22ac71c811e839b 0x73447641cf915a 0x297438288eb11ee 0x12ac08281b118d2) (w 0x142c5e980af00b2 0x2223ac1090a0e 0x2bc23a80f31fca 0x3b4a23ac1090a16)) (q (w 0x222a2a7c109015e 0xb745cb836702f2 0x3aa444f827d03ae 0x236213ec5f50ca6) (w 0x7342c888791f6e 0x2e5c50e89771faa 0xc5400580c900ce 0x14ac44243158192))) (q (q (w 0xd9e4bb89730afe 0xa8c15082c503a1 0x36544c98ce70eae 0x15941b388c7124e) (w 0x1dfc01f88eb1826 0x29545cb87d30ede 0x310445d89950ea6 0x2c0648067062a)) (q (w 0x24cc0e68922862b 0x9f411783151232 0x138c27380c900ce 0x125c235850717a6) (w 0x11a41fd847518d2 0x153c08281cf0a16 0x12ac08480af00b2 0x304c01f8366839b)))) (q (q (q (w 0x19c08f8a55172e 0x11ac47680c90016 0x204c6fc868a823f 0x245c4908c91188e) (w 0x17bc30b811f123a 0x73c0e68d5f0c26 0x11ac66484ab00ce 0xfec23a8c69092e)) (q (w 0x1642a7810508d2 0x47e084850b015e 0x19c4bb809917b1 0x11ac08f870311da) (w 0x1642a7810518d2 0x414a04cc109015e 0x142c7f280990a9e 0x4242858aa30212))) (q (q (w 0x47e50d81088133 0x185c6238d2f10cd 0x218c41785f11a72 0x79442387f3054a) (w 0xf040d58190839b 0x7320e7c865124e 0x1d4c3bf81e513e2 0x248c0d58b18839b)) (q (w 0x22e452a41ab90c2 0x73c07981cd0362 0x32445d80090356 0x1c9c28380af0956) (w 0x2a9c32541ab932a 0x1c742c78f62839b 0x218c49a89250e6e 0x1abc16782cd039a))))))) (q (q (q (q (q (q (w 0x211c4118c910fba 0xfc4fb8b2b1002 0x3cc0d88a55172e 0x17dc6af80c90016) (w 0x6ac45f800900ce 0x157405784ab00ce 0x103c1d283d507f6 0x10746648d5f097e)) (q (w 0x16404c85f7023e 0x2a4c00441ab8212 0x12fc05781ab153a 0x6ae084811f083a) (w 0x142c0d5898d08cd 0x228a0d5c109097e 0x192c166822f1812 0x291c41188010d5e))) (q (q (w 0x22c445788471656 0x33246af81ab1142 0x17dc08f83fb083a 0x16405784ab00ce) (w 0x299a08fc0990212 0x264084811f0a16 0xc9437088b48357 0x3f0c1868d390c2e)) (q (w 0x228c57988bb03ca 0x392c52386af059a 0x12ac06488b30356 0x1dfc4588507015e) (w 0x211c41187f30ea6 0x47c02c88a1115e 0x73603380990212 0x73e5898705116d)))) (q (q (q (w 0x73c13ec3fb08d1 0x73403388ab0956 0x22b408f81090a16 0x87c3818a4a839b) (w 0x17dc23588b100ce 0x73c52f8298839f 0x7c30b8d631972 0x119c2fb8d5f0c1e)) (q (w 0x4242858059039a 0xa620e6c11f0132 0x17dc6b18a5f1972 0x82465c8cfe839f) (w 0x222c5cb41cf839e 0x344c6b182088533 0x372c14c4209803e 0x73c52e83170412))) (q (q (w 0x34cc00f810508ce 0x73402c80c900ce 0x139c04c85f7015e 0x141c2858bd309c6) (w 0x372a0e7c11f0212 0xa72104c19f0626 0xc5c5c242999972 0xc4c234431590ae)) (q (w 0x159c1c98dfa86cf 0xd9c44581a50326 0x19c18a819f117e 0x22ec4ca87270fa6) (w 0x19c00181050532 0x2bc0e684ab0192 0x142c5e984e309ce 0x4240e7811f0a0e))))) (q (q (q (q (w 0x11a2082c0590132 0x2f4c1d18105084e 0x42408f85070a16 0x13c60440998132) (w 0x2bc04c81ab08d2 0x266084850b00b2 0x142c53389ff08cd 0x3b8a082c0990212)) (q (w 0xa74124805f15ea 0x139c2468b01092a 0x11a4551899107ea 0x23ca02fc4670e8a) (w 0x11ac0338735199a 0x47e30986170926 0x22ec08f870b04d5 0x3324082846700be))) (q (q (w 0x42428580c900ce 0x358c3e6405f8132 0x119c7f288bb0bee 0x264084850b0e16) (w 0x41602c805f0006 0x17dc385821f19fd 0x11a4233804f0926 0x17c00181051fca)) (q (w 0x164084850b0132 0x17e2f5819900b3 0x2d1204cc6390999 0x2a4c23381990a16) (w 0x17e02f8059015e 0xe9c43982d711e9 0x32438588e908ce 0x16402f810101da)))) (q (q (q (w 0xfd42718098820b 0x16408088e88133 0x40404c81048213 0x164057805f01fa) (w 0x26651e846880bf 0x42425580c909c9 0x4040048099074e 0x26602c80af01fa)) (q (w 0x283a07ec05f11d9 0x2a4c280810588d6 0x324474810b10ee 0x26402f80af0956) (w 0x11ac3848a7c8213 0x16407e850b08ce 0x4340828a92823f 0x47c474810b0a46))) (q (q (w 0x2bc2558873117e 0x2fa2082c0fd0132 0x37ba08fc05901fe 0xc344758ac91626) (w 0x23ba0d2c4ab0192 0x1c8c45f81a503ca 0x33fc45d41a5908e 0x26403381a50357)) (q (w 0x6620d2c05901fe 0x358c1f785e5084a 0x69463585f718c2 0x3fc04c805f015e) (w 0x1f8c77a41a580b2 0x13c0d241cd95be 0x47c20e841f0826 0x47e08280fd07f6)))))) (q (q (q (q (q (w 0x1c0c52e8b2310d9 0x42423580670992 0x16407e805f08ce 0x414057810b0042) (w 0x133202fc099023e 0x2bc02c805f01de 0x17c05780eb1a62 0x23a202fc46900b2)) (q (w 0x17c1d3850b024e 0x3a0c25580c900ce 0x120c0e6405980b2 0x142429f898680bf) (w 0x3f602c850c8133 0x132a082c04b1901 0x34da084c3a30b56 0x47e6b887531766))) (q (q (w 0x19c1818e93117d 0x73605f8170834b 0x2af4388836d0869 0x364c1668143027e) (w 0x116a0a1c1dd03c6 0x2bbc44e41cf93be 0x3c52135c1d70672 0x30cc16bcb8100b2)) (q (w 0xc5661281748607 0xb5c1e389810bf5 0x150c16b43678836 0x104e3818ee68783) (w 0x279a212cd191381 0x3e4a213c2d7128a 0xc946a84435981a 0x3f9430b8d2b0db2)))) (q (q (q (w 0xf1c16b8d750a32 0x14ec4c3447583fa 0x1caa266c3c705ae 0x7620fdc1fb0c82) (w 0x3452135c26b18a6 0x148c2e245098096 0x1c40a6818e8a57 0x4e606581388a87)) (q (w 0x18fc03389f71035 0x15fe68f88e88a9f 0x1abc1d384ab0a25 0x18bc30945138c02) (w 0xf346018cc9164a 0x168c2f645e596a6 0x93457780088bd7 0x3ec6bf45fb84aa))) (q (q (w 0x3342309cd23098a 0x1eac7f84639874e 0x15b4575463b88b2 0x2e626080b88c97) (w 0x16de2db84e315d5 0x2292395cff50a01 0x69e4398859034e 0x3b523a9cf83118d)) (q (w 0x23ac47b88f10d66 0x1f9447447cd91ea 0x31823f1c3a7078e 0x3ff21f9c2d707e6) (w 0x367c1d240fb81f6 0x25dc2c18d4e8fd3 0x1cc388481d961a 0x3243bb407380f2))))) (q (q (q (q (w 0x37c242ac8e9105f 0x2efa42bc2e505da 0x147c01f81490022 0x2bec52a8b97024e) (w 0xf643694127896a 0x3cc230fc61f0c02 0x6d42df485f867a 0xfc5f1879290c3)) (q (w 0x2c5475885650ad6 0x19c25a85250a3a 0x15ac52b87c690cb 0x14e658a853908ba) (w 0x24323e3c7c310fd 0x19c696486792ce 0x222e29185e09103 0xdd62ca83750e41))) (q (q (w 0x1762459c067202d 0x11c42a188b99e12 0x26544bb8b0d0e4e 0xf64259490d80ce) (w 0x174e03385d30bb2 0xac434f87050d05 0x1d0c0c6468383a6 0x2f82185c0670616)) (q (w 0x1ecc6ed47439aee 0x89c09749679f76 0x2d42a281c31ba2 0x89e1bd863c8387) (w 0x25da31ec2551af5 0x25ce033904108a6 0x19c1c483070a09 0x26062f8893492ef)))) (q (q (q (w 0x15cc56184c30749 0x1ecc0e74991984a 0x2c324cac067132a 0x19c0c349a580ce) (w 0x2446f4808e830f 0x37b2092c495024a 0x33424ecc007000a 0x37440e1803707d6)) (q (w 0x14424edc0e9006f 0x19c14849df81d2 0xa3e033828e8523 0xa4a146c0670519) (w 0x19c0c6429380ce 0x6460338190831b 0x64a0c7c067031d 0x19c186419380ce))) (q (q (w 0xc260338308861b 0x2c4a187c067061d 0x19c58549e780ce 0x27fe0338b4893e3) (w 0x2d42507c067169d 0x19c4154a1980ce 0x25c603389709057 0x211a420c0671081)) (q (w 0x19c380484780ce 0x286e0338b108e03 0x2e5a2e6c0670b99 0x19c5c14a3980ce) (w 0x212e033884a9477 0xe2251ec0671775 0x19c623438980ce 0x28760338a1c9497)))))))) (q (q (q (q (q (q (q (w 0x20fa3b6c0670ed9 0x19c41e483f80ce 0x29560338eb0907b 0x3caa52bc0671565) (w 0x19c6b84a5f80ce 0x16f603385bc94df 0x3d3253ec0671e69 0x19c7a94a8f80ce)) (q (w 0x2ace0338b46954f 0x3cf255bc0671ec1 0x19c70a4ac380ce 0x2bbe0338b0e95d7) (w 0x411257ac067200d 0x19c8214b0180ce 0x2c360338e009617 0x21121a3c067068d))) (q (q (w 0x19c40d484580ce 0x25fe033897e9037 0x164a53fc06714fd 0x19c436459380ce) (w 0x2c3e0338da690db 0x22423aac0670ea9 0x19c79b489180ce 0x1eee03387ba9623)) (q (w 0x1d02589c0671cc5 0x19c16a474180ce 0x2c660338d0a85ab 0x333258ec06720b5) (w 0x19c5b84b2580ce 0x102603384089657 0x304a5a2c0671809 0x19c6264b4780ce)))) (q (q (q (w 0x2d3e0338ba49693 0x12b2145c0670515 0x19c70f44ad80ce 0x1b9e03386e696a3) (w 0xb224abc06712ad 0x19c0ef42c980ce 0x2026033880883bf 0x223a259c0670965)) (q (w 0x19c403488f80ce 0x2dc60338c64900f 0x3fca25bc067096d 0x19c08f4b7380ce) (w 0x2e060338db0823f 0x161a5c1c0671c99 0x19c34c458780ce 0x1a76033869c8d33))) (q (q (w 0x2bea3bec0670ef9 0x19c7064afb80ce 0x2e5e0338dac970b 0x2b022e3c0670b8d) (w 0x19c4e54ac180ce 0x2a2e0338a8a9397 0x1f6a5c5c0671715 0x19c68047db80ce)) (q (w 0xe2e033838a974b 0x37e25d9c0671c59 0x19c13c4bb580ce 0x136e03384da84f3) (w 0x15fa2a1c0670a85 0x19c3a9457f80ce 0x1f3603387cc8ea7 0x37c240ec0671039))))) (q (q (q (q (w 0x19c42b4bb980ce 0x19e033812690af 0x91a093c1030645 0x5f4012424782fa) (w 0x19de6e98676804b 0x59a3efc0030fbd 0x14d445d41678602 0x22ce45980848a6b)) (q (w 0x22325ddc70d1b55 0x81a459c8d31166 0x170c45f420783a6 0x21c1c54bd991a6) (w 0x62c597812e97c3 0x2872597c4e109ce 0xb3c1874be988d6 0x3006038871c97ff))) (q (q (w 0x17844b187bb0fb9 0x258e5f9845a8f77 0x205432282631b79 0x1b431d42638806) (w 0x376c352852c80db 0xcb40698b13141e 0xf5c2188ff48a5b 0x1a960788c2a8c77)) (q (w 0x76214bcdb5052d 0x2a3414e48158442 0x2a3612986550bde 0x2c4e1aa804506ad) (w 0x30167e980bf1a29 0x304e1b98a250de1 0x23ca56bcad711e1 0x39459b4c2b8566)))) (q (q (q (w 0x131e26380b29883 0x23a2623c0e52009 0x1604807818714a2 0x2c744744c4d91ee) (w 0xb6417f8f7111ea 0x16c27684e303b2 0x17446d5817102ea 0xe840cf831511d6)) (q (w 0xbfe5fe900f0182 0xbfc4698d611899 0xdac18a88eb11ee 0x403c06083a1033e) (w 0x23a217fc47717fa 0x1c1447b8581030e 0xc5447588a5029e 0x403c06083a1033e))) (q (q (w 0x138e8078a5117fa 0x2fea58ec57b030d 0x3241874bfb88ee 0xb2616489ca97fb) (w 0x60465885d5030d 0x81c6834c4d8306 0x4646ed420784b6 0x94c5f34119875e)) (q (w 0x2f9e07c8d8084b7 0x10846bc86f51ab9 0x22ea12dcbf904b6 0x17f43554c539aa2) (w 0xcb4067830a98cb 0xcb664f8d508617 0x22e2185c2cd0615 0x1c9c4ea85431682)))))) (q (q (q (q (q (w 0x11642168a1c9173 0x32066ed87b308da 0x1172065c0cb0e35 0x234a648c0770766) (w 0x39ca64fc8eb029e 0x115c22c801107b2 0x11662a181490ac2 0x285265bc5811601)) (q (w 0x150c784890d0a52 0x1852662cddb0e4e 0x2e62664c201079a 0xaac6d54ccd819e) (w 0x3cc01382f88557 0xbfc27188f299ab 0x160441e42ff91a6 0x33c60f2830c89c7))) (q (q (w 0x340641e858b1119 0xc3254fca9f1119 0x1c543d04d0b9b2a 0x39447e586ee8f43) (w 0x347678486ee9a33 0x31e06389150a21 0x24564f889691535 0x13ca4b4c1db061d)) (q (w 0x13ce2bd8817097e 0x34723c8c7490f21 0x7740f187190f0e 0xa3c14882370462) (w 0xb5a68ecf4f0ede 0xba04cc7770132 0xe92017c54901e6 0x2f1c54a4d1f8786)))) (q (q (q (w 0x111404445678ace 0x3fc73c40918122 0x348e68388ba978f 0x414c6e58cc71849) (w 0x3cc6684d29978e 0x168c57481a1078a 0x22a694cbc71a52 0x69c4e08d2d80ba)) (q (w 0x17b42a281a11a67 0x34d65e3819f1a52 0x76402e849b0b61 0xa6014808f04ea) (w 0x6840d3805d1a6a 0x67c2f685451382 0x257213acd29178e 0x9c6e5819f1a5a))) (q (q (w 0x9d4829849b9b56 0xf141fc45b1978e 0x17402d83a503b2 0x4cc060808b078b) (w 0x9c2d88cd5025a 0x414c6e58dab01e6 0x9d65e3819f04ea 0xfe60cf80270115)) (q (w 0x36ac2f68cc719d1 0xfe65e3819f07f2 0x17b4674802b0115 0x67c1fc9053034e) (w 0x302c316402b978e 0x414c2f685af19d2 0x9d45e38005033e 0x33a40b5802e84eb))))) (q (q (q (q (w 0x3041e2402f8bda 0x9c66a8133025a 0x9d4079802f1b56 0xae5e3819f0056) (w 0x68c0798027018d 0x140cf802b0342 0x151424d402b978e 0xaa017cbc70056)) (q (w 0x6840cf90531a66 0x1740148bc7005e 0x6840d389c11336 0x67c015802f20a6) (w 0x33446d54029978e 0x6400e8bc7034e 0x414c2f48e1a8057 0x7400c802b004e))) (q (q (w 0x87200cc029178e 0x115c22d8e2f0302 0x2dfc6ed87b30fa6 0x300c28a85f5074e) (w 0x12ac014846b178e 0x27dc5b5402b96a6 0x17dc2a888eb11e2 0x292c35988f4805f)) (q (w 0xac0178c6f0bde 0x12ac25f84e7203e 0x1c1c47388f716a6 0x12542508ce90a76) (w 0x1c2c24e8e1b0932 0x2f1c0cf81a1034e 0x15d4265402b8052 0xa741108fc0805f)))) (q (q (q (w 0x10e4017416b8536 0x178c6638b53074a 0x3cc09680c1000a 0xa400c819f0a8a) (w 0x3cc2a280c70056 0x64002819f0056 0x23dc52b88f28057 0x9cc33e88f12046)) (q (w 0xa7c1108edd1f82 0x8c221809102d6 0x14541d2810917de 0x3043e48cc716a6) (w 0x67c66a8133025a 0x64014846b000a 0x414c0798dab1b96 0x132a017cbc70056))) (q (q (w 0x26141f6800518b2 0x414c01780290a7e 0x23ca063c02b178e 0x11ac37e86b112b2) (w 0x1c3c22188f50a32 0x24414f89450a96 0x23bc0cf895d0032 0x3cc0638517079a)) (q (w 0x414c017853f0f92 0xa45e3802b1b56 0x22ec6db8a048213 0x22fc05f81d9055e) (w 0x414c0cf8f890256 0x23bc14f8dab1b96 0x4ac17b88148257 0x2441e681090706))))))) (q (q (q (q (q (q (w 0x67c38780c70a2e 0x152c0798dcb0032 0x36ac29f898d0f92 0xac829802f12ba) (w 0x2dca00cc029178e 0x2e44477402986d6 0x3d3c3b78a050522 0x14541418bfc8057)) (q (w 0xaa017c8a513ae 0x3d3c3bf802f1b6e 0xd541b58c048057 0x22ec59e822f14d2) (w 0x22c1f783e50056 0x67c1668f4f0e52 0x64004805311a6 0x36ac82980331b96))) (q (q (w 0x3d44dc808a8057 0x25740cf802b117e 0x309401980530b56 0x15d46c68dab20a6) (w 0xae6e580190012 0x2d4612895d1be9 0x15d42d5802b01d2 0xae6d58dcb20a6)) (q (w 0x1314017c89b11ed 0xac6c288f68123 0x39143ed402b9b96 0x1db445f807b059a) (w 0x4cc11c80c901ea 0xa7c7e982211176 0xcc045808908d6 0x17dc4ae83a503b2)))) (q (q (q (w 0x3044738f7f11e2 0x36342108417017e 0x242d680530412 0x640cf809111ee) (w 0x234c6d58dcb20a6 0x3792048c02b07f6 0x14c18b8177017e 0x31c2b6850c818f)) (q (w 0xcc045808907ca 0x105c7c5895d074a 0x372c829819f00a6 0x3d7a044c6e31b56) (w 0x3ce2d58c250066 0x3cc0ba82f11c91 0x2405a84c51ee2 0x414c00c819f0112))) (q (q (w 0x2443718dab1b96 0x64004402b8056 0x2461b5838a8113 0x1c1c2ba804d02ee) (w 0x2fe40cf870d0e16 0x8ac01580890b46 0x6842a289de809b 0x13426286df098a)) (q (w 0x1192015ce830056 0x146416b404d931a 0x23c11180388113 0x340447b40398116) (w 0x23da079c8eb11ea 0x234c44688f50d3a 0xe146f280548213 0x67c0bb817305f6))))) (q (q (q (q (w 0x16bc74181a100a6 0x386c74181a10e0e 0x4ae060831680ab 0x8ac02a8e1b0b5e) (w 0x3a0c11540559d06 0x27045278008843b 0x88e24c80191c36 0x170c05d836b02e9)) (q (w 0x327c0048e1b19d2 0xac0cf88a511a6 0x3a0c11188bf093a 0x15602a821d0032) (w 0x3a46e881c30719 0x2ee2a28019033e 0x1ecc06486390ce5 0x21640358ddb0dde))) (q (q (w 0x23cc01588a5193e 0x15447381a70e1a 0x3d470241c39d06 0x1c3472381c3117e) (w 0x69c0d185450176 0x156741802b00aa 0x3f420e1c7311ba1 0x11040b9421d8706)) (q (w 0x37446fa8083074a 0x20e05a80e9033e 0x5ca111c967012d 0x20c4ae8945088a) (w 0x372c829819f016a 0x20e74180551b56 0x5d437e80bf0d91 0x16045ec88f706d6)))) (q (q (q (w 0x67c650884116ee 0x327c47688eb1b96 0x152428c88a50056 0x23cc74190530a96) (w 0x36ac04188e70f92 0x414c4ae8443128a 0x290a139ce8300aa 0x259c47888bb04a6)) (q (w 0x257413983a70966 0xac475905308d6 0x20c00488a511ce 0x94e00c8e8300aa) (w 0x1dfc120820f061d 0x9847a784b305d2 0xb3468c8b590efa 0x32407a88bf17b2))) (q (q (w 0xac64f84cb0a22 0x11ac1d38e83114a 0x239c47588d320a6 0x20c004803b0056) (w 0x94c00c8e8300aa 0x20e015825317a6 0x12ec2978b971629 0x15a42ed88f50192)) (q (w 0x1c1438485b7195e 0x275439388eb0af6 0x144407a8bd88483 0x234c8298caf0956) (w 0xadc15d4253914a 0x160447b821d0062 0x67c0ba836b04a6 0x327c47688eb20a6)))))) (q (q (q (q (q (w 0x2402988a50056 0x3a0c6d58dcb0032 0x94c1208dda84a7 0xac64f88ed11a6) (w 0x294482b8e83114a 0x14fc26783a311ce 0x3a0c6e590530182 0x20c1d083a30946)) (q (w 0x36e202ac46b00aa 0x22fc44b839303d2 0x3d41d386590326 0x1424288850d0192) (w 0xfec1b584ab0976 0x2ca401d8b4f15de 0x294447b80090b02 0x23ac46980190e06))) (q (q (w 0x414c0608dab00fe 0xac64f88ed1b96 0x1f4c39385f5114a 0x20e74188ef1bb6) (w 0x1f3459483fb1ad9 0x90647688eb11ee 0x8bc12085b502e9 0x1a2c5ac836b0cb6)) (q (w 0x5b430c88bf17b2 0x204c3e9808311ea 0x327c47981171bb6 0x640cf88a511da) (w 0x234c227846b0056 0x26340608491092e 0x257416b88ef1b96 0x1548298dab0916)))) (q (q (q (w 0x35b447840839d06 0x32f451f822f147a 0x234c64f88ef11ee 0x407c189836b114a) (w 0x1c1c67480c102ea 0x2ec16b800907ea 0x69c0d188f30a8a 0x12542498487091a)) (q (w 0x67c23580550106 0x156741802b0032 0x20e56e83bd01f9 0x151405dc5ed19d2) (w 0x67c0d38dab0346 0x20c674822a8483 0x3a0c02a819f0bda 0x1f4c6448b748107))) (q (q (w 0x15ec45282539bb6 0xac47588d300aa 0x202c37e42739d06 0x259434586b10cb6) (w 0x23dc38288f30c32 0x20b42eb85810baa 0x22fc08b82531026 0x22944768c9f057a)) (q (w 0x23ac46980550032 0x20c47788f50056 0x23b2041c2731d06 0x151447a801900c6) (w 0x3e8c81c42538106 0x94c45f8c8d11e2 0x67c45d8f4f0ede 0xe9402e88ef11a6))))) (q (q (q (q (w 0x15412085490a7e 0x3a0c04185451b96 0x7641c0870e84a7 0xc415982ab02ee) (w 0x94c045808f07ce 0x14fc1d2805d033e 0x372c02a82410a92 0x20e74180830a8a)) (q (w 0x6843cb89c10175 0x67c120808320a6 0x23ba041c0551d06 0x2ee35986d3147e) (w 0x15ec475896b197d 0x4542f68fc71f8a 0x1f4c41680bb0a32 0x67c3598ddb022e))) (q (q (w 0x23dc473802b0e1a 0x414c02a870710e6 0x45674188f50106 0x2c02129c53102e5) (w 0x17b4211857b0cb6 0x45c41680bb0a32 0x23dc47a81150bea 0xac0cf90530e0e)) (q (w 0x2ee04180551d06 0x117208acfad0115 0x317a139c6731eea 0x328c139880f00d6) (w 0xfec82588ba84e7 0x241398ba70caa 0x23ac47388f3114a 0x1f4c5088f5f022a)))) (q (q (q (w 0x41241d383eb0f66 0xe7c2dc8bd31bb6 0x1c1c2bd8f7b09d2 0x67c2a285ed0e1a) (w 0x154741802b0032 0x4562fa80bb0106 0x2f4a139ccb711d9 0x2dfc1cf83a307a2)) (q (w 0x9cc32d85f50032 0x23ac47a808311ee 0x23b213ac1150056 0x814355834d0b7a) (w 0x208440088f10be2 0xa0e47a86b32092 0x1a7c15982b51d35 0x146436986170e1e))) (q (q (w 0x36ac2fa805504ea 0x9cc141865b0d66 0x45c41688f711ea 0x23ac04188e711de) (w 0x3a0c08a88d30056 0x1adc35a89e284eb 0x22fc16681e10d56 0x2d8c1d383ab17be)) (q (w 0x1fcc2f8865f0cc2 0x70c0044283908e 0x67c3288b7f0832 0x70e6d58dcb0032) (w 0x17c420182830c89 0x196c4af88ec8507 0x186414188f10386 0x204c47a88eb0bea))))))))) (q (q (q (q (q (q (q (q (w 0x41244108801022e 0x234c13a88e711de 0x3a0c04180bb022a 0x23a0e1c8f30056) (w 0x22ec0bb83811fa6 0x67c47882050472 0x17447388eb11a6 0x5ca141cdcb1b56)) (q (w 0x19e47118009016a 0x25742da805d0506 0x9d438281c30a92 0x36ac47790491002) (w 0x67c2fa81151b96 0x154741802b0032 0xe92041c0bb0106 0x2ee05a8a511f0e))) (q (q (w 0x23a08acde5011d 0x14c3819053018e 0x36ac6e580190012 0x67c02a80830e16) (w 0x48c62741c39d06 0xe942db803109da 0x33d471a80511f2a 0xac00c80090386)) (q (w 0x414c2a58dab1b96 0x3a0c0cf80550e16 0x48e04187030e12 0xf4405d843b12a9) (w 0x294428a8df5074a 0x152c09180e9016a 0x1c2c8298dcb1b56 0x3a0c00c819f0106)))) (q (q (q (w 0x9b450d8ad88107 0x12ac0b882f703b2 0x3744288812f0062 0x23ac05a80e9033e) (w 0x20b2091c8e70056 0x1a7c30b86d3022e 0x1acc38782b30a32 0x3fb20e1c8f511ee)) (q (w 0x22946db86d31a3a 0xa7c134836f105a 0x27c4580883d022e 0x1acc0e188bb011e) (w 0x48c28c854b11ea 0x174223843b084e 0x16d41d288d311ee 0x154741819f19d2))) (q (q (w 0x15ec0418a510222 0x48e2a48df4811f 0x67c091808f0175 0xda047c0b501d2) (w 0x67c0478dab0a8a 0x8ac0748e830032 0x3a9c11540379d06 0x154741819f0bda)) (q (w 0xfa4614408f8106 0x3d45ef833f05ea 0x196c1f1868a8247 0x15a41fe8ead0a6e) (w 0x8bc3e988130962 0x376c08b8aef1082 0x1b3409188bf16b2 0x44438788f31316))))) (q (q (q (q (w 0x15ec47388eb11a6 0x372c27a8c190b6a 0x3a0c452802b193e 0xb5c01b808f11da) (w 0x3aec0c941238106 0x2bbc03b87270956 0x229447a85c71bb6 0x1c24091426991da)) (q (w 0x15ec4528c9f04d2 0x23c473802b11d6 0x48e741808305ae 0x22a134cfd31175) (w 0x30426585110236 0x240298055033e 0x36ac6e58019006e 0x5cc0158e83011e))) (q (q (w 0xdc0048053033e 0x23c6d58dcb0032 0x22ea08dc1231d06 0x4a40b841238566) (w 0x22c2a28dcb033e 0x240298055033e 0x36ac6e58019006e 0x9b6741811b0a8a)) (q (w 0x15ec2da8a7311ed 0x2ad447842759b96 0x1a04063865b0cf2 0x20045088275089a) (w 0x14c469819f2092 0x31e45d8dab1b96 0x113213ac65b04e5 0x36ac6e580530412)))) (q (q (q (w 0x322c0e180c68413 0x87447b82750412 0x22c47380310252 0x14c136836b15fa) (w 0x23ac00483a511ea 0x15242a58dcb1b56 0xdc08d85450a7e 0x3a0c0158019033e)) (q (w 0xe2015c08300aa 0x27042a0803780ba 0x414c0d081a7011e 0x67c74180550056) (w 0xddc0b8402b8032 0x28cc6df4039817e 0xdec80080090496 0x67c0eb81d300b6))) (q (q (w 0x372c829802b0032 0x86480840559b56 0x5dc6df80f518a2 0xc40cf802b0072) (w 0x23e15b8e8a8107 0x25847be827511d5 0x23c4798b7311e2 0x15242a5895d11ea)) (q (w 0x1540ec8031033e 0x23dc1b58dab20a6 0x23e6e5802b06fe 0x3142063c3e10055) (w 0x76406380f581ea 0x67c8298dab00aa 0x1540ec8083011e 0x372c01c8dab000e)))))) (q (q (q (q (q (w 0x20e0cf802b20a6 0x23dc4778d851831 0x22fc5378a5703ca 0x414c0cf83ed01ea) (w 0x23e2358dab1b96 0x3cbc1bf8a5711ed 0x30404783a50882 0x884235900911e6)) (q (w 0x23c4045829f056e 0x9540278a691176 0xc4041822f049e 0xac0cf803903b2) (w 0x1546d58dcb20a6 0x3d7411090148107 0xe40b981d90062 0x20c00480e9016a))) (q (q (w 0x414c0158019033e 0xe602a8dab1b96 0xe940ec82d90171 0x3a405a8df50062) (w 0x174004895d1ebe 0x36ac02a803900a6 0x640cf90531b96 0xcc67440398056)) (q (w 0x2ac2f6812d016e 0x29442888e1b0162 0x1c1c015819f01d2 0xe400c80090a8a) (w 0x68c4ed800880ab 0x640cf854500aa 0x15ec41e40558072 0x130470d85ed00bb)))) (q (q (q (w 0x5bc68b40838a22 0x20c057850d0bda 0xac76f836306d6 0x1c2c47a870711ee) (w 0x6840d38039033e 0x326c70d408b80aa 0x29c057808b0bc6 0x3b7c1b1836b0106)) (q (w 0x1c2c47a802b1db6 0x69c38388f7033e 0x20e01c80550342 0x15044e085e7006d) (w 0x6840d380090106 0xe400c819f00aa 0x14ec4cd82528033 0x139c70d403780a6))) (q (q (w 0x132a02ac5ed02e6 0x15602a85a30b5e 0x15428685e31a2d 0x67c0038053006e) (w 0x4440d08019034e 0x88c47340838072 0x17b4235849516b6 0x385c28683a70106)) (q (w 0x69c029803700aa 0xe40cf81110342 0xde4528019000e 0xc5c2f680c11c35) (w 0x1542f1904e80ab 0x151400c819f00a6 0x58455340558072 0xf8412a88f10716))))) (q (q (q (q (w 0x1c2c47988f50d66 0x154123888d0e1a 0x64015870711ee 0xe401b8873114a) (w 0x3b0c3b38bf680ab 0x93c12a88bb11e2 0x1c2c1c54083845e 0x239c041836506d6)) (q (w 0xe4386870711ee 0x22e00c802b00aa 0x221a047cbdf1811 0xe9c22d87ad1042) (w 0x22c31e85ef011e 0x1c2c47a83690582 0x11ec0358545000e 0x239c04188f310b2))) (q (q (w 0xdc439870711ee 0x15401c88a50e1a 0x23c2015c02b0032 0xc4c0b98a3d020a) (w 0x178c47780c1147e 0x90416b83f508d6 0x1c1c47988f70056 0x151402a81a30e1a)) (q (w 0xe40cf803710e6 0x1c6200cce830032 0x258c55b402b80e6 0x6447688e71316) (w 0x1bc201bcddb0f66 0x1a340e885d704ca 0x305c35f879b0d16 0x1b9434540398d7a)))) (q (q (q (w 0x1b4c01c847f15ea 0x204c416832b0652 0x412408b89cf1422 0xf2c66b40398a42) (w 0x1f7202ac00314c2 0x306c577406b822e 0x12ac3aa40739472 0x1c5c3d3840c8107)) (q (w 0xe447df8cc48117 0xe72047c1170fba 0x284c3c183730cd6 0xba467240af866a) (w 0x146c50b40af815e 0xee205bc4af0d72 0x144205cca150f2a 0x338a063c4c501f2))) (q (q (w 0x3ffc18740e980ee 0x28e207acf4f0efe 0x441c441058292 0x11c40d411b801e) (w 0x83c1464129808a 0xab445d416f8426 0x70e12288ba82e7 0x22ea0e9cb171175)) (q (w 0x61c47542099bc2 0x1e6c3f64219993e 0x231442588c8843b 0x25cc52642239182) (w 0x91683288ec8483 0x22ea123c5531175 0x4a40c74253973a 0xfc218872a84cb))))))) (q (q (q (q (q (q (w 0x26943e183d70022 0x376c76c8a39149a 0x9b657d8409122e 0x444d2863b20c1) (w 0x140451c8a4d007e 0x9d676c8ddb0f86 0xa0e25a85811975 0x31ca157c0111b71)) (q (w 0x41843e187a507ae 0x22aa15acddb134a 0x22a445788a71096 0xbd62bd89a485e3) (w 0x23ea17bc9fd108d 0x27f4189cafb1cb6 0x88e111884701a6 0x1c40c780470231))) (q (q (w 0x2f8c2388fa70102 0x3744c789fd0f62 0x211c38089a520c2 0xc5e1d78b0b1e9e) (w 0x22121c0ce111175 0x1c6c3ad438393fe 0x12d446c438583da 0x256c48b438d859a)) (q (w 0x1c40a586ee8727 0xcac0f687590e2a 0x1dfc1668a9b061e 0xd047c8439d9e9e) (w 0xee64fe85c48757 0x355a1e2ca231e49 0xf4630b86d912da 0x2e221f0c0df0e8d)))) (q (q (q (w 0x321423b83af17c6 0x29f45c3903c87cb 0x38721f4c2b500ce 0x213403342ad855a) (w 0x24ba1f5c8af1232 0x3b421f6c8ff156e 0x1dc3c943ef8f36 0x2f8c61884070b96)) (q (w 0xebc5bc847707ca 0x3ee404043f9990a 0x103623f90608813 0x23cc42c8e750bfd) (w 0xa440ed8ddb0f66 0x3d3c3b788bb0896 0x232c58688c4882f 0x5fc58e85ec8833))) (q (q (w 0x67c3d284e50a32 0x108e25a8ddb0f86 0xb52112c35d0449 0x22f475e83e91b9a) (w 0x109e6ed87d3118e 0x37c3cf80670725 0x23a46ed8727084e 0x5ae0b58d50884f)) (q (w 0x241201cc6190071 0x29e448244399436 0xcb40b5443b990a 0x11442b4416b83fa) (w 0x3240b5432d943a 0x22e446844439472 0x28e41968ecd0b02 0x23b46ed8727031e))))) (q (q (q (q (w 0x41245158705193e 0x19b2222c8eb15a2 0x23dc139888f144a 0x3b242b583fd0e0a) (w 0x234c47a84b5029e 0x111400c88e911d6 0x28ac3c486870bf2 0x327c0ef4273a092)) (q (w 0x1bfa1fec2731176 0x1c743f785f3111e 0xa2c764840501ba 0x234c47a84b5096e) (w 0x17e41fe801911d2 0x1f0c39390491456 0x23ac13988bb1bb6 0x356c23242738e1a))) (q (q (w 0x23a43e083fb07d2 0x32403780690eee 0x41241c882d51456 0x239a1fec14f0bf2) (w 0x11d446b444584e6 0x3f541c988e313fe 0x45c4168443029e 0x10cc294880c888f)) (q (w 0x27fc65b8f4b07ba 0x236c359843397ba 0x22ec1fe88e311ca 0x1a1c8248a11088e) (w 0x18fc382844504e6 0x235c4ff44478e1a 0x357c0a78fd50726 0x23a21c9c1fd0886)))) (q (q (q (w 0xff446940898112 0x111413983931176 0x1c3422385f70e0a 0x234c41783908727) (w 0xff4386842687fb 0x9cc2fc839311ce 0x257454e8c8e8727 0xf421fec8850a7e)) (q (w 0x357c630851903b6 0xe4c47543d185ae 0x1b4c6098fec8727 0x20ec16387290dae) (w 0x31742b387d5105a 0x23b42c08521160e 0x6447484b504ee 0x1c1447b870d0d66))) (q (q (w 0x23ac64f88d311ea 0xc040be8bbb092e 0x11161c9827311ce 0x1b44223cc890f81) (w 0x23ac64f88d311ea 0x2eec13988e7092e 0x23a422288bf02fa 0x10f2139c3930032)) (q (w 0xace24b82b31e4e 0xe4e0ef84431175 0x2432222cf090e31 0x5d2047c08f0a5e) (w 0x306405d84cb09ce 0x23a205dc1c10a22 0x324037877707d2 0x107c695444d9176)))))) (q (q (q (q (q (w 0x113222dc77715c6 0x17e416a83910886 0x23a2221c14f089e 0x1464290844d85ae) (w 0xb5c1e3842488e3 0x11944e488e8884b 0x53c6ed87d3099a 0x4428e80b888eb)) (q (w 0x139457d819307b2 0x10b47a7898f170a 0x12d46ed87d30ad6 0x33a405d40b9830e) (w 0x1c1c2a28c19010e 0xdac43988e911da 0x2f645b480df011e 0x173c4c780c9117e))) (q (q (w 0x239c7a783910726 0x234c64f88eb02fa 0x17e404c8426811f 0x22fc1858873089e) (w 0x327c47588ed0886 0x26ba05dc08f11a6 0x25c16a847500d2 0x1334474419391a6)) (q (w 0x64c45f839101be 0x234c475808f0176 0x31342be81ce811f 0x2ee00c88e908ee) (w 0x17cc23d84db039d 0x1c6c3a587ed0366 0x1ec14580dd0002 0x12dc05d84b5080a)))) (q (q (q (w 0x23a43e98f4f131e 0x376c3d987c30032 0x37c5cb839c8327 0x333c0c98097117e) (w 0x263c3e187d3096e 0x18fc7a78ddb0432 0x327c2fc88e70afe 0x6447484b511a6)) (q (w 0x23c115815911d6 0x265c3d2419382fa 0x23a447a88ed0a42 0x2a2c47841b38032) (w 0x288c19b81db04e2 0xb042f7831d0646 0x1c1c47b8a95111e 0x1f0443983fb0366))) (q (q (w 0x60c068876f1042 0x41243e187d30192 0x25c6ed80b91e9e 0x12d44698c9f0bf2) (w 0x23ac047801911d2 0x23d413988f30326 0x23b42908afa8173 0x23da0c9c01911d2)) (q (w 0x37c0c9870704f2 0x6447480b9117e 0x327c46988f5011e 0x3ccc0e6408f91d6) (w 0x5ac7e980531fd2 0x2e60fe829b1a0e 0x64e23685910bbd 0x319a0d9c3c51175))))) (q (q (q (q (w 0x64c81e41cd9dca 0x28e403b87dd19c6 0x9065268241022e 0x23dc29486b30dd5) (w 0x15ec2d689a5143a 0x1f7441d85751682 0x5f46db88b31e46 0x239c47a88d30c7e)) (q (w 0xf0c041850c84e3 0xf44468c250a92 0xb3438288f70d66 0x23c2ba88d3117e) (w 0x37c13a403d91ea 0xf4041c8e90a42 0x9c404b88bf048a 0x23b447a808f02fa))) (q (q (w 0x12bc525403d8d0e 0x1e742f983bb0d6a 0x5467187ef0f46 0x1f743d98b412096) (w 0x2e646408f231bb6 0x239c0be8db703be 0x17945f8851084e3 0x914041895d181e)) (q (w 0x10841388097117e 0x5f401e83fb082a 0x234c31f808f0bf2 0x2fc201ec8ed11ea) (w 0x2fe460785111806 0x14cc2bd88e910e6 0x2adc50e84a90a32 0x23b44c588f5011e)))) (q (q (q (w 0xf6473803d11e6 0x23a429082f518f9 0xf447688f508b6 0x37c5b34083811e) (w 0x91404c88e90a42 0x23d40be8083117e 0x23c01e841b11da 0x2ba44f28c78807b)) (q (w 0x9c620d8c7d0107 0x1fbc2f98af91495 0xfec825801519c6 0x1ecc2b985750956) (w 0x77c4598ddb0b46 0x17e40be8db71732 0x234c01e808f0c7e 0x29ca139c8e711ea))) (q (q (w 0x168c2d089bf010e 0x9d62e8855d0af6 0x23dc14dcb951529 0x20ec41182750e0e) (w 0x23c01e8f23108e 0x234c45f82cd11ea 0xf41388273012e 0x14745c6403d811e)) (q (w 0x15cc25584e50a02 0x1c9c5c2814b028e 0x365a139cddb0f86 0x376c3d9827308de) (w 0xc2e1df902885eb 0x31f20c5c0270315 0xeee20d830b184a 0x386c83586a50011)))))))) (q (q (q (q (q (q (w 0x2fe458485ed093a 0x389c09643c38b46 0x8a40048027094a 0x127470d80c120d6) (w 0x168c5fc8b090bda 0x3242578500825b 0x26ec41d87c30dd6 0x7647918ddb15ea)) (q (w 0x1acc29088410c62 0x2bd441d86ea8453 0x2dc213c6b31e46 0x8a445f80df059a) (w 0x23dc479849f0126 0x16b442083d50066 0x414c0cf857b184a 0x23b4290817d1b56))) (q (q (w 0x8a6473801911d2 0xe641cd8591084d 0xe6e1fd8b188733 0x2db42f78a4b0aea) (w 0x127c04944279bb6 0x109c01989bb03b2 0xe6413980c902fe 0x20b435986d30c2e)) (q (w 0x36dc3828f2311ee 0x414c0cf80970c62 0x23a447685211b56 0x5f4115822911ce) (w 0x23c31f88d311ea 0x109e343803d0032 0xec425c82730739 0x14843f287550732)))) (q (q (q (w 0x23dc35982cd01be 0x1a1c21388bf0e0a 0x23b400c88e90bf2 0x5f4115822911ce) (w 0x18fc01e88d311ea 0x62c0044273811e 0x5f46db8d968317 0xe664738ddb0f66)) (q (w 0x36a41d884b90739 0x25c45f80df0fca 0x262c6ed87c30732 0x17e4473822904e6) (w 0x8ac469808f0c7e 0x6447488ed0a42 0xeec01e817d11ea 0xf46d5822b011e))) (q (q (w 0x27d4403422982fa 0x21cc58483c30bda 0xa046db82f501a2 0x3044469819f012e) (w 0x23cc4738f4f0ede 0x8a411585a30e1a 0x23a447a817d011e 0x129a139c03d0032)) (q (w 0x1acc2f686ab10de 0x76c47b812d1612 0xb341f087071a4e 0x208c13988bf01be) (w 0x234c0cf88470e46 0x168c38688e911ea 0x64608817d0456 0x31f4114808f007a))))) (q (q (q (q (w 0x8a40be822b0b46 0x90201ec08f007a 0x10ec49d412d81be 0x4c6ce422994f2) (w 0x31245f1420d841a 0x8345454241886e 0x2e640a581471352 0xc0404b83931b6e)) (q (w 0x1dbc47385f902fa 0x2e0447b420d9e9e 0x2f5461285a5111a 0x234c2bd8a7911d2) (w 0x1e742948e0684e7 0x2eca17ac1931682 0x3bfc36a8d570422 0x32b43de82f50eba))) (q (q (w 0x1bfc108c2cd0d66 0x211c391820d117e 0x45c3ee882d1076 0x234c47a88f111ce) (w 0x3c221ccc5f9007a 0x28540428b1f00e2 0x14a412080858b36 0xe644798ab7190a)) (q (w 0x2d0410688bf0422 0x17dc047855d0bf2 0x23b447888f511a6 0x20b440987dd11ce) (w 0x1ecc39381171076 0xf442387231bb6 0x316c4dd81d8841b 0x18546ec80f1003a)))) (q (q (q (w 0x26a4545829f03b6 0x17dc04b8b3f1b6e 0x3d3c3b788f111a6 0xe743de802e803b) (w 0x1f9425584b90762 0x5f416680df1b52 0x644748ddb0f86 0x7bc5d28164805f)) (q (w 0x101c1d483b10102 0x259c15182a107fe 0x262c4d48c751516 0x25c00e8db711e6) (w 0x36ac290802f117e 0x6447490531b96 0x1ecc3b7820d033e 0x23b44738ddb1e9e))) (q (q (w 0x5f446988f511e2 0x7601e808f0bf2 0x32746c680fb0011 0x3ee7788e5c805f) (w 0x59674b84cf0b35 0x119c1d38b9509fd 0x1f743e1846b04e6 0x45c6ed90630a42)) (q (w 0x7be2fb802f11d2 0x41844ae846b1f65 0xb5c1e885191592 0x11ac3f18466841b) (w 0x83447484a90a42 0x7401e85f7011e 0x22fc47688f511a6 0x3ff46078ac8841b)))))) (q (w 0x22fc47a8d8d07a2 0x740f7820c8423 0x23b401e88f5011e 0x5fc1b58eb483df) (w 0xe9c1df8503062a 0x25c6ed87c308ce 0x5fe00c88e9033e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(12,1761313),(14,9150625515232988446751),(18,932345738648887327),(20,851249057170858091),(21,23878203610465966420541455),(22,6752269527285920596103),(23,8523413695980551921847),(26,1121499123834839191),(27,72543814286609952011067406),(28,309521583996816496009446613025),(30,1117021915707818015),(38,116562125734033),(40,936862535705043083),(42,8634116677870652891271),(43,9298217461878128738460),(44,14161666199),(46,121504424468540),(47,309519165923789312967666040849),(48,8523359635189951356974),(49,1035928528602734689),(51,252569087823042508302728814614),(53,353),(54,240186966941230172021448769553),(57,65289926773522866186215450),(64,3210107309380807507974),(65,8523409193480704614602),(66,3189175358897972970579266908749580106322935839),(67,138550948626493),(68,127007485272150),(69,32039854976035745423245318),(70,123151476981792),(71,1117019715812147231),(72,1135043461647253693),(73,72845455256526777952116872),(75,15503646766),(76,127008023109785),(87,63140865398117378243453527212329074712),(91,4612122915425703313430),(92,38884604643221791435355675125716590737),(93,56831271424416541985685215802594418706),(97,963884131992879242),(99,986407080079646867),(101,14942002325038624227334),(116,15089792469102649106447),(121,1135043460170219580),(122,70729023424457031457062934),(125,34348054017427171135392282694402146976729989259318),(126,972895730905170071),(130,409845160357314579),(131,1062978719843836079),(132,1135043458022735964),(134,12618009843415447429145),(135,871585958248666644077842006032),(138,623984650916158647625929859212),(139,413),(140,463918595677175822),(141,58830784421895),(142,326708295050078089514040086135690289143840),(143,69520835506133846121111594),(144,14563926169),(145,132503030603822),(146,8301967166263631487121),(147,968374537145335943),(148,58830448975883),(149,8117526745474764251275),(150,309514329482560009117576200223),(152,12765556774406822780959),(155,1841989291971141638),(156,1841989291702673418),(160,120410416210079),(161,3947868974391583105053),(162,940939013525403961419945697309),(177,129208119910446),(178,38385900738543649946240151957885485084),(179,76170849999853829642182688),(181,127005875363990),(182,9150666050926625734753),(183,1360118426701742121),(185,132503030833198),(191,2576034192347836517270648145510970800013058079),(195,50583642497050),(196,5973401625),(197,527426233476203905599208038538),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(201,12987070831176561827872),(202,10738720791),(208,86871888822305),(209,86871888756769),(210,76171477202666982470254679),(211,86871620321313),(212,111230030490288337657135151),(213,1035927981262946350),(214,1085496714558021798),(215,123155772473377),(216,1008893188151312417),(217,74962256293718160636829742),(223,70730241085246424063664266),(225,102815948431406),(229,132505043869767),(230,62476251402708054973642869016728633416),(231,826971452515142071626267508750),(232,222104838832168),(233,8892172917275247042606),(234,1058472368484507787),(239,355810211233259546),(240,13208413748962376736809),(245,727942899128487870845396770822),(247,74962293187205208543068191),(249,96768768680071),(253,71032730817071915745009831),(257,8523413684433464967302),(258,13355924651156800397354),(259,579425458483194356601214550150),(260,12550774830),(264,5030609578316153561344486421979195),(268,981886979522879519),(269,102816753746087),(270,195168951697480),(271,9150666051479267893455),(273,69521278336098899612852249),(274,940939006552516678362864033821),(275,129205167038621),(276,871584749913088770774127009824),(277,102265185861665),(290,9150643529629887086744),(291,9150666051479267237934),(297,15772114990),(301,1080993117883457675),(305,60149737269758787654810196241998233606),(306,86442144147048117584379915),(308,98967925956654),(309,1121499123834781831),(310,554663031952622188590629380118),(312,1058472921126363343),(314,14020538927446150824057),(315,123147517157401),(316,4612095893826194300954),(318,13893156939),(319,8892389092256384262289),(321,309514329630169990502728065046),(325,86441553765684210439544854),(326,1360113478899417126),(327,1360113478899417102),(328,1360113478899384334),(329,1360112928808026126),(331,76171182131347187582714022),(332,8634058125027579388070),(333,13651581526868002545714),(338,4169428061659701960721),(340,4132304886632550826000),(341,8264938578374802260001),(342,132503701938349),(343,23576673127319215200657418),(345,5111763977948954719380881364197521),(346,30831187478399294049468448),(348,72543223806133317556904076),(349,8264934065427111280673),(350,1117019163707097185),(356,37480648475195075696345126),(362,409860003831472142),(363,127008090284239),(375,119857236893723),(376,69521278372140895468978206),(377,8117414171978700685469),(378,123323420671536547729367072),(379,343),(380,7969808679346279465096),(383,343040020365247314518040126342742432784417),(385,1121523315238363340),(388,1396146674501828646),(389,1040445326933696657),(390,1396146674501730326),(391,1396146124410372118),(392,8671005645374336917638),(393,103371644061222675201843222),(395,31133418919791602167971871),(396,1058466323318300818),(399,5030631863352923613366808732680338),(406,856683827031219585549185794063),(407,4464512927989814886425),(408,916185044347716560333442605083),(409,13356478657140603314218),(417,9298276029016866521177),(418,569517102945257196904988704902),(419,409845160357371918),(420,940943845724080279005808124002),(425,916185040805901156987932467227),(426,1414163272303001642),(427,1414163272303001626),(428,114860719424504831897460795),(429,1414162721943142426),(430,14020088512495348850715),(431,8302025743848468324497),(435,8892389116448727556303),(442,37783396411920545747304477),(444,72844680538322124993282214),(448,1058470170803527726),(449,76167934882819243250024472),(450,30829305680793252013359110),(451,1121524412870746278),(452,58830784872486),(453,1135043461647253564),(454,8043618133502381711411),(455,14429708423),(456,409860003831472150),(457,8523219964218478682138),(458,123623216840921568749264910),(459,279803768576604364068803043350),(461,1062213909902309029321388539918),(469,75263602079690012673384598),(470,120410885734475),(474,9150666050929377599622),(476,1896135304252424214),(480,1121523315909517519),(482,74962256293718160636829871),(487,103371422700298189270614038),(489,579425459663930110100767072390),(496,11437373171306787553311),(498,3925396716716898515508176392370346170102579231),(499,121510599196879),(500,2069045967446364228015954449350666),(501,4665494005708967046321137626234912),(502,72544035606949261717733408),(503,35364179619045444489150503),(504,53198934889711963091337350),(505,1040455773166624969),(506,123709286916303),(507,96768433111086),(508,32156849903344832578180894799140561689500274917407),(510,5111763978251555257802395288043544),(514,12765556771658379026443),(516,68457533935395044913728162958195900422),(517,32039633637626512138633226),(518,508960090112991264),(521,1121525514999652527),(523,1080959577744859150),(524,579421831557904806560567574559),(529,68009751608732953795108895),(530,1058472921126330575),(535,544999334170386520),(537,7707625170971742298597752312651808),(538,1058449279075934342),(540,74961001415156162498355282),(542,5111763977948954719381432126767249),(543,111611974221965),(545,571990866812955974236476014623),(546,16624648679265192862998538),(547,12766083761535063875610),(548,1135018167241547869),(549,131951059410991),(550,127008090218582),(555,1504246261309063238),(556,454664764074847113837390175494599036100635),(557,1058472920455176375),(558,1504245711217672206),(568,1040445321497026649),(569,1837530776011939919),(576,129205167112331),(578,1116976278861160472),(580,126458200178759),(596,1117015858729320480),(598,255044967901613269402349912070),(601,481935193277063238),(603,856757880895007686586643243027),(611,65894464019793466826588307),(621,53882311598165),(622,14905446625006609326090),(623,8855446083207043825808),(625,563016480385097788),(626,47834259308566),(631,131953543487632),(633,5111771402567208072658962749751389),(636,117661637206151),(639,1540279456911474758),(640,1540279456911474710),(641,1540279456911376406),(642,1540278906820018198),(647,2039904),(649,7505377983709173423876106913333298),(661,103371201321290584211791894),(662,544983939262373913),(666,837770146072289326),(667,36271058496239748084465688),(668,258938448241298791826545500775206501218662569782427654),(673,10551947481160811274251),(675,623989487689330235919275655198),(678,1085494518957334663),(679,126451018448938),(680,127008760848519),(682,75263048690874751508447377),(683,9150634522432981614804),(684,1008925627905581208),(689,13651032017341363142683),(690,1558296054712647754),(693,1558295504352788506),(699,120410617757789),(707,927794855726546961),(711,1837521980522823709),(713,37782510941182860168790047),(715,623984046342550349375679430734),(718,2454386986278150071790719528525839),(719,123709756661965),(722,139103053766856),(723,15033565217),(724,139103993290957),(730,139103053611165),(733,8634062633025789911178),(735,7140032177226189398194071995605024),(736,67797402372312750923445173886997069834),(737,32989308706842),(738,1540350933690155030),(740,12765628834200420605963),(741,12322888959833724805134),(742,123623216985036756824997898),(745,117269752542751101043810383),(748,1747449987975569480),(750,1585320401323098144),(751,1585320401323032608),(752,1585320401054597152),(757,8302021240248908120221),(765,71031291813405979613388946),(771,1504317188130594886),(777,8080642291466648273043),(783,113652235457531251960594505),(785,57494912166266088324436131545224568858),(786,55616380669045303061651592),(788,36271648864101102147436584),(789,891425031574052344718489616454),(792,8892371075658583056529),(798,9298240006267967332491),(800,1058470171944280203),(805,8154447287109207810198),(806,130305953980587),(823,61147003124512628533347499552801423432),(824,109412398870107956376723535),(825,12322933991431280402446),(826,1085496717980852429),(827,1058470169796796589),(829,118211393020039),(831,1080994218401956027),(833,72846414752957380297089193),(841,1085496716839960746),(842,8634062632473886818475),(843,83571004678233),(844,563012083009773610),(845,10994750418568285085706),(846,563016480049291293),(851,12765592805402864934938),(854,13651113082135461191735),(864,856757873737670986537629917215),(877,131957033476273),(879,123709756686493),(883,4612231004014105813047),(884,968376186748395655),(887,247715023680618510),(889,66196326467762455615684746),(892,8670902060383414247575),(895,1974396),(896,424),(904,213856219643910),(905,1035945575932575878),(907,218254266155014),(908,213308745809960),(909,222652312666118),(910,224851335921670),(911,224853617901608),(912,37783396411922746716946464),(913,3449143),(914,3481969),(915,3514655),(916,3547451),(918,1049465722005741770),(921,3350807),(922,1013424829015400495),(923,27202970889757340920266758),(925,3350811),(926,3579078221850168524829),(927,3383583),(928,27808651527870649867649046),(929,1040449724912812182),(930,13893214406),(932,11437526291494759424041),(934,2103172047373022330904),(935,218256548134952),(936,216059672625224),(937,76170591596771825752129568),(938,7785300018),(939,6288294709540321106910483858055195),(942,3350823),(943,3186987),(944,1040450275608092807),(946,3350827),(948,129204361674891),(949,463901001343385614),(951,3547439),(953,17531416866987303042629638),(954,168780672630856),(955,127008023109782),(956,139100435972153),(957,1139544860908814445),(959,3547447),(960,1053944579668435079),(963,1751932692720738310),(964,3416379),(965,13577366650333239771184),(966,13872496542762679066649),(967,136355885244595),(968,503669413082284387587133374349276860506156),(969,3099395317538511470598),(970,3187015),(972,614090803521196144193590124641),(974,224306009833544),(975,10551929453568162258970),(976,179771359182854),(978,1540281106246066246),(981,3383631),(983,116010826260627),(984,3481935),(985,3514703),(986,12322785372643845726225),(987,3187027),(989,2454411749009051610380375347691542),(990,37782879731931553494065183),(991,29319845736440270485192726),(992,1558295504688332826),(993,3514711),(994,4612167936026800939039),(995,15827770336038032629782),(997,13356005721448725102666),(999,13208949747138566045766),(1000,72845861093901949281116299),(1001,3514715),(1003,222108463186019),(1007,102816082485387),(1008,932345737978658951),(1009,8523328116583991533599),(1010,396364600662482975),(1012,1058470171474722986),(1013,1824024375511933004),(1016,1117019166458962054),(1017,3449191),(1018,3481959),(1023,1117021358502240355),(1024,3416427),(1025,16912425077),(1026,3481963),(1028,990912322329862199),(1032,114363101438023),(1035,1135030266030686301),(1036,12685009069),(1037,58830449360938),(1038,72543592885088743304986653),(1039,138548934877277),(1040,3416435),(1041,3449203),(1042,129207314858123),(1043,1085496716705276043),(1044,1000367381845491118793814278184),(1045,27506272499040244306853919),(1048,36574286124867380379582496),(1049,981902930159788167),(1051,70730646913613844503167147),(1052,11585118278274758623261),(1054,68727597662268),(1055,68727262249052),(1056,508960090381549647),(1057,13960339527),(1058,563013732679901244),(1059,420),(1060,126455515504777),(1061,463920795304517711),(1063,8264825971336050040848),(1064,436899194788372509),(1065,13893034119),(1066,127007485247511),(1067,50033618034741),(1069,1080987069696835665),(1071,1121498574078992553),(1072,479159448337096243073358752232683485192224),(1074,57495885442114227014381814801655545862),(1075,8486511197880870289497),(1077,13651072556336153288754),(1078,76170222544830296958304288),(1083,1117015867252736089),(1087,12618036867212570648598),(1088,57181517660198),(1091,1666400589724794930),(1093,12986944724889504055321),(1095,563016480452206679),(1096,4169428079254035374094),(1097,8195009662498192237714924686901287),(1098,129206173802669),(1099,128658296061990),(1100,108203325476540737525571663),(1102,1121499123901980838),(1103,9298240006267967348906),(1121,15100797081),(1148,916146359718113035518801985586),(1160,623994323983093688972834766890),(1161,9298212975317508284491),(1162,767587811867935584191443828791),(1184,8043748781876269105287),(1185,12322934001327489499206),(1186,14832836817),(1187,130306356666570),(1188,118761685925959),(1189,111227595520068409375907920),(1190,11142342353119804121105),(1191,9150621011627119288416),(1192,9150621011629736509529),(1193,871584749913088801011032358944),(1195,563013732679770189),(1198,119311441690777),(1199,13577312604388730871887),(1202,13872496542763753201752),(1203,360331405596942367),(1204,1396207697397170198),(1207,36573880323514957748928556),(1208,66528238829624),(1210,8486488680436113793171),(1211,846783329437295936797848035379),(1212,136901614207129),(1213,13872496542763753201720),(1214,103372308143979641864503318),(1215,486447589735653418),(1216,1080992560946405475),(1217,9150666051479267770566),(1219,119311240388806),(1220,846820506821127387566534443087),(1221,131955220553809),(1222,116562259992721),(1223,3547423),(1224,1058466322378367123),(1225,11142297321521979711530),(1226,27506272508047993652527118),(1228,87971601784967),(1230,12618523262569463603279),(1231,12618581872586470645785),(1232,1040450275608043655),(1233,1121516168412782793),(1234,53332488683552),(1235,1040440377856114857),(1237,1035943925054292115),(1238,1044962121572802695),(1240,123708951281809),(1241,14429905055),(1242,14020088512500382261301),(1243,13577348635934796931113),(1245,55315034689386229911437448),(1246,88521223381088),(1247,121504357154906),(1248,123709622509772),(1249,118757322833991),(1250,132506184548448),(1251,1843312),(1253,59380809392170),(1254,139100771729565),(1256,100616656593031),(1257,12987070831177367224352),(1258,3514721),(1259,37781108826483329887191071),(1260,1139513522344140947),(1262,37782326473739374294351901),(1263,972895731106128019),(1264,4612231004015582208029),(1265,3099395317540793450536),(1267,563003285842837578),(1268,120960977658003),(1269,120960977592525),(1270,139102919450829),(1271,3481903),(1272,68727597629496),(1273,14765604954),(1275,15705358435),(1276,8486326530506415587462),(1277,1630361895557537869),(1278,3449175),(1279,563003285842886688),(1280,100065759387671),(1281,842273747646120104),(1282,463901001410535438),(1283,571994192503022884788084400151),(1284,12987588814957059964960),(1285,8634112167667311427626),(1286,9150593984536427307062),(1287,30790016974870),(1288,3416445),(1289,4427475311459307946008),(1290,213310893555784),(1292,544983387359035417),(1293,481935743771099215),(1294,53332488618016),(1295,1053945129088696458),(1296,842269349062525062),(1299,13651644583316341571634),(1300,34155733468823776454246414),(1302,128658296438834),(1303,13208332673172088709158),(1304,113643491678320666228826199),(1305,842273747042107549),(1306,15100797073),(1307,968389382498607239),(1308,17594266632214),(1309,10551893412126692425745),(1311,15100354663),(1312,14630445139),(1314,13208413754460270542886),(1315,1053929181136314398),(1316,1053968771675086944),(1317,7785431122),(1318,17594266599438),(1320,118211795427475),(1321,134702658117778),(1322,409871001766641678),(1323,563012083009585200),(1324,842274297670213779),(1325,76171182131349388753494155),(1326,1080987070167130256),(1327,58830784905258),(1328,127007553347719),(1329,1053958323832209555),(1330,14698496083),(1331,1053962173465280650),(1333,87421711753366),(1334,118208171581593),(1335,26391433527334),(1336,1053962723422486666),(1338,986406529787338887),(1339,8486484158686758821927),(1340,12987052816778924843040),(1341,968361341193633926),(1342,436899196801646618),(1343,8080110801832988901398),(1344,12550873269),(1345,842273747041861766),(1346,1918659564040838266886),(1347,32340684347767820887670790),(1348,1302551),(1349,11142315338119445266446),(1350,108208159072964589778690118),(1351,544997684231733304),(1352,100615985488010),(1353,114363102060679),(1354,1666400589724663858),(1355,1630361895893024810),(1356,2072696),(1357,1396148323836420118),(1358,132505379938511),(1359,5755947167477362286647),(1360,14020088509751603503133),(1361,129207314800838),(1362,118761349890134),(1363,563013732679901276),(1364,563003285104230429),(1365,65288746528713412862705809),(1366,120410953302163),(1367,11745444009),(1368,1058466322848080019),(1369,563003285641101341),(1371,508960090113040416),(1372,132505044328583),(1373,87421443301514),(1374,481918149437308975),(1375,129207314825423),(1376,563012083009683516),(1377,1135026959375073312),(1378,123709756268691),(1379,8523413693780991590574),(1380,136351656902713),(1381,11208482951),(1382,968386083359498375),(1383,1058466322915647686),(1385,8486470663288824971398),(1386,12987052816778589241376),(1387,128655343083563),(1389,972895730905194646),(1391,13577366650333239574576),(1392,8486344547653704138899),(1394,14429708426),(1395,1121530463204606041),(1397,1080977166776893528),(1398,10671513686),(1399,50583642456090),(1400,14698561741),(1401,1035930730847658123),(1402,544988887400505424),(1403,8855274878243026100282),(1405,50033685356566),(1406,1040449725651345608),(1407,100617461899411),(1408,68727597793372),(1409,1843320),(1410,15100518517),(1412,123709622419609),(1413,463919145969901590),(1414,4612167953621134729247),(1415,8634112177562647789606),(1416,29319698112917294823981070),(1417,1414163272303001611),(1421,29319698144468883111936022),(1424,12282224775),(1425,10671595665),(1426,62129386946608),(1427,1040449725517127830),(1429,2535553767730561038655995003420678),(1430,129205167079470),(1431,527426234951974958342899630214),(1432,32039412254177976394006534),(1433,129207784661197),(1434,1139539913509298381),(1435,87421443293329),(1436,13577312604388663763017),(1437,118208171548817),(1440,12987052816778052313120),(1441,1035925232752582790),(1442,936862529195171882),(1443,409868250168680467),(1444,4612194978516896579613),(1445,32989308665882),(1446,32438948806682),(1448,4612194984015663063088),(1450,113813010128967),(1451,120410483581133),(1452,32439284351002),(1454,69520097645399546329940136),(1455,945838393240854617),(1456,86441553801710807428620317),(1458,9150593986729276547159),(1463,1040455772629491847),(1464,826978101976098343806891646990),(1466,12765561280205473407007),(1468,100949475365906288218857546),(1469,11437373169657520209951),(1470,73752592536779443454320793),(1471,8707921672962785788108),(1472,563016480384835613),(1473,4464621029226963460152),(1474,10551893420373029634070),(1477,8634112156669644849190),(1478,26297235985448724523532298),(1479,3911169165215450349574),(1481,127000640020519),(1482,14765744211),(1484,355810211233259542),(1485,13355966599),(1487,126035128903319905672847442),(1488,534855082268526168386226962446),(1489,114860719424487787185266717),(1491,9298240006267967611082),(1492,9298240006267967471818),(1493,100953275899579284265820174),(1494,1842002487586930694),(1495,1657454962584387664),(1496,225331384385924658206408327174),(1498,4612212999513684181024),(1499,100616052662407),(1500,63777782030386),(1501,132501755527201),(1502,7464550728467797728603775821422622),(1503,30830486416546749686562822),(1504,76171182131347190535807180),(1505,100615985537177),(1506,106390084357094681826557981),(1508,827042477460455760500823244872),(1509,931039717331005828323848421448),(1510,972895731106177048),(1511,62481180285764706409408955042008801321),(1512,14020088512500718198876),(1515,203424886317172),(1516,102266795687962),(1517,1121523315976626377),(1518,563003285842821152),(1519,972895730301067417),(1520,9298276037814302228636),(1522,123624987840968476690931730),(1523,1040451924875534483),(1524,114905475416096),(1525,103371201177208931308200006),(1526,827043686533867342118183862342),(1529,118207567044679),(1530,1630361895557636173),(1531,111230030490288337657126959),(1532,129207382007947),(1533,66196436765371994835517454),(1535,1396146123604934675),(1536,15089792453708613804038),(1539,1085494515534741673),(1540,102816552403090),(1542,129205234262155),(1543,118207768879242),(1544,129207717552333),(1546,8634040113378721489070),(1547,13577366650333038387277),(1550,103367622153040725921095702),(1551,14765744203),(1552,8634062632476034089098),(1553,139100906021032),(1554,121510733349021),(1555,6774587278111916776881606179225670),(1557,97318524297328),(1558,1040433780786192519),(1559,120960977551443),(1560,1540278906014392339),(1561,136903762043084),(1562,1121523315976511686),(1563,1040450275608289415),(1564,12987070831177098764368),(1565,8560329705974532849870),(1566,136903761952921),(1567,9335110971468507898056),(1568,87421443268753),(1569,10551929453568162258958),(1570,17531343052985563827470346),(1571,716158662683549841),(1573,842273746773524627),(1576,65288746528717261354746001),(1577,1040432681274490926),(1578,13356357008817132494890),(1579,130306826453197),(1584,1044962122311327951),(1585,11437373169657520111647),(1586,13651113089833116254247),(1588,118211460325511),(1589,127008023118031),(1590,9298240006267967594703),(1592,120410080870557),(1594,12322934001327489499150),(1595,129206576603275),(1597,76473708738656327737770163),(1598,129207382008015),(1599,7261360160768925175141195976376392),(1601,1612345298024603689),(1602,12987016787981905813536),(1603,1085496717980688557),(1604,13960339531),(1605,121510599155912),(1606,129206509478033),(1607,1058460275534569670),(1608,12322888955435275247623),(1609,941321048107474976),(1610,13892198471),(1611,127007486197895),(1612,120960977641619),(1614,1040455772629557383),(1615,119859249930267),(1618,500916249596007452945182734355896176640080),(1619,1080990919330308294),(1620,8486470650642897944723),(1621,1121523315976560841),(1622,14020088509751536082989),(1624,1540281106246066198),(1625,279803768576604378913216659487),(1626,13577920662914648899632),(1627,563016481123344475),(1628,1053962173465280683),(1632,100616052662425),(1633,118210050777247),(1634,20106541055307373028807192243696033815),(1636,1040455773166428295),(1637,972895730905047175),(1638,2914833287466285522969),(1639,12618117929806504124441),(1641,74960116147105199498666038),(1644,14020088505352482938909),(1645,118211392749703),(1646,118211392823431),(1647,129205167079563),(1648,1116992771535577142),(1649,1842004685268148230),(1651,1824007878944710662),(1652,123709890822301),(1653,824254950284402785),(1654,12550840490),(1655,129204361732241),(1656,11437445227251558113302),(1657,129205234262191),(1659,1693422187489067096),(1660,968374537145409671),(1661,10671562899),(1662,12618117932005862875158),(1663,1035927981598785670),(1665,32039412254177976394047494),(1666,109413152407687),(1667,1053944579131490442),(1668,132502896558225),(1669,6288116497256650051988519800659990),(1670,15100797085),(1671,106390785351392678063595552),(1672,71032730812578761746538634),(1673,102816552444043),(1674,6936682920978861400204),(1677,8634062628076712738963),(1679,1040449725651321031),(1680,1040448076048335047),(1681,1053944578527281198),(1682,6774587279018832520536411041497158),(1683,1116992773346967574),(1687,1121523865061097589),(1688,986402131471908998),(1692,13208413754460539248678),(1693,14429708435),(1695,8855491084563197567006),(1696,98416425255046),(1697,14698537162),(1698,1121496924475826326),(1701,9298240005718076661856),(1702,119857237205085),(1703,8855419053355559501905),(1705,7933036814229268979851),(1707,1396148323836420134),(1708,109412398870107956041179215),(1710,1135039063399309484),(1712,86867525984283),(1713,69823804979453883109982342),(1714,203423811911730),(1715,69520097640890996886749318),(1716,1053968768856653883),(1717,981902930159517831),(1719,299598718729367594470465421318),(1721,103366957998188231465033759),(1725,9298240006267967332522),(1726,1666430276807368786),(1727,1040451924875952278),(1729,14161272979),(1730,139102919409821),(1731,13208922725544895512623),(1732,120410886193298),(1733,1657439569421631536),(1734,14698537099),(1735,963870386017198219),(1736,13892198475),(1737,481917599413035034),(1740,11585118260682304167978),(1741,851282596503937190),(1744,108203325476540737525309487),(1745,12322906976431257542726),(1746,13577312602188029493265),(1748,12617969311018801094687),(1749,123155906691105),(1751,623994324019996184319509495980),(1753,846820507706706249576388157522),(1755,113260301246479),(1756,23575750664013640577925126),(1757,164378196393990),(1758,17531121683048928624328710),(1759,6936818044912748806290),(1760,11812552750),(1761,117661972979861),(1762,1974368),(1763,132499272048727),(1764,10671562887),(1765,123155906789409),(1767,100616522227758),(1770,139100771688618),(1771,68007981018575742270840969),(1772,8523413693231168536710),(1773,428),(1774,127008760971335),(1777,1080977166776803345),(1779,123705729687702),(1781,8855364983771751915550),(1783,2039932),(1785,12282224726),(1786,65289410557456870878118033),(1787,14698561611),(1790,103366643671187),(1791,118208171425926),(1793,8043600154838469697559),(1795,123323420671523352985853984),(1796,6936818044912748806295),(1797,1053968768856514614),(1799,2072672),(1801,986399381686542483),(1804,127005405601927),(1805,123709286916241),(1808,1085496717980590253),(1809,129758144512139),(1812,13577348635934797389872),(1813,12987016787981905887309),(1816,8486322008206566809616),(1817,11585037196439035723823),(1819,13355929156955920621615),(1820,9298140884736309698590),(1821,1121523315976298665),(1822,129207314809039),(1823,123708951314577),(1824,11585118260681968443421),(1825,1117015863091470423),(1828,76170444040882567685316756),(1831,7895918098815776399390),(1833,8892344068353730928655),(1835,1053962173465305226),(1836,968375087236817043),(1839,1135030265493815389),(1840,8855364996965891448886),(1842,75263159357832243644145800),(1843,8486430115495793778730),(1844,87421443252359),(1845,14697603155),(1846,1612347497450889254),(1847,15772377295),(1848,9298086833846011830353),(1851,70730646931632093517660294),(1853,12282224787),(1854,139102919475357),(1855,103916131229846),(1856,13356577678601401155626),(1857,1302561),(1858,409860005375066123),(1860,8523238036351483216022),(1862,123155772538913),(1864,8633859946850014077069),(1866,9298276032309361516649),(1867,1040451924674601105),(1868,1040433780853498025),(1869,8707921672960638042284),(1870,12282224778),(1871,100615985381510),(1872,139100771754162),(1873,828762948898177171),(1874,968375087236694151),(1876,9298240006267967209642),(1879,1058472370632253579),(1881,8486430115490425069607),(1883,8265123242997524987979),(1884,1040455773166362759),(1885,118761685925911),(1887,12618009845614806229017),(1888,69519064483545852848431127),(1890,11437445228900892729391),(1891,129207314800841),(1893,3473467),(1894,9298276029017134923869),(1895,6899911046515666370695),(1899,1121523313157791913),(1901,102816485187731),(1903,118761685672083),(1906,1824026575072108616),(1907,1135036313881764015),(1908,9298240006267967193133),(1909,1837537373954220104),(1910,8855473083357954695207),(1911,1121523313090437255),(1913,1085494518957334697),(1914,106390084321065885076029457),(1916,15089702393262884872232),(1918,9150666051479267565734),(1919,1842038771873669164),(1920,123617277286611945135743031),(1921,7932924208295196278922),(1922,203423812059234),(1923,837770698042949779),(1924,1751930493697449994),(1927,15053002578592818323462),(1928,299610809242095478857383075846),(1929,100617126535303),(1932,842273747645841542),(1933,4612194984015730008106),(1935,1823983689688825871),(1937,3383355),(1949,65289705903524282327285908),(1952,103916399558813),(1954,1135009922515615900),(1955,11812519982),(1956,3288653839),(1959,432),(1960,1058458625931436205),(1962,83569393999959),(1963,7140032177226632345236223594078240),(1964,116010692018355),(1965,102816082665617),(1969,12987016787981905428497),(1970,100617059377297),(1971,9298140911124588765262),(1972,12987016787981636984849),(1974,113259361722383),(1976,7933045805483658739859),(1979,8043744286519219970071),(1980,12987016787981637378080),(1982,1062978718434410635),(1983,9335043388333549133969),(1986,7261716727097430492021553135042639),(1991,1044962121572728967),(1996,940910601039015841510602686524),(1997,75263491412736369298186390),(1999,13651032017342168522807),(2000,13651612981694099316791),(2002,94909975052706117683920943),(2004,9298212975316300472413),(2005,7464550728467797728579036809797680),(2007,1824007880823758854),(2015,12986944727088460570656),(2016,98967926169768),(2017,13208350699117684908079),(2028,74962256293718162583183510),(2030,8671010147324763955334),(2031,9298240005716868702286),(2032,139098825392161),(2033,8117553796213345214663),(2034,129206509420683),(2035,1058470170803527819),(2037,14905478146905801613352),(2042,28110587807869520008265734),(2044,1058459725509836934),(2045,8634085150470546735193),(2046,8523382168583599734931),(2049,7305658334849832984711),(2050,87421711728785),(2053,986407080079843475),(2054,100949475365906288218857486),(2060,70730646931628243549544618),(2061,8265069170115585171488),(2062,12322906976431257542670),(2064,3800385095994014294027),(2066,481917599077490714),(2067,1058466323519627465),(2070,1053968769124950074),(2072,132506587684998),(2074,1504313881341321230),(2076,91277847448039477437923375),(2078,1837521980254511180),(2084,416),(2085,12322780866295170981919),(2086,1058466323519627468),(2088,842273747780182166),(2089,123155906756641),(2090,15772278874),(2092,708172734500929640585205383199),(2094,9298167939323516395550),(2095,927828387811295254),(2096,53332220182560),(2097,544988887064903712),(2100,123151208546336),(2101,986405429805555859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517773 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc15987bd1175 0x5fc45f8705059a 0x125c5308009016a 0x414c6e58dab0a42) (w 0x7bc0cf801911d2 0x23c00e8d8d02fa 0xf447888f511a6 0x52c0c741ef91da)) (q (w 0x13fc06e808100de 0x11f423383a70a06 0x1484254846b08fe 0x376c3e188f511da) (w 0x130c7f14081812e 0x12444c68983184a 0x414c6e580b502fe 0x36340be80c30102))) (q (q (w 0x3d3c4c785f7043e 0x23d42908f6910b2 0x23c447981170fba 0x76c30a408191da) (w 0x20445f87e307c2 0x23a47a785210efe 0x23d447681ef043e 0x23c2fb801d11a6)) (q (w 0x36c0c8401d807a 0x29340748a388103 0x36c06a871c81d3 0x1c3400e417f81d2) (w 0x836383801c83df 0x8e432e8c1f0c91 0x23d447888f704ea 0x412441d880111a6)))) (q (q (q (w 0xf1447988bb022e 0x23c00e820d03de 0xa9a120c03d0bee 0x1664347842d0f6a) (w 0x1d3c3ec84730ee2 0x2a92139c32b1dfe 0x27c45bd80c90a32 0x134c25582731536)) (q (w 0x390454a836f06e6 0xe2c3e2865d17a2 0x1574166870711ee 0x234c00e85d1011e) (w 0x22fc47388f111ea 0x1ecc08b883b1026 0x211c41187231bb6 0x90401e8f4f0e52))) (q (q (w 0x3d200ec1ef11e6 0x2410888e901be 0x23dc3de88bb16de 0x36342fb82cd041a) (w 0x23c4469808f003a 0x7612088bf007a 0x18a047c4ab0661 0x10b468141ef8dd2)) (q (w 0x340c3813101ae 0x204c2948ca48263 0x2d04294866e841b 0x84623b8ab7190a) (w 0xec1fd8b471b71 0x113c1408a6708d2 0x9ce14c88ba8483 0xa6608b883b0865))))) (q (q (q (q (w 0x191a153c0f10a69 0x3baa11ac2350cca 0x197c34543159672 0x11143a6433193f6) (w 0x1241a882611472 0x1fcc64186451396 0x327a1ccc2e9108e 0x334065439d8aea)) (q (w 0xd441308a3903a2 0x19144e583990092 0xba442387f31906 0x1a2c21b8f108093) (w 0x11ac2548a1d20c2 0x180c1d3801708ce 0x23d447986190f9e 0x1fcc08b881311de))) (q (q (w 0x32e47388ed108e 0x2d32066ce6f193d 0x8bc4758c9f0d4e 0x194432983fb0836) (w 0xba66ed87d311a6 0x3345228f49031d 0x1a2c2358467074e 0x32c174865b1c52)) (q (w 0x17d4476821111ce 0x23bc47a88f30c32 0x1c9c08b88130fba 0x1bfc42387f31bb6) (w 0x23dc383863f003a 0x39f4047839c8197 0x327c09d888d0b5a 0x2004423882311a6)))) (q (q (q (w 0x7bc45f408fa092 0x12245a08cc51176 0x1f740be88e71b6e 0x14bc7b440cd822e) (w 0x8f438885d91b72 0x153c5a38b750472 0x376c3e981170fba 0x234c066844f04fa)) (q (w 0x412440088f10662 0x5c1d381171026 0x23bc30c89f70c06 0x22fa00bc8470fe6) (w 0x22ec0f78529010a 0x122455b8c851682 0x234c0be88e71b6e 0x33613e854e810b))) (q (q (w 0x363406682391a45 0x234c00b88eb010a 0x412440083310fba 0x1f3c1d381171026) (w 0x23cc30c860303b6 0x28e442387f311de 0x27dc478808f031e 0x383c6ed872711ee)) (q (w 0x23d447b86ff0196 0x1742b94017803a 0x292c35584ab069e 0x17642388230d66) (w 0x1bb42bd834f0535 0x22fa042c6b31602 0x1c740bf800b057a 0x196c17488e705ea)))))) (q (q (q (q (q (w 0x52c0a3805d010a 0x5c47a88d30bea 0x208c08b883b0fba 0x381a02ec01d108e) (w 0x39bc5af88e71802 0x1acc52584ab013e 0x3406481170fba 0x18141d38bde8197)) (q (w 0x74477f820f117e 0x23a47728eeb10e6 0x1464290852f0a66 0xdcc4b786d50da6) (w 0x1bb44da85910b1a 0x20b435988d31602 0x211c3f981171076 0x1c4168871c819b))) (q (q (w 0x8bc4738b4d05ea 0x33432d865305d2 0x28e40c7800d0196 0x17d414c88eb00ba) (w 0x5c35988ef11a6 0x1c9c08b87dd11ea 0x1a1c31f801d1bb6 0x77c473405d9b8a)) (q (w 0x2c66588bb0f0e 0x3bfc45f80630f32 0x23a43348a150f3a 0x33460b85290a5e) (w 0x186440988d31462 0x146408b882d12f6 0x7447788f3085e 0x32e47a80170d66)))) (q (q (q (w 0xb1c4de8bcf0e99 0xcbc54a8873059a 0x15cc33386690956 0x4ec13a888d010a) (w 0x204c35988d3193e 0x208c08b883b105a 0x2164768519108e 0x216451d81311549)) (q (w 0x2d40608dd70996 0x22344de812f0266 0x20ec46988eb1746 0x3d3c39487d3022e) (w 0x376c393818f11da 0x22098ca390192 0x9c70d81d9017a 0x4cc2f68cef0062))) (q (q (w 0x216432081c7025e 0x239c6db8a3b1176 0x38f2018c18f02fa 0x9d40188bc1090e) (w 0x32408988730262 0x32c47680851472 0x10bc4bd8519064a 0x17d431f805d11e6)) (q (w 0x5c35986e311de 0x45c41d882d11ea 0xc600e8ddb0e4e 0x52c1a78ff51079) (w 0x1b4c2c6896e80bb 0x28e40648b5f0bba 0x18c331800b00ba 0x20b43ee88ef019a))))) (q (q (q (q (w 0x45c41d86b3195a 0x371425588d3058e 0x20b430f88f11ad2 0x292c47788470fe6) (w 0x1acc0188a2d13ee 0x234c47a8017022e 0x1974024405d803a 0x174479838b12f6)) (q (w 0x200401889f711e2 0x234c08b9049105a 0x1acc371801d11de 0x321200bc8f5002e) (w 0x12623b803188b2 0x22ea02ec10300c5 0x15ec63e40858f02 0x3c4c45d40bd94f2))) (q (q (w 0x27fc28c80728197 0x11c04540cd8b02 0x3742e5845d0856 0x257456d83a48117) (w 0x376c3e9832c825f 0x2872098c8e705aa 0x4ee08b8ab7041a 0x12dc43f80dd10c9)) (q (w 0x1ecc393884b075e 0x7be6ed87d30f86 0x12ac2f586070add 0x168c28185050a32) (w 0x15bc28c899c841b 0x46423583fb0bd6 0xebc10681830b96 0x1ecc00c88e9033e)))) (q (q (q (w 0x8362d18ddb0f86 0xa6e00c81ef11d1 0x23b4163c8530579 0xb5606f83b885a3) (w 0xa6c47382d1117e 0x7447788eb108e 0x23a447a88ed0a42 0x8b214dc0170032)) (q (w 0x7dc62884eb0aae 0x76401682b70676 0x262c01380931376 0x22fc2e582bd08d6) (w 0x1f943d980c90306 0x23bc0cf8ddb1616 0x14840be8dab20a6 0x239c47488f511da))) (q (q (w 0x7411580190912 0x22ea016c01702fa 0xf840ed81e50de6 0x6447488ef11a6) (w 0x5c16888bf1b1a 0x1f9439183a7003a 0x23d44768521108e 0x22fc14d801911d2)) (q (w 0x7400b802d05a2 0x23a40f788ea805b 0x6447388ef11ea 0x23ba049c01d002e) (w 0x744738093041a 0xb40be80170456 0x27dc5d782e88127 0x23dc232888f08d6))))))) (q (q (q (q (q (q (w 0x1c343838a3f11e6 0x23a42fa87c107f6 0x24c01688ef11ea 0x45c4098c9f11d6) (w 0x5c00c8ddb0fa6 0xd3478d4017803a 0x1acc4fb88f1145a 0x23d42fa8c6d0716)) (q (w 0x1c3438388f711e6 0x234c0168093002e 0xb63818017803a 0x24e46c8bdd11c9) (w 0x2020c1caf711a9 0xce472c408180ee 0x263c5d5819083ef 0x6463ee87ab0fce))) (q (q (w 0x8366778f6503b1 0xc5a115c2011f1d 0x2dc4526422da07a 0x3a214dcddb0f66) (w 0xe12074c5370272 0x274c6a74139841e 0xe0c43d42b78bc2 0xba628c854b1c06)) (q (w 0x144428a84bf1a3d 0xcb62908a7e862f 0x2a6c0a38139061d 0x11ac8304139859a) (w 0x37c3bb88e8865f 0x14f457e434d8192 0x3ff4004434f85ae 0x257418b43839b1a)))) (q (q (q (w 0x87610e85f2870b 0x6c7cd89870265 0x6e30a8203003e 0x3f8200fc58b13b9) (w 0x2ac79d43998b5a 0xc2c55f8acf0362 0x67c61283bf204e 0x19ca055cab10836)) (q (w 0x6c61488da51726 0x8c438d87ef1125 0x2c4c1aa814719c6 0x208c16685c31c66) (w 0x78c7a78729108e 0xeee2558576873b 0xf0e2348d0519fd 0x27c176861d1509))) (q (q (w 0xd5c35786ab0a26 0x1ca442388230fe6 0x12f21abc0c91e9e 0xf1635786ab09aa) (w 0xf4648c80cd1265 0xba40f08ecd1349 0xbb41ab87190a32 0x98411e86ab1e12)) (q (w 0x170c1668b590be2 0x36c42388230fe6 0x1f211eca39019e 0x1cbc7758c851ec6) (w 0x31fa03ec7170e3a 0x4452242e98a52 0x1fcc06d81e9149a 0x3acc1874357908e))))) (q (q (q (q (w 0x14bc20643ff9732 0x6401c88e8880f 0x134426989a48073 0x7441758755097a) (w 0x28146ab82310426 0xf142f981e50ed6 0x338c38d87ef0f72 0x53c16680db030a)) (q (w 0x208c39181470296 0x39bc53b4147908e 0xbae45d83ff061e 0x1c8c17580df028d) (w 0x22ec31f814f108e 0xf6c2c74147859a 0x1cdc5c58e6d1ec6 0xb3c0ed8db90e3a))) (q (q (w 0x15746c680f51a0e 0x211c3f981170fba 0x46c81681290502 0x113c46e88df149a) (w 0x3543d083b6829f 0x2a1a175c0df01b6 0xc3c03a82cf058a 0xede4238723149a)) (q (w 0x11412f871b09b9 0x36c0c2876b140a 0x11c63a43ff81aa 0x4ba038c071031e) (w 0xe941de895d01fa 0x3845c78f9e81fb 0xef62bd8a1c825f 0x27544d28a790111)))) (q (q (q (w 0x29fc47440899bb6 0x1924358877a881b 0x15ec2af85610eaa 0xa62213d0491002) (w 0x12d44f342998d66 0x3e7c7d787d68857 0xebc692442d84f2 0x147c28d8477190a)) (q (w 0x10ee2908ab68867 0xdd20c1c1830125 0x417450e43758a42 0x2adc49e44459bd6) (w 0x3d9c7668521056e 0x3bfc48a42298452 0x12ac47485f30fde 0x2a545dc86ab06e6))) (q (q (w 0xb342fc86b30dce 0x211c4118f4f0efe 0x11d626289de88bb 0x121e2e987951791) (w 0xdc409f802b1515 0x2af46c9814306da 0xae7a7876f059a 0x50e4828f6714f1)) (q (w 0x23121b6c6370749 0x268c1a7437197ba 0x19742ca8cd88917 0x221475f89208923) (w 0x12ac6fb881a8933 0x126e42388230d5e 0x1276086898910e9 0x1acc6ab8c650da9)))))) (q (q (q (q (q (w 0x149c296449f859a 0x128e25586de8943 0x22ea252c0210335 0x92445d41f183e2) (w 0x94612888ba8493 0x22ea0ffc1ff1175 0xa0412b42b18562 0x966140825884af)) (q (w 0x22ea14ec29d1175 0x7f445d424f849e 0x7d60fa88ba83fb 0x252a14ac2951175) (w 0x206445d44a78502 0x12ee3b488ba8973 0x298a260caaf1175 0xa044d544cb8502))) (q (q (w 0x133e1408d66899b 0x22ea269c28113f1 0x344c45d44d59aa6 0x80e140820289bb) (w 0x22ea274c2811ac5 0x388445d44eb9a22 0x140e67c88ba89db 0xae20f9c1f31175)) (q (w 0x3bcc45d42b98502 0x149e1408e9a8a13 0x22ea296cf651175 0xa045ae45319eb6) (w 0x14ee1408ca88a6f 0x2b8229eca5b1175 0x190445d453f8502 0x15263e888ba8a83)))) (q (q (q (w 0x21222a9c2811685 0x38ec45d45578502 0x159e1408a1e8abf 0x22ea2b4ceb91175) (w 0xa04748456d9c32 0x15de4d688ba8adf 0x30522becf031175 0xa0441b457f8502)) (q (w 0x166e14086948b33 0x22ea2d5ccf31175 0x41c45d45af8cee 0x16c61408d1a820f) (w 0x22ea2dbcc071175 0x1be445d437986f2 0x5060a088ba8b73 0x2b1a2decfdd1175))) (q (q (w 0x406445d45c38502 0x172e57988ba8b8f 0x22ea2e7c7df1175 0x15c45d45d19dce) (w 0x15362a688ba80af 0x22ea0d6c1ad1175 0x288445d45d799d6 0x177650388ba8bb7)) (q (w 0x22ea2f0cefd1175 0xab445d45e396de 0x10f621e88ba855b 0x22ea0b3c1671175) (w 0x330c45d41d583aa 0x104e20988ba8bcb 0x184a0fdc1fb1175 0xc4445d45e78502))))) (q (q (q (q (w 0x17a634188ba8623 0x105a12dc25b1175 0x3d445d44178502 0x81e10388ba81eb) (w 0x22ea155c2ab1175 0x342445d45eb951a 0x180e61588ba8bff 0x22ea14bc2971175)) (q (w 0xa040a3414f829e 0x181e3cc88ba828f 0x22ea106c20d1175 0x90445d461390be) (w 0x5ae0b588ba8483 0x22ea1e1c3c31175 0x1ba445d462d99de 0xace15988ba8c73))) (q (q (w 0x6a05cc0b91175 0x64474401b8502 0x5840ae8b4a8503 0x8c41b9835482bb) (w 0x1ca441183290f22 0x3d3c42389f10efe 0x56c55e4161859a 0x15ec420415ba04a)) (q (w 0x1464291844c8c77 0x2e0c140813a889b 0x191e00b88a48c83 0x106c32886f518f9) (w 0xe9c52246558bea 0xa7c6e0846703ca 0x196c345868d08d6 0x349a334c6190ca6)))) (q (q (q (w 0x6640ce81b50192 0x19a41178b5905de 0x3c8c42388130fe6 0x234c47788f3059a) (w 0x19542fa86470602 0x19a60da81988cab 0x403232ac65511e9 0x99c5bc8c1d0b3a)) (q (w 0x1f0c4af82810652 0x2c9432088130f66 0x3c8c6ed86190276 0x23b4479898b11ce) (w 0x1b8c31f88d311de 0x4ee38288f50caa 0x21ca292c5250f25 0x14cc42c88e91676))) (q (q (w 0x23ac5618ef50a42 0x23aa2cec8f70282 0xe9c55184671926 0x1f742ce81e50c0a) (w 0x3b2c30c87f5022e 0x23bc47688f311ee 0x1676323813b11a6 0x3bac3458f01093d)) (q (w 0x1c94416877f1046 0x3d3c4238407143a 0x23dc30c8ecb022e 0x23bc47688f31316) (w 0x16762ce813b11a6 0x23b4479803911ed 0x23d42ce813b11de 0x18fc14c90548073)))))))) (q (q (q (q (q (q (q (w 0x23dc47680390d0e 0x2aec53540398276 0x127c4468ac90b3b 0x20b447688ef1702) (w 0x208c7a7877f022e 0x234c09d88f7108e 0x1906323830103aa 0x18143b586211df1)) (q (w 0xb0c38e83b3001a 0x1dfc184830d013a 0x79442387f31e9e 0xb2c38e42c3a042) (w 0xdcc3b5835500f2 0x40841618eff0462 0x1f7439482f50c82 0xe447381171e9e))) (q (q (w 0x234c47788ed11ee 0x3a0c32340398276 0xe647a803900f3 0x76c14e413b8e0e) (w 0x45c416849e8463 0x211c4118f4f0efe 0x2b22161c8f711a6 0xe447782c31186)) (q (w 0x23d409d83010c8e 0x229209dc7030073 0x2746dd42c3a0b2 0x10400682610486) (w 0x264c6ab8309061a 0x34ba006c1e5140a 0x12ac30287550c2e 0x32428a8511074e)))) (q (q (q (w 0x1fcc7a7877f061e 0x327c5ac4041908e 0x4ec14b822f18da 0x1dfc6ab81db0bea) (w 0x2ed44af42979e9e 0x17f414b88e71316 0x144425587550d5e 0x32406788730a96)) (q (w 0x2dec6ab8a9b11d2 0x1dfc08b8813059a 0xe442388231e9e 0x4ec47b88f311de) (w 0xb2e1c89054852f 0xdce020854b10e5 0x23a41658305019e 0x3d3c4c782cd0586))) (q (q (w 0xc9445288ef0072 0x16340bf85c08723 0x64c642807117ba 0xa5c1c888e71316) (w 0x23b447988f7114a 0x1f7409d863f11de 0x1ecc7a7898f022e 0x216214bc8d31bb6)) (q (w 0x2e8c77a888d036e 0x23cc47b819911d6 0x4ec636849f91da 0x20ec3ee82970bea) (w 0x1f4c7a78729022e 0x222e0c8d31bb6 0x10cc474838f018e 0x2adc5ee851911d6))))) (q (q (q (q (w 0x23cc47b88e71316 0x45c3ee88ef11da 0x18fc2e08ddb0f66 0xc0414b81d50276) (w 0x23bc1c88ec483ab 0xa5e4698f4f0efe 0x2294473814703bd 0x234c47682970602)) (q (w 0x324802414783aa 0x3bd4187888d10b2 0x23dc47581e51746 0x39bc16688ef11e6) (w 0x20ec3ee88d30276 0x3d3c394877f022e 0x23a214bcddb0fa6 0x146421983250082))) (q (q (w 0x79455b8bdd1aae 0x23cc47b88e71316 0x45c3ee82cd11de 0x376c3d98f4f0efe) (w 0x23b44698147052e 0x4ec01c863f03aa 0x23ac6b082788083 0x30ba0a3c8f70502)) (q (w 0x37c1fd84e5174e 0x23b447988a51286 0x239c1d78ddb0f66 0x234c140814718da) (w 0x1042fa813b11de 0x106020819f0332 0x66447581b906b1 0x4ee47b88d318da)))) (q (q (q (w 0x10601c870b0081 0x23dc4c58bdd11d5 0x37c03b84ac83ab 0x23b447988a5201a) (w 0xa5e6ed87b30502 0xd664758c9f0199 0x3a121c8c14d0815 0xf245664237846e)) (q (w 0x23b414188ea8817 0x1efa141c8a501be 0x19a44398a010a46 0x9c7324433911a) (w 0x1043848038895b 0x229409688f68073 0x2ba020c8ed11ce 0x2dc2ea851f041e))) (q (q (w 0x37c3f283e116f6 0x44414088ed114a 0x1dfc08b883b20a6 0x4c205bc2cd1e9e) (w 0x23ac64f88f70b02 0x2162096c8ed114a 0x662098c81f0b0e 0x439c45878376)) (q (w 0x2c4c06c80e102aa 0x3d3c3948a0f1696 0x5560a088a48003 0x229466e8a7b0eed) (w 0xad22e0c3c71fca 0x23d447688eb0a42 0x113c01c85f90bfb 0xf42e08e6f11d2)))))) (q (q (q (q (q (w 0xf445245c18072 0x1b6c7a346418072 0x243b081ff0aee 0x21ca12dcbe704b6) (w 0x195644685778cd2 0x23ac55b873d0a66 0x23b4479898b11ce 0x190412d866b91ea)) (q (w 0x96e01c85c111a6 0x23b4479843b11cd 0x19b6474843b91ea 0x59a12dc25b0b82) (w 0x96c01c86410e0e 0x19be0648de68b83 0x12ec00480e51bcd 0x2664337830f03b6))) (q (q (w 0x28643bf8873037a 0x23d416688e91e9e 0x19be0698882837b 0x96c32081bd11a5) (w 0x2ac63e41bd8b82 0x6f474186408157 0x2a6c2ce8a00837b 0x20d4475877f104a)) (q (w 0x148441886d70b02 0x59c47b88e90d66 0x2b2212dc3010e0a 0x23d4180825b0cd2) (w 0x23dc1ba88e884b7 0x96c446870502ce 0x6f401c88f511da 0x349a12dc64111a6)))) (q (q (q (w 0xa0418086691402 0x6bc2c38e8c86eb 0x96c46982cd06ea 0x1c340de41af8c82) (w 0x3bc01b41af835e 0x11c42998f6d10e6 0x23cc4768b231412 0x2adc05e85fc837b)) (q (w 0x23b447a85210876 0xf34801425b91e6 0x2fe401b80091eda 0x23cc5f385a51cde) (w 0x2244c543758e86 0x22344758d4d0e7a 0x262c2999060879b 0x76c1ba8e6f10e6))) (q (q (w 0xb345078d570192 0x2e0447b8f4f0efe 0x1f740de83cd111a 0xdd601c88ed1e46) (w 0x3bc2c3c5a90709 0x23dc1e683751592 0x23a40de888d1702 0x23b479187dd04b6)) (q (w 0x22942fc830111ea 0x234c01c803d035e 0x2a5425188ea86eb 0x18fc38388f708ba) (w 0x208c47a8375059a 0xf3601c88d3108e 0x2a542bd8b9511d5 0x1c1c47b8a9f0d3a))))) (q (q (q (q (w 0x211c41183cd111a 0xdd446982cd11ea 0x12ac0ca850086eb 0x4ba0cac5ad0ae6) (w 0x23ac2e280d9046e 0x38f2097c2810032 0x57457a8aeb08d6 0xa044768521111a)) (q (w 0x23dc359816082bb 0x4bc0ae8195046f 0xa0431f88ed0a42 0x208c6ed87c3059a) (w 0x2022097c19f108e 0x1acc22e88eb04ea 0x20ec097870711ee 0x18fc46988f51e46))) (q (q (w 0xf40d788a50bf2 0x2f32097c3750072 0x5843c684ab0a32 0x1c1447b86b3152a) (w 0xb3401c85f90c7e 0x208c4698f23105a 0x1c1411b415d908e 0x18fc0ae88e90a42)) (q (w 0x234c09781af0bf2 0xe401e88a511ea 0x1c34097403d91da 0x78c187403d807a) (w 0x6ec6c7412f81c2 0x234c7d088ea82bb 0x1aac1c68a4a82c3 0xf20cac8471046)))) (q (q (q (w 0x321447641af8e06 0x165c27981170fba 0x29c47980f920d6 0xc5c00486c3181e) (w 0x2f6c6198569074a 0x234a053cc6d0032 0x2642020c1af0082 0x115c00483a7186a)) (q (w 0x2c8c15f885b0ada 0xb344738355010e 0x8bc636804111a6 0xe43848ea90abe) (w 0x3d3c39488e9035e 0x10601e8ddb0f66 0x241b582ff0749 0xd542a8803311da))) (q (q (w 0x2fc61e83ab026a 0x372c47382cd0682 0x3a0c4698dab20a6 0x3d3c3948041033e) (w 0x19441fd822f18da 0x388c2af81d9014e 0x1c2475486850a4e 0xc0401c803d035e)) (q (w 0x299435740419666 0x29e4238823059a 0x17bc327813591a6 0x1b84304850c83c7) (w 0x1abc19286b10956 0x17bc1668a9b0d56 0x211c4118f4f0efe 0x32402088d3046f))))))) (q (q (q (q (q (q (w 0xe401e8c33062e 0x4d620d813484eb 0x29e2f7864f014d 0x250c27e8231061d) (w 0x195c1fd88ed11e6 0xb3435788e7014e 0x1ecc7a7877f11a6 0x4d442388231bb6)) (q (w 0x95c32b41358bde 0x31d217fcd8d0836 0x239c47688f31b6e 0x234c053865707f6) (w 0x3de2053cddb0f66 0x23cc473894309ee 0x1ecc08b87dd11da 0x208c16686af1bb6))) (q (q (w 0xfec4698e83108e 0x29c41282570cae 0x1042f7813505fe 0x6bc342827511d2) (w 0x195a053c03d0e12 0x29c20a804103c6 0x1abc16688d2826b 0x315c25588471046)) (q (w 0x29c02085ef026a 0x239421588d88083 0x263c16140a791b6 0x1f740d7849f1e9e) (w 0x3d3c39481171076 0x51a09acddb0fa6 0x6bc09a819f0332 0x1ac439686e083c7)))) (q (q (q (w 0x17bc61e8979032a 0xfec086865110e2 0x236c46c80a7096a 0x1046ed87c303c6) (w 0xc0c47481af0d0a 0x23da053c03d0072 0x60c46d41958506 0x7560ea88ec8307)) (q (w 0x12ac6198ebb046d 0x208c16685ef0d5e 0x58447441e3908e 0x211c411803903c6) (w 0x60c0d78daf007a 0x60e05381af0082 0x208c140816116fd 0x6bc3428041108e))) (q (q (w 0x23da053c0a70306 0x23a445288ed06b2 0xe209ac1af026a 0x234a0b0c03d0916) (w 0x156209ac041026a 0x88436586e10242 0x18347a382bf09de 0x11a464686510c12)) (q (w 0x10441d189470916 0x1040d7803d026a 0x32342d38039014e 0x6bc0ea40a7814e) (w 0x23b42c082188243 0x6bc0a34135914a 0xbbc0868576828f 0x23dc4758279096a))))) (q (q (q (q (w 0x376c3e1810d91da 0x234c0a382810307 0x1040d780a70242 0x22941a682ca814f) (w 0x220f1c8d30072 0x21cc63b8a61188e 0x1134446846b10b2 0x2b0c41c8bdd1dea)) (q (w 0x1ca447b88f311d6 0xb3408b8f4f0fba 0xe447681e311a6 0x10b447541e3835e) (w 0x1dfc411812f11ee 0xb341408f4f108e 0x18fc0f1821991a6 0x4840d780390bf2))) (q (q (w 0x17e431f80a70432 0x1c2402081af0072 0x4344744041807a 0x39bc0b040a782ce) (w 0x12d400f8432821b 0x160408688e9032a 0x23b447b88eb059a 0x39bc0d7830111a6)) (q (w 0x1e741ec8bec803f 0x1c40bf410d8f52 0x376c3d98f4f131e 0x31c3b0800882c3) (w 0x1abc28f821c818f 0x15cc06384ab11d2 0x2fe40868161114a 0x1ecc411857b0b22)))) (q (q (q (w 0x211c50e851909ae 0x239c4c58ab71bb6 0x18fc47688f711e6 0x234c166855d0bf2) (w 0x48400f81af0072 0x7e01e8709003e 0x372c063c0ab0011 0x7c0cf8199192e)) (q (w 0x43601c841b1b1a 0x7b4057875d1dd5 0x2dec1d883a9041e 0x229405b811107c2) (w 0x23b41408e8320a6 0x45c41d82cd11ee 0xe72090cf4f0efe 0xf845bd86ef06a2))) (q (q (w 0x22946db80df13ae 0x6567a7877f059a 0x2bc10982171649 0x18a460b8c26815f) (w 0xc241b784fb03ba 0x148c0578001141e 0x20ec40988410a3e 0x376c3d98f4f0efe)) (q (w 0x608b87dd1872 0x15cc72484e71b85 0x18fc0ac80010af6 0x10412e81d70d9a) (w 0x23b42ae8019033e 0x6540be82cd11ce 0x43446981af11ee 0x17e401e801f0502)))))) (q (q (q (q (q (w 0x199c81e40018072 0x1bc4575813f0e3a 0x207c4468bd91626 0x4840978001010e) (w 0x20ec3bf87291872 0xb3408b8f4f0fba 0x23dc47988e71316 0x17e418088d311da)) (q (w 0xa040d7803d0d9a 0x1c240868039003e 0x60c0a34001807a 0x7c14081af11a6) (w 0x601e870b0002 0x228c06f814f0f3d 0x3d3c4c788e111b6 0x143200fc8e90002))) (q (q (w 0xf2453a80591866 0x152c23a403999b6 0x55406780f4807b 0xb34004803d10e6) (w 0x191c000803911a6 0x7e00f80399b1a 0x1c62020c7030c8d 0x2dec3c386bb041e)) (q (w 0x35a411a879f07c2 0x23dc0aa88f113ee 0x3d3c3bf898f0602 0x2be16690491002) (w 0x10405780e101e9 0xe4474801f059a 0x321200fc0011b1a 0x23c432e8161062a)))) (q (q (q (w 0x23dc47988e7114a 0x204c3ee88ef11da 0x7c4698041022e 0x36443e5401f8002) (w 0x1c0c47280930073 0x40b446f88e111b6 0x191c00090491002 0x8f45134093803e)) (q (w 0x23b44798c9f11e2 0x211c411830111de 0x24c00f82cd0002 0x4b2049c8a50082) (w 0x7c04988d30082 0x2dec1078a12803f 0xa047a7877f07c2 0x8d435d88a5059a))) (q (q (w 0x1aac82488010d66 0xb3442388230be2 0x24c02088f68127 0x23bc46990530222) (w 0x7e000801f11e2 0x2a6c1e980ef0ef1 0x32e40ce80c90042 0x1dfc18081410b8e)) (q (w 0x1aba049c0011e9e 0x262c4fb8a1d1cd6 0x2be423882311da 0x24dc48082111259) (w 0x204c3ee8925126a 0x24c05740f5822e 0x400f88d3059a 0x2bc381866a815f))))) (q (q (q (q (w 0x24e469801f0126 0x67469180c912d1 0xeea057c0011b1a 0x1f2c64286af07f6) (w 0x23cc47388f113ee 0x45c3ee88ed11ee 0x412440088471046 0x3d3c3bf80af021b)) (q (w 0x234c166801f0002 0x13bc06240af8126 0x3d1c52e84df02f2 0x3e426a804f0096) (w 0xc3c1e9820703b6 0x19a459180c90042 0xd541b58087033a 0xc042e3822f1972))) (q (q (w 0x47a787290efe 0x24c46982cd003e 0x24c05781d5015e 0x1c1c00fc01f1d06) (w 0x24e4c0892e8097 0x12c47b8b051ad1 0x234c00f80010602 0x40e43448e36803f)) (q (w 0x23cc47889f71b0e 0x1dbc469830111de 0x200442387f31e9e 0x7e00f80012092) (w 0x55410f85fd11d1 0x672025c5f9089e 0x23a4299887301de 0x12c473843b1ef2)))) (q (q (q (w 0x45c3ee88f311da 0x7438388a511ea 0x12e000801f0bee 0x1e7c0a5800f0271) (w 0x3e1f080df1886 0x2292025c7030095 0x12c381801d1d06 0xf8c775404b803e)) (q (w 0x3de4642807102fe 0x23b41a788e712be 0x263c08b88130fba 0x23cc6ed87b31e9e) (w 0x3c4748bdb0e16 0x23c4452865d002e 0x17e42fb88f711e6 0x1dfc4c7804b003e))) (q (q (w 0x3e00088d31e9e 0x262c334888b10e5 0x23a42488155111a 0x59c47888ed014e) (w 0x7c0be88f711e6 0x45c41d87dd0096 0x3c0008ddb0f86 0x15dc04340a791a6)) (q (w 0x447a838b1432 0x59c474870b0096 0xb34007804b003e 0x2da007c0a711a6) (w 0xf8436681db1bba 0xa042fb88a5002e 0x23dc0008f4f0efe 0x3c469804b003e))))))))) (q (q (q (q (q (q (q (q (w 0x7c00e88a48097 0x3c741804b0e16 0x1f146f78016801f 0x3c46988f1114a) (w 0x5942fe401d8002 0x282415a843102be 0x11c404488e920c2 0x1f742fc844f043e)) (q (w 0x23b447a8407022e 0x6f4446404b91e6 0x239c21d802b11d2 0x17dc47a87490096) (w 0x1dfc08b87dd003e 0x2af46c9801d1e9e 0x234c166800111e2 0x1c1c3718703001e))) (q (q (w 0x216424181a8803f 0x12e591802b91e6 0x7408b881311da 0xb347a787291f4a) (w 0x234c478801f11ee 0x23aa043c00f0002 0x15ec2b084ab0ae2 0x2261fd8bd1152a)) (q (w 0x197432480871606 0x23c447b82391b26 0x208c08b883b11e6 0x3c8248801108e) (w 0x7c46982cd0002 0x139c05a84c8803f 0x21e2d68e7d02ea 0x1c4435a83d71429)))) (q (q (q (w 0x1ab43d28af51c56 0x23ac0a9842702a2 0x148450c8873010e 0x376c3e181170fba) (w 0x383c16688471046 0x4bc1b5888d1532 0x8e46c98abd02b6 0x234c47988f1059a)) (q (w 0x40078f4f0efe 0x7c1408019033e 0x45c409804a803f 0x192404488f50a1e) (w 0x8e46c9865d1f4a 0x23c400e88f7059a 0x45c41d88d311e6 0x211c4118f4f0e52))) (q (q (w 0x400790491002 0x1d14181400f803e 0x28c4476401d878e 0x12e382800e803f) (w 0x22647a88031459 0x402588d3059a 0x263c0328264814f 0x1c2405340659e9e)) (q (w 0x1c3400740a7801e 0x14cc0a28654815f 0x2de47b8ac311d6 0x239c23c8b2310b1) (w 0x2dc53c8141103e 0x20ec3ee88ed0952 0x1f4c7a78729022e 0x23a438688f51bb6))))) (q (q (q (q (w 0x29c46988a502ce 0x12c00788f1002e 0xf7c5e540b78002 0x239c23890610da6) (w 0x32b438f87fd05ea 0x1a1c16686b30e92 0x1f7405385f9001e 0x1dfc08b883b105a)) (q (w 0x3d3c39482391b32 0x12e02588f711a6 0x23d402580af11d9 0x1e405b800111e2) (w 0xed2000c00f0e12 0x191c45f85b90a6a 0x445f400f8002 0x11a420e82728097))) (q (q (w 0x18040ed83a71a46 0x2924492894f1a72 0x5b449389231252 0x211c3f9804b010a) (w 0x16e40b5400f801e 0x29e00786470096 0x29c2fb81b3117d 0x23a2007c00f0002)) (q (w 0x23ac64f80cd0b26 0x2294053c8d311ee 0x3c38185f518da 0x14f474e40af91da) (w 0x3c057804b0e06 0x2de381800e815f 0x376c3e983530f81 0x412440088471046)))) (q (q (q (w 0xcbc47640c5896a 0x1464619840f08ca 0x214c6c680092016 0x23b2088c04b001e) (w 0x2dc08880a7814e 0x23dc4fb87ca8223 0x4b6479812191e2 0x1c4c1fd90491002)) (q (w 0x2bc02580b710a6 0x3a7a05bc8a50222 0xfec09641119b1a 0x412440089b30e26) (w 0x214c05b80af0e06 0x23aa007c04b001e 0x17e478885900be 0x3c057c0970095))) (q (q (w 0x2457f820c801f 0x2de4298dab20a6 0x2dc097c5b90335 0x22fc00c819f1d5e) (w 0x76205bc001001e 0x34c46e08aff0556 0x31452f88eb045e 0x23bc2f8871307f6)) (q (w 0xa04429801920a6 0x23c47418dab0a5a 0x3c45f88d3016e 0xcdc2de40b78002) (w 0x214c6d59053041a 0x372a097c19f025e 0x640cf8dab0172 0x66400088bf025e)))))) (q (q (q (q (q (w 0x3e007819f016e 0x2e632380b78e16 0x2e400787070275 0x1ca43e9883b0bea) (w 0x4be7a78ddb022e 0x2dc5f08707001d 0x4bc00780b91a1a 0x23c442288f6801f)) (q (w 0x2bc00740b791e6 0x3c3848646801f 0x245c0628924815f 0xfec15e88db1492) (w 0x2e604288e90e26 0x12c05785b90339 0x4444d980b8818b 0x3c06280850e1a))) (q (q (w 0x3c38480af0096 0x3a7a007c04b012e 0x30a042c9b31d5e 0x21400180051066) (w 0x216323804b1cde 0x129a057c46b1021 0xe9c71f846308d6 0x8e452f87cf07f6)) (q (w 0x23c447788f513ee 0x204c04288d311e6 0x3c42387f3022e 0x216025816d11da) (w 0x191c0428b210095 0x12a042c04b2062 0x21400280030fc2 0x191c6168e9e810b)))) (q (q (q (w 0x12c05ccd8d010a 0x23a42358c6a818b 0x113c47582b520c2 0x31404284710bf2) (w 0x2232062c8ed11ea 0x23dc25a89e11a1a 0x234c097c64711d6 0x1c1c212827111d2)) (q (w 0x4ba09cc085018a 0x87c47480b90e0e 0x119a042c0850bee 0x234a05cc983091a) (w 0x12c09c80c5010a 0x21647a80c50e1a 0x3165918cc11d19 0x212097c19f0b4e))) (q (q (w 0x1c0c053407980f2 0x2167378079114a 0x169209cc70300f1 0x23aa09dcc7d1d8e) (w 0x234c45288ed0886 0x1c2c042413f8096 0x1c2c03c408580f2 0x263464783a4828b)) (q (w 0x2d47cd8033068a 0x3abc00480e70c4a 0x372c00c819f10a6 0xce829833f1b56) (w 0x372c4298d8d018d 0xce03c804b0066 0xa0409c813511ed 0x21401980c791d6))))) (q (q (q (q (w 0x134a019c0790e16 0xd6c51c82c10192 0x412447b8789011e 0x23c456b89f70d32) (w 0xcc46988ef114a 0x12c42988f3001e 0x13fc6a28f54810b 0xe9c25580590162)) (q (w 0xfec61284690ae2 0x19742488649111a 0x23a438180c311ee 0x4fc655802f1b1a) (w 0x234c042804b0bee 0x23b456b88f111e6 0x1f0c8248a111002 0x1e400780331bb6))) (q (q (w 0xfa40c28066805f 0x119c0288d20810b 0x1c2c0174051931a 0x3e6c026402f80f2) (w 0x214c6c6800901ce 0x414c19f8dab033e 0x23e063802e809b 0x23c0268c5511e5)) (q (w 0x4124400813911ee 0x8e4025802500f2 0x234c007803311e2 0x229403c870b005e) (w 0x14aa007c0790e12 0x3b400488731b1a 0x67447480c901ee 0x214c00788ed1366)))) (q (q (q (w 0x3e0258ddb0f86 0xb5c1c185191585 0x3e0a2800e804b 0x445f870b025d) (w 0x402c31c8008805f 0x1f0c1f2851911d2 0x15743ee90610f66 0x29c2a08f231bb6)) (q (w 0x23b44c585f511de 0x58c47988a511ce 0x10431f800f11a6 0x14644e140338096) (w 0x2adc4b3829b0192 0x36dc47388a520be 0x23b44c58041801e 0xce007803311e6))) (q (q (w 0x2ce41fc80e91dd5 0xb447b865d17ba 0x20045fa84d700e2 0x287439387b30f86) (w 0x41843ee88132092 0x23bc4fb8f231bb6 0x23c447388f3012e 0x5c366800f1316)) (q (w 0x23b44c58041114a 0xcc469804b11e6 0x181c4744017801e 0x25c007898b0952) (w 0x3a72016c001117e 0x5c38181d517f2 0x15ec00088bf001e 0x44d988be8067))))))) (q (q (q (q (q (q (w 0x1d7408d81ea8083 0x40f480688970c02 0x2fd402088e90912 0xb401988f113ee) (w 0x28743d987f31002 0x376c4239049156e 0x22fc4c5809711de 0x3c00088f311ce)) (q (w 0xdc4468402d802e 0xb601688ec8067 0x14cc0cd81bb10e5 0xdc47a8ab71eda) (w 0x404007802d11ce 0x207a020c04b002e 0x32147b68b230e06 0x5c08088e7006e))) (q (q (w 0x1046ed89d50096 0x207a016c00f005a 0x21cc076870314d6 0x2adc21d8a1d0a46) (w 0x12c00788e71316 0x23cc01688e9002e 0x3d24302401791da 0x224440987f50d22)) (q (w 0x3c8c380861908f6 0x23bc47a88590912 0x23a400788d311ce 0x12c32389b3005b) (w 0x23cc3238017146a 0x5a01bc0170e16 0x25c01b40418e16 0x3db40d8404d8096)))) (q (q (q (w 0x28d4225807990b2 0x239c01b8647002e 0x27bc3928ddb0f66 0x23cc007804d0e02) (w 0x2edc1da40178082 0x191c00088bf033e 0x28d43234037802e 0x640164037806e)) (q (w 0x312016c017006e 0x5c45f8647033e 0xde3238a350002 0x1ec4007807911cd) (w 0x112c380872513de 0x445f802d012e 0x17aa016c8f3006e 0x1c0c14088ef075e))) (q (q (w 0x155412487e8806f 0x2d457f81d91f36 0x67c01b800901ce 0x1fd419f8dcb11ce) (w 0x184c2fa800f0e02 0x445f802d054e 0x2c2a01bc01720a6 0x185c0648a5315ce)) (q (w 0x1804190831b1e0e 0x23c41c485f103b6 0xebc829833f006e 0x23bc38087f511ce) (w 0x22fc016800f0502 0xc8201bc001002e 0x15e2020c0f11b9e 0x139447584ab0842))))) (q (q (q (q (w 0x133c00480c910fe 0x239c1d78001117e 0x23bc6ed87c3001e 0x26ec29b404d8502) (w 0x67c078802713a2 0x21a03cc001117e 0x1a640ed88f71b36 0x21fc11c838911d6)) (q (w 0x133c02680c911e2 0x234c6e58019033e 0x445f9053067e 0x1f0c00788e7075e) (w 0x13614088ef1bb6 0x3c1c07385570c49 0xcfc6e58079009a 0x5c00088bf20a6))) (q (q (w 0xb43858037005a 0xb43858daa806f 0x12ec2fb404d802e 0x1046ec80e70012) (w 0x6400781fd18a6 0xcfc02688f3006e 0x400b88bf20a6 0x251415c4079805a)) (q (w 0x39fc05f83ab02f6 0x67c18e82df03ae 0x400b88bf067e 0x23aa047c053005a) (w 0x36dc1458c75075a 0x239c00c88a511da 0x23c06488d3001e 0x1c9c3d88dcb0012)))) (q (q (q (w 0x22fc8298eef1bb6 0x1c0402680370002 0x5c03c802d11e6 0x3924220811480f3) (w 0x7641d2805b1a2a 0x2d457f8f9b0aaa 0x67c381807901ce 0x23cc01b8e991b96)) (q (w 0x22fc829833f009a 0x1c2c0168001002e 0x5c016802f005a 0x5e2eb85fe8003) (w 0xb632387090001 0x218c017c47920c5 0x18a01bc9371202 0x16fa026c8f51642))) (q (q (w 0x207c084405b9786 0xb43828b2311da 0x12a46f940798002 0x3c473885908f2) (w 0x23b403c802d0096 0x23ac67e8872801f 0x4386800e8097 0x67c0cc802c801f)) (q (w 0x21fc43e400f801e 0xc4a016c87510f2 0x362203ccddb0f86 0x3a047c579099a) (w 0x23da000c0010e12 0x3e47a88ed178a 0x2053c34b0001 0x38a447a40c38622)))))) (q (q (q (q (q (w 0x370414f80c591e6 0x17d4083865b04a2 0x45c40988ef0002 0x106c2fa8380818f) (w 0x17d420940e98002 0x4182063c001018e 0x118423584a905d2 0x18641fd83a70662)) (q (w 0x27dc2a787cf080e 0x23d447988ed11de 0x1fd408b881311e2 0x3c62278701100a) (w 0x27b43c7867f0df9 0xdfc4e685ad1cfa 0x29e449b41098002 0x15cc1fd857b14be))) (q (q (w 0x4560008e130162 0x4be11780c701e1 0x321422a83950b1d 0x239c44687cf1682) (w 0x229447689f70a9e 0x1f7447a88bf11e6 0x1fd47a7898f022e 0xfec6c241358e02)) (q (w 0x1b8c07a854f026a 0x39f43268c7a8273 0xdfc6c289cd0b5a 0x4bc09c413f8002) (w 0x4fa097c22f018e 0x31c0978dcb0212 0x23bc1188d388213 0x1fd447a88f111e6)))) (q (q (q (w 0x1d9411f412f8e02 0x32d4345858f04ce 0x1c42038619190a 0x239c4c58135111a) (w 0x23cc45288ed11de 0x45c40987dd11ea 0x1c043d88f4f131e 0x4d607a80a71b96)) (q (w 0x4260638109025d 0x4e64918d4b1395 0x2232084c1090e1d 0x3d64538413f9692) (w 0x4676836909ba 0x51e1fd8d42828b 0x2492084c7030211 0x1a6447b41398272))) (q (q (w 0x42447988f111de 0x2084c22f018e 0xddc000414b85b2 0x5461268000829f) (w 0x20a9c2550001 0xd84000415584a2 0x5861b2800082b7 0x20b1c3630001)) (q (w 0xda4000416586fe 0x5ae053824282cf 0x8fa0bcc0a705a5 0x29c0ab417b814e) (w 0x5f60e1800082af 0x20bfc24f0001 0x92c000418385b6 0x66e1be8000832b))))) (q (q (q (q (w 0x20d4c37b0001 0x132c00041af94b2 0x6ce60680008363 0x20decd7b0001) (w 0x29c6de41c389ba 0x7ae625800083c7 0x20f6ce090001 0x13ac00041fd9b7e)) (q (w 0x8261048000840f 0x2106ca810001 0x28cc000420f9406 0x8660538c448423) (w 0x210ece130001 0x3b3c00042219d12 0x8d675080008463 0x211bcedb0001))) (q (q (w 0x29c39b42399ea2 0x8fe6118000847b 0x2121c5310001 0x3d04000424984fe) (w 0x93629d80008497 0x2127c53f0001 0x159c00042519e8a 0x95e2bf800084ab)) (q (w 0x212ecfe70001 0x337c00042658b56 0x9c6596800084cf 0x2139c5af0001) (w 0x16c40004107820e 0x9e6240800084eb 0x213fc9cd0001 0xd40004283913a)))) (q (q (q (w 0xa2e1bc8000806b 0x210dc21b0001 0x302400042a79bfa 0xad664380008557) (w 0x215cd0510001 0x94c00042bd9baa 0xafe2e5800084a7 0x2161c5cf0001)) (q (w 0x29c3b942cb9506 0xb4e2e88000859b 0x202bc0570001 0x74c00042d9870e) (w 0xb6e1a4800083a7 0x216fcced0001 0xbcc00042e98bb6 0xbce053869a85df))) (q (q (w 0x2156c2ad0001 0x18400042ff8bca 0x7ee0fd800080c3 0x2181cf190001) (w 0x17ec000426b84d6 0xc4e21a80008623 0x2113c2270001 0x276400043158c7a)) (q (w 0x98e05382628003 0x762053c0a707fd 0x262c34743178982 0x45c409866104be) (w 0x27c70586ae8637 0x78a197c0d5013a 0x82418b431b8636 0x426084820985be)))))))) (q (q (q (q (q (q (w 0xfb2198c22f01e1 0x1abc19d85f112a2 0x12ac19082c1041e 0x308453885030206) (w 0x373c002817f02fa 0xcde423882302da 0x12ac07a8d7d126d 0x308453883370a06)) (q (w 0x208c0b6800502fe 0xb0424d4337908e 0x22640ed890b0afa 0x5fc1178a49161e) (w 0x1c043fa89251246 0xcdc49488fd129e 0x42447980c70662 0x363442982ca866f))) (q (q (w 0x5b46e7829c8677 0xcde084833711da 0x7c619e81f10505 0x269424183f1109d) (w 0x397c43688e9087e 0x4e40e482950af2 0x2bfc0fb8ea30f5e 0x76419c8235046e)) (q (w 0x5fc13582e90606 0x31c479822f02fa 0x726084833703e2 0xaf408641f782ce) (w 0x7c410782c10676 0xcdc0fb81c9018e 0xa447b410d8212 0x372c479827f02c6)))) (q (q (q (w 0x8bc19d402991ea 0x17c444c849b11ce 0x23cc47a80290582 0xa0438087f511e2) (w 0x31c084810d11de 0x6bc02082e88053 0xa40f8833f0422 0x42408690531b96)) (q (w 0x123c31b85e88053 0x13144f48af1184a 0x17a4261836c8083 0x15ec235857313d6) (w 0x23a447a8a7920c6 0xab40a781d90082 0x45c3ee82e902aa 0x21cc29988f48083))) (q (q (w 0x131472f8f71134a 0x23a4007888c818f 0x10412882fb018e 0xba438281170fba) (w 0xef2020c02902c6 0x12fc233857308d6 0xac40f940c78792 0x45c3ee800e8213)) (q (w 0x7640a7888d11d2 0xe9438280c70212 0x10455c8d43081e 0x3e0b18029055a) (w 0x22d44988d731209 0x23a46d98a0d0a42 0x53c08481d88083 0x55453884c50012))))) (q (q (q (q (w 0x31e156816302fe 0x20f2084c1230261 0x1aa2086c8f7103e 0x4c670588d119c2) (w 0x31c1b5810d11e9 0x376c3e180410e0a 0x23b40078a710956 0x5540bf802902c6)) (q (w 0x148408a8930801f 0x15ec08b89a50fba 0x10647480b10ae6 0x1c14063c2c10111) (w 0x3e014800f02aa 0x4364928a490935 0x23b208ac7ff1261 0xb7c18b41098212))) (q (q (w 0x3e014800f055a 0xacc3598f0514e1 0x211c382882311ee 0x372c2a488f50be2) (w 0x67c47790531b56 0x1c1421e41c991e2 0x94c0e441f38246 0xa2007c029001e)) (q (w 0x7ea007c00f0e12 0x554138828b0bea 0xa438482d08393 0x32c17441f7801e) (w 0x1481840cb92ea 0x7240bf80cb1842 0x2924443892a8197 0x59c1fb85d70582)))) (q (q (q (w 0x208c38280cb11ea 0x32e0e48709108e 0x3f04382814f0211 0xac4107816702c6) (w 0x292a065c0cb02e6 0x1c1425588f70d66 0x23bc2a485f114e2 0x23c48298dcb1b56)) (q (w 0x1c240fb80cb11ea 0x3e00780290392 0x41a014c36b02b5 0x4262fa82650dee) (w 0x8c53341738662 0x16d417740239e8e 0x5cc0cf8dcb02ca 0x3c08481c31cae))) (q (q (w 0x3d1a084c109025e 0x23c2097c0051282 0x201411781738666 0x17d408482070e02) (w 0x4d20e4c00f0386 0x7240b081651b96 0x1b8c0e18109040e 0x42638785f5001e)) (q (w 0x321209ac36b02c1 0x398401941c99a9a 0x8bc0aa89108067 0x2474102890283ef) (w 0x146417c41fb925e 0xa2e06f88be84d7 0x28e43e987c11eed 0x2472177c8e91bb6)))))) (q (q (w 0xa7c27284b50812 0x299c0058023074e 0x9b401f851f1cee 0x263c08b80df1886) (w 0x40f47b442f99e9e 0x23346dc871d14fa 0x10c7bb80d701ba 0xbbc0c6879f031e)) (w 0x1f747a7898f11d2 0x18d822e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100503122067),(6,6288294724956080724926911553601583),(7,1035951074295660590),(11,8892154881982526660654),(12,1761313),(13,338959623495970136505510162163166673575983),(14,136904701567183),(15,113647291730119498471891031),(17,70730204160213833235882030),(18,623991603198946682674336243744),(20,11946770493),(21,111230030490288337657274415),(22,846820508149536190437871779862),(23,4464548962835624099857),(24,3925385819705789048481302547171431579302223899),(25,623994323392716794022311936032),(26,136901480046743),(27,614088989246703207151989088288),(28,109415424190182539075010641),(30,1121516718168154259),(32,337598992569944155806509372376630430089248),(36,479173073694554327207190252339709734019099),(37,12618554814707104669718),(38,1117019163707301985),(40,1040448076047851659),(42,8634116677870652891271),(43,1135036310257631278),(44,14161666199),(45,479159448337096249722450760113143946076192),(46,8486470648441726771297),(47,579421830155952271253500723232),(48,1040449173210783790),(49,1035928528602734689),(50,3948044602131592912907),(51,252569087823042508302728814614),(53,353),(54,240186966941230172021448769553),(56,827030388608137522873677111307),(57,65289926773522866186215450),(60,8486484171880764465174),(62,479138344104267963209567688571807458213894),(64,10551893424771143294983),(65,8523409193480704614602),(66,2069045967446364228015954449260554),(67,76472638728403265172775065),(68,1135043461244567602),(69,3724368744993824620565539639617852106329964558),(70,123151476981792),(71,8486488679886089543727),(72,1135043461647253693),(73,1080992568865325155),(75,15503646766),(76,127008023109785),(83,32040334496790677406572567),(85,4766938252864218899970120836341793),(87,113804889907271),(91,1135039063197122620),(92,74962256293718163254272198),(93,56831271424416541985685215802594418706),(94,871580820129416288927610495008),(97,1058472368484171822),(98,13577920662906461806640),(99,1135043461244567731),(101,596756620435308880281175703584),(102,64984374927203939310100506),(116,1058472370967797806),(120,614090803668837671670007545888),(121,1135043460170219580),(122,5030631863655118206320157563633696),(125,34348054017427171135392282694402146976729989259318),(126,968390482010407065),(130,409845160357314579),(131,129758144512046),(132,74962256289213461229191214),(134,70730646958656432611147818),(135,871585958248666644077842006032),(136,986402130129838214),(138,1117021365884354659),(139,413),(140,463918595677175822),(141,58830784421895),(142,326708295050078089514040086135690289143840),(143,69520835506133846121111594),(144,13356577745130109149258),(145,132503030603822),(146,8301967166263631487121),(147,968374537145335943),(148,58830448975883),(149,8117526745474764251275),(150,13356577748428913426506),(151,8043748786823534534702),(152,916151800548456154392152391734),(154,1392701),(155,1841989291971141638),(156,76171182126845790266327082),(157,139103993290959),(159,5755947163079718592544),(160,120410416078894),(161,7140032177226632345205983198953504),(162,8634062628076377161774),(163,14698537035),(165,12148170899),(167,12685058205),(168,15772000427),(169,15771984011),(170,15771983918),(171,10404368996933625331722),(173,12617924778),(174,64684246689392452439253131),(176,1540266),(177,1540274),(178,16980091037),(179,1458346),(181,1342130966025822218),(182,9150666050926625734753),(183,1360118426701742121),(185,13356496678136988680234),(188,1378131176279400466),(189,1342097980676988938),(190,11611234350),(191,11476754478),(193,12282388627),(195,50583642497050),(196,5973401625),(197,527426233476203905599208038538),(198,39881261968734418769221511954968076314),(199,1288047087694594062),(200,874050957662197947152369704974),(201,12987070831176561827872),(202,11611234443),(205,16980091053),(208,86871888822305),(209,86871888756769),(210,76171477202666982470254679),(211,86871620321313),(212,12684992669),(213,1035927981262946350),(214,1085496714423746606),(215,101167351931027),(216,128657021624367),(217,15772123275),(222,1135039063265132714),(223,70730241085246424063664266),(225,12214951982),(228,106393515609127175525621792),(229,132505043869767),(230,62476251402708054973642869016728633416),(231,826971452515142071626267508750),(232,222104838832168),(233,1085468127121170478),(234,9298240000220116664352),(239,355810211233259546),(240,13208413748962376736809),(241,1697298636805591089158),(245,100616455241875),(246,846776797584769175),(247,4464575986632948834335),(248,136901479964718),(249,72846414640353093813936174),(250,127004935774254),(251,623994323614131779301460934702),(253,896341132478276368659823550506),(254,846776797584769170),(255,127004801294382),(257,8523413684433464639535),(258,13355924651156800397354),(259,8670987648019867975726),(260,1392686),(262,1515701),(263,100617327837352),(264,100616723824797),(268,1918668573440794230794),(269,12416549031),(270,120410080772243),(271,9150666051479267893455),(272,1040432681274671254),(273,69521278336098899612852249),(274,940939006552516678362864033821),(275,15772000413),(276,58491143595847221928563082456961048608),(277,1044962121572868231),(278,1010190205475785587921978130463),(280,828762948294066311),(282,16980025522),(283,12147990675),(284,129206375235757),(286,3320540048901900681222),(287,16980091048),(288,318540521099832580475467690464295337975814),(289,11611021358),(290,9150643529629887086744),(291,9150666051479267237934),(292,1085496714423672977),(293,12684951709),(294,1035946124077326383),(295,1035928529676689455),(296,138550546153628),(297,1925166),(298,128654806958127),(299,1053959974777675823),(300,1053936882281431087),(301,871584749913219444982980206624),(302,129207784521867),(305,7342497225312352008637223834566662),(306,15772123182),(307,15772041355),(308,98967925956654),(309,6678442014745943933017),(310,554663031952622188590629380118),(312,15772041262),(313,129207784284206),(314,1053962723153567791),(315,123147517157401),(316,15772074123),(318,13893156939),(319,16980000925),(320,704545),(321,136901547188390),(325,100061396852759),(326,1360113478899417126),(327,1360113478899417102),(328,1360113478899384334),(329,1360112928808026126),(330,97318256042030),(331,594278924532515999272281759777),(332,37783396479484438313132064),(333,34155733464320174276730894),(334,11409866798),(338,4169428061659701960721),(339,12617769107),(340,4132304886632550826000),(341,12215206034),(342,16174653486),(343,23576673127319215200657418),(344,132503030800430),(345,5111763977948954719372634825564206),(346,132506923581613),(347,871582331249792817666055667744),(348,100617461899414),(349,8264934065427111280673),(350,16979959978),(351,126456052146222),(353,10134577198),(355,1117019165318111329),(356,37480648475195075696345126),(357,100616723579014),(358,1992482575180009390086),(360,1117019166459158711),(361,138554237534254),(362,127247486258674562610159647),(363,127008090284239),(364,136904835522726),(365,114861309292456182767509602),(367,1482922),(372,94018043166766),(373,23576710133417695275835402),(375,65894353195156653968973850),(376,69521278372140895468978206),(377,1342132619454013450),(378,123323420671536547729367072),(379,343),(380,1471370839831002661696587174852631725515597598475990327323),(383,14429708334),(385,100617327558790),(388,1396146674501828646),(389,1040445326933696657),(390,1396146674501730326),(391,1396146124410372118),(392,8670798477591716356242),(393,129205234229382),(394,1135039063265132683),(395,98967590617134),(396,1058466323318300818),(397,39881018329732619654267717923020816390),(399,5030631863352923613366808732680338),(406,8080218893171848118294),(407,111834272426507666664382483),(417,9298276029016866521177),(419,409845160357371918),(427,36574175471404191230189575),(430,14020088512495348850715),(431,8302025743848468324497),(435,8892389116448727556303),(441,616559126115789383344563994648),(450,8523382168583398432918),(452,58830784872486),(453,1135043461647253564),(455,14429708423),(456,2150160748464657939917601346150427),(457,8523219964218478682138),(459,279803768576604364068803043350),(460,1139532216457740321),(461,1062213909902309029321388539918),(474,9150666050929377599622),(475,2170354015201515107819704578990102),(476,1896135304252424214),(480,1121523315909517519),(481,8486434630092149047342),(482,111838108754749273594544146),(487,103371422700298189270614038),(488,5111736738432681950130636503375898),(499,121510599196879),(501,4665494005708967046321137626234912),(502,72544035606949261717733408),(503,35364179619045444489150503),(505,1040455773166624969),(506,123709286916303),(510,5111763978251555257802395288043544),(514,12765556771658379026443),(515,544997683828957216),(517,968387733029593223),(518,8080637727937260683286),(523,1080943080708104206),(524,579421831557904806560567574559),(529,68009751608732953795108895),(530,1058472921126330575),(535,544999334170386520),(540,74961001415156162498355282),(541,9150666047629633970208),(546,5111761499046967536030421218492446),(547,12766083761535063875610),(548,1135018167241547869),(549,131951059410991),(550,1040445319886348313),(556,454664764074847113837390175494599036100635),(557,1058472920455176375),(569,1837530776011939919),(578,1116976278861160472),(579,3724370105957280796572412520803682689225408584),(580,126458200178759),(588,846827157241300861125963472951),(589,986347148843302954),(590,56829162284100301369451494536578220087),(592,66526292402201),(594,109412145684615),(598,616555801459361739932842467463),(601,481935193277063238),(603,856757880895007686586643243027),(604,12684992558),(611,65894464019793466826588307),(617,8486326530504804843567),(621,53882311598165),(625,563016480385097788),(626,47834259308566),(628,69823804979453883109654575),(630,1085496717980573742),(631,131953543487632),(636,117661637206151),(639,1540279456911474758),(640,1540279456911474710),(641,968374537145081902),(642,1540278906820018198),(644,1085494518957285422),(647,2039904),(649,7505377983709173423876106913333298),(658,299608391316660265001536274438),(668,258938448241298791826545500775206501218662569782427654),(673,10551947481160811274251),(675,623989487689330235919275655198),(678,1085494518957006894),(680,127008760848519),(681,1035925232282550319),(683,126455045496879),(687,1121523315976249390),(689,13651032017341363142683),(690,1558296054712647754),(692,1040455773166034990),(693,1558295504352788506),(694,127005405274158),(695,8633846428353745231919),(707,76473229100791863664910486),(716,70730646913613844368941103),(717,8634062632473752592431),(719,123709756661965),(731,1085494515199189038),(733,8634062633025789911178),(735,7140032177226189398194071995605024),(737,8523413693780991590447),(738,1540350933690155030),(740,12765628834200420605963),(742,123623216985036756824997898),(745,117269752542751101043810383),(748,1747449987975569480),(750,571994192503022838055887429655),(751,1585320401323032608),(752,9150666051479267491886),(753,1040455772629164078),(755,8080642291466648051759),(766,74961665939292830409801760),(769,97316510761006),(783,113652235457531251960594505),(785,57494912166266088324436131545224568858),(789,891425031574052344718489616454),(790,129204227285038),(792,8892371075658583056529),(797,995357646566129743),(805,8154447287109207810198),(820,10671595673),(822,9150666047630171815968),(823,9150269673679834505239),(824,109412398870107956376723535),(826,1085496717980852429),(829,118211393020039),(841,1085496716839960746),(843,83571004678233),(844,563012083009773610),(864,856757873737670986537629917215),(879,123709756686493),(887,247715023680618510),(895,1974396),(896,424),(904,213856219643910),(908,213308745809960),(909,222652312666118),(910,224851335921670),(912,37783396411922746716946464),(913,3449143),(915,3514655),(921,3350807),(922,1013424829015400495),(925,3350811),(927,3383583),(928,27808651527870649867649046),(930,13893214406),(936,216059672625224),(937,76170591596771825752129568),(938,7785300018),(939,6288294709540321106910483858055195),(943,3186987),(944,1040450275608092807),(949,463901001343385614),(951,3547439),(954,168780672630856),(955,127008023109782),(959,3547447),(965,13577366650333239771184),(974,224306009833544),(975,10551929453568162258970),(985,3514703),(987,3187027),(989,2454411749009051610380375347691542),(992,1558295504688332826),(993,3514711),(995,15827770336038032629782),(997,13356005721448725102666),(1001,3514715),(1003,222108463186019),(1010,396364600662482975),(1013,1824024375511933004),(1016,1117019166458962054),(1017,3449191),(1018,3481959),(1024,3416427),(1026,3481963),(1035,1135030266030686301),(1037,58830449360938),(1038,72543592885088743304986653),(1039,138548934877277),(1040,3416435),(1041,3449203),(1042,129207314858123),(1043,1085496716705276043),(1044,1000367381845491118793814278184),(1045,27506272499040244306853919),(1049,981902930159788167),(1054,68727597662268),(1055,68727262249052),(1057,13960339527),(1059,420),(1061,463920795304517711),(1064,436899194788372509),(1065,13893034119),(1066,127007485247511),(1067,50033618034741),(1069,1080987069696835665),(1072,479159448337096243073358752232683485192224),(1075,8486511197880870289497),(1077,13651072556336153288754),(1083,1117015867252736089),(1087,12618036867212570648598),(1088,57181517660198),(1095,563016480452206679),(1098,129206173802669),(1099,128658296061990),(1100,108203325476540737525571663),(1103,9298240006267967348906),(1121,15100797081),(1148,916146359718113035518801985586),(1161,9298212975317508284491),(1188,118761685925959),(1190,11142342353119804121105),(1192,9150621011629736509529),(1193,871584749913088801011032358944),(1195,563013732679770189),(1198,119311441690777),(1202,13872496542763753201752),(1203,360331405596942367),(1208,66528238829624),(1211,846783329437295936797848035379),(1212,136901614207129),(1213,13872496542763753201720),(1214,103372308143979641864503318),(1215,486447589735653418),(1217,9150666051479267770566),(1221,131955220553809),(1223,3547423),(1225,11142297321521979711530),(1226,27506272508047993652527118),(1231,12618581872586470645785),(1232,1040450275608043655),(1234,53332488683552),(1235,1040440377856114857),(1240,123708951281809),(1241,14429905055),(1243,13577348635934796931113),(1247,121504357154906),(1248,123709622509772),(1250,132506184548448),(1251,1843312),(1253,59380809392170),(1257,12987070831177367224352),(1258,3514721),(1265,3099395317540793450536),(1267,563003285842837578),(1268,120960977658003),(1271,3481903),(1272,68727597629496),(1273,14765604954),(1275,15705358435),(1278,3449175),(1279,563003285842886688),(1280,100065759387671),(1282,463901001410535438),(1284,12987588814957059964960),(1285,8634112167667311427626),(1286,9150593984536427307062),(1287,30790016974870),(1288,3416445),(1290,213310893555784),(1293,481935743771099215),(1294,53332488618016),(1300,34155733468823776454246414),(1302,128658296438834),(1303,13208332673172088709158),(1306,15100797073),(1307,968389382498607239),(1308,17594266632214),(1312,14630445139),(1314,13208413754460270542886),(1315,1053929181136314398),(1316,1053968771675086944),(1317,7785431122),(1318,17594266599438),(1320,118211795427475),(1322,409871001766641678),(1323,563012083009585200),(1328,127007553347719),(1331,1053962173465280650),(1334,118208171581593),(1335,26391433527334),(1336,1053962723422486666),(1340,12987052816778924843040),(1343,8080110801832988901398),(1346,1918659564040838266886),(1347,32340684347767820887670790),(1348,1302551),(1351,544997684231733304),(1352,100615985488010),(1353,114363102060679),(1354,1666400589724663858),(1355,1630361895893024810),(1356,2072696),(1358,132505379938511),(1360,14020088509751603503133),(1363,563013732679901276),(1364,563003285104230429),(1365,65288746528713412862705809),(1366,120410953302163),(1368,1058466322848080019),(1369,563003285641101341),(1371,508960090113040416),(1376,563012083009683516),(1377,1135026959375073312),(1378,123709756268691),(1380,136351656902713),(1381,11208482951),(1385,8486470663288824971398),(1386,12987052816778589241376),(1391,13577366650333239574576),(1394,14429708426),(1398,10671513686),(1399,50583642456090),(1400,14698561741),(1402,544988887400505424),(1405,50033685356566),(1407,100617461899411),(1412,123709622419609),(1414,4612167953621134729247),(1416,29319698112917294823981070),(1421,29319698144468883111936022),(1424,12282224775),(1425,10671595665),(1427,1040449725517127830),(1429,2535553767730561038655995003420678),(1431,527426234951974958342899630214),(1432,32039412254177976394006534),(1434,1139539913509298381),(1435,87421443293329),(1436,13577312604388663763017),(1440,12987052816778052313120),(1442,936862529195171882),(1443,409868250168680467),(1444,4612194978516896579613),(1448,4612194984015663063088),(1450,113813010128967),(1451,120410483581133),(1456,86441553801710807428620317),(1458,9150593986729276547159),(1470,73752592536779443454320793),(1474,10551893420373029634070),(1478,26297235985448724523532298),(1482,14765744211),(1484,355810211233259542),(1485,13355966599),(1487,126035128903319905672847442),(1488,534855082268526168386226962446),(1492,9298240006267967471818),(1494,1842002487586930694),(1496,225331384385924658206408327174),(1501,132501755527201),(1502,7464550728467797728603775821422622),(1503,30830486416546749686562822),(1512,14020088512500718198876),(1515,203424886317172),(1518,563003285842821152),(1522,123624987840968476690931730),(1523,1040451924875534483),(1524,114905475416096),(1525,103371201177208931308200006),(1529,118207567044679),(1531,111230030490288337657126959),(1532,129207382007947),(1533,66196436765371994835517454),(1535,1396146123604934675),(1544,129207717552333),(1552,8634062632476034089098),(1554,121510733349021),(1560,1540278906014392339),(1563,1040450275608289415),(1565,8560329705974532849870),(1567,9335110971468507898056),(1568,87421443268753),(1569,10551929453568162258958),(1576,65288746528717261354746001),(1584,1044962122311327951),(1585,11437373169657520111647),(1588,118211460325511),(1590,9298240006267967594703),(1592,120410080870557),(1594,12322934001327489499150),(1595,129206576603275),(1598,129207382008015),(1599,7261360160768925175141195976376392),(1602,12987016787981905813536),(1604,13960339531),(1605,121510599155912),(1606,129206509478033),(1607,1058460275534569670),(1608,12322888955435275247623),(1610,13892198471),(1612,120960977641619),(1614,1040455772629557383),(1619,1080990919330308294),(1621,1121523315976560841),(1624,1540281106246066198),(1625,279803768576604378913216659487),(1626,13577920662914648899632),(1627,563016481123344475),(1628,1053962173465280683),(1632,100616052662425),(1636,1040455773166428295),(1637,972895730905047175),(1638,2914833287466285522969),(1639,12618117929806504124441),(1641,74960116147105199498666038),(1648,1116992771535577142),(1651,1824007878944710662),(1652,123709890822301),(1656,11437445227251558113302),(1659,1693422187489067096),(1661,10671562899),(1669,6288116497256650051988519800659990),(1670,15100797085),(1671,106390785351392678063595552),(1692,13208413754460539248678),(1693,14429708435),(1695,8855491084563197567006),(1696,98416425255046),(1697,14698537162),(1701,9298240005718076661856),(1703,8855419053355559501905),(1708,109412398870107956041179215),(1710,1135039063399309484),(1714,203423811911730),(1717,981902930159517831),(1719,299598718729367594470465421318),(1727,1040451924875952278),(1729,14161272979),(1730,139102919409821),(1731,13208922725544895512623),(1732,120410886193298),(1733,1657439569421631536),(1734,14698537099),(1735,963870386017198219),(1736,13892198475),(1744,108203325476540737525309487),(1745,12322906976431257542726),(1748,12617969311018801094687),(1749,123155906691105),(1755,113260301246479),(1756,23575750664013640577925126),(1757,164378196393990),(1763,132499272048727),(1764,10671562887),(1765,123155906789409),(1772,8523413693231168536710),(1773,428),(1777,1080977166776803345),(1786,65289410557456870878118033),(1791,118208171425926),(1797,1053968768856514614),(1799,2072672),(1816,8486322008206566809616),(1820,9298140884736309698590),(1825,1117015863091470423),(1831,7895918098815776399390),(1833,8892344068353730928655),(1839,1135030265493815389),(1843,8486430115495793778730),(1844,87421443252359),(1847,15772377295),(1848,9298086833846011830353),(1851,70730646931632093517660294),(1853,12282224787),(1856,13356577678601401155626),(1857,1302561),(1866,9298276032309361516649),(1867,1040451924674601105),(1870,12282224778),(1874,968375087236694151),(1876,9298240006267967209642),(1879,1058472370632253579),(1883,8265123242997524987979),(1888,69519064483545852848431127),(1899,1121523313157791913),(1903,118761685672083),(1908,9298240006267967193133),(1909,1837537373954220104),(1910,8855473083357954695207),(1914,106390084321065885076029457),(1924,1751930493697449994),(1927,15053002578592818323462),(1935,1823983689688825871),(1955,11812519982),(1959,432),(1963,7140032177226632345236223594078240),(1964,116010692018355),(1969,12987016787981905428497),(1971,9298140911124588765262),(1974,113259361722383),(1982,1062978718434410635),(1983,9335043388333549133969),(1986,7261716727097430492021553135042639),(1996,940910601039015841510602686524),(2004,9298212975316300472413),(2005,7464550728467797728579036809797680),(2015,12986944727088460570656),(2017,13208350699117684908079),(2028,74962256293718162583183510),(2031,9298240005716868702286),(2037,14905478146905801613352),(2042,28110587807869520008265734),(2044,1058459725509836934),(2045,8634085150470546735193),(2053,986407080079843475),(2061,8265069170115585171488),(2062,12322906976431257542670),(2067,1058466323519627465),(2072,132506587684998),(2074,1504313881341321230),(2078,1837521980254511180),(2084,416),(2085,12322780866295170981919),(2086,1058466323519627468),(2089,123155906756641),(2095,927828387811295254),(2097,544988887064903712),(2100,123151208546336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2517773 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ada103c1c3040d 0x3d3c4c784770062 0x376c3d981170fba 0xcc638181088063) (w 0x1f2c11783fb0785 0x246c49085f10d32 0x1c04402891d1232 0x78a199c5f505a6)) (q (w 0x2cc434c8ac104c2 0x146428884ab13ce 0x2f744ff858108fa 0x293406480db11ee) (w 0x78e0a68149089e 0x206c6dc85611ec5 0x1f7449c85f10236 0x28bc1874337822e))) (q (q (w 0x1f41fd81e913ce 0x2f74235847f08ca 0xf240d5822f066e 0x78c0c28a67074e) (w 0x3d3c3bf82bf089e 0x1c043fa81170fba 0x5340a485f505a6 0x3b7c0b1407d8666)) (q (w 0x14641b58c690012 0x27fc2c086f108d6 0x24b4499865d17ba 0x2f720f1c1171076) (w 0x382c46887cb1b22 0xafc0f1807d1196 0x17d41698701100a 0x1fdc315407d8666)))) (q (q (q (w 0x7a678482eb03c7 0x299c38883a703c5 0xf740f48a4d0236 0x24f449a8bdd13fe) (w 0x1f449788cd0126 0x113c3668149029a 0xb4c38087f5057e 0x23da03ec3330bea)) (q (w 0x1f6199807d019a 0xb9c0bc84010ee9 0x1f2c354851f0a36 0x382c468875310d6) (w 0xbe40a488cd1196 0x23a40c683eb096a 0xafc227833300fa 0x211c4118701100a))) (q (q (w 0x191203ec5f505a6 0x34fc523846b1912 0x22bc45b85471162 0x17d41698701100a) (w 0xcc4084800f00fa 0x5e65a3826280fb 0x244c2f880710102 0x24844998939120e)) (q (w 0x263c2fa82d3127a 0x20146ed87b31e9e 0x1d7c0bd418d8e02 0x163459c825f142a) (w 0x1c434c865d16a2 0x246448d8193190a 0x3d3c4c788fb123a 0x1ecc08b88130fba))))) (q (q (q (q (w 0x3f7c505417b9bb6 0x11dc0fd89348327 0x187463f41e38326 0x98417686b90432) (w 0x24047cc883f0be2 0xc423e88ff1fbe 0x45c41d85f505a6 0x16045ee87010fea)) (q (w 0x20413141e9829a 0x7a40498903126a 0x13d40668149029a 0x3d3c4c785f505a6) (w 0xaba049c701100a 0x5342b2850508a2 0x12d406f8c430292 0x78c04988e90c46))) (q (q (w 0x2f742c08de307ba 0x20140c682b702f6 0x263c3ee87c30fa6 0x45c6ed87010066) (w 0x17d422282d31e9e 0xce007833100fa 0x323406184ad062d 0x239a03ec62d02aa)) (q (w 0x372c6d5807d052e 0x3c47788eb20a6 0xcc45f819f0212 0x9a413587e480fb) (w 0x8c01383a70042 0x239c15f8e7714ce 0x23ac8298dab052e 0x22fc452807d11de)))) (q (q (q (w 0xcc0cf80190502 0x81a010c8ed001e 0x1c1401040238bea 0x199433189e2804f) (w 0x784162852f0a52 0x22447b8ac31396 0x1fd447788f113ee 0x199410c40338e02)) (q (w 0x7841628cb700ca 0x22447b88590066 0x1fd447788f113ee 0xab40f988eb0e02) (w 0x9c01088a511ea 0x1c2445f800f04a6 0x7cc6d588ed0042 0xce1298021055a))) (q (q (w 0xbd404085431759 0x22fc47388eb0112 0x3d3c4c788f711ea 0x9c45281170fba) (w 0x23b41298033001e 0x244c2f88178804f 0x1c0440289331272 0x1967a7898f0a86)) (q (w 0x860108709004d 0x22946ed80df0f8d 0x22fc47788eb11ce 0x3c01980210502) (w 0x144a013c2d10043 0x17428185190582 0x3e1455b85f10c32 0x1fd447d891f1232)))))) (q (q (q (q (q (w 0x23cc42388230e02 0x2d1c18d403382da 0x239c201820500e2 0x376c3d98f4f131e) (w 0x2c4798701100a 0x1484243405d82da 0xfb42018c8508ee 0x1f74203805d11fe)) (q (w 0x45c4798ddb0f66 0x100c038817880bb 0x263c02e8905022a 0x20146ed87b31e9e) (w 0x5b400588f30e02 0x3d445280338066 0x3ea4642405d8dc6 0x111401980719202))) (q (q (w 0x23cc08b87dd00ba 0x239c44c88f48067 0xcc14088f111de 0xce38087f511e6) (w 0x242201bc037121d 0xbe47d885d005e 0x1e742ec84b11435 0x2d045a3871d0e22)) (q (w 0x239c2018fbf0a86 0x3d3c4c78037005e 0x83a017c1170fba 0xc281812f0562) (w 0x393c178403783a6 0x5c0058037005e 0x23d400b8dab00c6 0x94c010800f0066)))) (q (q (q (w 0xecc52a4017804e 0x2d1c2a1826300ee 0x3adc47e81ef0502 0x245c49289291492) (w 0x201400b88ad1246 0x9c7a78701131e 0xb4a00bc00f04a6 0x17d447880278e06)) (q (w 0xe9c08d8240805f 0x76c0648389149a 0x83c19c8283063a 0x7c403f824303b2) (w 0x1f7468788f68067 0xce3818033022e 0x39dc107817f02cd 0xde42981f10486))) (q (q (w 0x23aa014c22f0051 0x17d401388f30066 0x177a019c8ef005e 0x291c71c88b70072) (w 0xcc3ee8805115e 0x1c0c08b8701005e 0xbe2fa802711e6 0xce00c80371b55)) (q (w 0x9c0198709005d 0x3c01080170bea 0x12dc5f2402191da 0x3efc1d7887f045a) (w 0x246c480890f08ee 0x1f747a7898f125a 0x376c3e987c30f66 0x5ec490402f822e))))) (q (q (q (q (w 0x33459c81e88067 0x13d44838fdf0326 0x19201bc1171026 0x11dc6ac84b30766) (w 0x1c0440285f1006e 0x45c3ee80710066 0x23fc01883d0806f 0xc62228033006e)) (q (w 0x64c16080291f31 0x1c42014c8f91ece 0x40742e98b470022 0x100c2598543190a) (w 0x208c0148477156e 0x263c3ee883b0f66 0x211c018802f0066 0x11147a781171bb6))) (q (q (w 0x8400788f30e06 0xa600b85f5004e 0x100c2f88c9104c5 0x5c3848028805f) (w 0x12d4201882a8053 0x23ac47388a5075e 0xc614088f111de 0x1ecc4028543005d)) (q (w 0x376c5a387010e4e 0x245c4928eb711fa 0xc401488ad1246 0x3c2fa80270042) (w 0x5a402b400f802e 0x2b437b8573032e 0x99415582df1eb2 0x5541398271020e)))) (q (q (q (w 0x860a0800e802f 0x70c01081bf14e1 0x3c2fa82ff002e 0x9e2c18186802f) (w 0xafc73b8b9b14cd 0xbfc00b802984a6 0x1c1421d402f801e 0x24e2018c2ff11d2)) (q (w 0x1262019c9370532 0x286c4f388170cd2 0x12d409880330806 0x50c114868711d6) (w 0x1f744fe88e90062 0x94c4238823022e 0x12d44bb403185fe 0xce47e83af10d6))) (q (q (w 0x231c4918917124a 0x211c4fe88230062 0x5c12988e9005e 0x39da017c00f05fe) (w 0xbfc15f8a67094a 0x23a454480788063 0xbfc129819f0062 0x175425a8438806f)) (q (w 0x23a401b8b650a42 0xbc0cf803111e2 0x3c00b82ff04a6 0x248c0198916806f) (w 0x211c4fe8823006e 0x23c40cf88bf0062 0x23a400b8253005e 0x269200bc00f05fe))))))) (q (q (q (q (q (q (w 0x32c1da402f90ee 0x5c0078b210222 0x3b443b8afa8063 0x245c485819d0192) (w 0x292a019c2ff058e 0x12d442586010d9e 0x249438085f10fea 0x242c49183af122e)) (q (w 0x13449488fd04a6 0x3c17f80310066 0x5e0078e83002e 0x20147fd8a9710cd) (w 0x33ec474870114fe 0xbfc0d58009045e 0xfec06480e91b1a 0xc6007819d1a86))) (q (q (w 0x15ec0188be91525 0x3c0ce80590ae6 0x1bec3848ea88063 0x3d6413981070ae6) (w 0x9c413282df0bea 0x29c2019c01702aa 0x5140e182e91b06 0xde0188033001e)) (q (w 0xdc00180051841 0x3c17f80310066 0x29c425589768063 0x29240e1822f0936) (w 0xebc49288c7028a 0x1f0c49188e911fa 0x8401982ff1bb6 0xa2010c031001e)))) (q (q (q (w 0x148c111402985fe 0xce0ce800e8063 0xb407282e90555 0x23a401880330192) (w 0xa417f8ddb0f86 0xb2019c00f0042 0x37240ce80c90062 0xa46ed80330f86)) (q (w 0x8400782ff11d2 0x3c0108028805b 0xf7426d85388053 0x1f4c07080d301b2) (w 0x13942598a1b0f66 0x212c4928ddb1492 0x245c4638023096a 0xa449188fd075e))) (q (q (w 0x5c3668021005a 0x3a0c00782ff11d2 0xb0c5484017801e 0x3e0078017033a) (w 0x5e0aa85bb05d1 0x862fa870705a5 0x58a011c707001d 0x8c06380210122)) (q (w 0x3c386800f0042 0x8e09a838a8043 0x229c4558d3f12fd 0x22fa014c8b1116e) (w 0x1c2c010402d9886 0x37c272400f801e 0x2fac5b28a0d096a 0x866ed87c311d2))))) (q (q (q (q (w 0xc645f8b6111d5 0xba2019ce8111e1 0xde2fb800f048e 0xe60ec81f50bc1) (w 0x17dc0be800f046a 0x9c41b5838b04e2 0xda026c16702c6 0x52c01c403782aa)) (q (w 0x17dc0be800f006e 0x23aa01bc04d02aa 0xb7c0ec4039827a 0xdc011804d857a) (w 0x7d414e402384a6 0x8e01b800f0046 0xfcc5568c8b13d1 0x1484390403785ae))) (q (q (w 0x15e47b88ed103e 0x14240ec823711ea 0xdac0be81550bee 0x231c2ca872080bb) (w 0x233c4688889141a 0x17602e88e880cb 0x178c17480370e1a 0x3c01181550bee)) (q (w 0x5541e38cb880e3 0x58c038870d00ba 0x76411a85e305d2 0x5542fb800f0a12) (w 0x32e202ec17d0046 0x1c60aa8f470c16 0x178c174814b00b9 0x8c007850903b2)))) (q (q (q (w 0x1760aa85f702fa 0x3c17485691841 0x1de0aa85f702fe 0x2aa4526845309c9) (w 0x24a449f890501be 0x1944468057116a 0x14240ec814f06d6 0x23a40be81550bee)) (q (w 0x12ac03b84c50e1a 0x8c0078a710e0a 0x1760aa805d02fe 0x19646884191181) (w 0xdac02e814f01e5 0x1c1428481d902c6 0x3c01181550bee 0x138c475405d82fa))) (q (q (w 0x239a03cc8f711da 0x229447888eb161a 0x52c2a682e880fb 0x8c2fb850903b2) (w 0x55402e817d001e 0x20658688ea80bb 0x1424174823703b1 0x372c6d581230ada)) (q (w 0x5f42fb805d0e1a 0x176011800f02aa 0x145c6e5805711d1 0x6b4276870d0c1a) (w 0x2b41b581d9044e 0x99416f82ab0162 0x16dc02688f504e2 0x22602e800f0046)))))) (q (q (q (q (q (w 0x6a4474870d00ad 0x23d41b581d9006e 0x5140b082df0556 0xde2fb85b7009a) (w 0xdac0ec81a901e5 0x16dc026816105be 0x14644a44037806e 0x1f603e88f680af)) (q (w 0x17400780370045 0x51404040378112 0x23dc45282b311ce 0x1c344788dcb1b56) (w 0x22401b819f0502 0x3c02e85b7009a 0x9c46340238046 0x28e406f85dd1112))) (q (q (w 0x25c011402791d2 0x397c0464023801e 0x1d1423583a50986 0x8d4307807108ce) (w 0x7640a582370e16 0x8c655817d0abe 0xde0aa85f7001e 0x1b841d283e71931)) (q (w 0x350c305845f081e 0xbf4106800f1e8e 0x764174814b02c6 0x8c655817d0abe) (w 0xbdc5f5404d801e 0x1b8202ec8e90a32 0xf1c026805d00e2 0xbf41068037074e)))) (q (q (q (w 0x764174814b02c6 0x8c0aa85f70abe 0x352a01bc17d001e 0x114c345404da07a) (w 0xfc38e804d11ce 0x13942808a390022 0x1f0c393802d0516 0xb608b88131bb6)) (q (w 0x10a40168bbd1159 0x3c30b8633074a 0xb608b88130046 0x23a40168c3b0dc1) (w 0x23cc00b84ab0986 0x8d404a817f14e2 0x58c17e820d0e16 0x157c0ec82e90296))) (q (q (w 0x5f400780230bee 0x1ca016c155006e 0x20746a78519027a 0x8bc01481f7143a) (w 0x4f46a7403f82aa 0x7dc01f8027143a 0xdc01688170052 0x8bc3858237111a)) (q (w 0x764174814b046a 0x8c0aa85f70abe 0xca016c17d001e 0x2dc27288050d42) (w 0x130c05980c90e02 0x8d411788f31d2e 0x52c0b182fb06d6 0x5542fb855f03b2))))) (q (q (q (q (w 0xde0be800f0046 0x223401b8039004d 0x1c2c11b84ef114a 0xba40a5801d11d2) (w 0xe9c0be855f03b2 0x8c01682950c2a 0x9e00781550bee 0x24746d1860310b5)) (q (w 0x204c7d589351206 0x376c08b81f70f66 0x5c3858155053e 0x185c1d380271bb2) (w 0xb414a86110c2a 0x5fc174814b046a 0x5542fb855f03b2 0x5e0be800f0046))) (q (q (w 0x246c490878b1239 0x19406f84e5096a 0xe9c08b80291026 0x1dc474829f0c2e) (w 0x15a42b686110c2a 0x1c0c00281ff0bc6 0x17dc117800f0046 0x8dc6e5402782aa)) (q (w 0x17dc2af81d90e16 0x8c0be800f02aa 0x82401382e9002e 0xb5c1e38ca6802f) (w 0x8c3848016804f 0x7b200bc00f012e 0x75c0be819d0972 0x3c00b82ff00c2)))) (q (q (q (w 0x3f0a007c00f012e 0x234449989391d2a 0xc247608a0e802f 0x399a011c8470e46) (w 0x8bc014c00f1cde 0x22344288e0e805b 0x3c0b288a511d6 0x25745648022806f)) (q (w 0x3b7c56988bf166a 0x2b416085f5001e 0x148416a4023800a 0xe647488f5117e) (w 0x3d64011803f91da 0x2294423816305ba 0x79452283a71362 0x23bc47a88bf1cce))) (q (q (w 0xdc38087f5045e 0x8e479800f005a 0x66c12c8d8d1ccd 0x192c020402d845e) (w 0x43410e857315e2 0xb0416e8f59015a 0x8bc016870702c6 0x166c7bf8dca805b)) (q (w 0x67c00c83990e0e 0x3c40b9402d805a 0x67c0b88dca8083 0x9641378041009b) (w 0x58c16e80a9000e 0x200401680370e0e 0x8bc00780232092 0x38c44a688a48047)))))))) (q (q (q (q (q (q (q (w 0x1c0453789ef1dda 0x8bc011800f0896 0x17d46368e668047 0x414542402d801e) (w 0x25ec1ec832905d6 0x1bc52282a1085e 0x7944c986b306ae 0x22fc47b88eb0ed6)) (q (w 0x45c41688ef11ea 0x23cc38087f513de 0xde4528e67089e 0x2164020c1251119) (w 0x253411288ed0096 0x23dc475803901be 0x1f0c42388a511ea 0x41245088ddb0fa6))) (q (q (w 0x67c007870113de 0x399c45f82810032 0xb401b88f3001e 0x3c0a881d90416) (w 0x1a64477402d845e 0x1fd447888f3002e 0x8bc007802d0e02 0x29c0c740178046)) (q (w 0x181464a868a8047 0x23d445f861903ca 0x1fd408b881311de 0x194c32d88f30e02) (w 0x8c526402d9cce 0x194c32d80c48047 0x23bc45f8023050a 0x376c39388a50c7e)))) (q (q (q (w 0x17d401681171026 0x23c2016c017001e 0x23bc47a88bf1b42 0x23cc38087f50073) (w 0x7a016c00f005a 0xc3c44086a30e0e 0x23d406f81e50c32 0x45c41688a511de)) (q (w 0x7e00788470e46 0xb447988bf0502 0xb0444f815a80bb 0xe406f81e5061e) (w 0x1fd42fa88a511de 0x211c39188f30e02 0x1740168281117e 0x1c0c00bc00f002e))) (q (q (w 0xc9c1b982ee805b 0xb141848757064a 0x29bc15182a103a2 0x211c391870113de) (w 0x3ba40b5405d83ca 0x3c7c3b1805d045e 0x23ac5d483fb168e 0x36dc0378c6d191a)) (q (w 0x23bc152802310b2 0x376c393863f0bea 0x18645288bf00bb 0x19c416287b90789) (w 0x37c1758a870e3a 0x8ec1db832f01b6 0x1a641c4861b0c3a 0x23c46c389f703ca))))) (q (q (q (q (w 0x1c043fa88ef11ee 0x208440088bf00cb 0x23cc03088a52092 0x5e00b800f005a) (w 0x29bc0b78f1f1fd5 0x79438089ef0ed6 0xb41178166805b 0xc3c16082cf058a)) (q (w 0x1c8c47781e518c6 0x22fc14080df108e 0xb647988a5001e 0x5940434017802e) (w 0xb1435b8a2c80c3 0xedc19780db150e 0x79431083890592 0x23d445f88f11b0e))) (q (q (w 0x1c043fa88a511de 0x5a038c8471046 0x1c9c01140738e0a 0x33447640239bb6) (w 0x1de0c2870d11d6 0x3f452888270011 0x20656488590816 0x39bc04080770619)) (q (w 0x18fc01180690cea 0x3c423872303ca 0x37c6e383b880ef 0x36dc737807711d2) (w 0x23dc42385f5002e 0x3c31f802300e6 0x22fc45288ef11ea 0xb14194830880ef)))) (q (q (q (w 0x1c6c0f081d08103 0x36c11d82330be2 0x29343b58023065e 0x20441187010fea) (w 0x21e423872303ca 0x1fec3db8ce70979 0x13441f186270fee 0xc1c4f886d50eaa)) (q (w 0x45c41681dd060a 0x1b52044c0db0d66 0xa4c543832b042a 0x20604480810522) (w 0x23642c81cb112d 0x79404380691b6e 0x21e00788ef11ea 0x46c33280431509))) (q (q (w 0x10e3b589cb1036 0x3fd2043c0871149 0xb9441e86ed086e 0xe22048c0a5059a) (w 0x4a404881e7002a 0x376c3938a4d031e 0x211c41186ab1076 0x20b438087f50c3e)) (q (w 0x3bac41e4091822e 0xb3438e88c705ca 0x24403a806f0e1a 0x232c355861f014a) (w 0x234470588cf19c2 0x21c46488a10262 0x211c41687f51046 0x3c03b81170e02)))))) (q (q (q (q (q (w 0x43a039c073002e 0x119c2358e53092e 0x10a03bc00f1cde 0x12ac5254043950e) (w 0x5c38480728127 0x84c12f82a880e7 0x8204bca050ed6 0x1c347378467074e)) (q (w 0x25c03d88e7092e 0x643438bbb00fe 0x1c8c18782c5061a 0x79414080df108e) (w 0x1c24052c8bf001e 0x29e477801700e6 0x1a1c5dd807f012d 0x1a404688e680ff))) (q (q (w 0xc3c162807f00f6 0x22fc06f81e5061a 0x3c42387230502 0x1cc00b80a711de) (w 0x8bc16f4017914a 0x2cd42058ac880e7 0x52c73380090612 0x8d411781530582)) (q (w 0x1c8c00b85f505be 0x23600781e5108e 0x234474801f11e5 0x23ca00fc70311de) (w 0x2360ee8a6f0546 0x8bc0078029006d 0x23ca01bc01705be 0x8bc046803700ba)))) (q (q (q (w 0x3c00b801f05be 0x1c200fc8bf114a 0x19201bc6e30e06 0x1c044238823100a) (w 0x22fc452803711e6 0x29ba00fc00f003e 0x27bc147403783ca 0x1c2400f405d8e02)) (q (w 0x1146dd816a80cb 0x345a38d6e808b 0x39bc37688eb04c2 0x20ec47a8db70d66) (w 0x1c8c38089ef022e 0x8c0378075108e 0x3c01b863f11ee 0x194c32c865b07f6))) (q (q (w 0x360078037045e 0x23ac386829911d9 0x23dc34388f50052 0x7c032800d050a) (w 0x8c2fa801705c2 0x36007863f11de 0xda011c0d517fd 0x34452402980e6)) (q (w 0x3645f801f0e0a 0xde14380231e3d 0x3400f8709010d 0xa4477400d917e) (w 0x7e00b88bf001e 0x1c343c282770669 0x318c109807f006e 0x29442386cd0e46))))) (q (q (q (q (w 0xb8400788ef03ca 0x5c00688bf0502 0x10a014c01f114a 0x23c447b807f0022) (w 0x8c10989f7112e 0xa0447781e518c6 0x229400788470e46 0x5c170801f0052)) (q (w 0x46382800d117e 0x36008802d0019 0x324474877711cd 0x263c03d8a390f3e) (w 0x82c11f40179e9e 0xb0411783b702b6 0x7e7a7877f061e 0x7c0468feb0519))) (q (q (w 0xc3c1868f1f05c6 0x3d3c3b7877f0046 0x204c6c58b44803f 0xca454c4023822e) (w 0x1bc54282c5141e 0x3c0ee818500ea 0x13641ec83ee8053 0x30c450785010eaa)) (q (w 0x197c01480a10146 0xa1c14480230cc2 0x3c6ed87c3003e 0x9c47488f3030a) (w 0x3c00680170bee 0x8e03d88e6803f 0x3c011801f11e1 0x28e43cf8854803f)))) (q (q (q (w 0x7a014cf4f131e 0x15ec4f9401f8e0a 0x321455b804907f6 0x23cc38388ed18ea) (w 0x1ecc08b87dd11ce 0x3d3c4c7818f1bb6 0x293406f88e9004e 0x3400f87050bee)) (q (w 0x195a00fc8bf114a 0x1c62016c42102a6 0xa8c1508829058a 0x1abc2588472806f) (w 0xa4417983070d1e 0x1d8c2f9803700ba 0x339c784871d0fda 0x21cc2c388eb0a86))) (q (q (w 0x32406a80db1046 0x3334409876f131e 0x3d3c526884703be 0x18fc2fc800f022e) (w 0x1c1447988e7114a 0xde006801f11ea 0x1f74707898b15a9 0xdc4748c430e7e)) (q (w 0x8c38288a511ea 0xde381800f114a 0x1c0c021c0990489 0xdc006801f084a) (w 0x19606f8a4c8093 0x17e409d87070bf9 0xdc006801f089e 0x7e02488e90e06))))))) (q (q (q (q (q (q (w 0x22fa01bc06511d1 0x54c7be401f803e 0x8e400485751aba 0x26841c2803d082a) (w 0x32406788730a96 0x75201ec037149a 0x23b201ec03d0e16 0x10546088c71027e)) (q (w 0x23cc4398385073e 0x32406788f711ce 0x3400f8037149a 0x14442f980928093) (w 0x1acc67385450fda 0x23d443988eb03aa 0x36c0c788e911ee 0x263c06480cf01be))) (q (q (w 0x17e40248f4f149a 0x3400f803d0c7e 0x97c022403d914a 0x1dbc022c2910526) (w 0x26c06f80db0112 0x239c0ef905f1e9e 0x17e400788f511ee 0xf438486870c7e)) (q (w 0xf6452800d003e 0x229401e8023001d 0x259c23b850e807b 0x21cc2a58515074e) (w 0x310c474800f11e6 0x3240678ddb0e4e 0x3c6db88e7149a 0x2d42b781fc8093)))) (q (q (q (w 0x7040ba8177017e 0xdac2bd815f111a 0x21cc5fb838b17a2 0x23dc47a88f111e6) (w 0x45c41d881300cb 0x1c9c0c78a4d019e 0x8c473800f1bb6 0x3c01e801f0092)) (q (w 0x23c435980808093 0x45c416877f11ea 0x36c06a8f4f0ede 0x1ce28c8ba080e3) (w 0x1a1c2fc807111ed 0x2934007818f0e12 0x8c6ed87271886 0x3c00f800d0092))) (q (q (w 0x112011c8a5007a 0x17bc25586af060e 0x63c4748027164e 0x32406a80df01b6) (w 0x2934393876f1046 0x3c6ed8f4f108e 0x15941c885de807b 0x1162c0851b0e82)) (q (w 0xda01ec63f0079 0xde01e85f7004e 0x8c212801d0085 0x19c287403d801a) (w 0x71c020404391d6 0x17f442c80310096 0x1f0c393844f11ea 0x1a422780431bb6))))) (q (q (q (q (w 0xf44748031801e 0x3c00b81851cde 0x3401180370bf2 0xc3410b868c8083) (w 0x19241448285076e 0x350c47883fb0cba 0x3d3c3bf844f0086 0x412440081171026)) (q (w 0xa241db4043801e 0x23d432e89b70c92 0x200408b881311e2 0x51c0184049a092) (w 0x23cc00780430092 0x9c00b88e9030a 0x3c01b80410bee 0x7c01188f70bf2))) (q (q (w 0x4145df4017801a 0x9b40108b6507b2 0x2574242402191d2 0x2a742f78c8f1496) (w 0xff425584e109d2 0xb5c3848b271ad6 0x37c4748367078e 0x3c52680c9019e)) (q (w 0x3400f8023002e 0x23a45208504804f 0x1dc737803d074e 0xa43e189d5030a) (w 0x7c01180171bb6 0x3c0138069001a 0x24841a18cb0803f 0xa625a8044804f)))) (q (q (q (w 0x37c47a832d11d9 0x3c2fb85c311d2 0x82018c70d0e12 0x1bc47480df089e) (w 0x2934018870d00ea 0x37c00b87090bf2 0x7c2fb85c311d2 0x2294007800d0046)) (q (w 0x7e2359034802f 0x29e200bc017117d 0x231c506906301f6 0x8667088cf11d2) (w 0x24642857b17f1 0x131423b8c370322 0xf54787402397f6 0x161c446855b026e))) (q (q (w 0x2c4400a83fb1b0a 0x141c1cb8a291966 0x2fec25f80230a32 0x1c0c2fc800f08ee) (w 0xc7c115402391d2 0xc0c1008103186e 0x1ec01140318306 0x23cc47388ed001e)) (q (w 0x8e00b87030876 0x1c9c3d9845911d5 0x376c1c98ab7143a 0x5c47688e708ee) (w 0x2fca011c8f30046 0x2e6455b89670192 0x9ec6ae403788ee 0x2fe40a9802d02c2)))))) (q (q (q (q (q (w 0x80416c822a805b 0xf42f38008807b 0x1ec14d403d801e 0x23cc476800f11ce) (w 0x1c3c016803d11d2 0x3b5a01ec0170046 0xf40ea4041867a 0x80409340238046)) (q (w 0x3c01885e70012 0xf6383802d0e16 0x5440de8bd702cd 0x71c15c8c5103b2) (w 0x34441188731612 0x105c35988470192 0x239c6db88f51732 0x23a4383800f11ee))) (q (q (w 0x5c01e8c110e16 0x5440ec403d8046 0xc8c0b3820d03f2 0x17bc18a4043863a) (w 0x10c16080310d56 0x1acc42380c91046 0x3c47b88f520be 0x5c011870b0e0e)) (q (w 0x17cc2e687ee8063 0x23d4475888f0a86 0x1c9c47b88e71b6e 0xf401888e91bb6) (w 0x3c01187070e16 0x8e45285f90c7e 0x23cc473803711d9 0xf63838031801e)))) (q (q (q (w 0x21cc2ab81c70265 0x146419281130642 0x105c064896512f6 0x36dc47a905f0d66) (w 0x23bc47988f711ce 0x1c2c01e8117105a 0x8c00780170062 0x23b414d88e88063)) (q (w 0xf647988e71b6e 0x1163858031001e 0x77c0f780d70115 0x23d4474905f0912) (w 0x1ecc47788e71b6e 0xc402280499bb6 0x2294011863f001e 0x23b401b803c8047))) (q (q (w 0xc6479800f11ce 0x1c1c01840378e16 0x5dc2b78160807b 0x15ec0af888d038a) (w 0x23dc1c58bd106d6 0x105c08b883b007a 0x36dc47888f503be 0xc4011800f11ce)) (q (w 0x2445254023806e 0x229401188f28063 0x35fa01bc7090047 0x10c1608a950956) (w 0x14840e68a78807b 0x23ac5a0803d11d2 0x275441688230192 0x45c4238b990532))))) (q (q (q (q (w 0x23d447b86b31bb6 0x1a1c31f85f911da 0x1ca01ec00f0e0a 0x23ac56184030b02) (w 0x190c149404591ee 0x540098aa12096 0x2401d871d02ae 0x3324022855d04ea)) (q (w 0x45c41d8ddb0f66 0x2e640ef809b0192 0x23c403d8f4f0ede 0x3082009c73b11ee) (w 0x1f42e682750076 0xbd4359801311d2 0x17dc47688f511ee 0x1ec6ed89d50e4e))) (q (q (w 0x8c3828037007a 0x8c386800f002e 0x27404f87548027 0x4e00988e6802b) (w 0x1ccc4b8853301c5 0x2c11882f5064a 0x13d4386903111da 0xc0431f82b50092)) (q (w 0x23d435980150bea 0x27544738b990192 0x27dc018400b9bb6 0x1bfc359800b11e2) (w 0xc046db88ef11ea 0x4c0078023002e 0x582005c8a5006e 0x8847fc8311112a)))) (q (q (q (w 0x21cc19f81af0506 0x32401288e901a2 0x23b43818853149a 0x21447540138e16) (w 0x744748e6f002b 0x113c2fc801300de 0x4e38588ed001e 0x93c47480c90051)) (q (w 0x245ee83dd049a 0x31b418a88eb1586 0x3c47680130bea 0x1c2c384863f089e) (w 0x23dc6ed89d50fa6 0x5c00588530e06 0xf0401288ec8027 0x23ac1a3888c8047))) (q (q (w 0x240ca8d8d0422 0x21cc19f81af0442 0x32401188e901a2 0x8e0208853149a) (w 0x3c6c6830304a9 0x1c2c4768015004b 0x8c037801d11d2 0x214c227800f0bf2)) (q (w 0xb042b188ea802b 0x63c06484d305b6 0x20ec6ed8727149a 0x20044238823022e) (w 0x2d5456f4023a092 0x8c1448285112e 0x23bc4fb83fb0d32 0x3c4798015025a))))))))) (q (q (q (q (q (q (q (w 0x200408b881310a6 0x1c2447888f72092 0x1c0c00b800b0026 0x17bc1608d648027) (w 0x567ec8043164e 0x4ec63e80830e1d 0x275412d40298836 0x339c3eb40319bb6)) (q (w 0x23d447b88eb111e 0xa40188707006f 0x63c00a88e901ba 0x293439388230192) (w 0x17e40098ddb108e 0x5600580170c7e 0x1c1c24a8037088d 0x18fc12d88eb10b2))) (q (q (w 0xa46ed89d50fa6 0x1d4034845b11d2 0x17e4009800f002a 0xb3200ac00b002e) (w 0x23dc1c58a9510ae 0x37425a814d0e0e 0x23d447488eb0bfa 0x1c9c0c7809b089e)) (q (w 0x211c4118a4d1bb6 0x1f02018c301004a 0xe9c1fd84e5030a 0x12d424a89b108ca) (w 0x23a447585fd10b2 0x946ed87d3089e 0x327410f803100d2 0x3c2fc80150bee)))) (q (q (q (w 0x5600980170016 0x31b463e86e3137d 0x107c12e40318aba 0x3c1268008806f) (w 0x21cc07384d28077 0x23ac00484b5199e 0x1f0c00788f511d2 0xc401d83031bb6)) (q (w 0xc62fa803702da 0x12fc8138c3f18d9 0x13e451b8ccb1066 0x8a018c5f50062) (w 0x23dc09080330512 0x27dc4768d390e0e 0x23d447888ef11e6 0x412440088470fe6))) (q (q (w 0x54018800f02da 0x8e00b800b0026 0x2a3c0ed83251d49 0x23c447788f31a72) (w 0x13e4665851911ea 0x211c3f980310046 0x4c00b800b002a 0xd9c05e88e8802b)) (q (w 0x23dc476829911d6 0x275431f868711ea 0x274c49f40239bb6 0x8a018c929123e) (w 0x23da011c70d0e0a 0x185c019c8f519ee 0x1c1416b8c610a32 0x45c41680230bee))))) (q (q (q (q (w 0x9438685fc806f 0x32742fc844f11d2 0x5c01b80230bee 0x8e00580150026) (w 0x9346c6867b0011 0x20cc38687f0806f 0x8c00a800f006e 0xde00b800b0026)) (q (w 0xdc38684f90fe1 0x2c00b80150046 0x86c18e400b8026 0x5440048ab103d6) (w 0x4e6c683030596 0x8f2005c00b1149 0x11c1d88d89012a 0x11dc63a896707f6))) (q (q (w 0x646e588ed02b2 0x1c2c00ac55d0502 0x3c3778ddb0f66 0x5e005828101be) (w 0x1aa426c84731329 0x1c6c38e87ed0be6 0x53441184e50762 0x211c25a8afb0292)) (q (w 0x36dc00b88eb0dde 0xa0406f800f11ce 0x22fc479863f0016 0x545c240178bf2) (w 0x1c9c4738db711e6 0x37c00acddb0f66 0x3c0058281117e 0x17b400f85748047)))) (q (q (q (w 0x21cc4468b090b46 0x23dc5c284a106ba 0x3c4738db711ea 0x1ecc39380df033e) (w 0xa0408b883b1bb6 0x8c60887070016 0xfa00fc017117e 0x11bc5c640238032)) (q (w 0x12dc0a6899509ca 0x23ac5c2851d096a 0x36dc47a88f30772 0x1f0c39380df11ce) (w 0xde4238ddb0fa6 0xa0445f8019003e 0x5e00b800f0016 0x1c1c6e5806120a5))) (q (q (w 0x7e0058019033e 0x3c005870b0029 0x2c14088bf01be 0x2e1425080648077) (w 0x37c47388f5003e 0x204c6ed8727117e 0x2c14081171076 0xee00b803b001e)) (q (w 0x5c140870300f9 0xec01b803b0016 0x2c14088bf0032 0x11b457a4017801e) (w 0x15cc3fc857b0ea2 0xcac25584af0c4e 0x27c46d4803307b6 0x1c3447685210fca)))))) (q (q (q (q (q (w 0x1f0c416870911ea 0x7c47b8ddb022e 0x17e4005828111ce 0x1c3401140338d0e) (w 0x5c01988470e12 0x159200bc00b117e 0x2e345d881cf0862 0x5c00640338762)) (q (w 0x13ec31d8574802f 0x262c63a896707f6 0x36dc473801511da 0xa046ed87b311e6) (w 0x2a541cd8d88802b 0x6412882c10306 0xa0442388231bb6 0xd745c280c90572))) (q (q (w 0x684446870b11ea 0x20ec6ed8727001e 0x2c00f88f7022e 0xe9c4d3824a806f) (w 0xfec160904b02c6 0x23d42558575152a 0xdc38586df0b46 0x211c3d98823002a)) (q (w 0x239c6db88f71bb6 0x5c00f800f0016 0x73c28d86c0802b 0x239c140898b0176) (w 0x37457d403791e6 0x255c3f6871b0fd6 0x2c34359888f0be6 0x1c2c47a870711ee)))) (q (q (q (w 0x12dc202803711da 0x36dc47988eb096a 0x1ecc39385f911ce 0x3c6ed87d30f86) (w 0x5600580150502 0x159201bc33f0505 0xec40198b2b09ae 0x1ecc57d84e507b2)) (q (w 0xce25a8ddb0fa6 0x83c0a881951841 0x92c10881630306 0x1c346e590530c62) (w 0xae40ec403b8032 0xcc47880c90492 0x414c47b8631161a 0x101438285f91b96))) (q (q (w 0x239c39384b7096a 0x376c3e187d311d6 0x1c345dd803b0502 0x3c00a88e700f6) (w 0x23a00ac0170016 0x239c03d811907f6 0x5c140801911de 0xce00780150016)) (q (w 0xcfc01b85570265 0x212c47a80c90a32 0x414c47581ef10fe 0x1f0c0cf88ef11ce) (w 0x23d201dc2811bb6 0x1c2c47588ef03de 0x5401982810076 0x239c007800b002e))))) (q (q (q (q (w 0x5e1858c70802b 0x15cc26180590315 0x36340cf8c25074a 0xce8298dcb1b56) (w 0x17dc0198cab0e1d 0x5400b841b081e 0x2c6e5801f1b56 0x31b442980248077)) (q (w 0x5401d85f5001a 0x15ec553403b803e 0xa41af86b311e2 0x23cc3858b0911ea) (w 0x167c47b81a10346 0x7c00a800b0076 0x241e589828053 0x17dc12b81b10742))) (q (q (w 0x1b7c2d185750836 0x6400780290e16 0xec00a8d8d0016 0x3427c80248053) (w 0x7c01485f518da 0x7e00a800b0032 0x2c00c80ab0631 0x1b8431a81d88053)) (q (w 0xb040b18979029e 0x17bc35486af0d62 0x6c36e860e8077 0x208c0cf82270076) (w 0x12d427283a7108e 0x9f42b5401b8502 0x80a01dcddb0fa6 0xe9c00d85f700aa)))) (q (q (q (w 0x37c6d484e50a32 0x372c6d58015117e 0x1f0c47584b520a6 0x2c140800f1bb6) (w 0x304026401b803e 0x92c004805100a6 0x214c020833f035e 0x372c6d580150036)) (q (w 0x211a00dc00b20a6 0x6cc00440238046 0x372c38781650002 0x1442d9812a807b) (w 0x372c6d580010012 0x23b2000c85320a6 0x447b8bd10b02 0x8c429803d11e2))) (q (q (w 0x23d447981171076 0x7c00588eb0036 0x162c577401b802a 0x23dc44684b5027a) (w 0x1c1c00f828111d6 0x1cd4230403d8016 0x59c117864f00ba 0x208c2f786af0582)) (q (w 0x60405c85f7108e 0x12d427283a70076 0x22fc06f800f11d6 0x54385801f0502) (w 0x2df201dc01b0016 0x12541fa81a7165e 0x108c67480c90a32 0xe9c1df84e509fe))))))) (q (q (q (q (q (q (w 0x376c3e18015033e 0xfe0058281096a 0x76435782c1134d 0x7e40ec40418bde) (w 0x1b1c01f80410c2a 0x1c1c18981a9029e 0x208c00c84f90e16 0xec47584b5108e)) (q (w 0x5400f801b007a 0x5d2020c00b0502 0x1b1436384f1029e 0x67c1df803f19d2) (w 0x2c00a870b0e0e 0x1042fb88eb0172 0x6c01e870b003e 0x2c00c801509f2))) (q (q (w 0x36006801b8076 0x155c2a980530575 0xcfc01b81af0012 0x54007800d10a6) (w 0x414c6e58dab0036 0xb4400640378016 0x3601b801b002a 0x125401bc8430845)) (q (w 0x11ac01b403b8502 0x23ac01d844b196a 0x204c00a800d0e16 0xa04007801b022e) (w 0x183a006c01f0016 0x17dc019862f077e 0x2eec00b8029081e 0x2c6e5800d002a)))) (q (q (q (w 0x5c3848022802f 0x76200dc00b001a 0x924413800915fe 0x149200fd0531b96) (w 0x139461884ff01ba 0x16244218ddb0f86 0x1f4c2e48b9f0b0a 0xa0425a8ddb2092)) (q (w 0x23c400088f70d66 0x23ac00d8631003e 0x298438488f5002e 0x3400a8bbb092e) (w 0x44000c00b20a6 0x2d46fa4011801a 0xc64019904d01ce 0x125c00c8b57004a))) (q (q (w 0x372c0068bbb20a6 0x2c00a801110a6 0x7642638aaa802f 0xc0c0a780e7016a) (w 0x3abc12483130012 0xb0413f88f68037 0x23c4524886b111e 0x18c00b88eb0036)) (q (w 0x211c411870911ea 0x4477801110a6 0xa0400c8dcb20a6 0x2c0068bbb002a) (w 0x6452800d0e1a 0x2e47381c911d9 0xaac1178f6d00b9 0x35040ce400d8896))))) (q (q (q (q (w 0x262c2918b1a8023 0x23b424488731402 0x2c479401589ea 0x23cc5f3800a802f) (w 0x246ed89d51646 0x66000838f04f2 0x2447982750015 0x2e6ed89d5001e)) (q (w 0x7542bc850b0405 0x1c2fb82ab009e 0x1c0c007800b033a 0x64000838f1646) (w 0x2d24476400b91d2 0x406a00cc8e711ee 0x400488f31882 0x362408e89268037))) (q (q (w 0x1544446864f0032 0x67473482ab036e 0x9e400d80050332 0x2c27a87030002) (w 0x2413a81d48033 0x5740cc401b801e 0x1c0c00d401f833a 0x2c27a801f0032)) (q (w 0x75c12c400b8002 0x6e12a82ab05ba 0x17dc00585510339 0x37fa005c0010032) (w 0x41a200cc00104f2 0x400c87610a32 0x33ec80d88f28047 0x752014c0010012)))) (q (q (q (w 0x154432780339b12 0xa400282ab033a 0x413c802311d2 0x8e005885b0e06) (w 0x4007801104a9 0xa4003800c8053 0x8e011800b001e 0x2c01180050019)) (q (w 0x54474400b801e 0x566208d3b001b 0x36734838f0019 0x413c80150012) (w 0x262c50e40238016 0x8bc02781390892 0x5400482ab1646 0x2c01187030002))) (q (q (w 0x360058001001a 0x4200ac22f023d 0x8bc1558167000e 0x112c0058001023e) (w 0xaaa003c00f001a 0x1c002844b002a 0x1e007800b001a 0xd40b3804f0065)) (q (w 0x1c0c00489b3033a 0x39ec5908001000e 0x3302003c0070002 0x3d8c42e400b8376) (w 0x23cc27284b5122e 0x80c4ea8817074e 0x363c2fb8ddb036a 0x6646c6801f0192)))))) (q (q (q (q (q (w 0x23a4004819d04f2 0x1c381800f003a 0x624559400d8002 0x2c8c620888d10e6) (w 0x15ec63e88ea8023 0xac7b18ef511e2 0x204c6ed89d510b2 0x11344d24015822e)) (q (w 0x2c8c620881f10e6 0x23cc47b88ed002a 0x1c381800f001a 0x193c155400d8002) (w 0x2b2c23486150bee 0x400680050796 0x15c561400d800e 0x9e46c6889700b2))) (q (q (w 0x22fc00481e5033a 0x3c00ec8ed11de 0x1c0c00680070002 0x7c225805e801b) (w 0x23b400482791b1a 0x1c0c00688f311ee 0x360038001001e 0x52011c1950b31)) (q (w 0x23cc47b88ed0022 0x3c69d88e90e06 0x36000800d000e 0x21cc2918a7f133d) (w 0x23b46ed87c31402 0xe3c07588e9117e 0x36000800d033a 0x21ca008c0130049)))) (q (q (q (w 0x3bd429188590016 0x23dc47688eb1586 0x376c4ea88e911e6 0x1c0c42980111366) (w 0x1e00680070002 0x2e0cf81990001 0x254c4764007800e 0x376c2bd80ef13aa)) (q (w 0x13c6c48575033a 0x1c00080090556 0x2adc5368696801b 0x23cc476801711ea) (w 0x376c4ea800111ce 0x1c3368007001a 0x2bb4003843a801b 0x1eea006c001001a))) (q (q (w 0x3ac47488771592 0x23d40ce80c901fe 0x3447688bf1316 0xe2006c0070002) (w 0x2b92009c5f709d2 0x211c3f9801304f2 0x340038001001e 0x3104504401591e6)) (q (w 0x376c25089d510e6 0x340008d8d0012 0x544748521117e 0x36476800711ea) (w 0x21cc0648b371411 0x376c2508afb13aa 0x23a4290800d11d6 0x23b445f88f5002a))))) (q (q (q (q (w 0x1712006c0070002 0x376c3e188ed14fe 0x32407588e91c86 0x4006819d071e) (w 0x442fe400d800e 0x17e4290843b156e 0x1fc447688f511d2 0x1c00089b311e6)) (q (w 0x340008b21001a 0x3638480078016 0x26946698cf112a1 0x467a7877f0192) (w 0x80c0088d0b118d 0x3bc7a78ac90efe 0x17dc285857b0192 0x36242bc8575033a))) (q (q (w 0xaac004804f04f2 0x22008c001001e 0x1e447a401584f2 0x283c160816306d6) (w 0x67406480ef1592 0x440008705117e 0x16fa008c007001a 0x66408581b50e0a)) (q (w 0x4004801f033a 0x346ed89d5000e 0x46476801111d2 0x29fa00bc705000d) (w 0x34ec43b88e91402 0x40088cfb001a 0x7c38281a4803f 0x1c69d887711d2)))) (q (q (q (w 0x40088cfb001a 0x15ec5ca849c803f 0x22fc6ed89a50f86 0x2712014c705034a) (w 0x21dc00f892913e2 0x4467d8ac91a76 0x460038001001a 0x29fa00fc38f0001)) (q (w 0x67473480c910ee 0x39c4036402b91d2 0xce1a1890710d2 0x21dc53f89f10cdd) (w 0x16fc01081b51592 0x376c08b89d5105a 0x23a401581990066 0x860028d8907f6))) (q (q (w 0xa647488770051 0x39a40da806b0b7d 0x842fc81990052 0x3c00f88e9002e) (w 0x1c00886870002 0x21dc0d24021801a 0x21840cc402991d2 0x1c1447480291cd2)) (w 0x846ed89d5071e 0x440038001001a 0x1191da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,158),(3,1966304),(5,33),(6,2040032),(7,46),(8,123159128227872),(9,7261716727096877040142155170848815),(10,129204831273094),(11,2072800),(12,129207046160518),(13,1053942378161848367),(14,343042845704976915505920973279100490080288),(15,1761415),(17,70730646913613844301570095),(18,1053962723220971654),(19,6937208081190337056002914642485270),(22,1135039063265075339),(23,74961665921305920362217504),(24,871585959134137421898279747616),(26,136901480046743),(45,479159448337096249722450760113143946076192),(87,113804889907271),(121,1135043460170219580),(139,413),(169,15771984011),(179,1458346),(217,15772123275),(298,128654806958127),(307,15772041355),(314,1053962723153567791),(332,37783396479484438313132064),(339,12617769107),(341,12215206034),(487,103371422700298189270614038),(518,8080637727937260683286),(549,131951059410991),(592,66526292402201),(626,47834259308566),(628,69823804979453883109654575),(690,1558296054712647754),(738,1540350933690155030),(766,74961665939292830409801760),(841,1085496716839960746),(993,3514711),(1001,3514715),(1017,3449191),(1035,1135030266030686301),(1042,129207314858123),(1059,420),(1083,1117015867252736089),(1121,15100797081),(1214,103372308143979641864503318),(1241,14429905055),(1248,123709622509772),(1251,1843312),(1258,3514721),(1268,120960977658003),(1272,68727597629496),(1306,15100797073),(1323,563012083009585200),(1378,123709756268691),(1380,136351656902713),(1424,12282224775),(1425,10671595665),(1531,111230030490288337657126959),(1532,129207382007947),(1544,129207717552333),(1552,8634062632476034089098),(1595,129206576603275),(1670,15100797085),(1696,98416425255046),(1732,120410886193298),(1734,14698537099),(1773,428),(1847,15772377295),(1853,12282224787),(1870,12282224778),(1963,7140032177226632345236223594078240),(2053,986407080079843475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2517773 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x44010c9b30001 0xa44128e9c8053 0xba015c0110002 0x2c8c0cc81bb102e) (w 0xde02d8f568067 0x23a46ed89d50066 0x438487050042 0x23b40158011000e)) (q (w 0x21dc20688ec8057 0x59c06480ed006a 0x30846c4804f033a 0x400782751366) (w 0x3d5a015c02b0022 0x3b443b83cf0066 0x27543e180010192 0xdc47440339bb6))) (q (q (w 0xde6ed89d511da 0x6ec40b802f11d9 0xcc0cb80371646 0x1c140008029001a) (w 0x4600380110056 0x23d4475829911ed 0x18fc343870911da 0x5c00380111cde)) (q (w 0x1c1407c801c8053 0x3c00085f709d2 0x6740088029000e 0x350412a401d8002) (w 0x17f2015c00f1b1a 0xa4015800d089e 0xbe00e88e90022 0x17e400d80230555)))) (q (q (q (w 0xa400e800f005e 0x27c401840238022 0x8c07288771592 0x324015800d004e) (w 0x27543e180110002 0xa400e88e91bb6 0x36000819d002e 0x3400180050035)) (q (w 0x1a4a001c00f0052 0x240a98c77083e 0x40ce800101ee 0x1f0c2e24005800e) (w 0x3b438488771bb6 0x1c00080c90202 0xc0088005004a 0xc5908001033a))) (q (q (w 0x22001c00b0002 0x22002c9e917f2 0x64805870d005a 0x30444e080050b42) (w 0x28d400140058006 0x2b1400a40078002 0x209474e80010006 0xa002c001000a)) (q (w 0x1c2c079400b8e0e 0xa9c1b5800b0006 0x360028001002a 0xdac0ce803501e5) (w 0x2c00482670366 0x140068e7b0002 0x128447a40058002 0x3434002400990e6))))) (q (q (q (w 0xa002c0030002 0x2fdc47b400d8e16 0x204c38688f111ce 0x140018007022e) (w 0x271a003c00b001e 0x211c3f9870b0026 0xc0038005001e 0x2600488be8023)) (q (w 0x4600888e9001a 0x1f4c27280af0ac9 0x12d42c58a570192 0x2234479819d1bb6) (w 0x23dc47488f111d6 0x124c23340138896 0x6e44be8013074e 0x940ce81990192))) (q (q (w 0x23a40058ddb0f86 0x28d40088021001a 0x140008003000e 0x1e00f8005801e) (w 0x34003800911d1 0x1600080051642 0x1400088c30005 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h57 h59 h61 h71 h77 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2517773 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3803,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z963,Z1860,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z391,Z3936,Z391,Z391⟩,Z1129,Z2029,(R Z2802 u114 114)⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,Z1341,(R Z2193 u59 59),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z726,Z1545,Z2332,Z3582⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1898,Z2656⟩,⟨⟨(R u1 Z423 1),Z3964,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1186,Z2057,(R u57 Z2920 57)⟩,⟨⟨Z598,Z4132,Z598,Z598⟩,(R (R Z1392 u95 95) u123 123),Z2229,Z3331⟩,⟨Z778,(R u98 Z1736 98),Z2358,Z3644⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1046 u17 17),(R u98 Z1942 98),Z2706⟩,⟨⟨Z498,Z4038,Z498,Z498⟩,Z1235,Z2094,(R Z2991 u50 50)⟩,⟨Z625,Z1436,Z2254,Z3462⟩,⟨Z814,Z1779,(R u63 Z2390 63),Z3721⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3912,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z2757⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,Z1288,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨Z687,(R (R Z1495 u95 95) u125 125),Z2285,Z3521⟩,⟨Z926,(R u34 Z1812 34),(R Z2460 u64 64),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3810,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z969 u81 81),Z1872,Z2623⟩,⟨⟨(R Z400 u71 71),Z3944,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1141,Z2040,Z2872⟩,⟨⟨Z561,Z4114,Z561,Z561⟩,(R Z1363 u59 59),Z2205,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z738,(R Z1550 u96 96),Z2337,Z3591⟩⟩,⟨⟨⟨Z173,Z3849,Z173,Z173⟩,(R u82 Z1011 82),Z1905,(R Z2671 u50 50)⟩,⟨⟨(R u65 Z440 65),Z3970,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1208 u32 32),Z2063,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z606,Z4139,Z606,Z606⟩,Z1398,Z2235,Z3339⟩,⟨Z784,Z1751,Z2363,Z3670⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,(R u98 Z1949 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R u57 Z1245 57),(R (R Z2114 u97 97) u121 121),(R (R Z3015 u114 114) u121 121)⟩,⟨Z631,(R Z1446 u96 96),Z2258,Z3467⟩,⟨(R Z826 u96 96),Z1790,(R u63 Z2398 63),Z3726⟩⟩,⟨⟨⟨Z308,Z3917,Z308,Z308⟩,(R u18 Z1094 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2768⟩,⟨⟨Z542,(R (R Z4068 u32 32) u96 96),Z542,Z542⟩,(R u18 Z1299 18),(R u98 Z2154 98),Z3196⟩,⟨Z713,(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2300 u61 61),Z3539⟩,⟨Z937,(R u98 Z1828 98),(R u128 Z2480 128),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),Z1881,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z404 u71 71),Z3950,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1154 u55 55),Z2044,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,Z1369,(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨Z749,(R u63 Z1569 63),Z2343,Z3620⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,Z1025,(R u34 Z1916 34),Z2680⟩,⟨⟨(R u65 Z452 65),Z3976,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1215,(R u57 Z2070 57),Z2965⟩,⟨⟨Z615,Z4156,Z615,Z615⟩,Z1414,Z2241,Z3427⟩,⟨Z795,Z1764,Z2370,Z3684⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z3896,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1064,Z1962,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z519,Z4049,Z519,Z519⟩,(R u57 Z1254 57),(R u34 Z2119 34),Z3087⟩,⟨Z637,Z1455,Z2267,Z3491⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),Z2435,Z3738⟩⟩,⟨⟨⟨Z315,Z3924,Z315,Z315⟩,(R u82 Z1109 82),Z2016,(R Z2779 u50 50)⟩,⟨⟨Z546,(R (R Z4074 u32 32) u96 96),Z546,Z546⟩,(R u82 Z1319 82),(R u98 Z2163 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z718 u77 77),Z1508,(R (R Z2324 u77 77) u111 111),Z3547⟩,⟨Z948,(R u98 Z1838 98),(R u57 Z2499 57),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),Z1888,Z2652⟩,⟨⟨(R u1 Z411 1),Z3956,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2052,(R u128 Z2903 128)⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,(R Z1388 u95 95),Z2223,Z3323⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u34 Z1719 34),Z2351,Z3637⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R u98 Z1932 98),Z2693⟩,⟨⟨Z489,Z4017,Z489,Z489⟩,(R Z1230 u96 96),(R u57 Z2080 57),(R u57 Z2971 57)⟩,⟨⟨Z620,Z4161,Z620,Z620⟩,Z1424,Z2249,Z3446⟩,⟨Z807,(R Z1769 u33 33),Z2380,Z3706⟩⟩,⟨⟨⟨Z282,(R (R Z3903 u32 32) u96 96),Z282,Z282⟩,(R Z1072 u81 81),(R Z1982 u55 55),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,Z1267,(R u34 Z2131 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z671,(R Z1471 u61 61),Z2271,Z3500⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),Z2453,Z3749⟩⟩,⟨⟨⟨Z319,Z3930,Z319,Z319⟩,(R u82 Z1119 82),Z2020,Z2787⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,(R u82 Z1328 82),Z2174,Z3222⟩,⟨(R Z722 u77 77),Z1533,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3574⟩,⟨Z952,Z1850,Z2594,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z964 u81 81),Z1866,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z392,Z3938,Z392,Z392⟩,Z1130,Z2031,(R Z2804 u114 114)⟩,⟨⟨Z558,Z4110,Z558,Z558⟩,Z1344,(R Z2195 u59 59),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z729,Z1546,Z2333,Z3585⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R Z1900 u97 97),Z2664⟩,⟨⟨(R u1 Z424 1),Z3965,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1189,Z2058,(R u57 Z2921 57)⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,(R (R Z1393 u95 95) u123 123),Z2230,Z3333⟩,⟨Z779,(R u98 Z1739 98),Z2359,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1048 u17 17),(R u98 Z1943 98),Z2710⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,Z1236,Z2097,Z3007⟩,⟨Z626,Z1440,Z2255,Z3463⟩,⟨Z816,Z1780,(R u63 Z2392 63),Z3722⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3913,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1083 18),(R (R Z2006 u71 71) u111 111),Z2761⟩,⟨⟨Z536,Z4063,Z536,Z536⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3177⟩,⟨Z694,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2294,Z3524⟩,⟨Z934,(R u34 Z1813 34),(R u128 Z2475 128),Z3762⟩⟩⟩,⟨⟨⟨⟨Z88,Z3813,Z88,Z88⟩,Z970,(R Z1875 u33 33),Z2630⟩,⟨⟨(R Z401 u71 71),Z3945,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1146,Z2041,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z562,Z4115,Z562,Z562⟩,(R Z1364 u59 59),Z2211,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z741,(R Z1552 u96 96),Z2339,Z3595⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R Z2673 u50 50)⟩,⟨⟨(R u65 Z441 65),Z3971,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1211,Z2064,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,Z1403,Z2236,Z3341⟩,⟨Z786,Z1752,Z2364,Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,(R u98 Z1950 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z513,Z4045,Z513,Z513⟩,Z1247,(R (R Z2115 u97 97) u121 121),(R (R Z3016 u114 114) u121 121)⟩,⟨Z632,Z1447,Z2259,Z3472⟩,⟨(R Z827 u96 96),Z1791,(R u63 Z2399 63),Z3733⟩⟩,⟨⟨⟨Z309,Z3918,Z309,Z309⟩,(R u82 Z1103 82),Z2011,Z2773⟩,⟨⟨Z543,(R (R Z4069 u32 32) u96 96),Z543,Z543⟩,(R u18 Z1303 18),(R u98 Z2158 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z715,Z1500,(R Z2302 u61 61),Z3540⟩,⟨(R Z938 u17 17),(R u98 Z1829 98),(R u128 Z2481 128),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),Z1882,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z405,Z3951,Z405,Z405⟩,(R Z1155 u55 55),Z2045,(R u128 Z2899 128)⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,Z1370,(R Z2220 u123 123),Z3318⟩,⟨Z750,(R u63 Z1571 63),Z2344,Z3632⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,Z1027,(R u34 Z1917 34),Z2681⟩,⟨⟨(R Z455 u77 77),Z3977,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1218,(R u57 Z2074 57),(R u57 Z2966 57)⟩,⟨⟨Z616,Z4157,Z616,Z616⟩,(R Z1415 u32 32),Z2242,Z3430⟩,⟨(R Z803 u32 32),Z1765,Z2374,Z3686⟩⟩,⟨⟨⟨Z275,Z3897,Z275,Z275⟩,Z1065,Z1965,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z522,(R (R Z4050 u32 32) u96 96),Z522,Z522⟩,(R Z1256 u17 17),(R u34 Z2122 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z638,Z1464,Z2268,Z3495⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),Z2446,Z3739⟩⟩,⟨⟨⟨Z316,(R (R Z3925 u32 32) u96 96),Z316,Z316⟩,(R u82 Z1113 82),Z2017,Z2781⟩,⟨⟨Z547,(R (R Z4075 u32 32) u96 96),Z547,Z547⟩,(R u82 Z1322 82),Z2166,(R u128 Z3215 128)⟩,⟨(R Z719 u77 77),Z1509,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3559⟩,⟨Z949,(R u98 Z1839 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1892,Z2653⟩,⟨⟨(R u1 Z417 1),Z3957,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2053,Z2904⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,(R (R Z1389 u95 95) u123 123),Z2224,Z3325⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1723 34),Z2354,Z3639⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,Z1039,(R u98 Z1936 98),(R Z2696 u114 114)⟩,⟨⟨Z492,(R (R Z4019 u32 32) u96 96),Z492,Z492⟩,(R Z1232 u96 96),(R u57 Z2083 57),(R u57 Z2972 57)⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,Z1428,Z2250,Z3449⟩,⟨Z808,(R Z1770 u33 33),Z2381,Z3716⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,(R Z1074 u81 81),(R Z1983 u55 55),Z2753⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,Z1273,(R u34 Z2134 34),(R u128 Z3114 128)⟩,⟨Z674,(R Z1473 u61 61),Z2275,Z3505⟩,⟨Z917,(R u34 Z1802 34),(R Z2456 u64 64),Z3756⟩⟩,⟨⟨⟨Z320,Z3931,Z320,Z320⟩,(R u82 Z1120 82),Z2021,Z2788⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,(R u82 Z1331 82),Z2179,Z3223⟩,⟨Z723,Z1534,Z2329,Z3575⟩,⟨Z960,Z1852,Z2597,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u81 81),Z1867,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z393,Z3939,Z393,Z393⟩,Z1132,Z2032,(R Z2805 u114 114)⟩,⟨⟨Z559,Z4112,Z559,Z559⟩,Z1349,(R Z2196 u59 59),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z735,(R Z1548 u96 96),Z2335,Z3586⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3839,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1009 82),(R Z1901 u97 97),Z2665⟩,⟨⟨(R u1 Z426 1),(R (R Z3966 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1192,Z2059,(R u57 Z2922 57)⟩,⟨⟨Z600,Z4136,Z600,Z600⟩,Z1394,Z2231,Z3335⟩,⟨Z781,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2361,Z3661⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3882,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u98 Z1944 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4040,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u57 Z1239 57),Z2103,(R (R Z3012 u114 114) u121 121)⟩,⟨Z628,(R Z1441 u96 96),Z2256,Z3464⟩,⟨Z818,Z1781,(R u63 Z2394 63),Z3724⟩⟩,⟨⟨⟨Z302,Z3914,Z302,Z302⟩,(R u18 Z1087 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2762⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3194⟩,⟨Z695,(R (R (R Z1497 u77 77) u95 95) u125 125),(R Z2297 u61 61),Z3525⟩,⟨Z935,(R u98 Z1826 98),(R u128 Z2477 128),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R Z1877 u33 33),Z2636⟩,⟨⟨(R Z402 u71 71),(R (R Z3946 u32 32) u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1151 u55 55),Z2042,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z563,Z4118,Z563,Z563⟩,(R Z1366 u59 59),(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z747,(R u63 Z1566 63),Z2341,Z3596⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,Z1021,(R u34 Z1910 34),Z2678⟩,⟨⟨(R u65 Z446 65),Z3972,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1212,Z2065,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z613,Z4153,Z613,Z613⟩,Z1404,Z2239,Z3382⟩,⟨Z790,Z1754,Z2365,Z3682⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,Z1955,Z2736⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,(R u57 Z1248 57),(R (R Z2116 u97 97) u121 121),Z3071⟩,⟨Z633,Z1452,Z2262,Z3488⟩,⟨(R Z828 u96 96),Z1792,(R u63 Z2401 63),Z3735⟩⟩,⟨⟨⟨Z310,Z3919,Z310,Z310⟩,(R u82 Z1107 82),Z2013,(R Z2776 u50 50)⟩,⟨⟨Z544,(R (R Z4070 u32 32) u96 96),Z544,Z544⟩,(R u18 Z1306 18),(R u98 Z2160 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z716,Z1506,Z2307,Z3542⟩,⟨(R Z940 u17 17),(R u98 Z1836 98),(R Z2483 u111 111),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),Z1886,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z406,Z3952,Z406,Z406⟩,Z1156,Z2046,(R u128 Z2900 128)⟩,⟨⟨Z584,Z4123,Z584,Z584⟩,Z1375,(R (R Z2221 u111 111) u123 123),Z3319⟩,⟨(R (R (R Z772 u71 71) u77 77) u111 111),(R u63 Z1572 63),Z2345,Z3633⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3864,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1032,(R u34 Z1918 34),Z2682⟩,⟨⟨Z486,Z3979,Z486,Z486⟩,Z1224,(R u57 Z2076 57),(R u57 Z2968 57)⟩,⟨⟨Z617,Z4158,Z617,Z617⟩,(R Z1420 u32 32),Z2243,Z3439⟩,⟨Z804,Z1766,Z2375,Z3690⟩⟩,⟨⟨⟨Z276,Z3901,Z276,Z276⟩,Z1069,Z1971,(R Z2749 u119 119)⟩,⟨⟨Z524,Z4053,Z524,Z524⟩,Z1262,(R u34 Z2125 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z640,(R Z1469 u61 61),Z2269,Z3496⟩,⟨(R u82 Z907 82),Z1799,Z2448,Z3741⟩⟩,⟨⟨⟨Z317,Z3928,Z317,Z317⟩,(R u82 Z1114 82),Z2018,Z2782⟩,⟨⟨Z548,(R (R Z4077 u32 32) u96 96),Z548,Z548⟩,(R u82 Z1323 82),Z2170,(R u128 Z3217 128)⟩,⟨(R Z720 u77 77),Z1510,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3561⟩,⟨Z950,(R u98 Z1840 98),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z1893,Z2654⟩,⟨⟨(R u1 Z420 1),Z3959,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2055,(R u128 Z2905 128)⟩,⟨⟨Z595,Z4129,Z595,Z595⟩,(R (R Z1390 u95 95) u123 123),Z2226,Z3327⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2356,Z3641⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,(R u98 Z1937 98),(R Z2699 u114 114)⟩,⟨⟨Z495,Z4034,Z495,Z495⟩,(R Z1233 u96 96),(R Z2086 u33 33),Z2977⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,Z1429,Z2252,Z3456⟩,⟨Z810,Z1777,(R u63 Z2385 63),Z3718⟩⟩,⟨⟨⟨Z288,Z3908,Z288,Z288⟩,Z1076,(R Z1984 u55 55),Z2755⟩,⟨⟨Z530,Z4059,Z530,Z530⟩,(R (R Z1285 u81 81) u121 121),(R u34 Z2135 34),(R u128 Z3115 128)⟩,⟨Z675,Z1478,Z2276,Z3506⟩,⟨Z922,(R u34 Z1810 34),(R Z2458 u64 64),Z3758⟩⟩,⟨⟨⟨Z323,Z3934,Z323,Z323⟩,(R u82 Z1121 82),Z2025,Z2789⟩,⟨⟨Z555,Z4105,Z555,Z555⟩,(R u82 Z1332 82),Z2185,(R Z3228 u125 125)⟩,⟨Z724,Z1535,Z2330,Z3578⟩,⟨Z961,Z1854,Z2598,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z967 u81 81),Z1868,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z399,Z3940,Z399,Z399⟩,Z1135,Z2039,Z2859⟩,⟨⟨Z560,Z4113,Z560,Z560⟩,Z1355,Z2200,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z736,(R Z1549 u96 96),Z2336,Z3589⟩⟩,⟨⟨⟨Z172,Z3840,Z172,Z172⟩,(R u82 Z1010 82),(R Z1903 u97 97),(R Z2670 u50 50)⟩,⟨⟨(R u65 Z434 65),Z3969,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1203 u32 32),Z2060,(R u57 Z2932 57)⟩,⟨⟨Z605,Z4137,Z605,Z605⟩,Z1397,Z2233,Z3337⟩,⟨Z782,Z1746,Z2362,Z3665⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3883,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u98 Z1948 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4041,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u57 Z1242 57),(R (R Z2111 u97 97) u121 121),(R (R Z3013 u114 114) u121 121)⟩,⟨Z630,(R Z1442 u96 96),Z2257,Z3465⟩,⟨Z821,Z1789,(R u63 Z2396 63),Z3725⟩⟩,⟨⟨⟨Z307,Z3916,Z307,Z307⟩,(R u18 Z1089 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2767⟩,⟨⟨Z541,(R (R Z4067 u32 32) u96 96),Z541,Z541⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3195⟩,⟨Z712,(R (R Z1498 u77 77) u125 125),(R Z2299 u61 61),Z3536⟩,⟨Z936,(R u98 Z1827 98),(R u128 Z2478 128),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),Z1880,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R Z403 u71 71),Z3949,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1153 u55 55),Z2043,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z564,Z4119,Z564,Z564⟩,(R Z1367 u59 59),(R Z2218 u111 111),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z748,(R u63 Z1568 63),Z2342,Z3613⟩⟩,⟨⟨⟨Z176,Z3859,Z176,Z176⟩,Z1023,(R u34 Z1911 34),Z2679⟩,⟨⟨(R u65 Z447 65),Z3975,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u57 Z2067 57),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z614,Z4154,Z614,Z614⟩,Z1410,Z2240,Z3385⟩,⟨Z792,Z1763,Z2368,Z3683⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3895,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z1958,Z2745⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,(R u57 Z1251 57),Z2117,Z3085⟩,⟨Z634,Z1453,Z2265,Z3489⟩,⟨(R Z829 u96 96),(R Z1794 u97 97),(R u63 Z2402 63),Z3737⟩⟩,⟨⟨⟨Z314,Z3923,Z314,Z314⟩,(R u82 Z1108 82),Z2014,(R Z2778 u50 50)⟩,⟨⟨Z545,(R (R Z4073 u32 32) u96 96),Z545,Z545⟩,(R u82 Z1316 82),(R u98 Z2161 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z717,Z1507,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R Z941 u17 17),(R u98 Z1837 98),Z2488,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),Z1887,Z2647⟩,⟨⟨(R u1 Z408 1),Z3955,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z2901⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,Z1381,(R (R Z2222 u111 111) u123 123),Z3321⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u63 Z1573 63),Z2348,Z3635⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u34 Z1922 34),Z2692⟩,⟨⟨Z488,Z3980,Z488,Z488⟩,Z1227,Z2077,(R u57 Z2969 57)⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,Z1423,Z2247,Z3445⟩,⟨Z805,(R Z1768 u33 33),Z2376,Z3697⟩⟩,⟨⟨⟨Z277,Z3902,Z277,Z277⟩,(R Z1070 u81 81),(R Z1979 u55 55),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z525,Z4054,Z525,Z525⟩,Z1264,(R u34 Z2128 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z643,(R Z1470 u61 61),Z2270,Z3498⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2450,Z3745⟩⟩,⟨⟨⟨Z318,Z3929,Z318,Z318⟩,(R u82 Z1115 82),Z2019,Z2783⟩,⟨⟨Z550,(R (R Z4078 u32 32) u96 96),Z550,Z550⟩,(R u82 Z1325 82),Z2172,(R u128 Z3218 128)⟩,⟨(R Z721 u77 77),Z1532,(R (R Z2327 u77 77) u125 125),Z3572⟩,⟨Z951,(R u98 Z1841 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1894,Z2655⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,Z2056,(R Z2908 u119 119)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,(R Z1391 u123 123),Z2228,Z3328⟩,⟨Z777,(R u98 Z1735 98),Z2357,Z3642⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1044 u17 17),(R u98 Z1938 98),Z2700⟩,⟨⟨Z497,(R (R Z4035 u32 32) u96 96),Z497,Z497⟩,(R Z1234 u96 96),Z2091,Z2978⟩,⟨⟨Z624,Z4167,Z624,Z624⟩,Z1430,Z2253,Z3460⟩,⟨Z812,Z1778,(R u63 Z2388 63),Z3719⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3909,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),Z1985,Z2756⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,(R (R Z1286 u81 81) u121 121),(R u34 Z2137 34),Z3117⟩,⟨Z681,(R (R Z1494 u77 77) u95 95),Z2283,Z3517⟩,⟨Z924,(R u34 Z1811 34),(R Z2459 u64 64),Z3759⟩⟩,⟨⟨⟨Z353,Z3935,Z353,Z353⟩,Z1126,Z2028,(R Z2800 u114 114)⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1337,(R Z2191 u59 59),(R u63 Z3246 63)⟩,⟨Z725,Z1536,Z2331,Z3579⟩,⟨Z962,Z1855,Z2604,Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
