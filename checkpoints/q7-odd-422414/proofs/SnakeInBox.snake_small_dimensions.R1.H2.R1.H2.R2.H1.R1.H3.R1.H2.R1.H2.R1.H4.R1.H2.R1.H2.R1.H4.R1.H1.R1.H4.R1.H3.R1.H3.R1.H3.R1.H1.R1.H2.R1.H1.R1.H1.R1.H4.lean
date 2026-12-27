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
private def s2519340 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 62125695688749) (lf 12617996333166656798742) (lf 3482023)) (node (lf 47832447000599) (lf 101717107875993) (lf 68725987057749) (lf 3162451)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 127558852821158) (lf 3391869)) (node (lf 100067236446375) (lf 1504253957890457670) (lf 7852548179) (lf 119858981978166))) (node (node (lf 112711552966797) (lf 3959857203) (lf 66526963769429) (lf 3178789)) (node (lf 31337759301641) (lf 11584834534455804051482) (lf 121510733389981) (lf 3277149)) (node (lf 10805829783) (lf 5973352521) (lf 132506789404841) (lf 1179664)) (node (lf 15637815465) (lf 62128917192777) (lf 136905641074869) (lf 1785946))) (node (node (lf 11879456909) (lf 16443154611) (lf 136903762026649) (lf 3309875)) (node (lf 1269787) (lf 68723570860061) (lf 6376054863) (lf 3178857)) (node (lf 88521357631641) (lf 58829979623499) (lf 129758144512170) (lf 126454038577176)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 2072701) (lf 123159664394326))) (node (node (lf 1466523) (lf 101717107859607) (lf 120960977617098) (lf 3227973)) (node (lf 12550643867) (lf 4228309039) (lf 1013430876934635680) (lf 3506545)) (node (lf 1482925) (lf 7315497035) (lf 132507057873101) (lf 102265185058846)) (node (lf 12685025453) (lf 7852499029) (lf 2072817) (lf 131956831289446)))) (node (node (node (lf 92919001391241) (lf 11216124826914660876304) (lf 118761685926038) (lf 3408145)) (node (lf 47832446984199) (lf 136901614182553) (lf 68725987057693) (lf 3424599)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 1908841) (lf 3359103)) (node (lf 3288670247) (lf 114363102478534) (lf 203417436569682) (lf 131953610063926))) (node (node (lf 13892968593) (lf 12282405043) (lf 66526426767385) (lf 3326245)) (node (lf 101715631349909) (lf 102816351084699) (lf 139103053717661) (lf 3408225)) (node (lf 18144022470681) (lf 14564270279) (lf 1117024664621465768) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 132505178595533) (lf 2039929) (lf 1966192))) (node (node (lf 14026940553) (lf 16443220149) (lf 9150593986187843240136) (lf 3506487)) (node (lf 32437539397643) (lf 139100906021045) (lf 53332555800609) (lf 3359083)) (node (lf 123705863954585) (lf 12175256455500821782538) (lf 1941613) (lf 86871887822876)) (node (lf 128654538801323) (lf 6107619411) (lf 68726792364093) (lf 123159932829786))) (node (node (lf 10537345173) (lf 101167352037526) (lf 990912328639266970) (lf 3162439)) (node (lf 14698143899) (lf 696397) (lf 1884387) (lf 3473779)) (node (lf 56628003282983) (lf 14832738507) (lf 130307900154029) (lf 119857371365406)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 1974497) (lf 136355146301546)))) (node (node (node (lf 2885902347) (lf 132503030849705) (lf 1777753) (lf 3359007)) (node (lf 100615985504407) (lf 1116994424494424216) (lf 105181121531399715324264476) (lf 3211609)) (node (lf 34636696870935) (lf 117661570236615) (lf 66527500755017) (lf 3473791)) (node (lf 7046832169) (lf 53331750412361) (lf 2007157) (lf 113262180548666))) (node (node (lf 13825851536) (lf 3825639475) (lf 119311441764505) (lf 3309867)) (node (lf 119309428072601) (lf 103366643761306) (lf 9298167940976408625308) (lf 3539297)) (node (lf 53328528793625) (lf 15638077641) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 58827831877675) (lf 114912858284177) (lf 1693419988130267192) (lf 119860592590926))) (node (node (lf 7674638256168252833928) (lf 31339772698647) (lf 51133398278171) (lf 3359035)) (node (lf 50029859659787) (lf 139100905971869) (lf 12986944728738600452128) (lf 3506539)) (node (lf 123705863938193) (lf 129206509478091) (lf 68726792478797) (lf 113260167282716)) (node (lf 4094009387) (lf 14698586323) (lf 1711436585126035516) (lf 136354072559706))) (node (node (lf 99516339658901) (lf 66524279136297) (lf 53332555817037) (lf 3244363)) (node (lf 1286173) (lf 1745101) (lf 57731273482279) (lf 3375481)) (node (lf 56628003266567) (lf 14027432077) (lf 1135039063399170220) (lf 131951999451166)) (node (lf 1360121175547961382) (lf 14832803989) (lf 3195139) (lf 138555109113976)))) (node (node (node (lf 24740957921293) (lf 1080961229026328744) (lf 66526963769431) (lf 3522847)) (node (lf 14429708439) (lf 33539064422427) (lf 123709890977949) (lf 3473755)) (node (lf 10551960982613844549658) (lf 1646665) (lf 13282160193960348811304) (lf 85771570872336)) (node (lf 11342766217) (lf 62127843434513) (lf 8389566549) (lf 136351925076026))) (node (node (lf 10035389081661512712200) (lf 7852204085) (lf 136903762043081) (lf 3457327)) (node (lf 7969822190145161576596) (lf 33539064504349) (lf 6510338079) (lf 3359079)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 130307900334251) (lf 113259898847256)) (node (lf 10994520702001000833034) (lf 123709085556881) (lf 16712016057) (lf 131955220676686))) (node (node (lf 1728661) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3350935)) (node (lf 10404369013426366930954) (lf 1135011022027194524) (lf 123709890961569) (lf 3375473)) (node (lf 1008894837687255184) (lf 128656686547147) (lf 68726792233005) (lf 131951865233436)) (node (lf 7315365933) (lf 5973385299) (lf 1139544861982818492) (lf 131956428636256))) (node (node (lf 17044108140551) (lf 11511025036863824265240) (lf 51133398294557) (lf 3440975)) (node (lf 51131384569883) (lf 56630151028807) (lf 1612345848116068390) (lf 3539321)) (node (lf 100617059377319) (lf 1695823) (lf 1657386792527921200) (lf 102266795671606)) (node (lf 11745452199) (lf 48934106488855) (lf 3326211) (lf 11745452199))))) (node (node (node (node (lf 2617434119) (lf 62125695688745) (lf 12617996332616565440534) (lf 3514795)) (node (lf 30238650327047) (lf 136901614297257) (lf 53332555767837) (lf 3342675)) (node (lf 8117288054694580748428) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 3416479)) (node (lf 126455515512999) (lf 14027448523) (lf 7852548147) (lf 123157516910646))) (node (node (lf 112161729937549) (lf 3959873587) (lf 66526426865689) (lf 3195173)) (node (lf 48932092846103) (lf 11584834534455803985946) (lf 139103053766813) (lf 3342685)) (node (lf 10671579287) (lf 7047094345) (lf 136904835915977) (lf 113259361976336)) (node (lf 12416524425) (lf 62127843385361) (lf 138555110105268) (lf 1835104))) (node (node (lf 14026940557) (lf 12685090997) (lf 123709622395033) (lf 3326259)) (node (lf 17044376608779) (lf 68723570810909) (lf 6376054815) (lf 3211625)) (node (lf 88521357631633) (lf 58829979639883) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 129205167038635) (lf 1728595) (lf 68727329366109) (lf 128657222615126))) (node (node (lf 1728667) (lf 828762948696850582) (lf 990912328639266970) (lf 3260741)) (node (lf 14698127515) (lf 4228309023) (lf 1859683) (lf 3359091)) (node (lf 12081004712) (lf 6241787981) (lf 132507057873069) (lf 1294366)) (node (lf 15906250925) (lf 14564368595) (lf 2072801) (lf 136354877866086)))) (node (node (node (lf 110511187435657) (lf 97318524526737) (lf 972895731106496662) (lf 3490065)) (node (lf 10671562903) (lf 1116994424628740264) (lf 68725718556701) (lf 3473751)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 66528037642343) (lf 3383707)) (node (lf 3825541159) (lf 1712209) (lf 203417436569650) (lf 136351656640566))) (node (node (lf 13892968607) (lf 12550840499) (lf 103972048106303450790821912) (lf 3211559)) (node (lf 101715094446217) (lf 846779546229620890) (lf 139103053652125) (lf 3440993)) (node (lf 18144022470673) (lf 15638012103) (lf 1117024664621220008) (lf 131951059927056)) (node (lf 1400875) (lf 114912858316945) (lf 66528306077785) (lf 2031736))) (node (node (lf 11879587985) (lf 9002857885867424759956) (lf 9150562459341049888920) (lf 3522871)) (node (lf 50029725442059) (lf 103916399599773) (lf 53332555735073) (lf 3391851)) (node (lf 123705863954577) (lf 12175328513094859710474) (lf 68727060930667) (lf 100066027552796)) (node (lf 128655344107691) (lf 1522266157846528083) (lf 1711436585663037532) (lf 126458467762266))) (node (node (lf 12147957909) (lf 100617260679318) (lf 120410617757850) (lf 3211591)) (node (lf 120409073901723) (lf 178126521466952) (lf 1917155) (lf 3506547)) (node (lf 56628540153895) (lf 15906480331) (lf 1135039063399416012) (lf 123155906297886)) (node (lf 1433647) (lf 14832836821) (lf 138555110064352) (lf 138554169589866)))) (node (node (node (lf 5033385995) (lf 132503030849681) (lf 53332287348821) (lf 3408159)) (node (lf 118208171548823) (lf 1531963) (lf 123709890978005) (lf 3359067)) (node (lf 10551816850933027127318) (lf 126457663258823) (lf 66527500754985) (lf 3506559)) (node (lf 7046897705) (lf 62127843434569) (lf 8389599349) (lf 119859250413626))) (node (node (lf 13825851550) (lf 4094074931) (lf 123709622509769) (lf 3326251)) (node (lf 119309428007049) (lf 846779546229620890) (lf 6510338139) (lf 3162467)) (node (lf 53328528793617) (lf 14027399305) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 32438747488267) (lf 132506252353743) (lf 1693419988130136120) (lf 123159127523406))) (node (node (lf 1237141) (lf 30239992635415) (lf 51133398212635) (lf 3391803)) (node (lf 50031738740763) (lf 139100905906333) (lf 12986944728738332016672) (lf 3244397)) (node (lf 123705863905425) (lf 129207314784459) (lf 68726792478765) (lf 117658213859356)) (node (lf 7315234859) (lf 14698602707) (lf 16980484285) (lf 138553095848026))) (node (node (lf 117108525703317) (lf 66524279136281) (lf 68725987057755) (lf 3342667)) (node (lf 33537319477275) (lf 14228750536) (lf 57731273252903) (lf 3408249)) (node (lf 56628540137479) (lf 15906611405) (lf 1974385) (lf 136350046027806)) (node (lf 1360121175480811558) (lf 9003002018649834406036) (lf 3227907) (lf 1360121175480811558)))) (node (node (node (lf 95118293082253) (lf 1466419) (lf 53332287348761) (lf 3211553)) (node (lf 14429905047) (lf 34638576115755) (lf 139103053766869) (lf 3490139)) (node (lf 10551960982613844549654) (lf 5436416071) (lf 13282196222757367775272) (lf 86871082516496)) (node (lf 15637749927) (lf 62128917192781) (lf 8389566517) (lf 138550948364346))) (node (node (lf 10035389090458612408332) (lf 7852236853) (lf 119311441666201) (lf 3522863)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 6376087639) (lf 3408231)) (node (lf 53328528744465) (lf 1663051) (lf 130307900137643) (lf 117657945423896)) (node (lf 10994736874783114616842) (lf 132505178579089) (lf 16711884985) (lf 136353267253326))) (node (node (lf 1269911) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3547567)) (node (lf 10671595675) (lf 4228341815) (lf 15101305041) (lf 3441009)) (node (lf 160532187676712) (lf 128657491853515) (lf 13429734148749316948012) (lf 136349911810076)) (node (lf 11879686315) (lf 6241820755) (lf 778303) (lf 136354475212896))) (node (node (lf 30238650343447) (lf 11511308765289616048152) (lf 68725718605901) (lf 3457359)) (node (lf 51131384602653) (lf 56630687948871) (lf 1612345298024710182) (lf 3187075)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 1657386792527724592) (lf 1490998)) (node (lf 96768768688294) (lf 47834326425623) (lf 3350935) (lf 96768768688294))))) (node (node (node (node (lf 4764917767) (lf 62125695688721) (lf 118761685926086) (lf 3547567)) (node (lf 47830836371463) (lf 136901614297241) (lf 68725987057741) (lf 3359063)) (node (lf 8117414157133615939732) (lf 12027736546106405347334) (lf 127558852591782) (lf 3441021)) (node (lf 126456052383911) (lf 14027448519) (lf 7852417075) (lf 126456051843126))) (node (node (lf 11745353873) (lf 1378133375436881971) (lf 66526963769417) (lf 3227941)) (node (lf 48932092911641) (lf 11584834533905444192282) (lf 123709890928797) (lf 3318163)) (node (lf 87971601793174) (lf 7047159881) (lf 136904835915945) (lf 119856431841296)) (node (lf 15637881001) (lf 62128917192721) (lf 136355885252788) (lf 1884262))) (node (node (lf 10805715081) (lf 12416622741) (lf 136904298930329) (lf 3359031)) (node (lf 32437673631771) (lf 68723570745373) (lf 6375989279) (lf 3309929)) (node (lf 123705863954589) (lf 50033081278475) (lf 129758144315562) (lf 136349643374616)) (node (lf 129205167055019) (lf 5839167571) (lf 68727329366077) (lf 136353804124246))) (node (node (lf 1728691) (lf 101167352135846) (lf 120960977617050) (lf 3293509)) (node (lf 120409073885339) (lf 4228243487) (lf 7181492323) (lf 3391859)) (node (lf 1368103) (lf 7315529805) (lf 139104127639757) (lf 113260301500446)) (node (lf 12684992653) (lf 14832804051) (lf 2040049) (lf 138553901154406)))) (node (node (node (lf 109962438246537) (lf 132503030849709) (lf 118761685827734) (lf 3522833)) (node (lf 12282175639) (lf 1116994424628740248) (lf 105180088500219139439820828) (lf 3490135)) (node (lf 1302559) (lf 127008023060679) (lf 62129454243913) (lf 3408255)) (node (lf 7046766631) (lf 53331750412365) (lf 203417436438578) (lf 138550679928886))) (node (node (lf 11678236816) (lf 12550856883) (lf 123709622509781) (lf 3326247)) (node (lf 119307280490633) (lf 103366643826858) (lf 9298167940976811344076) (lf 3490145)) (node (lf 53328528793629) (lf 13490512009) (lf 1925227) (lf 136349106503696)) (node (lf 32438747504683) (lf 123709085573321) (lf 66528305946681) (lf 2064508))) (node (node (lf 97316510998665) (lf 1499191) (lf 9150593986187708924056) (lf 3211577)) (node (lf 50031738724379) (lf 139100906021037) (lf 12986944728738600517712) (lf 3441003)) (node (lf 88521223381137) (lf 12175328519691929477130) (lf 62129722712141) (lf 102265050841116)) (node (lf 1417261) (lf 120410953392339) (lf 1711436585663037500) (lf 128657491050586))) (node (node (lf 14295441557) (lf 1515577) (lf 1810525) (lf 3342663)) (node (lf 14698373275) (lf 1679561) (lf 1892455) (lf 3539315)) (node (lf 30239724199943) (lf 13758980237) (lf 1080994218401956012) (lf 126454441230366)) (node (lf 11142112670088899674150) (lf 14564368533) (lf 3162371) (lf 136355548954736)))) (node (node (node (lf 5033517067) (lf 132503030833297) (lf 66526426882133) (lf 3440927)) (node (lf 118209782161559) (lf 33539064487979) (lf 123709890977997) (lf 3391835)) (node (lf 10551960966121102983190) (lf 126458200129735) (lf 66528037642313) (lf 3539327)) (node (lf 11879653543) (lf 62128917192783) (lf 8121131093) (lf 126456320278586))) (node (node (lf 1187857) (lf 7852171315) (lf 136904298930391) (lf 3359023)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 6510338135) (lf 3309923)) (node (lf 18143888220177) (lf 15638143177) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 58827831894059) (lf 123709085573265) (lf 1693419987324829752) (lf 126457662455886))) (node (node (lf 1269909) (lf 11437260579666835947558) (lf 50033349713947) (lf 3506491)) (node (lf 50031738707979) (lf 1135011022429913260) (lf 12986944727638820388896) (lf 3309933)) (node (lf 1008894837821505680) (lf 129207314800843) (lf 68727060930637) (lf 119857237147676)) (node (lf 4094042157) (lf 119861130461395) (lf 16980353213) (lf 126458870415456))) (node (node (lf 954862087519273109) (lf 66524279119897) (lf 53332555816989) (lf 3359055)) (node (lf 51129505521691) (lf 1630279) (lf 1612345848116297798) (lf 3424633)) (node (lf 10847144907794660253702) (lf 14832738445) (lf 62129722695729) (lf 138549069316126)) (node (lf 11879702699) (lf 1761367) (lf 3260675) (lf 11879702699)))) (node (node (node (lf 112710479126669) (lf 32439284441139) (lf 66526426882121) (lf 3277089)) (node (lf 118209782210711) (lf 32439015923739) (lf 121510733455517) (lf 3539291)) (node (lf 10551960982613777399830) (lf 5973286983) (lf 13282196226605859799080) (lf 100065222246416)) (node (lf 12416589993) (lf 53331750395921) (lf 68727597867093) (lf 1687630))) (node (node (lf 10035389090458612408328) (lf 12416622771) (lf 136903762043033) (lf 3244337)) (node (lf 7969822190145161576584) (lf 33539064438813) (lf 6376087631) (lf 3424615)) (node (lf 10625473221738958618640) (lf 50033081294923) (lf 129207851638955) (lf 119856968712216)) (node (lf 10994736881380184383498) (lf 123709085524113) (lf 136904835801273) (lf 138552290541646))) (node (node (lf 1466519) (lf 101717107957927) (lf 12765570287405265141786) (lf 3178821)) (node (lf 102815008792731) (lf 4228341807) (lf 15101304993) (lf 3457393)) (node (lf 1417385) (lf 5436448843) (lf 13429788191944845393964) (lf 138548935098396)) (node (lf 12684992683) (lf 7852433491) (lf 25636356158) (lf 138553498501216))) (node (node (lf 47830836387863) (lf 101717107974297) (lf 51133398229021) (lf 3490127)) (node (lf 121508719763613) (lf 47834057990151) (lf 127008828350631) (lf 3219847)) (node (lf 127005875314855) (lf 1504253957957607498) (lf 1657386792259289136) (lf 113261912113206)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3416479) (lf 1450033))))) (node (node (node (node (lf 4765048839) (lf 62125695639569) (lf 972895731106496662) (lf 3383707)) (node (lf 47832447049751) (lf 136901614280857) (lf 53332555702301) (lf 3408215)) (node (lf 8117414157133615939724) (lf 12027736550504451858438) (lf 127008761233574) (lf 3539325)) (node (lf 126456052433063) (lf 13893198023) (lf 6644457523) (lf 128655075131446))) (node (node (lf 13892837521) (lf 102816619602099) (lf 66526963769369) (lf 3309861)) (node (lf 101715631349911) (lf 103916399648939) (lf 123709890863261) (lf 3375457)) (node (lf 1318945) (lf 14027399367) (lf 132506789159081) (lf 123154966773776)) (node (lf 15637749897) (lf 123709085573325) (lf 138554908508340) (lf 1917034))) (node (node (lf 11879456905) (lf 12685058197) (lf 136903761928345) (lf 3424567)) (node (lf 50029859676187) (lf 103916399665309) (lf 1843297) (lf 3342697)) (node (lf 88521357598865) (lf 58829979607051) (lf 129207784521898) (lf 138548666662936)) (node (lf 102266259734699) (lf 6107603027) (lf 68727329235005) (lf 138552827412566))) (node (node (lf 945853788618670228) (lf 101167352135830) (lf 120960977551514) (lf 3342661)) (node (lf 12550660251) (lf 630857) (lf 194620672491619) (lf 3424627)) (node (lf 30239724216359) (lf 7315628109) (lf 139104127639725) (lf 117658348077086)) (node (lf 15906349229) (lf 16443416787) (lf 2040033) (lf 131957099724906)))) (node (node (node (lf 109962438312073) (lf 97318524493969) (lf 118211594469526) (lf 3244315)) (node (lf 14429659287) (lf 1116994424628641944) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 18144022454295) (lf 127008023109831) (lf 62129454243881) (lf 3441023)) (node (lf 3825606697) (lf 62127843434573) (lf 203416228479026) (lf 1523770))) (node (node (lf 13825720464) (lf 1482805) (lf 136903762043093) (lf 3162411)) (node (lf 119309428007061) (lf 103366643826842) (lf 9298154428528259072156) (lf 3514795)) (node (lf 18144022437905) (lf 14564335817) (lf 59930565173323) (lf 138548129792016)) (node (lf 58827026571307) (lf 132505178595529) (lf 1693419988130267224) (lf 117661569302606))) (node (node (lf 114908697043081) (lf 31339772796951) (lf 1794139) (lf 3277113)) (node (lf 32437673615371) (lf 139100906021021) (lf 12986944728738600517664) (lf 3457387)) (node (lf 123705863938201) (lf 120410416455883) (lf 62129722712109) (lf 1277980)) (node (lf 3288703019) (lf 14430150867) (lf 1711436585662906428) (lf 131956025983066))) (node (node (lf 14295474325) (lf 66524279136309) (lf 53332555817045) (lf 3162443)) (node (lf 981886983952629915) (lf 1745097) (lf 57731273482311) (lf 3252619)) (node (lf 56628540203047) (lf 14832771277) (lf 1135037413930401964) (lf 128653464518686)) (node (lf 1360121175547961386) (lf 16443482325) (lf 3187075) (lf 138554572243056)))) (node (node (node (lf 15944059559947) (lf 132503030800529) (lf 53332287348809) (lf 3490079)) (node (lf 12282224791) (lf 33539064487963) (lf 139103322218715) (lf 3440987)) (node (lf 86441664369572614550798358) (lf 126458200178887) (lf 66528037642281) (lf 83572547584016)) (node (lf 12416524455) (lf 53331750412305) (lf 8121131061) (lf 131953878499386))) (node (node (lf 44533509529617) (lf 4094107701) (lf 123709622509721) (lf 3408175)) (node (lf 7969714099905612644488) (lf 1548349) (lf 6510338127) (lf 3342691)) (node (lf 53328528777241) (lf 15638012041) (lf 1630361895557480490) (lf 1245208)) (node (lf 58827026554891) (lf 132505178595473) (lf 16712016089) (lf 128656685744206))) (node (node (lf 1466517) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3522875)) (node (lf 10404224882845128286218) (lf 1135011022429913244) (lf 15101305049) (lf 3285391)) (node (lf 1008894837821472912) (lf 119860593524939) (lf 68727060930605) (lf 123155772080156)) (node (lf 7315267629) (lf 1744981) (lf 139104127525053) (lf 128657893703776))) (node (node (lf 1237015) (lf 66524279021593) (lf 68725718605909) (lf 3408207)) (node (lf 51129237069837) (lf 47834058006599) (lf 1612345848116297766) (lf 3449251)) (node (lf 10847144912192706764806) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 1425454)) (node (lf 11879702695) (lf 48934106587159) (lf 3293443) (lf 11879702695)))) (node (node (node (lf 112711552868493) (lf 3691421747) (lf 66526426882073) (lf 3293473)) (node (lf 1253401) (lf 11584834534455804051498) (lf 139103053766861) (lf 3244381)) (node (lf 10805829787) (lf 4899528713) (lf 132506789404873) (lf 102264245534736)) (node (lf 11879653513) (lf 62127843418129) (lf 68727597867061) (lf 1753174))) (node (node (lf 9731940489) (lf 12685058227) (lf 123709622493337) (lf 3277107)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 6376087583) (lf 3457383)) (node (lf 10625756950164750401552) (lf 58829174317131) (lf 129758144512202) (lf 123155503644696)) (node (lf 102816082665643) (lf 132505178546321) (lf 1121530463204868280) (lf 119861129461846))) (node (node (lf 1728663) (lf 101717107957911) (lf 121510733439179) (lf 3195205)) (node (lf 120407194837147) (lf 4228341791) (lf 15101272225) (lf 3482023)) (node (lf 1482921) (lf 6241755211) (lf 139104396091627) (lf 100066161770526)) (node (lf 15906218155) (lf 6241853525) (lf 2072825) (lf 128658296356966))) (node (node (lf 47830433718279) (lf 136901614297269) (lf 68725718605853) (lf 3539279)) (node (lf 121508719730829) (lf 56630151012359) (lf 127558852821190) (lf 3375485)) (node (lf 127005875364007) (lf 1504253957957607494) (lf 1085497268139327664) (lf 117659958689846)) (node (lf 26941189365777) (lf 12617996333166656897046) (lf 3449251) (lf 26941189365777))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fce39082050eed 0x1fd61ca84b706f5 0x15f23fbc32f05e5 0x1c2c35c47f98fe6) (w 0x184638586108d73 0x1fb43ec84270e85 0x1fee06082ae8e87 0x1b6a3fec6f70de9)) (q (w 0xbca36dc6f50dee 0x1bdc35547ff8876 0x134c401c6f51003 0x201e28585ae900b) (w 0x1772404c6110d4d 0x1bc2405c6070e12 0x1c2c353480d8e16 0x20463858708901f))) (q (q (w 0x134c409c5dd0d4e 0x205e35c86f0902b 0x1afa328c70b0ca1 0x206627d86bf8c02) (w 0x1774408c8110de1 0x191640686449037 0x99a406c35508c1 0x66c295481d84da)) (q (w 0x208638586d8903f 0xec417948238e12 0x181430c48258756 0x198437786d2904f) (w 0x182a2aec2eb0aba 0x5bc0f6460b8d5e 0x1b4e38985dc83db 0x18642ee86050e29)))) (q (q (q (w 0xe9409d84d28c33 0x20ae16e87769053 0x1dec416c2e30ec5 0x102404a8093105f) (w 0x1064213879f0e6e 0x12d43df48318822 0x3a423248338966 0x20de0698118906b)) (q (w 0x5f428281a504c9 0x1fe628587f89073 0x1d4a41dc1b503dd 0x1efc39d84750282) (w 0x134c2688419084e 0xaec2e64753824e 0xcbc206483d8b3e 0x1b6c2bc483f864e))) (q (q (w 0x21062a5850b0b6a 0x46a3fdc2b70ff5 0x210e171813100f6 0x1eb2422c14f0f45) (w 0x211e3d087a3092e 0x1f72424c17f0a01 0x17a43d4484b8bc2 0x1e3a427c7a3109b)) (q (w 0x1aa2428c7ad059e 0xaba429c7010e06 0x181c37f4855859e 0x216635786ac90af) (w 0x19f233dc6df0cf5 0x17fc323467d8d5e 0x1a4e38586928c8f 0x180c32a485b8d4e))))) (q (q (q (q (w 0x194e381865290bb 0x217434d485f8c26 0x218634986fe90bb 0x18a417585fb0ccd) (w 0x21961d682f290c7 0x2192433c30f0711 0x1c3c2ee4865892a 0x127c1a784668e1f)) (q (w 0x1ffe21887fe90d3 0x1e7a435c6010c71 0xbca436c7a3096a 0x21c63ce886f874e) (w 0x21ce3b184c30f3d 0x1a22324c6030c91 0x21de30a88758dee 0x1c2c34248798802))) (q (q (w 0x185243dc6f10d0b 0x192412d46158c8e 0xb7c3b146498c2e 0x18e436f871090fb) (w 0x21fe0f886398bba 0x7c431dc6050c75 0x220e43a86789103 0x9aa442c37f0802)) (q (w 0x127c179488782fe 0x222e111825a9113 0x1e0c3bf84190f15 0x223e34286a6911b) (w 0x185a448c7030e01 0xb6c44546038c06 0x193437e86228c2f 0x124c179488b82b6)))) (q (q (q (w 0x225632e82ea9127 0x17ee0ad85fb0c51 0x18a62fe86e50b19 0x22c09248978d0e) (w 0x1e3c44dc0e71133 0x227e40984d0913b 0x1e82450c3d30811 0x7140fd48a387a6)) (q (w 0x229e1708776914b 0x22a63ce877b0056 0x22ae303867506fd 0x1a9a456c1c50a89) (w 0x3a409248af9156 0x1342459c0971163 0x1c2c33a48b5896a 0x1a5245cc6a7116f))) (q (q (w 0x22f634388bb8e06 0x46a089c6150225 0x5fc282487990f2 0x23061e487ca917f) (w 0x17a43d5850b0f51 0xf243d048c38bce 0x1d8c1728776918b 0x232628584f8918f)) (q (w 0x1e7c07484bb0f41 0x1e7c442879c9197 0x233627287d6910b 0x233e3ab80c70f91) (w 0x10c4468c3cf0811 0x1c4e357871291a7 0x99a30cc6190235 0x235e04688d5845a)))))) (q (q (q (q (q (w 0x1f22300c6010db9 0x1b763ab87dd08fe 0x1d5e0ee81e70a89 0x1b2246cc5930b65) (w 0x1b6c2da46c98e16 0xa3c0af828c8db7 0xa3e37888d8851b 0x1b9a46cc3c308d5)) (q (w 0x1c2c37146e78dee 0x236e0a081248e17 0x23760ae81610515 0x1194235836906b1) (w 0x173a470c02b11bf 0x17f438088e38b26 0x1e040b787ca91cb 0x14c436486fe91cf))) (q (q (w 0x1b8e42b86e291d3 0x16d226ac80309a9 0x17fc38248038de2 0xaba2ffc6f50b9e) (w 0x1bca37ac23d0486 0x1bec2f647059122 0x56c000862110af 0x23b60d781b711d7)) (q (w 0x16ca477c5090b61 0x109c2d948f18b2a 0x23d62c9877291e7 0x7ca47bc7030dc9) (w 0x1c0c35d48f9836a 0x23d43ba46e58dca 0x17bc2f6800091eb 0x17be2c9858c8bdb)))) (q (q (q (w 0x18da47dc4e50a6d 0xf9425848fd8e06 0x2406111825691ff 0x195a481c3af05e5) (w 0x15242e846058c0a 0x23ce13988f28caf 0x1bfa26ac42709aa 0x8142be46518ca2)) (q (w 0x157c2a04905874a 0x19d641086748abf 0x14fa36dc6db0af9 0xabc0e348218bae) (w 0x126e24d8888920f 0xf4c235488988c2 0x17c092490981da 0x1ec08982569217))) (q (q (w 0x1192089c22304e6 0x1b7c367490d81da 0x90612085a48d9f 0xa7a2d2c7030d95) (w 0x23f436546df8c0a 0x23f62ed853703de 0x19ba340c6fb0d01 0x124c432466f8df6)) (q (w 0x243e1aa846a90cb 0x21cc488c02b0eed 0x24562a585d09227 0x118448bc06308cd) (w 0xb6448385469233 0x5740af806509d2 0xac465818308d6 0x125424b82f30616))))) (q (q (q (q (w 0x21b448c84990926 0x13043ce835510e6 0x232e3cf84bb0f42 0xeb41d388931231) (w 0x21b41aa88cb0712 0x12ec3d084c10f3a 0x137448548938f3e 0x232e074846708d6)) (q (w 0x12ec3d0887310da 0x13fc3d249078f3e 0x14c428488c309c6 0x17f436c86cb0af2) (w 0x7c431a86370c0e 0x9c48983870fe6 0x1e7443985db0056 0x152c19d879f0982))) (q (q (w 0x178c3d685e90f52 0x1e9c0b285fd90da 0x1eaa303c9071126 0xfb403a463584e6) (w 0xbca03ac067048a 0x103c2048309085a 0x1e841a783d3048b 0xc4a1f6c763097e)) (q (w 0x1b2e20486378652 0xf4c0bf8893881e 0x3a4092814b0062 0x12f43b187a1013a) (w 0x246e303879d098a 0xf4c48ec387081d 0x12dc3d0879d0136 0xc24206491f8966)))) (q (q (q (w 0x18c20749218866 0x1032491c125070e 0xfb449184df070e 0x247c3d1891b0136) (w 0x137448c43ed8c0e 0x15ea48dc0e9024a 0x27448d491f8a96 0x13143b184b70f46)) (q (w 0x181c1f684bd0f42 0x136626c84089237 0x11aa35ec6f70d79 0xfb422780e91146) (w 0x137c09246f78c0e 0x274493c409124b 0x1e8425987a30c0e 0x65c13349298dee))) (q (q (w 0xac030892b8306 0xc3c494809d0f3a 0x27448d879d081e 0x219c0c149298c0e) (w 0x1944388267032e 0x2484494802b079e 0x1bdc3d084b30f46 0x1e741f68607013a)) (q (w 0xeb443846f79236 0x125423348718f3a 0x24b624a82f29253 0x1182497c49308c1) (w 0x26c1228931892a 0x12fc3d187a107a6 0x1e7437b87630972 0xfb630383ed1236))))))) (q (q (q (q (q (q (w 0x181a37bc2c10e9d 0x181c21680990812 0x24bc3d084bf0ec6 0xbca48dc37910e2) (w 0x3a4235493387d6 0x24de3d08763126b 0x24e63d184b30972 0x24c4179491b9236)) (q (w 0xc2425f87a1125e 0x61c01583890ec6 0x246c433893907da 0x12f449b491b8c0e) (w 0x246e48d879d098a 0xe22497c9210f39 0x24de3ce88710612 0x24e648d83cf0c0d))) (q (q (w 0x24ee01584bf0ec5 0x219c1e981870f42 0xfb4303879d10e2 0x228a49cc9391236) (w 0x181c48d8939097a 0x24f62f187ac9273 0x12cc451493f8b26 0x246c49c87a31283)) (q (w 0x1364232491b8c0e 0xf4c1c386ca89b3 0x24e61b484648d97 0xc34204842d05e6) (w 0x26407483d30d96 0x12f43b187a30f42 0xe1c3ce84c5096e 0xbca365c91b0c0e)))) (q (q (q (w 0x1e8c3ce842d069e 0x2643b184b9098a 0x181c1e9840f080a 0x13fa4a1c6cb1236) (w 0xbcc1a8894589d6 0x604207819b079e 0x1e743b1802b0132 0x250c3d084bd097e)) (q (w 0x181c48d86cb07da 0x1d8c04c8920928f 0x12cc25f83570f46 0xbb448d8607089e) (w 0x1d8c25c87a29293 0x103c20280990866 0x25243d083d31297 0x251e3658607128e))) (q (q (w 0x1b2e365894b0c0d 0xf4c3d0893b06ad 0x246c30382ed0d96 0x181e1f68947030e) (w 0x12fc365c9430f41 0x1e7425e86ca9237 0x181c48d87630056 0x61e1f68947030e)) (q (w 0xbca1f6c40f0f3d 0x1dea216c42d0866 0x10ce136827304d2 0x9aa303c5070f49) (w 0x210430346cb8436 0x1cdc20f843309d6 0xd5409287a70292 0x9c3d087f301d2))))) (q (q (q (q (w 0x1e7c43984bb0056 0x179c3d58387030e 0x178c3d685e90f52 0x12fc49187628c0f) (w 0x137c216834f0f42 0x181e1c38607081a 0x21b43d18941081d 0xa42303c3870c0e)) (q (w 0xf4c493484182ba 0x1e8c262876301d2 0x1e7c25e87a1096e 0x181e303879d0982) (w 0x1e3a48dc42d0819 0x15143d34923836a 0x250e30389189277 0xf3c4a3c8710711))) (q (q (w 0x12ec3cf84b30f46 0x1e8425e879d0c0e 0x12ec3cf840f1286 0xbca4a1c9430f42) (w 0xdbc207883f07ca 0x181c3ce83891286 0x1e8424a891a907f 0x20fc25b84bd0f46)) (q (w 0x124c4a3483f9286 0x130425d879d0f42 0x250c41f879f10da 0x1314497483f8c0e) (w 0x1dea48dc76310e6 0x1eac094826b0226 0x1e3c21b84350e6e 0x18c07680610812)))) (q (q (q (w 0x38c3b188730e9e 0x1e840c385db01d2 0x124c49641138182 0x24be2f387aa925b) (w 0x137409249438b26 0x124c24a82f31236 0x44c23381130f42 0x1be2089c6070f42)) (q (w 0x16c4440c16f1102 0x10cc13585930ef6 0x524204873700ca 0x230c0c385db09be) (w 0x178c3d685e70f56 0x1dec44085b49237 0x18439b826b0866 0x13840928411086e))) (q (q (w 0x1ea401387f31236 0x179c2f488c30f56 0xac3bb81870bb6 0x219c3d284bf0ec6) (w 0x12ec3cf84bd0f3a 0x492219c6070226 0x246e204888180c6 0x1d8c21984d709ba)) (q (w 0x44c25d879f097e 0x10ce157878e8227 0x20fa4a3c41f0b65 0x25263ce8113070a) (w 0x252425e80e90f41 0x252425e87a108ce 0xf3412249498c0e 0x1e843ce8871074e)))))) (q (q (q (q (q (w 0x1d8c43984bf098a 0x1e72122c1131292 0x124c3d084bd070a 0xc9c122836f05e6) (w 0x11aa089c83f0226 0x12e43b180e91282 0x1e8c25987a10c0e 0x1d8a089c11310da)) (q (w 0x1e8c25c82458132 0x117c49b43858226 0xbcc1bc8309080a 0xe1424a842d0926) (w 0x1e9427287a6870b 0x1e74262824488bf 0x11921c2c113070a 0x17c1c2811300b6))) (q (q (w 0x179c3d143858226 0x1e8425f82448927 0x21ca122c113070a 0x48e08982450246) (w 0x14d21c2c8e90ba1 0xb0c47646078d9e 0x141c271838511fa 0x5bc2a587f30f4a)) (q (w 0x244c013816702da 0x17f43d483870056 0x211c24c874f0bd2 0x61c091846508da) (w 0x1e9c19d84b510da 0x1e7404b877b06aa 0x1e7c25d87a10982 0x17c12288730226)))) (q (q (q (w 0x91448341138226 0xeb443741138226 0x61e0cb81828247 0x184122c92b04d5) (w 0xe1604b81250587 0xbac00088570cb9 0x197610e88ea8bfb 0xc4241fc86302b5)) (q (w 0xe9426948578652 0x1b8635786e090c7 0x127e24f835308cd 0xe22436c1491135) (w 0x24e4235486f86aa 0x21ce27e84e890e3 0x184a474c22904cd 0x20442d948fd8e06))) (q (q (w 0x241e2c988118bba 0x1c32409c813099d 0x177422b89139176 0x24e62598473126f) (w 0xcf619e83450bf9 0xcc619883270a09 0x46a4a0c4350811 0x163a4a4c2570c2a)) (q (w 0xad24a5c537053a 0x2536075846b0a7a 0xe541be88b90999 0x25462a58530929f) (w 0x223e200888f09a5 0x254e06982df022d 0xbca34ac8fd0d29 0x116a47ec443087e))))) (q (q (q (q (w 0x16d24aac343018e 0x20162858427100a 0x103a007c00f00a1 0x11cc22d4957861e) (w 0x256e2f182d892b3 0x25762c9826d0b65 0x133a4afc70d0bb9 0x1baa4b0c45910b6)) (q (w 0x258e34d85890d5e 0x19ca4b2c1a30019 0x41a585f90cb2 0x25a62b2853e92cf) (w 0x15da356c6e10d59 0x133a370c50d0742 0x15da344c6891002 0x11d44094801872a))) (q (q (w 0x5f4290850092d7 0x25be1c884d292db 0x1a324b8c1950305 0x1004389c5dd0e26) (w 0x25d6244881292e7 0x1c324bbc4731025 0x1c062ee87010e06 0x199c17547038b96)) (q (w 0x1c3637f85cc8ccf 0x13324bcc8530b95 0x1a32384c709101e 0xb8c4b9468d8d5e) (w 0x181438a480f810e 0x25ee2ee82a512e7 0x1c54325c65b0c95 0x9cc4bec5dd04ae)))) (q (q (q (w 0xb04150497f8102 0x260e18a83889303 0x134240dc81b100d 0x21c08b498590b6) (w 0x208e41185dc930f 0x9a24c4c50b09e9 0x17c133498b833a 0x263e0be8500931b)) (q (w 0x13fa330c66105d5 0x207c28349918622 0xa14134481f89fe 0x26561a889829327) (w 0x116a498c3531261 0x254226499781a6 0xbaa4ccc405081e 0x75c2ae46658cca))) (q (q (w 0x157609684ce83af 0x13d427d818d0a39 0x1c2638485dc9337 0x26761be88b909a1) (w 0x1a6a457c8af09a5 0x25cc2ee469b8d5e 0x25ce04382568d5f 0x14fa4cfc07307e5)) (q (w 0x1abc15049a186ae 0x177448984588d5f 0x268e02e81249227 0x10124d2c2fb06f5) (w 0xbd41bf49a7861e 0x210e25c88429353 0x254a469c08f11a5 0x12cc4ac4953897e)))))))) (q (q (q (q (q (q (q (w 0x261e171898692b3 0x20ba3a9c8330ea5 0xb8c4a44833913a 0x223e25a888e9293) (w 0x25824bbc4b312ed 0x44c44249618966 0x17de2fb8000910b 0x22fcc5f90001)) (q (w 0x17cc00045f18be2 0x62fa80008be7 0x56a2fac62102b5 0x18940ad46218c46) (w 0x56e313815a8c47 0xbaa312c65f05d5 0x1c542ee42eb8cc6 0x177638885dc8c4f))) (q (q (w 0x1aca306c65b0c19 0x1bec334465b8df6 0x18be37d862e8cbf 0x18822f8c6fd0be1) (w 0x1bf431246218dfa 0x17ce37785f28c4b 0x1982311c6ef0c45 0x1b5c00046618dde)) (q (w 0xbae36b82ea8003 0x17da30fc6a50c3d 0x1a9433245f78d4a 0x18b632c862c8cc7) (w 0x190a319c6590c65 0x19642fc46438cb2 0x9061f382408bf3 0x253a1f3c4c3130d)))) (q (q (q (w 0x130c4074659896e 0x19a617a83888ccb 0x1774352c67b0701 0x1b5e1a189a48d67) (w 0x2602377c8bb0ced 0x144c41f46fb819a 0x17c12246fd8a22 0xabc0ee81c88e23)) (q (w 0x203e0318715856a 0x1fee2e787fb08b1 0x260a4a7c8230af5 0x220c1c04981869e) (w 0xd6e1ad8388930f 0x269608d80850bf1 0x26ae17e82f70bf9 0x14124d6c5f90d6d))) (q (q (w 0x26be17a850902ca 0x11924a7c54b129d 0x45a4d8c0c10786 0x173a4d9c6d30c06) (w 0x1bbc22b49b59122 0x21864308458936f 0x22f622c88bd07fd 0x26e61e4841f00fa)) (q (w 0xb0406688610b9d 0x26d64da895e90c3 0x115c2c4852f0b95 0x161422c452f9122) (w 0x4524ddc5cf0df6 0x77c2b8411590ee 0x26fe29f8547137b 0x15da4e0c08107fd))))) (q (q (q (q (w 0x17fc2d949c38a92 0xbf417b833c8bff 0x271e33186c4938b 0x7642ad86630da9) (w 0x188436185188ab7 0x1b564d684e68d87 0x21824d6c00d0175 0x155441f486188fe)) (q (w 0x152c2bb49c98aae 0x27361e184089397 0x26ee23f80cd1375 0x273e063847f08b1) (w 0x1a5a388c0650e21 0x258c22b49d18dce 0x274e17a840e92c7 0x1c2249bc343126d))) (q (q (w 0x64c28c4709872a 0x275e049840893ab 0x12ae25484ab05e5 0x16c24ecc4e30b1d) (w 0x276e28b857d031e 0x10124eec54b0b95 0x278620689df80be 0x278e186851f09fd)) (q (w 0x13fa4f2c4e70b15 0x24c20649e7861a 0x27ae04a840c93d3 0xdea4f6c30d0a09) (w 0xd621b1c36306be 0x27542d949ef86d6 0x93c11249d58b5e 0x198434f848e93e3)))) (q (q (q (w 0x198635a84e6891f 0x15862b083530a7d 0x15dc2be836703ad 0xbd420641d78a16) (w 0xd9c1af85308d3f 0x27d62fd86c693e7 0x27de2e78853099d 0x6a24eec59313b9)) (q (w 0xcac28041a98012 0xb340e449f98a0e 0x39415749fb856a 0xd4c48b893093fb) (w 0x1841334931892a 0x280617d83fc93ff 0x15da407c065101d 0xc344f04a038aaa))) (q (q (w 0x273603b89cc940b 0x281e10d83c30b19 0x2fa504c33b08cd 0x58a505c0bd00a6) (w 0x12741794a0d859a 0xdcc4de4a0f8942 0x146a4dec53f0a8e 0x26a4206451b938e)) (q (w 0x271e1e184609353 0x10be21c842f05e5 0x279a21cc52309fd 0x104c26645238a46) (w 0xca44c849e78902 0x11041794a1189fe 0xdbc3fb4a13888e 0x38c23247f787d6)))))) (q (q (q (q (q (w 0x25a61a98968942b 0x285e15680610561 0x6e250cc2fb06fd 0x162250dc5f50c5e) (w 0x13fa50ec70f0dce 0x8b41354a1f8a12 0x169a511c09b1443 0x2405e4a258492)) (q (w 0x133c42d845a944f 0x28061e48a009453 0x2802515c0c10249 0x1ec08b47138e26) (w 0xdcc1b58460945b 0x28c61b782f2945f 0x19a24e5c3951395 0xb044dd46698676))) (q (q (w 0xff433484569377 0x2462334c6850d26 0xc3c27f4a33937a 0x28de1f1880c946b) (w 0x234251cc34f1231 0x77c0e34a3b8132 0x2254337834a947b 0x270620d89c08cdf)) (q (w 0x28fe08c80c31349 0x119a520c3551465 0x87c2c54a43941e 0x141824a458b36) (w 0x28da182c3ff07fa 0xc2c1c44a3787d6 0x292612085d8948f 0x245e1aa89171019)))) (q (q (q (w 0xc0a036c06d00cd 0x13dc31280070cd6 0x2936312866a9497 0x5ae289816b09ed) (w 0x19a2527c0870235 0xda449946698792 0x294e1a8838894a3 0x26521d4c3a91205)) (q (w 0xbc4224490385da 0x15242bf444985da 0x18fe31f8224932b 0x118a52ac41909a5) (w 0xfca52bc40f070e 0x17c4d34a598b46 0x255a4d3c30f081a 0x75a52dc06300b6))) (q (q (w 0xcd440f4a5d884a 0x1a343754a5f89fe 0x298e185843894c3 0x15f2532c1950301) (w 0x1ab61d288630d5a 0x27a2533c3c907fd 0xf241fe49e98ffe 0x29ae04b812494d3)) (q (w 0x894321c6430ccd 0x29be33e86d094db 0x1aa2538c6050545 0x27da472c4cf11ca) (w 0x4e44fb4a738912 0x164c2ff4a758912 0xcd40d0852a8bff 0x167c2ce89c894ef))))) (q (q (q (q (w 0x145c13b85b494f3 0x29f6066845894f7 0x11aa53fc4370819 0x2a061e9840f070e) (w 0x103c20882f5115d 0xad2541c4b70812 0xb042e84a85838a 0x145428b89c8950f)) (q (w 0x145e2c9878a8a2b 0x173a544c0cf0bf1 0x3442fb4a8b8472 0x129c25282f2951b) (w 0x2a3e075846a894b 0x2a46158823f0569 0x2992549c0e50561 0x11d44b04a6583ee))) (q (q (w 0x2a5e0e282b0952b 0x21e254cc5930b5d 0x5ec280487980fa 0x133c42d84569537) (w 0x280254ec47510b7 0xd5a4c3c2fb130e 0x28062a3854106d6 0x13e245cc8b906f9)) (q (w 0x42a40bc5b5102e 0x61254fc10700aa 0x16ac2e54aa18336 0x2a960bd81fa9547) (w 0x40c08281e50045 0x31c25f8118954f 0x2aae27585069553 0x1192556c49b08c9)))) (q (q (q (w 0x13da557c2f307d6 0xebc1c44ab18d7a 0x1b9637285889567 0x16442df4ab589f6) (w 0x2ae619d8388956f 0xb6255dc63b03dd 0x2afe0f08abd847e 0x11ac23383e51461)) (q (w 0x2b0614282669463 0x22c2561c5530b99 0xf4c44948b18132 0x2abe4388aae958b) (w 0x602563c17f04d1 0x66e27f85070336 0x14fa564c22304a9 0x49251ec547147a))) (q (q (w 0xc3c2834acb8132 0x2b3e3678536959b 0x66a198c1650661 0xf0c2c74ad1861e) (w 0x5c40b488ea95a7 0x1c7e102871e82d3 0x150a56ac2230b19 0x2934181454389d2)) (q (w 0xcd4195840c949b 0x2b5e0f385708657 0x17ba34fc4110d3d 0xc345574ad98436) (w 0xf4c56dc40f0812 0x37c251846695bb 0x27ee4fd82ae95bf 0x9a4570c05d04c9))))))) (q (q (q (q (q (q (w 0x1c1638285cc95c7 0xb6c10e82bb053d 0x1b2e0b286ca843b 0x5de2f8862b02ed) (w 0x23aa572c3290629 0x151a00bc0170032 0x15f200cc54106d6 0x229c3bd436b8732)) (q (w 0xe5445c84d2914f 0x2b9e04383fe9173 0x1e8c3b181330e41 0x24a61a9892895d3) (w 0x133a575c0dd0249 0x158c2a04aed8912 0x2526043894895df 0x1e72578c39506f9))) (q (q (w 0x2bd62bb8af3872a 0x642a08ad70561 0x1b7e36f862695af 0x116a455c2fb1155) (w 0x26162ed8475130a 0x6e457bc5f70c61 0x2bee07582b495f3 0xdf257ec0e91131)) (q (w 0x176c22d8aff8dde 0x2c0e42c86ea9603 0x16c2582c4e90a81 0x6fc0b147058e0a) (w 0x9f41408a17160f 0x21f43c788c7105e 0x2c2e1668a169613 0x231c43e878f160e)))) (q (q (q (w 0x20bc13e828102c6 0xf2417a83ec961b 0x1a4c35c89cf09f6 0x142c38243ed8bb6) (w 0x20c42ae47058a96 0xfb43d1847f0d4e 0x3b403185e90f42 0x164c27287050f52)) (q (w 0x9b43d287ab0bb6 0x1e9a1f6c2b50f5a 0x98412e83ed160a 0x1d3c0fd816502fe) (w 0xadc0f082cb03ce 0x2c1c0b18b0d1612 0xa1414087630f1e 0x21f4463882f04fa))) (q (q (w 0x162c37188e287db 0x9ac3d1821b0912 0x1e3c165874f0bd2 0x1ea40fd877705ba) (w 0x1e942c984e50e0a 0x77404887ab056e 0xad22aec16303c2 0x1c160ee86e381ce)) (q (w 0xb5c0a080db0249 0x9740b185c10e0a 0x9b414080910aba 0x227216bc24307da) (w 0x237416d82d90282 0x17041f682d70ef6 0x6140fd42d78486 0x58c0ee81e10abb))))) (q (q (q (q (w 0xb5c1428289114e 0xf4c20342d78486 0xbec1a1879f0f42 0x22dc1bf837d05ea) (w 0x1d3c24484d10d4e 0x227409381410162 0x21b404587a3072e 0x176c01288a90e42)) (q (w 0xb6c3c788a707da 0xd0c3d047058ef6 0x1c1638287a49613 0x26161a183971309) (w 0x1e8a586c0e7055d 0x1e7c20c8b0f8bd2 0x142c20887a913ae 0x1c2c37885b10b66))) (q (q (w 0x1942c984e50b16 0x1e941f6826d0436 0x9ac38282850f56 0x2c4638283ed0122) (w 0xf24589c59310c1 0xf2455a4b158f3e 0x25443d44ab585f6 0x1ba43d186cf0bd2)) (q (w 0x176c4b1858908e6 0x103c31b89d692c7 0x2ad43cf89630786 0xde40b287a509ca) (w 0x3344c246378686 0x5243a787210f46 0x258e0938141028e 0x1c141f680910c6d)))) (q (q (q (w 0x60a31bc5931622 0x18dc3ce89858056 0x18de588819707da 0x29d455ac4190f3d) (w 0x1e8c03382c107a6 0x524054878f0e9e 0x2bf439082ab0282 0x60c0fc802501d2)) (q (w 0x24412e86370f42 0xfb42ed85930e0a 0xb5e588819705ae 0xb5c3d582850309) (w 0x26720c2cb11032e 0x1c8409c82d7872e 0xac416580250e9e 0xb6c3c78b0701ce))) (q (q (w 0xa1c453877b02c6 0x65c1f685db050a 0x8f412184328c6f 0x1dec14582db0867) (w 0xad40ee82ae8e0b 0x58c3bb82dd0f1e 0x1c1413e825d02fe 0xb6c4194705832e)) (q (w 0xb743c74a758ef6 0x2c460bf877701ce 0xb6c58bc0e70f1d 0x11aa588cb110ef6) (w 0xd0c3d082b500ca 0x1a9c45b837d0676 0x22a40fc839709a2 0x1d3c39087a30912)))))) (q (q (q (q (q (w 0x5040a381490f1e 0x1dec53a82db024e 0x61458885db114e 0xd0c4ce4b1987da) (w 0x1c124cec5db072e 0xfb45888b19050a 0x8b43c74705830a 0xac3bb826b05ba)) (q (w 0x1e3a58cc79d1152 0xbd45554b1b9056 0x134435388b706fe 0x1e8c2448b19072e) (w 0x524053874f0e42 0x176c0938141028e 0x1c140c2852d07da 0x6164fc8310814f))) (q (q (w 0x29c58cc0e70249 0x29aa58ec78f07da 0x1dec58fc26b00c2 0x1c140538b1d05b6) (w 0x29e1f6808b07da 0x70c510825d0dc5 0x9f4140878f02c6 0xfb43bb88a705ba)) (q (w 0x2bf212ec0a70f4e 0x1e8c3d086e38292 0x16ca382c48908fe 0x22dc3fe89a9156a) (w 0xe5c26886a70d56 0x49c0a480b10f46 0xfb413685db024a 0x1c84015879d0e0a)))) (q (q (q (w 0x2c7612e83ed004a 0xfb458e88db0e9d 0xbec3cf4b1d8b26 0x1c1431b4b218f4a) (w 0x1d5c3a781fb0676 0x285c3d182cb03c2 0xb6c0e0878f10da 0xa1c144877b02c6)) (q (w 0x1e7458e87ab050a 0x1e9c12e83ed0056 0x9f43bd40a7814e 0x7043c7816305b6) (w 0x224c58a4637838a 0x1e92382c5db09da 0x1eac13587051622 0x1e8416d877b050a))) (q (q (w 0x18c074889d0e9e 0xac08f806101b6 0x22c1f6825d014e 0x90c15640a787da) (w 0x1e8c23a8b0084bb 0x1e843d485e30732 0x36c07485e10e9e 0x228c3cf47058182)) (q (w 0x1d3c418841908ea 0x49c0a088b909a2 0x22c2f181250f46 0x176c1be88b70d4e) (w 0x227619d879d0732 0x1c1444e85e10f51 0x18dc2b385450676 0xa1414081630f56))))) (q (q (q (q (w 0x1e7405387ad04fa 0xfb401287210056 0x6740cb81fa8c6f 0xb34451c1630e0b) (w 0x1e3c0e28a170486 0x1eb431b877b05b6 0x39c1584637814e 0x1e3c0b181c3059a)) (q (w 0x229c16e827d0502 0x1eb41f686370eee 0x8b45864637814e 0x29c3d682cd07da) (w 0x22e613e828102c6 0x56a580c2f50a0d 0xd842be8663040e 0x1c842998537074a))) (q (q (w 0x22042c781470536 0x109421085970786 0x1bc42da85b11062 0x1ae42d288f70db2) (w 0x142c27284f70d76 0x9ac0b2817f0f4a 0x24431b87a704da 0x73414287ab07da)) (q (w 0x1ddc13e828102c6 0x1ea42f187a305ba 0x81e05387ad0bc2 0x258c44e846b0f41) (w 0xac012879d0e42 0x81c0308065024a 0x29c3d685e10f52 0xfb404886370f4e)))) (q (q (q (w 0xb743bb82850f56 0x2aaa103c8b90f1e 0x22a214dc7a5030a 0x1c843d18475133a) (w 0x5040a381490e9e 0x18dc3d383ed024e 0x1e841038a75040e 0xbec28187a485bb)) (q (w 0x1a9c45b837f05ea 0xf4c3cf841909a6 0x1e8c1538067072e 0x7ec3d581270152) (w 0x20cc045886d0e42 0x67414481a5032e 0xb340b180251152 0x29c3d685db0486))) (q (q (w 0xfb416e80eb114e 0x81c3bd82db0f1e 0x2382053c63709d6 0x3ac05382af00ca) (w 0x1dec16d878f05ba 0x18dc1f68207114e 0xad40e1880e814f 0x81e23a899c8153)) (q (w 0xa9e0e085670a81 0x1ee212ec23d04b9 0x1d7216ec397074a 0xc21f6c47308ea) (w 0x2612281c89302fe 0x2c44449456792ae 0x18c13581970ace 0x1cf231bc09d00c2))))))))) (q (q (q (q (q (q (q (q (w 0x201235dc7d1084e 0xe5c457475d8732 0x177c3d648318bb6 0x109c23987ab1067) (w 0x134405387370f42 0x20c44d488b70d4e 0x49409385db072e 0x102420682f507a6)) (q (w 0x1c843ce87a3013a 0x1c8244ec02b004a 0x20c43ce48af804a 0x9ac032840f05ea) (w 0x22e6208812702fe 0x1ea408485e10959 0x584121875d0046 0x1e743d282910f56))) (q (q (w 0x113417681590e6e 0x49c053826d0bb6 0x1641e783d3024a 0x224c032826b032e) (w 0x49445c85bb013a 0x1e8c0158025013a 0x8e31b889d115e 0x1eb23aec09d1249)) (q (w 0x24bc2ed85e31626 0x10241e183d30f42 0x8c0a2874f0eba 0x27431b81250f1e) (w 0x18de1d288048047 0x18da011c0231635 0xb6c3bd46378276 0x20c2402c78f0ebb)))) (q (q (q (w 0x1024207841105ea 0x22e61a1837a913b 0x20124b1c0db1595 0x39c56549858046) (w 0x1022565c98514eb 0xf4c470407580ea 0xa32470c1c501d6 0x1d411684090b76)) (q (w 0x16ee4c28099014e 0x115c17a86a50d31 0x13562c984d48d33 0x1bd4157895b02b1) (w 0x6fc4578035014e 0x39c4c285bb00ca 0x11cc4ce45bb930a 0x177c352c7a10f5a))) (q (q (w 0x29c14687a31152 0x4840fc8a210f4e 0x22bc09385bb028a 0x29d44c288e1038a) (w 0x22743d145bb930a 0x140c510489d9152 0xa3421a889c961b 0x22bc01a8409161a)) (q (w 0x26140158acb024e 0xad2146c0a70132 0x39c146889d80ca 0x28d2146c9850b76) (w 0x140a2ddc9a70b7a 0x1d40cb85670286 0x39c53a822d1442 0x1bd40b14075813a))))) (q (q (q (q (w 0x229c11680a90a07 0x2740738a21032e 0x261414688a700ea 0x26dc1c04075814e) (w 0x12243e940a98bb6 0x22f2146c3ed0eaa 0x17415743ed8bb6 0x22be17d877c8acf)) (q (w 0x299a45ec05d0555 0x13943c246898d12 0x26de1e48a94930b 0x2a56139841f0bfd) (w 0x81a4cec1391339 0x226c39b42078272 0x7145004acb905e 0x2c362f187a29403))) (q (q (w 0x1e82589c1c50a8d 0x179c2254b1588e6 0xbb4178837109c2 0x2c540818aa70f46) (w 0x2a543cf444b88da 0xadc3bd85e70f56 0x1e8c09d86a4952b 0x14c46f844b152a)) (q (w 0x7143d3812500be 0x2b2c04f82af056a 0x22a40158a7501ce 0x170445380250e42) (w 0x112c42a87ac8897 0x256c3d1444b81ce 0x2a563a784750d4b 0x1a92485c90b11bd)))) (q (q (q (w 0x242c3d08a95133a 0xb3416481c50f4e 0xac07382af056a 0x229c01287211152) (w 0x12ba352c44b0e9e 0x173a54ac2ed05de 0x224422b85370b02 0x16062ed88bb0b4a)) (q (w 0x19dc1be83991099 0x11fc4ce87a30b02 0x1e9c48587a10686 0xad415b81ab038a) (w 0xac07385db055e 0x229c01287211152 0x1a943d6844b0e9e 0x1b72225c0e71346))) (q (q (w 0x1941574581851a 0xa3a352c0ed08d6 0x152c3b7428f8d0a 0x112e225882e8dbb) (w 0x26761dc83bd05e5 0x268e108820d02c5 0x13a4553c1c115dd 0x1342565c22902c6)) (q (w 0x72c3824b15872a 0x2c05b4b1d82ba 0xff4441837a9647 0x2a4e1678a92964b) (w 0x116a118c23113e1 0xefc17949f18686 0x2ca60728464964f 0x2782372c6e509e9)))))) (q (q (q (q (q (w 0x6d42994b2b8626 0x2cbe2398768965b 0x9a2598c5250a01 0x20642ee4b338b72) (w 0x29c05c481989ca 0x106420f873e966b 0x1d1420d87da966f 0x109c39d4b39966e)) (q (w 0x25c58f47c18f82 0x2ce43e087c4963f 0x1f161a187ea8f83 0x2ce6204806504cd) (w 0x2ce259dc0630811 0x1e7c03a8b39813a 0x104439b87a30836 0x1e7c0118b38967b))) (q (q (w 0x179c39b87ab083e 0xa4c2088763167a 0x2cd2011c75d05be 0x214c45a4b3980ae) (w 0x122416083a50b9e 0x16fc3d687a90b22 0x10643d585df0bca 0xcdc19689e90f3e)) (q (w 0x15c05d800d05da 0x5043d187210e9e 0x5e459c8127028e 0x1dec048826904ce) (w 0x8c58d80a70822 0x3216dc29305b6 0x15409248538666 0x5244028091166a)))) (q (q (q (w 0x8c149841105b6 0x163a011c2df0ec6 0xb6e1e48a6714c2 0x223a45ac1291459) (w 0xbec46049e985f6 0x1602460c3ff0802 0x19ca516c46d08ca 0xbdc28d46338c66)) (q (w 0x1e241ca877c8a37 0x22a6454882e94c3 0x2b9a4cbc4bf132d 0x12ec5334ae78986) (w 0x255625e895494cf 0x273a36bc4bd0dad 0x12d44f349cf897e 0x20de25f883693cf))) (q (q (w 0x26e2527c4c3149d 0x12f438949b98976 0x242e074890a8e27 0x260228dc2fb0a35) (w 0x130c43c498185da 0x2c962608b2490f3 0x1aca4d2c4c31349 0x131450c4b35898a)) (q (w 0x270625a89c09673 0x29a216fc2df106d 0xb8c52748378976 0x29a625b8af0949f) (w 0x1c22578c4b71629 0x12f449b4709896e 0x261e2608986926f 0x19a2455c4c11155))))) (q (q (q (q (w 0x77c2b646698976 0xbec1cb837e962b 0xa3c41b4b3d896a 0x2cfe2368464851f) (w 0x1cba5a0c4e509ed 0x1d425a1c7bd072e 0x1c8238cc719072e 0xac012879d072e)) (q (w 0x2c6c43e85e90f46 0x20d43d04b458526 0x49c23684731102 0x8c2ed84d3099a) (w 0x22063ae887d012e 0x5e4565895d04cd 0xa4c58d802302fe 0x1eac3ae887d012e))) (q (q (w 0x2b2c4ae8ae29597 0x1eb444086ab0ffa 0x17942f087a30f56 0x2d143ae80230bd2) (w 0x25761a189869103 0xac3ce88df0f42 0x25743ce49878f4e 0x3a446f495d8056)) (q (w 0x22043d3895d0f42 0x19e443a83fd0786 0x1e7417d8b4506fe 0xa4c58d887d0056) (w 0x25763d285db0046 0x2aac18884eb13f1 0xac4ae817f1557 0x21f41498b1b07ea)))) (q (q (q (w 0x224a440c8810eba 0x2b8c032817f0056 0x22043cf807504ce 0x2c6c43e875d012e) (w 0x19444948818526 0x99a4aec07504ce 0x176c5394acb847e 0x2d1606d8a6a94e7)) (q (w 0x22dc35388290925 0x1cdc3cf82fb06fe 0x5fc05380750f4a 0x8c2ed826b04ce) (w 0x1c841cc875d012e 0x21f4015879d004a 0x22fa414c2931636 0xbec3d2817f1666))) (q (q (w 0x20c454182f50f3e 0x49409385e70f46 0xe643ae80970046 0xac3ce80250e42) (w 0x1ea4414806500c2 0x21f41498b1b1102 0xdfc44188369053 0x7040b148838f42)) (q (w 0x19403089869667 0x2d1e03a89fe930f 0xbec5a4c02b0f39 0x16d437886b909f2) (w 0x2c4413687a50a16 0x8c135826702ca 0x2d1c3cf80610f56 0x2c6c41488810f52))))))) (q (q (q (q (q (q (w 0x2c463ae887d0526 0x2c425a3c1370e9d 0x2c4643e875d012e 0x2d2e43e80970eb9) (w 0x14f417a846b1105 0x69458e8501117e 0x8f4032879f0522 0x9a413580a700ea)) (q (w 0xe643ae80230bb6 0xac3ce80250e42 0x7ec43e8b111696 0x2c6c41488810f52) (w 0x5c01c48838526 0x29ec03f82390142 0x1d3c39b85af0b6a 0x5140a4860d0ffa))) (q (q (w 0x22143d1867f0cf2 0x1e7c17d883106fe 0x176c3d2895d0a16 0x1e741cc875d0046) (w 0x49c1498b1b0056 0x220a00bc87d024a 0x94390801702fe 0x2c6c3d58b111696)) (q (w 0x1d74149887d0f52 0x14aa00bc8291102 0x27a2414c50113f2 0x193413c4881872a) (w 0x142c3f842798c42 0x27fc535464d8fca 0x2440924883812e 0x25760be8ae2910b)))) (q (q (q (w 0x27920e3c1c70a81 0x28a232dc5f50cb6 0xe645a449e588ea 0x20ac012882b0e42) (w 0x1c9c1cc87b293d3 0x27a64f4887c93ff 0x238a514c22904c9 0x642b84a7b8582)) (q (w 0x8c36d4b118a82 0x1b6e4f4801703fa 0x21f44158023130d 0x9ac3cf84eb0536) (w 0x21f4415802b0eba 0x6160c285068537 0x1d7441585b9117d 0xbd441884928b73))) (q (q (w 0x82c39080230b72 0x9fc0b1802b0f3a 0x49c4158017033a 0x2c1443e875d163e) (w 0x78c0ed80750536 0x67413f8163012e 0x7dc43e875d002e 0x8e41580170f56)) (q (w 0x2b8a14dc1f704d1 0x20ac00b875d03ee 0xd0c22e40238046 0x5c14d875c8b73) (w 0x5fc3d2429b9056 0x1b6c11e850b04d6 0x9b4053819d0522 0x20ac00b875d0536))))) (q (q (q (q (w 0x1d7404b80230b52 0xd0c29b402390fa 0x176e2ed89e48537 0x1eb236dc07504cd) (w 0x8a413549878bc2 0x58c3ae81f7012e 0x8c3d48211041a 0x5e43e80171056)) (q (w 0x20fa011c1c103f5 0x60c131427784ee 0x254133475d80b6 0x21f6253842c9057) (w 0x26e6063847f1371 0x1f42113c22702c5 0x16c24f2c75b08fe 0x11542c749e98a16))) (q (q (w 0x30e06185f888ab 0x119a582c0790bf1 0x3841554b1d81ca 0x2d2e02d82b48557) (w 0x24ca5a6c22d04c9 0x24ce204840f0652 0x299a5a7c399123d 0xb245064b51883e)) (q (w 0x2c440f1854096a7 0x2d5e19d846a96ab 0x9925acc09b04cd 0xf0c59f4b5b82fe) (w 0x9a40be8226967f 0x1c044714b5d84ce 0x2d7e17d87648e03 0x272428a841d0b5d)))) (q (q (q (w 0x228e12e88a28a2b 0x285a164c2c9055d 0x5bc3be49c9837e 0x3143aa4b618f6a) (w 0x1ec39d475581a6 0x1dc204473b810e 0x2b2600b8ac896c7 0x2d9606680d30e91)) (q (w 0x1cec399807d0efd 0x4bc09887268e77 0x1dfe0b78ac88e4f 0x22d25b3c0170bb9) (w 0x5c35748b5818a 0x62c11c815a8d5f 0x40400e84ac96d3 0xf2456a44ad820a))) (q (q (w 0x2dae172876295ab 0x1f7a5b6c7f30f51 0x7c441d878702de 0x2dc60ce821896df) (w 0x2dce032805d0811 0x198a420c1611081 0x7145494b758902 0x2de62b3812496ef)) (q (w 0x285a501c39b1405 0x7142a08b1103ce 0x2df620884e096f7 0x2dfe24284810ccd) (w 0x2dd24b7c42512dd 0x148454d4b75890a 0x38411582ae9703 0x2e1600181749707)))))) (q (q (q (q (q (w 0x17ea551caa30999 0x155c5c3c27104de 0x2b865708ac69713 0x21240bf8829034a) (w 0x2e3607082ae9717 0x162244cc0db1131 0xa040b14b8f8786 0x2e4e23a889e9723)) (q (w 0x13425cac6cf0a65 0x10945264b9788e6 0x14f42354a4d8842 0x2e6e06785ec9733) (w 0x2d9a598c17b1661 0x189a5cec54b172a 0x125451c4a7194e2 0x2e5e1d28b96892b))) (q (q (w 0x4625cfc0830bd9 0x31415086550c06 0x12e625c80170582 0x17d24aac69512a9) (w 0x88c35742bd857a 0x2e4e00b8b929743 0x952477c7fd11dd 0x17d25d1c27102ce)) (q (w 0xafc0b681671736 0x25ec14f821d03e6 0x5c31386050c76 0x5c0da86de974b) (w 0x139c2cb858a8dbf 0x1d9a5d3c6b502b6 0xd0c4cb47678e76 0x1894348842a932f)))) (q (q (q (w 0x76c0f185448857 0xeee1dd8b268c4b 0x2b82348c1b5053d 0x13942c74ae182fe) (w 0x263e0d2898e964f 0x14da5d4c00b0175 0x2eae272895f0b4a 0x9925d6c17915c5)) (q (w 0x202a5d7c23f0486 0xccc05b4bb1802e 0x1eb44bb87a08667 0x1fc423987d09767) (w 0xb1c1658162976b 0x10641cb87ba976f 0xb625dcc4cf09a2 0x2eee15782b503ba))) (q (q (w 0x3662f9860f01b1 0x15125dec4730b9d 0x2405d45698ad2 0x2f060e18568977f) (w 0x2ee426784190e59 0x1d6c38c8a549773 0x1fc45a18a549787 0x29565dc8bc30912)) (q (w 0xb7439183950e55 0x1c8e292850485bb 0x1ec2395c41b0e6d 0x133c2698473072e) (w 0x26d623989b49773 0x1cc231ac6350e6d 0x2f0e1fa873b0102 0x2f1634d83f708b1))))) (q (q (q (q (w 0x26ca43fc16f10fd 0x2f1640986d3178a 0x26cc346845107fd 0x27ba5e3c6d31026) (w 0x11cc39249ef8a76 0x2cbc3ba472f8e5e 0x1d6406387ce965f 0x25564aa8aa88eb3)) (q (w 0x120e24384830ccd 0x1e02243c0d31789 0x156a5e2c7bf010e 0x173e2e585cf06ca) (w 0x1e325e4c01b020d 0x740814bcb92ee 0x2f261698bc8979b 0x289a5e7c0710169))) (q (q (w 0x18e40f94a278502 0x2e361168b8c8c73 0x6c0e1856303d1 0x17cc30780d697a3) (w 0x1edc2a587b881af 0x110403980b88c1f 0x88c1e4858e8883 0x2f560cc818297a7)) (q (w 0x2f5e3f584730f99 0x79616a81e50205 0x20025ecc0d50bed 0x1d3a50fc2f5143e) (w 0x164c50e4bdb90a2 0x222e445827a97bb 0x1d3a5efc3c50bf9 0x11d43a74be1825a)))) (q (q (q (w 0x299c087845897c7 0xd1c22e4be58792 0x5bc5a04be781a2 0x1f9c4f487e897d3) (w 0x27a43cc4beb8fbe 0x1f9a5f6c7950f2e 0x1e5a5f7c797036a 0x4c439b471f8e3e)) (q (w 0x106c03e8bc68f2f 0xb461688162978f 0x2fc639c84270f75 0x1e625f9c3951029) (w 0x109c38b4bf5884e 0x13445f883970e5a 0x26dc3a7472d899e 0x1d1c21387f097ef))) (q (q (w 0x2fd65fa873497f3 0x134c26784731685 0x1cb42398bf897f7 0xe543a14bf997f6) (w 0x131c26784d117e2 0x4cc09d87308e87 0x1c6c09887168267 0x106c3a041318266)) (q (w 0x2fc630787bc8267 0xac25fdc5811025 0x183c2e84bfd81ba 0x2574274460f8f7a) (w 0x1f4c35d8bb897ff 0x1cb63968bf90e5e 0x1132397ca5f0819 0x131c5fd444d85e2)))))))) (q (q (q (q (q (q (q (w 0x2fe648387ee9773 0x207a397c30f0e5d 0x2fee1878a5f140a 0x200a600c30f0819) (w 0x300e28588039016 0xe5426988ab0d4d 0x30160c982789157 0x2e2474c08d11d1)) (q (w 0x301e04a882b00ae 0x208e102882306d5 0x28f2482c50b1209 0x60c5714a3d86aa) (w 0x1ab610286ac8307 0xcec47dc1b511f5 0x302e2a587029813 0x1c62519c3531465))) (q (q (w 0x1f3a38ccb430912 0x26ec3e84b43922a 0x30363cc87f10eb6 0x2db236dc09d0db5) (w 0xb1c5c14b6d83d6 0x303e0a088989707 0xa825e1c24d1785 0x5c15142a1802e)) (q (w 0xa9600b82a48547 0x1bea14fc017053d 0x5c41d46fb802e 0x13062608a189077) (w 0x2f9a45cc4bd1171 0xb8c45a44bf897e 0x12de25b896e916b 0x2f424b7c4b3172d)))) (q (q (q (w 0x90c5654a19842a 0x1d76030875c9597 0x21fa4a4c4c31291 0x5c4bd487f85c2) (w 0x2dbe00b8b6e92f7 0x186225cc12d0971 0x5c53844c5898a 0x1a26259868894e3)) (q (w 0x1aca4ddc0171375 0x130c51f46b3897a 0x12d625a8a548987 0x240251fc4bb17c9) (w 0xb845d14901802e 0x25ce171897294ab 0x27c250cc2cb1431 0x5c34844bd897a))) (q (q (w 0xb6e25d82da8d23 0x1312259c4b31369 0x158451942e585ca 0x13160758a6a8977) (w 0x7220efc1df02c5 0x152c3eb41db83b6 0x22ec47b852e936b 0x27c65af876c8a5f)) (q (w 0x1ca2519c5870a6d 0x1ca60da8bef040a 0x2d7e3c9847f0e99 0x193640189070c99) (w 0x13025cbc3c31651 0x79c5884ba38732 0x456063811497a3 0x2fe2452c1791149))))) (q (q (q (q (w 0x431f464d8c9a 0x2f9611686da8c7f 0x2f9e16080c50541 0x2d4253dc47f14f5) (w 0x5944644115822a 0x1b2c27d4bef85ea 0x10341e182f50b1e 0x8b45ac46cb8812)) (q (w 0x1d603a888296b3 0x1b2a2b3c05b0acd 0x26c45046cb89ca 0x30461ca84c097f3) (w 0x1c82609c7970ec5 0x39c535413b8276 0x29aa60ac1271826 0x26c1224c178286))) (q (q (w 0x131c2f54c19845a 0x30762c984b29837 0x288260fc0a711ad 0x308604688d7030e) (w 0x912611c1471135 0x164c04a8409140e 0x106420887ad0f3e 0x1b2e04a86ca940f)) (q (w 0x9aa612c1271135 0x24ac5104c2780ca 0x231c04b892b845a 0x30ae01487209853) (w 0x5e4132826d0c6e 0xad44408b070f3a 0x26c02d82c90f3e 0x972132c07700ba)))) (q (q (q (w 0x99c0bc829103f2 0x1cdc132822d1442 0x11d43444265982a 0xad41648b068c6f) (w 0x3845fb87a09103 0x2fde44080c101da 0x2fda132c2650f49 0x2d64131879f02f2)) (q (w 0x98e053808d045a 0x9925c6c2cf1719 0x307c39b426384c6 0x4b43b14bf7884e) (w 0x9941318c25182b 0x98e5c6874f17ee 0x20aa132c02502b1 0x109c3cf8737014e))) (q (q (w 0x98c614482b8832 0x1ea400b878f1836 0x30965f9879c84c7 0xabc1aa88211231) (w 0x2f1c3d080ed13f6 0x22ac3ce80270ec6 0x13a41168c190f3e 0x142c3bb86ad0e42)) (q (w 0x208639b84270f4a 0x22ae07382cf16f1 0x49c09b8c130e9e 0x2efa09bc7371042) (w 0x8b415748218502 0x1d3a5dfc2cf13f7 0x39c3b1812d01c2 0x306c6108136978f)))))) (q (q (q (q (q (w 0x15242ec413784c6 0x4de09b87a8985b 0x30be369860305bd 0x1cda618c4ab1791) (w 0x2f8c3a1413b8276 0x1c840a38c17004e 0x202c35386d9120a 0x2a043cf474394d6)) (q (w 0x9c39086ad0832 0x109c5f946ad812e 0xc43ce81470e6e 0x29ac3a187a10d5a) (w 0x1e9a356c50b0eee 0x119c19d835511f6 0x202c35384cf08da 0x22823a1c95f0b4a))) (q (q (w 0x109c3cf8737012a 0x309247dc4110832 0x30bc3d088fb0e86 0x1e3c3bb86ad0ec6) (w 0x2f2416881048d5b 0xb46004800b0956 0x58c00d82d30201 0xb4405a827d0502)) (q (w 0x234096874f00d2 0x29ac6098ae90ec6 0x131c3d286ad024e 0x4b609b82631836) (w 0x1ab6034814d0169 0x1d3a3a1c06905a1 0x30bc23a876301b6 0x246460487a69793)))) (q (q (q (w 0x1e745e487a1101a 0x18c4098bf308da 0x1e7a5e4c95f0b4a 0x104420c8c098812) (w 0x16c0318bc9184b 0x2f263d2878f0eee 0x3bc35680090eb9 0x16c09388831826)) (q (w 0x2f865f087628ebb 0x1c82617c0e901c6 0x1b6413689050eba 0x3094617880b1006) (w 0x142c5e4805b00c6 0x4dc09687770f4a 0x1aea096c7a904c6 0x2543988bf512a6))) (q (q (w 0x30ac3ce413780ee 0x202c3538bf310c6 0x10345f78c268d77 0x10643cf809b184a) (w 0x1c3c35e86bb0822 0x1aee09682630f4a 0x714398c22d0569 0x2f265f187a08ebb)) (q (w 0x58a5f1c4a308c9 0xbd4206843b1862 0x49c0b2817909f2 0x2545f084c715d2) (w 0xb443564bef9826 0x1e7c20c8c0304da 0x2fbc13442d180d2 0x29ac609808d11d2))))) (q (q (q (q (w 0x309c6124bf5824e 0x9b413e8c0317de 0x1c3c35e82d117ea 0x2f842638ae90a16) (w 0x49c5358c13011a 0x4b41318c1b0f4a 0x16e43ce412d8d76 0x300a168c7a70f42)) (q (w 0x18c61287a5103a 0x98c096806100b6 0x10445b1412d8f52 0x4b609687aa84c7) (w 0x1d3c20c80c7136d 0x10644b545b98f3e 0x1cda35dc79f0e9e 0x1b2c39b481d812a))) (q (q (w 0x1cda365c7a50f4e 0x1aa24b5c427140e 0xf242c984cf0a5e 0x1e7c3d387ad1056) (w 0x1d3c1e48a9c9057 0x25ac4bb49b78f3e 0x165c536496b8f5a 0xff450e858f0636)) (q (w 0x1f1c3f284e50792 0x25dc237847117ae 0x1b4c3468813102a 0x25aa3e3c70f0dce) (w 0x2c9a4b5c70f0dce 0x2efc4b54a078792 0x1aee6148c190d76 0x25ae23985cf113d)))) (q (q (q (w 0x1eb411684731055 0xd0c5a487629057 0x1e9c5c689b70b72 0x20ae5fb86bb1056) (w 0x26de05388410a05 0x26c5108b5902f2 0x1f1a415c6bb1056 0x93414985e1156a)) (q (w 0x1aec096875d1056 0x29b648387ac8f8f 0x2a763d288190f4d 0x29b4208840d05ea) (w 0x9b404d8a2102ca 0x20ac3e385e116b2 0x1e8409686bb0eba 0x1f1e00b878e8d77))) (q (q (w 0x4da415c9770f59 0x1f1c4154137813a 0x17843cf84191057 0x4b2536c6bb025a) (w 0x2c9e35d882b0bc2 0x25aa54ec0171539 0x16ac3d6880b0dfe 0x1af4212842109f2)) (q (w 0x14b43d280170e1e 0x103417a8573153a 0x1784096809b0822 0x309461381650f1e) (w 0x1aec536809b164e 0x5e40fd45ab825a 0x16ac3d046bb8422 0x11b44078b288b57))))))) (q (q (q (q (q (q (w 0xadc53989f70e9e 0x6ac567496b93f6 0xcec2c486bb0dd2 0xb1c23383c302c6) (w 0x1d3c2368b290596 0x27ec15b8a7313ee 0x1aee3d384e512d6 0x28743a7846d172d)) (q (w 0x1aec374c9751026 0x1e9409687a709ca 0x119c1aa80308d77 0x27dc3a7846d0286) (w 0x13144fd82b714e6 0x13bc1fe44c5918e 0x1a3459485af0786 0x1ba43a7846d0de2))) (q (q (w 0x25d4409880b0da6 0x164c3cf875d098a 0x13143ae8c18898b 0x164c3d285ab0d76) (w 0x13162d587ad11f6 0x16bc2e685091329 0x4b42f084c48d77 0xff41e9879e898b)) (q (w 0x11941e18a1d09de 0x164c40985af08da 0x1a343c78bb10de2 0x1e3c00b87a50da6) (w 0x2632277c8fb0f5a 0x131427746e980ca 0x131609685e10b56 0x13be194832d0175)))) (q (q (q (w 0xe222d5cb210f39 0x231c5dc43a98752 0x306455a80e701c2 0x4dc3cf496b898a) (w 0x1c4420c8427184a 0x2c6c36986031766 0x16e43d0413792d6 0xd0437e45b98ec6)) (q (w 0x8bc2d782c5078e 0x164c471896108b6 0x1eb43d381630e9e 0x1a9c34987a50f42) (w 0x1aac3fe86a91122 0x16e2162c28d099e 0xb1222dc0e701c2 0x5e440980a71082))) (q (q (w 0x3845ac826b051a 0x30422d806100b6 0x102209bc137098a 0x109c2088ab5103a) (w 0x20ac2628063026e 0x18c61241378f42 0x131409b828d80b6 0x1eb4244874e826f)) (q (w 0x1f1c0718813058b 0x1b2a40ec0ed0b73 0x104438786bd0dce 0x1f1c20c879f084e) (w 0x131409b80ed103a 0x18c48e8546826f 0x30640e28a0100b6 0x1314274813708b6))))) (q (q (q (q (w 0x2eca09bc4c501da 0x131414681370f8e 0x116e5fc879e851b 0x4dc14688fb0b71) (w 0x1c4c3ce4137898a 0x13bc18a428d8f4a 0x4b42f08136862b 0xa3614687a0826f)) (q (w 0x1e843d68473147d 0x49c53588c6898b 0x1b2e0938a6a8b73 0x21d445d84c50ec5) (w 0x10642f0870f12be 0x1b2c09684c58f3e 0x1eb240ec1370b72 0x12b415b87a1183a))) (q (q (w 0x2f842638ae9024e 0x1a446985e1095b 0x1b2c6098be1103a 0x16e609b812d0b72) (w 0x20762dc80970585 0xb0a262c8c70989 0x207460984c5012a 0xb0e09b812d0b72)) (q (w 0x1eb2262c1271165 0x308460945b997c6 0x13435d481d898a 0x41408182b7009e) (w 0x9b4356800b141e 0x17843d68593120e 0x23ec5d886f10dfe 0x131c57481270f1e)))) (q (q (q (w 0x304c034808d118e 0xb0c40e84c517c2 0x2f84071812d026e 0x13609b82c3098a) (w 0x1e74161c4e50535 0x20763d087a70d77 0x1e9c3d684e517b9 0x2efc03383c3183e)) (q (w 0x2343d2875d045a 0x20ae5f08c1300d2 0x309448ec6fd0b5d 0xaec15f83c306c2) (w 0x1c044ac84590e06 0x1eb41eb84730b26 0x1e843c780d3095a 0x22ec40586f10ec6))) (q (q (w 0x2342f087c712be 0x20ac5f08c1300d2 0x4dc02686cb0f4a 0x4e43904361825a) (w 0x36c01283d78e9e 0x1b2e0148892895b 0x2ba43cf80290519 0x309436587c7098e)) (q (w 0x2ba45e3805b00c6 0x4dc2638361095a 0x1314415428d809a 0xd8609b804d051a) (w 0x1e9c0048aa702c5 0x162c13684e50d5a 0x16e410d8593120e 0x1a404680670452)))))) (q (q (q (q (q (w 0xff401485aa895b 0x12b41e183d30f3e 0x23ec38788750dce 0x2ba45f087a509d2) (w 0x4b40268c13098e 0xa3426283610f8e 0x13145f080e3026e 0x1eac026c137051a)) (q (w 0xd54518886e826f 0xd862728988851b 0x2b12256cb730489 0xf4c48645b98136) (w 0xcc619883c08d97 0x17ba3e3c98f12b9 0x2f0c3b3482b8786 0x23ee54287768ecf))) (q (q (w 0x202a4aec8e10569 0x18d43bd496b8226 0x25d65a187cc8c6b 0x263608980d308b1) (w 0x1daa4a9c9530d2a 0x4c6098873f0e4e 0x1d3c39b81290ec5 0x12f414c89148253)) (q (w 0x1b3c34d86ff0a6a 0x5c5b386d31016 0x1dc2393c1130a96 0xb5a39fc7cf132e) (w 0x5bc31c42d78226 0xd0c39346398226 0x202e4b787208e4f 0x1f6236ec6dd0ee1)))) (q (q (q (w 0xe543e74995936a 0x1cfc3f349978f62 0x26d61a189508e7f 0x1dea4fbc0d30ec5) (w 0x28c6089863512fa 0x2da51fcbe10f45 0x1dc2536c069011e 0x1e8a539c765072a)) (q (w 0x1c243d4413b8276 0x273c3b24a9d8f3a 0x18e43bd49cf8ea2 0xb5a55acb6b0f4a) (w 0x6c0e44ac58686 0x10341e18698959f 0x1f9a34cc1130812 0x5ec3914b1b872a))) (q (q (w 0xdfc1a18b1a8e47 0x1f7258dc1130702 0x22443fd4995932a 0x1e9a3fdc1131176) (w 0x1cda4aac74f12aa 0x44c4894b2793ae 0x99613281249227 0x44c1a18aff08ad)) (q (w 0x29ec32886fa95ff 0x129443e8a048ca3 0x2ca604d826a940b 0x46a08bc113022d) (w 0x44c1fe411b8226 0x134e08984d287fb 0x462267c113099d 0x44c08e41198226))))) (q (q (q (q (w 0x11660898458823b 0x134222bc11308ad 0x44c26644d18226 0x10060898400899b) (w 0xffa201c1130805 0x44c22e43ff8226 0xdf6089837c88bb 0xdea1bfc11306fd)) (q (w 0x44c1c0437b8226 0x186608986188703 0x218a409c1131025 0x44c48348638226) (w 0x25f6089897c920f 0x21824bfc11312fd 0x44c40848618226 0x189e08986269023))) (q (q (w 0x257a387c1130e1d 0x44c369495f8226 0x177608985dc8da7 0x26ca4bdc11312f5) (w 0x44c4dd49b38226 0xd8e08983629377 0x2ec24d4c1131351 0x44c1824b438226)) (q (w 0x20560898814860b 0x206253ec11314f9 0x44c50e48198226 0x227e089889e943b) (w 0x1c0a40dc1131035 0x44c38047038226 0x1abe08986ae8e03 0x2d9a45ac1131169)))) (q (q (q (w 0x44c5ce4b498226 0x1b7e08986de96c7 0x2e924a7c113129d 0x44c5514b678226) (w 0x2e4e0898b929547 0x121a5cbc1131755 0x44c43f44878226 0x29c60898a7090ff)) (q (w 0x19325cec1131741 0x44c601464d8226 0x2e960898c0a9743 0x2302411c1131045) (w 0x44c60648c18226 0x2bb60898aec9757 0x200a396c1130e59 0x44c29748038226))) (q (q (w 0x239608988e48a5f 0xb42026c1130099 0x44c09642d18226 0x4560898114825b) (w 0x216a5d8c11317e5 0x44c09b485b8226 0x4de34d86d28227 0x1d7a5dcc68d0801)) (q (w 0x1d3a39dc73b0ece 0x4bc3904767828a 0x1e3c16086909787 0x2f1e3d687a70e9e) (w 0x100a43bc8770805 0x217453e4bdd85f6 0x184c45d845890bb 0x29f655081fa8c27)))))))))) (q (q (q (q (q (w 0x7a2550c34f10cd 0x202426841e9837e 0x2fbe17a837e9013 0x6744c788a509d5) (w 0x2b1c1358841044e 0x26c468422782fe 0xb2c00d81e8914b 0x2346236891483d3)) (q (w 0xaaa5f9c0c50231 0x6745d642ab845a 0x2fde35384d297eb 0xf6c2fe4c038c22) (w 0x30361e989569817 0x5f429082810351 0x3740a181248353 0x1b4c42c84cc8a43))) (q (q (w 0x1fdc05f4c1b8832 0x1fdc0284c1d8206 0x3fc0284c1f816e 0x309641386269843) (w 0x22444af4c29823a 0x30be0da897a9857 0xca6197832910dd 0x4345b5820503dd)) (q (w 0x1d3c23a87a2840b 0xcbe09285210296 0x44416886ef0701 0x19ec1c0411186f2) (w 0x1a2e201868b0ddf 0xd0c34541118222 0x11fc49e468b85f6 0x2bae0a28aea96d7)))) (q (q (q (w 0x5c3c78b6b0e9e 0x1dc22781110ec6 0x16940d5881c9863 0xb3c06e86770562) (w 0xe5c3d6874f0dae 0x30c43d1847308ea 0x1d8c1bc80170f1e 0x113c29683430222)) (q (w 0xcba40ec68b05f6 0x1e3c40e872101ce 0xd0c0888763002e 0x1dc17d844f0a5a) (w 0xbec1a180a90d16 0x106c24987aa8153 0x299c3d04111883e 0x102403182b4865f))) (q (q (w 0x2d6413f8b07045a 0x231c0bc80170f1e 0x18c157468b905e 0x1a2c14882430812) (w 0x29c11681790822 0x1e3c41788c716b2 0x5c219481d802e 0x10cc58382b48867)) (q (w 0x231c5ac822d02f2 0x10ce00b878f105e 0x1e9c27289d309f5 0xcec3538bc10d72) (w 0x1e8c23a85db099e 0x2104345842f086a 0x20740bf87a502ca 0x1d3c07687a10182))))) (q (q (w 0x2d6405380e10252 0x10cc03180170f1e 0x205a2edc8c7105e 0x59420782f51186) (w 0x9b440e817f0f4a 0x9fc3d5843300c6 0x2d640bc85db02c6 0x5c3c7882f118e)) (w 0x10cc02687a28867 0x176c0b1827f0f56 0x5fc00b878f16b2 0x10ce41788c702f2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910736390),(7,515043509127709532471063355532),(11,516155),(12,129207784546474),(17,1058442681200779430),(38,1117019163706990689),(54,7859258829188887683222),(58,968374535937318975),(83,12416393279),(84,32342566113845914941120575),(97,1841989291971141638),(107,2139957435934103912454),(108,3320675157441081589766),(136,5973401625),(137,136354878382177),(138,299608995779335860397227057174),(139,10551816850933027127318),(140,1288063580436160538),(141,1288063580436160534),(142,1288063580369010710),(145,123709286916303),(148,86871888822305),(150,1117024664419754081),(152,1008893188151312417),(153,8486186877131357364311),(155,2842686),(157,123155504037921),(173,222104838832168),(180,3800263492206267260938),(181,13208413748962376736809),(187,3763379007409476419590),(193,1035929081647317160),(194,1040455773099507878),(195,126456253759655),(205,1040455772025569454),(212,72846303851798961763590289),(227,8707921672960638042284),(235,61147003124512628533347499552801423432),(237,128654740144299),(239,130304208887976),(242,5111711970866114490478215791067284),(244,71333523232276441975726225),(246,91277699689437103546294314),(258,11142342353119804121105),(259,32342344752912631104512017),(270,11585118260682304167978),(275,74961924054142810022150294),(280,1378133375638200343),(288,136355885244595),(290,1035928531555958934),(302,102816753819818),(305,118211593576471),(306,67706302975003145121497238),(315,299606879753503323454850826265),(316,2103172047373022330904),(326,8670956116774760267930),(327,37783396384898949862441016),(333,13355924648408021327914),(335,1414163272303001642),(336,1414163272303001626),(337,1414163272302936090),(338,1414162721943142426),(339,1139539913509036205),(341,846779546565165213),(350,14314948153214964662301),(353,13355924651156800397354),(354,138548934877277),(356,1139513522210095258),(360,12766200861180406939674),(363,3579082724901046714385),(365,3615971714397513334806),(366,1080977169931051089),(367,1288079525166710815),(370,355810211233259542),(373,220457719136328),(386,846849518089030855946956030024),(394,69521130730622216419066004),(404,1058466323519627465),(405,128107534688406),(407,1540350925234429974),(408,72544072514005389804699687),(409,65289705903524282327285908),(414,3357685767219580567558),(429,8634058125577939419334),(432,13208413754460539248710),(433,1504253408134668358),(437,13577312602188029493265),(445,1504246261309063238),(446,183623811194954),(447,183623811194950),(448,183623744045126),(450,1035928531287408799),(468,1085484072322023622),(477,132505379938449),(491,85771571437601),(499,10551929453568162258970),(502,227808473537925018619830550550),(510,1540279456911474758),(511,1540279456911474710),(512,1540279456911376406),(513,1540278906820018198),(533,36271058496239748084465688),(534,123709622509772),(535,136903762043084),(537,968365739710005311),(540,1121523315976511686),(544,75263491412736369298186390),(548,1117015867454570701),(549,102816552321087),(550,9150593986187239162008),(554,13651032017341363142683),(555,1558296054712647754),(556,1558296054712647706),(557,120411020255318),(558,1558295504352788506),(559,15705358435),(577,1837521980522823709),(579,240188176272914178472988114975),(583,37480131907821365445066780),(585,2039904),(586,123709756661965),(589,139103053766856),(591,1139539913039519898),(594,123709890822301),(597,139103053611165),(598,8486475169635688104086),(601,4612208489316584243260),(602,7140032177226189398194071995605024),(603,12987052816778052313120),(604,4612122900030191558685),(605,1135036313882026189),(606,12765628834750780792858),(607,12765628834200420605963),(608,1504258906229702735),(609,123623216985053249566662685),(610,120408805466145),(614,1585320401323098192),(615,1585320401323098144),(616,1585320401323032608),(617,1585320401054597152),(618,309521583406471136706843377689),(620,68010157995616555272192150),(631,7416487435122425118868),(641,842274846687953050),(650,62476251402708055010567876863376916520),(651,1116992771535577142),(653,297137346941367964621597106216),(656,842260552030011537),(657,1121523315976626377),(663,126035128903319905672847442),(673,1062978720112394410),(685,33853944816845430664527933),(686,8486322025807343861928),(687,1139543212648317098),(688,1085496717980950733),(691,12617998487),(692,1058458625931321514),(704,1135030266030686301),(722,3416427),(725,126458200178759),(732,1035948325248549047),(733,9187519004480523329721),(743,7707625169460437423097580949741640),(750,3473470),(758,26105430022),(759,1666400589724663858),(760,26373865478),(761,26642300934),(762,213308745809960),(763,27179171846),(764,27447607302),(765,224853617901608),(766,378344154972897286),(767,4612231004565740683320),(768,3481969),(769,3514655),(770,3547451),(771,1914089222441615402),(773,3514641),(774,3547409),(775,940910601039015841510602686524),(776,3383583),(777,1292583676697788442),(778,2547999),(779,1396148323769171990),(780,34087008198678),(783,3318049),(784,216057524879400),(785,218256548134952),(786,129206173704365),(787,3539006),(788,229255959691314),(790,3350823),(791,3186987),(793,2711851),(794,136351656902713),(795,29319808829440770737152022),(796,463904850170994730),(797,3547439),(799,2140065535520910950406),(801,168780672630856),(802,3088695),(803,3449143),(804,10588710351726105116694),(805,3547447),(806,623996742056120815379229950008),(808,4612231004014038630429),(809,3416379),(811,1711498158918041660),(812,4169401060405654708298),(813,916110691831119367050493263912),(814,17833685210871661313736710),(815,3187015),(816,222108463186019),(817,222656742391880),(818,396364600662482975),(819,224306009833544),(820,124829265653040831970082903),(823,32039633624114613744893962),(826,3023183),(829,3481935),(830,3514703),(832,3187027),(834,3383639),(836,29319845736440270485192726),(838,3514711),(840,11585037196439035723823),(841,3383643),(842,2842911),(844,65289927034732198289334346),(845,3514715),(847,118207567044679),(850,120410080772283),(854,6789108968389319205000),(855,32989308665882),(857,409871001766641726),(861,13356370509719738736682),(862,3449191),(863,3481959),(865,33853797224871843798024232),(868,3383659),(869,120960977658043),(871,3481963),(873,3506238),(874,477437642238148614),(875,100949254004974105169363023),(877,968374537145278527),(878,8855491084563197567006),(879,481918149437308975),(880,13577312604388663763017),(881,123709756268697),(882,4280113056093288677446),(883,3449203),(884,14161477815),(887,233651523108934),(890,102816753819802),(891,85770296074299),(893,11585118278274758623261),(894,36573880323514957748928556),(896,563016480049315900),(897,563013732344234046),(898,101716571013289),(900,4169401060405654708286),(901,3383667),(902,1855551773738893372),(903,3440702),(904,126457998663854),(905,3800439155134609088574),(906,1053945129088696474),(908,76169927396920719559073873),(911,8855274904080005603375),(913,1121523314097250473),(915,37783101309053563839307835),(916,594281947880267333963476230187),(917,83569393999959),(918,7140032177226632345236223594078240),(919,74962256293718162583183510),(920,102816619511962),(925,963870386419859479),(927,7018308004812538888719964559761467),(929,76470461755878696518033545),(937,871575682010008341325995057232),(938,981870484633411611),(939,129206173802669),(940,8855419025868774957083),(942,1058448729051619482),(947,123705863954460),(959,11437445228900892729391),(971,83569393541151),(992,1117015867252736089),(994,9298212923638247186507),(995,127008761110697),(1017,95667176218673),(1018,12322934001327489499206),(1019,14832836817),(1020,111227595520068409375907920),(1021,1032498516613678037151657975890),(1022,3449209),(1023,119311441690777),(1024,13577312604388730871887),(1025,544992735422562360),(1026,12483739711),(1027,13872496542763753201752),(1028,1292586425543950368),(1029,106390785351392678063595552),(1030,1058466873409683663),(1031,128657021952174),(1032,544999332492329016),(1033,436899747295903776),(1034,436897547735777312),(1036,481941789675601958),(1037,4464634545523806371902),(1039,9150666051479267770566),(1040,65288746528713412862705809),(1041,4169432578454475628561),(1042,116562259992721),(1043,3547423),(1044,9150666051479267508390),(1045,1666447868993413170),(1046,10603716663),(1047,12215107647),(1048,29319698108434588065071121),(1049,2039932),(1050,120960977617055),(1051,1540281106246066246),(1052,1040440377856114857),(1053,1360145915297792047),(1054,14020088512500382261301),(1055,3099395317540793450536),(1056,136351858401432),(1057,1288082823433150489),(1058,88521223381088),(1059,121504357154906),(1060,1044962122311065775),(1061,132506184548448),(1062,1843312),(1063,917600),(1064,103914385932346),(1065,114910240571529),(1066,1139513522008596634),(1067,119311374598343),(1068,3514721),(1069,29319845736440270149992480),(1070,11621863147636018077725),(1071,2580767),(1072,4612208486017445355549),(1073,12987016787981636993041),(1074,1013431426891784399),(1075,1040449725382910154),(1076,1139531116141191322),(1077,3481903),(1078,123707608785049),(1079,1058466322915647686),(1080,120410617782426),(1081,15235342503),(1082,3449175),(1083,1292580927314640918),(1084,26599578080276728229650457),(1085,3088727),(1086,1013431426757615773),(1087,56628540211247),(1088,9334894772295631700122),(1089,101167351988383),(1090,824246703410593945),(1091,1040432131183337622),(1092,1139531116342493384),(1093,4427475311459307946008),(1094,9150593984536427307062),(1095,29319698144468883111936022),(1096,3416445),(1097,1035946125889749142),(1098,213310893555784),(1099,188574029463602),(1100,87971601817753),(1101,102815075917977),(1102,116011027480730),(1103,436899746759032864),(1104,120411020517526),(1105,842274846889312426),(1106,118761685950647),(1107,12215238719),(1108,12214452287),(1109,1139513520800653469),(1110,1062978718233223343),(1111,7600878270131204579382),(1112,120410952958111),(1113,120408805474463),(1114,10551803352778528759833),(1115,3383631),(1116,12322906976431257542726),(1117,3416411),(1118,846779545692618903),(1119,1044962120432017583),(1120,103371644061157803948630038),(1121,15100354663),(1122,14630445139),(1123,11678236735),(1124,13208413754460270542886),(1125,123709756620959),(1126,1053965465020031072),(1127,8265123215508995563547),(1128,14020520860263969022012),(1129,14430150809),(1130,102816686727318),(1131,102816686727321),(1132,120410080493651),(1133,716158662750707862),(1134,136351858475181),(1135,1053962723422486682),(1136,8080642281020750913695),(1137,1711436585998450748),(1138,37783396411922746716946464),(1139,8486484158686758821927),(1140,101167352160409),(1141,234211372563513350),(1142,3947837444795876573190),(1143,1896143544348737592),(1144,1693419986251063352),(1145,13872496542762679066649),(1146,1135043456143368222),(1147,3416435),(1148,11142315339769518088230),(1149,1058448728715903022),(1150,123709622419609),(1151,9298167940976341516444),(1152,1396148323836420118),(1153,8671005660219488985293),(1154,111225640025575111036100625),(1155,563016479780880440),(1156,120410953302203),(1157,1053962723153674399),(1158,120960977617083),(1159,1058466323049865370),(1160,13892837422),(1161,414381199000584218),(1162,14020088508102268911676),(1163,129207382008015),(1164,14765744330),(1165,972895727750733974),(1166,7626485627525184335897074103386156),(1167,13577366650333239574576),(1168,1013428127551529110),(1169,102261762416683),(1170,1013429223841546390),(1171,8302003222548575371414),(1172,1058469622188712090),(1173,1035930730914758806),(1174,123709890977992),(1175,1843320),(1176,129207717552333),(1177,995413729243398294),(1178,120410617757855),(1179,3948017612972844769342),(1180,4612122917624525439038),(1181,129755929460842),(1182,1843324),(1183,15100485749),(1184,1121520016703504534),(1185,15100518517),(1186,128658431598790),(1187,13872496542762007986201),(1188,3209985700644520198175),(1189,916185040805901156987932467227),(1190,71032767710572707816292511),(1191,4612194984014522073136),(1192,13356005721448725102666),(1193,27808651527885493341773846),(1194,579403089887133719754122199071),(1195,1040449725517127830),(1196,12765709902292852490266),(1197,1013413832088191132),(1198,66196621566123641020866714),(1199,3407934),(1200,29319845736440270149648410),(1201,118208238706845),(1202,109963579097225),(1203,3911061066183834943494),(1204,1139539913509396685),(1205,3383358),(1206,1085494518957400233),(1207,106390084321065885076029457),(1208,126455716888743),(1209,11437373169657520209951),(1210,940906974040123966614305194044),(1211,4612122917624927993888),(1212,1589839395724034140),(1213,32438948806682),(1214,279253966913945622),(1215,4464503913093844582425),(1216,8486488679886492393677),(1217,8486466158589753508040),(1218,1035927977034801206),(1219,1974396),(1220,13208413754460270772294),(1221,824256049930616982),(1222,12765561280206010277919),(1223,1040455771153162409),(1224,8560329705974331457736),(1225,1121496923670519958),(1226,9298240005718076661856),(1227,8855419053355559501905),(1228,614085967264501865862003212471),(1229,891425031574052344718489616454),(1230,123709286916241),(1231,73752592536779443454320793),(1232,8707921672962785788108),(1233,132503232192687),(1234,123623216985053249566662666),(1235,127008090284239),(1236,12323397936965059477583),(1237,3210111814629971255306),(1238,534850550051423518200377278608),(1239,127000640020519),(1240,120960976576539),(1241,279240771163602966),(1242,109412398870107956041179215),(1243,9150427335406357004351),(1244,37783396384898396348194841),(1245,114860719424487787185266717),(1246,9298240006267967611082),(1247,9298240006267967471818),(1248,12618009843415447429145),(1249,1657454962584387664),(1250,3357699280767510208583),(1251,120960977551443),(1252,103366643802285),(1253,111225787599529900205940815),(1254,118761684885527),(1255,856716772695067061192363753550),(1256,3039579),(1258,931039717331005828323848421448),(1259,972895731106177177),(1260,203424885522482),(1261,113652604392412726822567977),(1262,14020088512500718198876),(1263,118761685827735),(1264,14497276102),(1265,1085494518957662409),(1266,9150566931049000927325),(1267,12987070831177098764368),(1268,13872496542763753201720),(1269,972895730301067417),(1270,1044962121573015718),(1271,130305953980587),(1272,8486430102296889712670),(1273,1630361895557636173),(1274,198465338834984),(1275,86867525984283),(1276,127008761258150),(1277,103366643867802),(1278,986391685037965469),(1279,8265069165717538734161),(1280,8670987648019868377263),(1281,13577366650333038387277),(1282,1040455223813529757),(1283,13651072556336153288754),(1284,120960977158219),(1285,972878685320454280),(1286,1139514622124392616),(1287,121510733349021),(1288,8560329705974532849870),(1289,136903761952921),(1290,120960977617053),(1291,12617998506),(1292,8892389092256384262289),(1293,17531343052985563827470346),(1294,63778251751486),(1295,911193692718559914615343013959),(1296,102816619479190),(1297,118210050842790),(1298,138554908508349),(1299,65288746528717261354746001),(1300,101167352160422),(1301,87971601760283),(1302,9298167934925336166493),(1303,130306826453197),(1304,9150404799259163901974),(1305,13355924640160543039530),(1306,1044962122311327951),(1307,1058466323519676623),(1308,120960977592525),(1309,118761685950623),(1310,8670987648569691291822),(1311,123155906789409),(1312,9298240006267967594703),(1313,986399382491603098),(1314,1666400588180938805),(1315,1040445877025063113),(1316,76473708738656327737770163),(1317,59485062437019035034756677438475403335),(1318,299610809242095478857383075846),(1319,1288077325875019807),(1320,121510599155912),(1321,1058460275534569670),(1322,11437526291494759424041),(1323,66499000721098271890817174),(1324,623996741318188052621787824276),(1325,127008023109787),(1326,500916249596007452945182734355896176640080),(1327,9150666051479267909830),(1328,8855364996965891448886),(1329,1121523315976560841),(1330,12215263399),(1331,1540281106246066198),(1332,1504264404458922058),(1333,100616052662426),(1334,7969961801733878521992),(1335,2974031),(1336,32989308600346),(1337,8855364983771751915550),(1338,118210050654367),(1339,1117024664621359281),(1340,37783396502006285545832488),(1341,14020088512499241410589),(1342,8597218666330316988586),(1343,1013428126947156118),(1344,986406529786921110),(1345,64987511112390551941013536),(1346,1058448728716075162),(1347,14020088505352482938909),(1348,1842004685268148230),(1349,14020088496554242416693),(1350,1824007878944710662),(1351,986403780672577695),(1352,102816485294234),(1353,1139531114798727325),(1354,1135028616763613340),(1355,1058449279075868826),(1356,1693422187489067096),(1357,1044962122311000233),(1358,8855364950236311781438),(1359,990895282853224588),(1360,8523382168583667310797),(1361,7708187196958688130282974519984208),(1362,1040428282691272873),(1363,1085496717980590253),(1364,10551947471814962438173),(1365,1053969320760688806),(1366,1139531116342476954),(1367,986407629500252314),(1368,1896072624640639014),(1369,1085481323207401670),(1370,1035927980456927274),(1371,1121523865061097589),(1372,114363102445643),(1373,1950092726733496362),(1374,1135011021960085660),(1375,1135011021960126620),(1376,1121496924475826326),(1377,14020088509751536091181),(1378,32342344757422828875415569),(1379,1040432681274695830),(1380,1396148323836420134),(1381,103916131229846),(1382,1040455773166624934),(1383,8633859946850014077069),(1384,8523413693780991590574),(1385,203423811911730),(1386,13651113082135461191735),(1387,76171182131347188388020378),(1388,1666430276807368786),(1389,8523382168583801094294),(1390,1040451924875493526),(1391,1139531115805270173),(1392,127005942538415),(1393,12349530278),(1394,126458401571015),(1395,12617969311018801094687),(1396,123155906691105),(1397,1013412731167154326),(1398,12987070831177165439005),(1399,1085496717980573866),(1400,12987016787981905813536),(1401,113257281757265),(1402,13577731441903123890273),(1403,20065632262),(1404,2140029502325308604422),(1405,986391134678106271),(1406,120407261962393),(1407,3948017612972844777551),(1408,127008760971335),(1409,3039585),(1410,1841989291702673418),(1411,842272098110234792),(1412,119853948723275),(1413,139100771688618),(1414,2072672),(1415,1974368),(1416,9298240006267967209642),(1417,1058470170803527855),(1418,1080994218401956011),(1419,10671579194),(1420,102815075917974),(1421,100954161428872561898938438),(1422,990912328102273181),(1423,100616455323807),(1424,126458199138375),(1425,65289410570967669760229521),(1426,26599578134329822517215302),(1427,972895731106177048),(1428,118209782366374),(1429,1035946675981107400),(1430,13355929156955920621615),(1431,9298140884736309698590),(1432,1121523315976298665),(1433,1058444880224018600),(1434,355825057190625311),(1435,1008889887535603799),(1436,12322888959833724805151),(1437,118761685475478),(1438,12322888965331752706065),(1439,120406858768467),(1440,1612347497450889254),(1441,3383355),(1442,100616052662429),(1443,85768416796697),(1444,3473467),(1445,102816283967639),(1446,102816686727334),(1447,111225787599529898527817745),(1448,12618117932005862875158),(1449,139100906021032),(1450,9298240006267967250602),(1451,120410617364555),(1452,118210050850999),(1453,1040432681274720431),(1454,8523238036351483216022),(1455,8043618171438351753274),(1456,8486430115490425069607),(1457,4612194984015730008106),(1458,711654509138894875),(1459,37781108826483329887191071),(1460,1819518574713471015),(1461,123701299994653),(1462,131951059410991),(1463,91282533493058972573630511),(1464,1080965627274182828),(1465,14497276083),(1466,1824026575072108616),(1467,9335110967618539217053),(1468,846779545021571226),(1469,9298240006267967332527),(1470,1013430876397371481),(1471,1837537373954220104),(1472,1085494518957334697),(1473,12550840477),(1474,10847144907794660253719),(1475,1842038771873669164),(1476,123617277286611945135743031),(1477,9150666051479267631279),(1478,139100771770525),(1479,203423812059234),(1480,833266548458487961),(1481,3579078221850168524829),(1482,1914089222441812010),(1483,481941789944037418),(1484,8670992152169519866010),(1485,1751932692720738310),(1486,32989308706842),(1487,1751930493697449994),(1488,4464621029226359275576),(1489,12322934004626561294353),(1490,4612208498113751253054),(1491,1000367381845491118793814278184),(1492,65289410679054060817121425),(1493,63145348291008883589319002930673549374),(1494,101167352111273),(1495,103916131229862),(1496,4169401058206027333664),(1497,9298140851200600817696),(1498,9298276025712023183453),(1499,103916399558813),(1500,1932092624492609558),(1501,9298001285247925452954),(1502,14020088509750865256508),(1503,1139513522344140954),(1505,79167052046361),(1506,8043744286519219970071),(1507,94909975052706117683920943),(1508,119857237205085),(1509,623976789503702350425024282656),(1510,66498483964537087903039633),(1511,55617266144289887205113992),(1512,76171182140359338062487722),(1513,13651032017342168522807),(1514,126455515504777),(1515,9298212975316300472413),(1516,1824007880823758854),(1517,103912170799132),(1518,12618036865013211848726),(1519,3210107309380807507974),(1520,86871888371745),(1521,1139531116342124698),(1522,968376736504078399),(1523,11585118260681968443421),(1524,13208350699117684908079),(1525,931005871798913197877985361976),(1526,931005871798895159290219675704),(1527,183631797157967),(1528,9298240005716868702286),(1529,10551816865776501252125),(1530,100617193644201),(1531,1855536378696826912),(1532,120411020517559),(1533,9150666051479267893455),(1534,846779545692659869),(1535,124806919282857),(1536,1040450275608486038),(1537,1292586425275514912),(1538,3874072990348069928984),(1539,7969961814929762943129),(1540,118761349890134),(1541,3431468238265322127366),(1542,1040451924875927702),(1543,10671595673),(1544,12322934004627232448591),(1545,86871619936289),(1546,86867928424477),(1547,824246153520562321),(1548,1035946124346056878),(1549,4464548965584940433470),(1550,4239479217460481894408915371786376),(1551,4482848325663525781442146834940040),(1552,547232368480420023590592848008),(1553,102815008759953),(1554,2351166),(1555,116010759012502),(1556,34086941048854),(1557,3121214),(1558,1139544860908814445),(1559,481917599077490714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519340,get4 s2519340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba2edc22d1695 0x5e400b878f169a 0x1eaa345c82f118e 0x17c46f46b98bbe) (w 0x176c3c7481781da 0x2d4c156481d802e 0x1eaa4e9c0170f1e 0x2d643c74b4b8bca)) (q (w 0x1345874b4d802e 0x30c65a58bc18b52 0x30ce41788c715c2 0x2434468c2b711a1) (w 0xc0431f4c3593f6 0xf2425f84030b1e 0x1a6c37f8c350f42 0x1b4436488750dce))) (q (q (w 0x1ea42a585330d9a 0x2b843d284e51866 0x20bc0d58b07045e 0x1e9c3cf876305c6) (w 0x5c3c788810f5a 0x17c2ed88c70d16 0x1e3c03b805d00b6 0x8be4178b4d002e)) (q (w 0x1e3c11781c50bb5 0x8be41788c7002e 0x2352180c12d0f45 0x20bc00b878f045e) (w 0x1eb44dc87a0845f 0x2e0c2f180ed0e9e 0x1d8c00b878f0dea 0x9fc3d580a70e6e)))) (q (q (q (w 0x1343d1822f105e 0x1e3c583827f0f56 0x5fc0bc822f002e 0xa422edc82f118e) (w 0x5c3c785a904ba 0xaaa12ec22f014e 0x106c24942ab8596 0x1cdc3cf807d07da)) (q (w 0x11fc3b1822f014e 0x30407687a10792 0x58c155874f056a 0x1eb412e87ab04fe) (w 0x10cc3cf85db13a6 0x5c3c7826b02f2 0x5e6117882f118e 0x1e9a12ec87b128d))) (q (q (w 0x113c1e480a91402 0x2a63ce80170f1e 0x5e21f6c5930f59 0x20bc00b878f045a) (w 0x10ce417881d02f3 0x1e3c11786f5160d 0x5e402d88c7002e 0x2d442c9825c8bb7)) (q (w 0x29c39b807704da 0x1e7c2ed82830f56 0x10cc12f82611652 0x976117882f02f2) (w 0x21443a781290229 0x1dc39b876304ba 0x176c14187ab0ace 0x98459480a70f3e))))) (q (q (q (q (w 0x10cc417822f04be 0x4560bc80170f1e 0x11b42ea85ff0f59 0xadc08a87a1121a) (w 0xa0c3d5841f0ace 0x1cdc136805f0bb6 0x984594879f014e 0x20bc117817904be)) (q (w 0x45600b878f0866 0x11cc3d1847f0ecd 0x25c090844a82f3 0x48608a80170f1e) (w 0x58c117c17d1441 0x4540758b5d0dea 0x97600b878f0242 0x97e4fd81dd0e61))) (q (q (w 0x5c3c780eb04ba 0x3ac12f425d822a 0x97e08a80170f1e 0x9863d1814512b5) (w 0x982219c28304cd 0x2b2c0b184330226 0x49412f89fb045a 0x5c3c780eb0242)) (q (w 0x1b9212ec25d022a 0x97e46185e307da 0x97c3d184191061 0x943908125024e) (w 0xf0c45483f51642 0x229c01588df09ca 0x5c3c780eb04ba 0x1e9c3d281150242)))) (q (q (q (w 0x2e8c537853284bf 0x17943d687a90a96 0x22a412f87ab0bbe 0xad40d580250e42) (w 0x2a143d387a509ca 0x454075825d114e 0x2af212fc0170f1e 0x150407e81e70bae)) (q (w 0x243446f81c5152e 0x49412f806509d2 0x48412e88a70056 0x5c3c7811501d6) (w 0xb5c26e87a283cf 0x2434235846d0676 0x4940938a8500ca 0x229c01287211152))) (q (q (w 0x5c3c780eb04ba 0x97e3d081150242 0xad427581f90309 0x79c12f88df00ca) (w 0x3ac12e88a70056 0x45400b878f0f42 0xe5c42741e787ea 0xc7c2fe425d8732)) (q (w 0x2d4401c8b2500fe 0x3dc23e8479083e 0x5243a787370196 0x49c3a987a3028a) (w 0x115c22e80c1024a 0x183445d88750d4e 0x19fc33b8679116e 0x4841fa811506fa)))))) (q (q (q (q (q (w 0x9740f383c9089e 0x17bc10d87fa8073 0x178c3d681790b26 0x1e3c0f383c9022a) (w 0x1d3a065c8f7002e 0x30406e845916d6 0x5c3c780cb024a 0x79c1e48121022a)) (q (w 0x2c643c740cb9176 0x163206ec115002e 0x23c42ca86410462 0xd1400b833d0bee) (w 0x1a143fe8a670463 0x1a9c35582f705fa 0x37409387531062 0x45406587a30832))) (q (q (w 0xf24227812107ea 0x23dc01c825d03ce 0x1cdc0408b508073 0x112c3a987a30292) (w 0x45400b878f0ef6 0x32e0f3844f07ea 0x164c01e80a1128d 0x1eb43d48b510fe6)) (q (w 0x178c2f48737044e 0x49c3a987a30292 0xfd408a80170f1e 0x16a40f3844f0242) (w 0x16ac58c80cb006a 0x182433b868706fe 0x97401c86f30d52 0xfd408a80170f1e)))) (q (q (q (w 0x141a01cc3790242 0x48406e403d82fe 0x20dc17b82308143 0x1aac342870b0ffa) (w 0x1fc42d84cf0d4e 0x2cdc3a7863708ea 0x51c0a187a30e6e 0xf2408a81270296)) (q (w 0x1c82050c0a103ce 0x45201cc0a10072 0x5c58b40a18056 0x2b2c5dd40cb822a) (w 0x4940a2822d13f6 0x5c3c785e30196 0x28445381150242 0x26da06ec0390f3a))) (q (q (w 0x8b4510826702fa 0x3743d180e70226 0xe43ce80a1114e 0x45400b878f0b52) (w 0xd1c06b40398242 0x1a2442d896100fe 0x1eb40e184730f4e 0x106c0788bbf0556)) (q (w 0x9fc39b815902c6 0x8b41338433014e 0x1e3c0928127004e 0x48408a810d002e) (w 0x229c3d181e70792 0x45400b878f01ce 0x1e3c290803080ff 0x28608a8121002e))))) (q (q (q (q (w 0x99c2ef827f1775 0x48400b878f045a 0x1fc06580a1114e 0x1e9427480a880ff) (w 0x214450b40a183ce 0x81c57f874f02f2 0x5fc0fc87a70896 0x5c3c781851402)) (q (w 0xe5c0f3844f07ea 0x1e7408a80250e42 0x1ea44b787ac8153 0x1bac2f285df10b2) (w 0x86c225858f024e 0x138c2758a850eba 0x1e3c01287210152 0x1e8c0f383c9002e))) (q (q (w 0x454065802b0142 0x1fe01c87ab00fe 0x1fa050c1790f59 0xe601c87ab0bce) (w 0x5c0bc847517b5 0x47c08a407f822a 0x1d603a844a8153 0x45401c8be50f3d)) (q (w 0x1362065c0170f1e 0x238415a805d00ca 0x1d405480cb114e 0x1e3c08a80390f3e) (w 0x158c56b40dd802e 0x178c05041e78a82 0x17a43d4839915fe 0x3743d0814b0e42)))) (q (q (q (w 0x1d40548a850f4e 0x229c08a80390f3e 0x32c45480170f1e 0x48449340a18786) (w 0x1e7c03a80a90142 0x5c3c781150072 0x1d405489268143 0x1e3c08a80390f3e)) (q (w 0x194050805d002e 0xe5c54140a18142 0x9403287210153 0x1e7c03a81271152) (w 0x5c3c781150072 0x229c02e80a10f46 0x1b6c45440cb8196 0x45401c879f0196))) (q (q (w 0x2b1403f82ae81bb 0x37405087a3024e 0x1b6c4538a850f4e 0x1d40a187210196) (w 0x5c3c780390f3e 0x81c390407f822a 0x37405087a3004a 0x1fc3a78a850f4e)) (q (w 0x1b6c453895d0f42 0x45401c879f0196 0x1d408f80170f1e 0x1e3c08a80390f3e) (w 0xf244894039802e 0x1fe43b811c80eb 0x1172050c3c908b9 0xda41ab40cb8d2a))))))) (q (q (q (q (q (q (w 0x4560f8877681bb 0x47e144828702c5 0x48639b80810ef5 0x7660ec81d30545) (w 0x1162103c3c90805 0x32c16f422793a2 0x21fc3bc40cb81a6 0x1162118cb6f0f2a)) (q (w 0x1b9c387425d8792 0x25ac36c425f8b16 0xf2418242618afa 0x11fc38042898cbe) (w 0x107c03e83fe8547 0xd2c31981ba8557 0x11740e8801506be 0x1a6c15282a1131a))) (q (q (w 0x163c37686eb0c0a 0x4bc30c41bb81a6 0x4741fd8380860b 0x18a44af431f8cfa) (w 0x17f21a5c3c9068f 0x22ec23d8477097e 0x257c49b82fd05ee 0xd5e1e48343166a)) (q (w 0x24521fdc4e91401 0x181c2ee44339856 0x11e62538bcc8897 0x86223ec473099d) (w 0x177226cc15f02c2 0x25ac38645d58d9e 0x2fbc28245db8a96 0x181e1d284d08bff)))) (q (q (q (w 0x1172304c39509a5 0x7142af45878b0e 0x18360c886c28abf 0x112a314c67d0da5) (w 0x20c061444b8686 0x227a061c1190236 0x2314168463388e6 0x18de1a1845c85a3)) (q (w 0x1d943b4876f0792 0x24042d68ad48c83 0x1a74325808715ce 0xf2434b86e710ea) (w 0x8c631d82308b5b 0x1c7a32fc3690711 0x19de0f881f30e52 0x199a33cc9890f49))) (q (q (w 0x1b5a33fc413082e 0xe3c33346898c52 0x122444f43938726 0x1a5e2c988608d17) (w 0x1aae17d8bb90da5 0x257a361c5930e05 0x1a3436946c98072 0x14de2ea85368d9b)) (q (w 0x20dc2008bc50ed1 0x189a368c6cd0bab 0x23453285050462 0x19345d546d783fa) (w 0x207c34d86ff0c0a 0x13ac369896b0c4e 0x104436b80b504da 0x111401c8a770886))))) (q (q (q (q (w 0x189c28382308c9b 0x2bc1338a6509d6 0x285c36b864d00ae 0xe453b81fd153e) (w 0x38423c40af888a 0x78416a82d900d2 0x76c02388fd015e 0xdb426c8777070e)) (q (w 0x23f452885e906a2 0x2be01485e30886 0x2dc5b8808d11b9 0x1a425741db817e) (w 0xda402381db07e2 0x2bc2f484e10bce 0x2be01485e3076a 0x5940f8863b0c4d))) (q (q (w 0x76c02b823184d6 0x2dc446e8777011a 0x24b40058a0b014e 0x23f42f484e10bce) (w 0x7f41da80af069e 0x18423540a78052 0x25c4046871104d6 0x282c1858b7111ba)) (q (w 0x17a42f384d7125a 0xed41c480471232 0x2372057c0a70052 0x15c05e8b710462) (w 0x7f426b81db00a6 0x76e3bb85e90bce 0x10dc20880390da1 0x2dc40ca850117fe)))) (q (q (q (w 0x2b941bb81e30432 0x10dc47e8a770f3e 0xbd401c81db09c2 0xe2401380470082) (w 0xa41da85e90bce 0x1e8a023c0af014e 0x88c4bd40a78f2e 0x22d442f8be6815f)) (q (w 0x84455241db8446 0x3b440788de83c7 0xdde0a68b228463 0xfea257c2cf17f9) (w 0x7141078029154a 0x2ec02280b887f7 0x135e0708100808b 0x13660438877149d))) (q (q (w 0x19363ee8a690f79 0x1b4623388ff08d5 0x97a36bcab10e1d 0xe544a7425f89ca) (w 0x1b9644b83fe8db7 0x1edc3da8a070f5d 0x29c3b546eb8f62 0x23343ea46ed9826)) (q (w 0x1dc44e587748de7 0xffa385c76f0eca 0x1c3c43a8813167e 0x81e17d82068e1b) (w 0x1b4a197c32f0f3d 0x4445d847118072 0xe439b879d0f46 0x1ca6597876a8e3f)))))) (q (q (q (q (q (w 0x1d4e3b182e50f39 0xb7616e89ff0fb1 0xb7a3b3c1c50a81 0x11cc2434779984a) (w 0x1e561cc837e890f 0x30a20cbc1970a05 0x1002281c10d105a 0xff23cbc41b0102)) (q (w 0x281c3d047d98786 0x1f763d387a50f3e 0x97e3d3825f0f49 0x15b23fdc419100d) (w 0x133a2b6cb151616 0x1064269481d8832 0x1f6617d87d8903f 0x472416cbe3147d))) (q (q (w 0x27f2347c68f104e 0x4ac390482f859e 0x29a095c74f0ec6 0x70c57740a7813e) (w 0x213e13e88e89063 0x6a2428c0db182d 0xb840f641a9842e 0x11e60a8847883db)) (q (w 0x11a00bc01717e5 0x25a425d404782a6 0x15ae2b6856a8977 0x1752061c2e30185) (w 0xe412f42e387ea 0x15b601c895484bf 0x18e2026c5a90099 0xe451842e185c2)))) (q (q (q (w 0x79e0e281e68bab 0x2f7231cc0df11b5 0x28241be485b810e 0x218615f8ac290bf) (w 0x826311863d0411 0x204a311c6291745 0x15b231ec8150e32 0x1e843d1879d1792)) (q (w 0x116434a81188adb 0x1cf403d87808d2b 0x7960f281048e33 0x2a9243bc2731021) (w 0x18da43dca9b0342 0x6544c5463781a6 0x1f163e287d29103 0x1ecc3eb89950895))) (q (q (w 0x1f1432648978f92 0x227a326c7bd0fde 0x11cc5d247c5872e 0x22a66018118914f) (w 0x29b245ac08f0d59 0x11cc3de48b78ffe 0x231e0478066918b 0xff2462c8c50f61)) (q (w 0xd7433748cd85f6 0x14fc0ef85468cdf 0x10a413a827683bf 0x37429f42758846) (w 0x44c3d140dd89c2 0x2ba40938b4484ef 0x1e8c39081390e9e 0x1e14043876c8847))))) (q (q (q (q (w 0x1e1404087408853 0x1e8a466c8cd07fe 0x2bcc3d443d787ae 0x2b9c457842891ab) (w 0xff44f883ff07fa 0x134c1c88b7e915f 0x178c51f4391899e 0x176e2c985da91b7)) (q (w 0x194246ec06909ad 0x2d443d546518446 0x12f2474c7370f42 0x1bbc2ee44bd826e) (w 0xd8617d83608ddf 0x1e4c0638b650e99 0x184c08b474d8eaa 0xc5e18b8338822f))) (q (q (w 0xc7a09bc13705a1 0x6d453842d18c06 0x184e02d8104863f 0x1f343df83610f95) (w 0x292c27a43618fa2 0x1c845b68b4e8eab 0x6cc17047938f52 0xd741b285308f7f)) (q (w 0x64c0c584f691e3 0x181c07b803a91ff 0xee1d2860b10b2 0x3de39b8b470f45) (w 0x2052305c9850f0d 0x6d40f649158832 0x28dc19482f283db 0x189c4138842924f)))) (q (q (q (w 0x210e39b877b0072 0x25aa4a3c0390c4d 0xd0c5cb494f8072 0xac500879d0f4e) (w 0x1e9401c82e10eee 0x203c2074955889e 0x5bc296881905ea 0x25763bd80390eee)) (q (w 0x103c44983870a8d 0x25743d382b500ca 0xe024aec4e90f4a 0x1b4c17a89618cfa) (w 0x1ea42138b4a92d3 0x2f243538af11026 0x14844b587a30e6e 0x1e74018814b028e))) (q (q (w 0x51e09281270072 0x25740a3889d12ad 0x2a43d14521889e 0xad40328b7309be) (w 0x94390879d024e 0x2a609285210056 0xd0c4aa89690a0d 0x7143ce87a709d6)) (q (w 0x6ac01c802b03f2 0xe2c40a87a28a43 0x13ac29e886709be 0x51c4d38ad10822) (w 0x14843bb82e10f4a 0xe43bd80a90356 0x2a60928127089e 0x21020cbc1c3032d)))))))) (q (q (q (q (q (q (q (w 0x51c4d380b10b76 0x61c0cb84eb0392 0x4945ac8a2303f2 0x2882058c44f0152) (w 0x65c15a4147813a 0x51e0a38b59045a 0x1e84470822d0e29 0x2740a387310162)) (q (w 0xe459086ee8163 0x61e31881bc828f 0x2db20cbc4990251 0x2fa21d9c3b50766) (w 0xeb427044df8a16 0x16dc52f43ad8886 0x11cc60d452189fe 0x1bbe4a78bf68b77))) (q (q (w 0x283c50a489d8832 0x210c3b148e187a2 0x18ce01c86329087 0x1c024aaca150589) (w 0xe4345495d8582 0x10644c987aa92d3 0x1ea45b6891e92e3 0x26166128118923f)) (q (w 0x16fa4c5c3e3016d 0x1a341ff45a78b4e 0x264e13e8bce931b 0x1e8c39088630f51) (w 0x262e1f4898a90c7 0x13a2398c0ed0e61 0x16c487422f845e 0xdfc4e7499580be)))) (q (q (q (w 0x1eb4369867d0d36 0xee417983cd0f42 0xe41c583b5077a 0xf0c0958a7f05ea) (w 0x10dc04a85e30812 0x244a4dbc129147e 0x18c0328bbb0e9a 0x9f41e1846d0072)) (q (w 0x24b43d08409180e 0x26dc2f184e1012a 0x28fc0938129086e 0x2a5418685b89373) (w 0x13842f189b90612 0x26dc04a8a7f086e 0x2560948a3f024e 0xcc0bf8529062d))) (q (q (w 0xce4477870e862f 0x11ac2c98317070e 0x154136805904d6 0x1eb43d58a9500ae) (w 0x289c27080b7017a 0x110c00585e30bce 0x28fc09380390bd2 0x15604a812b0252)) (q (w 0x8b42f7874d044d 0x30403a42278436 0xf24113831780ce 0x1e7c01c83e507e2) (w 0x1eac23685e30f5a 0x138449687a10bce 0x25402a8127147e 0x99c05583168673))))) (q (q (q (q (w 0xe41ea83c9044e 0x178c3d680950f3e 0x1e842368129147e 0xce4179837500a2) (w 0x13842f3892d0f56 0x4ac0238055024e 0x3ba055c129147e 0x2cc113806711ae)) (q (w 0x1e8402883c9015a 0x24b41ba83d50f56 0x15447e843f088a 0x2543cf81270156) (w 0x1eb4023808d076a 0x4ac0948a3f0bc6 0x2b6413340ad88da 0xa3c343826d11ee))) (q (q (w 0x28e43d083c9106e 0x4a404682f50f3e 0x14ac4a2818281df 0xa402880090166) (w 0x3bc1c48a5306da 0x23f422285e90f56 0x2ac02a80ad0822 0x2342f180470f5a)) (q (w 0xed404a8129024e 0x2a5a023c12b147e 0x100a02aca85157a 0xbd426c40ab8d9a) (w 0x49c0928a3e815b 0x14040d2882881df 0xcdc0d3852a8307 0x2eec37a80b8834f)))) (q (q (q (w 0x2eea113c06300b2 0x1ae113806700d6 0x1f52113cbd10a81 0x5145a241338266) (w 0x7de0fb85fe862f 0x1eca19bc67506d5 0x2bb219cc7d7097a 0x128c58e436d8832)) (q (w 0xfc6139825886eb 0x92a21fc3950d15 0xfe41bf424b850e 0x11165d8839507f3) (w 0x141226cc30b1565 0x294a0cac1a1032a 0x78445143a7874e 0x2c607380b08a53))) (q (q (w 0x7ec5ad85290559 0xab60e2822d02fe 0x32a0fbc50903ed 0x4bc4ca87a10792) (w 0x82c19d8721005e 0x1a3a065c7630c4a 0xe43d0832f01a6 0x40409486188a53)) (q (w 0x243c01780410096 0x2ebc3d5841f0a52 0x1cdc065816304fe 0x23402987630f3e) (w 0x16c04b805f0136 0x5fc01c81fb0e0a 0x1dc5ad82ad0f1e 0x2e640c24041910e)))))) (q (q (q (q (q (w 0x17c0bf8b29121e 0x106443804100b6 0x10429481110f3d 0x2ca403b82ad0f1e) (w 0x1cdc04b876302fe 0x46a020c887011a 0xe4401404b825e 0x11a40cb80a68197)) (q (w 0xb6c17a87a110f2 0x1c14271853d117e 0x2b8c148898f034a 0xe4114806100ca) (w 0x27c020821b02fe 0x16a43cf807d021a 0x1ea43148794832f 0xc4439083270afe))) (q (q (w 0x14e445f802505ea 0x22040d287050f3a 0x8f4148802b131e 0x65c3b1805d15c6) (w 0x1040bf80390b52 0x7dc2be4197813e 0x2d0c2ee86d90cf6 0x14a20fbc1fd0732)) (q (w 0xac487876300fa 0x1ea439081f70f3a 0x7040fd89a30416 0x194571828302c6) (w 0x5fc01c822900c2 0xab43cf80410f1e 0x1e7c08881970f56 0x1e841e481ba8223)))) (q (q (q (w 0x1e74015890f0ec6 0x82c271872103ee 0x58c14287a90306 0x1840328ae31346) (w 0x14b40bf80390452 0x2fd4020821b0f1e 0x1cdc3cf8777055a 0x2cca0cbc7770222)) (q (w 0x2b840fd823d0502 0x5fc0888737032e 0x58a088c7770082 0x1e720cbc0410452) (w 0x174032895703ee 0x83410587a90e42 0x1043c78039032e 0x11520cbc2ad17ea))) (q (q (w 0x257c4bd86b311ee 0x22fc56d82f50f42 0x263c0d2879d09c6 0x309c0b1895700c2) (w 0x17411e81ab0382 0x4440cb8ae103f6 0xab43c780410436 0x1063bb817f0072)) (q (w 0x1eb4235828f0f41 0x1e7c3d185e112e2 0xbd456685e9070e 0x60c3d5826d007a) (w 0x2dca088cae102fe 0x4440c288030822 0x5fc01c87ab0522 0x10427588490a12))))) (q (q (q (q (w 0x1ddc570823d04da 0x2c22088c06500c2 0x1e740c2838117f2 0xbd402087a702fe) (w 0x12a0cbc777007a 0x1c843b1879f00fa 0x65c014802b159a 0x189c2ee88270cf6)) (q (w 0x44414285bd0e6e 0x13ac424817f0072 0x1743bb8ae10082 0x12e02084eb0f8e) (w 0x4465838baf0acd 0x4440e5808d1081 0x12c4438b5b131e 0x1ddc0bf804109d6))) (q (q (w 0x18640148bc28223 0x2ca43b18185032f 0xe41428737012e 0x2d6c443807702fe) (w 0x1ddc02084eb0096 0x65c3b1404b8222 0x23404b81850e6e 0x1dc0bf80390136)) (q (w 0x65e19b87948223 0x1ddc02084eb0221 0x1e7c03e83048223 0x1e740158acd0ec6) (w 0x1c841428737032e 0x268c10587a90306 0x2b1c443823d02c6 0x7ec43d81fd0222)))) (q (q (q (w 0xf428482f50096 0x5fc01c84eb1092 0x472025c0410eee 0xe447c411181a6) (w 0x1d3a0cbc16502ff 0xcec4a541a5819a 0x119c46882b08377 0x2544299833b0356)) (q (w 0x7ec3bb41cb8a96 0x8a601c881a83ef 0x26d211ec6291171 0xb04357428189ca) (w 0x2e742288346851f 0xab62c982230e02 0xb6e23784711129 0x88c182c1b516cd))) (q (q (w 0x2bc4d88346864f 0xadc5ce43378446 0x11c624b846488d3 0x1e7a294c5270afd) (w 0x2834158452b881a 0x176c3d445399522 0x28fa2b3c7ad0f4e 0xe2c4ed457d8bd2)) (q (w 0x23f428a85b989c2 0x24c42e6846d0916 0x1eac2b3859311c6 0x2543d0879f0bce) (w 0x22ec110877b1376 0x1ff436c86ff0ca6 0x25ac4af86af173a 0xe42be87a90e1e))))))) (q (q (q (q (q (q (w 0xb043b180c5024e 0x28fc09485e30f5a 0x1d4204ac78f0e9e 0x1ce43be879103b6) (w 0x285a0edc7650f7a 0x164c50e448b8386 0xd1422e45158792 0x19e43d4445d81a2)) (q (w 0x16f64e2837c8afb 0x452011c20d0045 0x111c5d441158fe6 0x17fe0d580ae888f) (w 0x18963d286bb0f41 0x12f601c847f0979 0xb5c3b38657108d 0x2a3c23684e90676))) (q (q (w 0x1c843d086cb15b6 0xe44b586ff0152 0x2640128a75024e 0xad40328a17056e) (w 0xac3ce80e7049a 0x7143d342d78f4e 0x2a43d042d785ae 0x26412683d30153)) (q (w 0x934054462981ce 0x14b431488df01ce 0x39c04c802b05ae 0x2a4058877a8153) (w 0x2c635388628153 0x2b7216bc7c50f45 0x135439b462981d2 0x1d3a26ac7ab0f46)))) (q (q (q (w 0x179426a81411376 0x1ea430286931122 0x2ec435886a70d52 0x24943d184cf072e) (w 0xac3ce80a90f1e 0x1c843d6812502f2 0x13562048411004a 0xb5a32bc85d0df5)) (q (w 0x88c32b874f028a 0x5e439084d50786 0x1e3c3d68125004a 0xb5e015879d0152) (w 0x21644a0847d0f45 0x194420886550f56 0x1d3c11184090df6 0x1e8416b80db00c6))) (q (q (w 0x2a43c787ad0c52 0x36e05488050132 0x17fa16bc0c1015d 0xf4c46f44d58182) (w 0x17742728b948bff 0xe43da87b70cab 0x1dc4438bc48caf 0x1926324811c8ceb)) (q (w 0x97a33cc50b1681 0x1dea343c77b0446 0x1a2e3d287a717d2 0x1d2347c223185d) (w 0xbb422646a9819a 0x1aee244895c889b 0x299a37dc1490c69 0x90c14546cd8d9a))))) (q (q (q (q (w 0x1dc600873a8517 0x14ae17a852a8e77 0x15723a6c5c3113d 0x1e822aec15d037e) (w 0x3343e841a5834a 0x15642e840cd8eb6 0x13361cd84cc8ab3 0x95e12b8b8504a9)) (q (w 0x1d4610a801b00a1 0x1d6e2738b690b15 0x1e5427985050f49 0x18ec33e8509022a) (w 0xe431386d304c2 0xe643bb857316da 0x11c441644f38e42 0x1b4e36289d48a0b))) (q (q (w 0xf861e283e11439 0x1e52144c28905b5 0x35405742db85ea 0xf561f183d48f23) (w 0x241a3e2c039112d 0x1b343e987d104e6 0x93c1a347f38102 0xf243668593120e)) (q (w 0x1ccc39e87470e8a 0x1d1627189f88e67 0x27023fec5e505b9 0x2ed43ed48038792) (w 0x206e0158184900b 0x99418888a309dd 0x17402b8b53032a 0x2a5c0fd84af0056)))) (q (q (q (w 0x206c27581c5150a 0x9963bb85e301ce 0x5ec0fc80e70a71 0x2aaa132c77704ca) (w 0xbbc2d344af838a 0x51442b83110bd6 0x268c09281a1032a 0x2a4402a805d02c6)) (q (w 0x13ac07388a3150a 0x9940fd802b030a 0x1d3a015c02b095e 0x6563d687a10546) (w 0x7e40b180e71521 0x1eaa015c02b02f6 0xac3bb41a18ace 0xa8e37b87ac84cb))) (q (q (w 0xd1a188c47f04b9 0xf245ce80750b8e 0x152c32a44af8446 0x14e60e981bc89df) (w 0x18621acc3590da1 0x54c27045a78072 0xe40554619876a 0x1e8c48a87aa8157)) (q (w 0xa8e151878e8da3 0x1dd2368c0390da1 0x189a37bcb2f174a 0x1fcc3bd46279576) (w 0x2462399c0390e66 0xae415e481b86a6 0x88c06486df0bda 0x3260b3816d0d1e)))))) (q (q (q (q (q (w 0x7a215cc08107e1 0x16f41bf41e98416 0xaf621789a68417 0xfc650780e30209) (w 0x269c1878a370751 0x10d44d343a986aa 0xe9e1d3842c8b7b 0x20b64d387f710cd)) (q (w 0x462424c41b065d 0x117c29b485781a2 0x86242ec52d0072 0x1e7a007c00f03c2) (w 0x12642704137826e 0x1b61e7806c8433 0x1cdc390812f0ec5 0x21e65e58782825f))) (q (q (w 0x2206239897908f9 0x1eb43d38593114d 0x1e7a44bc7ab0f42 0x229e17a830f0cca) (w 0xcd64d383351469 0xc204dc09b1819 0x6417948b990a2 0x205423a8996917f)) (q (w 0xc742d748159026 0x2eb227ac51109ea 0xcf435942838506 0x144601c841d082a) (w 0x81a19ec33d0701 0xe436b46b38d1a 0x234620d84d28daf 0x23be24482c111c9)))) (q (q (q (w 0x15ba47cc0391849 0x574108857f0bc2 0xcae19589ec8423 0xdfc2b7c67d0e21) (w 0x29b40d180b8922b 0x53e0348437029e 0xba0d1c2cb0915 0x94c20143fb87f6)) (q (w 0x21ba201c0391032 0x7f402840ad815a 0x13943f3448b8716 0x206c1e882f2924b) (w 0x204a40dca0f08ca 0xe403a48138072 0x25061e189d880eb 0xae601c816f0571))) (q (q (w 0x29fa4a2c4db1841 0x29b40a7800d065a 0x10224afc08f1297 0xe40f8496b811e) (w 0x7be01c81ee83e3 0x46a0f9c03903e5 0xe408c411b8072 0x47601c811c8233)) (q (w 0x95212cc03904b1 0xe412d42558072 0x24e601c893884b7 0x25da483c039120d) (w 0xe44be49718072 0x25e601c897e92ef 0x20424bec0391669 0xe438448118072))))) (q (q (q (q (w 0x1c3e01c870e8e13 0x24da2eec0390bb9 0xe44d249378072 0x263e01c89b292ff) (w 0x2aa2389c0390e25 0xe440c49a58072 0x26ce01c8a1c9033 0x1c0a44fc039113d)) (q (w 0xe438047038072 0x12ce01c84b28e03 0x2e82261c0390985 0xe45d249b78072) (w 0x208e01c88229373 0x2eca4e2c0391761 0xe454e49cb8072 0x244e01c8912939f))) (q (q (w 0x306a03fc03900fd 0xe433b49d38072 0x1b0e01c86c28cef 0xd5a355c0390d55) (w 0xe429b43578072 0x112e01c844a8a6f 0x1c32344c0390d11 0xe4243470d8072)) (q (w 0x18f601c863c890f 0x188a1a3c039068d 0xe445446238072 0x21de01c88769153) (w 0x1a5208bc039022d 0xe43bc46958072 0xb4601c82d08ef3 0x16ea19cc0390671)))) (q (q (q (w 0xe413045bb8072 0x10fe01c843e84c3 0x1b6a088c0390221 0xe415646db8072) (w 0x261601c8984855b 0x8f219bc039066d 0xe428a423d8072 0x45601c81148a2b)) (q (w 0x159a222c0390889 0xe42ed45678072 0x65601c81948bb7 0x1aea313c0390c4d) (w 0xe427746bb8072 0x1bde01c86f689df 0x19224aec03912b9 0xe436646498072))) (q (q (w 0x1aa601c86a88d9b 0x1952219c0390865 0xe40d046558072 0x95e01c82568343) (w 0x1d323f9c0390fe5 0xe4257474d8072 0xf8601c83e0895f 0x4da42bc03910ad)) (q (w 0xe443c41378072 0x225e01c889690f3 0xd2a40ac0391029 0x43402340398072) (w 0x79e15381e6808f 0x36a01dc1390075 0x2a401540db849a 0x4e647c80168057))))))))) (q (q (q (q (q (q (q (q (w 0x1d3a153c5e915d1 0x1dea09cc78f0272 0x2e21a5c78f173a 0xf8c1f4898b12ca) (w 0xfa630a825a87c7 0x2b4527838b1011 0x1d244b48774815b 0x15bc32646158ed6)) (q (w 0x193634f837e8adf 0x23223a4c0630205 0x2be2404c9b70d3e 0xd0c14d853103a6) (w 0x1c442c2898c83a7 0x9cc040887712ee 0x7ee5aa81fa84e7 0xa8214dc49908c9))) (q (q (w 0x17422c2c29f0022 0x1e9a0ecc2bf03b2 0xf5403348779246 0x6c169810a80cf) (w 0x234c3cf42d38952 0x1eb42398c1300ea 0x1eac2dd879e87ab 0x58c115824b118e)) (q (w 0x41400d83ef07ca 0x131c57480e109ae 0xbbc09383f10f42 0x92e5f08c1300e6) (w 0x92c3c789f707a9 0xadc1f887a10f5a 0x304c03982ef024e 0x1e7a125c39517c2)))) (q (q (q (w 0x17843d6847300ea 0xfc43d0876301a6 0x304c03982ef024e 0xbbe60988d317c2) (w 0x1ddc283816503e5 0x11b403a403d807a 0xf962a5844a87ab 0xfbe17d89610e21)) (q (w 0x11364d3844d124d 0x162a254c0990c51 0xd7c44f44d789e2 0x1c4433e838d06fa) (w 0x18a617f83808b77 0x232658d899706fd 0x23e63d080d30f1d 0x1b0a491c45306f9))) (q (q (w 0x1ec172496188e6 0x92c17787a892cb 0x6cc475424b8f1e 0x6cc32e42ef835a) (w 0x18141508a71035a 0x11fc3a742a1928e 0x19443a7465d8e02 0x19ae2f8866a8ca3)) (q (w 0x98e48382631201 0x11b42c083cd07e5 0x196e52a865a87e7 0x17ba186c30d05e5) (w 0x1d3a22cc45913a2 0x1eb209ac721026a 0x29a43d445db8bb6 0x263617a89149317))))) (q (q (q (q (w 0x38c282c5050f59 0x22da4dbca3f07a6 0x12862508a0f0016 0x1284082823f03c9) (w 0x49c03483d3118e 0x17045748a3f0dda 0x8fe51f89b701c6 0x25aa250c2b70341)) (q (w 0x26de1e98129086e 0x26dc4e8c4991429 0x22c211fc23f07a6 0x235211fc23f024e) (w 0x103c17a837f130e 0xa8c2e087110cfa 0x18c0608093173a 0xdfc24581f09163))) (q (q (w 0x1c444a3867d0c76 0x2cc17a8163003e 0xe144cc816502fa 0x1dec4278b1f1106) (w 0x1ddc3c781271162 0x10c421e879d004a 0x9c4eb843b0ffe 0x1e8c07b83d700c6)) (q (w 0x3dc0498127024a 0x2ce20889a6803f 0x7e00f812712c5 0x246a09ac1350e6d) (w 0x1eb21c2c1270132 0x122e3d087ab0cba 0x49c2f189630546 0x1eac4ae87ac8cbb)))) (q (q (q (w 0x1972458c78f0e9e 0x7c11f8385086a 0x22921c2c095003f 0x19761dc899d085a) (w 0x1bc15b86130811 0x10b42528b9d079e 0x1d8c3c788f9133a 0xef41dc823f024e)) (q (w 0xe1400f865d0ef6 0x29b40a7885280df 0x4ac21b8127011e 0x7c037814f825e) (w 0x29b4031874280df 0xdbc59d8102870b 0x29b41bb804f05e6 0xdbe034808f024e))) (q (q (w 0xee63ce838b1319 0x18c1dc89990695 0xdc40858103056e 0x10ec21e87ff0fee) (w 0x1bb4093806906de 0x1d8c11f88f9147e 0xdbe00f806f15d2 0x1bb21b8c0770239)) (q (w 0x1bc1b7801f11a6 0xf0c1b8840880df 0x177c3d684731226 0x8fc47c87a30f42) (w 0x7c38886030ec6 0x256419d854286df 0x1e8c3d087ad112e 0x42c02788b686e3)))))) (q (q (q (q (q (w 0x15240d583710956 0xd2c2bb80af056e 0x1eac096850b0ef6 0x1c4436c869b06de) (w 0x1e8c47c87a9129e 0xe2c11f81270ec6 0x1cc1d883b70f1e 0x269c3d28a3f104a)) (q (w 0x1bb457483ab0ffe 0x53a027c01f00de 0x7c037804f076a 0x248418489de809f) (w 0x1ce27084a500df 0x4bc574812b086e 0x129404a414f824e 0x13c09384e100de))) (q (q (w 0xa43bb4309803e 0x244c1e1896a8697 0x11b43b188f906df 0xdc600f823f0f42) (w 0x16442a484690bb1 0x1ea428588070aee 0x11cc26487ad0bc2 0xdbc36c86f10996)) (q (w 0x23e4089877b129e 0x1e843c787630f46 0xc243d287ab047e 0x1dea184c371003e) (w 0x2e413684ad0efe 0x1ddc093808f00d2 0xc2421b827686df 0x6ac271801886e3)))) (q (q (q (w 0x294c17a82e109f6 0x660b7870f0d7a 0x641dcc17f0f4d 0x18ec1b8877b02de) (w 0x1e943c78777128e 0x13c21d843105e6 0x13c0a780290612 0x57416a4019803e)) (q (w 0x2a7c014800f02be 0x3e17684a7003a 0x17a4007842d00e5 0x6437681290bc6) (w 0x13c00f8127029e 0x16bc46187a48033 0x1c9c39f40738b26 0x2fb45f5846d0f42))) (q (q (w 0x1cc20880a509c2 0x1c444a7869b0de2 0x8fc2f481270b26 0x178c39b87ad0f3a) (w 0x1eac00c86ed009e 0x152436140a5803e 0x104427080dd08da 0x13a44a786f100e6)) (q (w 0x178c3d687ab014a 0x7c11f81270dda 0x22da039c019009e 0xbb454a89e1065a) (w 0x10dc27085e31656 0x64027823f024e 0x25843d140a580e6 0x26841768b2a81bb))))) (q (q (q (q (w 0x1eb406e854909d2 0x8fc3d087ab0032 0x12cc3d1414f814a 0x1394161858b052a) (w 0x1b2447b85a50f4e 0x71a16ac7ab0b26 0x17ac2bf8213042a 0x53c20885af0a12)) (q (w 0x164c57484e9009e 0x1eac06e82d50a92 0x1e944a786f10f5a 0x8fc3d080190f3a) (w 0x37600f80a50f1e 0x162c2cb8595107d 0x27ac3bd822302d6 0x153c4c482f505f2))) (q (q (w 0x1c3c35e84e50a9a 0xc4c1c28406829f 0x49c4d082ed011e 0x14c210acae9147e) (w 0x53e2728343029e 0x8542a488010f45 0x13a4285814f0f4e 0x253c36c87ab0f42)) (q (w 0x1e9436488f70b4a 0x2943c780dd0f3a 0x8fc00f801900e6 0x1d24449414f8f52) (w 0x12ac00e808f00d2 0x17840a7843b0ffe 0x29451f8ae901ba 0x1cc00c801f024e)))) (q (q (q (w 0x251c325836e8033 0x10341bb83130052 0x1e9421e808f00d2 0x1bb451f8ae90f1e) (w 0x6600f80190bce 0x58c0ee89371275 0xf0c03181010486 0x29b420480b90012)) (q (w 0x1e84034808f024e 0x1bc2039c79d047e 0x15fc28485af129e 0x164c2f582130822) (w 0x10f401987ab0f5a 0xdcc1b4882d00e6 0x129425582f3003a 0x64469804f003e))) (q (q (w 0x10ec1bb407388da 0x1dec4438032814b 0x296c3c782b7173a 0x40c08580c100c2) (w 0x2941798073003a 0x234c047801f024e 0x252a030c0690032 0x49c0308ae9086e)) (q (w 0x7c04a808f003e 0x1384502809480c3 0x64027801f024e 0x241c025863480e7) (w 0x17a4007803303d6 0x10b43d687ab0822 0x4bc2f385e300e6 0x6403086ed0252))))))) (q (q (q (q (q (q (w 0x3e093801f009e 0x6603882c70201 0x49c00d82cb11b9 0x2ba451f86ed001e) (w 0x22d40ce8c1e8037 0x6408181630012 0x49c070808f00d2 0x2ba451f86ed001e)) (q (w 0x8ac03640198036 0xddc00482f302c6 0x22dc070808f00d2 0x6c00c801d0ffe) (w 0x49c3768a3f15d2 0x2c2524009801e 0x16427080b700d6 0x10244ce806300ca))) (q (q (w 0x3c093808f11a6 0x6600484370bc6 0x10dc00c895f0255 0x1c0200cc009024e) (w 0x2674270801b88da 0xca00fc409079e 0x1bc196894503ea 0x101415a84e1094a)) (q (w 0xabc15b801f00be 0x1eb400780e116e6 0x49c2f387ab0bc6 0x64094812f0012) (w 0x136c52c899c809f 0x7c029805f009e 0x2e0c5b982af056e 0x179c3d5800f01c2)))) (q (q (q (w 0x4bc2f187ad024e 0x7e00480190252 0x1e9454289570065 0xadc2c982290ace) (w 0x2a7c02c805700a6 0x21f4216801d08f2 0x3843d4801f0822 0x17a42f187ab0f5a)) (q (w 0x64094812f0bce 0x29d4004800f024e 0x258a004c127001e 0x19344e2400f8286) (w 0x243d1879d11aa 0x174200cc7110cfa 0x15e40ad84cb03aa 0x280c53c86630aee))) (q (q (w 0x170c2bb401f8b3a 0x16bc00f83a113a6 0x1b64378827104de 0x1b244a780cb1122) (w 0x16c60e401f8832 0x244a027c0690d5a 0xd3202dc98f139a 0xbaa030c5f30ce2)) (q (w 0x222c32782bf0ab2 0x8dc545406384f6 0x104c372406380c6 0x1022035c3c50b32) (w 0x14da036c3d30132 0x96a037c0110026 0x6fc3bb4073810e 0x2de3918776814b))))) (q (q (q (q (w 0x2e647c80750f41 0x1e1206ec6630d69 0x42e3be87810e26 0x4620a1c8430f45) (w 0x11cc4a9414f80de 0xc6c144419d8792 0x204c377868d106e 0x11b440941bf8e22)) (q (w 0x1b3446087b083ab 0x42c387808110ea 0x42e58987768103 0x18ac2f880cf0a05) (w 0x240412d827102ea 0x7764a3864b0446 0xcba0fac0c11151 0x1914564421390ea))) (q (q (w 0x185a10ac5090b6a 0xe5459c423f810e 0x836106855c8487 0x9ee3b684290b4d) (w 0x13ca144c3a10ddd 0x19f43d4872105b6 0x2db40f881650e22 0xb564a3863b0eee)) (q (w 0xb6e3c383570f01 0x104408783d509c1 0x1a3409388370156 0x46a17cc3c90e22) (w 0x21c2d34309904e 0x7e285801e8627 0x1f8c3f483950d11 0xcb63dd87d10fda)))) (q (q (q (w 0x18521a6c28515c1 0x1b6c3ce436994e6 0x2bc440e87ba86df 0xe1647c898486e3) (w 0x1adc2738515130d 0x18dc22e80850bf2 0x1e3c3d583c90222 0x13b41c280090f3e)) (q (w 0x1c4430186c91176 0x10842ad43cf8f42 0x25845de832106ca 0x1e7a1b2c63312e2) (w 0x197c1ad40b38166 0x65e0cb850687ab 0x28d420881650429 0x301210ac9a7159a))) (q (q (w 0x18142d985af03b2 0x1a7437886ff0442 0x106412e866908b2 0xf2405387a308e6) (w 0x17a42c980090f3e 0x1e3c3d585e10f5a 0xa9c1db87a111f2 0xf3c3ce824d021a)) (q (w 0xbd403f40a7870a 0x16b4050833b0712 0xf2447c878f0f56 0xf3c3ce83b70f42) (w 0x1dec043810d054e 0xe14004879f014e 0x29e5cf85f480ff 0x104420c89a70f3d)))))) (q (q (q (q (q (w 0x269c18783a683b3 0x251c413811c874f 0x10163bc87a0879f 0x1e7c1ca846f0415) (w 0xf8410544078012 0x1ad409f84e70732 0x21400085f70c3a 0x101c1e4845d0222)) (q (w 0x1e7c34d8947104e 0xaac388867d0012 0x14b438880b90d1a 0x23e4276879d026e) (w 0x243cf83c90f1e 0xe1404a80f10f42 0x2e440274001821a 0x10c03482d31326))) (q (q (w 0xbd41c488250092 0x106423988370f5a 0x49c3d58ae90f46 0xee2021c0090f3e) (w 0x1f1c13e816503be 0x86c271826704d6 0x178c3d685ef0a2a 0x28439b833b0086)) (q (w 0x1dc03e863b11ee 0x1b2405c868d0d36 0x12c38883cf128e 0x43404a878f11f2) (w 0xe14004879f0792 0x1fc3d480010f42 0x106436640018f56 0x10e004879f0f46)))) (q (q (q (w 0x10c2f184af0f59 0x1e7c000877b010e 0x1e3c3d583850012 0x19fa000c7a111f2) (w 0x121426840438bf6 0x2dd43694049871a 0x283c15188e4809f 0x7d203fc91708da)) (q (w 0x104421d828d0716 0x11344d3830f10ce 0x164c2e7411186aa 0x204c44f87ad0842) (w 0x119c25b846d0946 0x2d0c06086a70dfe 0x1e3c29689850272 0x1e7a09fc79d0f56))) (q (q (w 0x4fc00041df8626 0x26ca09fc5730f46 0x139c1838595078a 0x2a2435b866d0cce) (w 0x19f425b8381000a 0x16ec5a187110d4e 0x7d63ce898505ca 0x1ffc13ec08f1141)) (q (w 0x12c3bd814303be 0x4fc19d835303ea 0x14b400084ed021a 0x4fe3d187ab0f1e) (w 0x109c3cf827d0e6d 0x44e286d10822 0x1ea43d188d50f56 0x1fa09fc79d027e))))) (q (q (q (q (w 0x17843cf87ad0832 0x1fe1aa83a909b2 0x1e7c20c81d5122d 0x4fc3d187ab0222) (w 0x219452341118002 0xd5448b813f925a 0x139c49f89b283eb 0xe040028a890d6e)) (q (w 0x119423383c30676 0x1c4406084990cfa 0x13b417289850272 0x1e3c08880010a5a) (w 0x238a09cc79d0f56 0x126424b88470546 0xa36263844f08da 0x2f9c1e18a150e9d))) (q (q (w 0xa342f187ad0bde 0x251c37f86e70c0a 0x40888b430e1e 0x1e3c3bd82230f56) (w 0x4440fa81390096 0x10544d541118002 0x11941e180ab07fe 0x180c08e80c1019e)) (q (w 0x217a09cc7110d1a 0x47409c80c1071e 0x476388867d0c06 0xb4e18583b10711) (w 0xb4c183ca0f122d 0x23844ce438586aa 0x126447e84e1077a 0x1dc1e283fe871b)))) (q (q (q (w 0x264c37f868d0b9e 0x58c5a1871113a6 0x164c20c87090352 0x274c37f85ce871f) (w 0x1ac1d8c5931686 0xe3c3bd80870446 0x1eb43d483bf0ea2 0x128c38483190016)) (q (w 0x1bb4093846d141e 0x1e8c20c810d15d2 0xc663ce80090f3e 0xb9c17484850761) (w 0x246419d82d085cf 0x1c444c884e31366 0x58c1df875085a3 0x43c168800b1326))) (q (q (w 0x1424173813900ee 0x1eb437885930b5e 0x49c0d485e11686 0x1e8c20c8ae90dda) (w 0x25418c879d0f3e 0x14b43c787ab021a 0x15cc08880090002 0x21c173813885a3)) (q (w 0xb443bd85e10f5a 0x1e8c004879f0ae6 0x43404a83190f3a 0x14b4088878f0f56) (w 0xcec48c41398002 0x1e74388867d06fa 0x14b418c813911aa 0x1e8c04a878f0002)))))))) (q (q (q (q (q (q (w 0xe14088810d0f56 0x44457480950002 0xcc408a4139821a 0x1cdc47e838d09c2) (w 0x12c0f5811d00fa 0x18ec498878f024e 0x17a43d4879d128e 0x409c80950932)) (q (w 0x243cf87ab021a 0x1d141e0411d8222 0x23f42c984e10b16 0x17540b287ad071a) (w 0x21c111823f0bc6 0x191c373811d0ef6 0x1eac3c781270e1e 0x25424c85e90f3e))) (q (q (w 0x4440048931021a 0x140a088c1390002 0x44208ec0c1010e 0x446000813903ea) (w 0x4e640e83710fd9 0xe0c4800302ed 0x5de1b38a1f06c5 0x33c41d800302fd)) (q (w 0x934025898505ca 0x251c31d879d09da 0x1d3c35d87ac8007 0x1e7c4f18a0f0936) (w 0x6263c7846d103a 0x12dc33384210721 0x63412b42d18092 0x18b45c385b11592)))) (q (q (q (w 0x164c430830505a2 0x1dec4c3818d8446 0x1bfc38786470006 0x1e744a786a70de2) (w 0x4443c787ab0f4e 0x5c247425789da 0x2714578842102ee 0x1dec0c682570f52)) (q (w 0x113c27684b70006 0x1eac3c784eb0002 0x1a9c3ce87a30f4e 0x253c37f86f10db2) (w 0x191c388867d0c06 0x612001c1110e1e 0x13ac025817f02ca 0x251c31d87a70f1e))) (q (q (w 0xc140608504802f 0xf0c17e81dd0d1e 0x88c0438ae70cca 0x1e7c388868d021a) (w 0x5c3bd41778012 0x243cf841902ee 0x1e9c3d1879d0006 0x4276878f0f56)) (q (w 0x28cc61740038222 0x2ab444480c10676 0xf0c4aa83c3036a 0x65c17a830b07fa) (w 0x1a342d288130312 0x1b2420c863b0d4e 0x1e7c4a3894f0e22 0x1e3c275804b0136))))) (q (q (q (q (w 0xe2c55040178f4e 0x104431a86ef0ffe 0x1e7a0bbc9a7042a 0x209c0bb8189949e) (w 0x4442758001128e 0x1e8c3d5878f0006 0x23c31a41778ef6 0x1dec3d58215181a)) (q (w 0xc00b8176831b 0x1e8c08887ab0002 0x43c15b831e802f 0xbd4185840107e2) (w 0x1c4431d868d032e 0x49c275804b128e 0x1dda0bbc0090f3e 0x88c3d68029060a))) (q (q (w 0x1a40bb877b0bc2 0x1bb451f8ae90832 0x43400b80090f3e 0x1eac3c780010006) (w 0x5e3d181110f4e 0x2145ef80cf0231 0x65c17a840107fa 0x106436883a10736)) (q (w 0x1c4434687ab0f46 0x1a40bb41978096 0x4340cb86ed147e 0x251c413863b09d6) (w 0x1e9c3d487ab0832 0x59428341778f46 0x5dc3bd88a7047e 0x1e7c4a384190c96)))) (q (q (q (w 0x1eac3d1801717f6 0x427580030f1e 0x20c08d40038222 0x169c04185f8802f) (w 0x65e2f4800282ef 0x5fc0b287c71051 0x1ddc31d878f0f4e 0x13ac2f48b8b128e)) (q (w 0xdf20eec0030222 0x1a8c1c9848d06be 0x10446044215970e 0x2404483897300ee) (w 0xafc1ed83c3042a 0x6844ee8be70bde 0x113c11185e30f5a 0x1e3c00184c70002))) (q (q (w 0x1dec3ce87a70f56 0x1c4433e894f0dfe 0x181438786e70c8e 0x1ea40ee8111128e) (w 0x6340ef4197832e 0x1e3c000819709d6 0x6360ee877b0222 0xd7c29a82990a05)) (q (w 0x2e1c1ed86a3091a 0x25dc4dc83470d9e 0x164c5a4854b057e 0x1ea40d0822301e2) (w 0x1eac3d380950f5a 0x4342f185e90f1e 0x131c0888001089e 0x243cf80870006)))))) (q (q (q (q (q (w 0x60ee818d0ef6 0x6ea001c3390f91 0x9b4404418d8786 0x224c61386e902ca) (w 0x1b642108a5c832f 0x12dc21081d68377 0x75e1ca89c515e2 0x7764a786ff06c9)) (q (w 0x6c60d885530a65 0x15da10ac6e116fd 0x9e212bc8f10a9a 0xa640e8898f014e) (w 0x23fc2988655002a 0x29e11b870f0d7a 0xb9e060846711f1 0x263c0ad80790bed))) (q (q (w 0x29c00a829903a2 0x1af447f85310caa 0x101203cc2370e1e 0xd9c52640a790de) (w 0x1b4444f86ef0aee 0xbd400380a70716 0x1ea4285857d09ee 0x253c36c87a50f56)) (q (w 0x1e743d1870f0d7a 0x23e40148a3c800f 0x23e42c3897a8053 0xcec1aa81ab0f42) (w 0x1a6c3c7853f0a82 0xa408c40a78e22 0x15242bb83a50e42 0x75c3ce8007014e)))) (q (q (q (w 0x142c3c784e90f46 0x1a9c3d287ab0f52 0x1c44301894f0db2 0x178c2968001130e) (w 0x63417340078f5a 0x3143a784a317c6 0x1b9c3c780c111f2 0xa636485a50e1e)) (q (w 0x1eb422f87a70232 0x400387110c06 0xa5c00d8464800f 0x164c4d9858b0786) (w 0x6e060870f0dce 0x11b414b882b08c9 0x3042c986c30b9a 0x44e089877a831b))) (q (q (w 0x29c3ce82d102ee 0x33c00d818d0a92 0x1c3d5878f09d2 0x1b9c4a786ff0d4e) (w 0x27aa00dc0010e1e 0x62c3bd84f905ea 0x2dfc39b815b170e 0x1094213879f16ea)) (q (w 0x16c42d784110832 0x121424082bf0dfa 0x1e3c36185cd107a 0x253c37f86f10b26) (w 0x46211bc70f0d7a 0x164c0ee87a10036 0x1c4430187ab000e 0x6e58785730a5a))))) (q (q (q (w 0x199c5c3804d0ef5 0x280c21084250aae 0x27a428586d9046e 0x1ea4114894f0de2) (w 0x1c2c980010f4a 0x16e413c42378f56 0x1cdc1118221108a 0x155c1e182750bde)) (q (w 0x1d3c0c684650aaa 0x30447c80c5051a 0x1bc436c85930f1e 0x1c3c373894f0dfe) (w 0x8dc08c87a30822 0x6c3d4822913d2 0x1eac00385930f4a 0x1c44301894f0de2))) (q (q (w 0x2f04343401b8002 0x1eac00385930036 0x1e2062c0010f1e 0x1ea40d089e90a96) (w 0x6c22f87a7018a 0x253c36486f10b4a 0x170400087a50f1e 0x1e3d580070b26)) (q (w 0x6e1ca892315e1 0x1e640e846d122d 0x11cc4b8841100b5 0xd740098060818b) (w 0x18604284c10702 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,70730425570698803507068954),(3,136351924355103),(4,1761313),(7,118208171581585),(11,1288059732145463303),(12,8855446079908441407601),(13,871610737132246594920365948955),(15,309521583996816496009446613025),(17,1085496714558021798),(20,9334890229658173038619),(21,8523238031402942586926),(28,63777782030386),(29,129661463554705191426285585),(30,11142873876292594753578),(32,129208119910446),(33,29319735037954830299922472),(34,7969822186296669536401),(35,932345738648887327),(36,12987070831176561827872),(37,15503646766),(38,126456119107681),(39,62476251402708054973642869016728633416),(42,76170997447705630625464474),(45,65289926773522866186215450),(48,55497419014481076904617840642003001367),(49,63140865398117378243453527212329074712),(51,65894464019793467095040148),(53,4612122915425703313430),(54,120411020517535),(55,58830448975883),(57,11437373169107428753439),(58,50583642497050),(60,871580820129416288927610495008),(63,4888642616122063389896995339247648),(64,69521278336098899612852249),(74,102265185861665),(77,1040451924875927735),(80,1558295504688332826),(82,102815948431406),(83,71335294344905092519190559),(84,118210050777247),(85,47834259308566),(86,39050514736421599592238033223297531935),(87,32439284351002),(88,15201198103802206158880),(89,127007485272150),(91,1121523314097201198),(92,981886979522879519),(97,15090724712026558685213),(98,64984374927203939310100506),(100,3947868974391583105053),(101,66527433523256),(102,9150566931048664883227),(107,2139957435934103912454),(108,3320675157441081589766),(109,76170849999853829642182688),(110,195168951697480),(119,1008892088773951521),(123,123155772538913),(133,1058470170803527726),(136,1117021915707818015),(137,136354877677622),(138,1360182754642108454),(139,27808651527870649867649046),(140,157232310509594),(141,157232310509590),(142,85217990074399),(143,136901614207129),(144,100065759387671),(145,123709286916303),(148,86871888822305),(149,86871888756769),(150,1117024664419754081),(151,86871620321313),(152,1008893188151312417),(153,8486511163792654278743),(154,85772108693537),(155,1053962173935108122),(156,871584749913088770774127009824),(157,123155504037921),(159,8523409193480704614602),(161,123157517418648),(163,126458199138378),(167,10552019549200209666059),(173,222104838832168),(180,3800263492206267260938),(181,13208413748962376736809),(187,1842002486312034314),(188,725166959570427995),(191,1360145915297783846),(193,9150666051479267647654),(194,1040455773099507878),(195,14905446625006609326090),(196,1288147144863383583),(202,1135026963334766652),(203,7261672155512732973785459335241831),(205,1040455772025569454),(206,309514329630169990502728065046),(208,1135043461647253564),(209,129205167038621),(210,119857236893723),(211,136355549880457),(212,8892371075658583056529),(216,13356005718149585920045),(221,68457757101329665834318440583970627664),(223,30831187478399294049468448),(227,8707921672960638042284),(229,7708211984171665776226566818062434),(233,7342497225312352008643822783381510),(234,121502545149984),(235,61151627521332319459823603763085172768),(236,1040445321497026649),(237,623984046342550349375679430734),(238,309521584107537497796823965728),(239,117651435421727),(241,1085494515534741673),(242,623988277582909994478114914452),(243,8670987630975357657242),(244,8707705472140105195665),(246,91277847448039477437923375),(247,166029477404714),(248,166029477404710),(249,166029410254886),(250,1058472921126363343),(251,96768433111086),(253,76171182131347187582714022),(258,11142342353119804121105),(259,12618036867212570648598),(260,4132304886632550826000),(261,12322834916638464802895),(262,8892366574258851537069),(264,72846414752957380297089193),(265,1896135304252424214),(266,1010270297844469834767580012637),(268,8302021240248908120221),(270,11585118260682304167978),(275,9298240006267967348906),(279,1022419932032606358),(280,1053962723153895598),(286,481935193277063238),(287,11437373171306787553311),(288,136355885244595),(289,100949475365906288218857503),(290,1035928531555958934),(293,41875002485992103823002917621199249441),(298,1396146674501828646),(299,111234531356220838533414989),(300,1396146674501730326),(301,1396146124410372118),(302,1558296054712688666),(303,128658296438834),(304,62129386946608),(305,767587811867935584191443828791),(306,8523359635189951356974),(313,544983939262373913),(315,136354878718135),(317,8486322015906839584800),(318,120411020517529),(320,109412398870107956376723535),(321,136901480013993),(324,508960090112991264),(325,1116996623853338792),(326,14020538927446150824057),(327,562982392370012186),(333,1013430326775750810),(335,1414163272303001642),(336,18136064257743956060880902),(337,138550948626493),(338,1414162721943142426),(339,132501755527201),(341,12618117929806504124441),(342,4612231004014105813047),(348,93696215596118192817561625),(350,1121523315238363340),(353,13355924651156800397354),(354,138548934877277),(356,1139513522210095258),(360,123323420671536547729367072),(361,1040445326933696657),(362,131953073455183),(363,85216111026218),(365,579421831557904806560567574559),(366,1080987069696835665),(367,1288079525166710815),(368,56628540203050),(369,103371201177208931308200006),(370,355810211233259542),(373,220457719136328),(375,2176950013719759618054),(380,68009751608732953795108895),(384,1117024664420090039),(387,1058466322848481437),(388,238046415151126),(390,1040449725651321031),(392,12765709898994048802842),(393,47832447057951),(394,69521130730622216419066004),(395,123707340349597),(403,4612167936026800939039),(404,1058466323519627465),(405,1040449724912812182),(406,5030631863655118179298559530901591),(407,1540350933690155030),(409,65289705903524282327285908),(410,1040455773166624969),(411,8117553744526231134250),(414,100948663623588755467190278),(419,7785300018),(421,13892722734),(422,1121523313090617497),(427,4612167953621134729247),(428,623992510225406860959541330074),(429,8634058125577939419334),(432,7261716727097430492021553135042639),(436,5111761499046524597998770563842078),(437,13577312602188029493265),(438,106390084357094681826557981),(439,7600621570451344990256),(442,1139531115805499549),(443,65289410557456870878118033),(445,1504246261309063238),(446,183623811194954),(447,183623811194950),(457,1837530776011939919),(467,1058472921126330575),(468,8892389116448727556303),(470,8302025738900263403673),(473,1013424829015400495),(477,132505379938449),(490,8634071641874446803142),(491,123155772473377),(496,53882311598165),(497,64383085321286005657092240),(498,4612194984015260409898),(499,10551929453568162258970),(500,1292563332980850710),(502,16912425077),(503,56630687948874),(505,5111771402567208072658962749751389),(508,12322825909438941618199),(509,71032435610619940699447454),(510,1540279456911474758),(513,846783329437295936797848035379),(514,119850727112735),(529,123157584412705),(533,36271058496239748084465688),(535,136903762043084),(537,563012083009683516),(540,1121523315976511686),(543,4612194978516896579613),(544,75263491412736369298186390),(546,100949475338879192359239703),(547,75263048690874751508447377),(548,1117015867454570701),(549,486447589735653418),(554,13651032017341363142683),(555,1558296054712647754),(557,120411020255318),(559,15705358435),(568,1139534415481421978),(574,12987070831177367224352),(577,1837521980522823709),(579,37782510941182860168790047),(581,1135043460170219580),(585,2039904),(586,123709756661965),(589,139103053766856),(591,1139539913039519898),(592,1135043461647253693),(594,123709890822301),(596,127008291610783),(599,4612095893826194300954),(602,7140032177226189398194071995605024),(603,12987052816778052313120),(604,4612122900030191558685),(605,129207784661197),(606,4612167953620597448730),(607,12765628834200420605963),(608,1504258906229702735),(609,15090724729618744729629),(610,120408805466145),(614,12987016787981905887309),(615,1585320401323098144),(616,1585320401323032608),(617,1585320401054597152),(618,94018646532151),(619,13651113089833116254247),(623,108203325476540737525309487),(631,563012083009773610),(634,113652235457531251960594505),(641,30238650351638),(648,36573363751632148567212038),(650,563016480452206679),(651,1116992771535577142),(653,297137346941367964621597106216),(656,1080990919330308294),(657,1121523315976626377),(660,8892393607402762928297),(661,118757322833991),(663,126035128903319905672847442),(667,58830449360938),(668,10994750418568285085706),(687,9335137998015013806255),(688,1085496717980950733),(692,1058458625931321514),(693,1080994218401956027),(694,70730425570698807533109279),(695,76171182126842491329691772),(702,13208949747138566045766),(704,1135030266030686301),(706,1414163272303001611),(722,3416427),(723,2147737622),(725,126458200178759),(734,1121523315909517519),(746,1116992773346967574),(749,1134973634135023676),(750,424),(758,26105430022),(759,1666400589724663858),(762,213308745809960),(763,27179171846),(764,27447607302),(765,224853617901608),(766,378344154972897286),(767,1053962723758031002),(768,3481969),(769,3514655),(770,3547451),(771,12987016787981905428497),(772,12987016787981637378080),(773,1053968768856514614),(774,33853797224871843798065196),(775,940910601039015841510602686524),(776,3383583),(780,8302025743848468324497),(783,3318049),(784,216057524879400),(785,508963388580814865),(786,13356478657140603314218),(787,3221610538),(788,1504258905692782599),(790,3350823),(791,3186987),(793,563003285842821152),(794,136351656902713),(796,986375740105891990),(797,3547439),(798,76169927396920719559032864),(799,2140065535520910950406),(800,856725237389638850564774412314),(801,168780672630856),(803,3449143),(804,2029367048982220718102),(805,3547447),(808,5755947167477362286647),(809,3416379),(810,59380809392170),(811,8634112167667311427626),(812,4169401060405654708298),(813,503669413082284387587133374349276860506156),(816,222108463186019),(818,396364600662482975),(819,224306009833544),(821,21944680454),(823,32039633637626512138633226),(826,571994192503022884788084400151),(827,91282754872004460325232678),(828,13208413754460539248678),(829,3481935),(830,3514703),(831,1837521980254511180),(832,3187027),(834,3383639),(835,1053968768856653883),(837,13208922725544895512623),(838,3514711),(839,481917599413035034),(840,11585037196439035723823),(841,3383643),(842,3394610782210772688922),(843,4612231004015582208029),(844,65289927034732198289334346),(845,3514715),(847,118207567044679),(850,120410080772283),(852,414381199336103965),(853,463919145969901590),(854,6789108968389319205000),(855,32989308665882),(857,15827770336038032629782),(860,2072696),(861,563016480384835613),(862,3449191),(863,3481959),(868,416),(869,120960977658043),(870,50033685356566),(871,3481963),(872,1117015858729320480),(874,477437642238148614),(875,57181517660198),(877,4612194984015663063088),(878,8855491084563197567006),(879,481918149437308975),(880,13577312604388663763017),(881,123709756268697),(883,3449203),(885,916146359718113035518801985586),(886,123155906756641),(887,53332220182560),(889,1053968771675086944),(890,102816753819802),(891,623987672086694262817761796126),(893,9150598470542459920441),(894,36573880323514957748928556),(896,68727597662268),(897,68727262249052),(898,101716571013289),(900,508960090381549647),(901,7464550728467797728603775821422622),(902,66194370657973198062354454),(903,420),(904,428),(905,463920795304517711),(906,1053945129088696474),(908,8043600154838469697559),(911,8265069170115585171488),(916,9298167939323516395550),(917,83569393999959),(918,7140032177226632345236223594078240),(919,74962256293718162583183510),(920,120409074098346),(921,76171477202666982470254679),(925,69823436008529866393845783),(934,4612212999513684181024),(937,927828387811295254),(938,7261360160768925175141195976376392),(939,129206173802669),(940,8855419025868774957083),(941,8195009662498192237714924686901287),(942,1058448729051619482),(947,1062978719843836079),(956,50031738748959),(968,409860005375066123),(969,111230030490288337657126959),(970,1504264403250888721),(971,12618009843414642122777),(991,463903200903553035),(992,1117015867252736089),(994,623994323983093688972834766890),(995,127008761110697),(1004,12618523262569463603279),(1006,13651644583316341571634),(1017,76171477202615301061402649),(1018,12322934001327489499206),(1020,111227595520068409375907920),(1021,113643491678320666228826199),(1022,1121519466343170129),(1023,119311441690777),(1024,13577312604388730871887),(1025,12618009845614806229017),(1026,9298276029017134923869),(1027,13872496542763753201752),(1029,106390785351392678063595552),(1030,1058466873409683663),(1031,128657021952174),(1032,66528238829624),(1033,53332488683552),(1034,72543592885088743304986653),(1035,1053962723153895575),(1036,58830784872486),(1037,1058466322378367130),(1038,12987052816778924843040),(1039,12987052816778589241376),(1040,65288746528713412862705809),(1041,508963937799495697),(1042,116562259992721),(1043,3547423),(1044,9150666051479267508390),(1046,1040453024387555530),(1047,1139531114798792861),(1048,1085496717980688557),(1049,2039932),(1050,120960977617055),(1051,1540281106246066246),(1052,1040440377856114857),(1053,1360145915297792047),(1055,3099395317540793450536),(1056,136351858401432),(1058,88521223381088),(1059,121504357154906),(1060,103371201321290584211791894),(1061,132506184548448),(1062,1843312),(1063,12282405017),(1064,100615985537169),(1066,1139513522008596634),(1067,1288079523354763275),(1068,3514721),(1069,103366957998188231465033759),(1070,126451018448938),(1072,14020088509751536082989),(1073,12987588814957059964960),(1075,1040449725382910154),(1076,1139531116141191322),(1077,3481903),(1078,123707608785049),(1079,1058466322915647686),(1080,120410617782426),(1081,15235342503),(1082,3449175),(1083,128655343083563),(1084,76170591596771825752129568),(1085,1040455770481967273),(1087,56628540211247),(1088,37783211994024354503131168),(1089,101167351988383),(1090,824246703410593945),(1093,4427475311459307946008),(1094,9150593984536427307062),(1095,29319698144468883111936022),(1096,3416445),(1097,1035946125889749142),(1098,213310893555784),(1100,87971601817753),(1101,102815075917977),(1102,544988887064903712),(1103,53332488618016),(1105,842274846889312426),(1108,3579064711049474465818),(1109,1139513520800653469),(1110,1062978718233223343),(1111,846820507706706249576388157522),(1112,1135043458022735964),(1113,120408805474463),(1116,927842140230508701),(1118,846779545692618903),(1119,1058470171474722986),(1121,15100354663),(1122,9298140911124588765262),(1123,7933045805483725889684),(1124,827016490425869025854142144582),(1125,123709756620959),(1126,846820506821127387566534443087),(1127,8265123215508995563547),(1128,12986944724889504055321),(1130,131955220553809),(1131,102816686727321),(1132,120410080493651),(1133,139098825392161),(1134,6936818032816577257612),(1135,1053962723422486682),(1136,120410819068061),(1138,37783396411922746716946464),(1139,8486484158686758821927),(1140,12618689958981889875990),(1141,234211372563513350),(1142,3947837444795876573190),(1143,37783396411920545747304477),(1144,1630361895557537869),(1145,13872496542762679066649),(1146,1135043456143368222),(1147,3416435),(1148,119859249930267),(1149,1058448728715903022),(1150,123709622419609),(1152,1396148323836420118),(1153,8671005660219488985293),(1154,111225640025575111036100625),(1155,68727597629496),(1156,120410953302203),(1157,1053962723153674399),(1158,120960977617083),(1159,1058466323049865370),(1160,13892837422),(1161,50583642456090),(1162,5369356358),(1163,129207382008015),(1166,7626485627525184335897074103386156),(1167,111230030490288337657135151),(1170,1080992560946405475),(1171,1058466323519627468),(1172,1058469622188712090),(1173,1035930730914758806),(1175,1843320),(1177,995413729243398294),(1178,120410617757855),(1179,481935743771099215),(1180,563003285842837578),(1182,1843324),(1184,203424886579250),(1185,15100518517),(1187,432),(1188,3209985700644520198175),(1190,71032767710572707816292511),(1191,413),(1192,13356005721448725102666),(1195,1040449725517127830),(1197,1013413832088191132),(1198,563016480049291293),(1200,563016481123344475),(1202,2914833287466285522969),(1203,3911061066183834943494),(1204,563003285104230429),(1206,1085494518957400233),(1207,106390084321065885076029457),(1208,563003285842886688),(1209,11437373169657520209951),(1210,940906974040123966614305194044),(1211,30790016974870),(1212,544983387359035417),(1214,43435675926559),(1215,15090724729618744729610),(1216,8486488679886492393677),(1217,8486466158589753508040),(1218,2147737626),(1221,1504334223447285834),(1223,17594266632214),(1226,129207314800791),(1227,8855419053355559501905),(1229,891425031574052344718489616454),(1231,73752592536779443454320793),(1233,132503232192687),(1234,1288079523354763293),(1235,127008090284239),(1236,12323397936965059477583),(1238,534850550051423518200377278608),(1239,127000640020519),(1240,120960976576539),(1241,7785431122),(1242,109412398870107956041179215),(1244,563013732679901276),(1245,114860719424487787185266717),(1246,9298240006267967611082),(1247,9298240006267967471818),(1248,12618009843415447429145),(1249,1657454962584387664),(1250,508960090113040416),(1251,120960977551443),(1252,103366643802285),(1253,1135026959375073312),(1255,1080977166776893528),(1256,123709756686493),(1257,544988887400505424),(1258,931039717331005828323848421448),(1262,14020088512500718198876),(1266,9150566931049000927325),(1267,12987070831177098764368),(1268,13872496542763753201720),(1271,130305953980587),(1273,1630361895557636173),(1274,198465338834984),(1275,86867525984283),(1277,103366643867802),(1280,8670987648019868377263),(1283,13651072556336153288754),(1287,121510733349021),(1288,8560329705974532849870),(1289,136903761952921),(1290,120960977617053),(1291,12617998506),(1292,8892389092256384262289),(1293,17531343052985563827470346),(1296,102816619479190),(1298,138554908508349),(1300,101167352160422),(1301,87971601760283),(1302,9298167934925336166493),(1303,130306826453197),(1306,1044962122311327951),(1308,120960977592525),(1309,118761685950623),(1310,8670987648569691291822),(1311,123155906789409),(1312,9298240006267967594703),(1313,986399382491603098),(1314,1666400588180938805),(1316,76473708738656327737770163),(1319,1288077325875019807),(1320,121510599155912),(1321,1058460275534569670),(1322,11437526291494759424041),(1323,66499000721098271890817174),(1325,127008023109787),(1328,8855364996965891448886),(1329,1121523315976560841),(1332,1504264404458922058),(1333,100616052662426),(1337,8855364983771751915550),(1338,118210050654367),(1341,14020088512499241410589),(1342,8597218666330316988586),(1344,986406529786921110),(1347,14020088505352482938909),(1348,1842004685268148230),(1350,1824007878944710662),(1352,102816485294234),(1353,1139531114798727325),(1355,1058449279075868826),(1356,1693422187489067096),(1357,1044962122311000233),(1361,7708187196958688130282974519984208),(1362,1040428282691272873),(1363,1085496717980590253),(1367,986407629500252314),(1370,1035927980456927274),(1371,1121523865061097589),(1372,114363102445643),(1374,1135011021960085660),(1375,1135011021960126620),(1376,1121496924475826326),(1380,1396148323836420134),(1381,103916131229846),(1382,1040455773166624934),(1383,8633859946850014077069),(1384,8523413693780991590574),(1385,203423811911730),(1386,13651113082135461191735),(1389,8523382168583801094294),(1391,1139531115805270173),(1393,12349530278),(1395,12617969311018801094687),(1396,123155906691105),(1397,1013412731167154326),(1400,12987016787981905813536),(1402,13577731441903123890273),(1403,20065632262),(1404,2140029502325308604422),(1405,986391134678106271),(1406,120407261962393),(1408,127008760971335),(1409,3039585),(1410,1841989291702673418),(1413,139100771688618),(1414,2072672),(1416,9298240006267967209642),(1422,990912328102273181),(1427,972895731106177048),(1430,13355929156955920621615),(1432,1121523315976298665),(1438,12322888965331752706065),(1441,3383355),(1442,100616052662429),(1444,3473467),(1451,120410617364555),(1455,8043618171438351753274),(1456,8486430115490425069607),(1457,4612194984015730008106),(1459,37781108826483329887191071),(1462,131951059410991),(1465,14497276083),(1467,9335110967618539217053),(1468,846779545021571226),(1469,9298240006267967332527),(1470,1013430876397371481),(1471,1837537373954220104),(1472,1085494518957334697),(1473,12550840477),(1475,1842038771873669164),(1476,123617277286611945135743031),(1478,139100771770525),(1479,203423812059234),(1481,3579078221850168524829),(1485,1751932692720738310),(1486,32989308706842),(1487,1751930493697449994),(1491,1000367381845491118793814278184),(1499,103916399558813),(1501,9298001285247925452954),(1507,94909975052706117683920943),(1508,119857237205085),(1513,13651032017342168522807),(1514,126455515504777),(1515,9298212975316300472413),(1516,1824007880823758854),(1521,1139531116342124698),(1528,9298240005716868702286),(1532,120411020517559),(1533,9150666051479267893455),(1541,3431468238265322127366),(1542,1040451924875927702),(1543,10671595673),(1544,12322934004627232448591),(1546,86867928424477),(1548,1035946124346056878),(1553,102815008759953),(1555,116010759012502),(1558,1139544860908814445),(1559,481917599077490714),(1560,16175120567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c4e281bb113d 0x81c0428510831b 0x1c44346871305f6 0x124417586a08377) (w 0x118420887d88453 0xfbc1c5833b0432 0x243cf81270982 0x1264388868d0cfa)) (q (w 0x8de04382128433 0x1e8c20c86650225 0x242d5879f0f56 0xd2a089c0070002) (w 0x1e943c7823f02de 0x243cf810d15d2 0x400382770ef6 0x44e089870f0c8e))) (q (q (w 0x1eac3cf81bb0f41 0x1c004879d0f4a 0x8643d242758002 0x254000879d04ea) (w 0x256089810d000e 0xe2c22f89c3014d 0x1ea43d689830a2a 0x17a42f188c3075a)) (q (w 0x11b419d82ab0e6e 0x13a405c80a10792 0x1e943d5879f024e 0x23e43d080950226) (w 0x1a6c346894f0db2 0x400380090e22 0x97c14a8b62800f 0x6842c9845f0f4e)))) (q (q (q (w 0x1ea43d584e91482 0x1c2f485e30f5a 0x43c78113012a 0x169a04ac5df000f) (w 0x29e388867d088a 0x44e2158b050b4d 0x866269847d132d 0x102420683cd0619)) (q (w 0x1c6416f873484eb 0x1ec3cf89a7087a 0xf0c4874279810e 0xa5e3ff8274852b) (w 0xc2206ec0dd09cd 0x134c06986b10e32 0x20ec3d342df9152 0x243c17782d685cf))) (q (q (w 0x5b40b383c30472 0x1b9c11f858f0b16 0x88c38789770c8e 0x16419942d7810e) (w 0xb4c487886f0262 0x283c071830b0652 0x4c64ca8355024e 0x7c41b589af0f29)) (q (w 0x17dc35b875a85d3 0x161414f8a89035a 0x1b9c1118b9d0d22 0x5b44a386050e1e) (w 0x162c1ee83ca85d7 0x3143f242ef8b1e 0x10843aa43058f96 0xb945b0825a8613))))) (q (q (q (q (w 0xa262128288861b 0x7e004801f0f3d 0xaee11082bb0dbd 0xf2c1ec83db1025) (w 0x63c0ad8239068e 0xb8443f8ac9035a 0x1a0c17784e702de 0x20c54485f70d6e)) (q (w 0x191c06780d30446 0x239a11cc70f0dce 0x1ddc186825b147a 0xc340438238861b) (w 0x14b4069870f0c8e 0x34e11184e90eee 0x2b61e1846d0159 0x21c041866b0605))) (q (q (w 0x73c2fb81868473 0x20c170887f0022 0x4640098a68830f 0x22436a8bd28607) (w 0x75620881d4861b 0x2ca18cc8f50ded 0x1c4442c8813103a 0x14d42c88c2c8167)) (q (w 0x11b42288453068e 0x77218fc6c90b4a 0x2f6433041dd8b26 0x1dd2194c4af17a6) (w 0x1da438d877112de 0xcce20c89c48663 0x227a19cc41911dd 0x1fba1aeca730e52)))) (q (q (q (w 0x201420c8219138a 0x98a09cc139118a 0x1e7c27386b7170e 0xe42c582bf0786) (w 0x13b42c982ad0bde 0x1b9c4a3864b0446 0x3240bf40398e1e 0x2072064c9470c76)) (q (w 0xbca0bfc7bb118a 0x18cc3c042638a4e 0x152c2448a8686c7 0x1d1c40187d286cb) (w 0xf0c5ab853686d7 0xdc638786e70b1e 0xe064e088cd0e71 0x164c56484d70b61))) (q (q (w 0x107c13943858446 0xf0c06f829a871b 0x6060f581808537 0x1dda0e0c1c10eed) (w 0x7ac01841c5838a 0xb60f5802c8063 0x1dda0e4c1eb0391 0x7e43bb4025804a)) (q (w 0xce0f5803283f3 0x1dda0bdc17b0eed 0x7ac3fc420f841e 0xe460f5880e871f) (w 0x9121d0c8ad0eed 0x7ac0cd424583d6 0xeb60f58ad08337 0x1dda1d8caa50eed)))))) (q (q (q (q (q (w 0x1c143bb43b99346 0xf065008776877b 0x1dda1e2caa70eed 0x27243bb43cd96ee) (w 0xf6e4518776879f 0x71a1eecb810eed 0x7ac60c41c783d6 0xffe0f58a3c87e3)) (q (w 0x1dda200c1eb1255 0x7ac5ea44078eba 0x10a65988776883f 0x2b3a215c1eb0e29) (w 0x29f43bb442d83d6 0x10ee54b87768863 0x1dda0f3c1e70eed 0x157c3bb44458ece))) (q (q (w 0x8c60f58230889b 0x1dda0f1c1e30eed 0x21ec3bb44519536 0x11765bd877688b3) (w 0x1dda02ac0550eed 0x7ac08a40238046 0x118633a8776822b 0x1dda106c20d0eed)) (q (w 0x2a43bb40db81b6 0xae01587768153 0x22e20f4c1e90eed 0x8443bb446983d6) (w 0xfee1fd87768423 0x1dda16ac1eb05a9 0x7ec3bb434d869a 0x34e0f580d283f7)))) (q (q (q (w 0x1e7a0f5c2830eed 0xdc0f842838012 0x11e6260828288df 0x11f61ff89411019) (w 0x3d607d80f50d5d 0x196c0d682bf053d 0x192c30286e704de 0x88c4a3870f120e)) (q (w 0x30bc07986de81f7 0x123620d87f281e7 0x1c82247c0070ec5 0x15dc1d28491804e) (w 0x125e28585410a92 0x125c0d582e11221 0x1e8c3d48b430db2 0x13a4247878f0f4a))) (q (q (w 0x304414144978f56 0x1e74388818d0cfa 0x1e943d187a911aa 0x1eac24b85c10a5a) (w 0x19f423c418d8bc2 0x10742fe44798e22 0x125e0128720883b 0x180448889050921)) (q (w 0x1e943d187a91692 0xe12253c48f0f1e 0x1b9c5bf85771712 0x227c30086f10c96) (w 0x253c4a3870f0512 0x23543d6850b1692 0x1e3c3d287a30f52 0x1eb2253c4a7031a))))) (q (q (q (q (w 0x1e943d187a9003e 0x7e3d584a7031a 0x18e2253c3ff0f41 0x1d3c3d086350116) (w 0x14b435d81dd070a 0x1e8c3d2801f0ae6 0x251c325894f0de2 0x6343d6870f0dce)) (q (w 0x7e247824d0f1e 0x11e424bc397092d 0x11e63d289110f3a 0x4f214ec29d05c1) (w 0x1884551861b073a 0xb042e285c70dfa 0x22414e82a1057e 0x954289859d0b3e))) (q (q (w 0x1064065881104b2 0x253c37f86a702de 0xa0c4a3864b0572 0x13a415684a68197) (w 0x171c48e429d8f1e 0x11bc4e989e7090a 0xb04310861b027a 0x1a9c1418419057e)) (q (w 0x251c31d894f0de2 0x23ac0d6829e8543 0x1aac3df8089049e 0x9bc150829d0f3a) (w 0x181415c80cb04e2 0x11e40b789470c96 0x1c3c787a50f5a 0xa0c20c818d091e)))) (q (q (q (w 0x22641eb401f803e 0x1eac00f87a28197 0xe120c6c5e3003f 0x251c325894f0de2) (w 0x1eb43c7870f0dce 0x226432887a0849f 0x93c31a86fb0dc6 0x7c3c787a50f5a)) (q (w 0x1eac0c6824d091e 0x1d8a0c6c5df003f 0x30443ce424f949e 0x19f43d287a30f52) (w 0x142455b429d8e22 0xbd41e184f9068e 0x96c03b840d0812 0x1c3c35e89470c96))) (q (q (w 0x290447c80ae8543 0x13a40c681fb0356 0x251c3258ac902ca 0x23543a6880083f7) (w 0x163c27881fb0f3a 0x10f420483c3068e 0x1e7c03b807b0e6e 0x88c4b98ac91202)) (q (w 0x251c325894f0db2 0x1e9400f870f0dce 0x7ee0c687ad0f52 0x1ec150843d0e6d) (w 0x93c3cf85a704a2 0x7c4a388270446 0x7ec13687630f4a 0x7ee3c787a30ec6))))))) (q (q (q (q (q (q (w 0x1b43cf424f9222 0x18cc20887a11822 0x1eb43ce88d5138a 0x19f43d287a30f52) (w 0x7ec0c6824f0e22 0x1d8c069898483f7 0x7ec3c787a3049a 0x1e844b7849081a7)) (q (w 0xab63d487ad049f 0x1a9c274818d07fe 0xa843cf42b9929e 0x2b242088c1104da) (w 0x1ea43ce816f138a 0x251c32582230f4a 0x34c15c87110cfa 0x7c0fd87a30f1e))) (q (q (w 0x1e844fb84ae81a7 0x271a0fdc7ad0506 0x21c19d80ab137a 0x1e8c3d487630fea) (w 0x1e7417d87110cfa 0x1e3c14181fb1482 0x34c274818d0f4a 0x1c4433e8c108543)) (q (w 0x1e8c3d489110f3a 0x34c14182a10f4a 0x1e8451584ae8573 0x96c03b84e907fe) (w 0x1e3c11187a502de 0x1eb414e89470c96 0x34c1418127031a 0x7c2f382a10572)))) (q (q (q (w 0x6361ae876a81a7 0xd5448780ad08cd 0x235431987a0815b 0x30443d4429d8f5a) (w 0x1c4433e82830f46 0x2bf4012813a8543 0x23e406242b9824e 0x34433742c18f42)) (q (w 0xe760d98790870b 0x21c3d1819d0f41 0x179400f419d8ec6 0xc4c3b1401f81a6) (w 0x105c0c5806281a7 0x8fc4b9806b0992 0x1e8c3b180870cca 0x1bfc376809f0506))) (q (q (w 0x88c4a3864b129e 0x1016202876280d7 0x6fa237c9110ec5 0x1eac3d187a10832) (w 0x11ba23cc4ed037f 0x1d8a248c01f0222 0x1cda253c01f0222 0x109c3a784ab981e)) (q (w 0x1e743d089c51726 0x1eac3d187a911aa 0x1e3c25384a9095b 0x1e72259c01f0922) (w 0x1eac3d187a90666 0x1244260c79f0667 0x178c06d44918966 0x12ce248801f094e))))) (q (q (q (q (w 0xdf43d083450619 0x49439080e90732 0xd160a48077004a 0x84c1cc84150415) (w 0x9457e87210f42 0x524488879d068a 0x25e433e86e70e6e 0x13b429687110e1e)) (q (w 0x1ea43d582230f3e 0x7c253878f0293 0x245a105c4b30922 0x303c3a741318262) (w 0x25e44e9873701ea 0x1eac3d1891111aa 0x129c3c782230506 0x52400f42138416))) (q (q (w 0x84c253820b0012 0x303c09041498f1e 0x16cc37c864b1202 0x1eb43cf85930832) (w 0x82e12685e101b6 0x9341058c0f0c69 0xce43cf420b8f56 0x1d3c2f080db0f5a)) (q (w 0x7c3d587a30416 0x82e253878f0292 0x93460781210ba9 0x941eb42138506) (w 0x1e3c11182130673 0x522105c4a70416 0x620a4c20b0bd2 0x76421387370126)))) (q (q (q (w 0x1ea43d1800f10c6 0x271403c81be8417 0x1e8c3d584190666 0x11f400c42138f52) (w 0x1ea438786e70936 0x2cc46a432b8656 0x1d3c3d08bc91726 0x1dc0b2832a8167)) (q (w 0x192c11189771592 0x1d3c35d87ad128e 0x2d0c353820b0166 0x1512195c01f0f46) (w 0x159424f835309aa 0xcac31a8093052e 0x1d3c35d87ad0166 0x1a9c109879f0416))) (q (q (w 0x9343d587a31686 0x4440a4876309da 0x1e82049c78f003e 0x1eb401c85ef0536) (w 0x88c3b1852d0bc6 0x1c3c37387ab0126 0x2ce00f81110f1e 0xa3c23689b10f41)) (q (w 0x1eb4328895d0bde 0x1b9c059874f0bc6 0x1e3c11187ab0e1e 0x29a43ce40938126) (w 0x2ce56f833b06aa 0x1e84197839d0619 0x273a147c2830012 0x1d3c1eb80f5004e)))))) (q (q (q (q (q (w 0xa6e14187a30832 0xc363d6859301f5 0x1064147829b0166 0x1ea4141852d0f46) (w 0x1c44346867d0446 0x17da059c70f0dce 0x96c35a81b302da 0xfdc273828d066e)) (q (w 0x17bc07d858b0f42 0x178c3d685930072 0x1bfc32586e70166 0x88c5a189470e1e) (w 0x13b4296878f0f56 0x7c08881490ec6 0x2c9a01cc0930506 0x3ec47983c30822))) (q (q (w 0x17843d685930bde 0x88c00f84ed0a5a 0x1b9c3c78b430de2 0x178418640938e1e) (w 0x14b4049879f0832 0x1e3c01c814909da 0x7c08887630f56 0x17a401c40938f46)) (q (w 0x5b412d40398126 0x177c01c40938112 0x1a9c57887a28167 0x23840ed83f3129e) (w 0x23c02987a90132 0x10bc17982750b42 0x14e52080090a46 0xdec17a84391035)))) (q (q (q (w 0x304151802505ba 0x88c057879d053e 0x6ac52080d30f1e 0x2cc00f85e51622) (w 0x19f44a386050f3e 0xbca047c0390e22 0x2c3d182b70496 0x1c450980bf053e)) (q (w 0x28fc3ce8223050e 0xae43c78ae90dda 0x251c302808f024e 0x14fc19d81ab1482) (w 0x71c214816300a6 0x2cc2f28b110ae2 0x12ec126801f0072 0x163c06088d880a7))) (q (q (w 0x1c3c3738223015e 0x14f4047c78f00e3 0x23a057c4e30356 0x23e1aa85450356) (w 0x138c0d5853d00e1 0xcec4c587a280e3 0x1e3c3ce80710a8a 0x138c04787110cfa)) (q (w 0x1794059857100a6 0x2bc2a240718072 0x23e038835300a6 0x1b9c2c782230f1d) (w 0x23c51783c30e1e 0x14e038805309c6 0x1eb2038c91101a5 0xa743d1408f833a))))) (q (q (q (q (w 0x1e8c16087ac815f 0x2cc038879f0ec6 0x10f41c582de80e3 0x269c43387a30822) (w 0x34e01c801f049a 0x1c6488805300e1 0xd2c038891115d1 0x3ee05980ae80e3)) (q (w 0x1d8c3d184730171 0x44605981fa8173 0xf240d289c10955 0x1e8c3d687a1095e) (w 0xa0c0a4c7110d1a 0x1c407d878f0222 0x169a038c0530166 0x7c126876304f2))) (q (q (w 0x5b601c8947104e 0x5b44a786a70559 0x1e820b6c0b30f46 0x1b9c04987ad0652) (w 0xa0c4a3870f0c96 0x5b40cec78f0446 0x2cc00f84ed0a5a 0x1c40ce80fb02db)) (q (w 0x2cc00f84ed0a5a 0x14e01c85e500a6 0x2b425c80e30e9d 0x1e8c3d6846f0446) (w 0xaf43cf80b30f1e 0xe400f83550ad2 0x1d8a038c0530382 0xaf406d835101a6)))) (q (q (q (w 0x1c40598039003e 0x244404740ad8f1e 0x2cc3c780ad0f3e 0x2c0c269407180e2) (w 0x20b4208838b08fa 0x23e1aa89a710ce 0x1d8c2c780e90529 0x138c38782d70dce)) (q (w 0x1e7c056c22307fe 0x1e8c3c78223011e 0x179400f807102da 0xc741bf40718072) (w 0xc0c0bb408f8cce 0x1c4433e8947104e 0x163c20b80dc81a7 0x119403683c30f3e))) (q (q (w 0x23c069876301be 0x19f4373846d090a 0x227c3a7841107be 0x10fc4e287110e1e) (w 0x1eb43d4879d11aa 0x88c276852d0f46 0x1c4059801f0f1e 0xe42f2807101f6)) (q (w 0x23e0988a3e80e3 0xa0c3c780ad1222 0x2dfa056c01f00e2 0x62c0ba80630c5a) (w 0x8fc4b982fd05ee 0x1bb43b1806b013e 0x1eb43d182830572 0x192c4a786ff0446)))))))) (q (q (q (q (q (q (q (w 0xa6417540dd928e 0x2d9c11f89730a06 0x192c1118763010e 0x64c13040fb928e) (w 0x25da031c063031e 0x105c20d806307f2 0x1c4433e86ff0e12 0x18e4a786a713ce)) (q (w 0x11b4232805903c9 0x5842d480df00c6 0x1e743d1812700a6 0x2cc3d680fb0446) (w 0x1c414180ad0f1e 0x14e00f84ed0072 0x273c2fc85550cfd 0xa8c16285850ba2))) (q (q (w 0x279c06e809300a6 0x1a9c37f864b0c0a 0x2354111894f128e 0x1e8c3d687a90f3a) (w 0xe42d484ed0f1e 0x7c03882830166 0x7e01c85e5015a 0x2cc3c781490221)) (q (w 0x179c00f80710506 0xc4c3b0401f8072 0x10f413e40398f3e 0x11bc03d85a680a7) (w 0x18e24780530e6e 0x177c24740398072 0x166c0c585f480e3 0xf9c11f89731736)))) (q (q (q (w 0x1e9c22f86870362 0x209c12687ad08de 0x1b242d289470c96 0x169c3b640ad8446) (w 0x2b4044825b02e6 0x1e7c01c822300e2 0x7c4a3864b00c6 0x34c10a8af08073)) (q (w 0x1e743b187a70a96 0x1e943d187ad0f52 0x1c44a786d90d4e 0x1e3a01cc01f0072) (w 0xe601c8063880a 0x8fc4b9818b1115 0x88c14189470c96 0x164c0d8859b0ec6))) (q (q (w 0x13942c586c90b4a 0x2b6111870f0dce 0x27c05680710f59 0x1e9c3d2878f0dda) (w 0x20d201cc01f0072 0x227c2c7846d0786 0x1b9c3d188d508be 0x75c3ef409f8e1e)) (q (w 0x1f5c3f387e90f6e 0x2b64a786d90d4e 0x1e3c1118911013d 0x12b204fc01f0072) (w 0xe4488809f0bbe 0x244401c40b38f1e 0x27e059809f015e 0x1f72059c1271215))))) (q (q (q (q (w 0x88c004870f0dce 0x27c3c789110166 0x178c01cc01f0072 0x34e49287e0813f) (w 0x27c3d689430d0d 0x1e3c01c801f049a 0x1e8414087a68073 0x1e943d687a90f3a)) (q (w 0x7b42ba8b2c813f 0x1ea43d3845f0d16 0x18ec3c7824d0f4a 0x169438786bd128e) (w 0xe601c801f0d92 0x3765fd81bf0f3d 0x18243cf841100d9 0x11bc3ce8333095a))) (q (q (w 0x253c35387a90f46 0xe400085e30ec6 0xd2c431406d8f1e 0x1b206fc9a70822) (w 0x11bc059406d8bbe 0x1d3c07a86a90f42 0x1d8c4bc8737181e 0x88c00f80010f56)) (q (w 0x1b42ef82830f1e 0x32c09d406d8072 0x32e01280b3824e 0xc0c0bb832516fd) (w 0x1e74400860915e2 0x1b6435387a301be 0x19f44a38827129e 0x1e7c2f387a90e22)))) (q (q (q (w 0x1d8c2a58007149e 0xe43d687a90f4e 0x7c4a3882700da 0x303c468873681bf) (w 0xd94237874f11aa 0x36c3d387a30f3e 0xe408687ad0f52 0x253c37f86a700da)) (q (w 0x3d63c780df003e 0x6844bc84ab0545 0x179c036801f0f56 0xe406d879f01f7) (w 0x1e3c11180df00da 0x2c0403540df81ea 0x1c11f85a902ca 0x192c14184eb0ec6))) (q (q (w 0xe43d6801f128e 0x1ae06f878f00da 0x179c01c80010ec5 0x88c07d400180d6) (w 0x406582830f1e 0x20cc003400181be 0x1e3c3d38763064e 0x218a035c01f0002)) (q (w 0x1a9c0ec806d804e 0x1e8c3d580df929e 0x1e7c105874e81eb 0x1eac07a83330192) (w 0x1ac4a786a70072 0x43c7801f0f4e 0x247a01cc5e30bbe 0x3263d48721074a)))))) (q (q (q (q (q (w 0x12430482030085 0x1e7c013879d06de 0x1a9c3d180c9001e 0x2f1c035894f0db2) (w 0xafc15d89470c0a 0xe43d682230dbe 0x7c3c787a70f52 0x118c3d040438002)) (q (w 0x17bc23684530786 0x3d619d80c113ba 0x152c29a8043125e 0x1e9c3d681b50d1e) (w 0x1b9c4a786ff0f52 0x436485a50e1e 0xe43c78223003e 0x10e03481048073))) (q (q (w 0xc6c44a40fb8946 0x274c26685ed0b2a 0x35418f8ad5106e 0x25e439b80fb0f42) (w 0x1a344a786a70832 0x88c38786e70e22 0x1d3c35c8b0d0182 0x1b7c0798093056e)) (q (w 0x1e9c11181b50d1e 0x251c325878f0f52 0xa0c093801f0002 0x187c09e40d58072) (w 0x64428d815b0f2e 0x2bd436d833f13ce 0x152c141879d11aa 0x9c06480350f52)))) (q (q (q (w 0x253c36c86a70192 0x124c08687110d1a 0xafc29a80f50f56 0x1b7c07982bb0a96) (w 0x1eb411181b50d1e 0x1e3c3d487a700d6 0x1c3c373894f0dfe 0x7c00086c90b4a)) (q (w 0x1e8a000c0d50072 0x178400040398ff6 0x3564fa851c80d7 0x3ce3d583ed04bd) (w 0x7c035878f0446 0x251c413814e81eb 0x42f280f4820b 0x4362f4800081eb))) (q (q (w 0x1b4448884970f39 0x36c3cf85e90f46 0x400380f50ec6 0xc8c4ea40db80d6) (w 0x1e740ec86ef0b5e 0x21842fd86c705a2 0x15cc111859314aa 0x1a9c07a84ed0002)) (q (w 0x192c4a786ff0de2 0x251c30281b5043a 0x3d603587ad0f1e 0x1eac07a810d0f45) (w 0x36e06d801f0f4e 0x17a400380cb0ec5 0x274a07ac0db0002 0xb9c09e85c9006e))))) (q (q (q (q (w 0x56c009861f0a6a 0x2954049886111d6 0x164c35d82730dbe 0x1bfc003868f0446) (w 0x1694325863b129e 0x1e9c0da821d0d92 0x7c4a3860501ea 0x106403587ad0f1e)) (q (w 0x36c14187ab0f46 0x600085e5021a 0x1dea009c911091d 0x121c3cf401f8002) (w 0x1eb43d088f9018a 0x29043b180378f1e 0x1e8c00985df09d2 0x177c009406b9222))) (q (q (w 0xde01b87a28027 0xf4c5fc81d514ad 0x1e8c03b80c10f42 0x209c2d387790232) (w 0x24e00f878f128e 0x1e9c3d6845f12a1 0x181a07ac7a901b7 0x36c3908349090a)) (q (w 0x1a9c4bf86730f5a 0x1de436485a5129e 0x251c4138119019e 0x1e7c1a587a30f52) (w 0x4c3c783790126 0x4e488876300d6 0x4e009804b003d 0x32c035c34b15d1)))) (q (q (q (w 0x244424785e70026 0x4c2f2848e8027 0xf1c2c640139222 0x17e42cb82210cce) (w 0xe8c0d981ad02d2 0xe3c0b881ef073e 0x9c08a8b6d0e42 0x1ea43d287ab0f42)) (q (w 0x1b6427483ff0f1e 0x1b9c4a3863b129e 0x24e24780130e1e 0x9c5b6887703dd) (w 0x251c31d848f0126 0x24e00f8c310026 0x1e8a036c85900d9 0x1eac247809301be))) (q (q (w 0x1fc4b887a0819f 0x24c0ec85e10f5a 0x1fe3d587a3019e 0x59431d80270ced) (w 0x1f1c0098829128e 0x33e049848f09d6 0x18ec191860d1075 0x1bc437f88610b5e)) (q (w 0x164c15d89470dde 0x1e3c3d387ad129e 0x15cc0ec84ed0026 0x7c03f80cf0bc2) (w 0x1fe3d187ab0126 0xf2434b83170e9d 0x37e24787a10f5a 0xe9c0fa879f0f1e))))))) (q (q (q (q (q (q (w 0x7c049807f0bc6 0x1fc2f4801f019e 0x9c211407f8f56 0x1dec262848e8127) (w 0x1c02067c00100fe 0x37c151879b16be 0x49c5a280cf0506 0x1dec24780930bc6)) (q (w 0x1d206fc00100fe 0x1f443f880cd13ca 0x49c5a280df0f32 0x24c06785e30506) (w 0x123c03f80010ef6 0x1d8c2ef803680ff 0x4c27483ff00fe 0x33e2ef807e819b))) (q (q (w 0x245c24d82d30059 0x130c33f40df86aa 0xc2c183874f0ec6 0xe2c1cd860310de) (w 0x1e8c409889f0e22 0x1ea4236882d0f3e 0x18c0668355122e 0x1fa066c07f0bce)) (q (w 0x294c179410d8bce 0x11040058315104a 0x49c04686ad00d2 0xa145748a3f0012) (w 0x1fc00f808f0dda 0x33c05c87ac8017 0x2c047c7a10506 0x2e03f85e7019a)))) (q (q (q (w 0x263c10d80770489 0x1eb43298029054a 0x21dc22f84ef0d92 0x1e3c3d287630f4e) (w 0x7c3d480130016 0xff4560872a8053 0xbd41e1805f00ca 0x283c071803d08c6)) (q (w 0xd9429a874f0676 0x1e7c2ef87ad0a96 0x13ac0318a630136 0x1ea43c78029003e) (w 0x16943d188770f4e 0x1c4434686c91122 0x4c00589470c76 0xa603f85e700fe))) (q (q (w 0x1e9c0da84ef0f51 0x1eb4009800b0f1e 0x1ab401f8102807b 0x283c046806901c6) (w 0x1bb41428ae9024e 0xfc0478028807f 0x33c01e87a514c6 0x7c023807f09d6)) (q (w 0x1fc2f380290016 0x2e03f85e50ec6 0xd9406488510e9d 0x1e3c3d487a70f5a) (w 0x272a014c00b0026 0xf64d38c0d0822 0x9c61381650229 0x2c1aa80e908d6))))) (q (q (q (q (w 0x177c3d6824f0026 0x18ec38888590016 0x25c3d4807f128e 0x4e005801f0f46) (w 0x253c36c86ff0051 0x4c00f80cf0f46 0x4e086807f0bca 0x43bd85e70125)) (q (w 0x2e03f800b0026 0x19f4121841108b5 0x1e9401b87110dde 0x1d8c3ce87a311aa) (w 0x1c400580410f52 0x10442954013803e 0x271448a80a700ee 0x2c3ce87630ea6))) (q (q (w 0x1ea43d188d50053 0x2dfa009c00b0026 0x152c37082430226 0xf7c18180950f5a) (w 0x180c33e85a513e6 0x1bbc36c86c9113e 0x1e9422f8b430e22 0x1e9c3ce87a90096)) (q (w 0x1c2d4800b11aa 0x1e8c46a80290ec6 0x4c3c7801f0f52 0x2744d440078016) (w 0xa61b1878c8027 0x1c04e800b0031 0x18e41624037803e 0x1cdc04885df015e)))) (q (q (q (w 0x2714199889f0836 0x7c005879d11aa 0x1ea401b879f000e 0x188c39040078f46) (w 0x1e7c005879d0f4a 0x1e940cb87aa806f 0x123c00f809d0016 0xda01fc5dd0d7e)) (q (w 0x123c01f8037804a 0xfe00385e70f52 0x123c020c5e7000d 0x1c60a588b280c7) (w 0x142c03888230e41 0x1ea43ce87a50f56 0x7c031807f8016 0x1c2f38007007e))) (q (q (w 0x1e3c4dd893c811f 0x224439088510e9e 0x1b24411869b0ca6 0x1eac3d0850b0e22) (w 0x2c3d4879d0f4a 0x7c01f80070123 0xfe020808f00c6 0x24f2031c01f0096)) (q (w 0x1c43a787a114f6 0x1c63d5878f10a2 0x2db4047c2e90e41 0x123c00f800700e2) (w 0x1c4433e879d007e 0x22442ee886b0c02 0x1ea400580630d92 0x2d141eb40078082)))))) (q (q (q (q (q (w 0x4180877a807f 0x1c00480368083 0x1fc0484037891e 0x123c02080010ef6) (w 0x2f2403a4037806e 0x11a445987a30f42 0x1dec09388850182 0x1c141800b0002)) (q (w 0x123c428802501ee 0x10600080070ef6 0x104364889100e1 0x106000877b091e) (w 0x19ec005808f0f39 0x2db42ee860110d6 0x43bd80370096 0x22fa01bc7a90082))) (q (q (w 0x58c22084470382 0x49c0468069109e 0x7ac2748285147e 0x1bb4000877b006e) (w 0x5945714041800e 0xa1402087a71032 0x1e943ce82fb0dda 0x1dec01b800b0506)) (q (w 0x1ab2020c001000e 0x28fc571808d083e 0x43bd86ed050a 0x179c0208037000e) (w 0x179c5744041806e 0x102031c007006e 0x1dec3768063069a 0x10601b8001000e)))) (q (q (q (w 0x179c020800b0065 0xa144414041806e 0x18c42880f680c7 0x1dec093803f024e) (w 0xdc02085e70002 0xde2f48007800e 0xfe24785e5000d 0x1063d182c51161)) (q (w 0x7c01f85e110a2 0x17840204063800e 0x10440094041800e 0x1b44377867b0f3e) (w 0x1e7439083970bba 0x18c01f801f0016 0x4e00385e90f46 0xfc0008b450ef5))) (q (q (w 0xce401f401f824e 0x4c00385e9003e 0x1dec00584688027 0x104009803f0002) (w 0x2cf43a04001806e 0x1d02005c7390e2e 0x4e39c873d040e 0x600385e50001)) (q (w 0x1eac3d1836d0f59 0x7e1498000800f 0x7142a383550f39 0x175c36540378002) (w 0x11141f7879f142e 0x71427485470676 0x13a401b845d0002 0x42a01bc7a50002))))) (q (q (q (q (w 0xfe000835509d2 0xe2c36883090ddd 0xcec17a82570712 0x21742be82890a16) (w 0x1ea43d187a508be 0x253c36c87a70f56 0xde42ee86cf0d7e 0x9042b585d88083)) (q (w 0x20bc2518be310d2 0x18e00080e5059e 0x1c60d580370081 0x12dc57880c30905) (w 0x1d8c3d1879d0e9e 0x1a9c3d5877b0f52 0x1fe4a38827129e 0x217403f833b06e9))) (q (q (w 0x23e00085c1015a 0x128c5f189ef1491 0x3941678375105e 0x1c404740918002) (w 0x242038c1ab006e 0xdc0388a3f00c6 0x46401d872080c7 0x5940fb834b03fa)) (q (w 0x1d8c3d187a50cf2 0x1eac3a787a70f52 0x28fc2ee86bf0e22 0x1fa01dc947104e) (w 0x2a4c01d8071947e 0x17ac000803700c6 0x1fe21f874e80c7 0x415a806511bd)))) (q (q (q (w 0x2462ef8062811f 0x1e9c3d284ef0f59 0xdc04880938f52 0x8ac00040918356) (w 0x26e1638000812b 0x204ec1c30001 0x3b400040ad838a 0x30e07280008173)) (q (w 0x2066c0eb0001 0x39c00040cf8552 0x386070800081c7 0x2072c2b10001) (w 0xabc00040e78566 0x3ae167800081d3 0x6f2076c2b50001 0x7c1124103803e))) (q (q (w 0x43600f81b88217 0x2052c0a50001 0xb340004111845a 0x45616580008227) (w 0x209ec89b0001 0x21b4000414991ae 0x5864a68000829f 0x20b4c3910001)) (q (w 0x2434000416d8742 0x5d650b800082e7 0x20bbc01f15f1 0x2de4000418b9442) (w 0x65e45e80008327 0x20cec3c10001 0x1bd400041a594ea 0x6c600f8a1a835b))))))))) (q (q (q (q (q (q (q (q (w 0x20d9c6a50001 0xb2400041b5879a 0x6f61e780008373 0x20e0c3db0001) (w 0x7c06c41c39706 0x71650c800081b3 0x206bc01f01ad 0xfc400041c7976e)) (q (w 0x75e200800083ab 0x20ecc4070001 0x27ec00041db9846 0x7b65dd800083cb) (w 0x20f7c42b0001 0x10ec00041f5963a 0x7f647d800083f7 0x20f3c1e70001))) (q (q (w 0x11140004207902e 0x85622680008417 0x210ec2310001 0x20bc00042218d96) (w 0x89641880008447 0x2115cb0b0001 0x1cc4000422d845e 0x8c600f863e845f)) (q (w 0x211fc45d0001 0x72c000405580aa 0x90654880008397 0x2121c8ab0001) (w 0x7c29c424b95f6 0x8361068000849b 0x2054c0a90001 0x994000402b8056)))) (q (q (q (w 0x95e5758000849f 0x20f4c1e90001 0x68c000425f9212 0x9861fd80008347) (w 0x74a132cb8d0001 0x215400041d3803e 0x646e800084e7 0x2a0200fc01f030d)) (q (w 0x4642d380c100ee 0x1dea0c3c947104e 0x209c0c3879f149e 0x26120c3c763128e) (w 0x9e604782758182 0x30c13c83690ed5 0x2442ef8187011e 0x72a048c03700c6))) (q (q (w 0x1e943d680c309ca 0x2443d487a7147e 0x1bfc36780630bbe 0xde01b894f0bba) (w 0x1d8a020c1ab0081 0x3044a388270232 0x246180803680c7 0x58c13f81f91451)) (q (w 0x2440c3c1eb014a 0x2e40764091806e 0xdc048822e83d7 0x2461428148806f) (w 0x283c1d785270421 0x5261e9822110e2 0x28e410883d104c5 0x2274236838b02e6))))) (q (q (q (q (w 0x5243cf87ab103a 0x2b4106809b02c6 0x1eaa0a4c94f0d4e 0x8be4098737084e) (w 0x98e1e98a2d118e 0x98c3cf80070e9d 0x1a9c0a481ed048e 0xdc07485e1129e)) (q (w 0x1f8c42d87ba800f 0x22bc44684190ee6 0x2b42ff41498f3e 0x1e3428b858884c7) (w 0x98c0a442798c16 0x237c1e187110d1a 0x1e05687a3000e 0x1a13ec3e70ec5))) (q (q (w 0x86c079400780c6 0xdc00380ad0bc2 0x3fc07e8050800f 0x127402a405185b2) (w 0x7dc0cc80510776 0x1941dc816302e6 0x1460fd8241005e 0x13a410a81eb0172)) (q (w 0xfc0038037041a 0x209c13e877a81ff 0x10c41c1821082e7 0xee40b1846b10e2) (w 0x23c12080ed00ca 0xdc00380b9041a 0x1440fe400781fe 0xfc51f80c3036a)))) (q (q (q (w 0xfe01b820d015a 0xd2c2c98b8f11bd 0x1c3c2f086e70f5a 0x28fc06187ab09ca) (w 0xfc3d387a515d2 0xda003c037000e 0x9da003c0070bca 0x1e00380370bca)) (q (w 0x13a40fd85d30415 0xfe0358041006f 0xfc07280eb0075 0x18943d34037806e) (w 0x6742ee86cf0356 0xee00384e9006e 0xec07280eb00e1 0x39201bc5eb006e))) (q (q (w 0x26943a7403b856e 0x251c41387a10ec6 0x2f24578403f81d6 0xa6530802880a3) (w 0x1c60d580ad0f89 0xc62020c0ad0081 0x3fe4a388270232 0x10460a80e10e9d)) (q (w 0xfc0ba4041806e 0x6d6274823f007f 0xfc3d380ff0f51 0xdc0608007036a) (w 0x21c366403f8082 0x1dec14187a10ec6 0xfc3d582830832 0xb0c3dc403f800e)))))) (q (q (q (q (q (w 0xda020c7e10f9e 0xd843e7403780c6 0x13a41e4819d0f62 0x1afc388868d0292) (w 0xdc00482830bba 0xde3d18007007e 0xfe2d380870ef5 0x19f44a786a70035)) (q (w 0x177c01b40ff8e22 0xe944b480d88293 0x4642d387250106 0x13bc4a880150696) (w 0x1f2c3e687d309ca 0x251c41387810f9e 0x13a411f85dd0d9e 0x10cc0e88176802b))) (q (q (w 0xf0c49c896709de 0x11cc1cd84110812 0x20c3d6863312e2 0x3441bc85a700ee) (w 0x2dcc07440d9802a 0x11cc2e88411056e 0x1f7c3f2854b12e2 0x1c720dac94f0dfe)) (q (w 0x3643c6896f0696 0x8fc4a786a7036a 0x266a06cc01509d2 0x169c5cf82390d82) (w 0x1fbc31989710642 0x3643f0878901a6 0x1afc1bc85a901a2 0x54274823f0bba)))) (q (q (q (w 0x36406287ac81b3 0xd0432140d9802a 0x105c20982350216 0x21e450389510b12) (w 0x1e243c3860b0f1a 0x1e7c13d83c90626 0x1774367801501b2 0x13a411f870f0dce)) (q (w 0x1a9c1a58330802b 0x9d400a40d9929e 0x52401b800701b2 0x5e00b81d2802b) (w 0x1fac3de84e50606 0x8fc3f787d30fca 0x19f44a3882709d2 0xde2ee86cf0e22))) (q (q (w 0x73c44a862f0219 0x152c36d84810dc2 0x124578830309de 0x1ec43e787cb0f9a) (w 0x1b643538947104e 0x126388867d129e 0x1f9a06ccbf10cad 0x10606c83950082)) (q (w 0x16640d8850f0ea9 0x1c0c27281d10476 0x1ed45f887b70c1e 0x13a411f80ff0736) (w 0x177435f894f0dfe 0x42e06884730c66 0x34c3dc80170fcd 0xfd406280d10216))))) (q (q (q (q (w 0x251c41384e9047e 0x1040c485dd0d9e 0x86402486330642 0x209c35386cf006e) (w 0x251c4a785dd0052 0x54274835d047e 0x1e7200ac0070292 0x1e94574834b0542)) (q (w 0x102a00ac7a3002a 0xcec22b83c3070e 0x209c349811b00ee 0x106438386ff0f3e) (w 0x11cc44085cb0822 0x15243d087ad0b26 0x178427485410a8e 0x1c00a80ad0f56))) (q (q (w 0x1e8c00a85e50ec6 0x13a40ce401780d6 0x5e00380170053 0x5201bc0eb1791) (w 0x154441f40418bc2 0x87c21284210aa6 0x1eb44e5865502d6 0x1e943d3845f01e6)) (q (w 0x6c2068c5dd0d7e 0x87c4b081050aa6 0x3cc3d680d102d6 0x1afc3d287a708be) (w 0x1d8c3d587a10bba 0x1dec00380170082 0x563d180150bca 0x74a00bc34b15d2)))) (q (q (q (w 0x1b3c3f287eb09ca 0x251c41388570bba 0x1c4404386b28083 0x1e943d0879d0ec6) (w 0x5c00a82830ef6 0x29a200ac277000e 0x2f5c57840178686 0x179411f40d18f6e)) (q (w 0x202c3d640d38bbe 0x177c1a5894f0d4e 0xadc06080e6820b 0x4143d0410d8356) (w 0x5403585e50f52 0x6f2082c7a3000e 0x1f0a089c1630226 0x19f43ef87b71822))) (q (q (w 0x1243e9411b8e22 0x314370810a8093 0xfd43de8bf101b2 0x102062c94f0db2) (w 0xe544da823d05fe 0x177436784e5018a 0x253c35380d10092 0x1ed407f83048083)) (q (w 0x1061ae80490082 0x86c307810d04b9 0x1ebc37588c501b2 0x19f434d86e7002e) (w 0x10408d80490dfe 0xd744a787110e1e 0x41400387a90bbe 0x5e00a84e901a6))))))) (q (q (q (q (q (q (w 0xd0c272862903a5 0x542f280168083 0xbec1a1897c802f 0x1e943d0879d0ec6) (w 0x102024c2830f4e 0x180c33e86cf10ae 0x1f5c3d987110bba 0x5c3b587d50f92)) (q (w 0x13a406981050092 0x152003c015000e 0x174c41a812501fa 0x82c0fd806500ba) (w 0x5606681e703fa 0xccc00bc911000d 0x1c054879f0bc2 0x106460783808083))) (q (q (w 0x943d58279096a 0xf0c43a86e70d4e 0x5c46f870f129e 0x54066879f0082) (w 0x1e8c00384e90152 0x49c488890a8083 0x1c27480150082 0x1064888028802b)) (q (w 0xcca024c47500e9 0x316054879f0bc2 0x3463f481dd0fd5 0x24e42c08c0f06d5) (w 0x9e40688343126e 0x4e42b987a10792 0x21d43cf80c502fe 0x1c3c373894f0d4e)))) (q (q (q (w 0x100a062c0a90082 0x1ecc17d8a070792 0x1f543e487d701a3 0x21d437380c50f06) (w 0x1043cf80170e1e 0x31600380a9002a 0x1e743d084190e25 0x3662f0832d0f4a)) (q (w 0x1dec246813d0e6d 0x36405481270f3e 0x10406289110f3e 0x31600380150152) (w 0x3143ea80d10f91 0x244438788750dce 0x5402087a70ef6 0x9dc00380a90f3e))) (q (q (w 0x175c2f28b10802b 0x1940f3820b08ca 0x2b40fe81fb09d2 0x10600380cd002a) (w 0xd62062c5df0029 0x104405d800d05da 0x3140f6863d02be 0x27040058639023e)) (q (w 0x19402c80250ef6 0x29446f82070786 0x3343cf8015011e 0x2a4388868d0cfa) (w 0x2ee00b8041000e 0xdc446f83c30805 0x33404786f30356 0x1ecc17d87d70f06))))) (q (q (q (q (w 0x1c4434687d50f3e 0x1c00b80410152 0x106c04040418176 0x16043fe889e8177) (w 0x494012800b0282 0x2ec388867d002a 0x2a43cf80411222 0x4a005c0c5000e)) (q (w 0x2ec00580770116 0x2a4388868d0f3e 0x38c00380411222 0xf8419e400b800e) (w 0x24dc33e80890642 0x1c4437980ab047a 0xa41e487130fae 0x1ecc17d87c90f06))) (q (q (w 0x10400580170faa 0x32c00380a90f3e 0x444125400b800e 0x179404f4013830e) (w 0x76400b85dd0d9e 0x2c00380150026 0x244409b4017818a 0x30405484e901a6)) (q (w 0x540058013002e 0xfc3b14007800e 0x178c2f4823e8017 0x1284074401389d2) (w 0x5e01d81a0802b 0x1d943b486dd0895 0x462014c76f0eea 0x4c003403b8182)))) (q (q (q (w 0x67c0cc81f68027 0x27e04383e88083 0x178c2f481ab0125 0x5d2049c0070026) (w 0x178c04985e90942 0x4aa009c013000e 0x179c00940938696 0x178c0d04007800e)) (q (w 0x2c3cf4013856e 0x1c05dcbfb0017 0x3360fe80c589d6 0x28fc3d582230bb5) (w 0x3a415b80cd0f4e 0x372066c1fd0f52 0x7f4276837909d6 0x33600380cd00d6))) (q (q (w 0x562f181fd0029 0x98c2b640cd819a 0x3343b182730982 0x7f415b81a103fa) (w 0x7f400940cd81d2 0xf943d04013819a 0x3363d3879d0f5a 0x17aa009c01301d1)) (q (w 0x4c00a8a3f04e6 0x13ac05d401381da 0x2c3200ac007015a 0x141c17a879d1192) (w 0x25446f816302f6 0x13ac052800700ca 0x2ee05687110cfa 0x1943d488df0199)))))) (q (q (q (q (q (w 0x6ac00a80bb019b 0x1aa00ac0ad0026 0x5400980bb0bc6 0x2ee05a812e80d7) (w 0x11440c181a70696 0x25402e816302f6 0x13ac052800700ae 0x1ac0668127015a)) (q (w 0x4c05681ab002a 0x55405a8142802b 0xef4020820f0bc6 0x1c07581130762) (w 0x17402b824103f6 0x1e82035c013002a 0x1d8c0438649018e 0x1d3c0fb81650ef6))) (q (q (w 0x3360b181c703c2 0x252431a88450169 0x10402a877b0ec6 0x131c066815d077a) (w 0x243c4ab879f0bd6 0x90403281fb0436 0x2a02ac05d00ae 0x7840fb84fd081e)) (q (w 0x90403281fb02c6 0x54035823f00ba 0xec205ac0070026 0xbc05a80cd841e) (w 0x4c003806b00aa 0x1ae0628055802a 0x2d6115824102c5 0x15602a8015002e)))) (q (q (q (w 0x1541d8820f005d 0x15600a800700d6 0x58c1a581150255 0x5402a80e50482) (w 0x6542218aae80d7 0x68c51f8129008a 0x58c032805700ba 0x90401782b70516)) (q (w 0x5c05a87ab03f6 0x5400980b500d6 0x17405d402f80aa 0xef4020820f00ae) (w 0x154093802f0762 0x4e00a8013000e 0xcd412f8a510441 0x10644724015934e))) (q (q (w 0xbe3d687a3058a 0xf740b181c30f56 0xadc05280ad09d6 0x1e0c24488e48083) (w 0x1e2c3c6874b111a 0x106020879e808b 0x13ac02081f91599 0x6e407485e9015a)) (q (w 0x13ac00383dd02c6 0x2540528013015a 0x4c00383dd02c6 0x10605684eb014a) (w 0x11401783130ee5 0xf740b1809b056e 0x1e7c05280ad09d6 0x237c2f083d30bd2))))) (q (q (q (q (w 0x2b40208013000e 0x1e3416d877c8083 0x10404d848a808b 0xf740b180e9056e) (w 0x4c05684eb0bc2 0x12f2020c0a5000e 0x1df43c0874b018e 0x1563af87870f1a)) (q (w 0x1e9c3d083570f39 0x2540b1406b8ec6 0x1c00984eb07ba 0x1060568041014a) (w 0x58a05dc3570f41 0x17a451f83dd0386 0x2b405284eb0082 0x1e7a020c013000e))) (q (q (w 0x13f42078a3f005e 0x68c01183c50bd2 0x19402e82b702c6 0x1eac0fe81fb0482) (w 0x1c00981e3016a 0x17a401740238082 0x58c00a81150f3e 0x39412087ab056e)) (q (w 0x13ac0f180b5011e 0x58c08a848a802b 0x2d40728241056e 0x1eb200ac01503c6) (w 0x54009406b80d6 0x560118041000e 0xd2c3ce808f0175 0x1e9c57487ad0ec6)))) (q (q (q (w 0x8c00a82830bd2 0x1c02081e3016a 0x11fc03a40138026 0x236a00ac7690eea) (w 0x2406081370186 0x1d2c02487828047 0x1e7c4c7808708c2 0x1260708a3e8083)) (q (w 0x18c00940758bd2 0x1e842c0825c80c7 0x2d40b9869c816b 0x4c0708092816b) (w 0x2e43d0409380c6 0x1eac27185150177 0x28fc2f1823f0f5a 0x18c141801301c2))) (q (q (w 0x1eb418880ba818b 0xa0c06080e10e9e 0x314388869b0046 0x1d403180130126) (w 0x1c025801300c6 0x2fc39d85a68027 0x340aa87630b6e 0x179c0fc834b0a02)) (q (w 0x3a412381ad0386 0x2942148163012a 0x13ac003801314c6 0x1c2c3b5400d815a) (w 0x253c36c8509007e 0x8c50885be8047 0x179c0dc82630f3e 0x2540748249035a)))))))) (q (q (q (q (q (w 0x4c275842902c6 0x2b400680a5000e 0x1044063805a8047 0x1c444f8815132e) (w 0xfe05681ab0052 0x10444f80c7132d 0x16040148071007e 0x70c3a7800d0046)) (q (w 0x2540dc81ab0bce 0x2b4275842902c6 0x3605280070026 0x58c2f381c3147d) (w 0x1c05684eb0852 0x360068013014a 0x10400a40238172 0x296c01f40158f3e))) (q (q (w 0x3843a78581002a 0x33c06085df0046 0x4c003800d0bce 0x4c00685e70092) (w 0x19456d800a801b 0x3400380ed00ba 0x65c0328956802b 0x2dc0b1811501ce)) (q (w 0x1a140584023861e 0x28942df841105c6 0xe1c0b6857105e2 0x70405b852505ea) (w 0x68c2f3834b038e 0x39201fc5df03f6 0x13ac22c8041838e 0x4c011879f007e)))) (q (q (q (w 0x8e00a800d000e 0x1a5201fc09f149d 0xfc3c083c9018e 0x1e7c0b28763007f) (w 0x2afc2c0895703ee 0x1d3c10d806500ba 0x177c0fe81fb0bce 0x5400680070026)) (q (w 0xc3c29040238046 0x2c2758007134e 0x2e00682410046 0x8e0d1826102c5) (w 0x4241b981e902ad 0x10bc21a80210202 0x4540098409087a 0x11603980448043))) (q (q (w 0x96c008808901ad 0x1143af80290c82 0x1c444a3869b0c96 0x843cf818502ca) (w 0x65c10d806500ae 0x11640b1811501ce 0x177c078802309d6 0x5400680070026)) (q (w 0xfc0c640218016 0x594439840f0f3e 0x1d3c55f858103ee 0x86c032805d0bce) (w 0x177c11f81fd03f6 0x2c00a800d0026 0x3fc3ac40238042 0x15bc08c8975119e))))) (q (q (q (q (w 0x1c4430182b70c1e 0x6342c0894f0dfe 0xa01fc0130bbe 0x102420884cf119e) (w 0xfc073819700ca 0x842ef8581031a 0x1c4442c800d0026 0xe00a800b0046)) (q (w 0xe00185e70025 0x5da01fc00d01d9 0x22401486410022 0xfc10d825b008a) (w 0x6140b28163039a 0xc34d864b0f3e 0x116402a8711128e 0x177c010802309d6))) (q (q (w 0x5400680070026 0xe00682410016 0x1e7c2ef85e70169 0x304003801314b6) (w 0x2e00180b901c2 0x177c2f382750319 0x4c001800b0172 0x68c06681628007)) (q (w 0x1742f380ef15d2 0x179c51f400b83fa 0x13ac22c8041002b 0x4c00680030016) (w 0x38400a400b800e 0x4c001800b002b 0xc00a800d0482 0x12c00985e50026)))) (q (q (q (w 0x2940154003800e 0x1b42005c003000e 0x244412b82dd0196 0x1e7c01281c7032e) (w 0x17aa006c15d0152 0x4e054824f0456 0x49426e88350329 0x7f415b806500ba)) (q (w 0x3411587ab02ea 0x2c00980a9049e 0x8ac00b80070006 0xc00580a9049e) (w 0x38c001400b800e 0x1eca005c00b001b 0x1c4444f867d06fa 0xcec01282dd145a))) (q (q (w 0x68c3ab85e700ca 0x24442ef817503fa 0x4e054824f014a 0x4c2f3808f015d) (w 0x34488800b0bbe 0xc054824f014a 0x53c09a400b800e 0x4940cb80cb022a)) (w 0x34012800b024e 0x2a4003824f014a 0xb8006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846764701413220492),(1,1294382),(3,1884206),(4,1761313),(5,1966126),(6,1269806),(7,118208171581585),(12,8855446079908441407601),(13,871610737132246594920365948955),(15,32040334496790677406572567),(22,10604380207),(23,76170591479694728047853600),(24,13825605679),(25,13825720367),(27,1139530565176533085),(28,113647291730119498471891031),(29,157240564908063),(30,76170849999871421224591392),(33,8117414157133615939737),(35,932345738648887327),(38,126456119107681),(39,62476251402708054973642869016728633416),(40,106393515609127175525621792),(41,136903896260761),(48,55497419014481076904617840642003001367),(51,65894464019793467095040148),(53,9298212975323011858519),(54,129666149599744486227509280),(55,58830448975883),(60,871580820129416288927610495008),(63,5755947163079718592544),(64,69521278336098899612852249),(71,1053962723153756314),(72,16711606425),(77,12685058205),(78,15772000427),(80,1558295504688332826),(82,11611234350),(83,4169401057656271274015),(84,14429708334),(85,47834259308566),(87,9298240000220116664352),(89,123155973799969),(92,1794203),(97,14698127515),(100,111230030490288337657274415),(106,36271907132028932963270696),(109,13356577745130109149258),(111,76473229100791863128080431),(112,1286299),(113,1302683),(114,12617859226),(115,103366039781530),(116,12617924762),(117,16980091037),(118,11946770586),(121,1135043461244567602),(122,13356577748428913426506),(123,123155772538913),(125,76472638611294281497002137),(129,1342130966025822218),(136,1499315),(138,12684992669),(139,27808651527870649867649046),(140,157232310509594),(142,85217990074399),(143,136901614207129),(144,100065759387671),(145,123709286916303),(148,86871888822305),(149,86871888756769),(150,1117024664419754081),(151,86871620321313),(152,581901642195339221187758891041),(153,8486511163792654278743),(157,123155504037921),(158,10738720921),(159,8523409193480704614602),(161,123157517418648),(163,126458199138378),(167,15100797081),(173,222104838832168),(176,8670992152169519923359),(180,15705202735),(181,13208413748962376736809),(186,1540266),(188,725166959570427995),(192,100066833784879),(194,1040455773099507878),(197,12282282134),(201,103364831731866),(202,1135026963334766652),(203,103365502779543),(205,1040455772025569327),(208,1135043461647253564),(209,15772000413),(210,14429716639),(212,8892371075658583056529),(214,12416622746),(217,14698496188),(221,4464575986632948834335),(223,74961665939292830409801760),(225,1482909),(226,1085496714423672977),(227,12684951709),(228,128654404575279),(229,940943845723931660218104897634),(234,126458267099183),(235,126456119345199),(237,10671562897),(238,37783396479484438313132064),(239,117651435421727),(242,12617965722),(246,1135006074090520730),(247,128654807089199),(248,166029477404710),(249,166029410254886),(250,120960977551517),(258,11142342353119804121105),(260,4132304886632550826000),(265,871584749913219444982980206624),(270,128657558978607),(272,14765744343),(274,132506923581613),(275,9298240006267967348906),(276,37480242601796606584487964),(277,16979959978),(278,124806852059286),(279,1116976276981907488),(280,243222970602962950),(283,127247486258674562610159647),(284,23576710133417695275835402),(289,139098959634589),(290,1035928531555762223),(293,120408470012063),(294,1342132619454013450),(295,1040449173210783790),(298,1396146674501828646),(300,1396146674501730326),(301,1396146124410372118),(302,1558296054712688666),(306,16980041885),(313,139100167577754),(315,136354878718135),(316,916151800548456154392152391734),(320,109412398870107956376723535),(321,704545),(331,8523382168583398432918),(339,132501755527201),(341,12618117929806504124441),(361,1040445326933696657),(362,131951059656751),(368,56628540203050),(370,355810211233259542),(375,13652112885101229686834),(380,68009751608732953795108895),(395,123707340349597),(407,1540350933690155030),(409,9150666047629633970208),(419,7785300018),(429,8634058125577939419334),(443,65289410557456870878118033),(450,2150160748464657939917601346150427),(454,66526292402201),(457,1837530776011939919),(467,1058472921126330575),(468,8892389116448727556303),(470,8523413693780991590447),(473,1013424829015400495),(490,8634071641874446803142),(491,123155772473377),(497,64383085321286005657092240),(510,1540279456911474758),(526,36573289955647005005004806),(527,126455045496879),(534,8633846428353745231919),(543,4612194978516896579613),(548,1117015867454570701),(554,13651032017341363142683),(555,1558296054712647754),(559,15705358435),(564,927842139223859247),(568,1139534415481421978),(572,74961924220795231782158368),(581,1135043460170219580),(585,2039904),(586,123709756661965),(591,1139539913039519898),(594,123709890822301),(596,127008291610783),(603,12987052816778052313120),(607,12765628834200420605963),(616,1585320401323032608),(623,108203325476540737525309487),(631,563012083009773610),(634,113652235457531251960594505),(641,30238650351638),(650,563016480452206679),(651,1116992771535577142),(660,8892393607402762928297),(663,126035128903319905672847442),(688,1085496717980950733),(704,1135030266030686301),(722,3416427),(723,2147737622),(725,126458200178759),(734,1121523315909517519),(750,424),(759,1666400589724663858),(762,213308745809960),(763,27179171846),(764,27447607302),(769,3514655),(771,12987016787981905428497),(773,1053968768856514614),(776,3383583),(780,8302025743848468324497),(787,3221610538),(793,563003285842821152),(794,136351656902713),(797,3547439),(803,3449143),(805,3547447),(812,4169401060405654708298),(816,222108463186019),(830,3514703),(832,3187027),(837,13208922725544895512623),(838,3514711),(844,65289927034732198289334346),(845,3514715),(847,118207567044679),(862,3449191),(863,3481959),(868,416),(870,50033685356566),(875,57181517660198),(883,3449203),(886,123155906756641),(889,1053968771675086944),(894,36573880323514957748928556),(896,68727597662268),(902,66194370657973198062354454),(903,420),(904,428),(911,8265069170115585171488),(918,7140032177226632345236223594078240),(919,74962256293718162583183510),(921,76171477202666982470254679),(937,927828387811295254),(939,129206173802669),(969,111230030490288337657126959),(992,1117015867252736089),(1023,119311441690777),(1027,13872496542763753201752),(1036,58830784872486),(1037,1058466322378367130),(1038,12987052816778924843040),(1039,12987052816778589241376),(1040,65288746528713412862705809),(1043,3547423),(1050,120960977617055),(1052,1040440377856114857),(1056,136351858401432),(1059,121504357154906),(1060,103371201321290584211791894),(1061,132506184548448),(1062,1843312),(1063,12282405017),(1067,1288079523354763275),(1068,3514721),(1080,120410617782426),(1087,56628540211247),(1095,29319698144468883111936022),(1097,1035946125889749142),(1103,53332488618016),(1125,123709756620959),(1130,131955220553809),(1140,12618689958981889875990),(1142,3947837444795876573190),(1144,1630361895557537869),(1147,3416435),(1150,123709622419609),(1153,8671005660219488985293),(1155,68727597629496),(1159,1058466323049865370),(1160,13892837422),(1161,50583642456090),(1162,5369356358),(1163,129207382008015),(1171,1058466323519627468),(1172,1058469622188712090),(1177,995413729243398294),(1178,120410617757855),(1187,432),(1191,413),(1195,1040449725517127830),(1197,1013413832088191132),(1202,2914833287466285522969),(1206,1085494518957400233),(1207,106390084321065885076029457),(1216,8486488679886492393677),(1218,2147737626),(1226,129207314800791),(1231,73752592536779443454320793),(1235,127008090284239),(1238,534850550051423518200377278608),(1241,7785431122),(1244,563013732679901276),(1247,9298240006267967471818),(1250,508960090113040416),(1253,1135026959375073312),(1256,123709756686493),(1262,14020088512500718198876),(1268,13872496542763753201720),(1283,13651072556336153288754),(1287,121510733349021),(1290,120960977617053),(1306,1044962122311327951),(1309,118761685950623),(1311,123155906789409),(1312,9298240006267967594703),(1313,986399382491603098),(1314,1666400588180938805),(1319,1288077325875019807),(1321,1058460275534569670),(1329,1121523315976560841),(1332,1504264404458922058),(1333,100616052662426),(1344,986406529786921110),(1350,1824007878944710662),(1356,1693422187489067096),(1370,1035927980456927274),(1372,114363102445643),(1374,1135011021960085660),(1381,103916131229846),(1385,203423811911730),(1389,8523382168583801094294),(1395,12617969311018801094687),(1396,123155906691105),(1400,12987016787981905813536),(1403,20065632262),(1414,2072672),(1442,100616052662429),(1462,131951059410991),(1470,1013430876397371481),(1487,1751930493697449994),(1491,1000367381845491118793814278184),(1541,3431468238265322127366),(1560,16175120567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2519340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x68c2f482b7005d 0x294115879f02ea 0x652009c0a9049e 0x8ac07282b7022a) (w 0x1eac4888013011e 0x4e054824f014a 0xadc08a824b0329 0x49c092819700ba)) (q (w 0x342f287ab0026 0x1c12780a50456 0xe00580030152 0x8da003c1ab156a) (w 0x1e7c3d5877b0832 0x7c08c400b8f46 0x1e943bd800d8b4e 0x1c4430187630a5a))) (q (q (w 0x1e9a00ac0030027 0x1e943d5877b09be 0x1ea42ee86bf002f 0xe200fc003002a) (w 0x96c36b85830bc6 0x1eac043816f0a16 0x253c37887630f4a 0xa0c001870f0c8e)) (q (w 0x8600f87a90ef6 0x96c10d822701cd 0x1e9400b808702de 0x177435f84e90ec6) (w 0x1dec38786470f52 0x1c010801f0506 0xbba003c5df0006 0x17e4140821f0d06)))) (q (q (q (w 0x20c043823911da 0x143428781b70b4e 0x117c0b784ef1032 0x1e943d687a70d16) (w 0x16943bd85dd0d7e 0x4c3b186c911ee 0x1e00180070f52 0x86c17081ab01d9)) (q (w 0x191c3d2816f04b6 0x1dec14180870e1e 0x1e00387630006 0x1a009c0eb01f5) (w 0x180c006401f8bc2 0x9bc12a400d8e22 0x5ac0ad4021843e 0x6dc0d784e50bee))) (q (q (w 0x169c170800d0106 0x5bc01085dd0d7e 0xf2a006c70f0c8e 0x1b043628681151a) (w 0xd1c1ec83250a32 0x94412989070b62 0x164c4a786f102ce 0x6442d840238106)) (q (w 0x7c40f988ed04e2 0x1eaa010c0230042 0x1d8c00187a5001a 0x17341b38c0a801b) (w 0x9611882330e02 0x940b880051031 0x180c2d3811900de 0x1b9c2c586ff0e22))))) (q (q (q (q (w 0x177435f84f50e1e 0x145c3c3894f0de2 0x9e43c6860b0f16 0x1b9c00687850ebe) (w 0x7c00180150e1e 0x6440d780d4800b 0x26ca006c87f05c2 0x179400240158786)) (q (w 0x73c1044005800e 0xd443f82e1031e 0x87c12c8573054e 0x21c387864704b6) (w 0x1dec001816f0506 0x1d8c3d28007000a 0x4457b8102800b 0x461138174800f))) (q (q (w 0x1c44301803b0009 0xeb4001401f8ec6 0x11b423387a0804b 0x29a4578801b0676) (w 0x1e743d485e30f46 0x1c4433e894f0d4e 0x251c41381190182 0x21c3cf80250037)) (q (w 0x7c2f084eb0b4e 0xa5a014c77b0ec6 0x87c2fa402b893e 0xbe1018201174e) (w 0x15ec2c783c70725 0x189c0f8824d04a6 0x1ad431884e7005e 0x215c5468b9f0bf2)))) (q (q (q (w 0x30439b802b0f42 0x209c03b80830dce 0x26144b286d90c76 0x253c4a385a70e1e) (w 0x1d8c29684ed0006 0x1eac2f087a90f3a 0x207a015c01f0052 0x18443538b0d11aa)) (q (w 0x1eac015879f149e 0xae2ef85e10ec6 0x1ffc52983ab0059 0xa41d380030286) (w 0xac00f89a7061e 0xa63bd876303be 0x169c03d80530e6d 0x179c057402b83be))) (q (q (w 0x1fc3d1402b8056 0xbb41a989291486 0x1e743d48737052e 0x1ec08c80c10f5a) (w 0x251c2d3882700ee 0xbe00f802903be 0x1ad420484e70029 0x2bc2c98a8d086e)) (q (w 0x1eb43d587370f42 0x21c04181190f3e 0x169c413807700f6 0x14b4276802f128e) (w 0x1d8c00f80290056 0x7cc0e78006802b 0x8c31d800783e2 0x1d4c4a380870106)))))) (q (q (q (q (q (w 0xc3d587ad130a 0x17942b9852d09da 0x1d8c00f8029002a 0x24541ca8492802b) (w 0x1cdc21e840d05ea 0x180c527879f0f52 0x169c03b807b0e22 0x53402140238f3a)) (q (w 0xadc23680f90e9e 0x1cdc3c981a113ba 0x3043d587a70f52 0x253c37f86d90f5a) (w 0x180c08c85a700f6 0x8c3ce80030e22 0x82011c0150052 0x192c3d587a70b26))) (q (q (w 0x251c31d894f0de2 0x104434c40218106 0x13b401087ac8057 0xc08c85e50ae6) (w 0x1c443018a4f0b4e 0x54014801f0046 0x94c00340158ec6 0x255c27183c30b1e)) (q (w 0x20c08c879f004a 0x18ec3738077010e 0x251c38785a70c06 0x1342003c0030e22) (w 0x104c08b8457070a 0x14b4003402188e6 0x13ac01281de800f 0x1e00f8015000e)))) (q (q (q (w 0x1d8a00ac3c90041 0x1a7a003c77b000e 0xb944e2891500ee 0x29c3ce401f872a) (w 0x863cf87a90f46 0x6b40be809d02c5 0x8e133826b01da 0x261403b80c10222)) (q (w 0x1d8c00380030ea6 0x1e7400f87a2804b 0x178c014c0030f52 0x107c0a980bc805f) (w 0x9b405182690e6e 0x1dc40389e90822 0x1eac3a9859305aa 0x1e943d487ad0f3a))) (q (q (w 0x179c017894f0de2 0x9400180070052 0xbe2f380210053 0x16ac4c281bb00c1) (w 0x1e743d5879f0ea6 0xbc388867d0f4a 0x9429680030052 0x7c01040258ec6)) (q (w 0x1ea4001879d0f46 0x392010c5e7003f 0x1d3c0a88107085a 0x277415b846d01f2) (w 0x1bfc00d87ad0342 0x261416a894f0182 0xc3ce87a70f56 0x1ea4010801f004a))))) (q (q (q (q (w 0x7e2f2801b8ec6 0x86c2f783c315b5 0x13c40e40218046 0x12dc010879f0832) (w 0x1b9c03b80c10f42 0x26140ee88590de2 0x1c444a7870f05ca 0x1e8c3d587ad0b26)) (q (w 0x17842b9852d09da 0x11cc01540218006 0x1eb43d089cb0686 0x1e9c1728077043a) (w 0x1e7c10e806a804b 0x7c01087a3004a 0xc003801b0bc2 0x7e3ce801b0bd2))) (q (q (w 0x7c00d8c31000d 0x24439b401b8ec6 0xf400fc79f00fa 0x1e8c2ef85a700ee) (w 0x1dc00a40218bce 0xc840ea81d70f3e 0x29043d089cb0c66 0xc3d1802109d2)) (q (w 0x179c2f2852d06f2 0x1eb438888590d36 0x56003801b0bbe 0x7c2de803d0f45) (w 0x7ba00fc5a700ee 0x8600181110172 0x72c10d84550f41 0x46403b80c1048a)))) (q (q (q (w 0x1bfc38886030b4e 0x169438786e7129e 0x3d422f80258d92 0x169400187a9003e) (w 0x17943d387ad0d92 0x177c003801b002a 0x138c10d8ad2802b 0x7e397802312ae)) (q (w 0x37c48b813f0bd5 0x84a011c00306aa 0x1982014c71110b2 0x1eb43d08515151a) (w 0x8c01485e30f56 0x30400f879f010a 0x180c37380770232 0x54388870f0b4e))) (q (q (w 0x6c003852d09da 0xa608881ee803f 0x464060802b8006 0x1c00f87110c06) (w 0x245c2e08846803f 0xa017c44f1482 0x234122403583aa 0x1e841e482ab0e6e)) (q (w 0x1a3400187ab0f3e 0xbc01a81110e22 0x36a017c4e9025a 0x1e8c2f187ad004a) (w 0x16943d387a908be 0xbc001812d0d92 0x1c00d8015003e 0xea403c879e803f))))))) (q (q (q (q (q (q (w 0x1eb43d181dd0f42 0x216429685730f56 0x962f485e10e22 0x14243d58a990f59) (w 0x17844d38a350822 0x253c378802509d6 0x842f481be805f 0x9427683790f3e)) (q (w 0x7c00a8007005e 0x17a413b401b8036 0x1c00a801b003e 0x30c00940078ec6) (w 0x2e004800a8027 0x178c51f80130dd9 0xa009c007024e 0xb4c52140158066))) (q (q (w 0xf4450a401b8186 0x7e51f8a0f05e6 0x13ac00f8a630bd5 0x5400d8355069e) (w 0x1c51f801315d2 0x14520802a8043 0x28fc061802109d2 0x860098015000e)) (q (w 0x164c3d3846d1371 0x23f43d580230c32 0x4a409587a90bce 0x1c01084950f5a) (w 0x5a2011c013002a 0x274424c81f506aa 0x8400a80030046 0x11c2f380168047)))) (q (q (q (w 0x1af42748a410f52 0x8400180230e1e 0x860098015000e 0x84061802b0009) (w 0x4c01184e91482 0x4c40034013802a 0x16fc29281628043 0x86c074811f0136)) (q (w 0x138c2c4858f0b22 0x1c3c37381a30336 0xa0c1e480ab05ea 0x8c275819a8047) (w 0x104417a85030182 0x1dec0438ae70156 0x1e841e486ed147e 0xa0c00187110d1a))) (q (q (w 0x1bb40488013000e 0x2c3874023800e 0x28fc13285ea8017 0xbe1328a3e804b) (w 0x1c01180250015 0x11fc48940238026 0x1eb43a783c9018e 0x178c00982830f42)) (q (w 0xecc1c44025800e 0x3b40d5853d0c4e 0x1b9c271858f0436 0x3040cd84eb0e1e) (w 0xf2405582f50a06 0x1dec04380030f42 0x1c00a80130506 0xf8c4cf40338046))))) (q (q (q (q (w 0x10441da8123025e 0xff417c84a500ee 0x49c17a830b0156 0xf24388868d002a) (w 0x20e201ac0070506 0x138c0b1858f0436 0x141c0be81628077 0x26c2d180350076)) (q (w 0x179c2f181e5022a 0x1e841e4870f0dce 0x4c01180250066 0x9407080070506) (w 0xd7c11440238046 0x28418e84c907be 0x2b9c06080ab04ba 0x1a343bd8005010e))) (q (q (w 0xf2401187110d36 0x12019c0070506 0x8c002c77b023a 0x24401ac0070506) (w 0xca01dc0070dda 0x1e8401185c104ee 0xec51f80f10026 0x164c01c4033800e)) (q (w 0xec3d580330f5a 0x253c37887a50f52 0xce00382830046 0x43c2368b7d065d) (w 0x26fc19d80a108ae 0x2409383b51206 0x1c4434d868d09d2 0x81439082830792)))) (q (q (q (w 0x44407080ed0356 0x1e844a3863b0f52 0xf5427040398006 0x43c55c80a08077) (w 0xbd401d84110d9a 0x1a6c09383b505f2 0xe401682830e22 0x178c01280350f42)) (q (w 0xc01180150066 0x13fa009c013000e 0x13ac00f851f0616 0xa9c00d8021069e) (w 0x1c51f8013002a 0x8610b857e8037 0x4c00d85e50015 0x213c0b1400b800e))) (q (q (w 0x8e3768a3f038a 0x2ac1fe80850839 0x2012c7110d1a 0xbd41ad81c7003a) (w 0x14bc23b847b004a 0x1c44364869b097e 0xf243768a3f024e 0xbc3d685930506)) (q (w 0x2c0d480230f4e 0x17943d5801b0f42 0x4c00a82a7076e 0xa0a000c0070dda) (w 0x160038001000a 0x249c046806906ed 0x244c0802b003e 0xa9c37680e1076e)))))) (q (q (q (q (q (w 0x1451f80010026 0x2082005c007002a 0x234034816300ce 0x7140f281110136) (w 0x9cc3d6401581c2 0x1bcc50385150436 0x2c3d080150f4e 0x17943d5804d01c2)) (q (w 0x1e94002870f0dce 0x2451f86ed0002 0x1c00982a70506 0x63b180130bd2) (w 0x163ce80510f45 0x1e04c80190f51 0xa005c1ab0c4d 0x106c44740138062))) (q (q (w 0x16ac39b812111aa 0x39200ac3f50f46 0x12a4002400b8016 0x1c4442c800f0f52) (w 0x1e8a002c79f0002 0x6e3ce87ad087e 0x43d481db0e3d 0x1e7a002c013000a)) (q (w 0x40ed8007002a 0x1d3a002c013000a 0xc3d484690036 0x1600285df0002) (w 0x1e9c23689170f41 0x1c84064860712de 0x253c36c871110b2 0x1ea43d687a3004e)))) (q (q (q (w 0x400285df0006 0xf5c0ed80f6800b 0x1e00081270486 0x1e8c20d86590f39) (w 0x24d441a833b08da 0x1ea40ed805f0e6e 0x49414180030062 0x1e8a00ac001024e)) (q (w 0x1cdc14180091092 0x1dc388868d027a 0x1e7200dc127024a 0x5400d401d828e) (w 0x6e00280158002 0x7e013808b0275 0x49c00081250036 0x1600080e3000a))) (q (q (w 0x76c018401b8666 0x1e7c04c80188047 0x6600087a90036 0x6e00080991501) (w 0x5e27583ad002d 0x1c8400580370c0d 0x21642f5802716da 0x4001801b0e22)) (q (w 0x1e8c3d48019000a 0x106403687108017 0x1e8c3d5800b0f3e 0x38c00c80050002) (w 0x38c00a40058002 0x49400f8001000a 0x14093800101c6 0x8ba005c5e5000b))))) (q (q (q (q (w 0x2164396800f0b02 0x12a42f080158e22 0xfac51d40198f46 0x5411085610962) (w 0x5a444940158bc2 0x642748099002a 0x1e8c0118031001e 0x562f08004801f)) (q (w 0x1f043cf81210e19 0x8c0058005001e 0x1cca00cc0030002 0x1f043cf80190bc2) (w 0x8c0058005001e 0x212a00cc0030002 0x1f0400c87db120e 0x2c0118635001e))) (q (q (w 0x3e00280010006 0x663cf87c10e65 0x11a456585e103d9 0xc08881e5012e) (w 0x3e00780050002 0x200dcacb01cd 0x6b44d6401f812e 0xbb42f2844902be)) (q (w 0x5642f084b105b2 0x164092875701fa 0x6cc01383d307a2 0x243c4ca8355122e) (w 0x1e840ee87ac804b 0x15cc2f287a30f56 0x1400780250a5a 0x2012c0150002)))) (q (q (q (w 0x21c4499402b804e 0x40b480990442 0x264000402d8006 0x2914192800c805f) (w 0x117c34587ad1396 0x1e8c3bd87a50f4e 0x16a438786e70d7a 0x1bf2006c4eb075a)) (q (w 0x2914478842103fe 0x1c840bc889f10fe 0x117c34587ad1396 0x1eac3d087a50f4e) (w 0x1b9c35e87a30ef6 0xce36485a50e1e 0xb40178125001a 0xc1d685e10056))) (q (q (w 0x1400785730002 0x7ba006c02509d6 0x94001802b80ba 0x3cc0cd8002805b) (w 0x86c49a83870bca 0x1400181ef02d2 0x3c00a802509d6 0xde423c402f8002)) (q (w 0x9c017800b0066 0x1e7c00a802d024a 0x3c0008003001a 0x25b413b400b804a) (w 0x3b404e8163045a 0x7c0f281111596 0xc01480050bca 0x2e00080e30016)))))))) (q (q (q (q (q (w 0xefc28f802102c5 0x27429d881b0386 0x17c12580f7126a 0xc018805d0046) (w 0x2c0938125000a 0x8c00c400d8002 0x2c0048003000e 0x3400280010bca)) (q (w 0x4005812714d6 0x14ec1df8528801b 0x3e10b89351036 0x3c04082e10265) (w 0x3dc39b81c302c6 0x25c3bd802300be 0xc402e80ed0356 0xc00684e9044a))) (q (q (w 0x49c0928283000a 0x62006c0010016 0x1400385e50116 0x49c006821d024a) (w 0xc000800b0012 0x4005812714d6 0x2ca002c00101c6 0x40058005004e)) (q (w 0x4c0a581a4800b 0x492003c0050002 0x17c004c0310296 0x6040c2801c8017) (w 0x1740b081ed02be 0xcec238814b024a 0x14003800b126a 0xc01880010006)))) (q (q (q (w 0x2c04b80088017 0x2600280010006 0x122a005c5e30009 0x64c15b800b0bce) (w 0x400480050296 0x1eaa004c0030062 0x179c006c737071a 0x14003879f0ef6)) (q (w 0x40048145168a 0x158c55e4007800a 0x3b40ba85410022 0x189c2f48b6c8013) (w 0xc00580090356 0x141d384e9004e 0x48447440098002 0x41aa88ca8017))) (q (q (w 0x179c005400f800a 0x1400787110d1a 0x1e00380090f3e 0x1dec0d2800d0f3d) (w 0x1400381450bce 0x2b2c4ad40078002 0x3b418b8097013a 0x4003811103ca)) (q (w 0x179c0024007800a 0x52c01581248013 0x4c0018001000a 0x5c426400b800e) (w 0xc38786bd0bce 0x2e002800b000e 0x1e7c004800d0ef5 0x72400d400b8016))))) (q (q (w 0x9140be88410522 0x44404b818b04ce 0xc003800b0012 0x53c00240038002) (w 0x407180030002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  intro h32 h55 h57 h59 h61 h71 h73 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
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
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2519340 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1186,(R Z2195 u59 59),Z3335⟩,⟨Z522,Z1428,Z2341,Z3697⟩,⟨Z718,Z1766,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1984 u7 7) u55 55),(R u57 Z2920 57),Z4040⟩⟩,⟨⟨Z293,(R u57 Z1242 57),Z2235,Z3488⟩,⟨Z573,(R Z1470 u61 61),Z2364,Z3746⟩,⟨(R u71 Z755 71),(R u34 Z1810 34),Z2680,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),Z2028,Z3007,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z382 71),(R u82 Z1323 82),Z2265,Z3560⟩,⟨Z618,Z1510,(R u63 Z2399 63),Z3793⟩,⟨Z804,Z1860,(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨Z1053,Z2060,Z3177,Z4115⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1375,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨(R u73 Z650 73),(R u63 Z1571 63),(R Z2483 u111 111),Z3831⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z2782,Z3965⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R u128 (R u127 Z3292 127) 128),Z4154⟩⟩⟩,⟨⟨⟨Z184,(R Z1208 u32 32),(R (R Z2219 u111 111) u123 123),Z3393⟩,⟨Z532,Z1440,Z2345,Z3719⟩,⟨Z722,Z1777,Z2647,Z3880⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4046⟩⟩,⟨⟨(R u71 Z336 71),(R u73 Z1264 73),Z2243,Z3496⟩,⟨Z603,Z1490,Z2374,Z3759⟩,⟨Z778,(R u98 Z1827 98),(R Z2695 u114 114),Z3913⟩,⟨Z1021,Z2040,Z3071,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z386 71),(R u82 Z1332 82),Z2270,Z3578⟩,⟨Z626,Z1533,Z2448,Z3801⟩,⟨Z810,(R Z1874 u33 33),Z2753,Z3940⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2076 57),Z3197,Z4124⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1392 u95 95) u123 123),(R Z2327 u125 125),Z3642⟩,⟨(R u73 Z657 73),(R u34 Z1723 34),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3839⟩,⟨Z924,(R u98 Z1936 98),Z2789,Z3971⟩,⟨Z1126,(R u98 Z2152 98),(R u128 (R u127 Z3298 127) 128),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1215,Z2223,Z3460⟩,⟨Z544,(R Z1446 u96 96),Z2355,Z3726⟩,⟨Z736,(R (R Z1794 u67 67) u97 97),Z2655,Z3884⟩,⟨(R u18 Z983 18),Z2016,Z2965,Z4053⟩⟩,⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),(R u18 Z1290 18),Z2253,Z3524⟩,⟨Z610,(R (R Z1497 u95 95) u125 125),Z2381,Z3764⟩,⟨Z784,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z1032,Z2044,(R (R Z3093 u59 59) u64 64),Z4104⟩⟩,⟨⟨Z405,Z1349,Z2283,Z3589⟩,⟨Z633,Z1545,(R Z2459 u64 64),Z3808⟩,⟨Z818,Z1881,Z2761,Z3949⟩,⟨(R u18 Z1081 18),(R u73 Z2097 73),(R (R Z3201 u61 61) u64 64),Z4131⟩⟩,⟨⟨Z497,Z1403,Z2331,Z3665⟩,⟨Z671,(R u98 Z1739 98),Z2598,Z3858⟩,⟨Z936,(R u98 Z1944 98),(R Z2805 u114 114),Z3977⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2161 98),Z3319,Z4167⟩⟩⟩,⟨⟨⟨Z261,(R Z1230 u96 96),Z2229,Z3467⟩,⟨(R u73 Z551 73),Z1455,Z2359,Z3738⟩,⟨(R Z748 u7 7),Z1799,(R Z2670 u50 50),Z3896⟩,⟨(R u82 Z999 82),Z2021,(R u57 Z2971 57),Z4063⟩⟩,⟨⟨(R Z375 u7 7),(R u18 Z1303 18),Z2257,Z3540⟩,⟨Z614,Z1506,(R u63 Z2392 63),Z3784⟩,⟨Z792,Z1850,Z2733,Z3928⟩,⟨(R Z1044 u17 17),Z2052,(R u128 Z3115 128),Z4110⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1366 u59 59),(R Z2299 u61 61),Z3613⟩,⟨(R Z643 u9 9),(R Z1552 u96 96),Z2474,Z3826⟩,⟨(R Z829 u96 96),(R (R Z1901 u69 69) u97 97),Z2773,Z3957⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),(R Z3228 u125 125),Z4137⟩⟩,⟨⟨Z517,(R Z1415 u32 32),Z2336,Z3683⟩,⟨Z681,Z1752,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z948,Z1958,(R (R Z2881 u55 55) u64 64),Z4034⟩,⟨(R u71 Z1167 71),Z2179,Z3327,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1189,(R Z2196 u59 59),Z3337⟩,⟨Z529,Z1429,Z2342,Z3706⟩,⟨Z719,(R Z1768 u33 33),(R Z2643 u119 119),Z3875⟩,⟨(R (R Z966 u67 67) u81 81),(R u71 Z1988 71),(R u57 Z2921 57),Z4041⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u57 Z1248 57),Z2239,Z3489⟩,⟨Z575,(R Z1471 u61 61),Z2365,Z3749⟩,⟨(R u71 Z761 71),(R u34 Z1811 34),Z2681,Z3906⟩,⟨(R u82 Z1010 82),Z2030,(R (R Z3013 u114 114) u121 121),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z383 71),(R u82 Z1325 82),Z2267,Z3561⟩,⟨Z620,Z1519,(R u63 Z2401 63),Z3794⟩,⟨Z805,Z1866,(R Z2749 u119 119),Z3936⟩,⟨Z1058,Z2064,Z3194,Z4119⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1388 u95 95),(R Z2324 u111 111),Z3637⟩,⟨(R u73 Z651 73),(R u63 Z1572 63),Z2488,Z3833⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),Z2783,(R (R Z3966 u32 32) u96 96)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u128 (R u127 Z3293 127) 128),Z4156⟩⟩⟩,⟨⟨⟨Z185,Z1211,(R Z2220 u123 123),Z3397⟩,⟨(R u73 Z539 73),(R Z1442 u96 96),Z2348,Z3721⟩,⟨Z723,Z1778,Z2652,Z3881⟩,⟨(R u18 Z972 18),Z2011,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4048⟩⟩,⟨⟨(R u71 Z346 71),(R u73 Z1267 73),Z2247,Z3500⟩,⟨Z605,(R Z1494 u95 95),Z2375,Z3760⟩,⟨Z779,(R u98 Z1828 98),(R Z2699 u114 114),Z3914⟩,⟨Z1023,Z2041,Z3085,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z387 71),Z1337,Z2273,Z3579⟩,⟨Z627,Z1534,Z2450,Z3803⟩,⟨Z812,(R Z1875 u33 33),Z2755,Z3944⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2086 u9 9) u33 33),(R (R Z3198 u61 61) u64 64),Z4127⟩⟩,⟨⟨(R u73 Z488 73),(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z660,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3840⟩,⟨Z926,(R u98 Z1937 98),(R Z2800 u114 114),Z3972⟩,⟨Z1129,(R u98 Z2154 98),(R u128 (R Z3316 u96 96) 128),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1218,Z2224,Z3462⟩,⟨Z545,Z1447,Z2356,Z3733⟩,⟨(R Z745 u7 7),(R (R Z1795 u67 67) u97 97),Z2656,Z3885⟩,⟨(R u18 Z985 18),Z2017,(R u57 Z2966 57),Z4055⟩⟩,⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),(R u18 Z1293 18),Z2254,Z3525⟩,⟨Z611,(R Z1498 u125 125),(R u63 Z2385 63),Z3765⟩,⟨Z786,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z1037,Z2045,(R (R Z3094 u59 59) u64 64),Z4105⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1355,Z2285,Z3591⟩,⟨Z634,Z1546,(R Z2460 u64 64),Z3813⟩,⟨Z821,Z1886,Z2762,Z3950⟩,⟨(R u18 Z1083 18),(R u73 Z2103 73),(R u128 Z3218 128),Z4132⟩⟩,⟨⟨Z498,Z1404,Z2332,Z3670⟩,⟨Z674,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2604,Z3859⟩,⟨Z937,(R u98 Z1948 98),Z2859,Z3979⟩,⟨(R (R Z1155 u7 7) u55 55),Z2166,Z3321,(R (R Z1155 u7 7) u55 55)⟩⟩⟩,⟨⟨⟨Z287,Z1235,Z2230,Z3470⟩,⟨(R u73 Z554 73),Z1458,Z2361,Z3739⟩,⟨(R Z749 u7 7),(R u34 Z1800 34),(R Z2671 u50 50),Z3897⟩,⟨(R u82 Z1000 82),Z2025,(R u57 Z2972 57),Z4064⟩⟩,⟨⟨(R Z377 u7 7),(R u18 Z1306 18),Z2258,Z3543⟩,⟨Z615,Z1507,(R u63 Z2394 63),Z3786⟩,⟨Z795,Z1852,Z2736,Z3929⟩,⟨(R Z1046 u17 17),Z2053,(R u128 Z3116 128),Z4112⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1367 u59 59),(R Z2300 u61 61),Z3620⟩,⟨(R u73 Z645 73),(R u63 Z1566 63),(R u128 Z2475 128),Z3828⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u69 69) u97 97),(R Z2776 u50 50),Z3959⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),(R u63 Z3246 63),Z4139⟩⟩,⟨⟨Z518,(R Z1420 u32 32),Z2337,Z3684⟩,⟨Z687,Z1763,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z950,(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,Z3328,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1192,(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨Z530,Z1430,Z2343,Z3716⟩,⟨Z720,(R Z1769 u33 33),(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R (R Z967 u67 67) u81 81),(R u71 Z1991 71),(R u57 Z2922 57),Z4044⟩⟩,⟨⟨(R u71 Z334 71),(R (R Z1256 u9 9) u17 17),Z2240,Z3491⟩,⟨Z584,(R Z1473 u61 61),Z2368,Z3756⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1813 34),Z2682,Z3908⟩,⟨(R u82 Z1011 82),Z2031,(R (R Z3015 u114 114) u121 121),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z384 71),(R u82 Z1328 82),Z2268,Z3572⟩,⟨Z621,Z1520,(R u63 Z2402 63),Z3799⟩,⟨Z807,Z1867,(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨Z1064,(R u57 Z2067 57),Z3195,Z4122⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z654,(R u63 Z1573 63),(R u57 Z2499 57),Z3835⟩,⟨Z917,(R u34 Z1917 34),Z2787,Z3969⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),(R u128 (R u127 Z3295 127) 128),Z4157⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1212,(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨(R u73 Z541 73),(R Z1443 u96 96),Z2351,Z3722⟩,⟨Z724,Z1780,Z2653,Z3882⟩,⟨(R u18 Z974 18),Z2013,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4049⟩⟩,⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R u73 Z1273 73),Z2250,Z3506⟩,⟨Z606,(R (R Z1495 u95 95) u125 125),Z2376,Z3762⟩,⟨Z781,(R u98 Z1829 98),Z2700,Z3916⟩,⟨Z1025,Z2042,Z3087,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z391,Z1341,Z2275,Z3582⟩,⟨Z628,Z1535,(R Z2456 u64 64),Z3805⟩,⟨Z814,(R Z1877 u33 33),Z2756,Z3945⟩,⟨Z1076,Z2091,(R (R Z3199 u61 61) u64 64),Z4128⟩⟩,⟨⟨(R u73 Z489 73),Z1394,Z2329,Z3651⟩,⟨(R u73 Z663 73),(R u98 Z1735 98),Z2594,Z3841⟩,⟨Z934,(R u98 Z1938 98),(R Z2802 u114 114),Z3975⟩,⟨(R Z1151 u55 55),(R u98 Z2158 98),Z3317,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1224,Z2226,Z3463⟩,⟨Z548,Z1452,Z2357,Z3735⟩,⟨(R Z746 u7 7),(R (R Z1796 u67 67) u97 97),Z2664,Z3886⟩,⟨(R u82 Z997 82),Z2019,(R u57 Z2968 57),Z4059⟩⟩,⟨⟨Z353,(R u18 Z1297 18),Z2255,Z3536⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R u63 Z2388 63),Z3773⟩,⟨Z788,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨Z1038,Z2046,(R (R Z3096 u59 59) u64 64),Z4108⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1363 u59 59),Z2294,Z3595⟩,⟨Z638,(R Z1548 u96 96),(R Z2461 u64 64),Z3816⟩,⟨(R Z827 u96 96),Z1892,Z2767,Z3951⟩,⟨(R u18 Z1087 18),(R (R Z2111 u97 97) u121 121),(R u128 Z3219 128),Z4135⟩⟩,⟨⟨(R Z511 u66 66),Z1410,Z2333,Z3680⟩,⟨Z675,Z1746,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R Z940 u17 17),(R u98 Z1949 98),Z2872,Z3980⟩,⟨(R u71 Z1158 71),Z2170,Z3323,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z288,Z1236,Z2231,Z3472⟩,⟨Z557,Z1464,Z2362,Z3741⟩,⟨(R Z750 u7 7),(R u34 Z1801 34),(R Z2673 u50 50),Z3901⟩,⟨(R u82 Z1007 82),Z2026,Z2977,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R Z378 u7 7),(R u82 Z1316 82),Z2259,Z3547⟩,⟨Z616,Z1508,(R u63 Z2396 63),Z3787⟩,⟨(R Z798 u32 32),Z1854,Z2745,Z3930⟩,⟨(R Z1048 u17 17),Z2055,Z3117,Z4113⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1369,(R Z2302 u61 61),Z3632⟩,⟨Z647,(R u63 Z1568 63),(R u128 Z2477 128),Z3829⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2778 u50 50),Z3960⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4140⟩⟩,⟨⟨Z519,Z1423,Z2338,Z3686⟩,⟨Z713,Z1764,Z2636,Z3868⟩,⟨Z952,(R (R Z1982 u7 7) u55 55),(R (R Z2884 u55 55) u64 64),Z4038⟩,⟨Z1182,(R Z2191 u59 59),Z3331,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1201,(R Z2218 u111 111),Z3341⟩,⟨Z531,Z1436,Z2344,Z3718⟩,⟨Z721,(R Z1770 u33 33),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨(R (R Z969 u67 67) u81 81),(R u71 Z1997 71),(R u57 Z2932 57),Z4045⟩⟩,⟨⟨(R u71 Z335 71),Z1262,Z2242,Z3495⟩,⟨Z597,Z1478,Z2370,Z3758⟩,⟨Z777,(R u98 Z1826 98),Z2692,Z3909⟩,⟨(R u82 Z1012 82),Z2039,(R (R Z3016 u114 114) u121 121),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z385 71),(R u82 Z1331 82),Z2269,Z3575⟩,⟨Z622,Z1532,Z2435,Z3800⟩,⟨Z808,Z1872,(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨(R (R Z1070 u69 69) u81 81),(R u57 Z2070 57),Z3196,Z4123⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R u73 Z656 73),(R u34 Z1719 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨Z922,(R u34 Z1922 34),Z2788,Z3970⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R u128 (R u127 Z3296 127) 128),Z4158⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1214,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨(R u73 Z542 73),(R Z1445 u96 96),Z2354,Z3724⟩,⟨Z725,Z1789,Z2654,Z3883⟩,⟨(R u18 Z981 18),Z2014,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z1288,Z2252,Z3517⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),Z2380,Z3763⟩,⟨Z782,(R u98 Z1836 98),Z2706,Z3917⟩,⟨Z1027,Z2043,(R (R Z3092 u59 59) u64 64),Z4103⟩⟩,⟨⟨Z392,Z1344,Z2276,Z3585⟩,⟨Z632,Z1536,(R Z2458 u64 64),Z3806⟩,⟨Z816,Z1880,Z2757,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u18 Z1077 18),(R u73 Z2094 73),(R (R Z3200 u61 61) u64 64),Z4129⟩⟩,⟨⟨(R u73 Z492 73),Z1398,Z2330,Z3661⟩,⟨(R Z668 u69 69),(R u98 Z1736 98),Z2597,Z3854⟩,⟨Z935,(R u98 Z1942 98),(R Z2804 u114 114),Z3976⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2160 98),Z3318,Z4164⟩⟩⟩,⟨⟨⟨Z249,Z1227,Z2228,Z3465⟩,⟨(R u73 Z550 73),Z1453,Z2358,Z3737⟩,⟨Z747,(R (R Z1798 u67 67) u97 97),Z2665,Z3895⟩,⟨(R u82 Z998 82),Z2020,(R u57 Z2969 57),Z4061⟩⟩,⟨⟨Z373,(R u18 Z1299 18),Z2256,Z3538⟩,⟨Z613,Z1500,(R u63 Z2390 63),Z3774⟩,⟨Z790,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z1039,Z2047,(R u128 Z3114 128),Z4109⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1364 u59 59),(R Z2297 u61 61),Z3596⟩,⟨(R Z639 u9 9),(R Z1549 u96 96),(R u128 Z2473 128),Z3823⟩,⟨(R Z828 u96 96),(R (R Z1900 u69 69) u97 97),Z2768,Z3952⟩,⟨(R u18 Z1089 18),Z2117,Z3223,Z4136⟩⟩,⟨⟨Z512,Z1414,Z2335,Z3682⟩,⟨Z680,Z1751,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R Z941 u17 17),Z1955,(R (R Z2880 u55 55) u64 64),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u71 Z1161 71),Z2174,Z3325,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z289,(R u57 Z1239 57),Z2233,Z3473⟩,⟨Z565,(R Z1469 u61 61),Z2363,Z3745⟩,⟨(R u71 Z752 71),(R u34 Z1803 34),Z2679,Z3902⟩,⟨(R u82 Z1008 82),Z2027,Z2978,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z380 71),(R u82 Z1319 82),Z2262,Z3559⟩,⟨Z617,Z1509,(R u63 Z2398 63),Z3789⟩,⟨(R Z803 u32 32),Z1855,(R (R Z2747 u119 119) u125 125),Z3931⟩,⟨Z1051,Z2056,(R Z3121 u123 123),Z4114⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1370,Z2307,Z3633⟩,⟨Z648,(R u63 Z1569 63),(R u128 Z2480 128),Z3830⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2781,Z3964⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),(R u128 (R u127 Z3291 127) 128),Z4153⟩⟩,⟨⟨Z521,Z1424,Z2339,Z3688⟩,⟨Z717,Z1765,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z961,(R (R Z1983 u7 7) u55 55),(R Z2908 u119 119),Z4039⟩,⟨Z1185,(R Z2193 u59 59),Z3333,Z1185⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
