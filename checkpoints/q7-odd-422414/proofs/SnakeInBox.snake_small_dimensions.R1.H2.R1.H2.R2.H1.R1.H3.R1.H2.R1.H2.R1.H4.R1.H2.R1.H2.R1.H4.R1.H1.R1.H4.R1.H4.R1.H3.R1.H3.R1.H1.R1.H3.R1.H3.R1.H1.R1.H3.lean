import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 548875) (lf 12416516248) (lf 1941613) (lf 15435956326)) (node (lf 47830836371475) (lf 127008023109831) (lf 3326211) (lf 47830836371475)) (node (lf 35736342749209) (lf 133605361361107) (lf 119857237147676) (lf 35736342749209)) (node (lf 15906250925) (lf 14832853205) (lf 117660227125306) (lf 15906250925))) (node (node (lf 13490135177) (lf 68723839311931) (lf 62129722695729) (lf 13490135177)) (node (lf 7969822190145161576584) (lf 120410416455883) (lf 3318163) (lf 7969822190145161576584)) (node (lf 352291) (lf 16443416725) (lf 119857371365406) (lf 352291)) (node (lf 96218677297294) (lf 1810641) (lf 917568) (lf 96218677297294))) (node (node (lf 10671497359) (lf 4228309039) (lf 68727597867061) (lf 10671497359)) (node (lf 119859250970779) (lf 15906611405) (lf 15369109520) (lf 119859250970779)) (node (lf 15503581351) (lf 972895731106496662) (lf 11677384750) (lf 15503581351)) (node (lf 92487031301390908245950482) (lf 827491) (lf 15369617486) (lf 92487031301390908245950482))) (node (node (lf 7674566190327676371080) (lf 1679561) (lf 8255135803) (lf 7674566190327676371080)) (node (lf 3468267126628559306766) (lf 113813011087502) (lf 119856968712216) (lf 3468267126628559306766)) (node (lf 90068884532266470469812234) (lf 1794139) (lf 524342) (lf 90068884532266470469812234)) (node (lf 16443154581) (lf 66528037642313) (lf 14630559834) (lf 16443154581)))) (node (node (node (lf 1368201) (lf 4501284810151336230938) (lf 130307833233580) (lf 15704391786)) (node (lf 14429659287) (lf 14027399367) (lf 3326245) (lf 14429659287)) (node (lf 35736342732817) (lf 133055538430163) (lf 10469900316) (lf 35736342732817)) (node (lf 1433647) (lf 121510733389981) (lf 128655343566906) (lf 1433647))) (node (node (lf 2885804043) (lf 68723839311917) (lf 549502933931933746) (lf 2885804043)) (node (lf 50029859676187) (lf 119860593524939) (lf 3252619) (lf 50029859676187)) (node (lf 1417385) (lf 52232641470487) (lf 128653464518686) (lf 1417385)) (node (lf 62125695688721) (lf 1777825) (lf 13825065027) (lf 62125695688721))) (node (node (lf 113810124972175) (lf 35738222010401) (lf 66528238960696) (lf 113810124972175)) (node (lf 121506572230797) (lf 1695823) (lf 133050571571216) (lf 121506572230797)) (node (lf 12416524455) (lf 66526426882133) (lf 113261375242286) (lf 12416524455)) (node (lf 16241819827) (lf 2007269) (lf 133054732320846) (lf 16241819827))) (node (node (lf 7674638256168252833928) (lf 1876173) (lf 563017031415988284) (lf 7674638256168252833928)) (node (lf 88521357615247) (lf 114912858316945) (lf 10201464856) (lf 88521357615247)) (node (lf 129205167055019) (lf 4501428942933745811482) (lf 14630469686) (lf 129205167055019)) (node (lf 279253416822489110) (lf 4501501009324950700106) (lf 14630649946) (lf 279253416822489110)))) (node (node (node (lf 1630351) (lf 103916399648923) (lf 7584211023) (lf 16241279088)) (node (lf 48930482233367) (lf 15638077641) (lf 3309875) (lf 48930482233367)) (node (lf 88521357631633) (lf 14564368595) (lf 10603487262) (lf 88521357631633)) (node (lf 61026184060943) (lf 6376087639) (lf 12483264570) (lf 61026184060943))) (node (node (lf 112710479126669) (lf 103916332548268) (lf 134156727894226) (lf 112710479126669)) (node (lf 50031738740763) (lf 1679437) (lf 86871082516496) (lf 50031738740763)) (node (lf 1876141) (lf 423386199232135190) (lf 10604216350) (lf 1876141)) (node (lf 97318524526737) (lf 63229100089443) (lf 15435874371) (lf 97318524526737))) (node (node (lf 13892968591) (lf 292768064666468384) (lf 8389615723) (lf 13892968591)) (node (lf 8117414157133615939732) (lf 4058707078016750108686) (lf 86871619387416) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 14564384981) (lf 15369355310) (lf 15637815465)) (node (lf 12416622771) (lf 495453140528185382) (lf 14362124374) (lf 12416622771))) (node (node (lf 117108525703317) (lf 56630687948871) (lf 1007679) (lf 117108525703317)) (node (lf 87971601793166) (lf 14027432081) (lf 86871887822876) (lf 87971601793166)) (node (lf 1417261) (lf 121510733373595) (lf 15704342582) (lf 1417261)) (node (lf 66524816023607) (lf 130307900334283) (lf 15436914790) (lf 66524816023607)))) (node (node (node (lf 891803995751956616) (lf 103366643761306) (lf 7449960495) (lf 16241361010)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 3342663) (lf 6789122479188201341064)) (node (lf 10805829777) (lf 14832836821) (lf 10603724830) (lf 10805829777)) (node (lf 4058562945234340462606) (lf 6376054815) (lf 14630469696) (lf 4058562945234340462606))) (node (node (lf 25840603766799) (lf 4362592303) (lf 1099011914909499570) (lf 25840603766799)) (node (lf 120409073901723) (lf 13758980237) (lf 9664200720) (lf 120409073901723)) (node (lf 30239724216359) (lf 118211661586583) (lf 548899) (lf 30239724216359)) (node (lf 1466419) (lf 133606435250403) (lf 983107) (lf 1466419))) (node (node (lf 114908697059469) (lf 614467) (lf 8255332443) (lf 114908697059469)) (node (lf 52229017165851) (lf 114363102478534) (lf 10201071640) (lf 52229017165851)) (node (lf 32438747504683) (lf 119311441666201) (lf 133052584837166) (lf 32438747504683)) (node (lf 12685090997) (lf 127558852591782) (lf 14362214486) (lf 12685090997))) (node (node (lf 1237015) (lf 13893181639) (lf 67077592039486) (lf 1237015)) (node (lf 18144022470681) (lf 63228026216531) (lf 10469507100) (lf 18144022470681)) (node (lf 11611234445) (lf 120960977551514) (lf 1015862) (lf 11611234445)) (node (lf 66524816023593) (lf 129758144512170) (lf 16242221170) (lf 66524816023593))))) (node (node (node (node (lf 1161964990027153418) (lf 1531963) (lf 68727060930667) (lf 133056342933606)) (node (lf 47832447049751) (lf 14430101703) (lf 3350935) (lf 47832447049751)) (node (lf 35736342749201) (lf 133605361377491) (lf 15369207836) (lf 35736342749201)) (node (lf 12684992653) (lf 14832853197) (lf 119859250413626) (lf 12684992653))) (node (node (lf 110511187435657) (lf 68723570860085) (lf 1990771) (lf 110511187435657)) (node (lf 7969822190145161560200) (lf 129206509478091) (lf 3162467) (lf 7969822190145161560200)) (node (lf 417827) (lf 9003002018649834406036) (lf 10604027934) (lf 417827)) (node (lf 1450033) (lf 14832771233) (lf 16241279040) (lf 1450033))) (node (node (lf 11745239183) (lf 4228309023) (lf 134706483601589) (lf 11745239183)) (node (lf 1286173) (lf 14832738445) (lf 126453501706256) (lf 1286173)) (node (lf 1384489) (lf 118761685827734) (lf 102266258800686) (lf 1384489)) (node (lf 92487031319405306755432466) (lf 1876195) (lf 126457662455886) (lf 92487031319405306755432466))) (node (node (lf 7674638247921714299016) (lf 1745097) (lf 68727732084797) (lf 7674638247921714299016)) (node (lf 3468267126628559273998) (lf 1712209) (lf 15369175064) (lf 3468267126628559273998)) (node (lf 102816082665643) (lf 51133398278171) (lf 548918) (lf 102816082665643)) (node (lf 279253966913945638) (lf 66528037642281) (lf 15369715802) (lf 279253966913945638)))) (node (node (node (lf 1630345) (lf 4501284810151336165402) (lf 130307430383788) (lf 133056611369066)) (node (lf 14429708439) (lf 14564270279) (lf 3162411) (lf 14429708439)) (node (lf 35736342700049) (lf 133055538446547) (lf 133051376877596) (lf 35736342700049)) (node (lf 26941189349415) (lf 14832803997) (lf 12483166266) (lf 26941189349415))) (node (node (lf 5033287691) (lf 68723839311901) (lf 549502933931802674) (lf 5033287691)) (node (lf 50031738724379) (lf 128656686547147) (lf 3187075) (lf 50031738724379)) (node (lf 1482921) (lf 423386749323591750) (lf 10604118046) (lf 1482921)) (node (lf 62126769446957) (lf 1712289) (lf 14362001475) (lf 62126769446957))) (node (node (lf 113811198713999) (lf 35737953509409) (lf 66528238829624) (lf 113811198713999)) (node (lf 121508719730843) (lf 4058707078566841499718) (lf 9664659472) (lf 121508719730843)) (node (lf 15637749927) (lf 66526426882121) (lf 117659421818926) (lf 15637749927)) (node (lf 3825639475) (lf 1892455) (lf 13825409102) (lf 3825639475))) (node (node (lf 1812127763) (lf 125358554317000) (lf 563017030879117372) (lf 1812127763)) (node (lf 87421577519247) (lf 14027448521) (lf 133051108442136) (lf 87421577519247)) (node (lf 102266259734699) (lf 4501428942383386017818) (lf 827446) (lf 102266259734699)) (node (lf 1515577) (lf 4501501009324950700074) (lf 133055537627226) (lf 1515577)))) (node (node (node (lf 1368215) (lf 102816351084699) (lf 7584210991) (lf 983152)) (node (lf 101715094462613) (lf 15638143177) (lf 3350935) (lf 101715094462613)) (node (lf 10805829789) (lf 14832804051) (lf 95668115193886) (lf 10805829789)) (node (lf 4058562945784431853606) (lf 6376087631) (lf 548928) (lf 4058562945784431853606))) (node (node (lf 112161729937549) (lf 103915929829532) (lf 134156727894194) (lf 112161729937549)) (node (lf 102815008792731) (lf 14027432139) (lf 95667175669776) (lf 102815008792731)) (node (lf 1876149) (lf 119311441748167) (lf 11677319203) (lf 1876149)) (node (lf 97318524493969) (lf 106993846205060452603936802) (lf 15704342595) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 292768064398032928) (lf 8389615707) (lf 113811198828687)) (node (lf 8117414157133615939724) (lf 114912858300615) (lf 95667712540696) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 119311441764505) (lf 126455514972206) (lf 15637881001)) (node (lf 12685058227) (lf 495452590436827174) (lf 15369683030) (lf 12685058227))) (node (node (lf 117110136316053) (lf 12027664488512367419458) (lf 909407) (lf 117110136316053)) (node (lf 87971601760398) (lf 14027399313) (lf 95667980976156) (lf 87971601760398)) (node (lf 4094009387) (lf 120410684874907) (lf 917558) (lf 4094009387)) (node (lf 66524279136297) (lf 130307900137643) (lf 15705350250) (lf 66524279136297)))) (node (node (node (lf 10268844169) (lf 102816283967642) (lf 7449927759) (lf 1015928)) (node (lf 7969714099905612644488) (lf 1663051) (lf 3244363) (lf 7969714099905612644488)) (node (lf 10805813401) (lf 16443449557) (lf 10603749406) (lf 10805813401)) (node (lf 96768768688294) (lf 6375989279) (lf 1876032) (lf 96768768688294))) (node (node (lf 43432789811215) (lf 4362592287) (lf 133605831098546) (lf 43432789811215)) (node (lf 102265185861787) (lf 14832771277) (lf 113259361976336) (lf 102265185861787)) (node (lf 56628540203047) (lf 118761685926086) (lf 14362001443) (lf 56628540203047)) (node (lf 32439284441139) (lf 128658297356515) (lf 1015875) (lf 32439284441139))) (node (node (lf 114908697043081) (lf 680003) (lf 8255332411) (lf 114908697043081)) (node (lf 52229017165847) (lf 936862535504150670) (lf 10201096216) (lf 52229017165847)) (node (lf 58827831877675) (lf 14564368537) (lf 11677925422) (lf 58827831877675)) (node (lf 12416622741) (lf 127008761233574) (lf 133055269191766) (lf 12416622741))) (node (node (lf 30238650343447) (lf 127008023060679) (lf 3162371) (lf 30238650343447)) (node (lf 18144022470673) (lf 102158438020455122562727954) (lf 10469531676) (lf 18144022470673)) (node (lf 15906218155) (lf 120410617757850) (lf 12482773050) (lf 15906218155)) (node (lf 66524816023577) (lf 129758144315562) (lf 1876088) (lf 66524816023577))))) (node (node (node (node (lf 1171593) (lf 67624059232283) (lf 130307900154029) (lf 15436021862)) (node (lf 10671562903) (lf 15503843527) (lf 3178785) (lf 10671562903)) (node (lf 18143888220177) (lf 119861130461395) (lf 126454307012636) (lf 18143888220177)) (node (lf 15906349229) (lf 14832853149) (lf 15369453626) (lf 15906349229))) (node (node (lf 900812294652559497) (lf 68723570860061) (lf 67627817787443) (lf 900812294652559497)) (node (lf 1269787) (lf 129207314784459) (lf 3309923) (lf 1269787)) (node (lf 811043) (lf 1761367) (lf 15369224222) (lf 811043)) (node (lf 35737416622097) (lf 1810593) (lf 983104) (lf 35737416622097))) (node (node (lf 13892722831) (lf 4228243487) (lf 134705476960436) (lf 13892722831)) (node (lf 86322065875085) (lf 15906480269) (lf 128652524994576) (lf 86322065875085)) (node (lf 3825541159) (lf 118211594469526) (lf 11677466670) (lf 3825541159)) (node (lf 133603213615283) (lf 1908965) (lf 128656685744206) (lf 133603213615283))) (node (node (lf 7674638256168252850316) (lf 1876169) (lf 563017031416119388) (lf 7674638256168252850316)) (node (lf 3468267126078467915790) (lf 62127843434513) (lf 126454038577176) (lf 3468267126078467915790)) (node (lf 129204361732267) (lf 4501428942933745877066) (lf 13825065014) (lf 129204361732267)) (node (lf 279253966913945622) (lf 128108407095464) (lf 126458467762266) (lf 279253966913945622)))) (node (node (node (lf 1237135) (lf 4501284809600976371738) (lf 7584211051) (lf 15704457322)) (node (lf 117658348617879) (lf 15638012103) (lf 3326251) (lf 117658348617879)) (node (lf 10625612834976674545680) (lf 5973385299) (lf 10469965852) (lf 10625612834976674545680)) (node (lf 26941189316623) (lf 14832738461) (lf 133053390143546) (lf 26941189316623))) (node (node (lf 2885902347) (lf 103916399665309) (lf 549502383035138098) (lf 2885902347)) (node (lf 32437673615379) (lf 128657491853515) (lf 83572547584016) (lf 32437673615379)) (node (lf 1876137) (lf 423386749323591702) (lf 133051511095326) (lf 1876137)) (node (lf 62126769446953) (lf 120960776274080) (lf 14630469699) (lf 62126769446953))) (node (node (lf 11745353871) (lf 292768064666533936) (lf 66527433523256) (lf 11745353871)) (node (lf 121506572181645) (lf 4058707078566841499662) (lf 9664692240) (lf 121506572181645)) (node (lf 12416589993) (lf 66526426882073) (lf 119858445107246) (lf 12416589993)) (node (lf 4094107701) (lf 495453140528414790) (lf 13825441870) (lf 4094107701))) (node (node (lf 3422773267) (lf 1630279) (lf 1007727) (lf 3422773267)) (node (lf 720663361889681550) (lf 114912858284177) (lf 10201530392) (lf 720663361889681550)) (node (lf 128654538801323) (lf 121510733439179) (lf 1876022) (lf 128654538801323)) (node (lf 66524279136309) (lf 4501501009324950503466) (lf 14630715482) (lf 66524279136309)))) (node (node (node (lf 1630359) (lf 103366643826858) (lf 7449960551) (lf 1015920)) (node (lf 119307280490633) (lf 14564270217) (lf 3227973) (lf 119307280490633)) (node (lf 88521357598865) (lf 16443416787) (lf 10603642910) (lf 88521357598865)) (node (lf 4058562945784431853582) (lf 6376087583) (lf 13825065024) (lf 4058562945784431853582))) (node (node (lf 112161730035853) (lf 4362592315) (lf 134156727763122) (lf 112161730035853)) (node (lf 120407194837147) (lf 14832738507) (lf 9664118800) (lf 120407194837147)) (node (lf 125356406571176) (lf 119311441748119) (lf 442403) (lf 125356406571176)) (node (lf 97318457409704) (lf 106994141352965631956762658) (lf 917571) (lf 97318457409704))) (node (node (lf 1187857) (lf 292766964886405152) (lf 8389615675) (lf 1187857)) (node (lf 8117414157133615890572) (lf 114912858300559) (lf 10200989720) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 14564384969) (lf 128654538260526) (lf 15637749897)) (node (lf 12148170901) (lf 127558852821190) (lf 126458199326806) (lf 12148170901))) (node (node (lf 116560313385109) (lf 118211393167559) (lf 909375) (lf 116560313385109)) (node (lf 87421510402190) (lf 941365585509941392) (lf 10469425180) (lf 87421510402190)) (node (lf 11879686315) (lf 120960977617098) (lf 16241279030) (lf 11879686315)) (node (lf 66524279136281) (lf 129207851638955) (lf 1876080) (lf 66524279136281)))) (node (node (node (lf 11342585993) (lf 1548349) (lf 7449927727) (lf 11342585993)) (node (lf 7969822190145161576596) (lf 58829979639883) (lf 3342675) (lf 7969822190145161576596)) (node (lf 10805813393) (lf 16443482325) (lf 113260301500446) (lf 10805813393)) (node (lf 96768768688270) (lf 14832836817) (lf 15435874368) (lf 96768768688270))) (node (node (lf 43433863553039) (lf 4228341815) (lf 2007157) (lf 43433863553039)) (node (lf 119857371906203) (lf 15906513101) (lf 117657408552976) (lf 119857371906203)) (node (lf 11745435815) (lf 972895731106496662) (lf 14630469667) (lf 11745435815)) (node (lf 32439284424723) (lf 133056343867619) (lf 117661569302606) (lf 32439284424723))) (node (node (lf 114910844559501) (lf 811075) (lf 8255266907) (lf 114910844559501)) (node (lf 17044242358287) (lf 114363102478478) (lf 113259898847256) (lf 17044242358287)) (node (lf 32438747488267) (lf 14564270233) (lf 11677958190) (lf 32438747488267)) (node (lf 16443187381) (lf 1908841) (lf 14362280022) (lf 16443187381))) (node (node (lf 47830836387863) (lf 14430052551) (lf 3187075) (lf 47830836387863)) (node (lf 35736342749213) (lf 120410953392339) (lf 113260167282716) (lf 35736342749213)) (node (lf 12685025453) (lf 1810525) (lf 12482797626) (lf 12685025453)) (node (lf 12416614568) (lf 1062978719843958954) (lf 1876092) (lf 12416614568))))) (node (node (node (node (lf 1237129) (lf 4501284810151336230954) (lf 130307833233612) (lf 15436054630)) (node (lf 118208171548823) (lf 15503909063) (lf 3178789) (lf 118208171548823)) (node (lf 35736342732825) (lf 133055269994707) (lf 128653330300956) (lf 35736342732825)) (node (lf 15906218125) (lf 121510733455517) (lf 126456320278586) (lf 15906218125))) (node (node (lf 1812062219) (lf 68723839311925) (lf 549502933931933778) (lf 1812062219)) (node (lf 32437673631771) (lf 129207314800843) (lf 3342691) (lf 32437673631771)) (node (lf 10773348927599370633250) (lf 52232775721031) (lf 126454441230366) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 1777873) (lf 1015872) (lf 62126769446959))) (node (node (lf 96217938927759) (lf 35738356162593) (lf 66528238960728) (lf 96217938927759)) (node (lf 103914386186389) (lf 8707854109071898132620) (lf 9664593936) (lf 103914386186389)) (node (lf 11879653543) (lf 1777753) (lf 11677491246) (lf 11879653543)) (node (lf 12483723443) (lf 1941733) (lf 13825343566) (lf 12483723443))) (node (node (lf 7674638256168252850312) (lf 1745101) (lf 563017031416119356) (lf 7674638256168252850312)) (node (lf 88521357615255) (lf 14027448525) (lf 128653061865496) (lf 88521357615255)) (node (lf 129205167038635) (lf 4501428942933745877018) (lf 14362001462) (lf 129205167038635)) (node (lf 279253966913847318) (lf 1925227) (lf 128657491050586) (lf 279253966913847318)))) (node (node (node (lf 1368207) (lf 103916399648939) (lf 7584211047) (lf 15704490090)) (node (lf 1253401) (lf 14564335817) (lf 3162419) (lf 1253401)) (node (lf 88521357631641) (lf 6241853525) (lf 10469998620) (lf 88521357631641)) (node (lf 61026184060967) (lf 995415378645057692) (lf 12483231802) (lf 61026184060967))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 133605898215603) (lf 95118293082253)) (node (lf 32437673615371) (lf 128657491869899) (lf 85771570872336) (lf 32437673615371)) (node (lf 1482925) (lf 423386749323493398) (lf 10604183582) (lf 1482925)) (node (lf 62126769446929) (lf 1859683) (lf 827459) (lf 62126769446929))) (node (node (lf 13892837519) (lf 292768064666533920) (lf 8389615731) (lf 13892837519)) (node (lf 8117288054694580748428) (lf 4058707078566841466894) (lf 85772107743256) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 12691760790363645214744) (lf 11677769774) (lf 11879653513)) (node (lf 7852236853) (lf 495453140528414758) (lf 119861129461846) (lf 7852236853))) (node (node (lf 5570256915) (lf 56630151028807) (lf 1007711) (lf 5570256915)) (node (lf 87971601793174) (lf 14027448465) (lf 10201563160) (lf 87971601793174)) (node (lf 128655344107691) (lf 121510733439131) (lf 15435874358) (lf 128655344107691)) (node (lf 35737953558553) (lf 4501501008774590709802) (lf 14630748250) (lf 35737953558553)))) (node (node (node (lf 1630375) (lf 103366643826842) (lf 7449960527) (lf 16241328242)) (node (lf 119309428007061) (lf 15638012041) (lf 3293509) (lf 119309428007061)) (node (lf 10805829785) (lf 14295916693) (lf 102265185058846) (lf 10805829785)) (node (lf 4058562945784431820814) (lf 6376054863) (lf 14362001472) (lf 4058562945784431820814))) (node (node (lf 1171471) (lf 4362592311) (lf 1099011914909499570) (lf 1171471)) (node (lf 120409073885339) (lf 15906480331) (lf 102264245534736) (lf 120409073885339)) (node (lf 1368103) (lf 119311441649815) (lf 524323) (lf 1368103)) (node (lf 97318323159184) (lf 106994141370980030466244642) (lf 16241279043) (lf 97318323159184))) (node (node (lf 97316511015053) (lf 581699) (lf 8255332459) (lf 97316511015053)) (node (lf 1302559) (lf 113813078204559) (lf 102264782405656) (lf 1302559)) (node (lf 1400875) (lf 14564384921) (lf 11677859886) (lf 1400875)) (node (lf 16443154611) (lf 127558852821158) (lf 128657222615126) (lf 16443154611))) (node (node (lf 116560313417877) (lf 127007486189767) (lf 778303) (lf 116560313417877)) (node (lf 1318945) (lf 1728595) (lf 102265050841116) (lf 1318945)) (node (lf 12684992683) (lf 120960977617050) (lf 983094) (lf 12684992683)) (node (lf 66524816023605) (lf 129758144512202) (lf 16241279077) (lf 66524816023605)))) (node (node (node (lf 13490069641) (lf 35738222026781) (lf 7449731119) (lf 13490069641)) (node (lf 7969822186296669536392) (lf 99740291233316286277107722) (lf 3342681) (lf 7969822186296669536392)) (node (lf 10805780625) (lf 14832803989) (lf 117658348077086) (lf 10805780625)) (node (lf 96768768655502) (lf 1810649) (lf 15704342592) (lf 96768768655502))) (node (node (lf 43433863667727) (lf 4228341791) (lf 68727597867123) (lf 43433863667727)) (node (lf 119859250954395) (lf 14027432077) (lf 119856431841296) (lf 119859250954395)) (node (lf 127005338443943) (lf 118761685926038) (lf 16241279011) (lf 127005338443943)) (node (lf 63225878470707) (lf 133056612303075) (lf 119860592590926) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 11953940565911115726914) (lf 8255266875) (lf 6493974569610265067656)) (node (lf 3468267126628559306774) (lf 114363102445710) (lf 117657945423896) (lf 3468267126628559306774)) (node (lf 58827831894059) (lf 977398781112287384) (lf 12482723894) (lf 58827831894059)) (node (lf 12685058197) (lf 66528037642343) (lf 14362312790) (lf 12685058197))) (node (node (lf 47832447000599) (lf 15503794375) (lf 3293443) (lf 47832447000599)) (node (lf 18144022437905) (lf 133605092925651) (lf 117658213859356) (lf 18144022437905)) (node (lf 11879686285) (lf 68725718605853) (lf 113262180548666) (lf 11879686285)) (node (lf 12416614552) (lf 129207784521898) (lf 128658296356966) (lf 12416614552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151230ec3030675 0x12e230fc1a9035e 0x187e30f84b3034e 0x188620784110b85) (w 0x104c2a9804b0985 0xa3c1354623881e 0xb8414482dc8c4b 0x18a604483428c4f)) (q (w 0x18ae30084130aa5 0x18ac207841d0aad 0x18b601c81948c57 0xf4a317c1a504a5) (w 0xba416e43d38276 0x18ce05282168c63 0x112231ac1af04a5 0xee41ea463783e2))) (q (q (w 0x18ee00683428c73 0xd64135463d85be 0x111e1ef84468c7f 0x190611c82370a81) (w 0x38a321c1fb04a5 0x3c16f46458476 0x192620784788c8f 0x192e11b81f103c5)) (q (w 0xb82326c137079d 0xa9c1ba464f801a 0x194e0a583e48ca3 0x189232ac30306e9) (w 0x195e16f86258566 0xba617482ed04d5 0x682176c26d0655 0x69c129465982d2)))) (q (q (q (w 0x197610f85088cb7 0x197e28981690a2d 0x19862b082430a31 0x198e22e845f0b05) (w 0x199611a82370abd 0x199e20684150c01 0xb82334c0b101c1 0x57c0ca46578cae)) (q (w 0x8e411a85428cd7 0x19be0a083d88cdb 0x3ca338c2ef05bd 0x12ac24746738232) (w 0x70609381c1090e 0x1112247c2210499 0x88c233467583ba 0xf7c1e842238882))) (q (q (w 0x19e61ef844c8cef 0x93a319c21d0c65 0xc44312467b8442 0x19fe04380f28cfb) (w 0x1a0607780870acd 0x1592341c05301e1 0x942342c54100a6 0xe442904687846a)) (q (w 0x1a2e11e85168d13 0x1a362c184530b21 0xb62347c2eb04d5 0xe0c34746918502) (w 0x18fe1a9863e8d1f 0x1a4e2a680530b7d 0x1a561c983970b9d 0x165434bc2e704d5))))) (q (q (q (q (w 0xe642ef46998b36 0xe642de469b8a62 0xe642cb469d8a3a 0xe5c28f469f8a32) (w 0x15a234ec69d0736 0x178a350c5670722 0x1772351c5d30722 0x165c352c56703e2)) (q (w 0x1aa62e981348d4f 0x1472355c5fd0269 0x1222356c52b0822 0x1452241c1270906) (w 0xf242194489846e 0x2e407a46af8786 0x1ace12085448d63 0x3d235ac16907f5))) (q (q (w 0xee41fc46b780a6 0x1aee14082de8d73 0x152a35ec2f906cd 0x174a35fc5130732) (w 0x179a360c5250732 0x198e331858908c2 0x1b0e2a4839b0a25 0x173a344c6890a3d)) (q (w 0x1a263448399072a 0x1b16295840d0a51 0x1b1e110821f0a1d 0x1682364c44f08f1) (w 0x1572365c5a507be 0x1652366c4f30456 0x1b462a286cf883e 0x1b4e28c82390a25)))) (q (q (q (w 0x1b4c11d82450a89 0x14bc1ca85ec8da7 0x14bc1cd85ca8dab 0x14bc1cc85dc8daf) (w 0x14b41d885288db3 0x1b760ea80768db7 0x10c236fc389019d 0x65a370c3c30792)) (q (w 0x103c30446e3848a 0x10642ab46e5882a 0x10342aa46e78c12 0x112a373c6e70826) (w 0xa1416f46e9887e 0x1bb6115824e8dd7 0x7fe100812b03fd 0x822100c4770c5d))) (q (q (w 0x4bc0fe46ef837e 0xa0c00c46f18252 0x15a409d85e48de7 0x1bde20184648deb) (w 0x85237cc1bf0851 0x76410b46fb8372 0x2e407846fd83a2 0x1c060ab81988dff)) (q (w 0xc24384ab08f5 0xf742244703824e 0x2e402084be8e0b 0x1c2621f852e8e0f) (w 0x11bc215832903c9 0x31c04c432988ee 0x18340f8859e8e17 0x1c2638485308e1b)))))) (q (q (q (q (q (w 0xa387c1a50329 0x7a223dc47d08f6 0x100c235447d8372 0x1c4e00a82de8e23) (w 0x79a38ac43f0855 0x7bc0f3471783ea 0x5be0ba816e8e33 0x19ea38dc1a304a1)) (q (w 0x874127471d88ee 0x1c8609b81e68e3f 0x1c8e0f781f109d9 0x1c962a081f10a89) (w 0x112a393c0b906ed 0xf0c1de472983ea 0x1cae02780f2877b 0xca2396c2a705c1))) (q (q (w 0x4ec0cb4329887e 0x1cc60f882528e5f 0x1cce23b821f049d 0x146239ac1bf03c5) (w 0x6fc216473783e2 0x1ce603d81e4885b 0x5f40ce473b83ea 0x51c0ce473d82ee)) (q (w 0x1d0618083748e7f 0x1a3a3a1c43f0b99 0xa9c1bd468f8702 0x1d1e1ee844c8e8b) (w 0x18d238fc71f042d 0x14c2a2463588ee 0x69426347498d3e 0x6240d3874b8aae)))) (q (q (q (w 0x1d2e30f874a8e9b 0x65a3a7c43d0891 0x14c02487490c3e 0x1a7c23b8473006e) (w 0x16842cb83970b2a 0x1d461d582de8e93 0x1d24009801701e6 0xe5c2ca869f026e)) (q (w 0x7d42d247498b2e 0x1d5600980f48ea7 0xd441354757809e 0x1d661a2833f04ea) (w 0xd1418886250c8d 0x4c3a480170686 0xdcc07a46258b36 0xe4c28c85990c8f))) (q (q (w 0x18942ca475b8736 0x4c00b83450eb6 0x3c1708749001e 0xea40794625802e) (w 0x18942ca839b0a32 0x3c00980170686 0xea407746258e92 0x1d6e14082e08e93)) (q (w 0x1d762ca82eb0d31 0x9aa3afc38306f1 0xe0c1ba47618706 0x1d9611284f88ec7) (w 0xd123b3c3df0891 0x9aa3b4c013002e 0x13c2ca476b8632 0x1dbe1d580f28edb))))) (q (q (q (q (w 0x1dc62ca875d05bd 0xd0a3b9c12f036d 0x19f41a1477586a2 0xd441aa826a8cfb) (w 0x1de60fa85608eef 0x1a7c3bdc2830689 0x1d423bec3730172 0x165c28c80f30506)) (q (w 0x1df42cc8391072a 0x3cc08980be8efb 0x1dfe2cc83950a32 0xd343bc86790b39) (w 0x168416f84d9050a 0x165c1d581170b4a 0x1a7a3c0c0f30ef6 0xdcc15087810eb2))) (q (q (w 0x1df62cd877d0efe 0x3cc1d48373067d 0xe5c28c85990b2e 0x1df42ca839b0726) (w 0x1dfe07a85188efb 0x1bca3c0c77d0736 0xa0c1358343052a 0x1d64150859b05fa)) (q (w 0x165415086250b36 0x3d434f46f38f02 0x1dfa379c77d0de6 0x1df43798599072a) (w 0x1bcc027869e8de7 0xe5402785188efb 0xd0c3bb82a10b32 0x1bcc16b859b0efa)))) (q (q (q (w 0xd0c1b9874885af 0x16641cd8519068a 0x16541cb85970726 0x1ba42d342d785ae) (w 0x1dfe15a83768efb 0xb5e379801105ad 0x13642d287790ef9 0x168c1a1834706ae)) (q (w 0xb82379c3450606 0x1e062ca877d8eda 0x1bcc2cb869f072e 0xb5c3be46f385ae) (w 0xe5428c83930b2a 0x9aa379c6f30b32 0x4416e477d8626 0x1e1637982d70f07))) (q (q (w 0x11223c3c2d706e9 0x169c26c843f0ef2 0x168c36581170b4a 0x1e1c1998303075a) (w 0xe6c28c82870b3a 0xe5c2cb86f30b32 0x1d82365c7850b2a 0x9f436587798702)) (q (w 0x1e142ca83970b2e 0x1b2e2cc86f30b36 0xb723c2c3a501dd 0x16541ca85190eda) (w 0xb5e16b86cb0726 0x1bcc16b80110edd 0xb9c17e87588d97 0xe6c2cc85950eba))))))) (q (q (q (q (q (q (w 0x1b2c28c869f072a 0x146216bc2d70b36 0x4ec1e746cb8116 0x1e1e1d280f08de7) (w 0xb6a215c1bf0855 0xd443bb86990542 0x3400a833b06aa 0xcea16dc5950b36)) (q (w 0xe6c16d469985a6 0xb6e16b808b0a32 0x1dc23c4c3ab01e1 0x22c28c800d0736) (w 0xb5c16d833905fa 0x16641ca86ca85b7 0xfa216dc2d705b6 0x16741ed86cb875e))) (q (q (w 0xd340fa84030cf2 0x11bc2d085a50b4e 0x167c14d862508e6 0x158404284d9054e) (w 0x166400a83970b2a 0xb6c34f85970722 0x11bc235462585ae 0x1e263c482de8ee3)) (q (w 0xe5c31280150f01 0xb5c16d869f0b2e 0xb6e175869685af 0x178a312c05305c1) (w 0x1c0a34bc5c10726 0x1bca0ddc1bb037a 0xe4c2f641bd87be 0x11cc0de469f8b96)))) (q (q (q (w 0x15a41c985648de7 0x13741c984e08f03 0x1e361d784328f17 0x1a542df83910b79) (w 0x174c1cb85c08f1f 0x12f41cb84ba8ba7 0x15241cb854a8f23 0x17641cb85c68f27)) (q (w 0x1e5e23b82528f2b 0x1e662ea83910bc9 0x1e6e2a583910a99 0x1e7626f839109c1) (w 0x1e7e2ec83910bd1 0xcfa1ddc3c30775 0x18fc31447a18606 0x1e8e18e84308c53))) (q (q (w 0x1a1a3d2c30106ee 0xa9c16c47a7843e 0x9c42a482db0f53 0x9b42a883b90aa6) (w 0x1dfe3bf837a8f57 0x1eb61cc807d01bd 0x1ebe148828907b1 0x85a3d8c2ab06e9)) (q (w 0x190423c47b38172 0x103420183e88f6b 0x8fc06f47b788a2 0xd6c13547b98162) (w 0x2a41b447bb86ba 0xfba3dec45d053a 0xec07047bf853a 0x8fc05380de8f83))))) (q (q (q (q (w 0x9ac17e82a88f87 0x1a400280648f8b 0x1f2614083448f8f 0xb6239fc73f0341) (w 0xa6c1b547838f06 0x116426382ef05ba 0x11e405282f90826 0x116407080370072)) (q (w 0x26a3e5c23b014a 0xe9c1d580710016 0xb7417084f305b6 0xdac1b3829b06fe) (w 0x37c01b84d300f2 0x15442ae80e10f5a 0x29417c84590f96 0x18ac23c47ad8476))) (q (q (w 0x18c615086308f97 0x15323e6c0b501e1 0x113c22985590606 0x12941db83cc8f9f) (w 0x20c06f44a58942 0x9c419747d18486 0x1ce039809e8fa7 0xf5a3eac45508f1)) (q (w 0x1f661ea87d7802e 0x102c3edc12907ca 0x1f7e13383b90fbb 0xf323f0c4470aad) (w 0x155c31587e387be 0x90c39c47e58aa6 0x1f9e0fa844c8e73 0x15123f4c45308f1)))) (q (q (q (w 0xebc3f247eb8f6a 0xf323f7c4310fdb 0x1f842a947f1875e 0x1fce08b86d28fc3) (w 0x1fd611280ab0411 0x1fde19d8015067d 0x22c1a2826d0fc9 0x15040fa87390a26)) (q (w 0xebc2ad835309a6 0xc6c21a81b90862 0x114c3f543538fee 0x15341a9879b0e73) (w 0x1dec141864e86a7 0x157431583528ff3 0x1fee31587ea86a7 0xe041ba47fd88a6))) (q (q (w 0x1c94224435386a6 0x10f42ad855707be 0xd4c1f887ff8862 0xd3439443538aa6) (w 0x200600a80f487e3 0xd4a401c21302d5 0x15721a9c5510fbe 0x15241c987df8ffa)) (q (w 0x9ac15b82bd0f06 0x1532402c3530aa2 0xb0415b880506ea 0x20162a8835304d6) (w 0x10c421d81d70889 0x2014404c3b9100f 0x1e0a1a9c55106a6 0x9c41954805857a)))))) (q (q (q (q (q (w 0x2036195854a9017 0x134a3f3c7e70a81 0xe4c3fd480f823e 0x1f3c2a687830a92) (w 0x129424b47cf8606 0x202c1a5834904be 0x1e0c2a4879304e2 0xaf42ae87cf0a96)) (q (w 0x14cc2a382b1056e 0xbdc1f384230a9e 0x155c1ef862b06a6 0xd9224bc5530ab6) (w 0x1ce42ae44a58536 0xc0417f854d0f36 0x1544315849704d6 0x47c259449786a6))) (q (q (w 0x153e14d82ca8a67 0xde239cc04101e5 0xb0420283ff1006 0xee4180826b056e) (w 0x97e24a825e8f9f 0xf6a24ac28507b5 0xd4a329c3d50ca6 0x194c1438361060a)) (q (w 0x1fee24b85510772 0xee43fd82670fb9 0x1f5a3eec4970aa2 0x10cc222812b07ca) (w 0x1f742a683010f9e 0xee41a985510ca6 0x1ec06f4353892e 0xb6c1518782892f)))) (q (q (q (w 0xa943b147cf84d6 0x1f5e0fd84d28ec7 0x1f9a3eec7e50ab5 0x154c2ab855b07be) (w 0x1fdc1a3835709a6 0x152413883cc8fcf 0x156c1ef862b0f9e 0x201c1d785530aae)) (q (w 0x1f9e3f3854b0aa2 0x7ec3fdc107049d 0x202e04587389007 0x1fda191c0710645) (w 0x204e3c9881186a2 0x3c240ac1070e65 0x2cc40bc0ef001a 0x206e042872a9033))) (q (q (w 0xaa41fb410f821e 0x152413887ee903b 0x1fbe2a983810ca2 0x1f7c2a6855b0fce) (w 0x14cc1d6481f8a96 0xb2a299c2e305ca 0x93a410c5530836 0x4640fd86cd0da6)) (q (w 0x12cc26980f7023a 0xb8c1728533075a 0x9c42ab85451042 0x2e433645338aa6) (w 0x14cc2a448218da6 0xc741ba86510536 0x15342ad87e7103e 0x1fba299c54b0fbe))))) (q (q (q (q (w 0x1f9c2a585330636 0x20443ef854d0ab6 0xe0432845338fce 0x20443f7c79b0fbf) (w 0x14ce3f385331026 0xddc10987db02d5 0xc7432982850552 0x154421d843104ce)) (q (w 0xee41fb8551100e 0x14ce1a985330d72 0x15123edc2810675 0x7bc12947e78c82) (w 0x114c3cd87ca9027 0x207e3f3855d0a9a 0x111233ac3c90ce9 0x188c31044458792))) (q (q (w 0xf961e283e48c47 0x101a205c3c70815 0xf1c2044407878e 0x88e22a82228813) (w 0x58214fc259053d 0x48c0e141218242 0x70e12d82fa82c3 0xed2139c25704e5)) (q (w 0x4941d942fb824a 0x49609283b68767 0x123a1dac3950f71 0x48c0e04235846a) (w 0xede121873a8383 0xd9239dc24303c9 0xe6c3e047b988a6 0x11fe23f80028f83)))) (q (q (q (w 0x49a001c4810005 0x12ac2514127890e 0x121e255848a8903 0x11fa12fc4a904bd) (w 0x124c246447f8942 0xe24980028917 0xeca17dc25d05f5 0x97409243b384ba)) (q (w 0xbee1e082fa824b 0x4921d9c3c10765 0xf0c1df41258782 0xf061cc87d0877f) (w 0x9ac17f8301103d 0xb72246c5510a66 0xb9c1518493809e 0xe4c1ca85490a26))) (q (q (w 0x128e13682d88943 0x12342ae84a10ff9 0xebc3ee44a18a9a 0xfdc3d582a507ee) (w 0x128418182a50a96 0x1234133853306a6 0xaa41428652891b 0xc12250c26b0602)) (q (w 0xa9432984a9850e 0x14cc2a884a104ce 0x12341a983b907ee 0x12863f984d2891b) (w 0x12342a983bb0ffd 0xbfc3cd87ea8957 0x10542a6845d0956 0x9ac24685550aa6)))))))) (q (q (q (q (q (q (q (w 0x1b1c10444ab8aa2 0x1afc05c80b50a86 0x1fdc2a2864108f2 0x6e418d855d08a2) (w 0x1e9421d8431014a 0x154413584ab0602 0x15542a984150776 0x5dc0b644ab891a)) (q (w 0xd9a3e8c21b042e 0x1a1a319c4690c66 0x11fc24847dd8442 0x13c14182de88ff) (w 0xe542a4851305ce 0x1f9c23c83930f36 0x154c20a854d08ba 0x1246255848d0aaa))) (q (q (w 0x11e23fec0830659 0xb9c1bc87931042 0x1ffe2a283830566 0x11e240fc2a10f05) (w 0x1ffc320881f0f26 0x157440384510606 0x12ac13384910a8a 0x154c20a83bb0aa2)) (q (w 0x342248c48d0aaa 0xc4c3d144ab8166 0x10cc18a843a8f47 0x1ffe041873a862b) (w 0x11e2410c29d0f6d 0x105c23c48238dce 0x209e15682d8904b 0x20a62aa87b70aad)))) (q (q (q (w 0xe4c17f87b10a99 0x1e6a415c5490f26 0x11aa416c30105fe 0x11441be838b0d9a) (w 0x1ed2417c55d0806 0x15142ae84510dce 0x1eda3dac48d0aaa 0xa141704831875e)) (q (w 0x187c36682509067 0x1554417882a906b 0xe043ed879a9057 0x20c4329482f8632) (w 0x1e6c1ba829b050a 0x15542ae84910aa2 0x1f6a41bc557091a 0x20ac417883706a2))) (q (q (w 0x15142ab87b5105a 0x15441358491091a 0x20ae00a80f2891b 0x9523dec37f0f79) (w 0x134c30f86cd03f6 0x1fce3f981190226 0x190a35dc04f0d75 0x474416c4d30c3e)) (q (w 0xc24e482f8236 0x12760fd844a8007 0xb323c6c1b90f19 0x20c07148378536) (w 0x88405b85429073 0x20ee376824f09e6 0x40427980b50a25 0x20ee0fd883b020e))))) (q (q (q (q (w 0xdd241ec4511045 0xb9c35d483f8566 0xe4c1ca85490a26 0x1e4a35dc54d0f36) (w 0xacc17383750606 0xa8424948418706 0xd12249c6bf0f26 0x1b0c0458843850e)) (q (w 0x124c18183750542 0x1ed435d83831082 0x109a246c491091a 0x1b3423444918762) (w 0x116435e44938a8a 0x15741be84928d77 0xe042a684590716 0x9ac2ae8559087e))) (q (q (w 0x1122249c48d0aa2 0x124c2ad46bd83ea 0x1ed61d784268927 0xcb2420c29d0f71) (w 0x134c289834d00fa 0x1aea422c11b0226 0x1aee08c85130152 0xdfc423c22b08d1)) (q (w 0x212e21f884988b2 0x11642a484110fd5 0x213624685590aae 0x212621f88490a89) (w 0x13c078484f8ab6 0x19b436988518166 0x1c94129466d8a8a 0x1c406848538a8a)))) (q (q (q (w 0x9440fd821d09a6 0x1eb608187ad04a6 0x21442a187250469 0x15742a287ad0a26) (w 0x19b41d682ef0966 0xbbc30f884f09e6 0x154413583ad109a 0x15642ae85570926)) (q (w 0x1282336c55b091a 0x187c12a825103f6 0x13cc366837f0d76 0x157433680f7108a) (w 0x15642ad82f90a8a 0x1512250c557091a 0x102a336c11b105a 0x1eb61ff86bb82f6))) (q (q (w 0xb4c1de882d87ee 0x144a422c33b0fb6 0x40c10e85430956 0x1c94129824d046a) (w 0x212c2798845062e 0xbbc259861f0c82 0x154413583ad109a 0x12842a585570926)) (q (w 0x12342ac855d0a8a 0x1fcc36944a18ab6 0x11e2255c0f70a8a 0x21162a487f38822) (w 0x12ac424882f09e5 0x15142ae84a101ee 0x155c24685590ab6 0x156422c87ea8943)))))) (q (q (q (q (q (w 0x128625086e7091a 0x1ba2255c10b04a5 0x156c2a2855d03f6 0x12841ad84d3068e) (w 0x12342ac855104d6 0x1fae15383788943 0xcaa417c43f088d 0x21142ab484b85ee)) (q (w 0x154a422c55d089e 0xefc41486530762 0xa6c414c2d30aaa 0x15642a883750ca2) (w 0x213e00a82e0909b 0x1dbe1b9804f0ede 0x1dbc289810310a5 0xa6c153882890a3))) (q (q (w 0x11e2414c5590aa2 0x21441bc4853881a 0x12cc30f884d1052 0x15142ab884505de) (w 0x12342ac87e70aba 0x153424983ad0ab6 0xbf43fb48298942 0x21363f98556908b)) (q (w 0x1234428c559089e 0x113c328882290ab 0x21661b9878290af 0x21641bc82a71045) (w 0xeac42a854910ae 0x124c2ae844f1052 0x12842a6848d0ab2 0x116c23c48298fce)))) (q (q (q (w 0x151441d855c90ab 0xc441ad84d306ee 0x12842a687e71052 0x156c249855104d6) (w 0x19fe08b867e8943 0x13c3f3c08b01e5 0x44c42484f29053 0x1524289855d1052)) (q (w 0x15343cd8393072a 0x20a60fd86348f37 0x1554366840308cd 0x11bc1bb87ef016a) (w 0x1e4c35f855d0a8a 0xeb43b780f08fdf 0x2164400476f809e 0x13c3b783ab05be))) (q (q (w 0x1afc3c9843f0fde 0x1e6c422855d0aae 0x1c4c079476f8ab2 0x13c1d383a90f37) (w 0x1dbc1a886bf0f26 0x1544135848d0942 0xb2a249c55b0926 0x12aa250c417053a)) (q (w 0xbe42a544ab83f6 0xa6c05283788d7f 0x1fbe153882c8edf 0x19b608e80f70cd9) (w 0xd12416c07501a9 0xa1c329483b8022 0x212622c8478908b 0xd9242bc087067d))))) (q (q (q (q (w 0xc2419d485b85ee 0x217e043834290bb 0xf62430c3b907ed 0x9fc31c486384f6) (w 0x219e02080f090cb 0xb3c165802b053d 0xa7e18187f68057 0x14ca425c84b1011)) (q (w 0x14ce2a8880904c6 0x20da434c43f0ded 0x2e407a8379006e 0x5ec130840a906f) (w 0xee443083ff06a6 0x21ae13f83da86a7 0x20723a3c74707b1 0x21b61dc8861056a))) (q (q (w 0x20da437c2870685 0x74c0e4483788da 0x9aa438c21b0432 0x10940f2487384fa) (w 0x99c1838762884b 0x6b40fc823490eb 0x21e6210844890ef 0xd4c299829b10b5)) (q (w 0x20d641a85448a67 0x200e27986cd1005 0x13cc2a281091069 0x200c40748358966) (w 0x102a407c545106a 0x19b4407485b82ce 0xd4c1b68808901f 0xd1c22643538aa2)))) (q (q (q (w 0x21f6179883490f7 0x1f5e1ae87d710f5 0xa4c43dc2910759 0x2dc2a7837890ff) (w 0x1f5c1d682e310fa 0x21942a9827107be 0x11b42a5855b10fe 0x155c24684550a86)) (q (w 0x156422885550a8a 0x1574229854d089e 0x1040334543909a 0x93407e81a30a26) (w 0x134c01187250dda 0x12342ae8803106a 0xe1436684f30742 0x216c1fb454f8a8a))) (q (q (w 0x153c2a1455387fe 0x1564229854d0ab6 0x155c2ae884d089e 0x155c407855a8a87) (w 0x21442ae45438a86 0x1f5e40783ac8e4b 0x201c136827b0fd9 0x156c2a883030c3a)) (q (w 0x1fb6246835504c6 0x10443f687e90a99 0x15742a187250aae 0x1c9615583788a87) (w 0xe1e1c4838704d5 0x205a3f6c00d01dd 0xb0435d480f816a 0x21ba35dc3f707fe))))))) (q (q (q (q (q (q (w 0x22c1a148358116 0xffc202816a909b 0xc1c1ba485187ee 0x21960e4821490b7) (w 0x21f613182670925 0x9aa43fc3b90fb1 0x114441248818576 0x4942408126904b)) (q (w 0x128e14d84a29107 0x446024811101e1 0x128e19584a306c9 0x1fbc35d826710b5) (w 0x1944188885a910b 0x221e14083d490b7 0x5aa444c2f90655 0xa0c31e488b82f6))) (q (q (w 0x221615388848c7b 0x128e2a582f90945 0x2176131827510b9 0x1e0a446c27705b1) (w 0x21641bc488f854e 0x120a42cc2a70ca2 0xb7a448c1ab035a 0x13c07a4893808a)) (q (w 0x225e1418342912b 0x1daa41ec83d0aa9 0x9e416f4899856a 0x227619982d89137) (w 0x1ee244fc2a305b1 0x9d441347b98536 0xad43be48a184c2 0x11e4299862a8efb)))) (q (q (q (w 0xc22299c55d08a6 0xa4c32948a38622 0xbe419648a587aa 0xa0435f836a914f) (w 0x116416e82df0536 0xbb617c82ec8d7f 0x9b414083631019 0x217a1b1c2df0d7e)) (q (w 0xa0425146bf8c7e 0x154443e82db0ce2 0x1f840228453068e 0xeb41a3855b087e) (w 0x4742a8887d05b6 0x209a251c5430a92 0x98414585338a66 0x15742518559091a))) (q (q (w 0x154443e82db075a 0x15342a18549023a 0x10fc1b187e08947 0x19c4145848d0ab2) (w 0x150c2a4887d05b6 0x1141a3855b0aa2 0xeb42ae854d0946 0x4742a8887d05b6)) (q (w 0x124a1b1c5430a92 0x11433886310516 0x21f416d83ad06c6 0x150c2a4811d0aa2) (w 0x128e13b87ca86c7 0x114c2a185490ce2 0x124c2a18549008a 0xd8c1c2854d071a))))) (q (q (q (q (w 0x129416c43638aba 0x18c603e88a6894b 0x1b2434882a30dcd 0x152443e82db0eee) (w 0xefa3e5c5510a86 0x98432982d90546 0x134a176c42305da 0x152c17687bb093a)) (q (w 0xb6c1a387e10f96 0x15442a1854910fa 0xbb62ad843f0a8a 0x152443e82db0949) (w 0x153422985510a86 0xbe4424862b04ee 0xe34249885d0a96 0x108c17683ad06fa))) (q (q (w 0x150c2a4887d05b6 0x134a176c54d0aa2 0x12342ad835d0956 0xdf41308532893b) (w 0x1d2c2a6849d075a 0x156424684b30a8a 0xb6c1b1855d05da 0x150c2a4855110fa)) (q (w 0xbb42ac848d0946 0x153422985430a92 0x156c2ab866d0aba 0xe1442c883c85db) (w 0x152443e82db05da 0xbb62ae85510a86 0x13cc2a6837f08d1 0xbb42a286cd089e)))) (q (q (q (w 0xd8e2ae855b087e 0x1aec24982770779 0x2164153838305b2 0x108c22783631046) (w 0x150c2a4887d05b6 0x1f921b1c55d0aa2 0xd4c3f783af0f56 0xd7440184d286a7)) (q (w 0xd8c2ac848d05da 0x1f5a249c55b0a8a 0x152443e82db071e 0x123413085510a86) (w 0x156c2ab83630ab2 0x1872176c49305da 0xd4c42c449d84ea 0x9842a8887d05b6))) (q (q (w 0xbb424e854b0ab6 0xd8c2ac848d0926 0xbb641185430a92 0x153442c83a50a9d) (w 0xbb422884530aaa 0xd8c2ac85570ab6 0x150c2a4887d05b6 0xda2176c55d0aa2)) (q (w 0xebc1e743538536 0x124e0ab83ea86c7 0x128e149815107c9 0x194a252c2b90065) (w 0xa9c2b844b38772 0x14ce22984510ad2 0x68c0d3819f0a81 0x152622e85708a87)))))) (q (q (q (q (q (w 0x15c22a7c08501e5 0x1006200840307f6 0x114c2af80b90ad1 0x55c0ca455588aa) (w 0x15761ab83428aaf 0x15742b383970fe5 0x13400885650c82 0x158404280f3009e)) (q (w 0xe9441b466d8ae6 0x15542af856901de 0xb943f9845508a6 0x15842bc85730c82) (w 0x1042b28397096a 0x1b36006804f009a 0x1a1620884130d09 0x12d23d5c1fb0aed))) (q (q (w 0x19b402084d50956 0x15dc2bc80e90aaa 0x15842b981a70472 0x443a483428cdb) (w 0x159c3368749801a 0x5a410d466d8d9a 0x19b402685408d9b 0x1f2e009819e8cdb)) (q (w 0x15e42bb81fb0469 0x15e23ebc08509aa 0x104c23c47e18456 0x1a842bc85730aaa) (w 0x22c3eb855f0172 0xf7c337856e8faf 0xd340fd844d07ba 0x15042b985670aee)))) (q (q (q (w 0x135404580150fae 0xb842b247d7810a 0x1f5e3eb85608fcb 0x1f9614d829d0fc9) (w 0xda43f9c37f0af1 0x13d42b485710fca 0x68405980b902d2 0x11dc2b086410cca)) (q (w 0x4c00a87d708e2 0x150a3ebc0a50cda 0x19b42b085730026 0xc4432b45438fae) (w 0x1f5e3bd82830686 0x19b425a85430ce5 0x13d4059855e8a87 0x22c3eb47e58fba))) (q (q (w 0x2e43ee855e9007 0x150c2b981af0af2 0x6bc128480d8ac2 0xd4c20048238456) (w 0x11ac201857102d2 0x8ac05f88230c82 0x155405280c30fe6 0x15842a185730af2)) (q (w 0x15e43f2880d0ad2 0x15842a18573035e 0x1e0440186a086a7 0x19b42b6880d06a6) (w 0x1006085856086a7 0x3cc200808509a9 0x19b42a1835301ee 0x7ec0d7825486a7))))) (q (q (q (q (w 0x15cc25a84f50456 0x46408985790aee 0x3dc07a808509aa 0x1584336835301e2) (w 0xd4e22a855e84ab 0x672200c4510e21 0x69c12845438e36 0xf6c1fa81a08aab)) (q (w 0xe2c135466d8282 0x74c10d46a1871a 0x1f8427a47118432 0x10442b947e1871a) (w 0x15bc33785408fcb 0xa2c149841b083e 0x106402885408fe7 0x203600783d89007))) (q (q (w 0x145431c86310ae9 0x15cc20786850ade 0xb6423982a70ad2 0x10342b946858aca) (w 0x195c34288238ae2 0xd741aa84d50ace 0xa2c14787f30aca 0xd1c2b682630526)) (q (w 0x159440182de8d0b 0x10c23f9c571082e 0x9aa18dc31b0622 0x200e1dc831b113e) (w 0x1eec2b3863109a9 0x11cc1a3856d0eee 0x103c2b788030aea 0x95428a86850ada)))) (q (q (q (w 0x15cc3f987a90ad2 0x1f963f285648c63 0x67a318c2670c62 0x227c3f248038086) (w 0x15b43f9863104d6 0x5a410c46318d0a 0x18c61d386308d0b 0xc6a3f9c3bd07fd)) (q (w 0xc4418248378772 0xa044448566907b 0x9b423983470ade 0x216600b81a09093) (w 0x212a42ec2850add 0x11cc1a3856d106e 0x15bc140856704da 0x212e3188573081e))) (q (q (w 0x18c42b9840f1091 0x216a424c84b0aea 0x212c4248569054e 0x15cc207856f0502) (w 0x1d82424c631073e 0x5bc0d0484b8632 0x105442e416f833e 0x18c631888490ae2)) (q (w 0x1f92424c2550a29 0x44c07846318c62 0xb7a42fc0b310bb 0xacc156487d80a6) (w 0xfe415b82a89113 0x15b409a48a987fe 0x22b600580609157 0x1eb2457c04b033d))))))))) (q (q (q (q (q (q (q (q (w 0x9aa3d6c8610772 0xee441b87d90526 0x3cc0088342906f 0x4fe09f819a9163) (w 0x22ce0ce800f0335 0x33c06881830065 0x2a41ca80e08307 0x22de23b824e916b)) (q (w 0xf6a449c2831125 0xc641bb48b9826e 0x4c1a1431984d6 0x22f639083da9177) (w 0x93a100c1ef0401 0x230623b88bf83de 0x5f40e9c1d30465 0x231610f88c09187))) (q (q (w 0x2202451c8a30685 0xa241bd83790626 0x10c40eb81c69103 0x222416f48c78876) (w 0xb7a464c6251113 0x1dec312867d8cfa 0xc0c21d48cb8506 0x10c40eb843a919b)) (q (w 0x5cc38141d78606 0x75c0e3843a919f 0x6bc3ee41d78606 0xc663bf831891a3) (w 0x234e23b8723049d 0x232e029808b1195 0x1c6246ac4771025 0x41c462471988ee)))) (q (q (q (w 0x1e9e08487a6918b 0x42c31a48d7834a 0x694085879691b3 0x236e04580ee8f2f) (w 0x222e1ff888b07ed 0xf6a46ec29307b1 0x220416e48df8502 0x9ec135488185c2)) (q (w 0x238e243812691c3 0x17c2472c1a71025 0x239e1e183c5110e 0xa043ad867d0f91) (w 0xf4609d83d08cfb 0x1f26149828d0685 0xff2474c03d032d 0xff615283790582))) (q (q (w 0xf6a475c1850815 0xf6a476c00f0022 0x6fc19448ef802a 0x23ce189830691e3) (w 0xb5c25f82010f39 0x80607b8119022e 0x235247ac3910d12 0x2c16f48d58216)) (q (w 0x27403882db009e 0x138247bc0850142 0x1e3c34488d51036 0x153a46ac8f50722) (w 0x1fc38c48f98092 0x235425f88f90f3a 0x23d41c8878f0d12 0x1c640d3879e8e33))))) (q (q (q (q (w 0x1c5e03f87168e33 0x1c661c887190b31 0x138246ac2850f1d 0x8ac1a6850111ee) (w 0x17b40f8824d089a 0xf641ee83a70bde 0x1a8c344847711aa 0xe4417784bf0352)) (q (w 0x1e6416b878f0f3e 0x1a8e38c81370276 0x2372375c04f0dd5 0x1a8c37548d584ee) (w 0x1e3c38c813b0f32 0xe4434482010d12 0x12fa100c3910ad2 0x10fc2f746a38c5e))) (q (q (w 0x206c0ff47198bd6 0x7fe100878f0d12 0x3dc08c86a305ad 0x11dc10081eb03fe) (w 0x12420ffc3910d12 0x424468420188de 0x1a8e0f882348923 0x17b423b84ab0f39)) (q (w 0xbbc25f82d7035e 0x2143c7879f0722 0x1a541c8869301e6 0x3cc389868903fe) (w 0x1a2434a83910d26 0x17ba0ffc78f03fe 0x12ae1c884770dda 0x7bc349c4770dd9)))) (q (q (q (w 0x12ac0fd85ec8d2b 0x44c28080f70722 0x45c3ce82d70722 0x190a0ffc68903fe) (w 0xadc1ff44ab88ee 0xfc25842b787f2 0xe425d4643807a 0x15823ccc6430a3a)) (q (w 0x1452320c6410d66 0x38a359c2450482 0x237603d879f807e 0x3ba3afc2a50ebd) (w 0x23ac10c48f58166 0x1462475c2b707f2 0x4d247bc595007e 0x161409a48f98bf2))) (q (q (w 0x23f602680f291f7 0x1a2c28a48ff810a 0x11dc23883688d17 0x90c11f855e86d3) (w 0x58c459468b8d16 0x1222480c525026a 0x198633084898476 0xdbe1b783130611)) (q (w 0x1002481c5250269 0x492482c22b06fe 0x58c09a44818902 0x24262cd8134920f) (w 0x19d621983150ce9 0x7f2485c04d01e9 0x1902486c14903a2 0xee41ed490f809a)))))) (q (q (q (q (q (w 0x167413885969223 0x24561dc83d69227 0x245e2bd823d0ac1 0x66a48cc1d90429) (w 0x1ce248dc14d0292 0xc4c1824115822a 0x86010809a8e73 0x24760d0816502dd)) (q (w 0x247e0b1873d0431 0x3ca48cc1d11231 0x199448b4921822e 0x120c25382fa922f) (w 0xdec3bf82aa85f7 0x2496045890a9247 0x249e2cf82370ae1 0x228e00888a31075))) (q (q (w 0x3d2494c0b90431 0x1722495c08b0022 0x10fc26447438e86 0xd1c225492d899a) (w 0x159c120854a925f 0x19c15f80349263 0x5240cf493380be 0x190402680f0926b)) (q (w 0x22a249cc0b3126f 0x8dc45548a982d2 0x8dc27c49099212 0x2941b4493b89ea) (w 0xdfc2d34369853a 0x23242ca8369127b 0x16641f380f3002a 0x190412a82370172)))) (q (q (q (w 0x24fe00980f286d3 0x24ec1b489270cb2 0x24dc49c8641009a 0x984131838e86d3) (w 0x24de20085e8924f 0x24e62b982430a55 0x19824a0c4030a51 0x5040cf436986d2)) (q (w 0x200a4a2c8ed1287 0x251e0b18903027a 0x251e4a380430339 0x252617882f304d5) (w 0x24023e5c00d0f95 0x24060c08129025e 0x14c422987790a41 0x2dc1bb494b8a4a))) (q (q (w 0x99c2548806929b 0xa1429282a98552 0x110c0e3494f8772 0xa9413583010862) (w 0xee4292827f129e 0xa943d2826a929f 0x9fc15483b90a4a 0xee4292894f0426)) (q (w 0xa9418242a9850a 0xc54143827f04d6 0xee429282a90876 0x1f6409483e48553) (w 0xadc13f83f90816 0x201a154c3b90552 0x1eb24a7c3b9060a 0x1494143894f04ce))))) (q (q (q (q (w 0x99c205494f8552 0xd241a5825e92a3 0xb94015832b0936 0x54417b80630962) (w 0x14ac35683e5100e 0x9ac15882c5057a 0x1f64476800b12a2 0x146c292851f0d3a)) (q (w 0x147413683e70a46 0x21840bd852f050a 0xd841dc82a907fe 0xae13f8287129e) (w 0x10cc0e2814102d5 0x14bc35e851482d7 0x5ec04f84d082f7 0x18e41ee8009114a))) (q (q (w 0x149400981e1087a 0xf6c097816b03ba 0x11120b5c3b90056 0x71c0bdc433062a) (w 0x52c0b5890302ce 0xac31c83b907b6 0x4bc48081c682d7 0x7b40f988e283bb)) (q (w 0x65c0f180290242 0x18c25881a90326 0x80c28a86d311da 0x7742898413038e) (w 0xa5c22284330372 0x14bc1f282630522 0x4dc1f385230a22 0xac31c83db0296)))) (q (q (q (w 0x6040b8812f0a56 0xfe415b840b030e 0xb72015c3b902d6 0x12c16e4063854e) (w 0x1154298416b85de 0xd3426b41718a2e 0xd3426a41dd8b1e 0xa441f241ed8aee)) (q (w 0x80c12a868a83e7 0xac296423d847a 0x5440a5819e84bf 0x984156862684ff) (w 0xac607c84968553 0xd262b382370b2d 0x19aa1a5c03f0ac9 0xd5442544458832))) (q (q (w 0x7fe19281fe892f 0x1ff224dc3351079 0xe4445345118732 0x45604281148a27) (w 0x1ef2291c4530fe9 0xe54334466b8726 0x1a2e1cc88388cd3 0x21a235ec6e1100d)) (q (w 0x8dc47247bd88ae 0x1ff6006883a8feb 0xd92403c39106d5 0x8dc40943918722) (w 0x20e61cb832a9027 0x198241dc2390cb5 0x8fc334484b921e 0x19a6121868a847f))))))) (q (q (q (q (q (q (w 0x214a430c0531191 0xdc4156485388a2 0x229e153816a90d3 0xf62464c40f0fc5) (w 0xa9c44048e3802a 0x23961e3881c9103 0x181a41cc2711071 0x201a480c5cd04e2)) (q (w 0xf92487c2dd0536 0x1f4a4a7c3d710d6 0xae401a47d388ee 0x181c1ef861a92a3) (w 0x201e17c880692a7 0x1c4a4aac0470ce5 0xadc205495780a2 0xf7c30b495987f2))) (q (q (w 0x17ec09a495b8c06 0x176c21f85de92bb 0x10de21e843692bf 0x1f4a4b0c38d0eed) (w 0x10fc2fe47d3869a 0x4d44b1c5fb0bf2 0x259e1e1813492cb 0x25a630a843f0c21)) (q (w 0x159a4b5c051033d 0x14441941ed83da 0x25b60b488b29067 0x10c24b7c1410779) (w 0x2dc1bc49718606 0x25d6115840092e7 0x6824bbc0430341 0xa2c3b5497980a2)))) (q (q (q (w 0x13c23b5c33f068a 0xd34289497b816e 0x25640c083f88a27 0x25fe207852692fb) (w 0x14a24c0c2710a39 0x11444c1c52d0056 0x246c4b34985889e 0x874494491b9232)) (q (w 0x65423584d702ae 0x11dc20181a9088a 0x12b4274846f08e6 0xdc029804909a6) (w 0x137c1cc84d109de 0xdc4153878709ce 0x137c1cc84d106fa 0xdb416c43718f06))) (q (q (w 0xdc413a87770676 0xe0c271838104d6 0xe7c31e879c84eb 0x21ca13ac3a104ea) (w 0x1e2c27183830702 0x9d426e839709be 0x1e2c1c18777109a 0xe6c26884df09c6)) (q (w 0x9d613a84dd072e 0x82a16cc5f30269 0x10642ff4371847a 0x8f4222446b883a) (w 0x82e22f820a888b 0x1722377c45b0ddd 0x1ec26f4787807a 0x6fc0f2479d8106))))) (q (q (q (q (w 0x1cd611e87349253 0x261e1c983950a39 0x159a4c4c0a909ed 0x262e3ce84d500fa) (w 0x18124c6c5f10269 0xdda4c7c5770276 0x1dae181877f0ed6 0xa3614682930c39)) (q (w 0xa3e144828f0c39 0x1f52149c39b05a1 0x20c0f347d5847a 0x264e11e82089323) (w 0x192c1e7843d0f19 0x4ec38b478d8892 0x1ff43b48658932b 0xb1420549978606))) (q (q (w 0x107c01f86e2858b 0x266601c86448dc7 0x11e2215c2f90855 0x187c2d0499b847a) (w 0x10642e2474d8e9a 0x53c0da499d883e 0x149a4cfc06500c2 0xb3a4d0c4e50202)) (q (w 0x1924d1c2710836 0x67a0c0c1870302 0xdc11f49a5827a 0x120c2208448934f) (w 0x4962118125094e 0x1744092895f0891 0x4962ef85dd0a76 0x220e21f84411105)))) (q (q (q (w 0x934231c4630891 0x12f4178881e9353 0x1a2434e81030fde 0x25f445949ab8a3e) (w 0x8842c089ad82d2 0x26c6352824c935f 0x3dc32488191355 0x13fc110858104a6)) (q (w 0x26c42ef86a70456 0x26ae2ec85d7075e 0x17641ef84630bbd 0x1a9c4d889ab0bba) (w 0x6b435281249357 0x17642ee83df0356 0x24c2092c5971356 0x49411e8581135a))) (q (q (w 0x147a092c3af0bae 0x6e40f280db1032 0x3dc27f84330ace 0x94c1158581087a) (w 0x177c12682350892 0x364340851e81b7 0x10cc0dc8209014a 0x1f7423380f7087a)) (q (w 0x1a9c06d40d98442 0x8262ee80db88f2 0x1a061be83470759 0x159c32581371005) (w 0x112421e84330372 0x6bc25e86a707be 0xf7c20a82090346 0x24c62ef84510bba)))))) (q (q (q (q (q (w 0x24c42a581a701b5 0xec42ed8415075e 0x177c22885dd07be 0xd242ec8597024a) (w 0x496014812081b7 0x1604498c6a70469 0x64c09281969357 0x120c0a1894f026e)) (q (w 0x1a9412682270452 0x80c4d6854b0826 0xebc29d85d11356 0x129c24585d70baa) (w 0x4962ec80db0766 0x71c0ab812f12b1 0x50e21981b9040e 0x17644d681a70a95))) (q (q (w 0x88c43c85d88917 0x6ac448888303ee 0x14ec2e885d910ee 0xecc25381250bba) (w 0x122c2c0422381b6 0x4942eb83af0446 0x10fc22082fa824b 0x6ac0d684670447)) (q (w 0x125217dc4510806 0x36423c43b38282 0x11441d7846712be 0x7c4201840d0442) (w 0x4942ee81fb09be 0xbec2ee40d9846a 0x14ec2e885d901b2 0x1604110812501b6)))) (q (q (q (w 0x176417d89b081b3 0x177406d853b0ba2 0xf8c10442fb824a 0x14ec2e8895f0446) (w 0x8a42ee8451075e 0x49420680db05f6 0x79c048834e8413 0x120c09b8567093e)) (q (w 0xf741f083e307ae 0x9242258449061e 0x17541d7853b0ba2 0x1774228846501b6) (w 0x94c2ec82090806 0xbec11382290d4e 0x11c42f40db824a 0xa6c1c289728413))) (q (q (w 0x82423c83ed0d12 0x152c25e88b302ae 0x103420181a7035e 0x8ac27f84510bb2) (w 0x36c0d1812501b2 0x253a06cc5df05f6 0x165a06dc3d704fe 0x44206cc34901b2)) (q (w 0x50c4af41118166 0x932092c581087a 0x2dc3444143935e 0xfac0ab82190166) (w 0x87411584ff08f2 0x88e11a8581049a 0x175c228840d0806 0x1a9c2ef80d90286))))) (q (q (q (q (w 0x44c40b41438b2e 0x1faa114c0b3044f 0x1a2434e8385016e 0xf7c3ec85d485f7) (w 0xbec23c846307ba 0x8ac2c084ff0452 0x152c209824d046a 0x165c2eb85dd0d4e)) (q (w 0x1a9c111430f8286 0x152c209859701b2 0xc3c20184510286 0x6f42ea41438bbe) (w 0xc3e0f5824c837b 0x6fc214895f0bb9 0xd3e2ed846d01b2 0x6e410a821d0499))) (q (q (w 0x1774353895f0852 0x3641a7858102d2 0x176c23685670b2e 0x50c20785d50772) (w 0x1be21a7c54b0bae 0x177c22a85db12be 0x177c498859687c3 0x13fc11482fa87c7)) (q (w 0x11e417dc24d0456 0xf7c4d443eb8bbe 0x113c2ed83b90baa 0x16042ee86a707d6) (w 0x50c2cb85df07c6 0x16021a7c5d7069e 0x177c06c83e105f6 0xee40de42fb8bba)))) (q (q (q (w 0x11e42ee86a705f6 0x50c2b3841301b2 0xf7c2ee41bd8b2e 0xee42ea813b079e) (w 0x159c0de844f0bb6 0x104c0a180d90bbe 0x88a0a1c5d7069e 0x1144201840d01b2)) (q (w 0x177c0a185970d4e 0x16f402589428287 0x68c20784110baa 0x69c2a581af097a) (w 0x159a0dec5970286 0x88e2ee80d907c2 0x160422a81250891 0x11c07842fb8bbe))) (q (q (w 0x160411082fa869f 0x49423342fb8bbe 0x10842ef858108aa 0x17740a186a705f6) (w 0x16042ef85970442 0x22bc2de41258bae 0x1f8c1e7826f026e 0x1a72137c3df01b2)) (q (w 0x9cc0cf82c9008e 0x1f8c1e7826f026e 0x224424c83df01b2 0x69c2a581a30882) (w 0x17543ea81af097a 0x4942eb82230772 0x17740de85df0b02 0x174429d85970286)))))))) (q (q (q (q (q (q (q (w 0xee42ea83df0892 0x160409286a70446 0x68c4b685dd0bae 0x165c0a181a70a96) (w 0x25142a540478bae 0x50c0d18597034e 0x6f620687d4824b 0x17541ef864d1005)) (q (w 0x152c0d180d9024a 0x50c0d784bd034e 0x1774023840d0b2e 0x4960a0880281b3) (w 0x152c0d180d90776 0x50c0d784bd034e 0x11e02383e70b2e 0xa9c3f7880507ed))) (q (q (w 0xd2402385d881b3 0x2be057847a808f 0x8840a1c23d049d 0x1a7415386888447) (w 0x10ec18a830484df 0xbee0f8822284e7 0x264a18ac2e7103d 0x8f43774349844a)) (q (w 0xf8e0d7868687c3 0xfae053823d0561 0x1cd21f6c1a70fb9 0x8f4103418f831e) (w 0x2b605680ae840f 0x4e40dd40af824e 0x147a0acc15902ba 0x8f442a415d9316)))) (q (q (q (w 0x10860fd871c8377 0x10ee285843f0a1d 0x110633386e50bfd 0x179a231c1f1049d) (w 0x13d2232c45108a6 0x113c2f5447b83e2 0x58623f81608907 0x112a23fc1a50e61)) (q (w 0x1bb4286448b92ca 0x95c12d8330892b 0x6340cf82ec8933 0x6360d18037026e) (w 0x1b6091806d02c1 0x25fa0b0c0511285 0xae362852b0056 0x120a202c40507f5))) (q (q (w 0x113c305448388a6 0x8ac27e449f88a2 0xf4e13883d2894f 0x1ffa29dc16912ed) (w 0x59c202454b8372 0xbb447b80e282cf 0x10342f444058a32 0x174601b86688b7b)) (q (w 0x193620b840d0b8d 0x120c2f784590c31 0x107c20e85c28907 0x1a9622885788ccf) (w 0x1a9e0b181b10339 0x13521a5c34b0a29 0x1362372c7230f56 0x1342377c7230ea6))))) (q (q (q (q (w 0x1be6192898b00fe 0x196a397c41d0e5d 0xdc0cc465b83e2 0x16fc22e85c48ea7) (w 0x107c20985c68f57 0x132c0f884b48fc7 0x142411586148fd7 0x20160f886ec9007)) (q (w 0x207e28a84630a5d 0x149a1e8c27107a1 0x11542f748559306 0x173c041856890ef) (w 0x21e622985788b9f 0x220e286822b0c35 0x224630a84550b15 0x21da457c031019d))) (q (q (w 0x3f445a487788c2 0x24c611c8478916b 0x250e30a84510c11 0x11942f7845d0c1d) (w 0x182422e85e888cb 0x185422985e8928b 0x21402080ec92ef 0x1d4e0ab875281db)) (q (w 0x25fe117822d1205 0x172a23dc47b0a19 0x25724d4c56503e2 0x28a4d5c8ab03e2) (w 0x116c2bd49af80e2 0x26ce0ba81349363 0x183222bc4570c1d 0x17b24dac58f08be)))) (q (q (q (w 0x26a4dbc60d08ba 0x11742f249b98026 0x11542c449bb8bfe 0x117c2288590937b) (w 0x14a42288530937f 0x270e22d852c9383 0x1aaa346c8770d19 0x186243bc8fb08aa)) (q (w 0x163247dc45b08aa 0x23ee47d8591089e 0x17924e2c453097d 0x271426649c788a6) (w 0x1164230858c938b 0x160c22d85ea9393 0x11842af49c99392 0x17d409a49cb8ad2))) (q (q (w 0x273e1388600939b 0x222a4dec9bf1379 0x115c30c49d1854e 0x26f43074457893e) (w 0x22941a1449f937e 0xb7a4dfc28111ce 0x4c4a749d383e6 0xf2e1e589be93ab)) (q (w 0xd0a4dfc3c507a9 0x11842df49d78502 0xa0432b49d98afe 0x277620e847893b7) (w 0x277e3e183b50a01 0x177a4f0c44f0d55 0xaf40c049e3889e 0x1ff20c0c409080e)))))) (q (q (q (q (q (w 0x102605f84078606 0x21a23c3c7870991 0x61c1624869856a 0xb160c4874c830f) (w 0x148a106c23d0419 0x8f41054523847a 0x1d361cb89a28417 0xac2250c3930941)) (q (w 0x8e431742b18486 0xf4e20d83d28c5f 0x562215c4590855 0x8e423f41238246) (w 0x1166120872e82b3 0xf4223fc1031331 0x90432d43d18836 0x1cbe20f81948cb7))) (q (q (w 0x6624ccc2390499 0xe6c3cf49a38482 0x279612081e88f3f 0x10c240fc661103d) (w 0x90c4c849e78772 0x24a611e89288487 0x1c923cfc2450f3d 0x248c183831304ce)) (q (w 0x264605c88168e4b 0x149a222c1a90889 0x9c42bf49819302 0x116c25b49e98b0e) (w 0x14c407c850e93d7 0x27be172874c93db 0x12642d549f1807a 0x254c21f895a8933)))) (q (q (q (w 0x180420d85c692b7 0x27ce23c86218c42 0x18524fac43f09dd 0x113c30d49f7889e) (w 0x11241ef898c93f3 0x1fda4b2c9cd12ca 0x273618187630eee 0x237c1e5814b13a9)) (q (w 0x6a431643cb910e 0x27563d186bc8c5b 0x161a20bc4170b85 0x145a4fdc58b081e) (w 0xebc24949c39386 0x27f613688c88927 0x27fe309840f0c09 0x1662500c1fb1075))) (q (q (w 0x11842cc4a0388ba 0x10542cf4a058af6 0x244c2ca4a078b3a 0x105e20b85fe9413) (w 0x27a6480845513d1 0x105c20a841b0b89 0x282e22a85cc882f 0x3ca506c30105b5)) (q (w 0xe642eb4a0f8226 0xe6c2df45d78a52 0x1a1a4c3c9870a42 0x12ac26b46878d8e) (w 0x12ac2774a118b1e 0x1e9c2864a138c36 0x235c26747a78996 0x28443d384ab095a))))) (q (q (q (q (w 0x156c25584d28f4f 0xdc23a5c74b0f4e 0xc9c1e647a78442 0x1c24223832788e6) (w 0x111a1e6c52d0db6 0x1b6e2f885f512c6 0x235e1a387770bf6 0x2846292839b0b81)) (q (w 0x1fdc1a182fd10e5 0xe6c2e14a158eee 0x40426e4a178a4e 0x14ac1cd85c69433) (w 0x2e43a480f49437 0x13441cd84dc8e93 0x1644399850e943b 0x21461528850943f))) (q (q (w 0x21ca510c2db0f05 0x1ddc3fb834305fe 0x17941ca852690e7 0x17bc1ca85309447) (w 0x14941ca85e2944b 0x17941c985c2944f 0x17a41c985c69453 0x28b61c984be9457)) (q (w 0x1c663a183930e31 0x28be298839b0b99 0x28c62f483950a55 0x126e1a8849b0d79) (w 0x28ce270839509a1 0xb9c16d82ff0eb1 0x17541cc85268eb3 0x17641cc852a8bab)))) (q (q (q (w 0xe641ef83cc946b 0x3dc41d43cd8db2 0x1a6634c8374946f 0x28e62f383950a51) (w 0x17cc2fe87bd0bf5 0x172251dc5f50bf2 0xe6c2e24a3d8736 0x28f42964a3f8a52)) (q (w 0xdd417b8200947b 0xc5c04d4a418536 0x17ac1ca852c9487 0x20be41785f8948b) (w 0xfa2523c46f08cd 0x172a1f4c46f08e6 0x93a524c5dd072e 0x1bb427e4a4b81ee))) (q (q (w 0x15fc1c98582949b 0x17bc1c985cc949f 0x22964df88a494a3 0x26fe2bf839b0a2d) (w 0x12ea529c7b50d75 0xe4c2804a2d945a 0x295e3768a5589fa 0x12c252cc71908d1)) (q (w 0xb6a52dc4bb0736 0xe6428b4a5d85fa 0xbdc3da45818b02 0x14541cd856494bf) (w 0xd5c3948a1c8737 0x10fc1a3839b0d3a 0x1fdc34e47298dae 0x1a74130884494c3))))))) (q (q (q (q (q (q (w 0x22ec43548459422 0x21141358a6384f6 0x28443948a6105fa 0x1d9c50b47298d3a) (w 0x286c1df8729108b 0x7c451e8a2f087e 0x1ca61cd86d705ae 0x24bc1d680f7116d)) (q (w 0x29960f8843f0442 0x1b0a497c92f0dad 0x3450e86590fea 0x3dc43780890026) (w 0x7c450d892f075a 0x21141cd869d0dae 0x7c43948a65137e 0x28bc50d82d7087e))) (q (q (w 0x1b0e1cd8a3d0dae 0xfda41fc83f0f61 0x11bc15982bd0f6a 0x42c25542bd947a) (w 0xaf450a8089143a 0xbf44a48a5b035e 0xb5c530843f05ee 0x1a741d386d71436)) (q (w 0x1ca43618a3d1422 0xa843bb42bd945e 0x1b0e0f882d68957 0x1ed61cc851511e2) (w 0xefc1e582a111ad 0x227644e8374925f 0x1942497c2bd125e 0xaf449787a90666)))) (q (q (q (w 0x26fe0d786a2925f 0x24be15e892f0c79 0x287628a83990acd 0x14b252dc3990a59) (w 0x11c2c083990f6a 0x149c14288a48f6b 0x11c51a8399079a 0x299e49782bd077e)) (q (w 0x299c15e826f10b5 0x25ec10b485b925e 0x6e4127821d0456 0x1ed40f8852d0652) (w 0x1a6c36c82d70732 0x216c1d6804701ee 0x1ed623b892f143a 0xf0c2fd83cb0db5))) (q (q (w 0xfa242dc3470eee 0x17c21f4c4030762 0x17e44b185f30402 0x80617b82fd05b6) (w 0x1fbc17e83c305b5 0x1a62497c2e70ca2 0x24bc1df83cb0402 0xaf43da82e710b6)) (q (w 0x257c21f8a5a8403 0xbac329485b8d36 0x1ed41df82850d82 0xfa23dac2bd0402) (w 0x28d41e685db1482 0x175c36c885b0d36 0x1ed42ea43cd8402 0x14b21e6c201079a))))) (q (q (q (q (w 0xebc0238399084e 0xf34328888505ee 0xaf423786d910b6 0xe6425842018402) (w 0xe542b442bd897a 0x18dc16b43958a2a 0xf2c1e6ca2307be 0xe544c386891462)) (q (w 0x80452286d5087e 0xa8c3bb43e9877e 0xf34348863d097b 0x261c3448a310c6f) (w 0x1b5421f8395144e 0x80451283e9148a 0x289c3bb868887d3 0xf2c52f87da8f6b))) (q (q (w 0x261c522868908de 0x28c41e682010f6a 0x1b5421f83e905ce 0x28941ca8a45130e) (w 0x1edc50d42018402 0x80418183750536 0x1ec413386bd075e 0x8041818a3f145e)) (q (w 0xf34255829e879b 0x80418183750dc2 0xfa6365831a879b 0x2352365c7830d39) (w 0xfa2390c4770e42 0x17521f4c46f08e6 0xfa413587210cf2 0xa6c15087bb0df2)))) (q (q (q (w 0xb5c20181f10d96 0x1a741008047146a 0x1b642eb8a1d0d82 0xe9c1a383cd0d36) (w 0xaf408e84f087d3 0x3dc23b86350dda 0xe6434d8a35075a 0x1b6416b81f1008e)) (q (w 0x25342784721943a 0x18d411a81090b02 0xb6c15e8301035e 0xe640f8872105de) (w 0xfa451a804705ae 0x1b0450e86d90d36 0xaf610083cd0d3a 0x29820aec6f902b9))) (q (q (w 0x1b8432887630eee 0xf3615e82010606 0x9bc3288a0d0d95 0xaf41e6869d0d82) (w 0xa6c418426f8402 0xaf63488281114a 0xaf41e6c6791445 0x28cc0fa8a251462)) (q (w 0xe544c3834706ae 0x9bc34486d51472 0x9bc34489870c7a 0x11240dc8436857b) (w 0xf7c361847703ca 0x1f6c51183bb0daa 0x28c43bb82ff00f2 0xaf417382db0eb2)))))) (q (q (q (q (q (w 0x1a241ca8a27130e 0xf3215ec20104de 0x28cc1e6c69103ea 0xe541a38357097a) (w 0x289c15e8a310daa 0x18f41378689130e 0xaf613789870d12 0xb6c3da82ff0fed)) (q (w 0x261c51382bd05ce 0x806100826f0d12 0x9be1cd86c30dad 0xcec17b836d14a5) (w 0xe0c508877708de 0xaf61008a2f087e 0x10fc15e827b1089 0x1ca413786d71436))) (q (q (w 0x284451e8a2f04d6 0x9be10083810706 0xaf61aa85fb04d5 0x804137839f0c79) (w 0x286c1ef87f084df 0x9ec50b86d70d7a 0x1ddc135861d04da 0x8041c1838108e6)) (q (w 0xdb613783030dc2 0x1b843bb849d04d5 0xe0c137836d0606 0x802137c2010702) (w 0x13c2137c26f0742 0x8041c284ff0732 0x1b0c50e436d84de 0x1d9c2ea439984de)))) (q (q (q (w 0xe6e1378a3510b6 0x1ea41df870507a9 0x216c1cc839b04ee 0x1b04135869d0d1e) (w 0x9bc10083810706 0x80213bc26f0db2 0x8ac16b4399873e 0x100c1b6837d0ee2)) (q (w 0x804137869b146a 0x17521b6c26f0bae 0x1eb41d7826d1192 0xdb415387ef0f52) (w 0x1b043478383146a 0x1b6413b869d0402 0x1ef4518426f84de 0x291436a837d1472))) (q (q (w 0x9de1378201144a 0x289421f86370729 0x9dc51886d5144e 0x9bc5228689130e) (w 0x9d213bc2010742 0xd1c1ab8899079a 0x1a2436a8395130e 0x9bc1008a271462)) (q (w 0x9bc34489870c7a 0x9bc4c386891142 0x1aea1b6c2010742 0xe563d186bd0efa) (w 0x261c34483990c79 0xd5431e439984de 0xcec4fe8a228737 0xe5417f83af0772))))) (q (q (q (q (w 0xe7417582db1462 0x1b5413b836d0732 0x289c4c386890402 0x200c127420184de) (w 0xb5c08980f708ee 0xf4222426f8402 0x132c2ad858f0c26 0x164201ec5cb0c1a)) (q (w 0x804363822b1322 0xcee08484ac84ef 0xdb613b88b7020e 0x1d2408588d109ed) (w 0x143c25784cf0116 0xd5c1b682010a12 0x3bc19a877e8733 0xcd61008399016a))) (q (q (w 0x1ec419988a50db5 0xefc1a383350eee 0xe6608388b6866b 0xcd41cec80b0401) (w 0x3cc026803c866b 0x8040458749073a 0x2d420487e6807b 0xc0c37083190172)) (q (w 0xf6100803d066a 0x22c143880d01e5 0x236451643198402 0x28ac1ab878b05ae) (w 0x11dc11587fa866b 0xf41ce8334879b 0x9541d482d70dde 0x13da01ec3570402)))) (q (q (q (w 0xcd628784cf0842 0x11dc19a8277049d 0x133a19ac2d706ae 0x2d41b684af0216) (w 0xcd41ce82010ebe 0xd5c3af80b9016a 0x122a19ac20105ae 0x4b41e4813112e2)) (q (w 0xcd43bb81330786 0xd5c16b86e5068e 0x205428643358752 0x1d7c05c80b50b1e) (w 0x1b9419a82bd09da 0xd441ab820105ae 0x7d41e6403d807a 0xf7418c8a28857b))) (q (w 0x7d41a3844d0cf2 0x1a7c3c083570f16 0xf601e83a91456 0x295218cc3930bcd) (w 0xe7c01e4335879a 0xc6618c85c4807b 0xdb610081f104a9 0x39385ae)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1526756559844163594),(16,7969898751338826875028),(21,133601266884638),(30,977399330465448031),(35,1753174),(49,1058466322915647630),(54,34456821090472030252523530),(57,65289853400927223210492040),(86,14351864159359312584731),(87,2028404386283927211470834052096027),(108,129207784661199),(109,1040455770481934478),(118,720663361889706129),(135,113810125070489),(136,932347937874485393),(138,10671562897),(144,10994736881380184383498),(145,247607957310063223079140941863),(146,127005405601937),(147,14315123789751604543522),(159,1040428282691272873),(161,292766965087797280),(172,4464404830053214715921),(174,963857191876878359),(176,127007485984943),(179,1058458625931436205),(181,113813010899089),(183,1053944579131490446),(184,102265185591326),(189,133605830852786),(192,1067481765285863566),(193,66498447071048940483936400),(195,1941645),(198,423372453121941519),(199,34760712756848120325087279),(221,63229301342267),(222,563012083009699899),(224,282280554095039643588122443794),(225,12470512453668838203410),(233,103915862720668),(235,1094498968963571898),(238,837753099548024890),(246,117657945448502),(249,15638077608),(255,14630510679),(256,1294431),(259,549472143847866410),(260,842269348257308817),(261,481918149437243418),(262,549471593488007194),(273,562985691509096480),(275,10671595674),(276,12550660253),(282,562985691509096496),(286,516155),(287,409860003831472142),(289,391843957598109727),(298,1302582),(303,1058472916629209118),(311,88518203007032),(313,1094498968896454834),(314,121506236194840),(315,66194592284618307406372893),(319,128104850071694),(326,1094502817254269129),(327,1094495120404390089),(329,4058639521273291726862),(335,133605361385687),(340,1053962173465305230),(344,3468235600881277681689),(347,129207784546474),(350,37783396402900701840384025),(354,9664077871),(363,778304),(364,1053941280395296874),(365,125358554357967),(372,1026937277300465809),(374,95663820357678),(381,4612230989720387510304),(391,833201669352685616),(394,14698537165),(396,1053962173397418079),(397,133605831155925),(401,73752592536779443454320793),(403,3837386691975651729495),(404,309521584070567438007627341874),(410,539804122564083106440481800217),(413,5608458752490387775512),(420,4612235490020875804698),(421,927828388281180175),(423,788217906391629969),(425,102262970998838),(433,1022377595532795942),(436,12550668351),(438,66526829355065),(439,133055739748507),(440,549472143847800858),(451,1026942225773822109),(456,4501419935184466886730),(457,8120950841),(458,8966176091094768132296),(460,3505174140969701056537),(461,118211460325577),(462,118208238592095),(473,127008761307311),(474,409860003831472150),(475,544965794837291033),(477,15705358563),(478,16242229475),(479,16242262243),(480,391843406298734618),(485,127008761372879),(488,3837386685927263756335),(489,3800470679781707800623),(496,517946946456313882),(497,4169256927623446265873),(498,15638003880),(501,3468253628474060939289),(502,4612194960923368480800),(504,544999332425162777),(510,8670987648569556943002),(512,563012083009683516),(514,510083890288324410473263136790),(515,133605361377423),(517,15906472108),(523,128658297176175),(530,37178786009211140923908118),(533,4280162589091381600311),(534,4501523521823851372599),(541,1089956879851757596),(544,15705358447),(547,544999334170386520),(555,16242262139),(556,463901001410535438),(561,4464404833902378016800),(562,15705260155),(565,128658296397871),(573,85766269509660),(574,806178421851078678),(575,3468280645673778593809),(576,213862662881379),(577,16242131067),(579,3186987),(580,10603733055),(582,133604085973038),(583,4611978786491987329072),(584,4612194960923368333329),(585,8375591992078008942699),(586,47152719191456658775015456),(587,1026942225773961431),(588,117654052954134),(589,8966135553199959629975),(591,15704998011),(592,481935193277063238),(593,15638143153),(594,111611974123661),(595,7600761188634916823101),(596,1040451374918820039),(597,8412701705241391390923),(601,8966176092744169619654),(606,8670996654669971448011),(648,396364601467789343),(649,4464630029828476837910),(657,562999985160208413),(665,932356731685527606),(669,1058448728514674833),(673,52896777140671973016698912),(676,128651115585590),(677,806192165813674015),(679,87971601784974),(681,1058470170937868475),(682,4169256928723025125408),(683,6309281903255759478798),(686,118210788794518),(734,119854217388122),(743,981902372550991895),(744,644062579161038879),(745,125908444364895),(782,1094495120471548102),(783,95667176218673),(784,15436726383),(785,1035906536960811024),(786,932356186829086879),(787,113813011112078),(788,1026938926232289433),(789,15436464239),(790,34156212967058508525854737),(791,292764765259038737),(792,14563532854),(793,3793251340320281355636386915115090),(794,4169392038360845123601),(796,1094503917638443206),(797,118761685827727),(798,118761685909711),(799,1026940026482163865),(800,1425471),(801,711647911263723535),(802,3468280637427441385486),(803,8080624275417260540046),(804,549501283859152958),(805,544971292731129894),(806,13825335403),(807,113813011087511),(808,1058466873409683663),(809,1040456873416392902),(810,1094495670428688586),(811,8412692695292820635790),(812,1058448728514674830),(813,4464621008333423632416),(814,702623118883528763),(815,8670739917045080899614),(816,1294399),(817,128657491705979),(818,12482781247),(819,126457662529583),(820,391843406298734606),(821,4612167953620597465117),(822,8671010157771131052174),(823,127558852591791),(824,113812742217870),(825,87421241925774),(826,133605830893746),(827,4464621033075656671270),(828,544997684231733304),(829,4611978786491987329056),(830,8523422700980246069390),(831,118208171548814),(832,114359947468889),(833,932341340871843994),(834,1058449279075868826),(835,702597279957516320),(837,3210012722241076453390),(838,14631256187),(839,1026942225773895887),(840,1040449725382910154),(841,4612113896129874362397),(842,37782437037095381020942361),(843,125908712800351),(844,66499000725604620499034319),(847,119860592836703),(848,125359158263965),(849,4612230989720387510320),(850,8255266870),(851,842269349196734606),(852,963869287847886934),(853,98967590600828),(854,113260301770782),(855,16309330098),(856,986391133402873998),(857,10603716655),(858,1062978718233223343),(859,932341340804694166),(860,1094504467595583658),(861,129207784677578),(862,133605831114962),(863,8412683683694915084441),(865,66526829289527),(866,128653464559646),(867,85766269542459),(868,563013182722654270),(870,1058448728716075162),(871,113257147269167),(872,113261375512640),(873,11678236735),(878,116560246309013),(879,66196252509633430609363084),(880,16309330130),(881,355810761995763743),(882,10201079865),(883,15704899695),(884,563016481593032760),(885,127007553347743),(886,4611978786491785805853),(887,10201014327),(888,1515693),(889,36574175471427834958241839),(890,1035947767102824487),(891,4612235521361185693788),(893,103366643761203),(894,102816753819802),(895,986391133470056590),(896,6309281903255692296206),(897,247607957051759260403119570954),(899,6899798441129872670736),(900,86869271273502),(901,467996951341241270804879163528),(902,128649974456375),(903,33247858395380902785064974),(904,102816485294234),(905,114363102060686),(906,4612235524110098776114),(907,4464503913093844484121),(908,8929206029652008542303),(909,797172872333721632),(910,4612113896130075885600),(911,56523849801464235422056480),(913,83567246254135),(914,8929278094399113904282),(915,990912328639144095),(917,113810192195734),(918,1058466322848465038),(919,2914864813214439653390),(920,4464404833902042415136),(921,3505174140419945267229),(922,517946396499173414),(923,711635265403674654),(924,121510666354899),(925,252231819058208790),(926,103915594293390),(927,96218677321870),(928,1094495670428672202),(929,1089984367642452046),(930,1058466323049865370),(931,8523287566047618203704),(933,460566288643383475943527424032),(934,463918595744325646),(935,134698295427128),(936,113812742348942),(937,6309430548432681295910),(938,91819892490382),(939,113810661957786),(940,8966144558749409992854),(941,1040449725315760270),(942,116562258935872),(943,129207314784410),(944,1026942225773920456),(945,129207314825421),(946,702630265642000443),(947,544999334170386488),(948,14430126247),(949,8966144560948835467414),(950,87420771614784),(951,120960976511003),(953,99517681959056),(954,118211795796118),(955,125358889951436),(956,125359158419656),(957,118211594543254),(958,1026942225236975816),(959,120410617782426),(960,119860592631862),(961,13960339658),(962,121506706440342),(963,8929151952371149299727),(964,932353985188413582),(965,981897978665754648),(966,4928925148426160401121841047330854),(967,119861130412127),(968,963883579619401744),(969,963883581632667694),(970,117661569515615),(971,3505174138770073788433),(972,927828394320977935),(973,936862532685258894),(974,963853886832238615),(975,355810211233259542),(976,1094495120471548054),(977,133605831188693),(978,1094498968963555482),(979,4612235493320014774298),(980,1058466322915647686),(981,1053962173397557326),(982,1094503917571113162),(983,127007620407462),(984,8634067138824709456076),(985,986391685037965471),(987,563012083009732682),(988,7489941095562720534610),(989,125358889861273),(991,36876296263881448235851818),(992,2914864804417272758289),(993,3468253615829677219862),(994,68916704768358342830153928),(995,936845490254913676),(996,128107534688406),(997,11812593815),(998,986376289995956366),(999,1058471270986408136),(1000,1053945129088696474),(1001,36573806464478319221088278),(1002,68726859481147),(1003,1026938926433222798),(1004,15571149026),(1005,1040450275608510671),(1006,562985691509030944),(1007,1058466323251216591),(1008,995408221953302582),(1009,13825335343),(1010,13825335350),(1011,118208238706830),(1012,563010432869818430),(1013,79169199742992),(1014,87971601793167),(1015,1058470171944542412),(1017,1090000317876617386),(1018,4169256924873861890073),(1019,14497276114),(1020,118211594543306),(1022,14430126223),(1023,391843957598208031),(1024,109412078534798),(1025,85769423691837),(1026,37783396267791063751852061),(1027,4501523517975896342554),(1028,8966176092744169717970),(1029,118208238706833),(1031,120407261962397),(1032,14430150866),(1033,292764215570333721),(1035,10738720922),(1036,102815075917981),(1037,113810192195737),(1038,8707921672962785788108),(1039,711604479279235102),(1040,4612194984015730270287),(1041,15704383542),(1042,563008783602278462),(1043,8634058125577939419334),(1044,36574175435380891769315345),(1045,109412145684622),(1046,544757697290793403921059741836),(1047,73148461258487305503301720),(1049,127007486197935),(1050,127008090284191),(1051,8966176092744169758924),(1052,463919145969926223),(1053,508942495779250208),(1054,119861331804371),(1055,8634067138824709480654),(1056,37782879889577884168896591),(1057,127008023134358),(1059,4612235521359776063517),(1060,442398),(1061,1171519),(1062,118761685827743),(1063,113813010702478),(1064,8670987648569557074094),(1065,563012083009699902),(1066,711631420401696798),(1067,972895731106177177),(1068,109413152407694),(1070,87421711761550),(1071,102815008792718),(1072,8634058125027579388063),(1073,1044962121573015718),(1074,1089974476467503274),(1075,87971601793169),(1076,128657693171867),(1077,127008761258150),(1078,73450951463264434129682638),(1079,127008090284182),(1080,133053457711258),(1081,1094500068206674070),(1082,1090000317138518221),(1083,837768498281513083),(1084,8255135798),(1085,1049459673953542304),(1086,936862535235526815),(1087,133606435258599),(1088,8670996655768945770638),(1089,85769960562749),(1091,1044962122311327951),(1092,8634058125027915120782),(1093,1058470170803519662),(1094,1040445877025063113),(1095,129207314809039),(1096,12483256432),(1097,118211460325521),(1098,113810125045910),(1099,118761685901462),(1101,114363102470286),(1102,66499000730108219992170698),(1103,1058460275534569670),(1105,1089990971020722319),(1106,127008761389254),(1107,1058466322848276625),(1108,8670987648019868377263),(1109,98967590600758),(1110,7674741838959682371724),(1111,66498483964537087903039633),(1112,972895727750733974),(1113,11812593834),(1114,3357600189477858549774),(1116,127008761233447),(1117,118761685827751),(1118,69823804902812966394978326),(1119,2398355985748178763801),(1120,3505174140969633972249),(1121,103915862761628),(1122,3505174140419878133785),(1123,133605831098554),(1124,544997684231815238),(1125,1026938926433427615),(1126,1094498968963571890),(1127,2028404386888390116774549011972106),(1129,5608238076110458773536),(1131,1089997568225239244),(1132,4169392038360845066257),(1133,118208238706842),(1134,232756605958232869567396569113),(1135,1040455773166624934),(1136,8523422700980582056135),(1137,127558852329623),(1138,8671001163217602461900),(1139,125908511481958),(1140,33248374904215516744040465),(1141,1058470169796755610),(1142,15503999119),(1143,127008760971415),(1144,309521584070567438007828676663),(1145,133055739773139),(1146,842261101920100502),(1147,927828388952268815),(1148,1089970077414260850),(1149,16241868923),(1150,96218006151318),(1151,96218006151321),(1152,1035941172315086919),(1153,810742502202261534),(1154,4612194984015260295197),(1155,8412557569709665771688),(1156,98967590600767),(1157,96217939001494),(1158,12416606375),(1159,515045623493308057539496787994),(1160,1094503917571063974),(1161,1035945567341568064),(1162,1094503917638443174),(1163,1523775),(1164,102816753819818),(1165,8375664084311025746090),(1166,837765749569536142),(1167,842269349196808334),(1168,87421443293326),(1169,1053962723422486682),(1170,118209245339802),(1171,121510666248348),(1172,517946396499173398),(1173,118210855952538),(1174,1089950282781990928),(1176,549499633987493935),(1177,53199082463666751791022216),(1178,833262699832221838),(1179,8043343424920832655420),(1180,10604118079),(1181,10469498908),(1182,51133398122525),(1183,91819959640206),(1184,8633787863964255625246),(1185,15704481904),(1186,128657491189872),(1187,56523923687580201645121566),(1188,125358554357905),(1189,995405479415865374),(1190,990912328639144093),(1191,127008760987814),(1192,111611974221965),(1193,126452159619177),(1194,96217938968721),(1195,114363102257303),(1196,129207784276138),(1197,8929260026118024339561),(1198,98967590600824),(1200,1026942225639727261),(1201,16242221173),(1202,73148498399701473665425464),(1203,124806650757288),(1204,133049028092016),(1205,113811266068646),(1206,129205167063215),(1207,133056142106791),(1208,1099011914909573335),(1209,990912328102273181),(1210,4612194984015327404061),(1211,14630740080),(1212,113811198918822),(1214,129207784317098),(1215,6973711525362110013470),(1216,8486430102296889712670),(1217,1040418382992457758),(1218,1040418383730794526),(1220,6862891406993494630427),(1221,117657944973335),(1222,1035926881885814886),(1223,126451890642983),(1224,120409073909919),(1225,549472143847866394),(1226,36573806464468972835561497),(1227,8966176086146227331247),(1228,292766964886405167),(1229,67077592039483),(1230,128656685785135),(1231,62870562861605474578579596),(1232,8486213926217247629345),(1233,4058531420036948869134),(1234,96768768680078),(1235,644064778452729887),(1236,113254932684857),(1237,810742502201499705),(1238,129207784399023),(1239,65289853400915678606860424),(1240,102262836715584),(1241,1026919682966642856),(1242,128655343706232),(1243,128657491189880),(1244,7969745628951496261768),(1245,1053968771272630374),(1246,128655343722619),(1247,37783396483965495401701393),(1248,128653464657950),(1249,1089973375009251358),(1250,119856432111632),(1251,1035947769452257382),(1252,133055538217083),(1253,119859250683958),(1254,1094503917369909463),(1255,1035889492785487943),(1256,8670987648569691291822),(1257,1049452525919731854),(1258,133605831188690),(1259,1040450275608486038),(1260,981897980947685454),(1261,69823878775441777262977166),(1262,549495785696772143),(1263,65892212976519090115174422),(1264,810742502201974899),(1265,117655999504470),(1266,247725470450499606),(1267,1099011915513651410),(1268,8486430117692468551751),(1269,837748703783444496),(1270,711654511353274393),(1271,4169428079254035374094),(1272,4169428079254035619857),(1273,1035941172180926526),(1274,684613671666475032),(1275,8255332464),(1276,8255373427),(1277,126456320352314),(1279,15436021871),(1280,4464621008332886638617),(1281,119855022694464),(1282,119859250683968),(1283,128658296397888),(1284,1035945575864393792),(1285,113257952690235),(1287,87421711728782),(1289,5608368696992662421536),(1290,1026941125993791638),(1292,7600743148397011410975),(1295,56220806554729838962737184),(1296,125358554341578),(1300,1035947774887903327),(1301,119860592771167),(1302,981897978128883728),(1307,725141666776154159),(1309,133056612311132),(1313,65289853522512868277403784),(1315,563013732344258620),(1316,117661569581151),(1317,725115278295793720),(1318,510078448904578978732864634912),(1319,981897980947456058),(1320,119860592869471),(1322,981897978934190108),(1323,4422075372044968807960427310284832),(1324,4908882928205124614072602083426364),(1326,8412701704141611344079),(1329,1040455773233799369),(1330,4462645133643106704451941052145719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13321e6c0f70d25 0x9bc1e683d591b2 0x291a137c2010232 0x13ac201822b087e) (w 0x9bc27384ef09d2 0x133a137c201022e 0xf3628484af11b2 0x1e841f4c0e706ed)) (q (w 0x4641e6826f0606 0x8041d68113022e 0x9be01e839305ae 0x1026115896308d1) (w 0xf242fe850312e2 0xe041c2826b0786 0x11bc137837d0706 0xc7c3b0426f85ae))) (q (q (w 0x21c08b809d075a 0xb5c10081eb0dca 0x44c24a409d8bf6 0x80423b83ad01ee) (w 0x186c04e877905ae 0xf4137809d8bf6 0x8041f4833e84df 0x3dc1c98692863f)) (q (w 0xfa601e82d7075a 0x29943af80b909ed 0xfa4281850b04d6 0x804089825505ae) (w 0x9bc1d6831f05fa 0x1ccc2c843e9807a 0x143c135875f0172 0xe4c16b83e90bfa)))) (q (q (q (w 0xbf4100811301ee 0xf413783ad063e 0xf41d6831f0606 0x17f4204850284df) (w 0xa7c13582d708de 0xdf41c18381070a 0xf404e803d04de 0x3dc0898a56813b)) (q (w 0x7c41008477075a 0x294416b869f0f02 0x28aa137c09d007a 0x8ac1be83190802) (w 0xb5c13786a114aa 0xc6604e869714a2 0x1ad418fc0bf102d 0x1bcc135848d0582))) (q (q (w 0x1fdc51482ff0efa 0xe5451583af0772 0x1a7c3c08201074a 0x1a5c13786a1007a) (w 0x3ba01ec319013a 0xc66043885706de 0x2954115803d14b1 0x2944137837d0d42)) (q (w 0xb5c04e86970d3e 0xc043d8403d88de 0x44c526409d84ce 0xe5c100847701ee) (w 0x42441d426f83e2 0x45447f87910f26 0x15fa1afc20106be 0xddc26e80b9118a))))) (q (q (q (q (w 0x8041af830106b6 0xe5c3c785d30ef2 0x203c27e435b83e2 0xe5c13783ad06b6) (w 0x11c12a879505ae 0x1e3c2e987790402 0xe5c2e6426f807a 0x2924137835b808e)) (q (w 0xd3426e426f807a 0x874525881686bf 0x15fc0dc80b9042e 0x17242e688f10652) (w 0x95416b839703e2 0x1e3c524826f008e 0xf61008477007a 0x9be083810b095d))) (q (q (w 0x3dc08b86e50dd9 0xb5c194c20108ee 0x182c48285ea86df 0xfa621d843f12d2) (w 0x8ac40187670a09 0x100623783e908d2 0x1026100828310f9 0x138c260882905ad)) (q (w 0x80407b81170232 0x181c48285048843 0xdfc20044378bca 0x142430a85e90803) (w 0xfa61f484488877 0xf7c1f483d509dd 0xf5616b843b086e 0x141c30784010bcd)))) (q (q (q (w 0x184a1eac2d707aa 0x186c306850d120a 0xea431e43e98bda 0x1bac1004401807a) (w 0xeec24d872a886f 0x80401e863d086e 0xc64100443b8802 0xb5c0f883d48633)) (q (w 0xb721eac20104aa 0x111610080f110d2 0x111402483d507d1 0x8041d686a10632) (w 0xf41e5840105ae 0x133a18cc43b077e 0x256c4b4433b8676 0x13a21eac44b089a))) (q (q (w 0x195a1f4c4c70216 0xd4410080f3066e 0xefc1e583d4866f 0xf5610082550dde) (w 0x13b426587970ab5 0x1bbc19b804907aa 0xc641a383570812 0x80412a803d0876)) (q (w 0x1b8218cc40105ae 0x20ba19bc63d0666 0x209c19b8a3b0d02 0x17ec2fe88e70bea) (w 0xf4200831904d2 0x133442384ae8633 0x288219bc46f125a 0xc6431e8351097a)))))) (q (q (q (q (q (w 0x19e42fa4319807a 0x1bbc18c85fb11ce 0x95431e834706ae 0xf218cc03d0402) (w 0x221c4b243d58c7a 0xf142fd89ab12e2 0xf0c09683c90262 0x12ac44e44018266)) (q (w 0xb5c200877907aa 0xb7218cc03d0632 0xf56100837901d2 0x3d405c816f0e95) (w 0x13c16f8015002e 0x45c08c83d5054e 0x1de416b80f70226 0xf418c804703fe))) (q (q (w 0x13c3cd43d58402 0xf5601e820107aa 0xb7a200c4370079 0x1b841b9804f1002) (w 0xec419344098402 0xf7c20485f9105e 0x17cc20085f10f06 0x17ec2fe85f50fde)) (q (w 0x7fc1ea83c304d2 0xf601e8319008e 0xd54100827b1099 0x21ca13dc03d0f1e) (w 0x99413082010116 0xc6438c84488633 0x28ac13d8a2907be 0xf43c7869f0726)))) (q (q (q (w 0xf41cd804684f7 0x132a13dc27b03fe 0x22c1004319866e 0x9ec1328261142a) (w 0xe5c27e4327807a 0x44c194833789fe 0x80416b832706b6 0xe5c46c84dc8727)) (q (w 0x19c0bf80348737 0x10405a83d580c2 0x7c41cd8791102e 0xa563ca835d052a) (w 0x1e421cdc1f10d25 0x9d41cd8109022a 0x9dc12a81f10732 0x29241008385066e))) (q (q (w 0x9ec193835b0726 0x11c14a82548733 0x9841008399075a 0xc9c524827b007a) (w 0xe5c2e442958726 0x264410043278bb6 0xa5614a82d68727 0x200a1ccc3290799)) (q (w 0xb5c08980f71052 0x44c11584af0402 0xe6e10082d70232 0x133430a81af1425) (w 0x3dc1cd88c0879b 0xe6e100825505ae 0x20ec13c887d09a5 0x1b9407b839b09d2))))) (q (q (q (q (w 0xa5401e811705ae 0x3dc1e6439b8402 0x80416b8119022e 0x132c31a8612879b) (w 0x46407b83cd0736 0x80408b82d70dca 0xf361158a468737 0x1112200c6e504a5)) (q (w 0xe6c14a8201009e 0x9ee14a827b111e 0xeb4145804f0cad 0xf413282630402) (w 0xf613d839b052a 0x159213dc8e10c39 0x137a145c567072e 0x213214ac4dd072e))) (q (q (w 0x16421cdc2010506 0x13dc2c4858b12ea 0x10de23788468813 0x236221dc3a10079) (w 0x28b4222c2d70dde 0x80408b81190f16 0xe743c744698f02 0x1e040fa88d9145a)) (q (w 0x28ac234869f05ae 0x1574008867e88d3 0x11a43c58473810e 0x28b2234c78f0402) (w 0x7d446c448b873a 0x236416b44958f02 0x23c37286348937 0xb9c3bb839a893b)))) (q (q (q (w 0x126a25ec469007a 0x15b42fa84c103ea 0x11a417784bd0bf6 0x22c3ac449b807a) (w 0xe6a25ec03d0402 0x126c25e84e306ae 0x42c24e449b88d2 0xf2c17388d6893b)) (q (w 0x126c1cd803d077e 0xf2e0ff804708d2 0x9440f7822b099d 0x126e0d784770c6a) (w 0x80408983290a11 0xc0c3bc883e8653 0xa3e1e5803d051e 0xdf41c284370a11))) (q (q (w 0x12f604588b0886f 0x2d406944d38402 0xfa4127821d1006 0xd443bb8949057e) (w 0x25a421b84d306ae 0x11dc2b9861303e2 0xf2c147803d0402 0xb5c30a85f50652)) (q (w 0x44c3728398857f 0xca61008119022e 0xe6626488d909d5 0x1ba426588d909d9) (w 0x134e1cc84378dca 0x9d437288d90631 0x1de44a482890d7e 0xdf415d8381070a))))))) (q (q (q (q (q (q (w 0xafc1e5803d0402 0x11cc1cc4275851e 0x8042ba861703e2 0x236435184d68633) (w 0x2d425744df835e 0x10fc26f83cd102e 0x11cc10082550806 0x26fc2c443cd8402)) (q (w 0xf2c1e68571098a 0xacc155436d86da 0xaae1e5803d06f2 0x132c2c784910a19) (w 0xaac05c80b506da 0x20fc17e89490632 0xf2c01e820104ea 0xb5c15f828f0652))) (q (q (w 0x9dc35f88d284eb 0x143c14484cd0212 0xe041c287791292 0xf410083a30576) (w 0x133213bc5790796 0x143c50f81091292 0x20fc15582fd016a 0x7c41e5803d0402)) (q (w 0x9d430d82770af2 0xa3c05c82aa851f 0x9d41e5820104ee 0x4641ce427585ae) (w 0x99413482f50402 0xf213ac03d04ea 0xbf434c42778d1e 0xbac173826b0eee)))) (q (q (q (w 0x9d41e58277007a 0x154402987e684ef 0x17c41d884210de6 0x17d44b888f9110e) (w 0xf142fd856d0be6 0xf0c09683c90262 0x80413a82770266 0x17d413542758796)) (q (w 0xa3e478857e84ef 0x2744a484910f21 0xf40f888f1064e 0x9d42e9828b0796) (w 0xcdc1cb857f05ae 0xaac05c80b5008e 0x292421d83cb0402 0x9d41ad82750f2a))) (q (q (w 0x13a434a82d68557 0x3dc08981170a12 0xafe30a85730402 0x12344bc80130e55) (w 0xbac100815702be 0x14241128371007a 0x29405c80b50b16 0x1824237830106ee)) (q (w 0xbac13b8615057e 0x8041e5843b05ce 0x15ca112c03d0556 0x1bfc2c542778d86) (w 0x894308827711e2 0x80430a82bf009e 0x184c13a85d90796 0x134a112c2ab0ae6))))) (q (q (q (q (w 0x89401e82ab05de 0x42424d427783e2 0x12da15fc4ad099e 0xafc46c826f0e3a) (w 0xbbc1808377016a 0x138a15fc201007a 0xafc13584c111b2 0xf417582ef05ce)) (q (w 0xf2c155822503e2 0x236426a42bf8876 0xb5c37282bf096a 0x89401e82ab05de) (w 0xbd60428920857f 0xb6c180837505aa 0x123a18cc201007a 0xb5c23b81f1035e))) (q (q (w 0xc6426085850ada 0xbbc21d83cb057e 0xafe112803d0556 0xc64194c44509d9) (w 0xafc2bb85fb0996 0xaac177843b0796 0xe6215fc225007a 0x9dc37281dd11e2)) (q (w 0x89401e82ab05de 0x10da0eec275008e 0x1b940ee839903da 0xaac177827505ae) (w 0x77615f8225007a 0x8040f6c1171035 0x8920eec1dd0556 0x77426585770652)))) (q (q (q (w 0x7b401e82ab05de 0x8920eec2010556 0xf417784cd093a 0x13bc16b81dd0556) (w 0x80415581ed03ba 0xb54169878883bb 0x8040ee80b906f2 0xf4155843b0796)) (q (w 0xe5c0fa828e83bb 0xd6c0238a49064e 0x125416b42258516 0xcd452842758d3e) (w 0xf8a13bc78103ea 0x28ac3c58a2d0216 0x88413b8113073a 0x1a7c3c78a510402))) (q (q (w 0x9de16b8a4f0f16 0xa943708777053d 0xa3e0ee86550606 0xa2e52482bd0515) (w 0x804113c0b5044d 0xcdc14582d68557 0x9dc147835b0556 0x10ec14782950876)) (q (w 0xeac25e427784ee 0xa2e01e8201074e 0xa52112c277044a 0x122a112c2250516) (w 0x1e3c1d58a2b04ea 0xcda13ac03d0f16 0xe4c100811306de 0x89413a828b06b6)))))) (q (q (q (q (q (w 0xf41d3839a844b 0x1f7a13bc22504eb 0x1fbc1e187cf0602 0x77413b804703fe) (w 0xf411282eb05ce 0xa3e045889484ef 0x8940ff8275008d 0x9d6142872c83ff)) (q (w 0x7fc3f783bd009e 0xb9c0ee820104ee 0x1a1a01ec03d044a 0x3bc05a83370212) (w 0x21447f861f0f22 0xb5c01e8117022a 0x11c1cb857f0402 0x776234828b0f2a))) (q (q (w 0x26c05081db00ed 0x89604280ee83ff 0x11a40ee82778172 0x206c100803d022e) (w 0xf6100803d022e 0x13da0eec26f0675 0x11e2100c4d7020e 0x1bbc2b0426f807a)) (q (w 0x193420886088517 0xaae49b85e6852b 0x18ea0afc15f0e5d 0xf44ef42bd8022) (w 0xb4e372824e857f 0xb5608180fd095d 0xb5e29080fd0a01 0x13e426c80f90a31)))) (q (q (q (w 0xc6608084ce81f3 0x1f52193c03d1335 0x4542624329807a 0xcde08a84b6866b) (w 0xe3a19dc1f51179 0x21b41dc82c10f46 0xdb61e188e486b7 0x16721b7c0f7102d)) (q (w 0x27521c9c5950836 0xf44204397875e 0x193414a85c48733 0x80c34683270737) (w 0x1aec17b87b8873b 0x18841dc87a30d7a 0x266a1e5c03d06fa 0xf41e6c2030d1a))) (q (q (w 0x11621cec39d0796 0x10441e641a98352 0xe742f485bf0797 0x2504295439d807a) (w 0x18541e585cc879b 0xc621cec39d007a 0xf41b3431981fa 0x147408184ba86cf)) (q (w 0x9f431443cb8b2a 0xf0c1e287d887c7 0x37e01e80de8807 0xc9a0a1c21f0285) (w 0xee4531442188c2 0x10ee4648526886f 0x15ea222c65d0b41 0x196c44144098812))))) (q (q (q (q (w 0x13c2234c8030fc2 0x772237c4d1020e 0x11ce04580f30082 0x3e607c831908dd) (w 0x9ba18cc4a70b99 0x1194237c39b06d2 0xe941be839d0812 0x11de18988108813)) (q (w 0x15ec48b88050abd 0xcdc28b448b89ee 0x122c10080fd0212 0xe742bd84f70b22) (w 0xb4a100c39d0b1e 0x19242ce42d388d2 0xf41b482d30b42 0x1ad424684bd06ae))) (q (q (w 0x249c1c782c1056a 0x1e64162819485a7 0x59c0ab82bd133e 0xb0c15d862107f6) (w 0x1ad436983a5091a 0xe3c16082b50402 0x1024493835b08ee 0x804169839f02cf)) (q (w 0xe94204835b08ee 0xd5c50084ee8577 0xfec01f85568587 0x69c16184bd1296) (w 0x25dc2e6861b0b4e 0x188415d847108a6 0xad410086b5091a 0xd6c23b838f0582)))) (q (q (q (w 0xaee1d289270812 0x167422983690c91 0xd5c23985a70b42 0x169a161c03d097a) (w 0x59a169c50f01fa 0xaec16180f906ae 0x10241ad8201074a 0x80611c855482cf)) (q (w 0x19fc043870701dd 0x41c084852109c2 0xdf4155408781fa 0x16642f785010456) (w 0x3dc10042ab82ce 0xaec04382008577 0xb0415a86b5091a 0xaac23b85e9071e))) (q (q (w 0x160c28085990456 0x249c1ce81670bde 0x59e01e89f2810f 0xaae261813b0969) (w 0x86410b81c5120d 0xb0e330826e8577 0x24c2070c03d01c1 0xf41b24337807a)) (q (w 0xbdc1cb882086b7 0x16242c8858b0732 0x11ba1b2c37d0afe 0x55c397437d874a) (w 0x11941be8364871f 0xa1c3374365873a 0x14ac46e84e886fb 0x214a1cbc03d0ae6)))))))) (q (q (q (q (q (q (q (w 0x179c2f782290912 0x160c2cc803d0bd2 0xd96043839d06ca 0x162c208866508f1) (w 0x15ec2bf868d007a 0x68c4594399873a 0x1fdc21788a8874b 0x1fda204c169042a)) (q (w 0x32c475821b085e 0xe341b687770812 0x32e1b28169010e 0x258421b436d8732) (w 0xe561dc8403072a 0x1904043836502ce 0x7c43c6439986da 0x254c204c13b0807))) (q (q (w 0x169c30385790c36 0xbb41cc845312ee 0xdb41ca86210c82 0xdb601e808706ca) (w 0x15ca1cac03d0c65 0x100a1ccc6010276 0x17a42f2813b07be 0x32c21b854d0c42)) (q (w 0xd9404389610d42 0x16641ce85830bc6 0x21e1b685ed0ad2 0x23a2065c03d0561) (w 0x12c2158c4b9058a 0x171a1b2c4f10212 0xe94129436d9076 0x139c22e84e0873b)))) (q (q (q (w 0x10de2a48568874b 0xd92234c7c10969 0x1d0c2e542d585aa 0x38e01e80e286cb) (w 0x392195c03d0655 0xf419740e5807a 0xcc601e8330865f 0xdaa196c03d0659)) (q (w 0xf4166436b807a 0xb3e01e82ce859b 0xb42165c03d0595 0xf432242d1807a) (w 0x11de01e86c888df 0x6ea23cc03d0f85 0xf417641bb807a 0x122e01e885285db))) (q (q (w 0xfaa246c03d0fd1 0xf441243eb807a 0x6f601e81bc891f 0x10120c6c03d0319) (w 0xf423f4405807a 0x124601e864888ff 0x126224ac03d13b9 0x674176403d807a)) (q (w 0x262c0ae85148933 0x126e03f832c82bb 0xcaa24ec11309f1 0x1fc19744a785ee) (w 0x130609d89e4897b 0xbb2269c27105a1 0x9c419744df833e 0x37c1da89888a93))))) (q (q (q (q (w 0x154600688a28a9b 0x38a2aac2230b19 0x32a2abc03b01fe 0x29406f40a98152) (w 0x159e085862e8ab7 0x16062ac81a70c21 0x233a2c2c35710dd 0x654035802d028a)) (q (w 0x73407180e1032e 0xfc016c25304a2 0x516209826e80d7 0xda42c641cd847a) (w 0x65a2e9c26f047a 0x107c4c983710246 0x16dc2fb85c90f0e 0x65e245860a8247))) (q (q (w 0x142c1c284830ba5 0x10442d180f70212 0x14b4308881b0b92 0x168c07b84c90206) (w 0x1a822eac1150ba7 0x175e00685f91136 0x26c066804500c1 0xe7c1d080f70bae)) (q (w 0x3f428586a10046 0x174c2d185d50a5a 0x104413745d38bf2 0x120c2e985c90baf) (w 0x122407e850b070a 0x18442d185d50a5a 0x441ec86028ba7 0x1842418491001e)))) (q (q (q (w 0x3540698095016e 0x874115858d0a16 0x1864308824d046a 0x185c0f885748bab) (w 0x21d424145d98b46 0x45424445db88ae 0x17642ea45eb8b46 0xeb425185a30bd6)) (q (w 0x14b22eac5d301ee 0x15c28580fd0a9e 0x1eec2d185d50062 0x17e407b85d3075a) (w 0x3f408a852c80af 0x1eec2d180310a16 0xeb402b87c70bf2 0x1e9a02bc5d301ee))) (q (q (w 0x2dc0ab858d11f6 0x29430c881d12b2 0xf640a981f28a9f 0x54378854f077a) (w 0x168c051809b0026 0x28a2a7c0710036 0x33c10e805b061e 0xc3e03885a301a2)) (q (w 0x102c0c3818501a9 0x1c4187854f030b 0x3f4245850b0c16 0xbbc08a852d0912) (w 0x15c1d382f11292 0x186430885a301ee 0x65a02bc5f90ba6 0x142c03881850a9e)))))) (q (q (q (q (q (w 0xbbc08a852d01fa 0x3dc1d382f11292 0x168c12386110c32 0x61e2fc85d300ae) (w 0x176c24881250c05 0x61c1d683570f76 0x69c17681a301ee 0x91c2fc85d30c22)) (q (w 0x1a20c3c5a300ae 0x1eec01880cf012a 0x16449a4095875a 0xbc05181d911f2) (w 0x1c406780d100b6 0x142c04a83a71292 0x61c1a7852d01fa 0x68c12381a705da))) (q (q (w 0x3dc2fc861100ae 0x14b202bc5d30b46 0x15c264810306de 0x48c2ba40598b46) (w 0x69440d86190442 0x272447f823d0ab2 0x29405980b50b1a 0x424296850b00b2)) (q (w 0x3dc02b84c90206 0x8a42c640578b46 0x156202cc619046a 0x8f411c858d0412) (w 0xbb43e58954812b 0x7ec02c81a3034e 0x142c04a86170c22 0x14b408584c9020e)))) (q (q (q (w 0x168c02b84eb0202 0x16609d867680af 0x80204ac83b0c21 0x104c31641238456) (w 0xe420c3c0d70d66 0x44c47a420188e2 0x91e05c83788413 0xcc2187c88905c1)) (q (w 0xdfc24e434f84da 0x11c417c835a86ff 0x8021adc59f053a 0x55c3df4201853a) (w 0x11d423883af0342 0x16821c8c0130b3e 0xda41bf84710dee 0x10f4330823d0af6))) (q (q (w 0xdfc10082f70862 0x198411e857b06d2 0xdfc1ad85a30722 0x8f42bd83691096) (w 0x21842ca85990b3e 0x169c3208661002a 0xda41d589568403 0x1c94320823d0af6)) (q (w 0x19841b480e7064a 0xd6e11e857b0402 0xe8c3ae83010e4d 0x255c11e857b0cc2) (w 0x8041b486410592 0xd6e1ad823d0af6 0x9fc198866f1411 0xc9448f87cb036e))))) (q (q (q (q (w 0x54425864100f2 0x39c49182f70232 0x15ec1b4835b0402 0x1962073c661047a) (w 0x190442580e70026 0x3d2073c23d0af6 0x166405c82019096 0x39c330823d0af6)) (q (w 0x1c540dc839486b7 0x11c42d3837f087e 0x15ec1ad82f90cc2 0x24f427c437f847a) (w 0x3bc05280b306ce 0x8f42bd847106fe 0xd6c17c80e70cc2 0xa1432c886086cf))) (q (q (w 0x16921bfc0530282 0xa5c012436786ce 0x5041ec801904fe 0x1284166826d006e) (w 0xd6c14e80e708ea 0x1f4c2ce85a105ca 0x12e42b0864100fe 0x198408b84d90232)) (q (w 0xda42bd40198b4a 0x244c1974025847a 0x190403f88a90772 0x13642cf834d0ac2) (w 0x198401281170032 0x15ec1ad8361064a 0x168c2d282c9047a 0x84c139401986ce)))) (q (q (q (w 0xc3c1dd801712f2 0x168c01280e9064a 0x1654320837f06ce 0x19841ad83610032) (w 0x1d4214ec23d0af6 0x190414e8659002e 0x642ca802501d2 0x96330823d0af6)) (q (w 0x165401286b70c81 0x6607386610032 0x22c2cd87d70b29 0x198407480190b2e) (w 0x22c1d48342804b 0x39e33080190b2e 0x16642d082e50941 0x9408c84b90172))) (q (q (w 0x5c32c859f04da 0x15ec073864101d2 0x802012c661047a 0x165c1b480250116) (w 0x8f42bd86610032 0x136403f85608033 0x39e372828a804b 0x160a074c03901c1)) (q (w 0x2072100c2bf0a9a 0x204a145c3f70566 0x271c303429d8202 0xc960b4839c857f) (w 0x37a1adc9a90b29 0x3f427e43678202 0x14ec0e2896e86ff 0xe561c688ae8723))))))) (q (q (q (q (q (q (w 0xe8e095812f0369 0xa721fbc45104dd 0x108c3f9429d834e 0x1276206826e8913) (w 0x9ba250c14112f1 0x153e228854d8832 0x157a0f1c1ef03c5 0x1c0a2c6c23d06d2)) (q (w 0x384105802902b6 0x4040714029847a 0x82e16b859882b7 0xb5e28380fd0b3d) (w 0x15ea2e9c7bb0759 0xb7a2eac58f03e2 0xae402282ef115a 0x1a8401a42b98f76))) (q (q (w 0xb7c030827902fe 0xad417780450036 0xd617782b9075a 0xd601a82ef0f05) (w 0x9e62d280fd0a19 0xad62f480b10b15 0x12f215cc03708b1 0xe40d444bd869a)) (q (w 0x156e2ad83788353 0x189a2ecc0830661 0x11c403545eb854e 0x51c32c406b88da) (w 0x3ca2f7c169033a 0x11c4071460381ee 0x68c0d384de8c17 0x91612280e289bf)))) (q (q (q (w 0x13aa30fc62b04dd 0x62313c4ef089e 0x18a613782398472 0x18b630a81a70b4d) (w 0xfe2319c22b095d 0x115430343f982d2 0x198407245878b0e 0x8dc00c463581ae)) (q (w 0xb6c44d87ce8c6f 0x190612a86608c77 0xacc16f46458c6e 0x191413742b385c2) (w 0x193650c851c8c93 0x129a32ec14110d5 0x11c423144a784e2 0x15ec22f859e8ccb))) (q (q (w 0x146407d84b888bf 0x133216ac2d509f2 0x42429884ef022a 0x1f3233cc0fd020e) (w 0x6cc092467f8fda 0x1a060bd87d10776 0x19fc4e08103099a 0x2dc116822f0d56)) (q (w 0x115c2d386790a1e 0x19e6232849f01ee 0x270408186810989 0x8b411782d90cfe) (w 0x127c07b8457016e 0x19e4228859f08ca 0x270419a84e685b3 0x141c07e81070212))))) (q (q (q (q (w 0x19e4228859f05b2 0xa56164829485b3 0x19da19ac11d0729 0x9841f14395881e) (w 0xd608f803484c3 0x57a1f1c0f708e5 0x24e41cb415f847a 0x101600c8404872f)) (q (w 0xb2158c0190561 0x994130402d8476 0x98600c826e8477 0x85a132c41f0561) (w 0xb5a158c49f05b2 0xac405b82d308a2 0xb6423287b31382 0xd5c14f42b1893e))) (q (q (w 0xb661e0804685af 0x23341a282870775 0x37c02380790606 0xac422b84710782) (w 0x1194052857108e7 0x114423985788cef 0x11ce23280a50cee 0x1c7a33bc6a50ae1)) (q (w 0x186c23885a703e2 0x19dc239849f0562 0x1f4233fc4510cf3 0x1a060c4849f08e6) (w 0x8b430688050a0d 0x2692343c45108e2 0x1a1c09a80370e36 0xac4041821d0c16)))) (q (q (q (w 0xbb410d821702ee 0x19dc23984710d02 0x19e422885f3093e 0x5de33c84510b3e) (w 0x18fc30686ef0895 0xddc18e827b068e 0x1abc33b84730efe 0x10d421e88cd0776)) (q (w 0x5dc02384650606 0x169a0bbc67f08ae 0x242a18ec4ef117e 0x127c23280b9010a) (w 0x1144127859e886b 0xc7623886ef063a 0x112e30684510c35 0x5dc4e080b90fa1))) (q (q (w 0xc72239c49f08ca 0x1ecc10e8473086a 0x119433b81771382 0x167a0bbc2b1093e) (w 0xf042bb42b19406 0x54402889d2863b 0x586142866f02c2 0x90a21ac7370a29)) (q (w 0xc0c421418d831a 0x141c22e850088e7 0xba6174889288bb 0x23b414089db1175) (w 0x26041ca460b91be 0x147c297852b0a4e 0x39603c80e48a3f 0x15a233cc8790ad1)))))) (q (q (q (q (q (w 0x15fa33fc4e100f6 0x1a0628e85bf0162 0x169a0b2c1651165 0x1e7a343c59908a6) (w 0x10d4297468980f6 0x17562ea855e8d27 0x15cc2d081f10c25 0x198434982528d2b)) (q (w 0xfc2e346978a32 0x8ac2c846998a56 0x1bd234dc6c709ee 0x1a7615f813b10f2) (w 0x1a7e29084530a61 0x1a8e1bc88f306f5 0xa9c16d868f0e81 0x255c32346a58f52))) (q (q (w 0x1c9a16ec05305ba 0x1d5c4ab816f0d1e 0x14c2cd86b70e8a 0x504503826e8c8f) (w 0x14c00c845f02de 0x1942323c6470172 0x166c32380630d1e 0x1cb40b7464780a6)) (q (w 0xb72357c013002a 0x1aba16ec6470756 0xb7407880f30172 0x6e413942dd80a6) (w 0x281440385a3041a 0x165c0ab83f50af6 0x4c04581a10cb2 0xb742cc86250536)))) (q (q (q (w 0x14c07980f1014a 0x83602980f3002a 0xb762d0840f0b39 0x171a323c0170cb1) (w 0x20c29346af939e 0xd4c2bc46b38ade 0x1ad622a85a686a7 0x1392195c9e90655)) (q (w 0x20e4196856f00fe 0x13bc22a84d6865b 0x1afe505857e8d77 0x4cc096813110ed) (w 0xcae17b832a8d83 0x1b0e25b84550999 0x1b1e2c784610bd9 0x1b262ce85490b29))) (q (q (w 0x1b2e0d881b31205 0x124429546d3928e 0x3e411686d28dab 0x149c33086d48daf) (w 0x14ac24585308dab 0x78a36cc6610a52 0x6e429d8515026e 0x1b6432f82150a32)) (q (w 0x134410186610312 0x25b436c41e38dae 0x1b4e09586d28daf 0x71421984930429) (w 0x119c21e87090a5a 0x14a44e083cd0a62 0x1464298822b0d5a 0x113c3848428879b))))) (q (q (q (q (w 0xebc0dc81c50a5a 0xf3432f8959042a 0x6c410181890a62 0xf3629280350d96) (w 0xb0a214c1410341 0x149401a84678d5a 0x4c04c44939382 0x764249853b0036)) (q (w 0x1b5c36583cd03be 0x78e07b81e309e2 0x1b2c10a839112f9 0x80c0c4865f12da) (w 0xf364e082c28723 0x1b4c4bf83910db1 0x106c26e439183c6 0x14a61ef83d08927))) (q (q (w 0x197e2c5840d0b11 0x76e05081db0135 0x1592365c68505d9 0x11a606f808308d2) (w 0x1b4e2b081030969 0x1b5e2cc8103097d 0x282236dc03f1169 0x10ea370c26d0966)) (q (w 0x10ee295852f1302 0x1b9623d80fd0d25 0xc3a326c64d0b29 0x14c0d086e9802e) (w 0x154621185508de7 0xb4237bc4510b4d 0x343c246f99226 0x441ed86f88dff)))) (q (q (q (w 0xa6c02686d1001e 0xb2401b86ff06f2 0xf4c2b046f98eda 0x6402682ed0b3a) (w 0x1be41d783b90eda 0x1b4413043d38b2e 0x1b463b6804d0592 0xf4a35ac6b50af5)) (q (w 0x2e435a43d3880e 0xf4e34386d107a6 0x6417684950b39 0x3c008891107a6) (w 0x14417643d3809a 0x167400c841d0726 0x166424685a6892b 0x3c0088911092a))) (q (q (w 0x19a42b044958032 0x165c1e98519006e 0x7fa343c495080e 0xe143bc80f906ba) (w 0x1b4607b859b0702 0x1be61d682e30e99 0x13643dd84a70ec5 0x1be41a3832f00fa)) (q (w 0x1a942ca8a090da2 0x16742cb85190b36 0x101c34380f71222 0x1400883d3092a) (w 0x1f601b800d001e 0x14aa197c2ef0589 0xf4e2d084c70206 0x26e22cbc6d30a29))))))))) (q (q (q (q (q (q (q (q (w 0x77c06946878036 0x2ec1c3865081a7 0x2ee13188810602 0xb21c3c0b106d5) (w 0x14b4264802d8072 0x69401644c98b6e 0x696188809a805b 0xc46303822b0a09)) (q (w 0x187a328c6d70a41 0xe4295461f8312 0x40429746d1898e 0x3438946d389da) (w 0x69618b81a48df3 0x1bfe270845309dd 0x166c29280fd0a05 0x6c01a80668a4b))) (q (q (w 0xe522cdc2ef008a 0x74c342439584e2 0x5a425041d38d9a 0xbb427e85070e07) (w 0x14142098411081a 0x68c0d384988e0b 0xbb40d389988933 0x1c1620787048e0f)) (q (w 0x1412389c12b0ee5 0x23ba38ac4fd02c2 0x5e449947198026 0x6bc24c84af00be) (w 0x93c12680f70346 0x142423d800f0012 0x12bc02184f28e37 0x93426f81af034e)))) (q (q (q (w 0x12be23d85090e36 0x36e476814101b5 0x137e32c83f70a0d 0x6e427f87ff09e1) (w 0x137c21982bd009a 0x113409b843d068e 0x14141ef84030ece 0x143c34d870501b6)) (q (w 0x142428684f508f6 0x13d2257c93b095e 0x12bc17684130812 0x143428483df1276) (w 0xf5c0a9894e8813 0x137c486867489bf 0x1b740f084328ceb 0x1c5c267809f00ee))) (q (q (w 0x2294131886f09fe 0x4dc00480170ca6 0x13d449d850d0a06 0x102428287190cea) (w 0x133c51b80a080ef 0x13fc2268347069a 0xf5c005828707ba 0x11ec33a807707b6)) (q (w 0xbb420485050e32 0x1424286893b095e 0x786248850480ef 0xf9203bc07709f1) (w 0x19a20aac29702aa 0x7820c6c253031a 0x1dc24e85070772 0x18743b1877683c3))))) (q (q (q (q (w 0x13f413880470606 0x1414281826d0d4a 0x141446480770772 0x114c28385010772) (w 0xebc28681e108a2 0x142449d850f00ee 0x142c23b850e80ef 0x1424382807780ee)) (q (w 0x104438a41e19276 0xfb42798077081e 0x142449d81e109ee 0x13ca0f0c4f90a1e) (w 0x104c28284fd02c2 0x1dc284840f0822 0x8f41b484f680ef 0x1de0f080f700ee))) (q (q (w 0x15d20f0c0130fad 0x9bc14bc5a3046e 0x3a607d80e887af 0x168c02b80950ab1) (w 0x2540fd8616812b 0x168a04ac5a309d6 0x104c30840fb8b02 0xd5c2ed41fb8ab2)) (q (w 0x48c28543ed8f76 0x14fc2644409870a 0x15c2d185590bee 0x12be06b81fb01f6) (w 0xeb4177806b0b91 0x16dc29f84af023e 0x15c2d185590bee 0x3ec2fc809507da)))) (q (q (q (w 0x9da035c1fb07ae 0x254035852d022e 0x7ec1eb88fb0906 0x15c30c86110812) (w 0x15640fd83d70906 0x334051406b8b46 0x4c0068658812b 0x6b60d681c081f7)) (q (w 0x1ac14b83250aa9 0xf6202bc1f100ae 0x227a035c151028e 0x50429d414785ce) (w 0x186414b819682a3 0x15c30b41978c22 0x65c2d186190aea 0x168420881ba80af))) (q (q (w 0x5b60c4816c832f 0x70626e841109d1 0x13ba0fdc9f5088d 0xccc3b184e1091a) (w 0x19142718777113e 0xfdc277427789ba 0x139427384150c8a 0xc962328648852f)) (q (w 0xb6c14b86910542 0x138c3bb84dd06a2 0xa5c20684e8852f 0x103c13b429789ce) (w 0xa8c34884e509d2 0x1ddc26e82db052e 0x15a13bc35109c6 0x12420fdc4ed03f6)))))) (q (q (q (q (q (w 0x273437f82978c8a 0x1394271834703f6 0x11dc02b41fb89d2 0xa8613b84e90822) (w 0xa8425983331011 0x7ec1a8835509c6 0xea41b441fb89de 0xcce11e84d70543)) (q (w 0x123c27741fb83f6 0x7ec273833304ee 0x135411b84d883f7 0x9de08c880a846f) (w 0xcce11b86bb04dd 0x1394176816109b9 0xccc20784130822 0x1fda199c23709d2))) (q (q (w 0x3ec3eb43098612 0x139c17684dd057a 0x138c20684130822 0x189c14f86fe86ab) (w 0x13a41aa826e86d3 0xccc11b81fb06d2 0x8de488805683f7 0x6fc39a818b040d)) (q (w 0x81e24984e48317 0xee25a803b0ac9 0xcce274807f0ae5 0x5741aac07b03f5) (w 0xec61d8805686d3 0x21e043828d0ef1 0xfba146c3550f39 0x5dc20a88cd0762)))) (q (q (q (w 0x84c30683bb061e 0xa6c302815702d2 0xd56141805105c2 0x17ec1aa81e112f1) (w 0x232c06041e180a2 0xa0c02885fb0e5a 0x26d420a826e86ab 0xd5432286050c1a)) (q (w 0x29418e41e183c2 0xc7625081e10bba 0xdc02980e30a5d 0x19142a143558c8a) (w 0xd561aa85a5043a 0xd54322847d0429 0xd564bc81370aee 0x1cf21d8c0510e7d))) (q (q (w 0x1c4410c895d00a2 0x9e418e43d78762 0xec40be895d045a 0x1b4c2d242799166) (w 0x4c004809907db 0x7440ea831d01ee 0x25e406b83b112ba 0x7461eb8279042a)) (q (w 0x169426581030639 0xf5c45981d10362 0x1fc49084ec83a3 0x1cac2bb80f706aa) (w 0x12840f080130bba 0x74429780510342 0x5e44a841d187ae 0xbbc01a8065033a))))) (q (q (q (q (w 0x149416a804b02d6 0x1044176859501ee 0x5ae07c86610826 0x5e633085a104de) (w 0x12320cec5a708aa 0x54c05141d58822 0x16520a9c15507ca 0xbbc03141e186fe)) (q (w 0xd1c288856084f3 0xc0c4a48047075a 0xc7607b82f70602 0xbcc16586e10139) (w 0x5e204ec2e31292 0x2720bcc07701fa 0x252418083750536 0x27603e8279075a))) (q (q (w 0xe0c3bc802307a9 0xc743b142cb8742 0xb2c16b809d0f76 0x82c03e827903c2) (w 0x5e422884530b3e 0x3f416985a102d6 0x3e416a852501ee 0x1b94383409d80ee)) (q (w 0x1984137817103c6 0x8ac295802b05aa 0x1dc04e85310a32 0x139c22884ee813b) (w 0x173422885c482d7 0x78622885fe82f3 0x78e0bc82711202 0x16442c4848b0b15)))) (q (q (q (w 0x130c081859c84f3 0xb3e3cc82ce8597 0x14220cec19d0af5 0x13a42f485730152) (w 0x5f441642d38a56 0x404256417f82fe 0x40c268431d8962 0xf8218ec31d0216)) (q (w 0x1ae402b43558442 0xc0e181805686eb 0x15a0e2c1c500ad 0x10cc02b437f8886) (w 0xec621880568743 0x15a1eac43900ad 0x108c1df43b98772 0xf5e2178056877f))) (q (q (w 0x15a0e4c4230391 0xc0402b42ff85fe 0xc1e21183068603 0xef2185c4230615) (w 0x1e9402b43bd8846 0xfde35e805687df 0x15a204c80900ad 0x108c43a44158c72)) (q (w 0x10c62598056885f 0x15a18dc31b00ad 0x1eb402b41d783ae 0x10e641b80568867) (w 0x15a0bdc17b00ad 0xa7c02b444390fe 0x111e4b88056853f 0x15a23ec42312d1))))))) (q (q (q (q (q (q (w 0x265c02b448b918e 0x12463d08056891f 0x15a249c76b00ad 0xac02b427384e6) (w 0x12b64f380568057 0x15a257c42311f5 0x108c4e144b3939a 0x133e32a80568993)) (q (w 0x15a15dc2bb00ad 0x100c02b427b84f6 0xd9621183648807 0x15a271c42310c9) (w 0x108c43844eb922a 0x120e211848289e7 0x189a22bc42308ad 0x108c35144f78846))) (q (q (w 0x1406370805689ff 0x15a239c47300ad 0x125402b407d80fa 0xb5e16b8056892b) (w 0x15a05dc0bb00ad 0x108c1844407880e 0x21e04380568613 0x12e202bc09d00ad)) (q (w 0x7c4363409d8fd6 0xea445d44239396 0x13404580f3002e 0x140e14188608753) (w 0x1194281839b04dd 0x95431b83a90cb2 0xea602689250172 0xbb2281c48304dd)))) (q (q (q (w 0xbb220cc4750832 0x16f42f344758c8a 0x144623b85788a17 0x39a292c6410c62) (w 0x1904288452d822e 0x48e09184f48a23 0x13d42b080fd1091 0x1eec04a83ac8a7f)) (q (w 0x15b403080958062 0x26ba2a1c53f01ee 0x150c2aac949074e 0x150e29f80f70ada) (w 0x15b407b85550a7d 0x156600685428aab 0x3dc2c6848d0ad1 0x129c3bf45758af2))) (q (q (w 0x128c1ec856f0aea 0x18c41a3856d0f76 0x25403444a7808e 0x155429f80f70ada) (w 0x2dc194855e812b 0x18c42bc84a70aea 0x4404a83570a7e 0x15942ac80a1001e)) (q (w 0x11607b8543008a 0x3540a681d91155 0x25241c686f100d2 0x99c29f80f70ada) (w 0x9ba04ac045012e 0x2543dd409786a6 0xc43dd40958ada 0x25629f856d012a))))) (q (q (q (q (w 0x21404d80c501d9 0x31629f809501ee 0x1c406689490759 0x22ac37e855e81db) (w 0x19c208814d0652 0x3dc2cd800d0aca 0xeb4064856d0af2 0x3b404d802f1292)) (q (w 0xbe07b856d0a7e 0x15042b7834b0e99 0x2243e583d9008e 0xbbc2b280150026) (w 0x54c1d682e300ba 0x26c01782630716 0x15b4062857301da 0x254022853f01ee))) (q (q (w 0x534006805e805f 0x1bc406a81d91156 0xbc29f80f70716 0x18202ec0450126) (w 0x15b402e800d1292 0x1a202ec02f01ee 0x15b44a481fd029a 0x1c40ed802f008a)) (q (w 0x25407b805d0136 0x7f2017c01b0a7e 0x16c2e9404583b2 0x8e01186a10062) (w 0xbe01782550b2d 0x95428a81010ac1 0x15e2017c02f09aa 0x16e2af802f0cf6)))) (q (q (q (w 0x15bc2b9840f0a21 0x1f043b782cc80bb 0x145401784b50076 0xe142b282550cc2) (w 0x17e12a82c28077 0x172049c7e50a21 0x104c2a0809302c2 0x126202ec5110ae6)) (q (w 0x11543ee837102ae 0x6ac05740938442 0x1f7404981f903ee 0x15ac01b857300b6) (w 0x145401785630a6a 0x15dc2af82550cc2 0x7dc0d581268127 0x15cc02d87dd03f2))) (q (q (w 0x15ac04980e1015a 0x145401785630a6a 0x15dc2af82550cc2 0x19e2049c5790ac2) (w 0x25cc2b44095870a 0x15e2056c4530a66 0xec2b440af83aa 0x10441648055015e)) (q (w 0x15cc12a866105ca 0x15615289728077 0x15ba057c09500bd 0x103c2a089ad0772) (w 0x3162b984131046 0x15e2064c3b91359 0x2bc01d8565015a 0x9bc02e8093018a)))))) (q (q (q (q (q (w 0x24c06282550cc2 0x31402f403b80ba 0xcb202fc05d0126 0xeb41a3835d0872) (w 0x1594023894904d6 0x14cc17b83030602 0x15a44b9894d054a 0x17c04a84530cee)) (q (w 0x15e401d84b5023a 0xee2b6805d0126 0xe9202fc669008d 0x7c44944095820e) (w 0x2be0a184fc815b 0x14aa062c24104dd 0x3dc40540ed828a 0x76622d81cc83ab))) (q (q (w 0xb3626581090a19 0xac624184950561 0x2e400c838f09e5 0xcb637b859e85cb) (w 0xdc15882e500fa 0x1040268545058a 0x640a242b18eda 0x6602685450562)) (q (w 0x16942b0871709b1 0xc6c18183f68563 0x37a1a5c29f05cb 0xd1403c82a1005e) (w 0xd2c15283bb050e 0xa7c1bb80a5099e 0x1ddc18187270a2a 0x25a150c29f0ada)))) (q (q (q (w 0x157c11e829f0c62 0x15b424b40978542 0x13d204bc29f012e 0x6ac0d642a188f2) (w 0x1f741a4805b03ee 0x15e41a985610aee 0xec27a80a70ae6 0x157c11e802f0ad6)) (q (w 0x16e04b80470102 0x162a0d5c27f0269 0x10fc21541ad8822 0xd260b483be847b) (w 0x5a41aec04d0851 0x12841a483b286e3 0x9bc31b82548693 0xdc41a4839b08ae))) (q (q (w 0x1a6c3b285a68693 0x4cc096890886e3 0xe3e137838d8262 0x17f2214c40f0be9) (w 0x11e61c785e308a6 0xf1421487d90be1 0x11e623c84298786 0x263224cc3851299)) (q (w 0x1fbc2e084430a52 0xfe42fd82ed0bea 0x111c2f986a90ada 0xe3c4f086c108a2) (w 0xf0c23c86ab0852 0xf1c1e282690792 0xe340988133025a 0x3dc06782d4825b))))) (q (q (q (q (w 0x1ebc180826a819f 0x1cb437c82b3077e 0x4c6096800d07b6 0xeb2099c6450ab5) (w 0x1102134c2ef023e 0xace00680150e5a 0xc041c6c4570c91 0x5439686f905b6)) (q (w 0x4c409682b3001a 0x15ea098c0150026 0x60a159c3710d36 0x9ba0c1c2670626) (w 0x1cc2015c02b0d3e 0x15e42d3861b0206 0x1b2a189c453138a 0xb410e8423014a))) (q (q (w 0x12fc128825301be 0x14f42f085990dae 0xb603c803d0626 0xbb2189c13b0485) (w 0xb40d182c512d6 0x802016c0130c8a 0x53406780a30236 0x5d40db80c10066)) (q (w 0x19143e5897901f6 0xce003801300f2 0xab4015802d04dd 0x5400682e104ce) (w 0x1914098830b060a 0xac18b8032805b 0xab411b862b0c8a 0x23441e873905c2)))) (q (q (q (w 0x4c1828267001a 0xb400a81310616 0x17a420785e48057 0x20f439c8268805b) (w 0xae04681310056 0xb7a019c2ad0c9d 0x34187808d94ba 0x33e096802b0672)) (q (w 0x15ba046c12d0119 0x103c4fd852707d6 0x60c16980770586 0x120c18b82ef0756) (w 0x19640fd82db05fe 0x1964060866d025a 0x4c616f82e10e5a 0x14ac263847f0b41))) (q (q (w 0x120c1778645028a 0xbfc044813105da 0x3439682df05b6 0x1e43228013019e) (w 0xae096802b0672 0xdcc42740cf8116 0x33c18583ab0d06 0x5ea067c02b00a6)) (q (w 0x1c4c1fa8169038e 0x25ac0d08625061e 0xac0298013002a 0xb6c067830105de) (w 0x1bd40f340cf825a 0x8dc40d80e706d6 0x3ac170829b055a 0x95418f8183014a)))))))) (q (q (q (q (q (q (q (w 0xb9c17782f700f2 0x33c176802b062e 0xb6c180868d0c8a 0xd3c1d58013025a) (w 0xbfc02382f700f2 0xca075c12d05b6 0xbdc03c833104da 0x204c15840338602)) (q (w 0x1bfc4e2869d020a 0x10c403b862b04de 0x206c027801510be 0x3ac1d582550066) (w 0xbac17f8301008e 0xb6c19782e705de 0x191406782ed0056 0x2e41854033825a))) (q (q (w 0xcc01588170116 0x159c26b40eb8756 0x1bbc49484b70af6 0xbb401580791036) (w 0x3ac1d582550c8a 0xac17780cf0066 0xcc4023402b8df2 0xbdc03c826d0672)) (q (w 0x33e40f85188067 0x195a075c12d04d5 0x4b431f4131825a 0x60e09682da82eb) (w 0x1f120dbc12d0eed 0x4b43294201825a 0x9ae09687ba84d3 0x4d2156c12d0811)))) (q (q (q (w 0x4b42184135825a 0xb0e09687d68563 0x10e2169c12d0cf9 0x4b44a442db825a) (w 0xbae096868e85cf 0x12ca185c12d0925 0x4b4255431f825a 0xaee09682ba865f)) (q (w 0x1de213dc12d04f5 0x4b44b04339825a 0xdc609686a0869f 0x26ca01ac12d0069) (w 0x4b4174438f825a 0xf0e096860a85d3 0x22021e2c12d0c75 0x4b428043c7825a))) (q (q (w 0xf6e096859a8793 0x21a05dc12d0175 0x4b40114087825a 0xfae09684968047) (w 0x70a096c12d0355 0xcc4186806f0006 0x37c01382710a92 0x152c10b400381c6)) (q (w 0x2152037c21d0492 0x19841768419083a 0x16ac041803c8357 0x1f6c01589d68387) (w 0x92622885ba842f 0x10b2186c22108c5 0xfe612d825d08b6 0x118412d8259070d))))) (q (q (q (q (w 0xfe61fc857c870f 0x16e2204c3dd0e9d 0x1bec32544239192 0x97412c87b68853) (w 0x312216c5bb0b6a 0x113c2dd40c58826 0x104c120826f0863 0x232221cc5470b6a)) (q (w 0x110e2da825d04ae 0x49c1ee81cf0891 0x16bc09b813909d6 0x48424384290a72) (w 0x80c000815702e6 0x16cc22185b103e2 0x136a000c21d0a8e 0x6e405081e50122))) (q (q (w 0xd1c25683a10066 0xee4224844d087a 0x137c1ee815501ee 0x64c09b823709d6) (w 0x69c20982410002 0x16c41dc81f10b6a 0x16cc2a385b90886 0x16d40d38241049a)) (q (w 0x94c2a385b903e2 0x69c12085b903e2 0x151c21685b50b26 0x3142a340018872) (w 0xc0c3fc40338b6a 0x11542dd4091854e 0x42be8033018b 0x85c18d83c28003)))) (q (q (q (w 0x14416140338772 0x108a093c0fb0243 0x16d42d8825d04ae 0x324062857c8273) (w 0x9242d940c58002 0x31609c8431018a 0x1c0c0b9c49d0b65 0x31409c86370b6a)) (q (w 0x6da0c9c3f90002 0x18dc1374147828e 0x64c2d48411018a 0x217427d41938b6a) (w 0xdac28d80a50156 0x2ae12d8259070e 0x1e403f892109b5 0x16ac0e1803d0a36))) (q (q (w 0x31405585ad03ae 0x64c064857d0772 0x201ec0010272 0x4e40c983b90766) (w 0xb4401b803c8003 0x95c00085a90822 0x3140b985b504b2 0x62b186370b6a)) (q (w 0xa0410b83510261 0x98c18282ac807b 0xee445282b11176 0x5c4a740ab846e) (w 0xdd41dc840b0252 0x3161dc80ab056e 0x4c605584a90559 0x4c413382851039)))))) (q (q (q (q (q (w 0x10ca055c0ab0772 0x31405583f304ce 0x8b415d40ab8262 0x6d2062c27f025a) (w 0x1f2096c7c702fa 0x128c1ec83bb049a 0x5ec03480e70346 0x154400780050022)) (q (w 0x8c44cf80b70422 0x874096812b0252 0x47401882390312 0x20b41d187c68253) (w 0x99c0c4811d0252 0x1094224411d8062 0xe141d6412988e2 0x27e40fa81288257))) (q (q (w 0x2241ec84f707ba 0x21bc009857900f2 0x4a62278347050e 0x14c427b829d0b4d) (w 0x113c2bc808b0112 0xef44d682ed13ee 0x4a423884af08ae 0x4c61a3833e825b)) (q (w 0x11b4279875301e9 0xef44d682ed0276 0x181c23884af08ae 0x4e622785790252) (w 0x9f4075870107f9 0x4e4298803f0686 0x4c417e834708da 0xef44d682ed0276)))) (q (q (q (w 0x181c23884af08ae 0x120c22785790252 0x4c444b85cc8263 0x4b62278347025a) (w 0x3dc266801b03fd 0x32c07080e909de 0xd1c23882670a1e 0x173401f8553089e)) (q (w 0xbb4227848301b2 0x115c09483bd135a 0xa4a074c471095e 0xa6c1b9833d04da) (w 0x2941a3846d01d2 0x3642e6803f016e 0x4a41de89ad05da 0x2e4298847108ae))) (q (q (w 0x3942278483095e 0x14c406c85cd007e 0xbb409680a50172 0x115c2418471135a) (w 0x15e409483bd095e 0xb9c1d640e5889e 0x4a627984ae81d3 0x120c15281b70fed)) (q (w 0x120c094837308ae 0x1fdc11d82008253 0x11c40ad85a6825b 0x14c401f84f7089e) (w 0x1e407d808b05da 0x8ec2f583430b9a 0xaf417e80eb04fa 0x115c22784710fee))))) (q (q (q (q (w 0x14c2098c483095e 0x2dc05c850f0196 0x12bc2278483014a 0x5d427b84f30197) (w 0x12bc22785790262 0x22443784888263 0xde406584ef06ae 0xfec22785790582)) (q (w 0x4c4241812908ae 0x22c1cf83428253 0x120c05c82471256 0x1a242e64131895e) (w 0xe1415e89ed05c2 0x11c40b482ed036e 0x8ec27b827d06f2 0x120c1bd82fd01d6))) (q (q (w 0x15e40948457095e 0x4c622781310a62 0x8ec3fb82fd01d5 0x4c406584ef02ea) (w 0x32e22784830af2 0x268a098c1870a61 0x2e404580f5006e 0x5a4176815708da)) (q (w 0x115c257848308e2 0x4e622785790252 0x56e23684710331 0x56c01f81390a61) (w 0x4a40b482ed02ae 0x113c2388457095e 0x181c14387468273 0x39409c81370276)))) (q (q (q (w 0x12bc238816905da 0x169c0f8812908ae 0x3964fc844f0af2 0x13c266813113ed) (w 0x173414182e105d2 0x113c065826701ca 0x4a40b482ed02ae 0x32e2388457095e)) (q (w 0x169a072c1b70259 0xda4122812d8202 0xa942bc80e509ee 0x5a4176803f01ae) (w 0x173423884af0252 0x115c24180cb054e 0x1c3c26640cb889e 0x11b407781190b4e))) (q (q (w 0x32c29880b902ae 0x12bc094816905da 0x11c42418457089e 0x2e404580f5006e) (w 0x120c25780cb0a62 0x1c4409a40cb889e 0x3960b485ef123e 0x136425c80ff0a31)) (q (w 0x41c2d340f5863a 0x2cc46d40ff8a1e 0x14c2094c68d01ee 0x3fc094812d825a) (w 0x177c48084bc81ff 0x14c207fc61b01fe 0x41c080850f101e 0x3fa094c5a701ee))))))) (q (q (q (w 0x42c28789c50222 0x120c05585a7020e 0x4b409484650d1a 0x41e055846481ff) (w 0xee427584090741 0x79c0dc813702ee 0x11cc232411183ca 0xd1418180aa8253)) (q (w 0xc342c54131850e 0x18542d085730c26 0x62431583368273 0x11c03c82d282b7) (w 0x5d60c8825282e7 0x13a4023835713ad 0x15cc03c807b0106 0x1a5419b817501c6))) (q (w 0x105c324417b8c3e 0x646322848c830f 0xf0401b80a501c9 0x19140f241938cd2) (w 0x70e3e488628333 0x4c40098287046d 0x39f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,155185874952025959905368638676399080857622),(12,842260551090184256),(16,7969898751338826875028),(17,5903665252850925150345),(18,83568722706455),(20,1193225992035504769351963476334033625973735442),(21,14161666199),(22,126458467835994),(23,442401),(25,1058472920455176306),(26,113811332997265),(29,1286198),(30,127008023109774),(34,12685090984),(35,1753174),(42,8670960626971792859293),(43,86871888511009),(44,36574175502955779451183151),(45,8080511636491261435927),(46,942134),(47,963800558974787598),(49,1058466322915647630),(53,127006882013353),(54,34456821090472030252523530),(55,463036121546813622375535616031),(57,65289853400927223210492040),(59,1277980),(62,129202213765184),(67,1049460223642288242),(70,8080642294217038151822),(72,1058466323385409650),(73,1523766),(74,70730203912486711772586013),(75,120410952581174),(78,9664143376),(84,409857804741091353),(85,129208120197234),(86,4464630015532946874390),(87,62265435445620908900155424),(93,581898015011997952938223976562),(98,576936582046189323273158901874),(100,1058472918575865970),(101,14429413491),(103,86865445388318),(105,66497598520821549844570252),(108,129207784661199),(109,15503999151),(111,279240771163602966),(112,279240771163602958),(113,279240771163570190),(114,1058448728514576526),(115,1245241),(116,990910679505698961),(117,14228750536),(118,711635815494967326),(122,86871620321313),(124,86871888822305),(125,129205167054999),(127,558513977450307609),(131,127008223748210),(135,113810125070489),(136,571965477083424347134368342038),(138,10671562897),(142,36558171699346267516542390219712897071),(144,118211392954518),(145,47152719159931460846477344),(146,127005405601937),(147,1058464123825119407),(148,8634116676217560064114),(149,986407079609893021),(150,86869740363801),(152,1058472920454709362),(153,8117553791803418992662),(154,12081004712),(156,102262098083872),(159,1040428282691272873),(161,292766415130460189),(162,67077793103919),(163,1058465223873781958),(168,1058472918575866001),(169,8597155625830064529556),(170,1908873),(172,4464404830053214715921),(173,126452025008175),(174,117658348617751),(175,3947959048583220944910),(176,15503843503),(178,129204428857517),(179,126457662619710),(181,128653062004760),(182,128654404575279),(183,1053944579131490446),(184,102265185591326),(185,1040445322906222615),(186,33550089850289508216733711),(187,15704932475),(188,128656685883470),(189,512544052634009120572799451167),(191,544757696995631995089851752600),(192,1067481765285863566),(193,14228791503),(194,8744747595017273712788),(195,128658297176186),(197,302092128416821739677337133103),(198,26296534932601733705367583),(199,34760712756848120325087279),(200,8389509211),(201,71031291772820798623186975),(203,63227220721723),(204,30790016974870),(206,837756402579013665),(210,7859263322892843270280),(212,4169428061659701960721),(213,783713204232380446),(214,102262031114298),(219,14564384972),(221,7718420539),(222,68727060914235),(224,113259899117592),(225,1040449724912812182),(226,102816485367922),(228,12081062003),(230,67077793079343),(231,129208120172658),(232,932347938948333688),(233,8670811983992618975386),(234,118208171483169),(235,1017933926738903154),(236,63229502382127),(237,7969808679346279465096),(238,702645114417717281),(240,1053968765031506022),(241,8634112167668318134343),(246,13892837529),(249,15638077608),(253,14429650968),(255,65289816399338940839149704),(259,1035941174194331672),(260,102815008792726),(261,981871590655082529),(262,8670902055984361103424),(267,127008090284239),(273,562985691509096480),(274,87971601793177),(275,14698143901),(276,12550660253),(282,562985691509096496),(283,1058472919313989746),(285,14430052505),(286,37783396492986990186684471),(287,409860003831472142),(289,391843957598109727),(298,1302582),(303,1058472916629209118),(304,8188182592),(306,648561781346000934),(308,127008761249990),(309,14564294809),(311,8188182590),(313,1017933376915914866),(314,1058472920723611790),(315,14429708433),(316,128655343206458),(317,69823546729544850863652978),(325,8707921672962785812686),(326,83566574952471),(327,118211392823450),(330,15704383567),(331,8188207207),(335,120411020517490),(336,5755649893064356651030),(340,1053962173465305230),(341,1035907082286850064),(342,1058472920253874290),(345,12483526717),(346,981886980864598043),(348,644071375254192175),(350,14497276047),(351,126458467934310),(353,118211392749710),(354,9664077871),(357,1035907085977788447),(358,702640714760593441),(359,510079054068609184283968978991),(361,1040449725315334286),(362,86871888756769),(363,120410952900722),(364,963800558974787610),(365,1058472920589369458),(366,15435948096),(370,1017933926873358450),(371,14228791441),(373,121510733422799),(374,11677450286),(378,10671562894),(381,4612230989720387510304),(383,118211795902578),(384,120410819158130),(385,120410953375858),(387,117661972979827),(388,981903480452710515),(389,986406526230118514),(391,1053962173465280654),(392,1035913683047817277),(393,3800421123141765816351),(394,14698537165),(396,927827290380312637),(399,129207314866290),(401,73752592536779443454320793),(402,15705260142),(403,8188182587),(404,8389509179),(405,69521020081684069051203671),(406,15704481856),(407,986407629835854027),(408,47834259308566),(409,83570400616471),(410,923324245609709713),(411,67077591801903),(412,14832853192),(413,571996609764109536384212213782),(420,1040434330005135475),(421,124259512541298),(423,121510599254173),(425,12483256374),(426,4612203968122623287322),(429,13825065017),(430,127005338452127),(431,7600743172038122463310),(433,1022377595532795942),(434,113257550340174),(435,2398355969803313946646),(438,7600409874877156548640),(439,10671570977),(440,14832697501),(446,127558852731055),(447,134704470073458),(454,15704416366),(455,98967926169768),(456,6899870500373311791134),(457,126457662529600),(458,4464621029226292305958),(459,5829855736013531766816),(460,126451353772071),(461,15705161839),(462,6457126073473285160992),(465,12148154542),(466,1053962169773678616),(468,118210050777247),(472,134155586912370),(474,409860003831472150),(475,544965794837291033),(476,129208120270962),(477,15705358563),(478,15436898419),(479,15705333875),(480,391843406298734618),(482,129206845038734),(483,1058466322848104590),(484,71032288036674493754171456),(485,927828394321231905),(486,128653464551454),(488,3837386685927263756335),(489,86871083188257),(490,1099002567986659442),(491,124808731189362),(493,113810192146577),(496,517946946456313882),(497,7932816109807967150113),(498,15638003880),(500,684626315714240545),(501,121510733488343),(502,86871620124705),(503,1017933926604423282),(504,544999332425162777),(507,124259042738290),(512,684582881649360928),(513,299615947951673170663626432550),(514,7600842271569211555862),(515,120410952818802),(522,1058473471284658290),(523,128658297176175),(524,11677851755),(528,7382720571),(533,4280162589091381600311),(535,1058466323318284403),(538,86869539233822),(539,128657491189814),(541,8486430102297628041246),(544,15705358447),(546,85769423659067),(549,15704481912),(555,15704481907),(556,463901001410535438),(558,1053962170042114076),(559,128655343706176),(561,4464404833902378016800),(562,15705260155),(563,113260301860894),(564,62264992764293885437665306),(565,128658296397871),(567,292751570045681678),(570,1425454),(571,68727195156542),(573,85766269509660),(574,66528306159728),(576,213862662881379),(577,14630740083),(581,124258908323954),(583,8670956121171934175346),(584,986407080079573106),(586,1058465768796995648),(588,120410617634973),(589,396364601467789337),(591,15704998011),(593,15638143153),(594,111611974123661),(599,12483256435),(606,544983388365709337),(608,463901001544753174),(612,837756400364838942),(615,990912328974811250),(617,4058747614811778531342),(625,846779546363838579),(633,102815746965619),(635,83571139043352),(639,986405979695562867),(641,119854485848126),(645,128657491091546),(649,4464630029828476837910),(655,8486466157486952202270),(657,562999985160208413),(658,14563565622),(660,36574175471421786570547247),(662,10805829689),(669,1058448728514674833),(677,806192165813674015),(678,67077390450735),(679,68726657892399),(680,119861197004915),(683,2914864803867114258449),(686,118210788794518),(691,292764765258981393),(706,127008022667414),(707,126456320450662),(743,981902372550991895),(744,644062579161038879),(746,12482723897),(747,67077793243198),(748,391858252256043039),(769,87421241901089),(783,126452024983599),(784,15436726383),(785,1035906536960811024),(788,8188182575),(789,15436464239),(790,8321900591),(791,292764765259038737),(793,5756032738067560767504),(794,17044175241230),(798,118761685909711),(801,711647911263723535),(802,63),(803,1058455326389821582),(804,999534),(806,927828394858102817),(808,981871589849776161),(812,1058448728514674830),(813,4464621008333423632416),(814,127008761258159),(815,128655343607866),(817,128657491705979),(818,4538444013425616412704),(819,126457662529583),(820,391843406298734606),(821,4612167953620597465117),(823,127558852591791),(824,113812742217870),(825,87421241925774),(827,15704481846),(831,981868287690530839),(832,8043708259925788049435),(833,932341340871843994),(834,1058449279075868826),(835,7969745628951496261777),(836,2914833287466285522969),(837,3210012722241076453390),(838,14631256187),(841,10603667486),(842,917561),(843,86864640081950),(844,927828392173494287),(847,119857371635742),(851,842269349196734606),(854,113260301770782),(855,1035941171509780551),(856,986391133402873998),(857,1035914782559625239),(858,12483256384),(859,932341340804694166),(861,102264782938136),(863,113262180917326),(865,102264246067216),(866,128653464559646),(868,8486430063813982683158),(870,1058448728716075162),(871,113257147269167),(872,711647913478316047),(874,126454441394206),(876,15704768542),(877,27505977274564523627634717),(878,116560246309013),(879,66196252509633430609363084),(881,355810761995763743),(883,15704899695),(884,1053962173465026702),(885,127007553347743),(886,4611978786491785805853),(888,1515693),(889,8634058125026035843231),(892,13960339607),(895,119856968982552),(900,86869271273502),(901,467996951341241270804879163528),(902,128649974456375),(904,102816485294234),(905,12148154512),(908,15503999127),(913,83567246254135),(917,113810192195734),(919,2914864813214439653390),(925,252231819058208790),(926,103915594293390),(927,96218677321870),(934,463918595744325646),(938,91819892490382),(941,1040449725315760270),(942,116562258935872),(943,129207314784410),(945,129207314825421),(948,14430126247),(950,87420771614784),(954,118211795796118),(957,118211594543254),(975,355810211233259542),(981,1053962173397557326),(995,936845490254913676),(997,11812593815),(1000,1053945129088696474),(1007,1058466323251216591),(1009,13825335343),(1018,4169256924873861890073),(1019,14497276114),(1022,14430126223),(1027,4501523517975896342554),(1029,118208238706833),(1033,292764215570333721),(1035,10738720922),(1036,102815075917981),(1037,113810192195737),(1045,109412145684622),(1049,127007486197935),(1050,127008090284191),(1053,508942495779250208),(1062,118761685827743),(1064,8670987648569557074094),(1068,109413152407694),(1070,87421711761550),(1072,8634058125027579388063),(1075,87971601793169),(1077,127008761258150),(1079,127008090284182),(1085,1049459673953542304),(1086,936862535235526815),(1092,8634058125027915120782),(1093,1058470170803519662),(1094,1040445877025063113),(1095,129207314809039),(1096,12483256432),(1097,118211460325521),(1098,113810125045910),(1101,114363102470286),(1106,127008761389254),(1107,1058466322848276625),(1108,8670987648019868377263),(1113,11812593834),(1116,127008761233447),(1121,103915862761628),(1137,127558852329623),(1142,15503999119),(1147,927828388952268815),(1150,96218006151318),(1151,96218006151321),(1152,1035941172315086919),(1159,515045623493308057539496787994),(1164,102816753819818),(1165,8375664084311025746090),(1166,837765749569536142),(1167,842269349196808334),(1168,87421443293326),(1169,1053962723422486682),(1172,517946396499173398),(1173,118210855952538),(1183,91819959640206),(1185,15704481904),(1186,128657491189872),(1190,990912328639144093),(1193,126452159619177),(1203,124806650757288),(1205,113811266068646),(1206,129205167063215),(1209,990912328102273181),(1211,14630740080),(1212,113811198918822),(1217,1040418382992457758),(1218,1040418383730794526),(1221,117657944973335),(1223,126451890642983),(1224,120409073909919),(1226,36573806464468972835561497),(1230,128656685785135),(1232,8486213926217247629345),(1235,644064778452729887),(1238,129207784399023),(1240,102262836715584),(1243,128657491189880),(1245,1053968771272630374),(1246,128655343722619),(1248,128653464657950),(1250,119856432111632),(1256,8670987648569691291822),(1260,981897980947685454),(1265,117655999504470),(1268,8486430117692468551751),(1269,837748703783444496),(1271,4169428079254035374094),(1272,4169428079254035619857),(1275,8255332464),(1277,126456320352314),(1279,15436021871),(1280,4464621008332886638617),(1282,119859250683968),(1283,128658296397888),(1284,1035945575864393792),(1287,87421711728782),(1313,65289853522512868277403784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16820f2c8890eb5 0x14ac27483970202 0x2941b341f58b8e 0xbb435380c50b42) (w 0x131c28483d903ea 0x15cc14385570152 0x19142e3852b09d2 0x224045801303ca)) (q (w 0xa1c2f48079001a 0xa5413740a9839e 0x31632281cf12ee 0xb4c02884190c91) (w 0x182405480c50b8e 0x1882054c977039e 0x1922062c62b024e 0x1a643454127883a))) (q (q (w 0x184a0f2c6450a56 0x17441e341f588fa 0x84622086488403 0x18aa0b3c64502cd) (w 0x159a11cc6e70156 0x19144ca424183de 0x91e4bb8648848b 0x192124c64508c5)) (q (w 0xbbc01a80670046 0xd6494858a8047 0x652032c64501bd 0x191412940678c8a) (w 0x656322825081bf 0x38a126c6450499 0x191407040e38c8a 0x79e32281e681c3)))) (q (q (q (w 0x7a2127c645049d 0x191423b41e98c8a 0x94e32286ec84a3 0x1b212bc6450e5d) (w 0x1914200406d8002 0x96e322839c84b3 0xa212ec6450675 0x19142a740298002)) (q (w 0x9be322846884cf 0x6320a2c6450289 0x19142a6418d8c8a 0x9e6322827884ff) (w 0x3b2149c6450bad 0x191428140ed8c8a 0xa7632286da852b 0x600086450005))) (q (q (w 0x4e2001c6450221 0x191430f41118c8a 0x5d632281748273 0x1920bdc64502f5) (w 0xe640f342b1814a 0xa7a15bc57308ea 0xaee181837707d6 0x14242d080fd0562)) (q (w 0xb0603c83030932 0xb06160808b0a55 0xb94143831f0775 0xc0c1608491068a) (w 0xa1c4bb8210850f 0x4c406286488583 0xb02062c28712ee 0x31606282870152))))) (q (q (q (q (w 0x7bc15b80fb061d 0x5400680a909d2 0x1e414385a10112 0xe6a054c573018a) (w 0x91a062c6210192 0x2a406280c9850e 0x11d420f80c8848f 0x2a605485c7048e)) (q (w 0x162064c12f02fd 0x11ac3244059881e 0x91e0ae806482ff 0x1922143c4510c91) (w 0xc0c1bb42b7893e 0xb4620f86488583 0x11d2169c68d0c91 0xdc07042e591fe))) (q (q (w 0xbb628984e885d3 0x5ca186c99d0c91 0xd615a80350782 0x16520b9c39b0c91) (w 0x104423a859f041a 0x8362d08413081a 0x134a15ac3b90915 0x10440fa431b8836)) (q (w 0x10442f441f586ca 0x4ec0f3431d8b7e 0xcf60b084748677 0x14221a2c2510b21) (w 0x130a1b2c4c7020a 0x32c3244367852e 0xdae3f1864886d3 0x7fe0ff8a43067d)))) (q (q (q (w 0x861ac80890041 0xcfe008808b0ab9 0x3ca094c1310251 0xcfe04580f7067e) (w 0x134027836b08e9 0xd921acc08b0c06 0x2cc0fd83e30032 0x3dc40580f301de)) (q (w 0x167a077c33f0116 0xdc3b6857b02be 0x57c2624365858a 0xd9408584b70976) (w 0x1340fd8475058a 0x202c39580f3006e 0x3bc19f808b01ee 0xd64065812882bf))) (q (q (w 0xa941ff41298116 0xb1403381570aa2 0x21341c681b7006e 0x4402784750cce) (w 0x4a41de8041009a 0x12e408284f88083 0x104079406783ba 0xfa2020c08b01ee)) (q (w 0x57c24a810b06ce 0x1a340fd812901e6 0x754045804101de 0xfda077c0f7067e) (w 0xc0c18f83510776 0x4a402080ef0922 0x5bc23a40418116 0x6dc18f80f5023a)))))) (q (q (q (q (q (w 0x1da4203829f06ae 0x10402b894d0582 0x15c14f834f0606 0x8ec07c40ef8082) (w 0x41602083850672 0x11d403a811d0dbd 0x18403480430746 0x3d40db803106a2)) (q (w 0x4141d6835701f2 0xcd2085c04101ee 0xd12069c03101a6 0x32c1ec8621064e) (w 0x4d406980b70016 0x240aa87c70192 0xc4449810b003a 0xd440db80f901ea))) (q (q (w 0x10407b83ad06ae 0x182077c10501de 0x8ec1b84105857a 0x412085c0f7075a) (w 0x3d41d68371003e 0x41602080f70216 0xa6431e8309010d 0xe2c1b8827d003e)) (q (w 0x10407b80f5075a 0x334010401f81de 0x41400f83ad06e2 0x6c0ff401f81ee) (w 0x7c07c82d50112 0xd5c00fc04101ee 0x47403a83348043 0x1a402184750746)))) (q (q (q (w 0xc41a7835100c2 0x3dc00f81b701ea 0x186020802101f2 0x19641578181058d) (w 0x6d409a80d30182 0x2400287c70192 0xc44498061003a 0x3d41a881b7069e)) (q (w 0x3bc00f802101f2 0x3d200ec04101ee 0x1c00580410aba 0x7c3ba82e6803f) (w 0x1e00e800b000e 0x1692005c48302e5 0x109c384843f0202 0x614005828b075e))) (q (q (w 0xbf417f83170906 0xd4409687f705ee 0xb9c17882ef06e2 0x3e407a81fb05e6) (w 0x2e00e804101ee 0x67c0d0814d071d 0x7c1678474803f 0x157415e826d002e)) (q (w 0xf2c0ed80a105c6 0xb9c43781830c42 0xd5c044809b00e2 0x2c00e800701ee) (w 0x2241ab81ff0082 0x1e00380f70016 0x2e4c181030989 0x7604e81030d25))))) (q (q (q (q (w 0x1c07b81a50609 0x14c01580f28043 0xc620b838c8057 0x11d2020c40d0c91) (w 0x247c23a406182c6 0x1d60c9847480d3 0x11d2043c69f0c91 0x198c324408981b6)) (q (w 0x30612d8474813b 0x11d2064c54b02ed 0xc32440cd81ca 0x7bc0ba80e281a7) (w 0x3be33584f481cb 0x1922082c4c90c91 0x103c2b7410b93f6 0x1034307411d8ae6))) (q (q (w 0x6c40b241298c2a 0x53616e8648825b 0x90a02dc08300b5 0x19220aac4590496) (w 0xd5430d4107820e 0x57e05885a50aee 0x1e40418131008d 0x17320b1c0650263)) (q (w 0x15fc2e5856505f6 0xf842b241658b2a 0x162a0b9c5cd0442 0x19220bac57f0526) (w 0xd5430a4181863a 0x120c0ba80b10ae6 0x2c40b984830526 0x120c0c0848302ea)))) (q (q (q (w 0x1a544d3803482e7 0xd60b985730b16 0x6620c0c1af01bd 0x57c2c74185851a) (w 0x85c140814682bf 0x11c17c85d8828f 0x12c16f803d04da 0x11d40c084b705de)) (q (w 0x57c2af85d50cb6 0x17201ac173006a 0x6120afc15f03e2 0x85c2928357037e) (w 0x11c1e0805c830b 0xd4058815f030a 0x6042f4403582e6 0xf42e7892882bf))) (q (q (w 0x11d40af84bf0096 0x17a42b481f10cb6 0x5cc01a85830bda 0xf4c1ed84e8806b) (w 0x135a0c2c0f702bf 0x24a20c9c4b707b6 0x243a0ccc02f003a 0x11d40cc82ef0096)) (q (w 0x6140c980b1039a 0x35c17c802f0106 0x40c02380f70906 0x5cc01a80070202) (w 0x11d420982948327 0x194427080230096 0x5cc0c985e90416 0x35c01a80f70202))))))) (q (q (q (q (q (q (w 0x5ce1498594806b 0xf402341938906 0x8fc1da80370106 0x64c0d2c5610333) (w 0x169a0c9c57b0b32 0x1c023802f047a 0x15ec2d285a10326 0xa01ac0350b32)) (q (w 0xa4c0c9c6630262 0xd42c7855f0baa 0x6c608884110842 0x159432481630735) (w 0x35c0d8868113b2 0x64c3244163806a 0xc742f6856903e2 0xf20b1c03502c6))) (q (q (w 0x197c324403d934e 0x6c628586488327 0x64a0dac0350155 0x15da0c9c1b50cc6) (w 0x20401441d58332 0x15c427a83b5043e 0x7e42b585350076 0xa605881f103ee)) (q (w 0x66401d814309e9 0x75401e80470052 0xa60b181b50326 0xa405586630361) (w 0x28140b94029806a 0x15ec0d280290b42 0x272014c0290b32 0x8e201ec1b50736)))) (q (q (q (w 0x13a432480230096 0x35c02b80f707a6 0x12c01140818202 0x2760da809c8097) (w 0x8e4005804b09cd 0x198c040809d081a 0x3dc080803d036a 0xd406b802900ae)) (q (w 0xa625e84d88017 0x16840da80410b3d 0xa4a005c00b140a 0x162c2bf8035895e) (w 0x116c1498612807b 0x12e0e684748083 0xc9a040c83308e9 0x92204ec57b1362))) (q (q (w 0x1042c740b18566 0x161414640418b96 0x1740f8892900f2 0x2b20b1c041007a) (w 0x11c01e805d0106 0xad201ec04102c6 0x17540c640418602 0x115414940ad8abe)) (q (w 0xa820b1c6130c36 0x6360b182b30492 0x442069c1f101a5 0x63401d80d30822) (w 0x11c02d80ad02c6 0x2c01e83b903ae 0xbac446403d82ca 0xba417040ad8672))))) (q (q (q (q (w 0x2b41bc8285014a 0xf6005803d054e 0x165401e81970af5 0x19741e440d3807a) (w 0xab417b8331080a 0x75c0208131008e 0x2c06983b90ac2 0x4ca069c03d01ae)) (q (w 0x2b402385610106 0xf406982a7028e 0xd41e9403d8016 0xd427440ad8796) (w 0x1a1c471809a806b 0xb9c03881530036 0xe1413583ad05e6 0x34c01a864c81a7))) (q (q (w 0x1dc08080f7015a 0x1c21780d701fa 0x12da01ac00b007a 0xbbc41981850096) (w 0x12bc01a82a7111e 0xf406b81010206 0x22e412140358016 0xee400e833104da)) (q (w 0x1c023805b005e 0x35c01e82b505ee 0x2142056c0350016 0xb9c1d682db01b6) (w 0xe1407b8041015a 0x2c01e80fd00ee 0x168201ac0350772 0x2b6257803502e6)))) (q (q (q (w 0x2b415388330095 0x2c2d0857b095e 0x229443d404b806a 0xcc413683c9082a) (w 0x3dc02d82b505ee 0x12c1dc8007008e 0xf401a819d070a 0x1f413a800b01ae)) (q (w 0x2e00580350096 0xd6306840d0c25 0x9ea01ec45f0c91 0x12e1c0838307d6) (w 0x2b6005839b056d 0x85c025832f099d 0xd417d81288097 0x34e0de85a0806b))) (q (q (w 0x2b432481610dcd 0x169a056c00b093e 0x34e2bd859f01a6 0x185206dc4410719) (w 0x12bc0568607052e 0xca2094c2510223 0x42a098c58f13fe 0x7c408e410b889e)) (q (w 0x42c09482230262 0x274085c0ad0222 0x27405682dc813b 0x374000409d8216) (w 0x19941a940018636 0x19242c882050c36 0x42e090847481bb 0x11c27783570921)))))) (q (q (q (q (q (w 0x19403c808300f6 0x27406e82d30af2 0x10e021847481bb 0xb4c16083850161) (w 0x2942af858f013a 0xa9c4f483308223 0xe141bb837905ee 0x19244de80b10106)) (q (w 0x3740528111008e 0x157c056858f05a6 0x135a090c0650223 0x1e403d849106ae) (w 0x157c169809d0242 0xca42af811105b2 0x2b44fd80dd81ba 0x181c20786148223))) (q (q (w 0x472090c0ad01ba 0x44409089ff05f6 0x53206ec0ad01ba 0x44605680dd140a) (w 0x205dc07d0175 0xc7c1bc80470536 0x29405384f9070a 0x61b0857b0a6e)) (q (w 0x19418f805b008d 0x167404e85950002 0x606e8111015a 0xb2403180bb0eb9) (w 0x27406b800100fa 0xf2000c11101ba 0x2b406e8001140e 0x8c31186008003)))) (q (q (q (w 0x35c16585051342 0x188407e810301ee 0xf4207815e807b 0x35c34686490c42) (w 0x408080f7015a 0x163c22a861a80b7 0x9ac1958762813b 0x29e24f812b068e)) (q (w 0x7c01d83d108e9 0x26c051837f001a 0xc0403883230d0e 0xf7c05383a705ce) (w 0x224435f801b013a 0x11c07b86c30d76 0x12bc02b8385000e 0x192406b805b0b0e))) (q (q (w 0x2b400081030202 0x1aec1ed86c28037 0x40c07b86490036 0xf4a00dc0010202) (w 0x103c3158441114e 0x16c00d8621007a 0x600080ad01ae 0x42bd83290b4d)) (q (w 0x6056800105ba 0x15fa00dc35f0b95 0x10442e5401f835a 0x2164170403d8c26) (w 0x79c0e5806c80b7 0x38c013813b03d2 0x24fc0b7402780ca 0x23b4079406d80a6))))) (q (q (q (q (w 0x12f2038c3b90e32 0x2fc341409b84e2 0x29e0b484748147 0x11d2028c05108e9) (w 0x4f423a40ad8282 0x2fe33784748177 0x11d2026c04d08e9 0x67c23a40d78336)) (q (w 0x4460d0847481bb 0x11d208ec1890c55 0x6cc23a405380a6 0x4a60c486e68243) (w 0x11d2098c73d08e9 0x62444541338e7e 0x5064308474827b 0x11d209fc13f08e9))) (q (q (w 0x22cc23a4147923a 0x57e454847482a7 0x11d20b0c65908e9 0x1f2c23a41638d6e) (w 0x5a643e847482cb 0x11d20b7c48f08e9 0x229c23a41739236 0x64e4bc8474831b)) (q (w 0x11d20cbc1890809 0x6244e841998a76 0x6760c487d08337 0x11d2092c12508e9) (w 0x1a1423a419f86fa 0x69636684748343 0x11d20d6c96d08e9 0x191c23a41b18722)))) (q (q (q (w 0x6d637984748367 0x11d20dec9ad08e9 0x25ac23a41cb83a6 0x3ee07d8474839b) (w 0x11d20a8c15108e9 0xd7423a41d183a2 0x7561d4847483a7 0x6aa0ebc34908e9)) (q (w 0x62411c41ab8312 0x31606284748313 0x11d20fbc8fd08e9 0x1b423a402b8056) (w 0x16e02d847480db 0x11d2096c12d08e9 0x1c02340a38146 0x66e1b1819a83f3))) (q (q (w 0xf3a0ffc7090855 0x1432102c4850902 0x1114124420b8286 0x7c40a1850e842f) (w 0x14c05a83c68287 0x40b886d4816b 0x87e08b82e482e3 0xf52014ca090051)) (q (w 0x71c40380d50642 0xa6c25283f50462 0xb84338838b0e26 0x5940238111028e) (w 0x22c0098015078a 0x283c015802d014a 0x14c08980b510ba 0x2c4009c11d0c42)))))))) (q (q (q (q (q (q (q (w 0xae0b8864905ba 0x1a340c681810d85 0xc7c023402d8d6a 0x1aec01686bf0136) (w 0x1a342578891043e 0x2242016c6b503e2 0x161c01686b50cb6 0x772015c1710056)) (q (w 0x59c016c0b5031a 0x5c401580f705ca 0x4c32440b1829a 0x5c401580f70146) (w 0x1afa009c0b102ce 0xb9435d802d0136 0x4c2c3868d0d6a 0x5c401581f901ee))) (q (q (w 0xb602486728027 0x1a32024c1390025 0x27a402c40a38336 0x224409d83df0146) (w 0x7e408e80490b0e 0x1922009c0130056 0x4c04e801313fe 0x149c207852a8027)) (q (w 0x12602680f08057 0x16602382b10401 0x20204ec1270b39 0xcf40094081854e) (w 0x6bc09289ea8147 0x162c0ba80df0346 0x119a058c57b0baa 0x2d622d80130016)))) (q (q (q (w 0x1340cf84a301b9 0x2c405a8835015a 0x1482051c0130146 0x11c040c08103fe) (w 0x145c26486490d5a 0x2c605180130016 0x4c324833d003d 0xcf42ca401f895e)) (q (w 0x2d62d081bb0822 0x85a057c1f1015d 0x89c01e80af0822 0x126c26e40af867a) (w 0xccc289401b8036 0xb9400d841109d2 0xcf401e831d05f2 0x50a00dc1bb0226))) (q (q (w 0x6e00d820b0446 0x43c23d85230c35 0x1c8c0f885ed007a 0x2d40dd80af0036) (w 0x4c058801f037e 0x7e200dc0a3008e 0x145c08286ad0102 0x20600d80130016)) (q (w 0x70200fc1bb003d 0xf417281f507e2 0x4c040833d003e 0x6e00d81f901ee) (w 0x7e28781090999 0xf629584c90289 0x163c2bd865b0b15 0x7642d040818036))))) (q (q (q (q (w 0xc9a051c0810036 0x7c422d80df031e 0x28e05180810036 0x6c05181450c25) (w 0x6ea040c08108b6 0x6c01e857b041a 0x20407b80130016 0x6c0a2858a807b)) (q (w 0x28e15384fe8103 0x1854110818b0469 0x12bc04081bb0826 0xf601e801b03e2) (w 0xf42c781d90c25 0xee4044401b8036 0x3ac3aa886a807b 0x4f41b982a511da))) (q (q (w 0xf40558041055a 0x4c1dc800b04be 0x52409a400b8036 0x4e05081db0de2) (w 0x1922000c0010d89 0x2c13c401b8252 0x20600580d28083 0xada057c00b056d)) (q (w 0x2ba058c00b0252 0x2c0408041006a 0x10613f859e806b 0x20626281090a0d) (w 0x60058001015d 0x2c057806d0735 0x2c4000803501ee 0x99c2d340018126)))) (q (q (q (w 0x13c04582c28017 0x77403384d8806b 0x1b6101800080cf 0x29c153805100b5) (w 0x13cc00040938002 0x2c60e28000815f 0x205ac22d0001 0x2dc00040a7814e)) (q (w 0x2e605c8000816f 0x2069c2130001 0x85400040b38166 0x37610c800081ab) (w 0x206fc21b0001 0x83c000406180c2 0x416117800081e3 0x2087c15f0001))) (q (q (w 0x1a4000411d82c2 0x49648c800080d3 0x209ec16f0001 0x664000414382e6) (w 0x5261148000828f 0x20a6c8190001 0x25cc000415f833a 0x596271800082c3)) (q (w 0x20b7c1a10001 0x26440004171834a 0x5d60d6800082e7 0x20c0c1b10001) (w 0x6f4000418b8366 0x63e0e58000831b 0x207dc0fb0001 0x1c44000415182a2)))))) (q (q (q (q (q (w 0x66e0e880008333 0x20cec4990001 0x75c000419f83aa 0x15602a80008343) (w 0x20d2c2090001 0x1bc00040198032 0x6b6358800080df 0x2066c0cd0001)) (q (w 0x2a4000407580ea 0x606280008153 0x4d2013c06d004d 0x664034c0690266) (w 0x11440f885a680db 0x6be0bb8648818b 0x6c602886e90399 0x1a20d9c4650421))) (q (q (w 0x6ba034c19900a2 0x6f622081bb81a6 0x6fe0c980510dd1 0x2620e0c075008d) (w 0x49605380fb024a 0x71615e818b0685 0x38c05280370199 0x7c406040e380ca)) (q (w 0x14c41581408183 0x17b4229861a838f 0x73606982728397 0x14c07980fb038d) (w 0x33400a814081e7 0x1220a0c05302c6 0x24c06d41638172 0x71c0538030838f)))) (q (q (q (w 0x226c0754031815e 0xc041bb41c78306 0x1440e341d18702 0x6720e3c1d1062a) (w 0x5f40c7818d07ae 0x5c40b7800f01ae 0x19da0b7c0a7019a 0x61c4e081e30bb2)) (q (w 0x248c17b82bb008e 0xc601881c702de 0x36c0c7c3bd0319 0x1194053821083ab) (w 0x6520ebc0a70062 0xec27a85790456 0x46c36e41958ac2 0x3c06b409f813e))) (q (q (w 0x33a007c1d7019a 0xec3fe804700ea 0x6341eb800f1186 0x37410e80df019a) (w 0xc40d981d503ae 0xa0c0468340801f 0xf04146804706ae 0x1ca03ac06500f2)) (q (w 0x4d402282a304d6 0x4c40ae8009078a 0x42c099805b023a 0x29407180e1006e) (w 0x11600780fb014e 0x13641d383ab0141 0xedc0fe82df0182 0x5c05d80090076))))) (q (q (q (q (w 0x6e4058819300a2 0x75402280d5017a 0x3c07d80a70336 0xac04340458126) (w 0x3a015c093008a 0x652022c02b037a 0x68c02886d900ea 0x11400780a502a6)) (q (w 0xac22083250056 0x91c08f81248057 0x1c4c0ef81470012 0x4d2022c17d0466) (w 0x9bc02dc12d0242 0x29c02280d50162 0x11c21d813d008e 0x54c0c683af027a))) (q (q (w 0x75400780a5016e 0x38a022c02b014e 0xec1ab8697051a 0x68c05e80fb038a) (w 0x116022800f02ea 0x68c0ca81c10d2d 0x472022c04502ea 0x13c2004c0050012)) (q (w 0x10d428c853104a6 0x105c0dd40738a5e 0x1d6007802b008a 0x19603280830329) (w 0x192046c0c50e19 0x11c05281530346 0x1141dd834b00ea 0x2dc039800f03aa)))) (q (q (q (w 0x11420b8325001e 0x2dc02b400f8056 0xae007818f02de 0x16c1e589ef1389) (w 0x25dc0f4813701ae 0xbc0fc8167057e 0x14aa022c1b9014e 0x14740c084b113de)) (q (w 0xdc02280830d66 0x3340b8819900d2 0x29c007802f03f2 0x4c07a40458056) (w 0x5c16f8671074e 0x3ec02881930012 0x4e053800f01ee 0x35200bc12101e9))) (q (q (w 0x6e40f580e70e16 0x47409b81e90486 0x2940538635006e 0x26400b405b8106) (w 0x31c082814312ce 0x16a00bc0f7016a 0x10ec01781f901ee 0x2407d83af03f2)) (q (w 0x1140098057021e 0x4e007802b031e 0xc841fb402b81b6 0x3d401080d10762) (w 0x53c090801506e2 0x6c409a830f0552 0x9cc05880f100a2 0x1a40e3806100ae))))))) (q (q (q (q (q (q (w 0x4c1dd800701ee 0x6fa00ac02b001e 0x15c05b827301a6 0x3c003802b002a) (w 0xc9200ac0130776 0x4c00a84170062 0x15c05b83248043 0x5420b802b0042)) (q (w 0x6b2007c00f0026 0x2402009c079009a 0x1dc1988a0904a6 0x44c29682f70026) (w 0x7441dd816307ee 0x11c05c81c702de 0x4e0ea800f033e 0x14c0c583ab02d1))) (q (q (w 0xeec0e681b4802b 0x67c0798141002a 0x5600981d5001e 0x861c98813040d) (w 0x204c2d2834d0d91 0x8432486ff00fe 0x13407d81a31242 0x11c053825502a6)) (q (w 0x54009800f033e 0xae00a81870043 0x10dc04d821f0749 0xac4db89bb0f56) (w 0x54009819f008e 0x1692009c00f0042 0x12400740158052 0x7da010c01301ee)))) (q (q (q (w 0x3cc0c3802981f6 0x8405c801301ee 0x25422e402b801e 0xa4232802a8063) (w 0x4c07b80210172 0x4e19e800f801e 0x5c4009839b035d 0xefc044800e8043)) (q (w 0x3a015c0a70053 0xf5c491839b020e 0x29c015833d0112 0x2bc022c021001e) (w 0x5f405680d68093 0x136007804501ba 0x1b409f801100d5 0x84058804d026a))) (q (q (w 0x86022800f0092 0x15e42b280ef0ad1 0x1922022c5150ae2 0xac00980498002) (w 0x29c01080d302ee 0x2fc03583e48057 0x13607d80ad0386 0x1922028c26f008d)) (q (w 0x16e2988053930a 0x4402680510d5a 0x54c0a880ad0222 0xac01080a5001e) (w 0x592026c0290026 0x3ec0048713002e 0x2dc087815302a2 0x54416a4009801e))))) (q (q (q (q (w 0xac010800f0012 0x260148013009a 0x19244e0873b0ced 0x28200bc0e702ba) (w 0x3540dc8017013e 0xf940be82bd04c6 0xf644b381fd0946 0x44002871300d6)) (q (w 0x54c0888043001a 0x4c00080ad0112 0x3c004803d0056 0x34c0bb80488003) (w 0x68401e81d3067a 0x6000800f0042 0xf442e640058272 0x27dc2bc860712a6))) (q (q (w 0x2606589e3089e 0x172a006c65b0001 0x36006898f0dc6 0x120c22b80d90011) (w 0x19a44f14009877a 0x24002400f8196 0x51400040058002 0x460a285728013)) (q (w 0xda2009c79f0001 0x16c02f80010fc6 0x5e00280010fc6 0xfc2e6844f06d5) (w 0xb4200bc0170002 0x5c298851d130a 0x9d200bc0050002 0x120c22b800f006e)))) (q (q (q (w 0x104c0bd85a0801f 0x5c00786488043 0x3c0008021000a 0x22007c005002e) (w 0x3c0028531130a 0x2602e800f0a56 0x14c2007c319049d 0x113c2d34017889e)) (q (w 0x8600087e30c92 0xfc057815704ad 0x422785cd0c5a 0x403b836b016e) (w 0xa54004802101fa 0xa52010c0010fc6 0xf6c16a40298fc6 0x8400480f701f2))) (q (q (w 0x98c14282688057 0x58415383bf060e 0x1c015819d070a 0x1600280210012) (w 0x104c2d081010309 0x840028001052a 0x2600b80058012 0x1400bc0ed0001)) (q (w 0x4bc0b640058012 0x260af80af0392 0x133200cc0190b41 0x86317824f0c66) (w 0xa543af81b70685 0x22c00080091256 0x414787e3000a 0x464433402b800a)))))) (q (q (q (q (q (w 0x15e412084cc806f 0x113c2d3844f09ee 0xf40108260807b 0x3c367403d81ce) (w 0x205c089803d083e 0x1407380370002 0x17a41768612801f 0x28c03c8483028a)) (q (w 0x14000800f112a 0x4004802b008e 0x1408b82248013 0x26002836f0012) (w 0x2400080b90051 0x9642d0400f800a 0xb2014c6490826 0xa2015c2ef0df2))) (q (q (w 0x2cc03380b90906 0x24000802b058a 0x3c0f6800f000a 0x1a242ca4005800a) (w 0x2626c85190ac2 0xdb2007c1970001 0x97c000800f0026 0xb6c074400f800a)) (q (w 0x2dc1c2805507de 0xee407b805701ea 0x3c014c0050156 0x140e7815d01ce) (w 0x13440f78514805b 0x10e37f8648807b 0x2024c0270b85 0xa742b440098012)))) (q (q (q (w 0x262c01d809709ea 0x14000879f051a 0x170c1468026809b 0x4002804d0aca) (w 0x21a026c02d0012 0x4ec0f3815d063e 0x1402685150a4e 0x14601680010cce)) (q (w 0x24028804d0079 0x5419d89a08013 0x7e4017815d01ce 0x40168009000e) (w 0x2641d80a8800f 0x26743cf8179066d 0x1ec013402d8002 0x1360b58648807b))) (q (q (w 0x2028c2670a61 0x4a004c0050012 0x4e2b08595051a 0x2a202dc29d09e9) (w 0xa340cb405d8fea 0xec02240618ac2 0x14030805d012e 0x1160fd8001000e)) (q (w 0x574003802d0025 0xa1c2d34013808a 0xb6000899d0b3e 0x4c01681010099) (w 0xf340008007133a 0x1e0008007133a 0xc2a009c005039d 0x992016c0b90116))))) (q (q (q (q (w 0x2ac2ce813b04ee 0xb60028001005a 0xee403e87190359 0xb402380150156) (w 0x15842ca8007000a 0x167c0058000802b 0x12f4309400b802a 0x19dc32440158d5e)) (q (w 0x2c1628258805b 0x1c05c80370002 0x39c004800a808b 0x441d80148013) (w 0x5441d84e8802b 0x4ec18840158002 0x1fc12781e70292 0x54023404d8002))) (q (q (w 0x1402280ab0012 0x5ca004c0e70016 0x26c2f6401581ee 0x3fc15f84530b7e) (w 0x4333864903f2 0x13a429484e4808b 0x7e402284dd09da 0x2400a80ab0002)) (q (w 0x1c12a8007000a 0xdbc010800a8013 0x2e401b822701ce 0xe9200ac001000e) (w 0x267432489450fea 0x8421b80108043 0x54004800b0002 0x53401886488023)))) (q (q (q (w 0x244ce800b000e 0x4407b80150002 0x158401e859c800f 0x1692004c51909b2) (w 0x13642b0859d048a 0x1400480008017 0x15cc50085768013 0x56000801189aa)) (q (w 0x13a2010c3b901b1 0x48c2bc4031828a 0x25da01bc5730076 0xf600083370fea) (w 0x401e86ff0061 0xf603d80428063 0x10e00280030ac1 0x10c32484130b41))) (q (q (w 0x1ec2d280e70002 0x10e28c84d90ac2 0x22022c07d078d 0x12c00340098086) (w 0x14010404b800a 0xe001844a80bb 0xb40028001066e 0x39c025815d00ba)) (q (w 0x52025c009000e 0x56004804b0062 0x54236841302f5 0x5600480070002) (w 0x400a80511305 0x140484015800a 0x9c15f4031800e 0x192400280010097))))))))) (q (q (q (q (q (q (w 0x1760c8857880a3 0xc402880618ad2 0xa3404b4031802a 0x19fc01e805c80a3) (w 0xc6002803100a2 0xc41dd834b0649 0x1a018c005002a 0x46000801100b2)) (q (w 0x4002804b066d 0x57400a801100c2 0xcda008c0090062 0x4401680010192) (w 0x240738031008e 0x139403d80e48023 0x4008841d0ade 0x1dea004c0150012))) (q (q (w 0x57400b869f0606 0x149c09d81e700f2 0x39c00a80090a2a 0x2600280070002) (w 0x7e400080430015 0x9fc273400b8012 0x404000802902d6 0x2682008c0090016)) (q (w 0x7e400080110626 0x2c00480e7005e 0x14c12289a08023 0x440d584d10a62) (w 0x7e401783ed0016 0x2600280010012 0x972005c007006a 0xcc0238025050a)))) (q (q (q (w 0x1c00482550772 0x462d284d9000a 0x169c00882870b3d 0x8dc0a581f28023) (w 0x143758285082a 0x5ac3fa8942802b 0x540088001002f 0x1924003800904aa)) (q (w 0x1c00080150252 0x2e402240118012 0x13c1e34015800a 0x5c33b40258172) (w 0x91401a8046802f 0x167400085610b4a 0x1c008800909b2 0x1bfc12281ca8053))) (q (q (w 0x2c0238025057e 0x1c00880090002 0x2c0268046804b 0x4407380290012) (w 0x2c09384e48017 0x9540088001004a 0x5c000400b8012 0x5fa00bc00b0052)) (q (w 0x400880170016 0x167c00a85988017 0x1c2008c45108a6 0x24002800b01ee) (w 0x169c00880010082 0x4404e80070012 0x1c00480010b4e 0x53401581dc8023))))) (q (q (q (q (w 0x24005801101ee 0x1e7c0244007800e 0x181a004c001000a 0x9c000400b83c2) (w 0x140384011800a 0x3c3cf835a802b 0x794000400f8002 0x961c48054802f)) (q (w 0x22013c79f0b29 0x42004c0470106 0xa62b0859d0106 0x72a007c083001d) (w 0x69c006402b8cb6 0x16640c885a6801b 0x196c0e58648805b 0xb6333802c8063))) (q (q (w 0x36000800d002d 0x42b08083004d 0x140108013008e 0x5c0078036802f) (w 0x400980470042 0x1416b400f800a 0x158402f8013800e 0x1f7a00bc00111ee)) (q (w 0x18c0c180218602 0x5e002807d002e 0x36000800d006d 0x860108183111d) (w 0x5c0098047001a 0xb2006c005001e 0x4002800d0156 0x1f403c82c2801f)))) (q (q (q (w 0x3c01480470022 0x3405585610b3a 0xac054400f800a 0x24002800102b6) (w 0x3c002800d0156 0xec02d85648013 0x3400080090ad2 0x196c2654009801e)) (q (w 0x62401880a88023 0x3400780050002 0x1c08f83da802f 0xe400886d0804f) (w 0x24000802708de 0x5c0238083001e 0x15e422986288013 0x242b4856f083a))) (q (q (w 0x14000800d0156 0x3600280208013 0x4ec00680130a3d 0x1454002825f0a4e) (w 0x6ac04380010012 0x2600280010012 0xf2c321874d0595 0xa2417182e7082a)) (q (w 0xa9c075812b0522 0x940b081d104d6 0x3dc0008385016e 0x2402b800703f2) (w 0x814086400d800a 0x16940d4813b07be 0x1400085a10b3a 0x1ba007c007011e)))))) (q (q (q (q (w 0x69c31a824d014a 0x170c30081f1007e 0x3c0fc80830c0a 0x3405580010312) (w 0x1402b80c3005e 0x552008c3e70012 0x4e09d81f9007e 0x171c00bc3df0805)) (q (w 0x4409d80130b96 0x2ac0008189001e 0x15c061802f001a 0x461f38009000a) (w 0x2ac07b83db0985 0x4e0038103000a 0x7412582b90045 0x44009813b0486))) (q (q (w 0x340558189001e 0xbc06183e70002 0x2402b80f703f2 0x5a006c007000a) (w 0x149c295852f0276 0x340d5851904be 0x140008009005e 0x112c32d89428013)) (q (w 0x3e046844a801b 0xcb433b800d0001 0x24000801b0012 0x1400780028023) (w 0x44094802f0c92 0xbc04180090002 0x1302001c01103f2 0x40bb800b0372)))) (q (q (q (w 0x7e401780830012 0x4a432480030022 0x4a41e680010012 0x1a001c0090002) (w 0x2e0018009822a 0x3e4e281590395 0x52008c01905e9 0x5ca009c007022e)) (q (w 0x560018007022e 0xb1400a800f0329 0x1c008815b0016 0x2e00180130002) (w 0x4186800d0ced 0x1c00180110016 0x1c00181171036 0x12ec1ca84c28017))) (q (q (w 0x13f2006c4c70556 0x424284850513e2 0x202006c00d03f2 0x41c113801f050e) (w 0x2c00280130012 0xc00880010fc6 0x341664005800e 0x2140d2400d83f2)) (q (w 0x140038011001a 0x4001800b0012 0xc00381171036 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h67 h69 h91 h95 h112 h126 h128 h184
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z1445 u91 91) u96 96) u124 124),Z2753,(R Z4154 u120 120)⟩,⟨Z525,Z1789,Z3327,Z525⟩,⟨Z783,Z2096,Z3951,Z783⟩,⟨(R u82 Z1115 82),(R u112 Z2356 112),Z4054,(R u82 Z1115 82)⟩⟩,⟨⟨(R u67 Z176 67),Z1504,Z2872,(R u67 Z176 67)⟩,⟨Z616,Z1880,Z3756,Z616⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2163 98),Z3971,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u128 (R u112 Z2475 112) 128),(R (R Z4075 u96 96) u120 120),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z331 67),(R u63 Z1571 63),Z2978,(R u67 Z331 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1948 98),Z3911,(R (R Z670 u69 69) u73 73)⟩,⟨(R u67 Z962 67),(R Z2220 u123 123),(R Z4017 u91 91),(R u67 Z962 67)⟩,⟨Z1259,(R u34 (R u18 Z2551 18) 34),Z4107,Z1259⟩⟩,⟨⟨Z401,(R u98 Z1735 98),(R u63 Z3140 63),Z401⟩,⟨(R Z748 u143 143),(R (R Z2010 u111 111) u119 119),Z3930,(R Z748 u143 143)⟩,⟨Z1048,Z2276,(R (R Z4035 u91 91) u96 96),Z1048⟩,⟨(R u82 Z1334 82),Z2664,Z4125,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z1470 u157 157),(R (R Z2801 u120 120) u126 126),(R Z4158 u120 120)⟩,⟨(R u67 Z547 67),(R u98 Z1826 98),Z3496,(R u67 Z547 67)⟩,⟨Z791,(R (R Z2115 u73 73) u97 97),(R Z3957 u120 120),Z791⟩,⟨Z1129,Z2364,Z4060,Z1129⟩⟩,⟨⟨(R u1 Z206 1),Z1515,(R (R Z2934 u59 59) u185 185),(R u1 Z206 1)⟩,⟨Z622,(R (R Z1900 u69 69) u97 97),Z3854,Z622⟩,⟨(R u82 Z906 82),Z2183,Z3976,(R u82 Z906 82)⟩,⟨Z1192,(R u128 (R u112 Z2480 112) 128),Z4079,Z1192⟩⟩,⟨⟨Z335,Z1618,(R (R (R Z3093 u59 59) u64 64) u188 188),Z335⟩,⟨Z706,Z1958,Z3915,Z706⟩,⟨(R u82 Z998 82),Z2226,Z4022,(R u82 Z998 82)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),(R u98 (R u82 Z2587 82) 98),Z4111,(R (R (R Z1285 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z405,(R u98 Z1740 98),(R (R Z3200 u64 64) u190 190),Z405⟩,⟨Z752,Z2041,(R Z3936 u120 120),Z752⟩,⟨Z1064,(R Z2300 u173 173),(R Z4040 u91 91),Z1064⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2721 u181 181),(R Z4129 u120 120),(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1479,(R u63 Z2814 63),(R Z4162 u120 120)⟩,⟨Z572,(R u98 Z1837 98),Z3560,Z572⟩,⟨Z805,(R u98 Z2145 98),Z3961,Z805⟩,⟨Z1139,(R u63 Z2394 63),(R Z4064 u126 126),Z1139⟩⟩,⟨⟨Z288,(R (R Z1548 u96 96) u126 126),(R (R Z2959 u123 123) u125 125),Z288⟩,⟨Z634,Z1905,Z3897,Z634⟩,⟨(R u82 Z912 82),(R (R Z2196 u59 59) u171 171),(R Z3980 u126 126),(R u82 Z912 82)⟩,⟨Z1211,Z2499,Z4091,Z1211⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1630 u64 64) u160 160),(R u63 Z3126 63),(R u67 Z345 67)⟩,⟨Z720,(R Z1984 u167 167),Z3919,Z720⟩,⟨(R u82 Z1009 82),(R u112 Z2250 112),Z4027,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z2619 u59 59) u179 179),Z4116,(R u82 Z1316 82)⟩⟩,⟨⟨Z498,Z1763,(R u63 Z3240 63),Z498⟩,⟨(R (R Z774 u95 95) u111 111),(R u112 Z2052 112),Z3940,(R (R Z774 u95 95) u111 111)⟩,⟨Z1076,Z2311,(R Z4045 u91 91),Z1076⟩,⟨Z1401,Z2732,Z4142,Z1401⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1497 u95 95) u125 125),(R u63 Z2821 63),(R Z4166 u126 126)⟩,⟨Z612,Z1850,Z3651,Z612⟩,⟨(R u112 Z812 112),(R u98 Z2154 98),(R Z3966 u96 96),(R u112 Z812 112)⟩,⟨(R Z1155 u151 151),(R u63 Z2401 63),(R Z4069 u96 96),(R Z1155 u151 151)⟩⟩,⟨⟨Z308,(R u63 Z1562 63),(R Z2963 u125 125),Z308⟩,⟨Z660,(R u98 Z1938 98),(R Z3903 u96 96),Z660⟩,⟨Z922,Z2211,Z3989,Z922⟩,⟨Z1235,Z2525,(R Z4099 u124 124),Z1235⟩⟩,⟨⟨Z383,(R u34 (R u1 Z1666 1) 34),(R u63 Z3136 63),Z383⟩,⟨Z728,(R (R Z2005 u111 111) u119 119),(R Z3925 u96 96),Z728⟩,⟨Z1025,Z2258,Z4031,Z1025⟩,⟨(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),(R Z4120 u120 120),(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R u67 Z1779 67),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z512⟩,⟨Z778,Z2076,(R Z3946 u96 96),Z778⟩,⟨(R u82 Z1108 82),(R (R Z2326 u111 111) u125 125),(R (R Z4049 u91 91) u126 126),(R u82 Z1108 82)⟩,⟨Z1412,(R (R Z2748 u119 119) u125 125),Z4148,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1447,Z2755,Z4155⟩,⟨Z531,(R u67 Z1790 67),Z3328,Z531⟩,⟨Z785,Z2102,Z3954,Z785⟩,⟨(R u82 Z1119 82),(R u112 Z2357 112),Z4055,(R u82 Z1119 82)⟩⟩,⟨⟨Z185,Z1507,Z2912,Z185⟩,⟨Z617,Z1881,Z3765,Z617⟩,⟨(R u18 (R u1 Z838 1) 18),Z2166,Z3973,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R u112 Z2476 112),(R Z4076 u96 96),Z1182⟩⟩,⟨⟨(R u67 Z332 67),(R u63 Z1572 63),Z3001,(R u67 Z332 67)⟩,⟨Z671,(R u98 Z1949 98),Z3912,Z671⟩,⟨Z970,(R (R Z2221 u111 111) u123 123),Z4018,Z970⟩,⟨Z1260,(R u98 (R u82 Z2577 82) 98),Z4108,Z1260⟩⟩,⟨⟨Z402,(R u98 Z1736 98),Z3184,Z402⟩,⟨(R Z749 u143 143),Z2011,Z3933,(R Z749 u143 143)⟩,⟨Z1051,Z2283,(R Z4036 u91 91),Z1051⟩,⟨(R (R Z1363 u59 59) u155 155),Z2665,Z4126,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1471 u157 157),(R (R Z2805 u120 120) u126 126),Z4159⟩,⟨(R u67 Z556 67),(R u98 Z1827 98),Z3517,(R u67 Z556 67)⟩,⟨Z794,(R (R Z2116 u73 73) u97 97),Z3958,Z794⟩,⟨Z1130,(R u112 Z2368 112),(R Z4061 u120 120),Z1130⟩⟩,⟨⟨(R u1 Z207 1),Z1516,(R (R Z2935 u59 59) u185 185),(R u1 Z207 1)⟩,⟨Z628,(R (R Z1901 u69 69) u97 97),Z3866,Z628⟩,⟨(R u82 Z907 82),(R (R Z2191 u59 59) u171 171),(R Z3977 u120 120),(R u82 Z907 82)⟩,⟨Z1197,(R u128 (R u112 Z2481 112) 128),Z4081,Z1197⟩⟩,⟨⟨Z336,Z1623,(R (R (R Z3094 u59 59) u64 64) u188 188),Z336⟩,⟨Z707,(R Z1979 u167 167),(R Z3916 u124 124),Z707⟩,⟨(R u82 Z1000 82),Z2231,Z4023,(R u82 Z1000 82)⟩,⟨(R u18 Z1290 18),Z2594,(R Z4112 u124 124),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3201 u64 64) u190 190),(R u1 Z417 1)⟩,⟨Z761,(R u112 Z2042 112),Z3937,Z761⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2302 u173 173),(R Z4042 u91 91),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1394,(R Z2722 u181 181),Z4130,Z1394⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1490,(R u63 Z2815 63),(R (R Z4163 u120 120) u124 124)⟩,⟨Z594,(R u98 Z1839 98),Z3613,Z594⟩,⟨(R u112 Z807 112),(R u98 Z2148 98),Z3963,(R u112 Z807 112)⟩,⟨(R Z1151 u151 151),(R u63 Z2396 63),(R Z4065 u96 96),(R Z1151 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1552 u96 96) u126 126),(R (R Z2960 u123 123) u125 125),(R (R Z296 u66 66) u69 69)⟩,⟨Z647,(R u98 Z1932 98),Z3900,Z647⟩,⟨(R u82 Z914 82),Z2198,Z3981,(R u82 Z914 82)⟩,⟨Z1214,Z2511,Z4093,Z1214⟩⟩,⟨⟨Z346,(R (R Z1631 u64 64) u160 160),(R u63 Z3127 63),Z346⟩,⟨Z721,Z1985,Z3922,Z721⟩,⟨(R u82 Z1011 82),Z2253,Z4028,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R (R Z2620 u59 59) u179 179),Z4117,(R u82 Z1319 82)⟩⟩,⟨⟨Z501,(R Z1768 u3 3),(R u63 Z3244 63),Z501⟩,⟨(R (R Z775 u95 95) u111 111),(R u112 Z2055 112),Z3943,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2320,(R (R Z4046 u91 91) u120 120),(R u18 Z1081 18)⟩,⟨Z1403,Z2736,Z4144,Z1403⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1499 u95 95) u125 125),(R u63 Z2823 63),(R (R Z4167 u124 124) u126 126)⟩,⟨Z613,Z1852,Z3665,Z613⟩,⟨(R u112 Z816 112),(R u98 Z2157 98),Z3967,(R u112 Z816 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2402 63),(R Z4072 u96 96),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R u63 Z1563 63),(R (R Z2964 u123 123) u125 125),Z309⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1942 98),Z3906,(R (R Z665 u69 69) u73 73)⟩,⟨Z935,(R (R Z2217 u111 111) u123 123),Z3995,Z935⟩,⟨Z1236,(R (R Z2537 u81 81) u97 97),(R Z4101 u126 126),Z1236⟩⟩,⟨⟨Z392,(R u34 (R u1 Z1668 1) 34),(R u63 Z3137 63),Z392⟩,⟨Z731,(R Z2006 u111 111),Z3926,Z731⟩,⟨Z1032,(R u112 Z2262 112),(R Z4032 u124 124),Z1032⟩,⟨(R u82 Z1328 82),(R (R Z2646 u119 119) u123 123),Z4121,(R u82 Z1328 82)⟩⟩,⟨⟨Z518,Z1780,Z3317,Z518⟩,⟨Z779,Z2089,Z3947,Z779⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),(R Z4050 u96 96),(R u82 Z1109 82)⟩,⟨Z1413,(R (R Z2750 u119 119) u125 125),(R Z4150 u124 124),Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1457,Z2789,(R Z4156 u124 124)⟩,⟨(R u67 Z543 67),(R u67 Z1791 67),Z3469,(R u67 Z543 67)⟩,⟨Z788,(R (R Z2112 u73 73) u97 97),Z3955,Z788⟩,⟨(R u82 Z1120 82),(R u112 Z2359 112),Z4058,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1510,Z2919,(R Z193 u66 66)⟩,⟨Z618,Z1886,Z3773,Z618⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,Z3974,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1190,(R u128 (R u112 Z2477 112) 128),(R (R Z4077 u96 96) u124 124),Z1190⟩⟩,⟨⟨(R u67 Z333 67),(R u63 Z1573 63),(R (R Z3017 u124 124) u126 126),(R u67 Z333 67)⟩,⟨Z702,(R u98 Z1950 98),Z3913,Z702⟩,⟨(R u18 Z972 18),(R (R Z2222 u111 111) u123 123),(R Z4019 u96 96),(R u18 Z972 18)⟩,⟨Z1268,(R u98 (R u82 Z2583 82) 98),Z4109,Z1268⟩⟩,⟨⟨Z403,(R u98 Z1737 98),(R (R Z3198 u64 64) u190 190),Z403⟩,⟨(R Z750 u143 143),Z2021,Z3934,(R Z750 u143 143)⟩,⟨Z1053,(R Z2297 u173 173),(R Z4038 u91 91),Z1053⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2699 u120 120) u124 124),Z4127,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1473 u157 157),(R u63 Z2808 63),(R Z4160 u124 124)⟩,⟨(R (R Z561 u73 73) u91 91),(R u98 Z1828 98),Z3525,(R (R Z561 u73 73) u91 91)⟩,⟨(R Z803 u48 48),(R u34 Z2119 34),(R Z3959 u124 124),(R Z803 u48 48)⟩,⟨Z1135,(R u112 Z2370 112),Z4062,Z1135⟩⟩,⟨⟨(R u1 Z211 1),Z1532,(R (R Z2938 u59 59) u185 185),(R u1 Z211 1)⟩,⟨Z630,(R (R Z1903 u69 69) u97 97),Z3895,Z630⟩,⟨(R u82 Z909 82),(R (R Z2193 u59 59) u171 171),Z3978,(R u82 Z909 82)⟩,⟨Z1200,(R u112 (R Z2483 u111 111) 112),Z4083,Z1200⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1628 u64 64) u160 160),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u67 Z343 67)⟩,⟨Z715,(R Z1982 u167 167),(R Z3917 u126 126),Z715⟩,⟨(R u82 Z1007 82),Z2233,Z4024,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u59 59) u179 179),(R Z4113 u126 126),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1746,(R u63 Z3238 63),(R u1 Z423 1)⟩,⟨(R Z771 u95 95),Z2044,(R Z3938 u124 124),(R Z771 u95 95)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2307,(R Z4043 u91 91),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1398,(R Z2724 u181 181),(R Z4131 u124 124),Z1398⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1495 u95 95) u125 125),(R u63 Z2817 63),(R (R Z4164 u120 120) u126 126)⟩,⟨Z606,(R u98 Z1840 98),Z3635,Z606⟩,⟨Z808,(R u98 Z2151 98),(R Z3964 u91 91),Z808⟩,⟨(R Z1153 u151 151),(R u63 Z2398 63),(R Z4067 u96 96),(R Z1153 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u63 Z1557 63),(R (R Z2961 u123 123) u125 125),(R (R Z298 u66 66) u69 69)⟩,⟨Z648,(R u98 Z1936 98),(R Z3901 u91 91),Z648⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2200,(R Z3983 u91 91),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2512,(R Z4095 u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z353,(R (R Z1632 u64 64) u160 160),(R u63 Z3128 63),Z353⟩,⟨Z723,Z1988,(R Z3923 u91 91),Z723⟩,⟨(R u82 Z1012 82),(R u112 Z2254 112),Z4029,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R (R Z2641 u119 119) u123 123),Z4118,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1777,(R u63 Z3245 63),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2060 u120 120),(R Z3944 u91 91),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2323 u111 111) u125 125),(R Z4047 u91 91),(R u82 Z1103 82)⟩,⟨Z1404,Z2745,(R Z4146 u120 120),Z1404⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1500,(R u63 Z2824 63),(R u67 Z173 67)⟩,⟨Z614,Z1866,Z3706,Z614⟩,⟨(R u112 Z818 112),(R u98 Z2160 98),Z3969,(R u112 Z818 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2472 112),(R Z4073 u96 96),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R u63 Z1566 63),Z2965,Z310⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1943 98),Z3907,(R (R Z666 u69 69) u73 73)⟩,⟨(R u67 Z949 67),(R Z2218 u111 111),Z3997,(R u67 Z949 67)⟩,⟨Z1247,(R (R Z2538 u81 81) u97 97),Z4103,Z1247⟩⟩,⟨⟨Z395,(R u34 (R u1 Z1669 1) 34),(R u63 Z3138 63),Z395⟩,⟨Z735,(R (R Z2008 u111 111) u119 119),Z3928,Z735⟩,⟨Z1037,(R u112 Z2267 112),(R Z4033 u126 126),Z1037⟩,⟨(R u82 Z1329 82),Z2647,(R Z4122 u124 124),(R u82 Z1329 82)⟩⟩,⟨⟨Z519,(R u67 Z1781 67),Z3318,Z519⟩,⟨Z780,Z2091,Z3949,Z780⟩,⟨(R u82 Z1113 82),Z2329,Z4051,(R u82 Z1113 82)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z2751 u125 125),(R Z4152 u126 126),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1469 u157 157),(R (R Z2800 u120 120) u126 126),(R Z4157 u126 126)⟩,⟨Z545,(R u67 Z1792 67),Z3488,Z545⟩,⟨Z789,(R (R Z2114 u73 73) u97 97),Z3956,Z789⟩,⟨(R u82 Z1121 82),Z2362,Z4059,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1513,(R (R Z2933 u59 59) u185 185),(R u1 Z205 1)⟩,⟨Z621,Z1892,Z3774,Z621⟩,⟨(R u18 (R Z900 u2 2) 18),Z2175,Z3975,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,(R u128 (R u112 Z2478 112) 128),(R (R Z4078 u96 96) u126 126),Z1191⟩⟩,⟨⟨Z334,Z1614,(R (R (R Z3092 u59 59) u64 64) u188 188),Z334⟩,⟨Z703,Z1955,(R Z3914 u120 120),Z703⟩,⟨(R u82 Z997 82),Z2223,Z4020,(R u82 Z997 82)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),(R u98 (R u82 Z2586 82) 98),(R Z4110 u120 120),(R (R (R Z1282 u73 73) u81 81) u91 91)⟩⟩,⟨⟨Z404,(R u98 Z1739 98),(R (R Z3199 u64 64) u190 190),Z404⟩,⟨Z751,(R u112 Z2039 112),Z3935,Z751⟩,⟨Z1058,(R Z2299 u173 173),(R Z4039 u91 91),Z1058⟩,⟨(R (R Z1366 u59 59) u155 155),Z2700,Z4128,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1478,(R u63 Z2811 63),(R Z4161 u126 126)⟩,⟨Z565,(R u98 Z1836 98),Z3553,Z565⟩,⟨Z804,(R u34 Z2128 34),(R Z3960 u126 126),Z804⟩,⟨Z1136,(R Z2380 u126 126),(R Z4063 u124 124),Z1136⟩⟩,⟨⟨Z287,Z1534,Z2958,Z287⟩,⟨Z632,(R (R Z1904 u69 69) u97 97),Z3896,Z632⟩,⟨(R u82 Z910 82),(R (R Z2195 u59 59) u171 171),(R Z3979 u124 124),(R u82 Z910 82)⟩,⟨Z1202,Z2488,Z4087,Z1202⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1629 u64 64) u160 160),(R u63 Z3125 63),(R u67 Z344 67)⟩,⟨Z719,(R Z1983 u167 167),Z3918,Z719⟩,⟨(R u82 Z1008 82),(R Z2245 u48 48),Z4026,(R u82 Z1008 82)⟩,⟨(R u18 Z1306 18),(R (R Z2616 u59 59) u179 179),Z4114,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1752,(R u63 Z3239 63),(R u1 Z424 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R u112 Z2046 112),(R Z3939 u126 126),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2309,(R Z4044 u91 91),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1400,(R Z2726 u181 181),(R Z4132 u126 126),Z1400⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1496 u95 95) u125 125),(R u63 Z2820 63),(R Z4165 u124 124)⟩,⟨Z607,(R u98 Z1841 98),Z3639,Z607⟩,⟨(R u112 Z810 112),(R u98 Z2152 98),Z3965,(R u112 Z810 112)⟩,⟨(R Z1154 u151 151),(R u63 Z2399 63),(R Z4068 u96 96),(R Z1154 u151 151)⟩⟩,⟨⟨Z300,(R u63 Z1560 63),(R Z2962 u123 123),Z300⟩,⟨Z654,(R u98 Z1937 98),Z3902,Z654⟩,⟨Z917,Z2205,(R Z3987 u96 96),Z917⟩,⟨(R (R Z1234 u96 96) u120 120),Z2513,Z4097,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z382,(R u34 (R u1 Z1663 1) 34),(R u63 Z3135 63),Z382⟩,⟨Z724,Z1997,Z3924,Z724⟩,⟨Z1023,(R u112 Z2256 112),(R Z4030 u120 120),Z1023⟩,⟨(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z4119,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1778,(R u63 Z3246 63),(R (R Z510 u66 66) u73 73)⟩,⟨Z777,Z2064,Z3945,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),(R (R Z4048 u91 91) u124 124),(R u82 Z1107 82)⟩,⟨Z1407,(R (R Z2747 u119 119) u125 125),Z4147,Z1407⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1503,(R u63 Z2826 63),(R u67 Z174 67)⟩,⟨Z615,Z1877,Z3732,Z615⟩,⟨(R u112 Z821 112),(R u98 Z2161 98),Z3970,(R u112 Z821 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u128 (R u112 Z2473 112) 128),(R Z4074 u96 96),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u63 Z1569 63),Z2966,Z320⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1944 98),Z3908,(R (R Z669 u69 69) u73 73)⟩,⟨Z950,(R (R Z2219 u111 111) u123 123),Z4011,Z950⟩,⟨Z1248,(R (R Z2539 u81 81) u97 97),Z4104,Z1248⟩⟩,⟨⟨Z400,(R u34 (R Z1729 u2 2) 34),(R u63 Z3139 63),Z400⟩,⟨(R Z747 u143 143),(R (R Z2009 u111 111) u119 119),Z3929,(R Z747 u143 143)⟩,⟨Z1038,(R Z2273 u124 124),(R Z4034 u91 91),Z1038⟩,⟨(R u82 Z1331 82),Z2652,(R Z4123 u126 126),(R u82 Z1331 82)⟩⟩,⟨⟨Z522,(R u67 Z1782 67),Z3325,Z522⟩,⟨Z782,Z2093,Z3950,Z782⟩,⟨(R u82 Z1114 82),Z2339,Z4053,(R u82 Z1114 82)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z2752 u119 119) u125 125),Z4153,(R (R (R Z1443 u91 91) u96 96) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
