import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816485367955) (lf 67626206978075) (lf 136349643374616)) (node (lf 927820697673220230) (lf 12685107357) (lf 66528037642343) (lf 1876014)) (node (lf 119307280507029) (lf 50033081294923) (lf 549502933931933746) (lf 14362124374)) (node (lf 352291) (lf 1728595) (lf 3162371) (lf 352291))) (node (node (lf 11208302727) (lf 12685058197) (lf 121510263619740) (lf 133051376877596)) (node (lf 1812127763) (lf 614467) (lf 4501501009324950700074) (lf 126456051843126)) (node (lf 87421711769747) (lf 14027432077) (lf 2040023) (lf 1015898)) (node (lf 30239724199943) (lf 16443449557) (lf 3293509) (lf 30239724199943))) (node (node (lf 900812294652559497) (lf 66524279136281) (lf 123709890961617) (lf 133051511095326)) (node (lf 99516339658901) (lf 1876173) (lf 132507057873101) (lf 131953878499386)) (node (lf 103914386186381) (lf 114363102445710) (lf 1121530463204868280) (lf 1876092)) (node (lf 32438747504683) (lf 118211661586583) (lf 10939924496) (lf 32438747504683))) (node (node (lf 112159850864778) (lf 4501284810151336165402) (lf 893029) (lf 15435874339)) (node (lf 118207768879239) (lf 8486430125394151096454) (lf 4722875450107926216752) (lf 16643981379)) (node (lf 87421510402190) (lf 123709085573321) (lf 1056879) (lf 87421510402190)) (node (lf 1450033) (lf 123709622509721) (lf 85772107743256) (lf 1450033)))) (node (node (node (lf 1597575) (lf 133603213598867) (lf 4501428942383386017818) (lf 10469359644)) (node (lf 97316511015053) (lf 4228341807) (lf 108807751488355205353373736) (lf 16241279022)) (node (lf 972861642219094152) (lf 129206509478091) (lf 16309313715) (lf 131955757547606)) (node (lf 1400995) (lf 50033618214931) (lf 3350935) (lf 1400995))) (node (node (lf 13355835527) (lf 279253966913945638) (lf 6510338079) (lf 10603577374)) (node (lf 10403111059) (lf 1663171) (lf 129207851638955) (lf 136351656640566)) (node (lf 102814874558603) (lf 1695823) (lf 1990839) (lf 131956428636256)) (node (lf 819747502366670982) (lf 16443416725) (lf 3318163) (lf 819747502366670982))) (node (node (lf 10403029131) (lf 12416639129) (lf 15101264080) (lf 1335342)) (node (lf 1237015) (lf 47834058006599) (lf 7584211047) (lf 13826023502)) (node (lf 121508719730829) (lf 53331750412361) (lf 8389615675) (lf 136354877866086)) (node (lf 58827026554891) (lf 1777753) (lf 13087408144) (lf 58827026554891))) (node (node (lf 25840603766799) (lf 103916399583387) (lf 1941733) (lf 16241680498)) (node (lf 118208171532423) (lf 7047028745) (lf 132507057856689) (lf 117661569302606)) (node (lf 87421510402190) (lf 123709085573265) (lf 1007711) (lf 87421510402190)) (node (lf 16174686377) (lf 136904298930389) (lf 100065759117336) (lf 16174686377)))) (node (node (node (lf 1335443) (lf 8929061900174174208146) (lf 53332555816989) (lf 113260167282716)) (node (lf 114910844559497) (lf 4228243487) (lf 136905372803273) (lf 12214362166)) (node (lf 972878684850651272) (lf 1053954476615417994) (lf 68727597867061) (lf 15033172058)) (node (lf 1384611) (lf 1089987672217763986) (lf 3178789) (lf 1384611))) (node (node (lf 13745036271623) (lf 101717107957911) (lf 6376054863) (lf 113260301500446)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 129758144315562) (lf 113262180548666)) (node (lf 837755303000948874) (lf 4058707078566841466894) (lf 1117025763931635894) (lf 15435874405)) (node (lf 11879653543) (lf 52232641470487) (lf 3244397) (lf 11879653543))) (node (node (lf 13624270987) (lf 12416524441) (lf 106993846205060452603936802) (lf 1597603)) (node (lf 47832447049751) (lf 98531217785703672605851654) (lf 7449960527) (lf 1597530)) (node (lf 990895282651873420) (lf 62127843434513) (lf 8255266907) (lf 136355146301546)) (node (lf 1053944578863022218) (lf 66526963769429) (lf 123154966773776) (lf 1053944578863022218))) (node (node (lf 87420906365067) (lf 103366643826842) (lf 495453140528414758) (lf 12482723886)) (node (lf 7896026202252887867526) (lf 13490512009) (lf 132506990739632) (lf 126457662455886)) (node (lf 18144022437905) (lf 132505178579089) (lf 778303) (lf 18144022437905)) (node (lf 1466419) (lf 123709622395033) (lf 117657945423896) (lf 1466419)))) (node (node (node (lf 2617319431) (lf 16443154611) (lf 123709890863261) (lf 15369207836)) (node (lf 936845489248256140) (lf 1540280) (lf 9150634525732254580904) (lf 12214550582)) (node (lf 50031738724379) (lf 15906480331) (lf 1103514964915290292) (lf 15704342618)) (node (lf 1876149) (lf 14564368595) (lf 3350935) (lf 1876149))) (node (node (lf 92919001325703) (lf 31339772813337) (lf 4722803383716721393744) (lf 15369224222)) (node (lf 46731190542357) (lf 1679561) (lf 68727060930637) (lf 12483076154)) (node (lf 3394471143134332141588) (lf 113813078204559) (lf 576527280542253112) (lf 16242221170)) (node (lf 12416524425) (lf 423386199232135190) (lf 3187075) (lf 12416524425))) (node (node (lf 15944059559947) (lf 1531963) (lf 8929260084949279064226) (lf 737315)) (node (lf 87421443301511) (lf 127008023109831) (lf 7449731119) (lf 15436636262)) (node (lf 3468267126628559306766) (lf 62128917192721) (lf 4722929499901061333052) (lf 16107143280)) (node (lf 4058562945784431853606) (lf 136903762043093) (lf 131951059927056) (lf 4058562945784431853606))) (node (node (lf 113810124972175) (lf 68723570860085) (lf 15638257863) (lf 14362001454)) (node (lf 3246879176145877778452) (lf 15638143177) (lf 1990771) (lf 136353267253326)) (node (lf 53328528777241) (lf 132506252353681) (lf 8658067553) (lf 53328528777241)) (node (lf 63225878470707) (lf 9150593986187843240088) (lf 126454038577176) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213615283) (lf 4501428942933745877066) (lf 10201563160)) (node (lf 927828394321764490) (lf 12685058205) (lf 66527500755017) (lf 15435874350)) (node (lf 101715094462601) (lf 58829979639883) (lf 549502933931802674) (lf 15369683030)) (node (lf 417827) (lf 50033618231379) (lf 3187075) (lf 417827))) (node (node (lf 13355786375) (lf 16443220149) (lf 6510338139) (lf 136349911810076)) (node (lf 10134659219) (lf 680003) (lf 130307900334283) (lf 128655075131446)) (node (lf 87421711769739) (lf 15906611405) (lf 2039991) (lf 15369764960)) (node (lf 56628540203047) (lf 14564368533) (lf 3342661) (lf 56628540203047))) (node (node (lf 1138699) (lf 66524279021593) (lf 123709823844560) (lf 136350046027806)) (node (lf 117108525703317) (lf 1876181) (lf 130307833233612) (lf 133053390143546)) (node (lf 121508719730843) (lf 113813011087502) (lf 8389615731) (lf 128658296356966)) (node (lf 58827026571307) (lf 14430134423) (lf 9664053264) (lf 58827026571307))) (node (node (lf 112160656171146) (lf 4501284809600976371738) (lf 958565) (lf 15436374118)) (node (lf 100615985488019) (lf 8486466154191170060422) (lf 4722875450107926020144) (lf 16644595832)) (node (lf 10671571094) (lf 132505178595529) (lf 1056863) (lf 10671571094)) (node (lf 26941189333009) (lf 136903762043081) (lf 86871619387416) (lf 26941189333009)))) (node (node (node (lf 1204363) (lf 6863008549520194945170) (lf 1810525) (lf 100066027552796)) (node (lf 97316511015049) (lf 4228341791) (lf 136905372803303) (lf 16643981358)) (node (lf 972878684850667668) (lf 113813212455051) (lf 1099011914909499570) (lf 133055269191766)) (node (lf 1466531) (lf 63228026183699) (lf 3178773) (lf 1466531))) (node (node (lf 11208417415) (lf 279253966913945622) (lf 6376087639) (lf 100066161770526)) (node (lf 12013723795) (lf 1728707) (lf 129758144512202) (lf 12214829110)) (node (lf 102815008776339) (lf 61028331806795) (lf 1892567) (lf 133055940280416)) (node (lf 1035927981128999074) (lf 9003002018649834406036) (lf 3309923) (lf 1035927981128999074))) (node (node (lf 13624254603) (lf 16711622839) (lf 123709823844560) (lf 12214255651)) (node (lf 30238650343447) (lf 56630151028807) (lf 7584211023) (lf 14362001475)) (node (lf 846763051944411276) (lf 44535523123217) (lf 8255332459) (lf 15436054630)) (node (lf 129205167022219) (lf 66526963769431) (lf 113259361976336) (lf 129205167022219))) (node (node (lf 43432789811215) (lf 102816351084699) (lf 2007269) (lf 16644333688)) (node (lf 118209782210711) (lf 14027399367) (lf 132507057660081) (lf 13825163342)) (node (lf 18144022470681) (lf 132505178595473) (lf 1007679) (lf 18144022470681)) (node (lf 132503030800529) (lf 123709622493337) (lf 102264782405656) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 7852171315) (lf 68725718605853) (lf 117658213859356)) (node (lf 792713258540826760) (lf 12685090993) (lf 136905372803241) (lf 13087719478)) (node (lf 1269787) (lf 7315497035) (lf 112434676543674628493180980) (lf 827482)) (node (lf 1482915) (lf 1089988771729391762) (lf 3326245) (lf 1482915))) (node (node (lf 22541666230281) (lf 12282290327) (lf 6376054815) (lf 117658348077086)) (node (lf 14161436819) (lf 1646787) (lf 129207784521898) (lf 117660227125306)) (node (lf 837756402512576650) (lf 114912858300615) (lf 2039929) (lf 15436914790)) (node (lf 12416589993) (lf 423386749323591750) (lf 3285391) (lf 12416589993))) (node (node (lf 11476885643) (lf 16711622825) (lf 106994141370980030466244642) (lf 13825761358)) (node (lf 87421443301523) (lf 118211393167559) (lf 7449960495) (lf 15033983072)) (node (lf 990895282651824268) (lf 62128917192781) (lf 8255266875) (lf 15704490090)) (node (lf 7315365933) (lf 66526963769417) (lf 15369109520) (lf 7315365933))) (node (node (lf 113809185431691) (lf 103366643761306) (lf 495452590436827174) (lf 548910)) (node (lf 7896026205551489900678) (lf 14564335817) (lf 132506990543024) (lf 128656685744206)) (node (lf 53328528793625) (lf 132506252353737) (lf 576527829895462974) (lf 53328528793625)) (node (lf 32439284441139) (lf 136904298930329) (lf 10201284632) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 12685090997) (lf 123160135106764) (lf 126454307012636)) (node (lf 936845489248256136) (lf 1540272) (lf 9150666052578913616040) (lf 123157516910646)) (node (lf 50029859659787) (lf 13758980237) (lf 1117027413064843444) (lf 16107044954)) (node (lf 125356406538402) (lf 14832804051) (lf 3178821) (lf 125356406538402))) (node (node (lf 92919001391241) (lf 66524279136309) (lf 4722803383716721393696) (lf 126454441230366)) (node (lf 10182981059645553156114) (lf 1745097) (lf 68727060930605) (lf 15369453626)) (node (lf 3394471143134332141580) (lf 114363102478534) (lf 576527279736946744) (lf 16643981413)) (node (lf 15637881001) (lf 14564384979) (lf 83572547584016) (lf 15637881001))) (node (node (lf 24740957921293) (lf 33539064487979) (lf 8929278099347788546210) (lf 1335386)) (node (lf 100615985504407) (lf 118211393151111) (lf 1974385) (lf 15705071722)) (node (lf 3468267126628559273998) (lf 123709085573325) (lf 4722929499901061201980) (lf 136355683172466)) (node (lf 4058562945784431853582) (lf 119311441764505) (lf 133050571571216) (lf 4058562945784431853582))) (node (node (lf 113810124955787) (lf 68723570860077) (lf 15504007367) (lf 737326)) (node (lf 3246879176145877778440) (lf 14564270217) (lf 67627817787443) (lf 13825441870)) (node (lf 53328528777233) (lf 8265082710607389065360) (lf 8658034801) (lf 53328528777233)) (node (lf 63225610002451) (lf 9150562459341049888920) (lf 128653061865496) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 4501428942933745877018) (lf 86871887822876)) (node (lf 927828394321764486) (lf 103916332548252) (lf 66528037642313) (lf 15704342574)) (node (lf 119309428007061) (lf 50033081278475) (lf 16443662563) (lf 126458199326806)) (node (lf 811043) (lf 63228026200147) (lf 3293443) (lf 811043))) (node (node (lf 10134610055) (lf 1499191) (lf 6510338135) (lf 10469998620)) (node (lf 10403094675) (lf 811075) (lf 130307900334251) (lf 131953610063926)) (node (lf 102815008792731) (lf 14832738445) (lf 1990887) (lf 126458870415456)) (node (lf 56628540137479) (lf 16443482325) (lf 3342663) (lf 56628540137479))) (node (node (lf 5033385995) (lf 12416639157) (lf 15101296856) (lf 10604216350)) (node (lf 954862087250813074) (lf 1026937276964864194) (lf 131957302001868) (lf 136351925076026)) (node (lf 103914386137229) (lf 1712209) (lf 8389615723) (lf 131956831289446)) (node (lf 32438747488267) (lf 14430036119) (lf 100065222246416) (lf 32438747488267))) (node (node (lf 1171471) (lf 103916399648939) (lf 1876195) (lf 15704809578)) (node (lf 118208171532435) (lf 1646665) (lf 4722875450107657584688) (lf 1015875)) (node (lf 10671571086) (lf 114912858284177) (lf 1056831) (lf 10671571086)) (node (lf 62125695688721) (lf 119311441666201) (lf 10939990040) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 8929061901273753084066) (lf 53332555817037) (lf 102265050841116)) (node (lf 114908697059465) (lf 4228309039) (lf 132506789404873) (lf 1015854)) (node (lf 7969822186296669536392) (lf 129206509461643) (lf 2007157) (lf 136353804124246)) (node (lf 1859747) (lf 133604958691475) (lf 3277077) (lf 1859747))) (node (node (lf 13355901063) (lf 279253966913847318) (lf 6376087631) (lf 102265185058846)) (node (lf 14161207443) (lf 1859779) (lf 129758144512170) (lf 12482797626)) (node (lf 102815008776331) (lf 4058707078566841499718) (lf 1892535) (lf 136354475212896)) (node (lf 1035920284480454790) (lf 1761367) (lf 3342691) (lf 1035920284480454790))) (node (node (lf 10403045515) (lf 12416622745) (lf 1859683) (lf 12215148598)) (node (lf 47830836387863) (lf 56630687948871) (lf 7584210991) (lf 14362894422)) (node (lf 990878240020267148) (lf 62128917192783) (lf 8255332443) (lf 131957099724906)) (node (lf 102266058326154) (lf 53332287348761) (lf 117657408552976) (lf 102266058326154))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 1892455) (lf 1335420)) (node (lf 6715326495144419672198) (lf 14564270279) (lf 132506789224625) (lf 123159127523406)) (node (lf 18144022470673) (lf 132506252353741) (lf 909407) (lf 18144022470673)) (node (lf 16174686353) (lf 136903762026649) (lf 13087473688) (lf 16174686353)))) (node (node (node (lf 873787397950750854) (lf 12416622771) (lf 68725987057693) (lf 10469720092)) (node (lf 936828446616682632) (lf 12617973936) (lf 9150666052579048063144) (lf 113261912113206)) (node (lf 32437673631771) (lf 14027432139) (lf 134706483601589) (lf 1876058)) (node (lf 1482921) (lf 1744981) (lf 3162419) (lf 1482921))) (node (node (lf 40133852274697) (lf 828762948696850582) (lf 6375989279) (lf 10603937822)) (node (lf 15944596496403) (lf 1679555) (lf 1941613) (lf 12482986042)) (node (lf 1286173) (lf 114912858300559) (lf 576527280542384216) (lf 15705350250)) (node (lf 11879653513) (lf 423386749323591702) (lf 3309941) (lf 11879653513))) (node (node (lf 13624369291) (lf 16711622809) (lf 133606435250403) (lf 14362001443)) (node (lf 100615582834835) (lf 127007486189767) (lf 7449927759) (lf 1876163)) (node (lf 1302559) (lf 62127843418129) (lf 8255135803) (lf 133057014022256)) (node (lf 61026049810471) (lf 66526963769369) (lf 126453501706256) (lf 61026049810471))) (node (node (lf 87420906365063) (lf 102816283967642) (lf 15638257891) (lf 1597486)) (node (lf 7896026205551422750854) (lf 15638077641) (lf 132506722107568) (lf 131955220676686)) (node (lf 53328528793617) (lf 123709085524113) (lf 8658067577) (lf 53328528793617)) (node (lf 63225610018867) (lf 136903761928345) (lf 123155503644696) (lf 63225610018867)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 123160135106716) (lf 128653330300956)) (node (lf 936845489248239752) (lf 1507504) (lf 1925227) (lf 12214640694)) (node (lf 50031738740763) (lf 14832771277) (lf 2040051) (lf 16241279066)) (node (lf 1368103) (lf 14295916693) (lf 3227973) (lf 1368103))) (node (node (lf 900812294115631238) (lf 31339772715033) (lf 4722803383716721328160) (lf 128653464518686)) (node (lf 86321931657363) (lf 1876169) (lf 62129722466349) (lf 126456320278586)) (node (lf 103914386186389) (lf 936862535504150670) (lf 16712016089) (lf 16644874360)) (node (lf 15637749897) (lf 119311441748119) (lf 85771570872336) (lf 15637749897))) (node (node (lf 86321394720907) (lf 4501284810151336230954) (lf 827491) (lf 15033720928)) (node (lf 118208171548823) (lf 127007486173319) (lf 62129856946257) (lf 16107724912)) (node (lf 3468267126078467915790) (lf 132505178595533) (lf 4722929499900524331068) (lf 16241361010)) (node (lf 4058562945784431820814) (lf 123709622509769) (lf 136349106503696) (lf 4058562945784431820814))) (node (node (lf 113810124955783) (lf 68723570860061) (lf 1044962122311188646) (lf 15033172014)) (node (lf 84122774184073) (lf 15638012041) (lf 64329148424243) (lf 14362034262)) (node (lf 53328528744465) (lf 8855378520966094717072) (lf 8658034785) (lf 53328528744465)) (node (lf 92487031319405306755432466) (lf 9150593986187843141784) (lf 131951596797976) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 4501428942933745811482) (lf 10940022812)) (node (lf 1187857) (lf 4228341815) (lf 66528037642281) (lf 16107044910)) (node (lf 828746454143238280) (lf 99740291179273090748661770) (lf 16309313747) (lf 128657222615126)) (node (lf 1368227) (lf 63228026216531) (lf 3326211) (lf 1368227))) (node (node (lf 11208351879) (lf 31339772698647) (lf 6510338127) (lf 10940039198)) (node (lf 12013707411) (lf 1630403) (lf 130307900137643) (lf 133053121708086)) (node (lf 102814874558611) (lf 15906480269) (lf 1990871) (lf 128657893703776)) (node (lf 100616656707719) (lf 14832803989) (lf 3342667) (lf 100616656707719))) (node (node (lf 9597722763) (lf 12416639145) (lf 15101296848) (lf 376867)) (node (lf 954862087519248530) (lf 1630279) (lf 7584211051) (lf 12483264570)) (node (lf 121508719730837) (lf 53331750412365) (lf 8389615707) (lf 133056342933606)) (node (lf 58827831894059) (lf 972895731106496662) (lf 102264245534736) (lf 58827831894059))) (node (node (lf 25839664226311) (lf 103916399648923) (lf 1908965) (lf 16107462768)) (node (lf 100615985488007) (lf 7047028807) (lf 132507057856721) (lf 1597564)) (node (lf 10671538318) (lf 132506252353743) (lf 1007727) (lf 10671538318)) (node (lf 11879653521) (lf 136903762043033) (lf 10200924184) (lf 11879653521)))) (node (node (node (lf 1597579) (lf 8929043885775664726162) (lf 68725987057755) (lf 13087506460)) (node (lf 97316510998665) (lf 4228309023) (lf 132506789404841) (lf 102266795671606)) (node (lf 972878684850667656) (lf 927853687049044106) (lf 68727597867123) (lf 14362312790)) (node (lf 10773348927599370633250) (lf 963886882651390098) (lf 3293461) (lf 10773348927599370633250))) (node (node (lf 7305658333200028598407) (lf 279253416822489110) (lf 6376087583) (lf 13087522846)) (node (lf 12013756563) (lf 630857) (lf 1062978719843958954) (lf 13087752250)) (node (lf 711654513434574986) (lf 4058707078566841499662) (lf 1761463) (lf 15033401440)) (node (lf 1384489) (lf 52232641470535) (lf 3342697) (lf 1384489))) (node (node (lf 11476787339) (lf 16711622837) (lf 63229100089443) (lf 12483584058)) (node (lf 47832447000599) (lf 56630687883271) (lf 7449960551) (lf 737347)) (node (lf 990895282651873428) (lf 53331750412305) (lf 8255332411) (lf 133056611369066)) (node (lf 128654337392778) (lf 66526426882073) (lf 9664413712) (lf 128654337392778))) (node (node (lf 43433863667727) (lf 103366643826858) (lf 495453140528414790) (lf 12214255662)) (node (lf 7896026205551489900690) (lf 15638012103) (lf 132506990739664) (lf 15369617486)) (node (lf 53328528793629) (lf 123709085556881) (lf 909375) (lf 53328528793629)) (node (lf 131953274978448) (lf 136904298930377) (lf 113259898847256) (lf 131953274978448)))) (node (node (node (lf 1105927) (lf 12685058227) (lf 123709890928797) (lf 123155772080156)) (node (lf 7674638247921714299016) (lf 12617973936) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 50029859676187) (lf 14832738507) (lf 1117027414004498612) (lf 15435874394)) (node (lf 1876137) (lf 7852433429) (lf 3309875) (lf 1876137))) (node (node (lf 84122371432583) (lf 1515577) (lf 1843297) (lf 123155906297886)) (node (lf 29139004497941) (lf 1745091) (lf 68727060930667) (lf 123157785346106)) (node (lf 33537319477275) (lf 114912858267791) (lf 576527280542384184) (lf 16108003440)) (node (lf 15637815465) (lf 423386749323493398) (lf 3252619) (lf 15637815465))) (node (node (lf 13624500363) (lf 9150418326558640242840) (lf 8634112179769926238370) (lf 14362632278)) (node (lf 118207768879251) (lf 113812943986823) (lf 7449927727) (lf 15435874371)) (node (lf 3468267126628559306774) (lf 62128917192777) (lf 4722929499901061333084) (lf 136355548954736)) (node (lf 61026049777679) (lf 123709622509781) (lf 128652524994576) (lf 61026049777679))) (node (node (lf 113809185431687) (lf 1548349) (lf 128108608643271) (lf 13825065006)) (node (lf 1253401) (lf 14027399305) (lf 1085497268139327664) (lf 133054732320846)) (node (lf 18143888220177) (lf 132505178546321) (lf 8658067569) (lf 18143888220177)) (node (lf 32439284424723) (lf 9150593986187843240136) (lf 15369175064) (lf 32439284424723)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 123160135041180) (lf 131951865233436)) (node (lf 3422724115) (lf 581699) (lf 59930565173323) (lf 15369420854)) (node (lf 50031738707987) (lf 15906513101) (lf 2040039) (lf 16643981402)) (node (lf 30239724216359) (lf 14832836821) (lf 3260741) (lf 30239724216359))) (node (node (lf 900812294652502150) (lf 66524279136297) (lf 4722803383716452892704) (lf 131951999451166)) (node (lf 99516339626131) (lf 1745101) (lf 110016382146554406048989228) (lf 128655343566906)) (node (lf 121506572230805) (lf 114363102478478) (lf 16711884985) (lf 1015909)) (node (lf 1400875) (lf 14564384967) (lf 86871082516496) (lf 1400875))) (node (node (lf 112710479126669) (lf 4501284810151336230938) (lf 860261) (lf 1876131)) (node (lf 100615582834823) (lf 8486466157489772093634) (lf 4722875450107926216784) (lf 16241942642)) (node (lf 87421577519247) (lf 114912858316945) (lf 1056891) (lf 16644014200)) (node (lf 4058562945234340462606) (lf 136904298930391) (lf 9664692240) (lf 4058562945234340462606))) (node (node (lf 711647915559436422) (lf 12685107381) (lf 1908841) (lf 827438)) (node (lf 101715094462613) (lf 1663051) (lf 549502933931933778) (lf 123159664394326)) (node (lf 319523) (lf 8855446076609772716176) (lf 8657969249) (lf 319523)) (node (lf 102816619602099) (lf 52233044189211) (lf 133051108442136) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8626484cb0de1 0xcfa3b1c2f30589 0x1a0a3b2c34305d6 0x1a1a3b3c745099a) (w 0x1d9e3b384c909ae 0x17e23b4c1a308e5 0xd7c19f476b87aa 0x1d243b587248edb)) (q (w 0x1dbe08e86b68ed7 0x14d23b8c3e50589 0x47435e47738902 0x15542b947758e2e) (w 0x1de626485728eef 0x1dee1a083150ec5 0xd961af83650589 0x7623bec30b0589))) (q (q (w 0x2a40b2477f8346 0x4ac138478182ce 0x1e1606c81668f07 0x10fa3c3c47f0a69) (w 0x1ad23c4c35902fa 0x1d123c5c5510aa6 0x1bf23c6c4c7099e 0x1c423c7c423084a)) (q (w 0x1e3c3c8c6ff0856 0x1e4e08e81588f1f 0x18d23bdc77b0685 0x18da3cac4230852) (w 0x1e563ca8711085e 0x10fa3cbc1c703b5 0xb642ea47998796 0x82400a479b8b9a)))) (q (q (q (w 0x16e42ca479d8316 0x1e7e240853a8b2b 0xd7416247a18aea 0x82a3d1c2eb05c2) (w 0xa0436347a5842a 0x1ea6126819a8f4f 0x11223d5c3f10891 0x3740b347ad86ce)) (q (w 0x1ec606e81628f5f 0x1a5a3d9c6290cf2 0x1ed60b180db01ba 0x1ede36686570029) (w 0x1ee61f080dd0211 0x11223ddc1e90539 0x10ac31a47bd86e6 0x1ad42a386c68f7f))) (q (q (w 0x1b4432d80148f83 0x1ad409381290f87 0x1f1e3d8878e8f8b 0x1f26390842b0e1d) (w 0x1f2e33686e70029 0x1f3632e86d30029 0x1f3e357864f0029 0x164c15885890b45)) (q (w 0x1f4616c833a8b47 0x1dc23d4c2510f51 0x10c437e43db87b6 0x1ec3754771885a) (w 0x1ec37647d38f86 0x1ec00a47d58f9a 0x109c21886fe8faf 0x19f421286788fb3))))) (q (q (q (q (w 0x1f761ad82c48fb7 0x1f7e34b842b0d31 0x1f86381842b0e29 0x197e162865f0029) (w 0x1f8e39184230e29 0x1f9639784230e41 0x1f9e349864d0029 0x1fa612480db020d)) (q (w 0x1a6c34b83cb0d51 0x1fb603d81648fd7 0x19b40cd47ef825a 0x19343d4466d8e82) (w 0x150c2ad464d8d3e 0x1c0c32b819a8fe3 0x193c35d819a8fe7 0x1aac146868c8c9f))) (q (q (w 0x1e7409686288d77 0x1fd63378675051e 0x18ac349812d0f39 0x1fd63fa8291051a) (w 0x16260c785890b25 0x4ac2c9c0d302c5 0x10cc21286368fef 0x1fee03d86768ff3)) (q (w 0x1ff6096812b0f85 0x1ffe096812b0029 0x10f2400c4550959 0x15d43224803884a) (w 0x15e42ba872c900b 0x1974391819a900f 0xe9c0a380c69013 0x14403f41478442)))) (q (q (q (w 0xb8a405c3410676 0xc5c162480d854e 0x203e223833b0552 0x1e2c35f85550e31) (w 0x1b6426486dc8f17 0x204e1ad880e9023 0x111440ac0a3028d 0x19c240bc111021e)) (q (w 0x18b240cc6290516 0x206640c82910512 0x206e052813d018d 0x205c0b183a30442) (w 0x92414c80db0fd2 0x1efe3df8632902f 0x1efc219842f0df9 0x18ec26a86308f7f))) (q (q (w 0x207e1c38716903b 0x1c7a410c5430ae5 0x52411c643085e 0x31a412c6490cea) (w 0x209e05283a7027e 0x194e36486530029 0x1fe437f84290c65 0x1904227863c8853)) (q (w 0x20a614881dc8ff3 0x6b23d1c7a309e9 0xbd424c41ad830e 0x1d32415c4f309e2) (w 0x9ba416c4cf0992 0x13d20ffc27f03fe 0x1a1a417c2f305f2 0x1a12418c74d09a6)))))) (q (q (q (q (q (w 0x20c641884cd098e 0x20ce33c83cb0d15 0x20d633e84d30e4d 0x185c39784130e21) (w 0x11a418f84c4906f 0x20ee067822c9073 0xd0241ec50f0a71 0x71c130483f85ba)) (q (w 0x14e2421c27d1083 0xeb43c74845879e 0x21260fc825e908f 0x113c425c5690a01) (w 0x143c3938725109b 0xc42427c72d0e5e 0x21461a08343062a 0x9c41378053039d))) (q (q (w 0x1ca2429c65d0526 0x156425a84b709e2 0x9dc10d82570376 0x15a42b188530536) (w 0x1cb4397850f0e4e 0x213c0fc86b703e2 0x1a6c293872b0a56 0x1ea442386ff0a5e)) (q (w 0x130a423c7230cba 0x6ec27a84f1063e 0x120426f484f832e 0x4c242ac4b710a7) (w 0x68c38b4857800a 0xf5429c48598d32 0x217625b855690b7 0x15a442fc1f90a01)))) (q (q (q (w 0x218e0f8850090c3 0x211c21384230fa5 0x58a432c79500fa 0x218435a88678256) (w 0x1c5c38e850f089e 0x211c21187190d32 0x394293852b0a5e 0xa12432c79510ca)) (q (w 0x21943c748698436 0x211c21384230dd6 0x21ae072801490cb 0xd141a0486d81d2) (w 0x21c623484c290df 0x21ce29585270e8d 0x21cc38285250e15 0x15b42b1885490eb))) (q (q (w 0x21de297825690ab 0x21e610a821b04e1 0x143c3d7885b0be5 0x21943c785270e3a) (w 0x211c21182370ac6 0x108c38f87e50f2a 0x7e41174847908e 0x21ee0e381de90cb)) (q (w 0x1e3a43ec1cf04e9 0x21f2423c8470a42 0x21f603d807d0ffe 0x21fe376842d0e21) (w 0x16442dcc5b90b01 0x724440c18f0002 0x11fc29b41c38386 0x220e0f0829c8393))))) (q (q (q (q (w 0x211c2b8856d03ba 0x143c321488580ca 0x19f4211867a910f 0x2222442c8851113) (w 0x8aa442c8850346 0x15c42b485030762 0x1c9429587908763 0x21f43594791910a)) (q (w 0x10a432b86cd0dd2 0x1c5a32bc425084e 0x1e443c784230a56 0x14bc34c4791910a) (w 0x2216211879110fb 0x8d432b819d10f5 0x143c227850103e2 0x1c34385870501c6))) (q (q (w 0x148c294852d0f6e 0x1f6c34b807b00fa 0x10a4383870f0dd2 0x15a42138425110a) (w 0x19442385710ada 0x67423946578f22 0x13fc0f883af046a 0x38c2b685690a02)) (q (w 0x1bb403d807d0f9a 0x10a437f850f089e 0x1cb439587250fb2 0x148c294852d0a5e) (w 0x195c39787270d36 0x31a1d7c8470f22 0x43c13f84298746 0xf232bc299020e)))) (q (q (q (w 0x58c3ca479185f6 0x1d24295870c8fb3 0x147c29087048fb7 0x221c32247db8fb6) (w 0x1474290870a908f 0x1d6c293870c910b 0x149c38e4885910a 0x14a438548878f1e)) (q (w 0x149c35348898d2e 0x1fc2444c8890a5e 0x21f43c7488b84fa 0x160c2c0800090fb) (w 0x160e175880c8b03 0x157242dc24110b5 0xb41a0488d896e 0x22460fc825c911f))) (q (q (w 0xcfa449c2410459 0x6aa2c1c3430b06 0xa1414b41ab830e 0x1b140e3868a912b) (w 0x108c21386ea912f 0x216c2f9487f90fe 0x158c44dc7af1133 0x1c7c287852f0d32)) (q (w 0x149c211871d0a42 0x227e287884a913b 0x1c9c22785210e5a 0x149c395852b0e4a) (w 0xebc3c787e5113a 0x4b416d88509143 0x15c3e648518ffe 0xf1407480e50686))))))) (q (q (q (q (q (q (w 0x7c4428816904ea 0x143c43086b71142 0x1cb4392872b089e 0x1b4c32e87270d36) (w 0xebc3f2887f113a 0x149c29585210a5e 0x9dc2ad43af8f1e 0x22760d1822c90a3)) (q (w 0x14e21d7c3af0f29 0x10542ad48a18482 0x22961b182c49147 0x15c42b481f904c5) (w 0x105413e855a914f 0x21aa454c5690ac6 0x5940b1804f00fa 0x1e54211887f0da2))) (q (q (w 0x229c089878f0312 0x1f444d486b837e 0x1c7c28785630ffa 0x226244dc5210846) (w 0x143c44d87c78f8e 0x1f9443f871f0d6a 0x158c435878f0a42 0x108c43e87950846)) (q (w 0x221a435c423110e 0x119422c48878846 0x1f40b34899831a 0x185409087c3114f) (w 0x143c44d86b51152 0x196c43685210e3e 0xc343e384230da2 0x116438f84b30a1e)))) (q (q (q (w 0x196c43e85210a56 0x1f8c3f2887f0da2 0x21ac44384f90f1e 0xebc2b184230f2a) (w 0x1f5418683428cb7 0xf1407480e510da 0x1f1e194865d0da6 0x1f8e02980550965)) (q (w 0x1f9641b888b0c2d 0x1ffc35b87cd0242 0x1cbc32e86d30ac6 0x1f1c0b3465d8f2a) (w 0x21fc32d83af0f2a 0x1f8c32e807d0f1e 0x1cac28787c70fb2 0x14ac293872d1132))) (q (q (w 0x1e3c3ca887f0a42 0x196c39786d3075e 0x13c02884b2875f 0xec628783b08cb7) (w 0x139232ec1f90451 0x148434b478f86b2 0x13c0b247958a46 0x147422c47c780a6)) (q (w 0x14b422c47d98a3e 0x1ffc0e6486b8a52 0x58c0b3805300fa 0x7940ed487d8312) (w 0x221e0d181dc90ff 0x90444dc0cb0455 0xf6c06b83c69153 0x7e411548ab8026))))) (q (q (q (q (w 0x22be064822c915b 0xd02458c1e70125 0x34c00a48b386c6 0x123427748b581b2) (w 0x15c42b681da916f 0x22ee07281629173 0x1bea45ec4b509dd 0xd9c22148bf8a1e)) (q (w 0x230e03e88249183 0x14ea462c07d0f09 0x158c3cf48c7879e 0x1f401581689193) (w 0x233625b84e29197 0xb12467c4810a6d 0x6dc24c48d1873e 0xb12469c4ef09e6))) (q (q (w 0x224a46ac3d707ba 0xfbc16248d78ae2 0x236e17682c491b3 0x112246ec50f09fd) (w 0x23541e348df91aa 0x238e25a855691c3 0x76a472c50f0a6d 0x68c23848e780da)) (q (w 0x23ae0fc850291d3 0x1382476c2370455 0x68c46b44e18902 0x15b42b184e491af) (w 0x111c19a816491df 0x23ce25b84de91e3 0x7ba3eec3610fb9 0x15b43cb48f586ce)))) (q (q (q (w 0x1e419e48f78ae2 0xd9c19d48f986d2 0x1a4c0d186d891f7 0x1940ee852f0a56) (w 0x23ec36e81e50686 0x1b3447c85c9104a 0x4c15386d10856 0x15c42b68009001e)) (q (w 0x1f0c21587b691fb 0x17b42f2801491ff 0x23f615488fc8bcb 0x2406377842d0e29) (w 0x240e14e821b0535 0x252482c19503de 0x1c404c81e7007e 0x42dc859a920f))) (q (q (w 0xd4018859b8562 0x3e407d80b9016a 0x85c14c403582ee 0x220205cc7a50416) (w 0x23a20fbc1f303ee 0x88c28d45b98902 0x1be4216871e8a37 0x23a614084208f4b)) (q (w 0x522dcc56d0b71 0x10b432941918322 0x6cc12b49098f86 0xb12485c29b0532) (w 0x1c40b2490d86e6 0x1a642168694921f 0x17bc21685f29223 0x112418e84449227)))))) (q (q (q (q (q (w 0xae415f83fb122b 0x1bac21586e8922f 0x120427249198ee2 0x24761e788c89237) (w 0x246a2d1c5a3031d 0x1c1a48fc56d0ac6 0xbcc22248419082 0x10c433c4921888e)) (q (w 0x10ac35a49238cee 0x46430949258d66 0x10ac38b49278dfa 0x10ac33d49298e0a) (w 0x10ac2f9492b8cf2 0x104c2ae492d8be2 0x1c24215871a925f 0x115e23284569263))) (q (q (w 0x107620e82bf083d 0x1a2a20fc359087d 0x1a42e249338a3a 0x155438d49358cde) (w 0x24e62b48156926f 0x15ca49dc36f088d 0x24fe211893d8af2 0xce019824301f5)) (q (w 0x90e293852b08b1 0x155422cc3870809 0xc04182859a9283 0x130e19184c29287) (w 0xfa4a2c1e909e1 0x13d24a3c02305e2 0xa2c0ab49498916 0x474203494b823a)))) (q (q (q (w 0xe241c1859a929b 0xfc41f582c48b37 0x23661f488d8929f 0x13ba486c36d1219) (w 0x4540ab49518986 0x5b42f049538516 0x7401f49558b76 0x101a4abc09d0132)) (q (w 0x202a4acc547081e 0xcfa4adc341004e 0x15ca4aec055009a 0x6e401e495f89b2) (w 0x161c2cc85a692c3 0x15ca183c001060e 0x1e41a045a78ece 0x25962a3867a92c7))) (q (q (w 0xeda4b3c34d09bd 0xd1419649698192 0x25b62ba868c92d7 0x55a4b7c0d1076d) (w 0x18224b8c28f01a2 0x5cc0bc86290246 0x25d62a3868c92e7 0xf5421d49778ae6)) (q (w 0x25ee207843a92f3 0x6b24bec1e70539 0x5cc2f3497f8362 0x260e16683b69303) (w 0x10ea4c2c40f0aad 0x1e740e64987882a 0x1a0c26a85729313 0x18a44a586709317))))) (q (q (q (q (w 0x263e207868c931b 0x25d428689850d19 0x264e14082989323 0x19ba4cac5490ae5) (w 0x5cc4c64997851e 0x1a1a4c6c629085e 0x120423749998ee6 0x24a4cdc6870ece)) (q (w 0x12d44c2499d8206 0x267e34685470a1a 0x226a4cdc99b0d05 0xd1421e489b851e) (w 0x1a3420784389343 0x1a1c3b388529347 0x268e1a289a2934b 0x2ac00a87fb01e9))) (q (q (w 0x268a3fdc6750c92 0x13c4c449a39066 0xcea4c4c5090966 0x147433a82e31346) (w 0x19f447d89a49347 0xd1428e868b1346 0x149c49582e30676 0x19ec34184b50cea)) (q (w 0x26962a385729347 0x1e724d3c42d0ae5 0xa1c33889a98396 0x19d428584b3134e) (w 0x269a4d5c5290cde 0x1ffc13a49a789aa 0x269c4d6c2870ce2 0x18a44d58509094a)))) (q (q (q (w 0x19bc346854712de 0x192441989910a52 0x10b426a84b50cea 0x18224c8c679059a) (w 0xe9422249ab8826 0x11344cd49af8742 0x26ce34084c49363 0x1f8c0b249b5857e)) (q (w 0x12cc4c489a9039a 0x10b44bb49898a16 0x12944d689a989aa 0x25bc31489890a12) (w 0x19f4166842d135e 0x149c33c851d1322 0x19ec4d186770cea 0x1924294866f0d06))) (q (q (w 0x26b61c489429313 0x10b426a828f0ae5 0x26e63d4829c936f 0x179c4da844909d6) (w 0x19f44c483c9079e 0x19e428e868b1322 0x19ec4d186770a4e 0x262634186810c92)) (q (w 0x1a0a4c8c2870ae5 0xb3419649999332 0xd9c33b84d5065b 0x110c1a289991347) (w 0xbfc341899f0cfa 0x19ec28e868b0cf2 0xe8428685271256 0x111433e49bb874a)))))))) (q (q (q (q (q (q (q (w 0x26ec4dfc833137b 0x147429383a1074a 0x66c3d487ba9377 0x19c414389a50ece) (w 0x192400a879d040a 0x81633786750d02 0xb344b781650c51 0x1f8c18680510cee)) (q (w 0x19c414389a48f53 0x128c3d486750f3a 0x149c33c85290cde 0x33c0b1898c8f53) (w 0x81405780ab0bce 0x19dc18680150f3a 0x19d432487a909aa 0x19e4294866f0d06))) (q (q (w 0x142c293892b0cf6 0x1a3433e84a31376 0x1440b242059312 0x18a433887ff0f3a) (w 0x19d4324828f050e 0x142c2b987a98cde 0x904115498d8a52 0x27061f585e7019e)) (q (w 0x270e13e811904bd 0x27041d584170c12 0x543ce80a70ce2 0x263426a8677061a) (w 0x1a0c33a86490a8e 0x1a2c29386790cde 0x142c3d481f10a3a 0x19ec102868d0a52)))) (q (q (q (w 0x128c4dd85271256 0x45c31442059312 0x13543d68676931b 0x1ea44bb86830ece) (w 0x8141e488330cfa 0x19ec49589bb0a16 0x149c29489890946 0xf244df42058a3a)) (q (w 0xcfc014833a8f53 0x26261a2843892ef 0x25dc33b49bb92ee 0x267e4cf867a937f) (w 0x26f24e0c3cf1141 0x267e1d283a1133e 0x137c1a2834d137d 0x12d434387670902))) (q (q (w 0xd0a4dec67d0d06 0x3640b149bf805a 0x271e0f4829a938b 0x272610182650336) (w 0x192428484b3039a 0x2624e5c0030d02 0x7b403a89cd80c6 0xd3c13785c30502)) (q (w 0xa1c21c8671068a 0x272c28584a5134e 0x19dc166896f0c52 0x19bc00186831376) (w 0x1a3420785470a52 0x267c4958833137a 0x149c33c851d0d16 0x19ec33e82bf040a))))) (q (q (q (q (w 0x16ac229899a934f 0x16841a085a9058e 0xd4c2e182b100ee 0x19cc1a2835706b2) (w 0x1a1c24e867f0c8e 0x12d4343876710a6 0x8dc14e43538d06 0x16860dd829c86af)) (q (w 0xd144ddc1e909ea 0x1924101819b0872 0x1474419892b0d02 0x263c1a980b90a4e) (w 0x269c251830f0a16 0x13e433a86490cfa 0x140018395057e 0x267c28e868b0a52))) (q (q (w 0x25da1a9c67b040a 0x272425949a786ce 0x26f634086490a16 0x9dc092892f0c11) (w 0x1424252826f04ea 0x25bc31484b5137a 0x19bc3468547059a 0x24be29386790a52)) (q (w 0x24bc33882871351 0x1a0c4da89a70cee 0x8144cf85290cde 0xd4c293892b0cf6) (w 0x59c00e8108925f 0xe9c4db862901b2 0x1a3433b8547088a 0xf3c2f389b5134e)))) (q (q (q (w 0x19bc341892f0792 0x147434586790a52 0xd4c293867b040a 0x26464c88670925f) (w 0x269e2f382410a75 0x192410189bb0335 0x26cc05c83670d02 0x14a400282bf0c92)) (q (w 0x24bc251830f0a16 0xc15f867506a6 0x111205cc205133e 0x149405c42058792) (w 0xd4e4b689328173 0x25dc17140b98172 0x81c337492f8676 0x259a499c819051e))) (q (q (w 0x111c33e49678aee 0x1a2c33b848112ce 0x1d9c293851d125e 0xc8c18c84b50d06) (w 0x1a342608687063e 0x1a0433a80b9058a 0x47420240b98a4a 0x4dc0a7860892cf)) (q (w 0xeca09bc2770226 0x26a633b899f859a 0x100a4dac50d0ee5 0x7b44dc49b785fe) (w 0x5d40b985c30bce 0x10ea4dcc6810c92 0x167415849bd9066 0x248c3d4899e8b3b)))))) (q (q (q (q (q (w 0xc8c18f892f0cee 0x19e434186750632 0x149405c83811366 0xd0a3d4c51d0a4e) (w 0x5418684b3009e 0x44c20242e385c6 0x3442f38629138a 0x192417183b5019e)) (q (w 0x151c33c866f0cea 0x1a0c41989a9081e 0x8141d942e38cf2 0x19f44608677059a) (w 0xe6c33d892b05c6 0x1a34162838d0732 0x1a0c33c87a90982 0x14a4293851d0a0e))) (q (q (w 0x1a0405c83810a4a 0x260431440b98cea 0x5443680d705c7 0x55a1c6c6750c92) (w 0x109421c47a98196 0xc24497486d869a 0x260616287dd1247 0x19ea4d4c113080d)) (q (w 0x10bc2b949b3881e 0x24ba4e2c28f0a8e 0x272633b83091312 0x272e240857b0a69) (w 0x170a4e7c57d0871 0x25324e8c17503da 0xb34237494d8aaa 0x101a4e9c4d508df)))) (q (q (q (w 0x12aa4eac5550232 0x151c2d349d79362 0x276e1b388d293b3 0x19c2499c9330c51) (w 0x943fd49dd850e 0xd0c03c837e8ff7 0x5ec21d49df925e 0x12ac02b830e93c3)) (q (w 0x26c64d889e3895a 0x10ec4ac81370ab5 0x18a209bc40f0a8e 0x263c4e74997932e) (w 0x234c1a2867b139f 0xafc33a89b093cb 0x1a2c3418677059a 0x149c33c80b90a3a))) (q (q (w 0x101c4d684049363 0xb3426a8473034a 0x26b409289aa935b 0x66c13f82710226) (w 0x274c23f8483128a 0x191c33982870ce2 0xe54340867f0c92 0x13544e286290a8e)) (q (w 0x14242b9866f0cee 0x19d42a389e3089a 0xafc28e868b0a52 0x19e433b84d50d1a) (w 0x1a0c4d8867b0a4e 0x271433744838172 0x1f5c0b249ab8ece 0x23144c887ff0fee))))) (q (q (q (q (w 0x19d432483cf0bce 0x23144d347d78a8e 0x1ffe33a86490ffe 0x59403d88b5134d) (w 0x19d432487ff02c6 0x111c1cf84488c93 0xa1c32486708fff 0x147434585290cde)) (q (w 0x26ac31487d70ae6 0x19e4294866f0a8e 0x1d9c241868d0a4e 0x147434586870902) (w 0x120c33d89db0d06 0x120e28e80b90d02 0x192633b834d139d 0x19bc14789d90d19))) (q (q (w 0x230c0b247d78a52 0x142c02b826b0412 0x256245ac4ad0956 0xbfc25482750226) (w 0x14244cd82c713be 0xa1c33888b5089a 0x1924294866f0cea 0x1a2c15f88330d0e)) (q (w 0x18a405c85270a3a 0x2764241867d0fae 0xa0413846498d1a 0x273a45ac1250faf) (w 0x120c33e8833068a 0x147446985270d16 0x19ec32486810172 0x81418b89d68907)))) (q (q (q (w 0x8163418677059a 0x12ac18b8315088d 0xb34324c99b089a 0x234a4c8c6830cee) (w 0x2e44c08991121a 0x147434585270cf2 0x1a0433a8483058a 0x263c43689c89323)) (q (w 0x19ec34386790cea 0x264433e883313ca 0x19d43408483058a 0x147434585270172) (w 0x260410287728907 0x1a0434389af058a 0x1a2c33c86830cea 0x24ac241850d0a3a))) (q (q (w 0x268a102c0b90a4e 0x1a0410288d3068a 0xbfc28e86790d06 0x24ac24185050956) (w 0x19ea102c0b90a4e 0xea41d2868d026e 0x1a1c4698315058a 0x81433e8833136a)) (q (w 0x143428284ab05fe 0x2e433a86810906 0x24ac28e868b0d06 0x1474345896d0a4e) (w 0x81624584ee826f 0x15ca09bc525026d 0xab444c43a98aee 0x115e0c684568907))))))) (q (q (q (q (q (q (w 0x6a2108c18b0421 0xaac1c741a9830e 0x14162358518871f 0xb7a22dc18d08b5) (w 0x62c10742df854e 0xe461558390841f 0x73a0e6c1890399 0xaa418741cf8312)) (q (w 0xe4e1558392861f 0x145a170c2a705c1 0x62c106451788d6 0x82e0c5820a841b) (w 0xc420e8c18903a1 0x119c24a43118552 0x125e2338496892b 0x131224dc4670935))) (q (q (w 0x119c24c44c588d2 0x146603d88c28933 0x21aa3ecc18d0fb1 0xe9428d486b831a) (w 0x90e0c682428a37 0x1222231c4630a25 0x60c0fe448988be 0x7f623084be8307)) (q (w 0x1142168c29f05a1 0x6142294451830a 0x114e124864c830b 0x252a230c57d10b5) (w 0x108c4ac44bf885e 0x1e262bf87888a27 0x107a3fac2070fe9 0x1524421485b8afe)))) (q (q (q (w 0x21b62a3893e9087 0x8ba183c2a1060d 0xa3c4544899850e 0x6060c081c29153) (w 0xeda0e1c28f0455 0xa844a148c3884a 0x24fe2a384028543 0x166a4a1c42312f5)) (q (w 0x108c202459b8546 0x204e15c88129297 0x23d1c2a70f45 0x161c00045858b0a) (w 0x63e2c8818e8003 0x1672158c59f0561 0x16cc15845878b6e 0x163e2d4858e8563))) (q (q (w 0x22c2c5a90b09 0x61c00a40018b32 0x64e0c98014830f 0x520c6c18d0029) (w 0x62c00a41898312 0x164631380148317 0x522ccc6630029 0x199c00a459d8cd2)) (q (w 0x16a630380148b3f 0x522d9c66b0029 0x170400a45b78cca 0x1e003819a802b) (w 0x66a006c00d0335 0x19440cd40118022 0x114615284508337 0x11420c2c2a50309))))) (q (q (q (q (w 0x11740c2445188ba 0x11761568456830b 0x1f6222dc46508b5 0xab443545c1855a) (w 0x11ae235851a8c0f 0x632121c2ad0485 0x1b540cd418d855a 0x146e31785908337)) (q (w 0x16722c8c6d90b31 0x1b742cf45998dbe 0x167e30785a88b3b 0x16da2d4c6e30b65) (w 0x172400a45b38db6 0x16de2198970802b 0x2532313c2891085 0x15e44a14651885e))) (q (q (w 0x1996219896e8cc7 0x2502333c2c11025 0xe6422246698856 0x19d4162866b8736) (w 0xcea3ecc1370d02 0x234c3244813858e 0x12ac33b8315059a 0x141c33c89810d16)) (q (w 0x1f6415f85270a3a 0x2e434086750d06 0xcb2324c525026e 0x12dc346432d8606) (w 0x1a14267848109be 0x133c19647d98c92 0x210e2678572865b 0xd9c435c32d0ced)))) (q (q (q (w 0xd143ec86871283 0xe7c22486490d0a 0x25061a289408fb3 0x62a4a6c87111a5) (w 0x111a4acc00d000e 0x15442b9496d8816 0xd141ad886a92df 0x25ee19184f292e3)) (q (w 0x73a4c8c02501e1 0x73c13a499b80a6 0x269e08e825e9347 0x149c495886b0cf1) (w 0xd1432486850cf6 0x1fd418889be90d7 0x14640b38165025a 0x192449987ff10d6))) (q (q (w 0x82433a8681058a 0x19e43ec86828feb 0x1a04162851d0d16 0x19ec293892b0cea) (w 0xa04092814e8fb3 0xa1c3fa867090d7 0xe8428585290cde 0x115c34184450732)) (q (w 0x19d434082c50c92 0x1a0c26785730fb2 0x19ec2a885271256 0x19e21d0c6490d0a) (w 0x1a1c3ff85271282 0x19ec49583a10af6 0x149c32486830d0a 0x1a04162851d0d16)))))) (q (q (q (q (q (w 0x25a40b143a18cea 0x245431483c91352 0x24ac294866f051e 0x19ec181840b0aa2) (w 0x19dc16686490d0a 0xe8418e8317125e 0x1a0c29386790cea 0x24ac34184cf0ae6)) (q (w 0x1a1433d85510a4e 0x25c422344578c92 0x1fd608b85b68fb3 0x19e434184570fb1) (w 0x19ec293892b0742 0xd4e1a986490d0a 0x25ba1d0c11302c9 0x13442b9445789a2))) (q (q (w 0x1f6602883108c93 0x13ba499c3410676 0x10b433d496990e2 0x1924342496f8cee) (w 0x594023814c8c93 0x14941a949718246 0x28c11080c486a7 0x3160b1814d02a2)) (q (w 0x73a0a8c4191275 0x59413a89ab809e 0x440038824935b 0x94412689af801a) (w 0x56a4d8c6810532 0xd9c22349b581a2 0xcd41d08406937f 0xe8625589e305fe)))) (q (q (q (w 0x19d41d0898d080d 0xe8625582ff0cf6 0x18a407480e50311 0xe84495842f11c2) (w 0x278c256830d0666 0x18241cd88390956 0x12dc3428483082e 0x15341a2876709be)) (q (w 0x102c1a986890cf6 0x1a04162868d0d0e 0x1a0c34384810cea 0x263612485e691c3) (w 0x278a1c5c38b0541 0x143c2a6867511c6 0xd9c24186890d16 0x10b44a048e38cf6))) (q (q (w 0x26b24a0c3670cee 0x18a433889a910c6 0x14bc337828f050e 0x115c18189410cf2) (w 0x102c4718685089e 0xd4c344850f0a9a 0x19dc21686830d1a 0x19ec34588e106ce)) (q (w 0x2386120853690c7 0x19d434087ff0589 0x21142f3486390c6 0x214414c89b1046e) (w 0x14ac33c850f0a9a 0x218c346867b0816 0x21461a986890d16 0x19dc4f1832d0d09))))) (q (q (q (q (w 0x26b2431c67b0cea 0x19c40b181650ff6 0x44c08b81190c52 0x218c19484050742) (w 0xe1c291854d1072 0x1a2433d85210cf2 0x1ffc2058609068a 0xb1420b86830906)) (q (w 0x21441a986750d02 0x24aa1d0c8510a3e 0xe8642883a10a42 0x26ba237c44f08dd) (w 0x1fee340824f04a6 0x278c27388638a82 0x19d41b389410d0a 0x1ffc28f86830cf6))) (q (q (w 0x147c24185210cf2 0xb141d2839f0742 0xd4c42886750d02 0xd5e0f083568743) (w 0x100c27f849f0aad 0x13fe08c8404893f 0x144001880d0681 0x15342b940518622)) (q (w 0xf3c06683b490a3 0x26a6092867091c7 0x169a4e2c4cb0ae5 0xe8422249c98a56) (w 0x274e2878998939f 0x2284337852d1331 0xf24345868d0a1e 0xb144e783eb0bce)))) (q (q (q (w 0xd4c34486750d02 0x14b44cf86829333 0xd9c33b88a10cde 0x275c287868c93af) (w 0xfac2f383c90ffe 0xb141eb8679070e 0xd4c34486750d02 0x26664cc868b139e)) (q (w 0x59a4cfc387133d 0x143c4e549d780ea 0x277e4e2868693b7 0x15624ccc9990cf5) (w 0x6dc2d049e5896e 0x11141eb892a93cf 0x19d434082c51332 0x104c44543a18742))) (q (q (w 0x266606481669117 0x12e625d84b90b45 0x273a25dc1ef0539 0x1a0416283a107d2) (w 0x135434143a18cea 0x273e066815a8b47 0x16da4f4c51f1315 0x104c20249eb8226)) (q (w 0x15344e249ed822e 0x27c648a83a093df 0xa044f9c2490531 0xa740da81ee93eb) (w 0x13ba4fbc8170492 0x1e1e28784c10f0e 0x10e24d7c681135d 0xe1c2b984030656))))))))) (q (q (q (q (q (q (q (q (w 0x27ee287855693f3 0x155c3f881d303f9 0x7f629588d283a7 0x143c3f882771361) (w 0x161c2d881d293fb 0x179c4fe868c93ff 0x280634583d513fb 0x100a501c1ed0535)) (q (w 0x74c2d88587070a 0x13441958349068e 0x19fc34684390a1e 0x21444f7868b0ce6) (w 0x26ba0e9c98f1402 0x7b427a432b849a 0xd26292898a868f 0x12aa0e9c1d30d12))) (q (q (w 0xa0c006458788aa 0x3a407082e28b63 0x143c42e42e3871a 0x74e0e9867a871b) (w 0x74e0e989750cf5 0x11542c3831713c5 0x25d610b820e90bb 0x263e13a898b84e6)) (q (w 0x27be0e5812904e5 0x280607080d71049 0xdb44f883c90f0d 0x74c33e83a10d16) (w 0x27c648684468f0f 0x192632487870d11 0x19bc428852d0b45 0xf241f885e71142)))) (q (q (q (w 0x1a24287867b0892 0x74c33e83730d16 0x74e1a4868d0c92 0x277a1a4c5250d05) (w 0x74e346896503a6 0x4422d1c4c50955 0x192614c810f102a 0x1e1e4f883d70889)) (q (w 0x205615c848d12d1 0xa724b2c51f0d05 0x179c12a89df83da 0x28160bd81790b86) (w 0x281e25583230989 0x170a504c34d0879 0xb8c2f3807102fa 0x18a40b187b302ca))) (q (q (w 0x13042554a0b8cf2 0xf8c1ec82c4941b 0xfd41f682c487b3 0xfb612a829c87c7) (w 0xfd61cf831d0ec5 0x83a3b1c4c109dd 0x283e1378273015e 0x19ec2a689e903a5)) (q (w 0x148433c49e98d12 0x141611185049423 0x284e15d82bf0741 0x1d8a1c2c3850715) (w 0x474289438b921a 0x74c28e89e88a27 0x1d8e17f881283a7 0x100a409c07902c9))))) (q (q (q (q (w 0xf243b1c3b30ec6 0x285626082c493d3 0x25cc03c82e302cd 0x5f43148a0b0b86) (w 0xe1c1d942e382e6 0xcec176892e92e7 0xb8e1d682e29417 0x19dc1f385e70876)) (q (w 0xf9e1e4867d03a6 0x19e41c3898913d1 0x74c33b854d07ce 0x19ec1e486890cfa) (w 0x169415782d087cf 0x1140508001060e 0xecc20184050036 0x152c4214001876a))) (q (q (w 0x15342d3401b8d0a 0x8641118270808b 0x1fc2a089af0256 0x20941a387fb03d2) (w 0x124402787a3039a 0xcec19f89770576 0x1a0433a892f0966 0x1a042e0851f136e)) (q (w 0x74c33b80450a42 0x19e41c3854d0a3e 0x6d401e40a18a42 0x231412a8111053a) (w 0x182431485e70186 0x10f4502817502fa 0xd741b182c50b86 0x2841a2804506d6)))) (q (q (q (w 0x147c0e986770cea 0x210c34240458d02 0x147c341854d008a 0x19f434483e70cf6) (w 0x2861c38762808b 0xcfa000c3870001 0x86618684b3009e 0x2832157c54313f5)) (q (w 0x153405042d18612 0x62a68000860f 0x19ea1f3c50f0fe1 0xb8c4fe45a58a9a) (w 0x114345867d0876 0xb8e0e986770d12 0x234a3b1c5a51391 0xe041e382d30666))) (q (q (w 0xc3433d8a010806 0x27fc25a83130956 0x19cc33f86810aae 0x1a2c28784db093a) (w 0x90c0e986770d1a 0xf4c1e4852b0d02 0x1d8c1ea85e707a2 0x1a24022868b05c6)) (q (w 0x6c34485a50cfa 0x6e344852b0d06 0x143c21c84dd0aad 0xd14050867a85c7) (w 0x1a240e986770872 0x11400d88330cf2 0x6e34485a50cfa 0x19ea022c31711a1)))))) (q (q (q (q (q (w 0xc3419f431393b2 0xf4e184876c87a3 0xcea201c31909dd 0xd7445244dd8612) (w 0x1a142a288428b4b 0x1db615c89228ec7 0x1e8e33d82ff127d 0xb643e887d90681)) (q (w 0xae415f83f68fb3 0x229602a81649087 0x34425f49238686 0x82e10b820a927f) (w 0x25124c4c40312d1 0x82413a49b7891e 0x141c3d184aa9393 0x1d8c09b80b90702))) (q (q (w 0x2e6292868d0d06 0x6c293851d1379 0xa0c4d847a38cfa 0x5f40bd85e70c12) (w 0x26bc31480790b86 0x26c61b189bb1372 0x20944e887810c51 0xbbc16b830d09ea)) (q (w 0x1e8c4d88341067e 0x74c33b80b906c6 0x6c292868d0626 0x1a0c34687630cfa) (w 0x12aa00dc01b0a4a 0x14943b340b9896a 0xc4e34685470ae6 0x14d23b1c08b0079)))) (q (q (q (w 0x26cc34645358a1e 0x6a200dc01b0cfa 0xc7c16247a38362 0x26e6291866e9363) (w 0xed24dec2d70681 0xcac2f349d1870e 0x58609081608657 0x276633c89cf0c51)) (q (w 0x6c50987dd0141 0x19d434081d30cee 0xc4c34449e98a8e 0x19e433d834713d2) (w 0xe8446a840b05f2 0x11240a884470792 0x74c33b8a130fba 0x6c34686750d02))) (q (q (w 0x27ee3ee844693d3 0x74c33b801b1426 0x58a4fec6750d02 0x143c45049ff81c6) (w 0x2816141814a9403 0x58c05189bb135e 0x1a2418980610242 0x4844ff866f1402)) (q (w 0x27a44ec83138a32 0x1a2c1e4868d0cf6 0x236446a894f0bce 0xd040328933061a) (w 0xe8422482ed0676 0x284c3ee89fd0832 0x1a040e986770036 0xc4c31445198cea))))) (q (q (q (q (w 0xcec186851902e2 0x1a2c2f389330682 0xf2446c894f05da 0x19dc50987dd0892) (w 0x1a3433a868103a6 0x10641d089e90b86 0xc4e00d89fd0cf6 0xb6434588d313a5)) (q (w 0x6c50987dd07be 0x19d434081d30cee 0x28433c45198792 0xae433383230a32) (w 0x112422383c90842 0x19dc00d8a130fba 0x150c33a868103a6 0x1824346867b0826))) (q (q (w 0x104c2ad45198626 0x108422349d38cf6 0x74c33b8a130fba 0xae418986750d02) (w 0x6c28c868906a6 0x74e17689328037 0x19f4189c5790d19 0x276613f86708a33)) (q (w 0xf241ef899f0cf1 0x1a244b285750d16 0x15d434583ef06a6 0x146433b867b0892) (w 0x28424b2c01b0d1a 0x120c4f186851282 0x19ec273848b0d06 0xd4c2ba868b0cea)))) (q (q (q (w 0x14644b2837306da 0x6c34685770d0e 0x11141d2886286db 0x259448683e906da) (w 0x15dc2ba86870d16 0x146434086750d1a 0xc8c277436d8036 0x3241154519858a)) (q (w 0xc4e189801a8d0b 0xc8c431c2051415 0x23641ef8447062e 0x15d434586810cea) (w 0x6c2bb868706ce 0x1124189867d06da 0xdb42bb868706ce 0xc4c33e801b0d1a))) (q (q (w 0xc4e1ad88d88037 0xdb633882871371 0x10544f0494184fe 0x170c1b682810c12) (w 0x5ec304496583ce 0xa744b289ae9373 0x25041e4868d0aca 0x1fec33e82990036)) (q (w 0x19bc06d81669283 0x182420a87f092cb 0x14b43b986828fe3 0xa0433882870cde) (w 0x159428787f10aca 0x170a3f8c2770036 0x9fc4d781e70f1e 0x19bc24082870ce2))))))) (q (q (q (q (q (q (w 0x1a2429285290d06 0x6c2b785650fe2 0xa641e4829d03c2 0x1e3e343868b0cfa) (w 0x19bc3f8c245135d 0x27860d9801b051e 0x20f24f1c10502a5 0x22d433849e98aca)) (q (w 0x91410a866f050e 0x6cc4f08629135e 0x14ea4f0c01b0536 0x8dc1e4801b0aca) (w 0x10ec0bc832a93fb 0x6cc4f08609082a 0xf2400d85650536 0xa1c123866e8657))) (q (q (w 0x86c1408671135e 0x28362b283e693c3 0xd22508c07902cd 0x283434489fd0902) (w 0x9dc4f08609082a 0x1a2c3c7801b0656 0x19f434686871282 0xd264b285e68657)) (q (w 0xa3c0b9898d0cdd 0x26bc14389d88f1f 0x150429181b70cde 0xd224a0c299053a) (w 0x1824143807902f2 0x9fc14186711032 0x19dc2e181e7135e 0x10ec21c834d06b2)))) (q (q (q (w 0x6c14c829d0aca 0x170c1ac843c8693 0x26bc30481e702de 0x18a440c827f0502) (w 0xa644d9829d0aca 0xa044dc49658036 0x170c1ac836d087a 0x250411189af03ce)) (q (w 0x6c14c829d0aca 0x6d404584ba86db 0x3744a0c10f02ce 0x1a2c41983d50bce) (w 0x26cc1a4896506da 0x10ea1a4c687053a 0xcac1a4436d8aca 0x10ea1a4c68d0cfa))) (q (q (w 0x1e3e00d85650f1e 0x5e414389a90c11 0x93412285e70cde 0x170c03c8165135e) (w 0x10e41a683590cee 0x6cc3c786290876 0x1e3e00d85650536 0x5e42f38251135d)) (q (w 0x86c4f086090876 0x26cc00d85650f1e 0xe74063478f8d0e 0xa400e83c70212) (w 0x59c092812d104a 0x18a406e87b30fee 0x19bc143828f0ce2 0xf2c2f3824d0492))))) (q (q (q (q (w 0x1fec345883307aa 0x1a341a4801b0f1e 0x1a62195c32b0cfa 0x4843f343498a8e) (w 0x1ece0df81da8f1f 0x198a419c4cd0cdd 0x1154259496587aa 0x2636207869888ab)) (q (w 0x121624284870971 0x1e3a243c4c71199 0x72c13a44b98246 0x17a41e686968f1f) (w 0x2232466c0d301ca 0x105c162488d8a8a 0x343f349a98832 0x19ba4d9c69f0022))) (q (q (w 0x134c33749b989b2 0x20cc35249d98d46 0x1e8e01387a29067 0x131c23e86a509ea) (w 0x278634986a308b6 0x27f635084d70cdd 0x13bc3d184a308fa 0x20cc34a833b09ea)) (q (w 0x26e434a877b1266 0xaec17c82ed05e6 0x1dee34f86930572 0x133c350852513c1) (w 0x134434a83410d46 0x210c49949e18d46 0x1a844f0848b0a56 0x1a5426386a5099e)))) (q (q (q (w 0x203a421c6a309a2 0x1a543bd869f0ffe 0x210e42186a309a2 0x26ca4f0c4111295) (w 0x14f427749b3800e 0x27e40508694942f 0xf6434d8697081e 0x1aac50b84c111b2)) (q (w 0x15841e4869f0d26 0x210c2b685670ade 0x15844c240a18d4e 0x1a6a1ecc50f0ace) (w 0x1aac1cf83d9088e 0x1a4c25a84c1058a 0x1a9c421877b0d3e 0x15841e4853487b3))) (q (q (w 0xf64277847f0d4e 0x1a6435580a10d52 0xf6629289fc8143 0x1a5a050c8330142) (w 0x1aac295840f0002 0x12742b6864b0d22 0x135c35085250d4e 0xd9c34d83c90cde)) (q (w 0x26e434a80a10d32 0xe3a000c9d91066 0xf244b940a18732 0x1a5c2b68001058e) (w 0x41df86a70d32 0x147c350400187b2 0xfa41c588d887b3 0x14d60928164893b)))))) (q (q (q (q (q (w 0x1aaa3bdc20304dd 0x4ac3f348438826 0xc641874973825a 0xff24c2c4b3095a) (w 0x26ca1fcc3f90576 0xda422343fd8d3e 0x26e6128829c9367 0x93414c49d983ce)) (q (w 0x236a50cc28313f3 0x236e19f8341062e 0x286e28f852b0fd5 0x251a50ec2830531) (w 0x25604a8099036a 0x12624a3c28307f9 0x11e4177892f0a42 0x6f417e8956943f))) (q (q (w 0xf1407842fd813a 0x9fc1fe4957805a 0x9cc057826e9443 0x2896030814c9447) (w 0x562513c303080d 0x111a514c117085e 0x25ae16684d512d6 0x16d40c1854908c5)) (q (w 0x1812231c2130b2e 0x6740ee459782f6 0x28ae0f284868b6b 0x28b605580250315) (w 0x62a517c0e90f99 0x143c230418b8156 0x248e03d89229463 0x1792519c1cd0965)))) (q (q (q (w 0x1c7251ac5f101ca 0xc741bf4a379092 0x28ee0e3825c9473 0x28f607380e30f6d) (w 0x28fe001800b01e1 0x1c92520c1f90761 0xb5c4594a438346 0x22ce20b87dc85af)) (q (w 0x291e2228a458892 0x292606980d90f85 0x42c06187dd0891 0x292e52486d1075e) (w 0x253c3ee8419088d 0x1b441d78a4b07d6 0xb405488fe9497 0x24640b381650682))) (q (q (w 0x33c4494a4d8f7e 0x293e03e883e9127 0x26cc22487ff11b5 0xebc528c07906d2) (w 0x28cc18484c494a7 0x1c7a52ac1cd095a 0x295422685c1113e 0x7e445c81c70e32)) (q (w 0x90448e48b98e42 0x1474292871f1252 0x7a449888b90e3a 0x19403e87d30022) (w 0x24643f087710f7e 0x22e649281e10856 0x16e438e85251251 0x2954120844d1482))))) (q (q (q (q (w 0xd0c18983110e3e 0xd6c4ab84451262 0x2934054814306ce 0x1c8445c816702ca) (w 0xa0450e892d124a 0x1f843df83af1496 0xa6414e86d11232 0x1e420a1c42b0fbe)) (q (w 0xa14083810b032a 0x58c47f87fd014a 0x1b445298a49118a 0xa643df87e11232) (w 0xc8c43189169173 0x111c3ff8421062e 0x6540f783670892 0x246452983af050a))) (q (q (w 0x23fa431c7bf0fc2 0x24763f080070022 0x1c72431c6d110c5 0x23244948525107a) (w 0x10ac2b182411483 0x111c18b8a0a9493 0x1c7c28f831311b2 0x1b441d783c91492)) (q (w 0x292e21587e11232 0x150438f83cf1491 0x112422287dd074a 0x6dc0f489311496) (w 0x218c13f891d0e42 0xa740a188b9125a 0x1b441d787df0532 0x50e21587e11232)))) (q (q (q (w 0x38c05785b50469 0x19403e87d313fe 0x1dc43df856d0ae2 0x38c47f45b59232) (w 0x16d23b8c7bf01ce 0x50c3b881671106 0x24720a1c42b0f7e 0x16d60a18247048a)) (q (w 0x1f4e38e850f0e41 0xd141b38a2b1261 0xebc2b1844710c7 0x24643688a530b9e) (w 0x1c72441c7bf0fc2 0x23244948525071a 0x287a45cc5690ac6 0x6ec162880f062e))) (q (q (w 0x22e4498895105f2 0x14fc1fa839f0e3e 0x1b4411b83af0792 0x220c20587e11232) (w 0x1122441c7190e42 0x1c64390888310c6 0x294c2e783af0ac6 0x1efc3f089190da2)) (q (w 0x14dc24284e290c7 0x1c741d8850f03ea 0x158c48f89290a4a 0x1b3c32c87130ada) (w 0x22bc0b343b18856 0x281c49483350346 0xec438f85c10a3e 0x1f74498839503ca)))))))) (q (q (q (q (q (q (q (w 0xebc2b8834506ce 0x24643688a530b9e 0x10ac39087bf0fc2 0x10ac2b18a409107) (w 0x20f62b1883c915f 0x1c7429288871251 0x10ac2b68571107a 0x20bc50a483d8792)) (q (w 0x24c441e81e109e6 0x236c38f8065115e 0x11243ff83c90a7e 0x1b4411b83af1106) (w 0x10ac39087e11232 0xe540f283b0907b 0xd9c3ee871f1262 0x1114223853f068a))) (q (q (w 0x8dc1d78721107a 0x1b4452985cf0fbe 0x10ac3df87e11232 0x50c21585b510c6) (w 0x111418984468287 0x12f40c743b1875e 0x2dc05a84e30b02 0x3ec07c83550062)) (q (w 0xc62b68563006a 0xcfc1a183611019 0xc1868035875e 0xc2c406833c831f) (w 0x1f841d788d907de 0x24643df807b0006 0xcf6177880c8617 0x63a1aac2170421)))) (q (q (q (w 0xd1424387190a3e 0xf3c38f87210892 0x10ac1d785630792 0x24643df814300f6) (w 0x1b3c32c87130062 0x50c03d89990086 0x5dc3df842b1232 0xc2c224403183ca)) (q (w 0x20344914043875e 0xebc28f804306c2 0x10e48c87bf0006 0x59402a852d0069) (w 0x10c38f82410d32 0xc21586d10062 0x24643df814300f6 0xe7c176877c8063))) (q (q (w 0xd042248447067e 0xca01ac3af06ce 0x10ac125871f079e 0x6bc0b38a3f0976) (w 0x24c404381770062 0x3dc3f086d1006a 0x24640a1807b1332 0x23e2018c7bf0856)) (q (w 0xc42e78369012a 0x3dc0b280550092 0x50c03d842b075e 0x28da018c9190f7e) (w 0x189c38c818f0a4a 0x1ff43ef892504fa 0x59c0b280db0226 0x1c8400185690ae2))))) (q (q (q (q (w 0x17cc48c87bf00f6 0xc60a1842b0062 0x1854019c12302c9 0x1efc0a1807b0062) (w 0xc6495842b1232 0xd602c805b1101 0x12ca021c49109dd 0x265202cc4ad0632)) (q (w 0x1bc2df405b8aee 0x1a42e5409580da 0x18aa04ac0950c62 0x56a0a1c291051a) (w 0x290c34d418f80de 0x12f609281628617 0x166226fc57709bd 0x15a639c800d000e))) (q (q (w 0x16d600680070f85 0x101a313c28d13b9 0x26ba203c5710ad6 0x1a3a32cca21051a) (w 0x265a367c28f0516 0x246c35041438286 0x26bc146864c8e27 0x1936128824d0492)) (q (w 0x140a3bec12d04e5 0xe6c1c84503870e 0x1c006851a8fbf 0x233c31d483d8c72) (w 0x18e4008883c90c7 0x13d418f8870907b 0x104c506488189e2 0x22be10d826e9107)))) (q (q (q (w 0x22ba45cc39b071d 0xd6437a48af842a 0x104431248cf869e 0x4ac3e648db881e) (w 0x179a47cc6b7025a 0x278248dc60902f2 0x19ec304891d8ad6 0x15c42b58404923f)) (q (w 0x24a648684f4924b 0x1c4a3c4c3d50f11 0x19ba389c56f0aca 0xa1c29789978512) (w 0x277609088ba9333 0x1064223832102a5 0x2664313868e93c3 0x4ac45d46278a5e))) (q (q (w 0x93c12980069177 0x9d4293820e9333 0x103c4a54a1590f2 0xff414687fa943f) (w 0x28ae129824f0496 0x28de33d828d0d31 0x2096412828d0fcd 0x290633e828d0d35)) (q (w 0x1c824bcc41512f1 0x236e46d8615082a 0x176a45fc8bf0ded 0x1c72521c5df0a1e) (w 0xf544f44a498a1e 0x29361e485389497 0x9ca52ac52f1049 0x295e0968165009e)))))) (q (q (q (q (q (w 0x21de14d81b310ed 0x189c290864d115e 0xa3448e860a94b3 0x1f7c2228a41123e) (w 0x149c08983810776 0x22221ddc52f146e 0x8dc35486ab13d2 0x1a2c5188688923b)) (q (w 0x247414685e70d1a 0x12641c5491d8c9a 0x29041eb83dd11aa 0xeec1e383c9123a) (w 0x14bc293852b0332 0x6cc1d6864d10ee 0x6cc0f781cf0536 0x22ec2908a590536))) (q (q (w 0xa403a80090006 0x3a40b1812502ce 0xf741a943bb8c4e 0x220c44448778656) (w 0x247630586a90d56 0x1a3434588830d11 0x247414689e98c12 0x9dc2978527146e)) (q (w 0x3a40b181250776 0xeee3138521075a 0x108248ec20f04e9 0x285252cc445122a) (w 0x58c0758165009e 0x22ec1dd8a55025a 0x220c35343bb8c4e 0xa3430586a90d56)))) (q (q (q (w 0x1594500462793d2 0x246c21d4883879e 0xaec52c8a411237 0x104c2b88565026e) (w 0x220c34483cf0c12 0x179c346868b0cde 0x284c5204883946e 0x220c1c0838f123e)) (q (w 0x1a9a441c5650cf2 0x142c48fc689051a 0x1a1a500c381070e 0x19e250ac6a5051a) (w 0xfe252dc697051a 0x1084150888312d6 0x19dc15c82bb05ca 0x161c1a181370d06))) (q (q (w 0xe2425284a90d12 0xe0450083870706 0x19fc51b8a5b0ae2 0x104c34648838c8e) (w 0x1824441892512d7 0x260c34a4883946e 0x1a9c2c383430d42 0x28041c384a50952)) (q (w 0x1aa41e78843124a 0x220c14685e90c16 0x32452d8571039e 0x57c0928113147e) (w 0x3c40168017146e 0xe1c49248838152 0x21e4441826e9307 0x193410a821f049e))))) (q (q (q (q (w 0x104c492421f8776 0x1a3408981250c12 0x59451682709107 0xa6c0d989ae9403) (w 0x1b41984a2d843e 0x15c42b782cd06a2 0xa6c0d983fc94bb 0x87e10f8a2d051a)) (q (w 0xcc21b6c57106d9 0xd2e2b8856f0696 0xc14180859b0765 0x210c1e7834b080e) (w 0x15c416689990d52 0x192c34f864d0bd2 0x10121a5c0170d3a 0x149435383871086))) (q (q (w 0x15c42b5834b0d42 0x25cc08983bb14b6 0x50c34c81250c16 0x19403a86950b8a) (w 0x25cc10f8167114e 0xd409d434b8286 0x1a440bb89250712 0xece00b869d0c96)) (q (w 0x24c04d832100c5 0x14441d985c500ea 0x104c35483cf0a72 0x1aac4cc81af0372) (w 0xd2c13b82931442 0x25cc092860b0d32 0x8dc2b28113025a 0x17a40a183bb14b6)))) (q (q (q (w 0x1a921a5c69f0c9a 0x129435089450f3e 0x27244d6850b0a4a 0x159431385390a1a) (w 0x1a4c0c58277046e 0x28840dd8281147e 0x59401280f1015a 0x87c51586a9079e)) (q (w 0x19342f4834b02c6 0x28dc0a183bb14b6 0x15941e6891a8697 0x296c32685e70ae2) (w 0xd2c14681250776 0x108449043b38286 0x4941a985118572 0xd2c14685651426))) (q (q (w 0x260c34446278286 0x44c1dd8a5b0c4e 0x29041a58a37051a 0x18244b581430766) (w 0xa340a18125146e 0x248419543b38696 0xae415d89450842 0x26b42858137094a)) (q (w 0x27a429c89c90a1a 0x26bc05683cf0376 0x9fc078818b0d16 0x9413b87fb0502) (w 0x58c0b28a3f043e 0x296c11b85710aca 0x179c33a81430776 0xecc326834b051a))))))) (q (q (q (q (q (w 0x87e1a5828d0cf6 0x13921a5ca571401 0xece240856f0aca 0x282c34d82bb14b1) (w 0xecc1a28359125e 0x149428e86a10d52 0x12ac18f876c8767 0x1aa21ddc4830b46)) (q (w 0x1a9c1dd851f07ce 0x7a420986a50766 0x1594510860b0b8a 0xece35d81e104ee) (w 0x111c505847b140d 0x284c3ee8a590676 0x1a044d781e90656 0x159403c83b3051a))) (q (q (w 0x22ec0098a370ae2 0x87c14e827f0286 0xeee13f86588767 0x22d40f383b30101) (w 0x2094009818b0286 0xd2c4d6829d0776 0x2094009818b043e 0xece0a181630286)) (q (w 0xdb2286c1650285 0x5dc51b8413119a 0xdb60a180d30bd2 0x112418b839f0841) (w 0xdb42e2462791e2 0x2904195828d0c16 0x79c04083350c4e 0xecc2b886bb03d2)))) (q (q (q (w 0xa0441281430a1a 0xa6410f829d0776 0xdb60a18163043e 0x5921d9c1630285) (w 0xece0a183b3004a 0x1a8452e84f91111 0x1a5413a820f0a4a 0x2854005866f0b8a)) (q (w 0x79c0b2807b009e 0xa7413f83bb03d2 0x50c1d9836d043e 0x21dc1f880f08a1b) (w 0x296413a820f06a6 0x1434146832b1426 0xa740f48165009e 0x87c0a185710aca))) (q (q (w 0xa041d9836d0016 0x87c14c83bb04fe 0x22221b6c14302c6 0x1a7432583850b36) (w 0x101434a8301060a 0xece20385710ad6 0xb2c52d852b0d41 0xd441d983310592)) (q (w 0x182c2e286950826 0x19450a85710ade 0x1392165c14302ce 0x15bc2b2833105ce) (w 0x296a1d9c3510ae2 0xe142cd868910ee 0xc14323867f0ae2 0x101c1d984050602))))) (q (q (q (w 0x19dc2098a1314b2 0xa34304832b0b86 0x59c45380650596 0x50c2b8856b0aca) (w 0x1aec0f08017146e 0x101a165ca15053a 0x104c1c483830542 0x19fc32386091106)) (q (w 0x5c51b81250226 0xdb4096812b104a 0x166c20243838286 0x104c20383050602) (w 0xa34325869d0c16 0x5c2b8856b0706 0xb2c0748a5b0d76 0xa740f481e7146e))) (q (q (w 0x87c08981250776 0xdb4096812b104a 0x1b42e243018286 0x170c14685c4860b) (w 0x1a5414686768707 0xe2603683b2870b 0x220c1a983870d11 0xb941c483538656)) (q (w 0x28540f085710602 0x28dc16580e914b6 0x2094089812503d2 0x50c1b6812d0256) (w 0x87c14e81e70706 0x2e58776 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119309226336310),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(13,6308741166),(24,14362075223),(25,87421711663243),(26,16616688715103144019930474951534026758),(33,1121528814205796553),(34,8412710712439840768194),(40,579425459516329135913662243016),(44,129207784546474),(45,4612194985664729038907),(74,927828394320977935),(80,119311374639250),(92,129207784521837),(98,66498742214450520209424524),(155,1094503916161794094),(161,12215107647),(163,121508719665298),(168,123708816728209),(176,716158662482223246),(192,2170465435547780508135207559380998),(193,11289920815357093109778),(194,194621209395299),(195,873790146729820294),(196,873792345753075846),(197,873796744135131270),(198,124804368777350),(199,28412671625756449282711574),(200,873791246241448070),(201,873797843311214726),(205,13087703208),(212,100066833784966),(213,126456052383911),(214,126455112851590),(225,252231819058208790),(228,1049409090042626104),(230,12483649674),(231,15704875146),(232,128655344099466),(233,8634053621978312048841),(251,16616688732438838669006218255830958086),(254,74962293209725407650775240),(255,102816619602090),(258,1121528814205984976),(261,851282596369686674),(262,1089973376620331187),(263,1089971177462849682),(264,1089973376486105234),(268,1058470171206344843),(271,102816753827903),(289,15302680791),(336,2028466290842674116885172300431366),(343,4722929499351238410332),(344,14794739153262386675778),(357,4868233921822738773924246018580506),(360,1085496717980852429),(363,1085481323139809415),(367,1035945575865450695),(368,1035941177416278150),(369,174245343525708220499559552772610842132568),(370,851283146124681279),(382,8597119583838369095820),(386,6715263404610951700495),(387,515045622497057777319638925399),(389,8486511180284925698087),(391,113263389532298),(392,128656552321162),(393,75264044999737504878420162),(405,131956428488750),(406,32342566127358913182040143),(414,1049465171377447046),(419,132506722107537),(420,100063947743286),(421,7158183480144260448407),(425,39880896818505841734174956829186449454),(426,1089975026156200082),(427,466993),(434,8412670175645416308881),(438,102816552271935),(450,113261912113215),(453,596758131887771846590951170242),(454,316950433490470860305430569052),(455,117661972979858),(456,133055135768722),(457,133055269986450),(464,1013422079767216174),(468,4612235519711716819006),(471,1835103),(472,9187505490382569357407),(477,851283146125410367),(488,1058460275534053515),(489,1058459725644046478),(492,136901412306998),(493,8412692696941886718105),(497,9187505488733100589209),(499,4722929499351238279228),(502,16711549081),(506,1026942225639678146),(508,1117015867454570648),(510,100067639099446),(513,1085495067505434827),(526,15034196124),(527,38689795628729638756548625),(532,977380085656101010),(552,194620672491619),(553,12416393270),(554,1094503917571096746),(555,4722848419712927916094),(556,36876480672772091640733722),(557,133056612294850),(558,15705358563),(560,544999333096251417),(561,122106046207103513397714962),(565,136355885326525),(567,34760676079559146520371279),(577,16242229475),(578,20771641885508748347590385332159676450),(579,4722929494952654798896),(580,13282196226605859799080),(586,1117024664621465768),(587,1080992019110232232),(588,1117020816129196200),(589,1117024664621220008),(590,616566986015765833424005963970),(591,21270183535851543102898591488895836242),(604,6715331001493094449206),(605,131953744740496),(606,102815008792726),(607,409860003831472150),(609,130307833233629),(610,16108069068),(622,1058460275534569670),(623,4612194985665668907088),(624,38690090848701209583083568),(639,36875705900513246224801821),(641,4501528034769931788338),(642,134706416484541),(648,123709286850716),(649,4612122917623988445215),(651,136355885498548),(652,596757225045801650684908077250),(653,711649014735487006),(666,102815008792718),(692,1089970077145645170),(704,14351864145614343323654),(705,8486466158039661658246),(706,14942159955973048975366),(707,1094504467595583690),(708,15089887040847405711394),(711,3318037),(712,1035908187906162790),(713,87421510426771),(714,3186995),(715,5829873742162616893457),(716,1089951383434608754),(718,1080944184179867760),(719,702641815480746012),(720,15637807273),(721,1080993118353457354),(722,8892357580805304344770),(723,8855473053671812218942),(724,1116972981198831736),(728,1026924630164873355),(729,1053922586415644778),(730,1026919682362458202),(731,391843406298734618),(732,36574175471427834958241839),(736,16711975139),(754,684627416971264024),(771,15302680759),(804,995414277253963912),(806,12416393279),(807,102266662355002),(808,414381198463688735),(809,927821796849270862),(811,56524071171448703609356424),(813,129207784038539),(814,4243030392569445408806),(815,64080595611984007657504902),(817,563003285842886688),(818,396364600662482975),(819,1013426478284120262),(820,4243165518152532975642),(821,15101239507),(822,12080971900),(834,680077632351952946),(861,12214829119),(871,102266795712543),(905,569507428660688408661344043056),(944,126457662546031),(945,7379494858986439647366),(946,113813011112078),(947,16108011631),(948,4058747620858488348719),(949,9150621011629736509529),(950,71032878368518053767520450),(951,8264979067335235330075),(952,963870935705796703),(953,4722911482203815600216),(954,1035930175721955355),(955,4722861930511809888315),(956,4722915984153504366654),(957,1094478076094881962),(958,846779545692659851),(959,33249260347934903160397866),(960,10671513742),(961,846779546229530771),(962,87421443227783),(963,8892357587952868188354),(964,4464621025928226742289),(965,15704998011),(966,131956831281259),(967,1058448728715903115),(968,977373487780929670),(969,28413114347620815381717006),(970,16710811702),(971,33249407921889691860066318),(972,38690090776634818042658848),(973,7637848342013284106256),(974,8965991420966902775942),(976,4612231016111619637304),(977,100067437764751),(978,136353267253343),(979,103914385932346),(980,28412044404924499362005017),(981,123709018415257),(982,132506252411087),(983,118208171548814),(984,118208171557017),(985,6309281903255759478798),(986,716157013415608374),(987,963850593868234838),(988,8302003194510626160776),(989,16174743721),(990,132506252411081),(991,14362591327),(992,12483256378),(993,80273610948698),(994,707150362641645626),(995,11476918411),(996,14362312799),(997,80273610948732),(998,1008886590141939808),(999,837749804301860922),(1000,1040449725382910154),(1001,133049028091994),(1002,67705712620638843091812430),(1003,102816283861146),(1004,8634116676221453066444),(1005,8053899350),(1006,8412728724089973891266),(1007,133055739748498),(1008,15369683039),(1009,129207784136843),(1010,554644290429744830295080435771),(1011,819735405792378934),(1012,824246153252077704),(1013,9150593984536427307062),(1014,113810125045899),(1015,113812004135051),(1016,101717107867694),(1017,117659825143894),(1018,3357699264821437128733),(1019,102815008759955),(1020,8929278060856559296542),(1022,842260551895662682),(1023,15101239504),(1024,1094504467595583658),(1025,4722803382616874156064),(1026,86870076629022),(1027,136354475286653),(1028,123157383282784),(1029,7674777888648294695046),(1030,1035945575462789254),(1031,68917073707744516361486534),(1032,131956831969391),(1033,113810125045905),(1034,1085496168560591049),(1035,1013410532143865992),(1036,12483543103),(1037,954867036932235413),(1038,1035941174596984862),(1039,1035891143059628115),(1040,4722929496052367867966),(1041,136350046027871),(1042,819735405792378943),(1043,121508115734677),(1044,4058499894839288782862),(1045,74962293209726508034556072),(1046,131957099716711),(1047,132505715417264),(1048,16108044399),(1049,131953610055734),(1050,128657893744736),(1051,123155772080221),(1052,16108069073),(1053,3210012722792375828505),(1054,98967322083358),(1055,1040445877024571527),(1056,4746613722466715639444347703123994),(1058,4722911482202070384665),(1059,1116979576859156510),(1060,36876480528639309231087642),(1061,522480785271021618),(1062,4280162597888548659250),(1063,1085496165473321129),(1064,4722884457306241327166),(1065,38690090848701209583083600),(1066,37783396483988588099002448),(1067,837755303000883335),(1068,1035927975893524519),(1069,4169401061505165950993),(1070,73450951463264434129584322),(1071,4501528034770401321015),(1072,4280162592940209168439),(1073,569500175364061186509813252126),(1074,4243030392569378160662),(1075,102815008735379),(1076,103916332589212),(1077,990894733030301844),(1078,563010433071145022),(1079,113812742193233),(1080,15906717900),(1081,14429339750),(1082,7651246166),(1084,102816753819802),(1085,33249407921889691792883726),(1086,932351786970505366),(1087,34156212967058508525740046),(1088,132506856521904),(1090,8053997654),(1091,33249260347934903160397838),(1092,7651115062),(1093,38690238436167345779466269),(1094,4722929494952654897212),(1095,936862532081139847),(1096,36876480528639309231087658),(1097,4464503913093844484121),(1098,837770697841705116),(1099,1116994970223206443),(1100,265742617940377622),(1101,252231819058208793),(1102,3800308533151081553942),(1103,4612231017210795778098),(1104,4722911482202137485337),(1105,38690238463189493702164509),(1106,111611101692043),(1107,113810125013127),(1108,544965794837291033),(1109,68916704763853643288092819),(1110,4243030392569445408790),(1111,102816753819818),(1112,761188061149233288),(1113,68917073748277462763585693),(1114,102816283877533),(1115,1085497268072218825),(1116,121510397894802),(1117,118210050646163),(1118,132506722107501),(1119,1089984367642452046),(1120,1085491220020134095),(1121,436897548205604886),(1122,113810125037703),(1123,4722911475605000618009),(1124,4464621029226829250616),(1125,932336942758183047),(1127,1080977166776803345),(1128,8412710712439907877058),(1129,74962293209726508034818248),(1130,8412728726839155589314),(1131,36573806500493921026777110),(1132,9187505493132019597506),(1133,10469777501),(1134,4612235524110098907218),(1135,8412728725739174199490),(1136,4722911482203211227161),(1137,4464535452036943306777),(1138,4722929499351238377528),(1139,33248374904215516744073233),(1140,995412079573180603),(1141,4501528034769327579191),(1142,833200019615399958),(1143,508963938873507888),(1145,38690238422653799192395856),(1146,8301976199302751781008),(1147,3948031106177258872846),(1148,8264857502583775559738),(1149,1085491219147604166),(1150,1013423728699367519),(1151,963850593868234847),(1152,15369617503),(1153,1482928),(1154,16107610256),(1155,515043508500448168123758108806),(1156,927821796849270879),(1157,1116996073896181912),(1158,8892357587952331268290),(1159,87421510361227),(1160,113261912252470),(1161,113259898986520),(1162,15101264077),(1163,1117016417008984216),(1164,14362984543),(1166,73146911988722732079726738),(1167,133053121708095),(1168,15101296841),(1169,113812742332555),(1170,414381199000592410),(1171,963856087936098331),(1172,72846340947976033335263408),(1173,14362075182),(1174,117657945497624),(1175,69521130771167260737863874),(1176,131955757547615),(1177,1053956675907190982),(1178,819734300642762767),(1179,131949650640955),(1180,4538178282903713300502),(1181,123709823754385),(1182,4612235518061576962110),(1183,3357699267022003896351),(1184,72543518999077241895461014),(1185,4722929486155488100384),(1186,132506990739625),(1187,851280396406726710),(1188,1121528813870252208),(1189,4501442453732627988506),(1190,614091105900292577526392914120),(1191,8412728726838417309849),(1192,8892384613399460028624),(1193,3468253615829677219862),(1194,5756068777307792465944),(1195,896316391606640786),(1196,8412589094907325776018),(1197,7674777888648898789520),(1198,114363102093451),(1199,4722915973706533027887),(1200,900821639964467334),(1201,936862535235395729),(1202,4612231007314720849945),(1203,36875705900513246224801823),(1204,1085496168627699916),(1206,15101198429),(1207,13825204270),(1208,990879339733221515),(1210,1089975025887764626),(1211,114363102478471),(1212,316950433453469274216646025241),(1213,1085489020191482032),(1214,12349415569),(1215,126455716831366),(1216,4766935778193287541307972288839874),(1218,1058470171071824010),(1219,38690238350587407785787421),(1220,1085496168627699915),(1221,73146911988722182323912850),(1222,819723858168487990),(1223,8929066404872709161106),(1224,7896026202252887867535),(1225,12550865053),(1226,4722929493302514794555),(1227,100059786469430),(1228,136904499994759),(1229,15704875163),(1230,55919313100224310939861132),(1231,34760417766588171598618703),(1232,7711315536895518933024),(1233,1053945129088532618),(1234,4722929493302515032126),(1235,36875595084923771172569119),(1236,8412728729037172129949),(1237,15704875151),(1239,12080971822),(1240,8744783628215627874498),(1241,123709823770769),(1242,28412966773666026682048526),(1243,132506990731433),(1244,11812544665),(1245,16174940329),(1246,936862535436583047),(1247,132506252443855),(1248,4722911482202070376473),(1249,37783433278372801751171101),(1250,4722915984152900263998),(1251,16174776489),(1253,544999334170386520),(1254,62871669684262096637902986),(1255,28412966773653382231171086),(1256,4243174525351855054870),(1257,38690238463189491219021853),(1258,3468402267055859392541),(1259,87421241925767),(1260,11342651537),(1261,4612231017211802476632),(1262,118208171581587),(1263,16174743697),(1264,1013422628717961364),(1265,66498926812511039862808716),(1266,38690238463189494776291388),(1267,1908905),(1269,698105774689484831),(1270,37783433291899545095233565),(1271,1058449279075721355),(1272,8892357587952868163778),(1273,12617965721),(1274,102816619405465),(1275,8855450565912728641680),(1276,12617949337),(1277,8412728728488221728962),(1278,126456051916854),(1279,100615985512595),(1281,16174776465),(1282,815237854552817804),(1283,1080993118353596618),(1284,38689795628729639025369120),(1285,69521241478653850850771138),(1286,4612231017210392862780),(1287,8929070911221921120426),(1288,113810125013137),(1289,123709353361454),(1290,131953610063935),(1291,1121528814205870288),(1292,12147990681),(1293,1040454671439437878),(1294,12349513885),(1295,4612235510914348630042),(1296,851283146125410358),(1297,103366643761299),(1298,66498447057536491931697290),(1299,36876185524866912287842330),(1300,3357586662186302021646),(1303,67707778714526292569571424),(1304,4612231017210728341529),(1305,1058470170803519626),(1306,48060409819999336426815512),(1307,12214550591),(1308,8855446083207178027152),(1309,36876185380734129878220847),(1310,7896030709700805869654),(1311,963870386017198219),(1313,1089950282781990928),(1314,68917073748281311054282909),(1315,8412728726288862822557),(1316,1089939837421527130),(1317,37783396492990287110930457),(1318,977351496004698168),(1319,1040445877024710791),(1320,8412728721340187795601),(1321,8412647649397720621151),(1322,968354193495605311),(1324,123709555376284),(1325,117659958689855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb451b857106a5 0x284c28843018286 0x15c42b2832b0602 0xc060a1836d024a) (w 0x147429287130d51 0x78449283870d4e 0xa343058413142a 0xb2c0748a5b0602)) (q (w 0x4ac41281e70226 0x4941dd81e9025a 0x28dc10f829d0d76 0x57c437814306da) (w 0xb2c1728385005a 0x4ac41281e70226 0xdb40a18125025a 0xeec10f829d03d2))) (q (q (w 0x43c21481068597 0xa62172c0d90072 0xa6210fc21f0596 0xc0641e82cb84fe) (w 0xa521a9c1b5020d 0xc94030436d8502 0xa621c1c14b029e 0x33c4614385915e)) (q (w 0xae415d84208713 0xeee46d88368767 0xa72203c3b31241 0x15942ac442984a6) (w 0x25e2286c4b70ad6 0x22e2288c5710aca 0xb122cdc50b0a4e 0x13921b7c36f06ea)))) (q (q (q (w 0x151c31a45c3899a 0x243440a46278c8a 0x13fa323c2bb0566 0x15c0e644ff8aaa) (w 0x196625684ab0c97 0x10a233fc38709fd 0xddc162469d83d2 0x1aee2bb88f286ef)) (q (w 0x1912389c40b0ab5 0x1d7a3cfc62d0a92 0x1fee403872f0afa 0x17aa403c64d0215) (w 0x19e240ac6c5079e 0x148c297868b079e 0xa1c144866f0bce 0x126e17a849a904b))) (q (q (w 0x20de1e583cf0be9 0x20dc30083cd0e59 0x1bfc1ea85f0906f 0x21de123829c9087) (w 0x1c32441c4b50ab1 0x1caa41bc8371086 0x26ba421c5ff079a 0xa6414e8221036a)) (q (w 0x19bc06d8807021e 0xa1c144864d0792 0xbdc01e4807904a 0x22e62918642904b) (w 0x201e12c88071031 0x1ef2466c2831079 0x20f2478c2b9129e 0xde404a491b83d2))))) (q (q (q (q (w 0x93c41e492586ce 0x1494320496b84a6 0xae4188876492e7 0x25e624988808623) (w 0xa623d4c16b0f51 0x442d9498384aa 0x93c39a8999001a 0x9544c949ad84a6)) (q (w 0x27a60f483fc9393 0x1f72500c1e707f9 0x97a50ac44707ae 0x442515c27d022a) (w 0x1bc34a4a2d8182 0x29062698572946f 0x1f9a3cbc4d30f2d 0x116a52bc0d301b2))) (q (q (w 0x11942e0445b855a 0x181e23286068b83 0xc2121c4650485 0xe942824031875a) (w 0x141610f86ce874b 0xeba367c0b10fbd 0x11a426147df91fa 0x3ae0758a3c8987)) (q (w 0x11247ec52d1435 0x36c52b40458552 0x121e2bb84869437 0x118a4acc01112b1) (w 0xd8c021446389f6 0xd8e2ba83e68087 0x27421f3c5771119 0x3644eb44fb8856)))) (q (q (q (w 0xcb6216832c911b 0x270a4f6c42f13d9 0x10bc3c949c38a8e 0x267e216899e8f27) (w 0x26d2195c3af0655 0x15fc50449b58866 0x199e15f86669413 0x7f249cc56b1271)) (q (w 0x152c1c641fd8a42 0xb960ca82e4947b 0x15ca483c003120d 0x15fc4e24a578aea) (w 0x238e21988e2938b 0x10f252ec42b0811 0x117c2424a5f8846 0x12162bc88a288bf))) (q (q (w 0x10fa219c433139d 0x15b417148a38afa 0x273e211843a85c7 0x20e04180030109) (w 0x216077800501e5 0x12ac2568057061d 0x3ce0cd895881df 0x1e4a4acc54713d9)) (q (w 0xa3c4da428b8516 0x26d62138a088f27 0xb924f6c57b1479 0x150c52b42e5800a) (w 0x109e21389c49413 0xb8a22bc42d08ad 0x10ac18342e38ac2 0x2fc0908382860f)))))) (q (q (q (q (q (w 0x215a05fc00b0506 0xa1c4cb43838006 0x1bec1a785de850f 0x16f41a786108857) (w 0x265e122829690af 0xd8a4e2c2b910e1 0x11a40774a3d84fa 0x1fc252bc4650582)) (q (w 0x298e14e8a61848e 0x2996233846909e1 0x299e37d82cd0e95 0x9411a852906a9) (w 0x271424c4355800a 0x29a609089fe938b 0x111a535c52d050d 0x12043af4a6d808a))) (q (q (w 0x143c2424a6f8e96 0x18ca538c27d090b 0x36c0b14a738a5e 0xa24531828694eb) (w 0x2004325858694ef 0x192e53082988b0f 0x1a24345850f13a5 0x1a3413b85290a46)) (q (w 0x18242b585650532 0x29840f489af143a 0x2006144828714ee 0xc1a16bc07d05ad) (w 0x267c33b87dd12da 0x1a0440385651426 0x14a4344867b0cea 0x1a0c143852f0cf2)))) (q (q (q (w 0x2004195828914d6 0x102c1b142878512 0x17441a886ec8513 0x19de1c38a5c8657) (w 0x1312340c8cd0531 0x1d6a400c4ad00b2 0x8d2403c7470902 0x442d4496d815e)) (q (w 0x267e39e8007001a 0x274e001830d0b05 0x1cac38884fb0dfd 0x230e16388c294bb) (w 0x29ae385850f0e1d 0x29de277832712d1 0x18a53cc3bf0675 0xa444d74a7b864e))) (q (q (w 0x6b411a4a7d9236 0xa6253fc0050152 0x2a0e13f8a81848a 0x29f240cc1431032) (w 0xd8a53ec81903d2 0xa4441e4a858826 0x50c14e824714c2 0x1d0240cca7d1032)) (q (w 0x298639e87390a1e 0x16a43e5850f0ad1 0x2984003800d0022 0x34008818c94fb) (w 0x1d42543c465000e 0x143c3aa4a8987ce 0x27b43a14a8b8eb2 0x188c209871e951b))))) (q (q (q (q (w 0x2a464238640951f 0x282e50582a70675 0xab415482b50b45 0x2d405b80349527) (w 0x20f201ac13b0272 0xa6414e827f03ce 0x8d205ac17b0b7e 0x2a4205bc1ef034e)) (q (w 0x18f209cc5290a46 0x49c136413b8a1a 0x20dc21d41a78502 0x15ac3fc84a09523) (w 0x191431e84b70ade 0x91c122883c8943 0xa1c10f862c8ff3 0x29ca3fcc7f9152b))) (q (q (w 0x13ea539c5e3079e 0x200409d4a97879e 0x191409c88190c7e 0x4e613b8a950c0e) (w 0x9dc40c850d0c7d 0x14b431d413b8a1e 0x2a663fc82988a1b 0x271444041398272)) (q (w 0x2a6e2948a94938b 0x9fc41e81b10539 0x1fe4143862d1532 0x29ce53989ca9533) (w 0x18ec40c863f01aa 0x148c42386430a5a 0x37c53940d5952a 0x18fc42380d50a36)))) (q (q (q (w 0x8d454d86411032 0x148c321852d0c76 0x35654a87f91532 0x18b406a82650531) (w 0x35609c87f9050e 0x37e0278057067d 0x1914294813b0c81 0x18f40298a9504e2)) (q (w 0xa1c31680d50396 0x128431d40538272 0x206431f81bf0a5a 0x2a5410380d50396) (w 0x14c143862d0272 0x272a029ca951172 0x276c31f40d5879e 0x4ee1b186428273))) (q (q (w 0x81e31f84cd0c51 0x5e405a82510bc5 0x9fc41e82810c0a 0x996264863a816b) (w 0x128631d84d70c51 0x268427a47f9891e 0x2d410381e90ff2 0x15e41d7827f107a)) (q (w 0x18143228637082a 0xf2c21d40b58502 0x14c4d28634840f 0x2d43228579075e) (w 0x208432040b58c6e 0x20662a189728ff3 0xa7422281b50c91 0xa1c10f85ea9173))))))) (q (q (q (q (q (q (w 0x17ec3d984b09343 0x22ec0f285eb11ee 0x1e42fe85e50b76 0xcfc469806500f6) (w 0x15b42b885f712ee 0x10bc2f185e70fa2 0xf7446a80450646 0x17dc2f98913125a)) (q (w 0x23de29984410bda 0xd8a539c52b1259 0x14844964a9584ee 0x2a6e22483ae9533) (w 0x2a641d7860111ee 0x23bc0f285e691ef 0x24b429086010902 0xd9c1b485fd0b76))) (q (q (w 0x29cc2fc88f7068a 0x28d2477c913075e 0x179247bc3ad01d2 0x179a496c0e301ce) (w 0x442f24a35899a 0x17dc00385f7001a 0x3400385b294e7 0x62254cc7350022)) (q (w 0x194a54ec011000e 0x1bbc008800d000e 0x1bc40d18694953f 0x2a8e14382609543) (w 0x2a9626b84d30e85 0x19c600d82870ce1 0x1e5a553c1150c29 0xa1c51d4aa9850e)))) (q (q (q (w 0xa1c146868e9477 0x21262a788489557 0x1972553c11d154d 0x13ea556c28d0346) (w 0x2ac60678aaf879a 0x1afa559c06d0ded 0x17c255ac54f0a96 0x1a8a55bc0d10196)) (q (w 0x15ca55cc68f038e 0x10443e14abb8afa 0x52208c59f0f9a 0x16ea55ec59f02f6) (w 0x18255fc17b02f2 0x1860a9814f0092 0x181232ec2870cb9 0x18c2560c119023a))) (q (q (w 0x1832561c42d085e 0x33434b4ac5822e 0x1742563cab70bd2 0x52564c17102e6) (w 0xebc21c4acb801a 0x10e621b83d50afa 0x44566c0070b21 0x15a2567c733001a)) (q (w 0x68c41445698022 0x2b461b584f49053 0x2b4e4a884a309dd 0x97a02dc28700b5) (w 0x6fc0ec4ad5850e 0x2b660d1889295af 0x62256dc02502c5 0x106a56ec0d701c2))))) (q (q (q (q (w 0x17e0a7814b00be 0x23aa56fc4d70ae5 0xa4402948eb870e 0xbdc046803c95c3) (w 0x1a8c0d18742811b 0x1bca3cbc1dd0f2e 0x253a571c4d909a6 0x1c0c30984190d9a)) (q (w 0x13541984ae587c2 0xbb42244ae7859a 0x1f7403e89bc95d3 0x23ec57482c495d7) (w 0x2ba638186cd121a 0x14da576c0690c65 0x48c3db4aef94d6 0xd2c0b14af182ca))) (q (q (w 0x1bf2579c1250697 0x8ec2c44af58a9a 0x49c3db423b847e 0x2bde17f8650847f) (w 0x217a57cc1210b25 0x1c3c2a4870b14d6 0x20fe03b883e90bf 0x1bf257dc3af00b5)) (q (w 0x151c37e4afd823a 0x2c06263805a95ff 0x2bca581c123121d 0x29ac2804af38502) (w 0x2c161bc84f28a03 0x1524583c2870ae5 0xbfc28986fc9613 0x130418484b08a27)))) (q (q (q (w 0xa1c4d386fc9617 0xda422449a78a92 0x111420b836e961b 0x582587c44906df) (w 0x9443f9416181a6 0x240c21487f29623 0x2c56434829c9627 0xa6a58bc2830fe5)) (q (w 0x14943824b15962a 0x2c6e41b85389633 0x253a58ec0c91131 0xa1c5154b1f86b6) (w 0x253c2224a2b8a92 0x2c8e27c88749643 0x42c08380210f21 0x2c1a010c21b0442))) (q (q (w 0x153c5834b258aaa 0x12462488928964f 0x24a64f883e90889 0xcfa424c2871091) (w 0xa6251cc7651472 0xa1c3d44b29846e 0x147c38247a9822a 0xa6412787f29657)) (q (w 0x2cbe1438ade965b 0x14cc33c84d70fb5 0x11cc17384889663 0xc8c16242e788e2) (w 0x1226279882f08e3 0x1a5c143889110e9 0x135c38786b30a92 0x144c22a48918cf2)))))) (q (q (q (q (q (w 0x197438544558e1e 0x22440df81d508aa 0x1c1c37f86b30d2e 0x19e426b870509a6) (w 0x2c6626b8b188a27 0x115442f4b338cf2 0x70411d85ad08a2 0x1c042898891037e)) (q (w 0x18cc35986970caa 0x1c1426987070dfe 0x8ee386867909ae 0x16242d6845110bd) (w 0x135c26986550e02 0x1156387827904f6 0x7e422a819f0451 0x1acc1438b330e16))) (q (q (w 0x8ec38686790d2e 0x8ee11d82771652 0x7e412ec28704b9 0x144e0f68ad088ab) (w 0x19e426b8b2b0475 0x1bfc2bc89948477 0x1acc14383af0e1e 0x256c23e423b8476)) (q (w 0x7b424682d515a6 0x106424483fb15d2 0x1ffc224844715ca 0x1c1436687030c26) (w 0x1364374836709ae 0x224633c84cd0e12 0x224413e81151091 0x2cc438586330e1e)))) (q (q (q (w 0x1a5c26b87050a4a 0x15d458481158cf2 0x8ec359870f0e1a 0x15d458448918f7e) (w 0x68c595495b8f7e 0x1224223499583be 0x265434b4ad38ffe 0x2c340a888d8932b)) (q (w 0x1bc03486e90b9a 0x98413e8613132a 0x152414386cd0e06 0xb9a130c63315fa) (w 0x16242d685af030a 0x1c040ee81e31656 0x61629984f90caa 0x7140d0819f03ed))) (q (q (w 0x240c3f941e38382 0x17341bc83470926 0x78c0ee81e1030a 0x7cc2b985770e12) (w 0xa1c32a87010d96 0x71c0e085490d2e 0x260c5634185934e 0xa1c0c2827702ba)) (q (w 0x2244130863315fa 0x1acc387823b022a 0x236458641858cf2 0x1a437485cd07a6) (w 0x1b34381806500de 0x78c3df818483c7 0x224413081c70e0e 0x454319870f0cf2))))) (q (q (q (q (w 0x1c3a0c2c6b30476 0x2bf413141f392b6 0x18cc3878549050e 0x986385869703f2) (w 0x2432173cb090e1d 0x42c2228449074e 0x32456383f304aa 0x2bf4366870302ba)) (q (w 0xa1c17385770e12 0x7cc38681e30e1e 0x45413081c70e0e 0x6143df86790c66) (w 0x15ca08ac6b30476 0x152433c82871632 0x1bfc2bc83af0d66 0x11842f841858e1e))) (q (q (w 0x9403d87b701a6 0x19720f1c16302ca 0x7540f9c299046e 0x44c424826304ee) (w 0xa1c26c86e903c6 0x1c2c0fc86ff0a92 0x15cc387870d14d6 0x19e434b8287030a)) (q (w 0xebc08a86b30a92 0x78e38786ff0af2 0x2cb211dc24f0531 0x98658981e9162e) (w 0x98438484cd00b5 0x1c2c42483af124e 0x1c242668afa85cf 0xb9c13e861304c2)))) (q (q (q (w 0x1a5c35981e3030a 0x2c220c2c70f0cf2 0x22f438441e39632 0x149438288c90aba) (w 0xb1422483c905f2 0x90451284170fba 0x28c06985f1122e 0xffc409807b0f6e)) (q (w 0x1bf449381e31232 0x15d42a486cd0e06 0x5940b180250e1a 0x15d40f142e78226) (w 0x7741ab822c83c7 0x5940b180650192 0x6bc00b81f686af 0x1b2c0908b170f6e))) (q (q (w 0x1c3200bc6550e02 0x1acc33c870f03c6 0xd9c4dd87f283c7 0x7840f289030e12) (w 0xa6c47a834087ff 0x1edc0d78017005a 0x1e044e981f70262 0x194033816702ca)) (q (w 0x195438086cb03ba 0x1c140d186b3050e 0x6142e683ff0d2e 0x70412f8679022a) (w 0x24645298aa3038a 0x152414386cd0e06 0x1acc38782e71632 0x4540c2852503c6)))))))) (q (q (q (q (q (q (q (w 0xb9c42086790d2e 0x1acc2a48697050e 0x1c3c33c8115030a 0x76412d8228802f) (w 0xa1c29287050346 0x1a5c59486791632 0x5c13b829b03c2 0x236422440178d66)) (q (w 0x105c20c87dd00cf 0x70648c81af8762 0x111c224841911b1 0x5e28e801683c7) (w 0x1eb20fbcb1d02cd 0x794384836715a6 0x1e40ee85cd03c2 0x2cbc48c81f700ca))) (q (q (w 0x135c14386cd0e06 0x1c2c0fc81f78346 0xa24223425b8d2e 0x136438486e906ce) (w 0x15cc387870b099a 0x1c3c2ba8549050e 0x15b4089835684bf 0x1524143825f15aa)) (q (w 0xb9e38581f90e1e 0x212a08fc11f0df9 0x47c2c285ab08a2 0x1954365825d038a) (w 0x1c2c2a4884903f2 0x7e42a48a3a823f 0x68408f825e838b 0x152412d81c505ce)))) (q (q (q (w 0x1c3c2ba86970e16 0x7ca08fc70d14d6 0x11420e2c70b04ee 0x1524143885f1482) (w 0x24620f9c70f0aea 0x13409087b700fa 0x7cc342816302ce 0x7140cf85890b5a)) (q (w 0x9e45948613155a 0x47c13b827d04f6 0xa1c32a87010e1a 0x1a5c38581f90e1e) (w 0x1c3c2a481f6823f 0x98449386b2838b 0x7142bb870915aa 0x1c2c0fc870f0a92))) (q (q (w 0x19e400b811f0d2e 0x1f6c08a81850d66 0x19e400b811f0a66 0x71608a81850d66) (w 0x1c0c36681c10751 0x9f430982610e12 0x5c08f8b31038a 0x1c3c2a48115030a)) (q (w 0x5e33c86b3050e 0x18ca08ac379088d 0xe7c244411f958e 0x7061e48442830b) (w 0x2c628580b10b35 0x2c1a0e2c36709e9 0xdc41bb41f389b2 0x96e296870483ef))))) (q (q (q (q (w 0x78a12fc8d90889 0x8d2130c417121a 0x9e610b81950042 0x91413dc2470fe5) (w 0x1884287862485cf 0x1e34416874286af 0x1d3c26886f686e3 0x15142a3871886ef)) (q (w 0x1be41a788028763 0x1c721ffc43b0796 0x198c34c44518a86 0x161606484fa8913) (w 0x261a2c4c48f15a1 0x1494132459b8796 0x151c22842658c7e 0x16ae166876888a3))) (q (q (w 0x1e4a2d6c5251039 0x153439045af80de 0xf2c2ee465d8eba 0x1e621ffc3ff0876) (w 0x1e62342c62310ae 0x1a1420a875f0856 0xd342ec43ff87fe 0x1972215c8cf0b96)) (q (w 0x135c378445188a2 0x1ca2342c4d90cbb 0x257c32e47018aee 0x7ac27a465d8ae6) (w 0x18aa3b4c36b0926 0x33c2f1478d946e 0x2a723ccc3ad158e 0x4ba401c19b001a)))) (q (q (q (w 0x1d3a097c011001a 0x15ca416c54d0aa2 0x135c4434841954a 0x15a639c85689097) (w 0x215e26c84cd0de9 0x1c6a42fc40f14bd 0x173a443c759081e 0x9d2448c5df081e)) (q (w 0x1c2a45ec0f31006 0x159c28148cf8a86 0x23d64b9863a8a07 0x16f2493c5490e41) (w 0x100449c495b8fea 0x152c38e44018876 0x8fa2a5c82d0e32 0xf2c331423f8252))) (q (q (w 0x24e601d8092905b 0x257e00380111595 0x26562ef85430bb5 0x15ca4d3c11d0d1d) (w 0x15544934a3788a2 0x225e44b8750924f 0x162251dc3c909f5 0x117c2e141eb83d6)) (q (w 0x162601d810688bf 0xec439085510ea5 0xe7c1d381088763 0x290610182708b87) (w 0x294e00780130b21 0x297e3ac85470e35 0x3400380110b3d 0x1c008859c953b)))))) (q (q (q (q (q (w 0x103c38c4aad801a 0x113c2d54acb8ea6 0x5bc3fa45ab89b2 0x2b560db880295a7) (w 0x1d3a574c16f0c19 0x154e55a86c30aa6 0x2ad60b781750b79 0x2bee2bf85790eb1)) (q (w 0x16fa57ec19503dd 0x19c22cbcab50b2e 0x1f02555c21f1556 0x11a432c47c1924e) (w 0x153c2a4875c924f 0x1b1c2a186c29627 0x151c2e74b139626 0x2c762a387169633))) (q (q (w 0x1c3a58ccb190bbd 0x5b430b4aff95fe 0x1fd63fa861c9653 0x1c52595c4cd0b39) (w 0xd243554b2f8a8e 0x1a40b68a289663 0x15342aa86c29453 0x17cc2aa85ea9667)) (q (w 0x1a642aa868e966b 0x15cc1e68400966f 0x442da4401819a 0x5cc0b785e08b6b) (w 0x178c0bc86049673 0x1cdc5564b399672 0x289e2a88a26955b 0x2b322dac7150b69)))) (q (q (q (w 0x5f42e64acd801a 0x174c4af4b3b8be2 0x17840be85bc967b 0x5e454e4abf957e) (w 0x216c4434b3f94e6 0x1c3a42dc43b1122 0x2ab2443c603079a 0x79c2144b4183da)) (q (w 0x2d161dd8a909687 0x2d1e0ba817d0bc5 0x2d1c2df81730b75 0x2d2612387ba968f) (w 0x18425a5c3cd0bf1 0x180a5a6c5ef02f2 0x22440be85f3081e 0x2d3e50485689123))) (q (q (w 0x2d462fe81790c3d 0x18625a9c12504e5 0x2cfe59f8a7302f2 0x1c3c3868a6b0ab5) (w 0x2d5614185688ab7 0x15ca5abc0690865 0xa0c2da4b5995c2 0x1ac425f86ea96b7)) (q (w 0x21025aecae1031e 0x196c4e945538aa6 0x2d86296876696bf 0x250c3a54b638ae6) (w 0x15cc26b852d0e2e 0x5cc570852908a2 0x7942434943879a 0x25e60f4897896cb))))) (q (q (q (q (w 0x2d9e363811d0e41 0x2d3e3368b4f133d 0x2da636381c70ea5 0x1c145b5c54315bd) (w 0x14bc29688890e1e 0x22264a18ae1044a 0x1d7c3a88b010ead 0x24dc36049438d8a)) (q (w 0x7a42478880926f 0x135c29487f89603 0x1fe6570852d0c76 0x257a444c8890c8a) (w 0x5d455a85d31432 0x2ad62d8829492bf 0x138a5b6cb130ae5 0x28a438f445f88be))) (q (q (w 0x117a271c5dd0c46 0x152456f445f899a 0x2b842f586030bf2 0x220c32c4b6f9112) (w 0x9dc0f4866d14fa 0x2864441c299053a 0x29c43a44b719626 0x1af43a587470c36)) (q (w 0x2dc45898b5909ae 0x14a43038b130b4e 0x148c2968ae116de 0x6540f388948b4f) (w 0x29c6515861a912b 0x1d1c3a1850f13c9 0x21024f2c7450e96 0x2b8429685a70f16)))) (q (q (q (w 0x91c1228a728b4f 0x169e44485a70492 0x1852420c1e71539 0x2d625b7c953097e) (w 0x20842ff4b718ece 0x1d6c5b587489043 0x2b8429485230ebe 0x14a44104b6b8a5a)) (q (w 0x17e426b860315c2 0x19b2410c8890a5a 0x2dce2b488898a86 0x7840ed80691329) (w 0x9fc0ff8997037e 0x14a4570857316e6 0x208412489df0b4e 0x186c2cd870483ff))) (q (q (w 0x2dac0ff84d70e96 0x169c41082491326 0x2a720ffc52f0a5a 0x7fc5b8459b8c32) (w 0x9fc14b41ff8a5a 0x7fc1658b72932b 0x14a441082490b4e 0x1d1c242861a83ff)) (q (w 0x264c5708adf0e96 0x2dac29685290b4e 0x7fc0f4829704ee 0x14a422888210492) (w 0x7fc3b38a3683ff 0x7fe2968ae10a52 0x7fc12489930b2d 0x2102242c5a71042))))))) (q (q (q (q (q (q (w 0x186414c829d04fe 0x12140b789f50c33 0x169c410824903fe 0x12164c9861883ff) (w 0x7fc32281ff0ff1 0x2afc21b8b4483ff 0x183428886c48b4f 0x144614385eb0d8e)) (q (w 0x120c5898a1d1105 0x14b429785230b4e 0x2c1c32747f98a52 0x287414e81e91043) (w 0x14442a948419626 0x2a942918841157e 0x1446294852d0ff2 0x171c36287890d81))) (q (q (w 0x1c222a9c2870bd6 0x187a3c4c5fd079a 0x1fb21acc5bd06b2 0x261c1ac47f98246) (w 0x107c3ac4359887e 0x107e41b83590bbe 0x732420cabf086e 0x1d9c5b647c78f8e)) (q (w 0x144429685230aa6 0x1c445245118a52 0x220e07389d68aa7 0x16a441b89db0b21) (w 0x1f2c29785230a5a 0x29a458185990b3a 0x1444441843713be 0xd8a452c52903fe)))) (q (q (q (w 0x167c2d48997882a 0x1ad24fac5990f96 0x27d251bc60d150a 0x1f3c3e5859f04fa) (w 0x2d442138b4c93eb 0x28dc3614a9d8876 0x160c54e82870d8e 0x27d403885530776)) (q (w 0x85c4a1823501c6 0x7b414287c71002 0xa7441b81ad04ee 0x148c29686070532) (w 0x2c4c45288950a5e 0x10dc28888830a52 0x9c4bf451183fe 0x286414e8211046a))) (q (q (w 0x36c0b38a690a5a 0xa6413c8284914b 0x9e606d8529114a 0x14b40d6896d13e9) (w 0x14a445288950a46 0x59c0268279111a 0x7fc28880db02c6 0x26417b803e835b)) (q (w 0xa1c504403f8126 0x16642d487cf0f96 0x1b0c52586c48a23 0x225614385eb0d8e) (w 0x6b4124824b0b4d 0x229659585108b4f 0x215c3278287169d 0x2294091816500f6))))) (q (q (q (q (w 0x1ccc56648a594d2 0x193c143857309ae 0x91c12281ff14d2 0x6b4294852d1626) (w 0x16422d3c52f0b4e 0x29a4581851109ae 0x280c29688691106 0x169c29481ad0496)) (q (w 0x220c452451183fe 0xeec03c8a9c914b 0x225458980e302ce 0x91c2d38511114a) (w 0x20dc11b81ff048a 0x6b41258249086e 0x13345a7496d8a52 0x594024803f1682))) (q (q (w 0x220c4b689f500e2 0x169c28888a5112a 0x14a40ff8245048e 0x6b411b82490496) (w 0x27443e141ad8a5e 0x38c064859901d6 0x177403686f88a23 0x225655985da8b4f)) (q (w 0x23da046c01d0119 0x36c49648a581ba 0x1e66112879891ef 0x270a131c28704c5) (w 0xaf4323492d850e 0x10c62188ae68c8f 0x1db21c5c2c10715 0x9c1aa476d856a)))) (q (q (q (w 0xd5615988f0804f 0x138245cc2511171 0x65401044e18af6 0x20ae532882a8043) (w 0x23aa478c0af14fd 0xaec248454d8a9a 0x212e146884a8923 0x76a475c57d0a71)) (q (w 0xa1c3cb41db89b2 0x63e21a818e8f2f 0x21ea211c42313a1 0xaec575487b89a6) (w 0xffe21283fe92db 0x117a212c54b13c9 0x5dc01a445f8aea 0xea62a183a8806b))) (q (q (w 0xe2a4bfc5711555 0xaf41aa438b856a 0x22b614388ac86ab 0x289a270c4c909c1) (w 0xacc24849c3885a 0xb8e2b382e28923 0x6123cbcaa50f2d 0xa440c7418594ca)) (q (w 0x27962bd84e493a3 0x27d6191831d09ed 0x15a44cf89970b35 0xa0413f81e90cda) (w 0x289e14c829d04ee 0x114c4cf8a7d1635 0x289c11b8247048a 0x10dc2948523044a)))))) (q (q (q (q (q (w 0x622513c52f035a 0xa5a51bc0e701c6 0x9a41358189016e 0x14b42418a931002) (w 0x58c06d841e816f 0x289c20f426b886e 0x289c42d441f886e 0x16a41e587b690b7)) (q (w 0x216c1e4810f003a 0x4ac20f80db02ce 0x6b40ff826b025a 0x26ac139426b944e) (w 0x107e092828102ca 0x4b455e801d0cad 0x36c3fb816302ce 0x7fc20f826b157e))) (q (q (w 0x1442135c523035a 0x58c03880db106e 0x1446441843702ca 0x16743e5838d0b31) (w 0x4b409585a90b66 0xe36441854b0a22 0x1c447b81790b3d 0x220c0b2816313fe)) (q (w 0x107c1dd838c90b7 0x7fc1358523086e 0x2a42135ca27035a 0x10dc1dd816301b6) (w 0x4b41ac87ca871b 0x39c05b43598256 0x4b421b883706b2 0x289c135838d0256)))) (q (q (q (w 0xd6205bc1ad03fe 0x4b42d487b70796 0xb9425d426b8256 0xe3405b826b06b3) (w 0x2de51381ad03fe 0x58c09683591579 0x9ae55f80db0fee 0x264c1358523016d)) (q (w 0x2de0ff81ad144e 0x4ac2d482070f6d 0x81e4418511025a 0x1ff43db84590b31) (w 0x216c089812d0256 0x10dc1dd8451040e 0x264c05b85231106 0x2de29481ad03fe))) (q (q (w 0xa040f7c1ef0535 0x289c420826b848e 0x6b405b82490496 0x167c0bc85e486b3) (w 0xeec59f8206871b 0x92c1228247086e 0xd640d680b70492 0x8c40b1420783fe)) (q (w 0x7fc1038125116a 0x14bc29480b7035a 0x20dc06d8940816f 0x17aa0d6c29d0792) (w 0x6b20ffc5c702fa 0x21da0d6c8370492 0x150c24f420783ce 0x176c5ab85fe8463))))) (q (q (q (q (w 0x2d5c2fc43598c82 0x135c286852d0baa 0x2d5c301441f95c2 0x2d642a186450bbe) (w 0x2b841ac8ae1083e 0x107e44585f286b3 0x150c2b984d704b5 0x2b841ac870f0e16)) (q (w 0xd6611b884484b7 0x10c224fc52d0e49 0x12dc270451180da 0x1cb40d689ca89c3) (w 0x92413c41ad8e52 0x1cbc28781ac84f3 0x2dc24f872d0e56 0x27fc03887cc835b))) (q (q (w 0x1f3224fc88302ca 0x222c30b8a691606 0x220c24f88f90e22 0x2d245418808893f) (w 0x202450e87e49083 0x1adc5a4872f0a1e 0x17d41ac80b71082 0x127c0d6884104f2)) (q (w 0x1bfc395872f0a1e 0x1c6a0d6c0b70e5a 0x9e64ed861f150a 0x13842fd4359884a) (w 0xd641e785f90bfa 0x1d5c5478a8886b3 0x28dc43e435986b2 0x200407781cb084b)))) (q (q (q (w 0x9dc24183591526 0x2d7c2124359898a 0xdf41f3874f1002 0x1c7416284130ffe) (w 0xd6436f86210eaa 0x78413b89170906 0xd144f24359880e 0x1d6453782c50ffe)) (q (w 0x101c1ac86e70ebe 0x12ec14081e1032e 0x245c3b38299053a 0x28345044359835a) (w 0x166c4cf85b50826 0x91c3b381ef04ee 0x7be1ac826b048a 0x180c3ac8a6f118d))) (q (q (w 0x201c29d426b8ebe 0x17fc3ad8755079e 0xd6411b826b03de 0x184c209855a83df) (w 0x114414c899304ee 0x7bc17386fd0e1e 0x9ae3ff83fa83df 0x14b40f743598892)) (q (w 0x16ca0f7c1ad13ee 0xd62212c59109c2 0x64224fc91706fa 0xfec1d182b712e2) (w 0x1c822adc4451242 0x201e1b18603152e 0x1b0c3ae805b0ea9 0x1c24270870690b7))))))))) (q (q (q (q (q (q (q (q (w 0x216c403870f0e0a 0x324073855b0816 0x84432c82351286 0x6c4262828514d2) (w 0x12ec13b81e115fa 0x27dc48b8299053a 0x1d9c24181ef035a 0x6c658386c681cf)) (q (w 0x267c1438a090cd9 0x91c3b381ef0c9e 0x1b0a073c0e7048a 0x2c4c3b380e7160e) (w 0x107c2f040e783de 0x7be28783cf102a 0x184a108c27d1509 0x1bf458b841f950a))) (q (q (w 0x12ee13b870f0e1a 0x39a270c4cd03b9 0x2a142da40e78a5a 0x156e2b4866d133e) (w 0x9dc140827f0c32 0x21143f945e18532 0x9145398a7d133e 0x81c2f08619846e)) (q (w 0x22c14e45e181ce 0x36c124881702ce 0x243c212859c8117 0x1092403c88313fe) (w 0x10961428aad1606 0xd143a284870e85 0x101c0f7835904f2 0x201c4788425143a)))) (q (q (q (w 0x78413b808b1106 0x81c14c84bb053a 0x9e608c862483df 0x2c4c4a181ef0361) (w 0x6b4073808b0bc2 0x120c32c41b18ece 0x7bc0d8885a83df 0x245c26285e10ece)) (q (w 0x6c60d680e70116 0x2c1c35a84130c19 0x2a3c33f86c483df 0x14b40d844258e3e) (w 0x121e58988208363 0x178410381b1048a 0x12ee0d680e70116 0x91425d84cd1559))) (q (q (w 0x39e07382070362 0xa0413f855b0b35 0x6c630c829904ee 0x59c00e808b0079) (w 0x2d2406d8355102e 0x22c5a481b08117 0x2d2430c82988363 0x6b4073808b0977)) (q (w 0x61c23e8590898b 0x25b417c82ed001a 0x1eb41b38359057a 0x214426c84d7153e) (w 0xa143278a69050e 0x2d24543819b0b6a 0x7bc1b141878116 0x1c84143885083df))))) (q (q (q (q (w 0x1d7a0f7c1ef0d8e 0x7ba212c623084a 0x59a0f7c42504ee 0x222c3084425804e) (w 0x1ac437588bf0ab7 0x7bc26c86f90df6 0x107c37e41ef9626 0xd9c0f7870f0e1a)) (q (w 0x61c50e840706b2 0x6c426282770116 0x1bda0c3c1ad01ce 0x101c1ac836703e6) (w 0x61c3618569143a 0x6c4589808b1692 0x9aa0c3c1ad01ce 0x1eb41b381ef905e))) (q (q (w 0xa4c24384d9153e 0x6c40458b49048a 0x61c26281ad01ce 0x173c0b885f281cf) (w 0x5c42de41878c6a 0x39c5708b62835b 0x28a431241b188a2 0x2b8432285df0e42)) (q (w 0x39c2288b5883e7 0x107e4aa85e284d7 0x121e322816b0c49 0x131631f816b0c3d) (w 0x15a22dec27f133d 0x253c22445e184fe 0x19fe14182948c33 0x2334302817704b5)))) (q (q (q (w 0x2d2407385e30b7e 0x5ac0d648078362 0x39c12d81ad883e 0xfac4f8425b900e) (w 0x12ec0d84807888a 0x17d40668a5c8977 0x33637f8637106e 0xde40f681ef0891)) (q (w 0xbb4003880a83df 0x1eb41b38359057a 0x96c0f78283153e 0x2dc25d80cd03de) (w 0x13640d88b4901ce 0xa0c3f240cd84d6 0x2104404850f0d6e 0x2d24396872b0e5e))) (q (q (w 0x1db4399894e83df 0x2a7c29687ad06ce 0x2d2413f819b1532 0x111a12dc2490532) (w 0x1baa25dc3670e26 0x143c25d86b10ab6 0x96c13b856703e6 0x134c14c80b703de)) (q (w 0x9244ef84d909ae 0x39c0d8826b019a 0x7cc296874683e7 0x2a7a0f9c26b09ae) (w 0x28643368a7d0976 0x7cc271425b84ee 0xa6428681ef04b6 0x135c066824913be)))))) (q (q (q (q (q (w 0x2d24135856709b2 0x2dc0738ae10362 0x74c1ac40b78a46 0xd4421840cd8892) (w 0x33648b80cc81cf 0x19ea05bc529016d 0x1a243468609150a 0x1acc1e586b68363)) (q (w 0x1d1426a86f483a7 0xf2c27d41ef8ec2 0x179c28780d483e7 0x1a2c34686790d06) (w 0x17e206ac6890d0e 0x26ba12dc705079e 0x20aa135c67104fe 0x135437644bb938a))) (q (q (w 0x104c1ab44e38e4a 0x1564524855d0ab2 0x1744594863686af 0x2dc06a450d8b2e) (w 0x156e20589ec81ab 0x1a2a06ac52d01a9 0xa6413b80b70362 0x1fc206ac0d50492)) (q (w 0x35414082990366 0x35605b8a63016e 0x6c630d816b0c75 0x35605b80d50ce1) (w 0x19c622488250221 0x9ae5a4826b0c95 0x1c3a05bc0b701aa 0x2da06ac72f0796)))) (q (q (q (w 0x13142fe40b78a52 0x192e0b58616898b 0x29f429b8481159d 0x9f4144467b955a) (w 0x17fc0b586208513 0x1a1e1228a1c8d07 0x2da345c4d10de1 0x218c32140b78a5e)) (q (w 0x5dc2df468d8c7e 0x6b60d6841f0c0a 0x1fcc4cf83cb1011 0x1c241e58728883f) (w 0x74c36245bf8eae 0x1c4e08c89c283a7 0x20023b0c1e70529 0x4942cf47e58312))) (q (q (w 0x1ddc37547f18256 0x1cc1e848158d62 0x1f3c2aa87c29043 0x42c3c88106904b) (w 0x4ac09685a88f23 0xb0418c88d2905f 0x2106499833b0572 0x211635e84d50d61)) (q (w 0x216e17682f10219 0x1c3a345c68b0e85 0x169419d4863919e 0x220e1c38a1e90ef) (w 0x1a2c26784d50de5 0x1540268582899f 0x1a2e1b588208b07 0x1baa410c40b15ed))))) (q (q (q (q (w 0x10d65618635086a 0x25da445c4eb1205 0x231e00483af0fba 0x1efc48c8771114d) (w 0x10bc31d47718006 0x10bc32248cf8e2e 0x10bc38a48f18e42 0x10b437848f78c72)) (q (w 0x10b437a49418e2e 0x10b43e949438e36 0x14e629c87d3917e 0x1dc2493c465124d) (w 0x10bc3e147718a5e 0x10bc31f49558a36 0x10bc2f149c38e36 0x4e432049c58be6))) (q (q (w 0x10bc38e41398c76 0x270c46789db0272 0x1c64217863c8273 0x1c7421786409397) (w 0x279629787be93b7 0x27de15382a90675 0x1dce2b18a610ee5 0x2556007801312a9)) (q (w 0x1ec3b8858302c9 0x8443e4458393ca 0x48409586130d66 0x1edc38586fd02c6) (w 0xc438680eb0ee2 0x279429485830a46 0x14bc48c45838a5e 0x119c4a645838b06)))) (q (q (q (w 0xb4c469832312d2 0x111c1d742d39082 0x119c23484ee8d67 0x9d40f8884c8ee3) (w 0x1ac421686b49083 0x1c8421686fa909b 0xf4603d83d0929b 0x25a6308842d0c29)) (q (w 0x1cda2c1c52d0b05 0x1d723b9c7330ee6 0x10bc34c48f391e6 0x2712217c5830c56) (w 0x23041e483e11142 0x10d43df83af0ac6 0x276c411850f085e 0x14ac0e081389143))) (q (q (w 0x208c3df83af1142 0x12dc42988ce8273 0xd141b389c30a56 0x15b42b189cb0272) (w 0x208c21a87bf075e 0xaa418488d48383 0x4e609c88f09143 0x228446a88c712a9)) (q (w 0x10d43df83af07ae 0x7041ad844511ee 0x10d41d7813911e2 0x255209cc7bf0a42) (w 0x1e6408f41c18012 0x4e429387be823f 0x1cf437182c48273 0x1cf23ccc3df07ba))))))) (q (q (q (q (q (q (w 0x19ee0cc81970cf6 0x231e56e88e111dd 0x1ccc39a84810d75 0x15b439b87410e7a) (w 0x1d0610c807e8d77 0xb4c3e883170fb1 0x1efc09c83af06ce 0x4e2169c8f7086a)) (q (w 0x270c4e588f10ab6 0xb4e4ed882305a6 0xebc16888d50f59 0x90c0e088f7086a) (w 0x114224455b8f7e 0x23dc09c83af140e 0x14de2b1853691c3 0x23844aac3dd0891))) (q (q (w 0xb4c2ad8243075e 0x231c25648e18f7e 0xc3419984b5078e 0x23c4503850f09be) (w 0xd1422087dd0736 0x156c4e1848111c2 0x90c29588cf05a6 0xebc2b6856313b6)) (q (w 0x23dc21a87bf0272 0x149c41181c1085e 0x4e63df85210f7e 0x2400780131211) (w 0xb4e07489d68383 0xcce1e485630a71 0x1c62217c5831221 0x3a40b14435885a)))) (q (q (q (w 0x10d621a86f289bf 0x7f44a087a11285 0x23544a683230a56 0x24043d281c10482) (w 0xf8435988ef085e 0x10be54d83af0792 0x2aa229cc6cf02c5 0x10bc48c455b80ca)) (q (w 0x1ace3ef8138885f 0x11243ff83bf101d 0x19ea1dfc42f075e 0xf8447782410ee2) (w 0x1a7c3ec8449088e 0x158c1df82c10e7a 0x149c2178583075e 0xb6c07483c6877f))) (q (q (w 0x228453c467b8272 0x1cca3d0c3af085e 0x2ab429582411192 0x1cf434f87710bee) (w 0xf843d08199032e 0x160c1d78a9b0792 0x1ec3db43bf877e 0x11409c833f12ee)) (q (w 0xebc1ac84470fee 0x1f8454d842f0272 0xefc0188583002e 0x1bdc216871c877f) (w 0xefc4aa8918885b 0x25541d7442f875e 0x23a41a545f7877e 0x3341e888ff0256))))) (q (q (q (q (w 0x17dc00b892112da 0x4e42c183af0f56 0xaf415d82b90566 0xace2178031077e) (w 0x24621dfc18d0fc9 0x147c497442f8a42 0x24643f086cd008a 0x111c1f783df0062)) (q (w 0xace15983af0892 0x1ee408581b90119 0x110409c80dd0f5e 0xf1a2fbc2b3075e) (w 0x3a43d0c1670052 0x13c42047ab8272 0x1eac484812d02ca 0xe6c430884d1176))) (q (q (w 0x240409c82c50fa6 0x11042c189110382 0x1e94159831d075e 0x10d4293842d089e) (w 0x1ee648c852b1282 0x110409c8539078d 0x244a29cc2b3075e 0x32406e896f11ae)) (q (w 0x25043dc82eb0a72 0x4e43d285270a56 0xacc2c189111232 0x1112175c9190a42) (w 0x21544a1453987c2 0xacc1a283af0f0e 0x1e940e089011232 0x14e41d747b9929a)))) (q (q (q (w 0x14ac3dc89408a73 0x148417584351232 0x1dcc3cc42eb9232 0xd6c1e483d711aa) (w 0xacc1d783670a56 0x1dce22283ae886b 0x111430983a310d5 0x1e664f6840b0826)) (q (w 0x1ee6095812d0b39 0x294c3f3844f0b71 0x1b8c33a86db0dbe 0x19d6004800f0026) (w 0x22ec0b2807b0b39 0x19ec43086c10f72 0x113c3b9839b1516 0x1d1436e87dd11aa))) (q (q (w 0x1d5435287570e9a 0xd9c1ad85830e6e 0x1efe1d781390566 0x1efc4398a8d0e95) (w 0x10d43b9852b0816 0x158c47947d98a4e 0x1f7e15983450ada 0x113c2dc89ed0d55)) (q (w 0x16e624085830fbe 0x1d3c3a9824111c9 0x1f6424085b90d46 0x17dc47787bf0b06) (w 0x1f742b18a13074e 0x10d43b9840b0d76 0x14ac1b38527068a 0x10d615983af05d6)))))) (q (q (q (q (q (w 0x1d442ee8b650ebd 0x1aec3ee8a13086a 0xda41b383450ac6 0x14ac3df83af0566) (w 0x19d221ac2eb0a4e 0x14ac3df84350b06 0x24aa21ac2eb0a4e 0x17341b3893103ca)) (q (w 0xc415983af06d2 0x4e43cc88748b73 0x160c00b86fd0e1a 0x1f741b389310e0e) (w 0x1b341d782eb0fc2 0x10d43e482b30062 0x158c3e484b710a6 0x1c1c38683450ada))) (q (q (w 0xebc17583671262 0x10d61598031086a 0x6bc1d744b78a42 0x93c12987f2835f) (w 0x104c1f382770532 0xd9c49887070dfa 0x6bc30982b3075e 0xbac21a87e10d9a)) (q (w 0x12dc38784b70062 0x1b7416241af8062 0x149c48c42eb8e6e 0x9f41b1842c87cf) (w 0x2534205896907ce 0x20e412180ee84fb 0x213413e89a906e6 0x246448081c10f4a)))) (q (q (q (w 0xacc18e83af035e 0x29343b9427d885e 0x1e9412083e70fa6 0x2444489827d0ac6) (w 0xf7c22243738b06 0x9f41d7891906e6 0x1f8c32d816484fb 0x24341cd87ab1212)) (q (w 0x250429b84811286 0x110445d852b0486 0x6bc09c82b3075e 0x9040e089011232) (w 0x1dca1b9c5831222 0x9043e983730666 0x160c48989110f4a 0x9f621783e704fa))) (q (q (w 0xefa0b4c07d02d1 0xcd4186816701ca 0x1f741cd8a070cf6 0x6bc09c86b3088a) (w 0xcce15983af06ce 0x2354450800f1465 0xacc1ad81af0666 0x3a432f4333875e)) (q (w 0x12ac43e830d01ca 0xb0c23486d51002 0x6bc09c82430666 0x9f41b0836706b6) (w 0xc400b82b3075e 0x1fbc09c43338b06 0x158c2dc84e486e7 0x221424083450ada))))) (q (q (q (q (w 0x24c401884f910ea 0x149c15983af06ce 0x3a445343e784fa 0x4e445d83bf085b) (w 0xacc1d783671526 0x9f41998373035e 0xe840df887e885f 0x5940c5806504ea)) (q (w 0x158c3db812b02c6 0xd841ad856d0ae2 0x173449883730272 0xd9c1998a9306d2) (w 0xacc0d7827d075e 0x117a21ac031085e 0xd14226889f03ea 0x279c24d41f58566))) (q (q (w 0xe840f281f508fa 0x10d416e88a70056 0xd6c2b185310e1a 0x1a5c1f3870b06c2) (w 0x195449887c90b06 0x4e41b485cd0d96 0x10bc38187dd072a 0xebc1b38a930062)) (q (w 0xae15981af04fa 0x12b413489990531 0x59409588ff1072 0xac2e085a3066a) (w 0xc41b9842f0e06 0xd9c199813906b6 0x6bc13e82b3075e 0x1e1c1d385f68057)))) (q (q (q (w 0x7d61d782b3121a 0x14e448a830f140d 0x59c0b1804d0486 0x3741d783e1035e) (w 0x24040e081f50272 0x14e20e0c02b1232 0xcdc1e385270d9e 0xf8406e87af02c6)) (q (w 0xebc09c802b0566 0xdcc1df41f58382 0x7d400b86cd0fee 0x4e40158583118a) (w 0xebc0e08367035e 0x15cc015c0310566 0x4e648182568063 0x6be2bd85750eb1))) (q (q (w 0x1af20e0c2790e41 0x2dba0fac68f1096 0x15dc3ab42798056 0x133c2b9427d8aea) (w 0x56c03585ce8567 0xac40a802b0eee 0xcd601589668667 0x2d1c2fa8ac90c6d)) (q (w 0xdce4af8808866f 0x27521d0c2830475 0xac02d43af8056 0xf9e015843a80b7) (w 0x106a217c7bd1351 0x2c1a20dc2b90576 0xc744bd44358056 0x1bac26a87168877)))))))) (q (q (q (q (q (q (q (w 0xc7419188d288bf 0x12de2d084f08903 0x1122272c02b1279 0x2c0c2d9453786ea) (w 0xc7419282fc8a73 0x158e0d7875e85fb 0x55a202c02b0809 0xac59241578056)) (q (w 0xcd62aa83348adb 0xaca2aac16d0029 0x9f42b142b38056 0x566015815884fb) (w 0x1ec22b1c79d1345 0x49c0c64571824a 0xac21e45738252 0x160e128836c887b))) (q (q (w 0x2c622d0c02b0cb9 0x1c0439745a382ea 0xac55d45b995f6 0x1956482890a8bef) (w 0x1be232ec1e91005 0xac0ad465f917e 0x10fe015843e82b7 0xeda0aec02b02b9)) (q (w 0xac1dc43b78056 0xed601583b48773 0xcba204c02b0811 0xac198432f8056) (w 0x19d60158a088663 0x214233dc02b12a5 0xac59346b38056 0x6e015801a8d77)))) (q (q (q (w 0x228a27fc02b09fd 0xac4d246cb8056 0x1dce01587a88e03 0x2c221d4c02b0751) (w 0xac20047778056 0x1de601587788803 0x2db222cc02b08b1 0xac4c347998056)) (q (w 0x9ae015826a8f4b 0x2a723d4c02b16b9 0xac11847ab8056 0xae01580b68463) (w 0x14205bc5790eb9 0xd9c279892f0632 0x1efe1f787ac8633 0x1f2639c80450f59))) (q (q (w 0xd9c46c853d0805 0x100c3e488c08807 0x148428f87bf125e 0x100e1b386df0e72) (w 0x111c46c8323142d 0x1efe36f87390892 0x1a743e4c3a10ad1 0x1d1c21888848fa7)) (q (w 0x100c37b85330a3e 0x6a3ecc7bf068a 0x176c3ec87df80da 0x1bdc2b287bf06f2) (w 0x47c31544038806 0x104c1d7411f958e 0x1efe06783b6875f 0x100a3ecc303075d))))) (q (q (q (q (w 0x130c27b44038a3a 0xbfc19744c38366 0xe94276854089ef 0xb343df47e18892) (w 0x55c25f8ac48fcb 0x2056034815a897f 0x22f2411caed0b99 0x15dc336412f825e)) (q (w 0x94c1278839955a 0x213608b871c9083 0x1662428c40f0e39 0xcc0b380e901ca) (w 0xc0e181832e90a7 0xd02197c2070ad1 0x614224407380e6 0x2186145864090ab))) (q (q (w 0x21f603a80710b31 0xc243fc4cd0061 0x227e37b888589b2 0x784425851f0e8d) (w 0x22862fb875b07da 0x1a9c4508af31625 0x17fc26c80db12fe 0x1ec0be86890dee)) (q (w 0x2c0c01985db00ca 0x34c2cc48a18dbe 0x21443ae48a381b2 0x20fc1a2843890a3) (w 0x1bdc2bf87790e8e 0x2d0c3e44439884e 0x280c3aa84390eb6 0x1b0c1438b130bfe)))) (q (q (q (w 0x15a221cc165024a 0xa0c0a087c99162 0x7c4288439107f 0x176c43e859902ca) (w 0x228445185ff02fa 0x52c044829a8873 0x1d7458984e490a3 0x136414688510502)) (q (w 0x59440986f70d12 0x28c07180a90d4e 0x17fc0be85db0872 0x277a071c8a11146) (w 0x21fa21cc1ed133a 0x2146143857f8afe 0x10e43aa857f0d11 0x12459986c3050e))) (q (q (w 0x1c40b2871d025a 0x5ec2ff85db1146 0x38e071862102f2 0x1f222bfc1e70ad1) (w 0x1d523e4c0fd0182 0x2ad2428c1ed10a2 0x2144049803b0206 0x4a43618b130d12)) (q (w 0x17fc39c805d009a 0x9342b4405d8bb6 0x228621386f690a3 0x15a412684850265) (w 0x944428413383ce 0x20fc099829510a3 0x1742cc8025003e 0x18842ed85ff0152)))))) (q (q (q (q (q (w 0x2a6428829c80bb 0xe7c310843700bd 0x3041418a2d029e 0x2a40f3808f0ad2) (w 0x24e202fc62110a2 0x52c141856903ce 0x17e310805f0f92 0x79c2b480c11409)) (q (w 0x17402f80a90112 0x5bc2ff85db0c42 0x38c320817302ea 0x1d541af88a080bb) (w 0xbcc0fb8b13058a 0x1b0c087809d050e 0x15a40f385830076 0x1b7c39c80c30182))) (q (q (w 0xec5aa405f90a2 0x214402f81070296 0x2a63b0856880bf 0x38e42880c1028a) (w 0xec047867f0ad1 0x214402f80e3020e 0x5d40b785db0c42 0x17e02e81630c82)) (q (w 0x41c01d8a190ad1 0x304054403b90a2 0xee428803b027a 0x1882047c5890ad1) (w 0x5d40b785db0076 0x1d7201dc05f00ba 0x1a2437b84d909ca 0x1b0c589807d050e)))) (q (q (q (w 0x13409081250b32 0x109c3aa40a982ce 0x2c4c143885113be 0x21f437b812b0d86) (w 0x18840bd85db00f2 0xec32081670152 0x59a01dc05d00be 0x17e0b1812110fa)) (q (w 0x5e432085db0c42 0xec2ff817302fa 0x15fc14e403b80ba 0x52a054ca1d00bb) (w 0x272044c0890526 0x38e1bc81150292 0xa043aa805b0d85 0x15a43ae81b901c6))) (q (q (w 0x1364044829b1206 0x21f434486f70146 0x226054815f00f2 0x1a24266857b0061) (w 0x20fc3ad8a030eaa 0x2c4c00f8999050e 0x1e0429a85990d86 0x17c054808902ca)) (q (w 0x1cac39c86411606 0x21fc344405f8076 0x15ec015850508a2 0x614223405f80be) (w 0x2a60f683790113 0x1d6c054805f0ea9 0x1cac0a88b0f11b2 0x17e39c86df0076))))) (q (q (q (q (w 0xa04054c4350d85 0x6bc228802b0caa 0x1b7c0f1875b09b6 0xec395805f0e72) (w 0x43e266801a81c7 0x38e07181338ade 0xac353884b10e5 0xf7c032875b0af6)) (q (w 0x190401d872b10a6 0x1a240f285ff02e2 0x1e620a2c05f0bb6 0xfec2bd83a310d6) (w 0x17fc0b886410eb6 0xbcc39c86df07ea 0x17c2ed813301c6 0x12c43a74149828a))) (q (q (w 0x4943618aa90f8e 0xc7c1908895018a 0x23641f48313062a 0x5c4320803b0e56) (w 0x1b7c07183f50bfe 0x176c34481e50e72 0x21ac36140c580be 0xfec0a483a3050e)) (q (w 0xfd41798145018a 0x190436f873901c6 0x17fc02f85db02e2 0x6c1438884818b) (w 0xa1c3ae84510aea 0xd9c43586f70d86 0x1ce44f884470746 0x1d543e9875b0dbe)))) (q (q (q (w 0x190401d872b018a 0x17fc02f85db02e2 0x5160f4818481c7 0x5261468575113d) (w 0x52416b89230b31 0x5142b480bf0d12 0xbb42ba802b0d4e 0x11044d4875d08a2)) (q (w 0x1d543e9875b01c6 0x1cac36f8739018a 0x176c0b886410076 0xc202fc5ff00be) (w 0x1d742bb80c588a2 0xaa071c6f70996 0x1b0c10f81498a46 0x1d542bb80e3050e))) (q (q (w 0x26a4217875d06c2 0x1ce402f84450892 0x17e01d872b0dbe 0xac071c91f0061) (w 0x9fc05441af8996 0x2a6265824f0532 0x6bc054832f01c5 0x18840bb85db08a2)) (q (w 0x1bdc265805f0bfe 0x38e2bb875c8153 0x1ce40718a510151 0x190401d872b0dbe) (w 0x18840bb85db0d06 0x15a2054c5ff00be 0x4544818449028a 0x2a43aa81ed06f2))))))) (q (q (q (q (q (w 0x17c31081770bb6 0xec39586df0bfe 0x1ec451810680bf 0x227c462833f007a) (w 0x5b432082990442 0x176c42885690d12 0x247c27981ed03d2 0x11443ae85750056)) (q (w 0x1143ad83230c42 0x111c1f9894f1352 0xd5436f87390892 0x2a602f803b0e56) (w 0x6be08580d90ce1 0x5b432088b910a2 0x11144d483a70c42 0xde448685db07d6))) (q (q (w 0x1b7c39c83550152 0x2a602f803b0e56 0x4220fbc4cb0061 0x1e3a16bc445104e) (w 0x43c01842f3825a 0x1d542bd80db123e 0x1d6c02f84510152 0x51c04881ae81b7)) (q (w 0x111422488b90c92 0xa7406980db07e6 0x1cac02f88510532 0x23432440db8076) (w 0x6be22284491172 0x884083801d0ec5 0x206c083431f8ad2 0xfac18f8195036a)))) (q (q (q (w 0x59c0b181af07e2 0x214414e829901b6 0x36e02f803b0e56 0x6be223835b113d) (w 0x1e6218fc85100bd 0x1a242f08291099a 0x5b42ed80e303ce 0x190405487550c42)) (q (w 0xc7c14e829901b6 0x1a2420c81ae81b7 0xa1c45c8577129e 0x1b0c58985690eba) (w 0xc7c06d89931432 0xec39586df0e72 0xee054875500be 0x1c2a02fc54b0061))) (q (q (w 0xd1422140a98a56 0x6be0678a9681b7 0x54a18fc41308b1 0xc5c187432f94ee) (w 0xcc62b0833086bf 0xcfc04b804b14f5 0xb14102876c8097 0x283a021c0430b4a)) (q (w 0x17042564097915e 0xe8e0fc86c0840b 0x2472204c55f0811 0x11ba02bc00b00ae) (w 0x1a40ac44438ac2 0x7d63cb81f488b3 0x9e613c84bf0d69 0x11be255831501dd))))) (q (q (q (q (w 0x1bea25fcb1d0e95 0x15dc01844db8aee 0x14161b584f289cb 0x15fe319882302b1) (w 0x160e0bb89f90be1 0x92c38685750055 0x5c0f6870f053a 0x4540a284488497)) (q (w 0x17c40bc86ff06f2 0xa043f9861304a2 0x7b45018903053a 0x4520a2c24b0d9a) (w 0xaa08ac37910aa 0x89438785770f2a 0x5143848017044b 0x81c54187f28497))) (q (q (w 0x1c0437e45898496 0x1c342bd84cd0cff 0x87c0a287090e1e 0x162414c824f0cf2) (w 0x19fa341c24b04fe 0x59403c867910ae 0x1c342bd8589043e 0x18cc38781450e12)) (q (w 0xa04309842902d6 0xa7412885f10536 0x92c34187f303ce 0x1edc03a8092828b) (w 0x514096812b00c6 0x5ac37f8633122e 0x6e430985f102f2 0xa6c14e828104a2)))) (q (q (q (w 0x1a0c3f981e70852 0x58457841458496 0x5ec30981750c66 0x51437f8b3b0b9a) (w 0x92e140827282c3 0x1340278a75002e 0x18cc57c81610f6e 0x17340bd861302ea)) (q (w 0x5860a286ff1676 0x5c3f4813d13e5 0x58c0b38125003a 0x184c319816101b2) (w 0x1bfc0bd8b3b02ea 0x264a0b0c1450b9a 0xac00b828113c6 0x27c419087090af6))) (w 0x253c572870d088e 0x1c0c36683f307d6 0x2c4c13502c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119309226336310),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,117660227911766),(13,507950),(16,6973684503214254375056),(19,6973707030560253272199),(21,16644497536),(24,70376932360254),(25,87421711663243),(26,136128234229114510654125435729395507666950),(29,16241279009),(31,53198934853679317580349574),(33,5050916749743495842771508758438082),(34,1026942225639629000),(37,586846450401634976841080094856),(40,579425459516329135913662243016),(41,10603716638),(43,73147502307052189104947339),(44,129207784546474),(45,68727060938811),(46,1089972276974198898),(47,1089999761274945598),(48,8117486230120816607376),(51,9187505493131415617730),(57,936862535235281035),(65,113260302041231),(66,963870386419859607),(68,8892344072755134087344),(69,1085491217536639129),(70,114910240563337),(71,599218596243343325744944259186),(74,927828394320977935),(75,8929070911222122463402),(80,119311374639250),(84,133056410042454),(88,9003105606939358675099),(90,1008910232930467870),(91,133049564938337),(92,129207784521837),(95,815238954265763984),(98,133049497796670),(102,74962034905761082764812440),(106,1008923972597653593),(109,123709823844433),(111,114363102224523),(113,133049564938353),(115,4169428079254035374094),(117,824246153117778006),(119,1062978719843991756),(121,125356406628520),(135,7584211006),(138,1085491218274975889),(143,963870386419859479),(151,8412557569709195903132),(153,925807),(155,1094503916161794094),(156,9150418326558371807384),(157,74959230550247482564509726),(161,12215107647),(162,117657475661857),(163,121508719665298),(164,1499264),(168,123708816728209),(171,279240771163602966),(172,279240771163602958),(173,279240771163570190),(174,279240221072211982),(176,123159664312353),(180,932332544376094855),(192,2170465435547780508135207559380998),(193,11289920815357093109778),(194,8892326058356624605360),(195,711652313672663073),(196,873792345753075846),(197,873796744135131270),(198,124804368777350),(199,2914864812663677116438),(200,873791246241448070),(201,873797843311214726),(205,13087703208),(211,842270998262947987),(212,100066833784966),(213,126456052383911),(214,711654513233231905),(215,4464630029828477083673),(216,8486213928416270622745),(224,85770228949019),(225,252231819058208790),(226,1085495068646301872),(228,1049409090042626104),(230,12483649674),(231,15704875146),(232,128655344099466),(233,9150593984536695742522),(237,2914864813214439653390),(241,9187505493131415535773),(245,1085494517682217105),(247,131956832059503),(249,4464630033127280664598),(250,70730646787499302584705038),(251,576527830096666686),(254,8892393618398818992328),(255,6862873421734660751393),(258,136905037275306),(259,12282306705),(261,851282596369686674),(262,1089973376620331187),(263,1089971177462849682),(264,4612231017210325721117),(268,1058470171206344843),(271,12550848575),(274,117660026019926),(280,316950433269082905423695798354),(285,16711647413),(287,7896048723000072126550),(289,1859799),(293,102815746990234),(301,8486466127797655748697),(302,549472143847866410),(303,9187505493132220924098),(304,75264524628598619060584605),(305,549471593488007194),(306,1094506661450473502),(309,16174735406),(316,6862891391048831197206),(317,963872037365252182),(318,16644964481),(323,516155),(324,8154023897061214609437),(325,409860003831472142),(336,2028466290842674116885172300431366),(343,4722929499351238410332),(344,14794739153262386675778),(345,8634112167668653965374),(357,12550865077),(360,1085496717980852429),(361,118208171483271),(363,68010047157495888950247560),(367,1035945575865450695),(368,1035941177416278150),(369,309521584070648515997811310680),(370,6789163014883785252999),(371,117660160811094),(373,1080980472493310064),(377,1058448728715944075),(382,8597178146578054185105),(384,842274296663621662),(385,4058765631409378418702),(386,6715263404610951700495),(387,62871780089971773629202519),(389,8486511180284925698087),(391,113263389532298),(392,1053956125748215946),(393,75264044999737504878420162),(396,4888640139939974756698420328022192),(399,37783433386475137605541914),(405,8265069165717538734161),(406,3948067152569081397327),(407,596757829656280904789178687636),(408,581008337698078734),(409,34231393776213283936952025126235529238),(410,414381199000559647),(411,1008893188151312417),(414,1049465171377447046),(419,132506722107537),(420,100063947743286),(421,873801694353547418),(425,6789199049178161004692),(426,132506252288153),(427,599210131844018523490386542652),(428,9150598488137800417432),(431,121509860958346),(433,563016481593065532),(434,8412670175645416308881),(438,102816686669981),(439,68917073725759463754014865),(440,131957100691567),(441,67706487482974628923842591),(443,1089999766509469807),(449,102265051635847),(450,103366643851434),(452,3579064714900315496473),(453,8892389116998885998797),(454,47153715432770366409023521),(455,117661972979858),(456,133055135768722),(457,133055269986450),(464,16711590045),(465,8855274888140710928435),(466,134706416558269),(468,563013182924111934),(471,562999986166915101),(472,1917051),(473,14832705692),(474,48384350765078),(475,48384350666774),(476,47834259308566),(477,15033663581),(479,8855495607955443761286),(488,1058460275534192779),(489,1058459725644046478),(492,136901412306998),(493,8412692696941886718105),(497,9187505488733100589209),(499,576514084792107040),(502,16711549081),(506,1026942225639678146),(508,1117015867454570648),(510,100067639099446),(511,614080524921291509471438888992),(512,2596420805395865422849153186390041),(513,1121528813466951794),(514,549489738181656602),(515,15101141148),(516,581014385213390874),(520,8264843986837359870045),(525,15034196169),(526,15034196124),(527,9150593984536293736537),(529,4243188036150737166358),(530,57128607994349595879719047),(531,549501283456376894),(532,16711549097),(533,1080977169931051089),(534,118211392823431),(535,72846193360510446021918877),(536,463918595744325646),(537,3210012709596625575950),(538,70376932360251),(540,8892019777293851410572),(541,132505983885488),(542,576514084792041504),(543,576514084523606048),(545,38992100915651085727359055),(552,1982587),(553,12416393270),(554,4501523500931586908202),(555,576519582283063358),(556,2287607951916737445905),(557,16242262243),(558,15705358563),(559,126457662529626),(560,544999333096251417),(561,14905523218638552064018),(565,136355885326525),(567,1062978719844016334),(568,8744783633163631526082),(576,74962293182703810289180872),(577,16242229475),(578,102816686415900),(579,711654511353274393),(580,6715177846115918069792),(584,9187564041576979701936),(586,1117024664621465768),(587,1080992019110232232),(588,1117020816129196200),(589,1117024664621293736),(590,616566986015765833424005963970),(591,614090803336724210853124178064),(592,126454441304094),(603,132506990280873),(604,6715331001493094449206),(605,9150670556728430821544),(606,102815008792726),(607,15436046438),(609,72846414752964527391187113),(610,8855148809893817745441),(615,128658297176175),(621,113258355630158),(622,1058460275534569670),(623,118208171556999),(624,4169243410226689130510),(625,1035951073422860384),(626,563017031214809150),(635,914291202865094670),(637,517963990832963606),(639,414381199000559645),(640,599227661047023988480561299506),(641,4280162600086766542898),(642,1085497266461343889),(646,1008893188419747873),(648,3800421136337515962385),(649,132506722099345),(651,136355885498548),(652,596757225045801650684908077250),(653,711649014735487006),(666,102815008792718),(667,123709555286161),(668,70728027219216661935603818),(677,16242262139),(678,4280162589091381600311),(681,111611101716619),(682,44131105699797611298676765),(685,644073574545883183),(689,73450877491616360816525446),(692,133052987932786),(694,70376126898235),(696,968376734893449369),(697,1022419930287661190),(703,529886094697067172393545629722),(704,14351864145614343323654),(705,64684468140353189407072273),(706,680106771759169623),(707,1094504467595583674),(708,8006850784632133828641),(711,3318037),(712,1035908187906162790),(713,87421510426771),(714,3186995),(715,711654512695975969),(716,1089951383434608754),(717,98967322066972),(718,1080944184179867760),(719,702641815480746012),(720,8486430085806564032559),(721,648585972816289823),(722,8892357580805304344770),(723,9150512881256066572303),(724,1116972981198831736),(725,34760565381070958293868591),(726,1094487969752801310),(727,3210089283435748392991),(728,1026924630164873355),(729,1053922586415644778),(730,12080971866),(731,391843406298734618),(732,16107962497),(734,1116996623987441784),(735,9150666047630171045977),(736,2040035),(737,995412625906122888),(752,1089975026223218802),(754,684627416971264024),(763,549505682375450686),(771,1859767),(780,8412728721890614984857),(787,10604208158),(803,1085496168560730313),(804,995414277253963912),(805,8264843959342521901081),(806,12416393279),(807,102266662355002),(808,414381198463688735),(809,927821796849270862),(810,9150666027836814590096),(811,56524071171448703609356424),(812,129758144512186),(813,129207784038539),(814,1085492866602901675),(815,1117025762320228430),(817,563003285842886688),(818,396364600662482975),(819,123708951339206),(820,4243165518152532975642),(821,15101239507),(822,12080971900),(824,557138306461838821665126088838),(826,563016481593212990),(827,4501523517975896342554),(829,265729972281516054),(831,7895782993026850930750),(832,828754701017391134),(834,126457662529583),(835,12282405021),(837,1085496716705276043),(838,614090803520939407124495532062),(846,16712081577),(857,576523981604741182),(861,70376462598203),(869,544988887132012576),(871,133055739748507),(896,576529479162880062),(905,3948017612972643278877),(928,581900130447714822408081891462),(945,7379494858986439647366),(946,113813011112078),(947,16108011631),(948,1121528812259319953),(949,9150621011629736509529),(950,8671005660219488985293),(951,8264979067335235330075),(952,16175112400),(953,265742616665235481),(954,1035930175721955355),(955,70377133686843),(956,576527830096863294),(957,1094478076094881962),(958,846779545692659851),(959,33249260347934903160397866),(960,10671513742),(961,846779546229530771),(962,87421443227783),(963,8892357587952868188354),(964,8855401009271242760281),(965,15704998011),(966,7600878300365559554063),(968,55616786497414924738887814),(969,391843406298734606),(973,7637848342013284106256),(974,8965991420966902775942),(975,102265185591326),(976,7969961829221803409543),(977,100067437764751),(978,4722929486155286315037),(979,103914385932346),(980,62266542610543404246097942),(981,39881018436209064592321521976013946942),(982,132506252411087),(983,118208171548814),(984,118208171557017),(985,6309281903255759478798),(986,716157013415608374),(987,963850593868234838),(988,8855279415932480438384),(989,16174743721),(990,132506252411081),(991,396364600662482969),(992,1523835),(993,80273610948698),(994,707150362641645626),(995,12483649695),(997,80273610948732),(998,1008886590141939808),(999,837749804301860922),(1000,1040449725382910154),(1002,67705712620638843091812430),(1003,102816283861146),(1004,4612167953620597694493),(1005,8053899350),(1006,8412728724089973891266),(1007,43434870185999),(1008,5050919227134362721644771410378929),(1009,129207784136843),(1010,3800425643785434095641),(1011,819735405792378934),(1013,9150593984536427307062),(1014,113810125045899),(1015,113812004135051),(1016,6899798441129537486876),(1017,117659825143894),(1018,579403090403642558215566393375),(1019,102815008759955),(1020,113810125070475),(1021,16644833409),(1022,842260551895662682),(1023,15101239504),(1024,131957167767722),(1025,125356406562984),(1026,86870076629022),(1027,8892357587952868016281),(1028,123157383282784),(1029,7674777888648294695046),(1030,1035945575462789254),(1031,68917073707744516361486534),(1032,131956831969391),(1033,113810125045905),(1034,2287607951916737413137),(1035,1013410532143865992),(1036,1040418383730794526),(1038,1035941174596984862),(1039,1035891143059628115),(1040,995407124186488863),(1042,837749804301860987),(1044,33249260316405857410867214),(1045,9150670557827942449320),(1046,4612231007314721300512),(1047,9150427321111833264248),(1048,16108044399),(1049,131953610055734),(1050,128657893744736),(1051,1117015867252736089),(1052,131953476305025),(1053,3210012722792375828505),(1054,98967322083358),(1056,136905305301121),(1057,8929233021562488823895),(1058,1035941176476033082),(1059,1116979576859156510),(1060,517946946456313882),(1061,463901001410535438),(1062,1089933784067055643),(1063,1085496165473321129),(1064,133053323354226),(1066,8892344074954157342896),(1067,131955220668463),(1068,1035927975893524519),(1069,7416487435122425118868),(1070,73450951463264434129584322),(1071,4722929486155488034848),(1072,73145841771272746547019790),(1073,133055269265494),(1074,4243030392569378160662),(1075,102815008735379),(1076,103916332589212),(1078,563010433071145022),(1079,113812742193233),(1080,15906717900),(1082,7651246166),(1083,72846193301955953345216706),(1084,102816753819802),(1085,3947882487389488463886),(1087,576527830096527407),(1088,132506856521904),(1089,37783433386478436409335834),(1090,576527827814826031),(1091,963853891463290969),(1092,98967321796723),(1093,132507057660085),(1094,87421443252359),(1095,936862532081139847),(1096,684626314707836961),(1097,4464503913093844484121),(1099,1117021362931564587),(1100,265742617940377622),(1101,252231819058208793),(1102,3800308533151081553942),(1103,73147612721771263568625711),(1105,8928940288138948984946),(1106,968361341193633816),(1107,113810125013127),(1108,544965794837291033),(1109,68916704763853643288092819),(1110,517946396499173398),(1113,68917073748277462763585693),(1114,102816283877533),(1115,1085497268072218825),(1116,123709555024025),(1117,118210050646163),(1120,1085491220020134095),(1121,896269658066968598),(1122,113810125037703),(1125,932336942758183047),(1126,851272699154243614),(1128,8412710712439907877058),(1129,74962293209726508034818248),(1130,8412728726839155589314),(1132,9187505493132019597506),(1133,10469777501),(1134,4612235524110098907218),(1135,8412728725739174199490),(1137,544983389170819097),(1139,33248374904215516744073233),(1140,995412079573180603),(1141,544999333096521784),(1142,833200019615399958),(1146,86869069840414),(1148,8264857502583775559738),(1149,1085491219147604166),(1150,127008626122806),(1153,1482928),(1155,62871522033746114272919691),(1157,1116996073896181912),(1158,8892357587952331268290),(1159,87421510361227),(1162,15101264077),(1163,1117016417008984216),(1165,1085466478122352670),(1167,133053121708095),(1169,113812742332555),(1170,8892344068353730928655),(1171,15772459194),(1172,9187564041576979857602),(1174,562999985160208413),(1175,69521130771167260737863874),(1177,1053956675907190982),(1178,819734300642762767),(1179,131953878589552),(1181,123709823754385),(1183,3357699267022003896351),(1186,132506990739625),(1187,851280396406726710),(1188,1121528813870252208),(1189,4501442453732627988506),(1191,8412728726838417309849),(1192,8892384613399460028624),(1195,896316391606640786),(1196,562999986703556637),(1197,386280816944244037240253308944),(1198,114363102093451),(1199,6198795138680744058911),(1200,900821639964467334),(1201,936862535235395729),(1202,4612231007314720849945),(1205,136901614092318),(1208,990879339733221515),(1209,127004197142558),(1210,1089975025887764626),(1211,114363102478471),(1212,136905372811433),(1214,12349415569),(1215,1491007),(1216,4766935778193287541307972288839874),(1217,16711647385),(1218,1058470171071824010),(1220,1085496168627699915),(1221,73146911988722182323912850),(1222,819723858168487990),(1223,8929066404872709161106),(1224,7896026202252887867535),(1225,12550865053),(1226,102816686710960),(1227,4612231017210728382493),(1229,15704875163),(1231,136351522816120),(1232,100065759191064),(1233,1053945129088532618),(1235,6863008500583537827867),(1236,8412728729037172129949),(1237,15704875151),(1238,136904902647914),(1239,12080971822),(1240,8744783628215627874498),(1241,123709823770769),(1242,508960090381475872),(1243,132506990731433),(1244,11812544665),(1245,16174940329),(1246,936862535436583047),(1247,132506252443855),(1248,4722911482202070376473),(1251,16174776489),(1252,136901748301977),(1254,62871669684262096637902986),(1255,4722803382617142657056),(1256,355810211233259542),(1257,8671005660219421343883),(1260,11342651537),(1262,118208171581587),(1263,16174743697),(1264,1013422628717961364),(1268,1085467577835462710),(1269,698105774689484831),(1271,1058449279075721355),(1272,8892357587952868163778),(1273,12617965721),(1274,1085495068377850032),(1275,13960339651),(1276,12617949337),(1277,8412728728488221728962),(1278,126456051916854),(1280,819754100107386934),(1281,16174776465),(1285,8486479672687237652682),(1287,8929070911221921120426),(1288,113810125013137),(1290,68917073743778261719703746),(1292,12147990681),(1293,716156463526002742),(1294,12349513885),(1296,851283146125410358),(1297,103366643761299),(1298,66498447057536491931697290),(1301,562982392370028573),(1303,67707778714526292569571424),(1304,4612231017210728341529),(1305,1058470170803519626),(1306,83570467921944),(1308,72543814313632103021019278),(1309,977344347165614102),(1310,4612231017210392829981),(1311,963870386017198219),(1312,1094478076094881946),(1313,1089950282781990928),(1314,68917073748281311054282909),(1315,8412728726288862822557),(1319,1040445877024710791),(1322,968354193495605311),(1323,15772459214),(1324,123709555376284),(1325,117659958689855),(1327,16107135088),(1330,16175112368),(1331,1035941172315086919),(1333,1089988765688963158),(1334,8412728726838685819080),(1336,69518990574998207399870495),(1337,98967322034200),(1338,100615985512601),(1342,1117025760575815797),(1344,12617965749),(1347,15235186856),(1349,1090003059340124272),(1354,851249057170874460),(1356,128654941421674),(1359,113261778632782),(1360,8486430115490425069607),(1361,549472143847800858),(1362,128658296397871),(1363,85765866643483),(1364,481917598943272974),(1366,131953476305008),(1367,4243188036150669549590),(1368,4243188036150669795353),(1371,963853886832238615),(1372,8633913996085943459883),(1374,47153494062834282639663137),(1375,702645114417979425),(1376,711654509138894875),(1381,128649974784093),(1383,126455918166118),(1384,1085495067438088337),(1385,3579078225698190778397),(1386,1049464069583937707),(1387,6309281903255759478822),(1388,36573806464468972835561497),(1389,87421510344839),(1393,128656685785135),(1396,6862891410292029530143),(1399,73147907869675892494745656),(1401,106665178554525),(1402,117655999504470),(1404,87421711753363),(1407,14362304598),(1408,132506856513705),(1409,87421711687819),(1410,1085497267669303441),(1413,1085496716705767594),(1414,123709555335313),(1415,8412728726287990104209),(1416,963872037163704406),(1418,12483690652),(1419,963874235381686358),(1420,9664684048),(1423,68917073730263064254103705),(1424,8412728728487684751513),(1425,16308289622),(1430,1121513967577268310),(1431,15368953979),(1432,12214820918),(1434,102264782938136),(1435,102266796204086),(1436,711654513232846881),(1438,98967321968656),(1439,6641584557044945133601),(1441,16711491729),(1444,16174735529),(1445,8486186877131357364311),(1446,7600761203479598972961),(1448,8855139800492855271457),(1449,846779545692659869),(1453,103915124400218),(1456,16107626607),(1459,102262903136283),(1460,1053944575707963435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28642c488b90fe5 0x2214374458982c2 0xa644fc8b108d07 0x1fcc12882e48d9b) (w 0x205c00b86cd04fe 0x18cc06c8167003a 0x17342c4861302da 0x14d22c4c161028a)) (q (w 0xa6229ac12515b6 0x14d400b868704f6 0x5dc30981710c66 0x5142e685890be2) (w 0x2c5c123802684f7 0x5c075816704f6 0x5c430986330a6a 0xc2c485f102ee))) (q (q (w 0x1c22013c1450b9a 0x522112cb49044a 0x22c123c52304fa 0x5b40bb86330be2) (w 0x17341128b170c26 0xa62112c161028a 0x18ca112c22505ce 0x5dc0b8861316a6)) (q (w 0x95412785f11006 0x5c0a285cd0e06 0xa6c14c81b3044a 0x1fdc3be87b684f7) (w 0x9ca173c017004e 0x18cc0b68613047e 0x1c0c485880305ce 0x5c01381450b9a)))) (q (q (q (w 0xa6c14c81b3044a 0x2fc078427b84f6 0x5c411f863302c6 0x9342c185f10c26) (w 0x5142e6829904f6 0x8fe1128017004e 0x1ec37e85470d05 0xfcc096827d02ca)) (q (w 0x22e43db867903d2 0x18cc2f887f71372 0x1fcc387816d02ee 0x8fc140827f0c26) (w 0x17341128017043e 0x9e0138161028a 0x5161aa89a9100d 0x92a0b0ca75002d))) (q (q (w 0x59406c87b7009e 0x5860b087f702c6 0x3ac4f982490849 0x48c09080170f6e) (w 0x264a075c161024a 0x123c27a416184a2 0x8fe13f87f2844b 0x296c124c6b30df9)) (q (w 0x924385427b8e16 0x133452d80308493 0x2bfc38785770cf2 0x1c2423a84ee85cf) (w 0x1c32212c48305ce 0x9bc28f81f10a02 0x120c226870b094a 0x113600b886308b6))))) (q (q (q (q (w 0x20dc280c24111d5 0x10543098a190be2 0x1a0a29ac5330dfe 0x14d421e458386ce) (w 0x29ac2ba85830dfe 0xd14431870f004e 0x1a5c22684250fb6 0xb9c384867914b6)) (q (w 0x1fca212c48308da 0x109450784a5136e 0x116c24182e70e12 0x15d42ac4425802e) (w 0x147c25a870d14d6 0x109413b823f136e 0x120c1738709002e 0x1a0a212c8630e1e))) (q (q (w 0x1bf2226c67914b6 0x1bfc1a2802710be 0x1c24226870f06ce 0x11363858af505ce) (w 0x19e437484d904f5 0x11f43d1834088b7 0x4ac3a0833e8a6b 0x8045118271094e)) (q (w 0x86429a82dd0f6e 0x144c0f487f3047e 0x1c2427a84ef084a 0x1c14383801705ce) (w 0x19e413d84d709a6 0xc210cc45b089a 0x11fc577427b89a6 0xa5c11b848b0e1a)))) (q (q (q (w 0x1c2410c848f047e 0x1e0a245c01705ce 0x14d652787b70402 0x160e00b88790531) (w 0x14d42c181130afd 0x19e401384ab061a 0x7b424787f3047e 0x116c10c848b09d2)) (q (w 0x1c2452d8425089a 0x1c1a10cc01705ce 0x296c431821904f6 0x135c12442198cf2) (w 0x19e452d82190e0a 0x1a7411f8b2c8433 0x1c3c11fc5750e1a 0xb9c38480170432))) (q (q (w 0x9c44cd826e8433 0x10962a2827a8493 0x19fa226c4d70efd 0xb9c3848017047e) (w 0x1a5c26b828d0e1e 0x5e33c82191646 0x1a3a10cc8050c85 0x14211fc287043e)) (q (w 0xcea028c92f062e 0x128c49742e7862e 0x1194156845d11a6 0x200a22dc2430b82) (w 0x6ce14d82990366 0xc222ec5790f49 0xc840a6448b89aa 0x1120a6ca25088e)))))) (q (q (q (q (q (w 0xcfc1a0848f85da 0x111c24784488a6b 0x9f2247c33f0682 0x1bd22bfc44907be) (w 0x147c3a28a0b0fca 0xf2438485230d4a 0xc5c1f985fd0afe 0x112439b86dd11b2)) (q (w 0x1ca41a2827d088e 0x160e13b8aa28aff 0x16263a984130c39 0x27e223bc477095d) (w 0x1b02257c12f04fe 0x262a2e6c71b023a 0xc20e5c2f30396 0x19442541438286))) (q (q (w 0x184e2bb87788be3 0x10a1e7c3cf0f7d 0xf2c1f340438982 0x2a606880a88cf3) (w 0x1d6a1bbc3770061 0x15dc2ba87550806 0x15a60f485688cff 0xa62054c0a90e8d)) (q (w 0x8540d94097812e 0xbec46846838532 0x52217dc1070216 0xfd40c246978abe) (w 0x1b363b38030830b 0x18ec39281730bf1 0x180c2a185fe8dd3 0x26a40a8825e8dfb)))) (q (q (q (w 0x10ac195872884bf 0xace3c582b28657 0x116a215c9f70d91 0xc241ae887708f6) (w 0x116e15c82bf05a2 0x11ee3ee89bd1301 0x1bfe2b2814912fd 0xc541a047038062)) (q (w 0x136c37a470d8686 0x1d062ba866c89b7 0x19fc3ae474f933e 0x101c343874e8cff) (w 0x1eb42238a0b008a 0x5243fd83670ee2 0x91c29785230a5a 0x5263fd81488ec3))) (q (q (w 0x91e1238b490ec1 0xac3b0c5750df1 0x91e12386fb0a46 0x16f613f87410b79) (w 0x2a023a0c3670ee1 0x10c23bec74f0b7a 0xf2c3a8477f868a 0x1e3e23488028f07)) (q (w 0xa52039c0731015 0xe2a3cac1e704a2 0x4b43f8438b857e 0x124615e84908f2f) (w 0x21ea226c28d0899 0x15f40154799850e 0x61653281848f4b 0x234a3dfc77112a1))))) (q (q (q (q (w 0x27dc49747c98ee2 0x1ea60aa87a88fa7 0x12023f4c28f02ad 0x6ec26144818572) (w 0xa4614888148987 0x116a02ac05500ad 0xc03940578582 0x10060b9840080e7)) (q (w 0x72a0c7c28f031d 0x15d41ab41cb8016 0xd5e004847a851f 0x116e1b48079067d) (w 0x1e9223dc84104f9 0xb0424045338a66 0xabe2ba82ae8903 0x1a147c451051d))) (q (q (w 0x152a3d2c251049a 0x26ac0b247f18a3a 0x1b442a886da8fe7 0xbe041802e8aa3) (w 0xcfa041ca190365 0x77a3b2c7651362 0x9143a7480580da 0x15ec2ec480b8532)) (q (w 0x15d4390457b8bba 0x15d42ee48178e3e 0x240c3a7481b8bbe 0x9f410381ed1047) (w 0x9ac036881a840f 0x15ea413c207048e 0x159410388270fbe 0xaa103c02b048e)))) (q (q (q (w 0x240c5a4857b8e9e 0x1c4c3a947df83da 0x1f643a847138c4a 0x1c4e38985750c46) (w 0x209e36285750d8d 0x4640e085750c45 0x16243894119902e 0x1626064815c8383)) (q (w 0x8d2010c2330041 0x22c10c80210b12 0x15943ef82070292 0x1d3c4058217048a) (w 0x2d243be88270232 0x70441340218056 0x13ac194846e8117 0x101c010852f06b2))) (q (q (w 0x209c554808b0292 0x81c3a7890303c2 0xac40b8b490efa 0x86303824704d6) (w 0x2d2401086870af5 0x86291802b04fa 0x1d2c015c06d01cd 0x22e2bb85df0e1e)) (q (w 0x52639785490d6d 0xf34443840f0be5 0x7061d6843f087a 0x81e59c864b0be9) (w 0x13ba119c9650c85 0x130423784f315aa 0x151c355423580b2 0x18dc1198644848b))))))) (q (q (q (q (q (q (w 0x1ac2119c5e30c6a 0x91e31886eb023a 0x18d432285470285 0x1c442a3872e8287) (w 0x68c122885884d7 0x13543a44245897e 0x149c22843cd8df2 0x13ce50c850c887b)) (q (w 0x1e3c259457b866e 0x29b458645898956 0x181e203836908b6 0x1462325c4d30869) (w 0x5a28cc39f07ea 0x740b346878042 0x15242ef471381b2 0x1524312477d8b8e))) (q (q (w 0x147422845498c1a 0x202e010890a8fbf 0x97a41fc81d0061 0x4ea12fc1e306ea) (w 0xdba09dc6410816 0x5460a888df11aa 0x8621b7c1f91259 0x99427243758806)) (q (w 0x133435942658c7e 0x18d42bb80530c52 0x18fc32285250c82 0x149428f813a89cb) (w 0x14ac1ac413b8c8a 0xc426c863106ce 0xa6c48d801b049a 0x13d2314c0530532)))) (q (q (q (w 0x14ac00b41c98392 0x4ec13b862889eb 0x189c272851f0432 0xabc25a87c88277) (w 0x190c54a829a855f 0x6c492884a8c53 0x14c31481e1055e 0x191409d863b0816)) (q (w 0x1a3431586410c86 0x190c09d85e30482 0x18ac32088470432 0x18a60298778855f) (w 0x1a364fc891b0535 0x9fc48d89b91079 0xabc314863f0d1a 0x18d431382110c5a))) (q (q (w 0x18ec4d486050c8a 0x18bc10c86430276 0xabe01086410c72 0x189c02986130c7d) (w 0x184e09d863b0c8a 0x18b434e896b0601 0x1484319838709fe 0x26a430286350816)) (q (w 0xabc32086390c5e 0xc0628e82af8c26 0xdd43138053107d 0xdd609d82af09f2) (w 0xd9c3ff84710f91 0x4ec317863906ea 0x191415782650602 0x1cca09dc0530c4e))))) (q (q (q (q (w 0x15542cf42658992 0x3c009862f0603 0x93414a43758012 0xbd4276849688e3) (w 0x101608b8404892f 0x1ad408b8ac10c19 0x7a411244c9954e 0x13fe4d38698844b)) (q (w 0x9e210fc021043d 0x6942394555850e 0x12ca0d2c561059e 0x6ca167c2ad0552) (w 0x181613882730406 0x10a309c24f0595 0x15e42ab4043857e 0x1afc22786bc8c53))) (q (q (w 0x1a3612184b2889f 0x11ca399c4d90ce9 0x2902239c1a309ae 0x9fc3bd477984fe) (w 0xcd61c383348ef7 0x140e28781f90a05 0x1ffa41fc5470bed 0xe64084484186d2)) (q (w 0x126417c87ac8733 0x1a431f42f9892a 0xc5c4bb44958bb2 0x944474853863a) (w 0xe661ce839890bf 0x218e2f985470c05 0x37e18680df0961 0x1822435c5790ea5)))) (q (q (q (w 0x11121d4c3a9099a 0x52304c447163e 0x39407488a502fa 0x21ee10e815290e7) (w 0x2c2a43ec3df0891 0x2d2c39241cd839a 0x223e28f81d2910f 0x1cb244ac521002d)) (q (w 0x228634d85f51126 0xdda27ac0d109e9 0x114401081cb00f6 0xcec251847c86ef) (w 0xcee24682d5116e 0x203a251cb0b058a 0x128c32387bf08f2 0x1d1c1b387ff088e))) (q (q (w 0x14d403287a31096 0x1ce41b387ad088e 0x191e35381e10dbe 0x247a22bc6ff08ad) (w 0x2ac43347a38042 0xa623dfc021041e 0x1efc13f8867842a 0x22963d180308f7f)) (q (w 0x219c10748af88a2 0x212c054486792ea 0x8435387a302b6 0x17fa054c1e500d2) (w 0xa7411b88511136 0x1a9c05487550ad2 0x1a242ed803b0042 0x8043df864103e2)))))) (q (q (q (q (q (w 0x23e428808e8153 0x32c3d188ed00b9 0x23c01086a70bfe 0x2ac10080a70152) (w 0x219c3df864103e2 0x135c43a405d8042 0xa644be85e0811f 0xec22c40a990a2)) (q (w 0x1a243d180a90bb6 0xa04041826c88b3 0x9b4426862084db 0x17422c81130e72) (w 0x228c2ba837680bb 0x1e8c0b181650eba 0x494428865686ef 0x16644518167003a))) (q (q (w 0x1fdc3ad8377025a 0xb9202ec05d0c82 0x5921bbc5e110a2 0x16643a3812d0be2) (w 0x1fdc0f083770a3e 0x1a9c34483ed0532 0x17412a89c90042 0x1d1c3b3882886ef)) (q (w 0x7842f0869d0a3e 0x8435383ed0532 0xddc320806904aa 0x1a2402e80a90bb6) (w 0x1d5426688ae80bb 0x8ec0d940a98d12 0x1d5407180a88477 0x38e1408a028153)))) (q (q (q (w 0x1cac047884307cd 0x1a2402e8451114a 0x23c207875c811f 0x23ea047c71d0e56) (w 0xd6445b82d5094e 0x26ac3a3823b0a56 0x191c032884b04fe 0x61429a81e10ad2)) (q (w 0x1ce41b384470892 0x8435386890dbe 0x23a02ec0a900ba 0x114444f805d0076) (w 0x1caa02ec6890f46 0x174047c0b70cfe 0x2a61f988b880bb 0x1904034803b0515))) (q (q (w 0x22205bc5db0e3a 0xd9c3d687c70c8e 0x133426c87550dee 0x1b0c05b80210dbe) (w 0x23c018868900ba 0x221205bc4510f46 0x2182145c4510f46 0xec29a806500f2)) (q (w 0x1bdc1b48b0d1366 0x1a2439c80b70516 0x23c38e805d0d86 0x147c33c875a80bb) (w 0x103c45284d70e8e 0x1c7422886890eba 0xec02e872b011e 0x135c29587468077))))) (q (q (q (q (w 0x1a2401d870b115e 0x133402d403b811e 0x17604487ac80b7 0x1122044c855088d) (w 0xd9c247408f8a6a 0xa2e0c2842e816f 0xea16ac1711029 0x87c2f543778a4e)) (q (w 0x68c3cc421f850e 0x149c37e8030850f 0x87c30086030aea 0x123e26b801a88b3) (w 0x14842fc821f08b2 0x149401d421f8a56 0xb4c4ee85e488b3 0x147401d45699606))) (q (q (w 0x179c2be864a8b33 0x14843f186010bf6 0x4b42f585f50486 0x180a2bec07102ca) (w 0x2cd42be45db8af2 0x17940388165025a 0x28d42fe457d85a6 0x212401d45e19406)) (q (w 0x179c44285ee8be3 0x39459a816700f2 0x268459c857d1176 0x15f62fa85db0042) (w 0x1ae2e2806b0d29 0x1cb22edc5db0be9 0x179e32185dd02ea 0x1c942e885110dd9)))) (q (q (q (w 0x1952288c32b0cfa 0xc2c45045ff8042 0x17f406786a48c43 0xa743f082988c83) (w 0xfcc12a840309f2 0xfcc222886b0e4e 0x5a323c86b0e4e 0x68c2908899019e)) (q (w 0x191c28f85fb0e86 0x84351840303f2 0x191e3a6886b0e4e 0x191c44b857516d1) (w 0x26b416546478d7e 0x15d43a8869d1532 0x191e3a686470ea6 0x191e32385770ea5))) (q (q (w 0x71c35b857916d1 0x9404046558c8e 0x58c0b28a3f0103 0x15d4371467d8042) (w 0x65c3a7467f8dce 0xc8c0fe46898332 0x1a2446a890d0f0e 0xf741eb827d0cfe)) (q (w 0x9fc1c243d787be 0x7a4261829c870b 0x110413e83850e9e 0x33c27d85b48987) (w 0x100c34e89e914e6 0x14426d46a78042 0x1d140108017065a 0x15dc38d86dd0c8e)))))))) (q (q (q (q (q (q (q (w 0x10dc2bb857f0a3e 0xf5c26183ef0882 0x1f4c26d432d837e 0xcb428f87590116) (w 0x20e40cb81e7008a 0x5c1e4829d0d4e 0xfbc1f984410042 0x22e0df83d70986)) (q (w 0x22c0df853f0985 0x22e0df84c30c26 0x9f43a781e9109d 0x33c44e8ace865b) (w 0x159453983fd0a3e 0x1b9a261c3f30042 0xd6c18982eb0aee 0xfa41f784db088e))) (q (q (w 0xcb412984c286b7 0xf5c00b8385046e 0x1c821f4c1bf0042 0x177c03683510606) (w 0x1c6a1f7c5610aee 0x176403685610606 0x79c1ad83ef0afe 0xc0e21b8839032e)) (q (w 0x2b3c3f289bf153d 0x1a744f48a730a3e 0xf2432383f30606 0xf5c00b808b070a) (w 0xfa414e81bf0042 0x9f40f4874e8117 0xe141f4829d0116 0x1d8437d408b837e)))) (q (q (q (w 0x7a4427829c8607 0xe161c2874e86b7 0x93c1fe85ab159d 0x125c22443d78042) (w 0xa6414e83a50a82 0xfa406d843087d3 0x9fc59e8acf00da 0x13e41eb829913be)) (q (w 0x184c54f40db8806 0xd6c1c2851f01b6 0x22c3d68647037e 0x842de809681b7) (w 0x25c0f484b6812f 0x245443885210a4e 0x6fc01080db002e 0x6dc2a040978116))) (q (q (w 0xa7414c83e9074a 0x36e13e851f08f6 0x8435585770d49 0x36e06d8444870b) (w 0x22c04b827d0a3a 0x7ec0d281808117 0x8b41178239047a 0x1ab435c8565019e)) (q (w 0x1dfa04bc1a3038e 0x171c358844b00da 0xfcc4ef87ad07d2 0x1a7404b85eb04aa) (w 0x1af4413840309f2 0x147c2278895038e 0x209c2bb86c10806 0x840458ab916d2))))) (q (q (q (q (w 0x19b2045c647038e 0x184c04bc8090af2 0x19542dc87fb0d3a 0x15dc36e408b8116) (w 0x15dc31f41818dce 0x32c10f41a58c8a 0x1d2a11cc11f038f 0x180211ec7250af2)) (q (w 0x25a1d2c6030aea 0x8c01e43ef84fe 0x4361e3810d10b6 0x1aaa225cab10e41) (w 0x113e010869b0af2 0x2b3a24bc565045d 0x27a43a7851f089a 0x22c0108215096f))) (q (q (w 0x1aa210ac1e903c2 0xa62261c6ab0aea 0x15dc3014215842a 0x85423d829889b7) (w 0x11ec14e42158536 0x1d2c2bb87448a7f 0x8428e820c8aff 0x147413e45ab842e)) (q (w 0x69411c84968c8f 0x15fc08381630346 0x83c28f80ab014e 0x6d42d582670c8e) (w 0xa4c13e83851072 0x85c0f880210a7e 0x45c3f441a5842a 0x20f42da823902d6)))) (q (q (q (w 0x58c5108a730b36 0x99c055869d07da 0x13e4106820f0502 0x85410b80210806) (w 0x85c3a74117834a 0x53224bc117042a 0x65c4dd828b06f2 0xa1400580af014e)) (q (w 0x19fc10b80210416 0x53601084c2815f 0xa7411b82390385 0x26e40a6802102aa) (w 0x9429380f08387 0x70c10c816302ca 0x2bc13382091372 0x125c10a81f10042))) (q (q (w 0x862057c117034a 0x99c05581c302c6 0x125c057820d041e 0x85c0f88021022e) (w 0x7a425b40af842a 0x22c01080af03c2 0x2be0d28215042e 0x45e35b85790d8d)) (q (w 0x9dc0f8855f04ba 0x6944bc83ee834b 0x85405785b90ff6 0x25e43fd40af8116) (w 0x70e28e87fa834b 0x157c0e184550075 0x45c22782770116 0x11520e1c1a507de)))))) (q (q (q (q (q (w 0x113411e42098abe 0x93c14b81e10a3e 0x113c04581c30ff6 0x82e41d80168387) (w 0x6960e181a5012d 0x70e4dc83ed1045 0x836010884f04ad 0x100c129820907f9)) (q (w 0x6940458021041a 0x1ac2104c21b04ee 0x11fc00b83190886 0x8444084910a42) (w 0x100c35786bf08da 0x70c0d28209104e 0x61449441c3853a 0x8e4148418594ca))) (q (q (w 0xc62104c021107a 0x2a7c09683110a42 0x77c032806d02ca 0x66c0d181770412) (w 0x28842cd8b3d14e6 0x15942b0825504a6 0x9fc140846d0042 0x22c0d281c3053a)) (q (w 0x714402830283bf 0x16f440d81a30376 0x70c14e81df029a 0x69404585650ac2) (w 0x1d2c2ba87488387 0x8262de8b0103bf 0x82434e851f159d 0x6143d6420984fe)))) (q (q (q (w 0x1af422a86a0830b 0x842af84030a3e 0x70c10482770116 0xd9c02e420d834a) (w 0x157c08c8aa280bb 0xa0c3a74215904e 0x8340ef8b01042a 0x9dc04581c30412)) (q (w 0xf5c43e80168387 0x6144a4829d153e 0x66c3a78a990806 0x240c0d283790042) (w 0x1a7419641858386 0xa6c0c28903053a 0x70e1b3833e830b 0xebc03286f105fe))) (q (q (w 0xa0c30d8aa90fb2 0x1d2c3a186bd0532 0x7840f48acf049e 0xb2c0d2851f030a) (w 0x7a4567824f10b2 0x8260c280210a3e 0x1a5417f80650385 0x182c3ec83af1552)) (q (w 0xa6413f82830d1e 0x27a4355824f10b2 0x78410481a30d46 0x840d2851f030a) (w 0x7842b2856103b2 0x1d420e1c08b030a 0x9220ecc7530aea 0x2bc0c281e90b7a))))) (q (q (q (q (w 0x158447340af8386 0x206c04581e10aca 0x8260e1818503da 0x1eb4223855b0a69) (w 0x209c104830306ce 0x70c34481d9015e 0x2be0d2818503c2 0xa9c15488fb0d91)) (q (w 0x6962bb871a830b 0x8432080cf09b5 0xa1c56741c3870a 0x76632783fd1532) (w 0x22c28f844d0afd 0x784057838504fa 0x22e057847b053a 0x2be3c0813102c9))) (q (q (w 0x3c1568a330115 0x9fc11d41318552 0xab434e84b30336 0x4c40c082a90daa) (w 0x69439041318116 0x70c51d80da8303 0x8429080170076 0x261206dc51d0302)) (q (w 0x3bc127878f001a 0x1a743d6891507d2 0x100c27c851f0906 0x3bc29e849c81df) (w 0xd9c52b40ef9252 0x22c06d80ef0ee2 0x2dc18140db8262 0x206c0ee806500da)))) (q (q (q (w 0x158448181e103da 0x36c13e81990aca 0x22dc29583fa816f 0x3be06d84490ffe) (w 0xec29581af002d 0x3bc1b3885d102e 0x534045867f0042 0xea077c0db074a)) (q (w 0x3bc0ef413190ba 0x3be06d814d0346 0x33c0c0c4fb102d 0x1e1c22280170792) (w 0x5340cc867f0042 0x3bc01d80db074a 0x5340d181df0a4a 0x7b458240ef81b6))) (q (q (w 0x6be0f68114834b 0x70e27384e90111 0x13ac22482ed06b1 0x77623e852b1206) (w 0x7e4413827f04dd 0x33c115814d03e2 0x842b288df002e 0x5340cc867f0413)) (q (w 0x222c01d80db074a 0x14940e181dd094a 0x19fc12080ef0982 0x77c1d2808b033a) (w 0x36c05b814d0346 0x5340cc820881df 0xf240c042099116 0x843c38445002e))))))) (q (q (q (q (q (q (w 0x19f408980348303 0x5dc413867b0432 0xa64311827704fe 0xd1c251881b143a) (w 0x19fc1cf844111aa 0x1b841d2808b0332 0xd620580db0e76 0x60401a888b0891)) (q (w 0x19fc1048237044e 0xe940bf819d0332 0x68c0ef81a1033e 0x36c07780b7029a) (w 0x19fc0e1808b0982 0x70c0ee403581b6 0x67433f8035094a 0x5340d181df0116))) (q (q (w 0x77c22c80db016e 0x36c05b814d0346 0x240c2768358806b 0x68c0ef848d0a56) (w 0x1eca0c0c0db029a 0x6760f085650ac2 0x169c0ce84f70961 0x13bc1a283670606)) (q (w 0xd40d2818109e2 0x22c06d856101de 0x1d3c06d827d016e 0x32c16a403581b6) (w 0xe940a685650432 0xd40f481151036 0x2de06d867f04fa 0xa2c1af80550509)))) (q (q (q (w 0x843c385270d1a 0x82a02ac08906ce 0xe940a680210aca 0xd40f4829d046e) (w 0x137a077c0db04fa 0x22ec02a819104d2 0x1e1c145828505e6 0x65433f81f101de)) (q (w 0x9f40f4808b032e 0x8a405b803501b6 0xa7411b814d0aca 0x36c13e803503d2) (w 0x5342b2822a80ab 0x1cfc2ba873a81df 0xa840fd80ee8303 0xe1c20483310592))) (q (q (w 0x5341d280cf0302 0x5c33e8113102e 0xa741a282370042 0x1b40cb890d072a) (w 0x2dc04483670606 0xd40f481151036 0x6840bf867f04fa 0x68c0ef85250076)) (q (w 0x14ac06d814d00aa 0x53402a81a303be 0xd40f4829b01b6 0x1d3a01ac0db04fa) (w 0x17c202ac5bd13f2 0x286413b81190b0e 0x154413814d13f2 0xd4045827d136e))))) (q (q (q (q (w 0x15613e89b70e9e 0x186445c84eb1045 0x26e205bc689129e 0x130405b40db83d2) (w 0xd4045867f00aa 0x7c338405584fa 0x1d3c126810b0222 0x253c16281a5074e)) (q (w 0x36c34480b7100e 0xd5424c838b06aa 0x36c02a808b0cfe 0x42a02ac03504fa) (w 0xf4002801f028e 0x1124324809105ee 0x260c1f688b9088a 0xd402a825507e6))) (q (q (w 0x1c842bc8710806b 0x93c111829880ab 0x1b4c2bc86e68123 0x88c34e8096816f) (w 0x93c04b40ef806a 0x24404b411584a6 0xd408a829703d2 0x219408b409181de)) (q (w 0x3be22781a30aca 0x130402b846f09dd 0x19641f78298822f 0xd408a85c1128a) (w 0x13ec02a41198116 0x11a41f185db019e 0x5c01d81170232 0xf24290851d0b82)))) (q (q (q (w 0x2dc04580210a82 0xd42278091022a 0x176a048c53d00ab 0xa6406782210216) (w 0x3ba05bc44f0192 0x2b5c10240ef806a 0x3bc4ca81e109d2 0x148401d8017016e)) (q (w 0x124c04b80910a3a 0x147c11e81a300aa 0x842b28561022a 0x15601a844f0116) (w 0x22e0fc80d11131 0x1fec01a80550b71 0x71c55b4035806a 0x159401a801a80ab))) (q (q (w 0xc12018c031006b 0x24601086951402 0x26cc16082c30841 0xd438140978c0e) (w 0x1d7c2a3871e816f 0xd4265870081df 0x45e01a8700822b 0x20f208cc0351109)) (q (w 0x10c425f414792be 0x1ac43b98610829b 0x5fe31885ef0d2a 0x86c0a9832100c1) (w 0x84430e4181843a 0x67e4818a9e833b 0x10d20d0c03503ed 0x1c042da41a5806a)))))) (q (q (q (q (q (w 0xa3454f866d09b2 0x1aea048c0350122 0x151c37d41c3806a 0x77601a85a0838f) (w 0xea0efc5290075 0x145401d41f18406 0x7ee285803a83ef 0xea101c79d0075)) (q (w 0x142401d42058a0e 0x82e27c820e8413 0x10fa106c4f90721 0xd41f3420f806a) (w 0x85e01a853a842b 0x155a10cc4f90725 0xd42ae421b806a 0x89e01a85588447))) (q (q (w 0x145a114c4f90a61 0x13e4241422b89f2 0x93e01a89c0847b 0x1aca09bc1370075) (w 0xd44e74253806a 0x99e27c86ce84bb 0x290a058c0b10075 0x13e4545427d89f2)) (q (w 0xa3627c8a7c8517 0x15b2148c0350eed 0x16b401d42a1806a 0xab601a83fe854f) (w 0xa3a160c0350801 0xd43d5428f89f2 0x8c601a82308593 0xea16ac0350665)))) (q (q (q (w 0x13e432f42ed8ac6 0xc1627c8a0e8607 0x72a188c0350915 0xd421241cb89f2) (w 0xc8601a86788633 0x11420e0c0350381 0x13e44c7432d89f2 0xd427c805e8663)) (q (w 0xcce27c854a80bf 0xea159c0350565 0xd40e4433f8c0a 0xd1e01a864a8393) (w 0x31601a84f90189 0x50a157c4f9055d 0x1de401d4143806a 0xee3bd803a86bf))) (q (q (w 0x1b321c2c03510fd 0xd413d438b806a 0xd601a845684f7 0xc2417582650589) (w 0x9961b881ef0b12 0xc2162c3bb0429 0x134405b42eb83de 0x15bc269801a8613)) (q (w 0xe4e37f801a8723 0xc21cac06510dd 0x5bc31e437186e2 0x401843a58c3a) (w 0xf5e4188030875f 0x8fc34c800104a5 0xf9e0af853487c7 0x28f21a7c34f041d))))) (q (q (q (q (w 0x8fc01843e9882a 0x2d0c4a3829a87df 0xffe22c86a087f7 0x2cc401844018862) (w 0x100e11f89150002 0x102611f81170d55 0x102422989df1065 0x5ec2e284098d32)) (q (w 0x100c34d81790bd2 0x68435244038c16 0x105608b86988343 0x4212c6ab047e) (w 0x5e434d84450863 0x10d630584090bd2 0x5ec2f48b210d35 0x1a7c21a85c502ee))) (q (q (w 0x100e201860b0d26 0xde40d04435883a 0xddc2cc89168343 0x102421a891507c6) (w 0x151c0d087fe887f 0x1aac11f86990842 0x1a5421f84350806 0x1e120d0c435012e)) (q (w 0x192417b803d011a 0x2a41f982550892 0xf422986488153 0x1a4c34f83f51172) (w 0x17a40b383b301b2 0x10d40d085c502ee 0x1a8a21fc60b0806 0xc4418486a10262)))) (q (q (q (w 0xf9c19183e30d2a 0xd2421f86190892 0x1a4c34f816702ca 0x5dc2f486ab047e) (w 0x100c21a81a10b8a 0x420a41318c16 0x10d4355823f0892 0x19bc08c86948693)) (q (w 0x29642e18a1b00f6 0x234355823f0a8e 0xd241fa81311172 0x5dc2f4869f0d26) (w 0x100c21a81a10b8a 0x1a62046c6990c16 0x4c634a86a5022a 0x1aac11f836906f2))) (q (q (w 0x10d4224816d0b8a 0xebc046862b0c16 0x8fc35586990a8e 0xafc1d382fa811b) (w 0x6d450d81068343 0x5a1a4c9b912e2 0xf8434a83450802 0x1114304844707c6)) (q (w 0x18ac0ba89350d36 0x1a7c14c89470692 0x10242e2808d0d26 0x45434a434988a6) (w 0x44208ac3610d32 0xdf417bc2f708a6 0x1a7c34983f50812 0xdea1bec349063a))))))))) (q (q (q (q (q (q (q (q (w 0x2341be814505ee 0x1a7c34983f50812 0x26e217bc349063a 0x23450c83fd13d2) (w 0xc7420d837e86f7 0x1a7c17b88b306f6 0xd24204808d0d26 0xdee20c861885ef)) (q (w 0x231425c87ed0fcd 0x5d43158af906fb 0xd2417b837b0d36 0x10242e2869f0d26) (w 0x39c1ec43e7811a 0x7a42fb86a50d52 0x251c14089b9166e 0x19402384d90296))) (q (q (w 0x48c019866f0f6a 0x1a540ba862b047e 0xbdc1bd869b07ce 0x1a7c349808d0692) (w 0xfda019c4090b8a 0x170c12a83e306ee 0x7420d81070212 0xcc50d87e702ce)) (q (w 0x1a6c0ba862b15f2 0x1a7c1a482f706f6 0x10242e2808d0d26 0x111441f869a8067) (w 0xa6412a81050d52 0x1a5433784d9047e 0x58c019813f027a 0x23450d86990d56)))) (q (q (q (w 0x1a6c4368698808f 0x40407f8649088a 0x19bc26c816301fa 0x1aac11f80470246) (w 0x11e34a8033011a 0xcc06088b907f9 0x11c31581750d36 0x30620485c5011a)) (q (w 0xf8400b80e707fd 0x1a9403580c107c6 0x18ac0ba869b028a 0x23420485c5008e) (w 0x11e34a869f0d26 0x30c34f869313f5 0xdec023808d0066 0x30c349869f0fba))) (q (q (w 0x1ae023808d0066 0x1a6c0ba837d0c55 0xcc05e804700d6 0xce04684090b8a) (w 0x111422481151351 0x1aac11f86930d3e 0x1112023c431011a 0x234349869f085e)) (q (w 0x1ac02386a480d7 0xe1433740478862 0x242c1408b37047e 0x5f42e28a0107f6) (w 0xcc2f480470d36 0x2cdc1f7406b811a 0x28041fd890b0502 0x1a6c046817d0b8a))))) (q (q (q (q (w 0x30601985e9008e 0x1a5406084d507fd 0x6ec03586a50a26 0xfec4858947053a) (w 0x2340be85c51402 0xcc2f480470d36 0x1ac4c6836280d7 0xfec48586a904ee)) (q (w 0x1a6c0be85c51402 0x17a404686ab008e 0xa0c14d40478066 0x20fa035c047011a) (w 0xe8435486ab047e 0x19bc266808d008e 0x5f42e281ed0d4a 0x1a6c03580330bd2))) (q (q (w 0xebc587406b8d32 0x23411f86930d3e 0xebc3de40c180d6 0x30403089a90bfe) (w 0xe8450e821d13c2 0x8fc349869f0506 0x1ac0238033011a 0xce35586990a8e)) (q (w 0x237a023ca150889 0x11c4d4841906c2 0x1a4c34f8a44808f 0x4222406b8002) (w 0xc42000c42500d6 0x1a6437f86ab0a8e 0x1a541f184590d42 0xd84098406b8002)))) (q (q (q (w 0x1aac4d48417121a 0x1a4c34f84450892 0x291a035c06b047e 0xcfa046c1e30626) (w 0x135c01840c18502 0x42c4b085c28187 0x94400840e7874e 0x3f600982fb049a)) (q (w 0x3fe12682510019 0x4063e681750029 0x1ada082c3470035 0x394517411583fe) (w 0xcb44bf80308263 0x2ce431b413d8042 0x24c0dc829c827f 0x26842f0803083c7))) (q (q (w 0x5dc30b41ff8042 0x8fe55f85d10bea 0xbde59e817b0b35 0xbee306817b0b8d) (w 0xcc2189c24d05ed 0xbce09682f30fe6 0xcfe30a816f0e21 0x1aac34d80330911)) (q (w 0x1bec41686f8868f 0xd86287824e8693 0x20dc10a437b8e5a 0x1c8433a871e86fb) (w 0x1802067c0cf09f6 0xebe2f786030e66 0xf6637c8303049d 0xebc1a380cf09b2)))))) (q (q (q (q (q (w 0xe601c8106819f 0x11f427681b70935 0x17d20dbca4f05ba 0x94c38a434786c2) (w 0x78404881da875f 0x6fc0cb819914ca 0x6a048c6ef0036 0x1d0437781db89b2)) (q (w 0x19b4597803087cf 0x43c1f7c199032e 0x1cd404884ac821f 0x19b423484650a8a) (w 0x1cdc3a08199032e 0xf9c0184091821e 0x1bfc048810f0e6e 0x65c2478ace8123))) (q (q (w 0x147c1d7810f8332 0x198c38a43e78b32 0x19b41d78377083e 0x1c8c1f38199032e) (w 0x103c38a43af8122 0x1164295841f05c6 0xaf4232873704ca 0x24439186d50586)) (q (w 0x1cf40cc81970cda 0x66420f86ca84cb 0x9942778345032e 0x1c8c39e846908ce) (w 0x43c1d742bd8122 0xb0c29582bc8587 0x249a15ec3e7075e 0x5d439a863915e6)))) (q (q (q (w 0x7b42e982f70722 0x1c8c36a81970332 0xaf41328a650122 0x1bfc1f7810f0a3e) (w 0x43e08e88488123 0xa6a0cbc1bf0899 0x18640d641998502 0x8640ef41bf8122)) (q (w 0xaf634b80b684cb 0x1642161c3cb1185 0xb8e26b8aa5061a 0x9921d7c8370769) (w 0x1d7a132c3c3015a 0x24406040d581aa 0xf9e04886088183 0x7c04287a50221))) (q (q (w 0x3d41c780a1073a 0x4460488265015a 0x146a1c7c7c10061 0xf0c088439d8202) (w 0x18d40b985f28223 0xdc637f837087df 0x1824224839b0fb9 0x18fa1fbc0910556)) (q (w 0x19ac3ee43fb870a 0x11221fec0910556 0x1122050c0ad0142 0x2861fe80a1077a) (w 0xc20e0c1c10e21 0xeba1dec01b05c6 0x2841c080c90b32 0x2b410c8265002e))))) (q (q (q (q (w 0x107c1da43af8786 0x8640c881930b32 0xe0415580c9061a 0x5c06c80a1015a) (w 0x99408883af01ba 0x11641d883bc8143 0x37410c80d90dfe 0x4441d780a1015a)) (q (w 0xf041dc80168143 0x9941c080c9058e 0x16cc14387ce861b 0x1940af84b304ea) (w 0x6240c6818b0686 0x164413287e70556 0xc3400d80ad08b2 0x57e37f81110142))) (q (q (w 0x284186807b0685 0x1f41a142658222 0x284088826502be 0x30c2c8415f861a) (w 0x3a41a1807b0a56 0x6c0af832d0432 0x2b437f80a1061a 0x20c13940a18222)) (q (w 0xdc2056c0910502 0x1eea088c52b065a 0x2b408881d901fe 0xd0c032865b009a) (w 0x841bb8a190486 0x24429586ff0036 0xc07a80ed078a 0x3141bb41118042)))) (q (q (q (w 0x1bfc00d82e3018b 0xc07a852b0222 0x2442d841118042 0x215c062415f8532) (w 0x44407a897f0036 0x542062c0210006 0x3fc0af40f58122 0xc07680c501b6)) (q (w 0x12ea062c0910042 0x7f2076c82b0982 0x280c0c08153064e 0xae412b8283043a) (w 0x44604885210042 0x7a442784c11289 0x193408241518376 0xa4c54c82490c9e))) (q (q (w 0x200c07980ed00b2 0x544088824d1112 0x14841bb82430a56 0x295406140598122) (w 0x1c5678889135e 0x28740488011001a 0x8d2061c3770a56 0x30a076c2d10122)) (q (w 0x2a7a02cc0590f76 0xd654c85b5006a 0x2a64061c6ff04f5 0x4161d8835b135e) (w 0xa72088c9b7150d 0x12c432e882b02a2 0x170408887c9062a 0xae408284c101da))))))) (q (q (q (q (q (q (w 0x21401740ed8122 0x1f0445a835f0ae6 0x82409b86ff03ba 0x8a418a84ab040a) (w 0xb7c0d583a10f92 0x280c50c80410042 0xae407681950506 0xbe15a80570982)) (q (w 0xe4c020c6ff019d 0x1164067c837010b 0xad402b802f0a3e 0x3b450c8021002e) (w 0x840428016805f 0x286428f883708b2 0x2b2c12e408581da 0xcdc0ad8232820b))) (q (q (w 0x2872088c6ff023e 0xafc43b831b10f6 0x2140768283056a 0x2fc0c941378122) (w 0x1d9403281110ff2 0xb7423c84ef1312 0xad415f8021026e 0x3b41418a031432)) (q (w 0x2141ae851f005e 0x60419740858122 0xe8424c8a1d043a 0xa0c501802f010a) (w 0xae402c80ed032a 0x1f241d08034805f 0x10ec0f482b500a2 0xc8c15c831d03fa)))) (q (q (q (w 0x286406740518122 0x116423c8877006a 0xad415f80510a3e 0x10ec0f484ef062e) (w 0xae418e81fd002e 0xd604880210646 0x12ac2e0847511a5 0xc7418b84ef006a)) (q (w 0x24415c802f0646 0x2441ed402f922a 0x146048880e806b 0x235202cc0911155) (w 0x24448640858122 0x3b6048894e819f 0x32008c0910021 0x244003400d8122))) (q (q (w 0x4460488786800f 0xfd209bc09113e1 0x24407941518122 0x57e04885a481e7) (w 0x200a022c0910089 0x2444d441818122 0x4be048812e8357 0x12ba0a2c0910289)) (q (w 0x24429a41bb8122 0x7f604888de83b3 0xd920d9c0910365 0x24404142058122) (w 0x82604883568107 0x146210cc0910f49 0x24412f42338122 0x10e0488042846b))))) (q (q (q (q (w 0x9b2047c091011d 0x24434142498122 0x8ee048823a84bf 0x201a132c0911251) (w 0x244033426d8122 0x986048826080cf 0x68213dc0910c31 0x24402341a18122)) (q (w 0xa1e0488a46808f 0x3f2046c0910119 0x24407f40fd8122 0xae40d581368123) (w 0x23d207fc2b5057e 0x14c00d813789ae 0xa8c15288dc8037 0x147c37086e50a86))) (q (q (w 0x11cc339405388b2 0x14c36b82a5053e 0x14c010869080a7 0x1f142a387ca80a7) (w 0xa4e094812704b2 0x94a14fc0790095 0xddc295871109c6 0x218c160872e8547)) (q (w 0x299c1e742a58a8e 0xb6433280168557 0x24ec04242bf858e 0x10f4155870e8583) (w 0x25c2cc82ab8ebe 0x2bcc31281771632 0xcb422c87c10dce 0x5e4579862485bb)))) (q (q (q (w 0x1f0437382dd0e5e 0x210403b820885bb 0x8d406082ab0526 0xa940b884591632) (w 0x1c3c16e8645090e 0xcb43e083b1087a 0x159c2b586e70e42 0x143c280407781ee)) (q (w 0x8d637f83108413 0x1c1208bc6ff022d 0x29c431d42a5910e 0x135c05b42ab8e96) (w 0xb7e37f82ea85bb 0x76a175c6ff07ad 0x93455641db8dfe 0x904456430d84a2))) (q (q (w 0xc5622c87668623 0x94a18bc3f10355 0x1c6c0ef852d0ece 0x24dc0d241df8dfe) (w 0xdbc22c41a58d82 0x1b0438d81a50ece 0x187c00287b90eb2 0x77c35285930242)) (q (w 0x1d5c28f8766834b 0x84352875906c2 0x6942fe83150e12 0x6942958766834b) (w 0x77e37f8ad8834b 0x1bfc0d28a5f0061 0xa1c18b83e68063 0xc5e37f838a850f)))))) (q (q (q (q (q (w 0x56a0abc6ff02ad 0x1bfc0ac415b8dfe 0x57637f815c82b3 0x8ba116c6ff0459) (w 0x1bfc33a422f8dfe 0xc7637f84268637 0x1602158c0530561 0x1bfc129405380a6)) (q (w 0xc8e37f843284a7 0xb22193c6ff1125 0x1bfc16a42c98dfe 0xcbe37f84e085ab) (w 0x17da13cc6ff04f1 0x1bfc18c43578dfe 0x17e37f805e8633 0xe12159c6ff0565))) (q (q (w 0x1bfc1d4435b8dfe 0x46637f811886cb 0xfea1b7c6ff0c41 0x1bfc0ee43718dfe) (w 0xa8e37f82a283bb 0x2da1c0c6ff071d 0x5541034385887a 0xe2e0aa84c8840f)) (q (w 0x4fa005c00b0189 0x55411c40c5840e 0x8e61308264827f 0x2da130c25905a9) (w 0x5d40a442d5954a 0x17a1c7c77d0f3e 0x1f7c05b43a1954a 0x130406f81cc8753)))) (q (q (q (w 0x23c22340df86ba 0xd7642280b6839b 0x4f21d7cae3016d 0x14ac34343b58d0a) (w 0x9ca1dec5b70773 0x49445a828104be 0x103427e894a84bf 0xac423181830236)) (q (w 0x16342c7859500a6 0x27c1cb80bb0b16 0x3ec07c82e90032 0x85c116821302e6) (w 0xf54065889b08c2 0x17540be85f88033 0x27e22c868480a7 0xe4a05dc1db06ad))) (q (q (w 0x218c05d40f98232 0x9040e440bb8c02 0xcc4a488470c86 0x1ba4010836b03da) (w 0x6c19b86310c7e 0x135c26684d901ee 0xc0c113401b8726 0x7ac22c84b50df6)) (q (w 0x8407b8257136e 0x277c48182770a3e 0x116207dc1ed1406 0x1c6c00b878909f6) (w 0x28442ce80c901d2 0x3ec37a80310ff2 0x133426c80f70ace 0x26207dc0210726))))) (q (q (q (q (w 0x1e4409836b0282 0x1d9c37881ed1406 0xe4c26b84d901f6 0x1a2c1e989cc81f7) (w 0x187403c836b03da 0x3dc07d8b4d16a2 0x133426c839102f2 0x10dc0b9801b0726)) (q (w 0x21cc557801681f7 0x5f40b385cf0192 0x3dc55f87f90042 0x177413e824e8237) (w 0x5c59e81e90852 0x1f400a89dd017e 0xcc3fc84590236 0x172c2ec80530042))) (q (q (w 0x135c00d80fb157e 0x5cc1c984d9099a 0x5621b80f702fa 0x180c2f985030229) (w 0x7a421481990c02 0x2fc00b801108b2 0x17942fe85f913ba 0x840198015086e)) (q (w 0x6e26b84cd0ff2 0x3ee1f685030b51 0x7a428f8503133d 0x1f3c3e187cb01f6) (w 0x167422c8a19015a 0x164429580eb099a 0xe4c26b87f915f2 0x1f0c44187ca815b)))) (q (q (q (w 0x116407580ad0226 0x6c57c85910a56 0x1fe401080330ace 0x45200dc39309ae) (w 0x44c09288910cd2 0x5942f9801708b2 0x1f445380e90bf2 0xe4c26b801b118a)) (q (w 0x6e0108015086e 0x2a7a056c1db0bdd 0x215c075ca1901b6 0x6c056839309b2) (w 0x36c0a3401b802a 0x2b621b83371432 0x3ee2ec81750c7d 0x6e00d80ad0266))) (q (q (w 0xc4a08ac2110b9d 0x46e00d8abf01b6 0x2af400b82c31245 0x188c06480d301ba) (w 0x186c462851f0f22 0x51e55f85970c22 0x147c22c81150bb9 0x51c0bd85d50bbe)) (q (w 0xbdc13f822105f6 0xa641c984d909ae 0x2afc01080db0236 0x4cc2ec41158036) (w 0x4cc30f411b822a 0x6c08a811b02f6 0x45626b83928037 0xa4208dca870b11)))))))) (q (q (q (q (q (q (q (w 0x28cc0e8413389aa 0x51e0c482a9031a 0x194a0b9c1850db9 0x13440b9417d8232) (w 0x3440f94183898e 0x147c22c87b70dc6 0x1f9c0c487cd0a56 0x20a0e4c7c30a5a)) (q (w 0xf242228a5911d2 0x51c15a82b709f6 0x1f0c1b085ed01a2 0x14ac3db851f0dc6) (w 0x62429687e70f96 0x12f20e4c4590392 0x1edc209859f0b0a 0x1b6a0e8c3c90a56))) (q (q (w 0xaa4118821b0172 0x6340e880b98a8e 0xe1c28f86e30a1e 0x2e20e8c52b0f6e) (w 0x6340e884450816 0xe1c28f86e30a1e 0x1f2c29587b70f86 0x1f3420780b883a3)) (q (w 0x1b8c1c3850f03a2 0x634295851f0f6e 0x72431787cb0f86 0x2e60a3818908b2) (w 0x4f20a3c543016d 0x1f2a0e4c39309ae 0x164426b87c3022e 0x1a9205cc3930172)))) (q (q (q (w 0x7e445441d18746 0x84e574862c83e7 0x9dc140810f0bd5 0x86e00a80b6821f) (w 0x2da113c627016d 0x541c242318f3e 0x25ac5a1868084e7 0xcb408781fe8523)) (q (w 0xcdc59c85e306ee 0x9cc2f980210066 0x15f455f410f886e 0x6c09e41ff886e) (w 0x43c13981ff0ad2 0x229c3e6410f86ee 0x7fe4ee87f90262 0x3e2139c52b0e49))) (q (q (w 0x1bb409282b18292 0x1bb215ac10f03fe 0x92c08781ff0562 0x58c0b28131009e) (w 0x1c420ffc10f056a 0x1ca439784cd022e 0x78c01f424b83da 0x59402483930496)) (q (w 0x5dc2e882d300e2 0x43c10f81ff0c2e 0x4c450882a2807f 0x185c0bb85d1007e) (w 0xfe087821f03fe 0x7b4098c857016d 0x2bc03c8b150f82 0xaa422d817c815f))))) (q (q (q (q (w 0x2bc4ee80f5104a 0x462057c2d3007e 0x1f2c0bec6530a8e 0x22ec3e1816500f2) (w 0x25c0be41e385a6 0x49445d87c30f96 0xfc05782d303c6 0x5f61bc8130815f)) (q (w 0x1243e08407120e 0x2c0c487845b025a 0x2be01f80af0aa6 0x7f20f1c52b0d09) (w 0x186c1b382d909ba 0x183c308861f0c3a 0x5cc02381e283ff 0x7f20f1c4d9099a))) (q (q (w 0x17643cd83670cce 0x78c0ff81770b96 0x13341c884d702e6 0xbe20bbc3ad09b2) (w 0x8cc02281e90fa2 0x44404483dd07be 0xe120f1c3670f5a 0x2bc01f821f02ee)) (q (w 0xd8c2098364807f 0x78c1b3842a815f 0xfc1c941778652 0x18bc0b885c8807f) (w 0x13344ef872883ff 0x43c1b68149016e 0x135c139424b8726 0x1164185822c84e7)))) (q (q (q (w 0x8dc1398021027a 0xcc31b80cb0496 0xfc087821f0042 0x13340b9424b8726) (w 0x3d41bb813d09b2 0x4f20b9c3930496 0x1b74125c377099a 0x94c38842a381ea)) (q (w 0xa8c1bb8729099a 0x43c0b9839303da 0x21409d893a821f 0xdda042c62f07ba) (w 0x2142228537055e 0x5ce1258392810b 0x27d2125c2c10889 0x7b41bc81fd05fa))) (q (q (w 0x183c1258173098a 0x43c062808502d6 0xed2042c03f043e 0x11c1bb80c58a56) (w 0xcdc0d6821f03fe 0xfe01f8393010a 0xddc295832d05bd 0x66a042c047028a)) (q (w 0xf840428a191172 0x18941b2861e810b 0x171c45c81ba821f 0x17742e785df0422) (w 0x4ec290810f02da 0x2141f084450766 0x244338416b807e 0x16418041738006)))))) (q (q (q (q (q (w 0x384086405985c2 0x14ac0b980590432 0xd5409d89151172 0x33c1d3839b02ee) (w 0x1124042837502d6 0xddc01f83e1088a 0x14ac58682de80b3 0xddc196844906f2)) (q (w 0xfc02c808587c2 0x33e4ec803e80b3 0x1ad420787a70535 0x27640e48ace821b) (w 0xfc29583771432 0x20f40b7880882d7 0x5ac06781738b36 0x9344ef40cf80b2))) (q (q (w 0x187a0cdc03f019e 0x6ee394863f02de 0x1641c9819b06b6 0x5bc3cf419b82d6) (w 0x5ac0cd85490292 0x33c12682cb00b2 0x16427980cf807e 0x4043174149807e)) (q (w 0x406004800f0026 0x38410c8039000d 0x35c005839c8073 0x164067850d007e) (w 0x9441b988cc8017 0x6d414a40d78a1a 0xe740088251020e 0x54c02480390016)))) (q (q (q (w 0x33c286803f029e 0x9ca070c14900b2 0x1f041c980b70036 0x14340708281029f) (w 0x832070c059019e 0xbc41e3837701fa 0x3f615c82bb07ca 0x9440da836d029d)) (q (w 0x143401f80fd007a 0x2c0708059019e 0x28e44ae807e807b 0x1434056880881fb) (w 0x41c1288808815b 0x52401f800b007a 0xc7437d414f80b2 0x3f41bb832d0636))) (q (q (w 0x2b40a7801b01f6 0x1142f383250296 0x35c1f2803502a2 0x41c084825104aa) (w 0x143401f800b007a 0x52402c80cf0202 0xfc0a4803901c2 0xd60f480ac8017)) (q (w 0xe6003800d0739 0xe201ec01b016d 0x2c05e80351372 0x164067850d007e) (w 0xd6c39440ad8292 0x14344c9838f007a 0x2b41c98059019e 0x2f41288038815b))))) (q (q (q (q (w 0x164067850d0292 0x2e01f800b015a 0x444dc825106a5 0x1c4c3b14039814a) (w 0x884085810707ca 0x3743d789030532 0xfc12681950016 0x296425839280b3)) (q (w 0x78401c852b0b22 0x13403280dd053a 0xc6a01cc7b10f5e 0x9542d4839309ae) (w 0x14ac00887cb0b22 0x9443d887af009a 0x2c1bb80590072 0xe601f80210066))) (q (q (w 0x7d40f082190539 0x842b887c7130a 0x229c3d8804d00ca 0x14ac3d7839301ba) (w 0x86432b404d8486 0x3743d8804d0706 0xe43d7801d000a 0x832005c03f0016)) (q (w 0xc4c240398732 0x1363c580b6807f 0xe4a02cc3af0725 0x19405240ad85ba) (w 0x2f616e8590814b 0x33e0b180d30a71 0x33c09181210b65 0x276454c40cf911a)))) (q (q (q (w 0x7b417540d78506 0xec454c824d052a 0x17ea06bc0d70f2a 0xf41d880d70436) (w 0xec4175403d8762 0x5940b380490872 0x5ec2eb83a500e2 0xf430e81790bf6)) (q (w 0x34c50880588093 0xec444680490b66 0x5ec2eb81790bf6 0xf601e861d074a) (w 0x14145088103053d 0x2b8c0f689df06d6 0x2da024c3931062 0x33c02480718762))) (q (q (w 0xf456582148093 0x35e1a786f2819f 0x1c1a070caa50725 0x384295851f0f06) (w 0x9643c580b7019e 0x2a6417285b281f7 0x184c2cc820b05e6 0x2bcc3fb802104aa)) (q (w 0xe41e340fd8db6 0x4b42d98029003a 0x1ebc06e87b106ee 0x3f43a883cb0e0e) (w 0xe4a014c3c90fee 0x1c4462803995c6 0x16cc3f780d680e3 0x1afc01480710fee))))))) (q (q (q (w 0x1242eb803d01f6 0x17c29580e08053 0xf4082404986ee 0x35e49f86be80e3) (w 0xf2c3a889c90fe9 0x124383803d019e 0xa431e80210d46 0xf438c80d70e32)) (q (w 0x8435180490e0e 0x56a014c0290c7a 0x147c55240498196 0x33e1c987f1016e) (w 0x33c3a883d500e1 0xa638c80290bf6 0xe4a038c1170e5d 0x108c35a40cf93a2))) (q (q (w 0x1c6038871081af 0xe2206ec45d0c15 0x1dbc38840e1859a 0xaa405c84b281f7) (w 0x7741c940fd8026 0x26d419086f88203 0x4160e386ea8207 0x198a084c13d08b1)) (w 0x85c6b703a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013423727826935862),(3,12080971911),(5,1761313),(6,12080971915),(8,12080971923),(10,61029405171737),(11,14362787926),(12,164713282907300581937537245383196120678425),(13,79172287078433),(16,183),(19,14362001441),(20,15704342625),(21,4169428079254035619857),(23,132505648341149),(24,131952066846832),(25,12214255649),(26,72846045583871679965298721),(28,15705161839),(29,102816485294194),(30,128649974784033),(31,1058470171071824007),(32,5030592241109609125108677085945903),(33,75264524660117768198791362),(34,121510599155912),(35,1013428127551471773),(36,247715573772001294),(37,586846450401634976841080094856),(38,15704997998),(40,8301989710653403234502),(41,8486186900221437157409),(42,83566574952471),(43,1085496716705767618),(44,15705161850),(45,68727060521007),(46,1085491219147538608),(47,15704416366),(48,8117486230120816607376),(51,1121520016233693378),(53,123707273224246),(56,15033286752),(57,936862535235387531),(59,558513977450307609),(64,927824546031067274),(65,103365569912985),(66,123709487784081),(68,1085491219214647472),(69,4243142982560062423071),(70,1121520016166502557),(71,1013431426153570446),(72,12416393355),(74,927828394320977935),(75,1013423726283423889),(79,113257348980783),(80,14161666199),(82,78621994049584),(84,9187491980130221498512),(86,999527),(87,47152719195987749615919164),(88,9003029042994028437618),(90,1008910232930467870),(91,999534),(92,94018043199622),(93,1116976276981800984),(94,8486159875327285739567),(95,815238954265763984),(96,102814874550386),(97,8188157999),(98,118211325354031),(102,74962034905761082764812440),(103,43432857034774),(106,1117015867252506713),(107,56219293800114758026215446),(109,16174620825),(110,55011880739619910470516768),(111,1085496716705767610),(112,31133418919791602168160281),(113,132503701790865),(115,547234787217611050929297162374),(117,1085480770431295566),(118,1013429226861772953),(119,16644006008),(121,12081062056),(122,1013428126678753425),(124,999503),(125,1008908577555079195),(126,1058470170333364358),(127,132506252320925),(128,15436726394),(129,74961001383625467548590112),(130,13825433678),(132,1892462),(133,614085967227491237387712282656),(134,6862981515272543510586),(135,131951865258012),(136,1085491220020125890),(138,909415),(140,8187928623),(141,129206173728936),(143,963870386419859479),(151,842272097640366236),(152,131955220758575),(153,68726389596219),(155,711631420736790558),(156,9150418326558371807384),(157,1013431425616298014),(158,942190),(159,819738698756382743),(161,100066162229278),(162,1085491218274820249),(163,8389550190),(166,8486056264494685478926),(171,17594266632214),(172,17594266632206),(173,17594266599438),(174,17044175241230),(175,1085484072456282306),(176,102815679881369),(180,932332544376094855),(185,8264952085324387024929),(187,132506252402895),(190,8301976198750848106543),(191,62266542718690826520821838),(192,12080996520),(193,123708145262699),(194,132506252238926),(195,711652313672663073),(196,873792345753075846),(197,873796744135131270),(198,124804368777350),(199,2914833287466285522966),(200,873791246241448070),(201,873797843311214726),(203,770172164820566063),(204,12550799517),(206,579403091104753956401936293947),(207,113261510197326),(208,8154420253965228908694),(210,1080951331609247855),(211,842270998262947987),(212,100066833784966),(213,1013431425616593053),(214,711654513233231905),(215,132506252230801),(216,8486213928416270622745),(217,12617941163),(219,614088083290492024942308352135),(221,8855446048569004261409),(223,557135889348186451694786314273),(224,8264825941649101815840),(225,7718420539),(226,1085495068646301872),(229,71031291804385585078034547),(230,123709018464398),(231,15704875146),(232,8855274924974552252467),(233,9150593984536695742522),(236,995414828620832910),(237,909391),(238,126457662619695),(239,4464575984431777832985),(241,1085491219684516034),(245,1085494517682217105),(247,131956832059503),(248,102816485367922),(249,4464630012234143359001),(251,134704470073458),(253,1099002567986659442),(257,7158178972145177116786),(258,954878033860771985),(259,1008892088638775327),(260,37783396492990288788643865),(263,53332220182560),(264,4612231017210325721117),(265,6862900449929494741025),(267,66527433523256),(268,12416393351),(271,14429650968),(273,563017030879117372),(274,132506654998697),(275,10604101662),(276,1117019165787865203),(277,136355884990579),(278,30790016876566),(279,30239925518358),(280,102265185484830),(281,8892375600152152965314),(282,8188125263),(284,1121528813467484317),(285,16711647403),(286,15436898419),(287,1008892088639684641),(289,1859799),(290,1035927978108117031),(291,927843788423544859),(292,842270997390508185),(295,544999332425162777),(297,7718420571),(301,8486466127797655748697),(302,436899747497443360),(303,12550660253),(304,62264992867875027599745046),(305,549471593488007194),(306,1121528813467697346),(307,121510196109427),(309,15033393248),(310,1085491220019953817),(316,837755294745616406),(317,1013424279059447961),(318,648584874647511056),(323,1013423728632242329),(324,8154023897061214609437),(325,1080930438875078768),(326,1116991674909630579),(327,5755947167478973300796),(328,1121483179171127326),(329,842259452384034939),(336,7382720571),(338,8486511197880870289497),(339,927828392308236318),(341,8486213928416270835762),(342,74961001577306090384318496),(343,8302030238648714027038),(345,128658297176250),(350,1499246),(351,69823103931107737904537631),(354,1008892084948238368),(356,594273484292761450571537023064),(359,15772180650),(360,1085496717980852429),(361,118208171483271),(362,128658296487983),(363,68010047157495888950247560),(366,8188125231),(369,69520872494198690998509615),(371,995409880751382726),(373,16108044410),(374,70729318626414208002080882),(379,6641584557044408262689),(385,1117005965138223182),(386,6936818044912748806259),(387,62871780089971773629202519),(388,8188158031),(390,131953811726448),(391,113263389532298),(392,4464630012234143309846),(394,16107061359),(395,16108011642),(396,8389484591),(397,68727597850734),(399,37783433386475137605541914),(400,544988887400505376),(401,391830761847857166),(403,544983387358937113),(405,1080987069696835665),(406,1007731),(407,508933149326360590),(408,6899902032168378056819),(409,15704481907),(410,4243165518152532975647),(411,1008893188151312417),(413,72846451641941928290361510),(414,1049465171377447046),(415,1008892084478025759),(419,554643081393226736274107981879),(420,74961001311564574640160800),(421,873801694353547418),(426,132506252288153),(427,67078330368097),(428,9150598488137800417432),(429,8188207151),(430,1035941176476123194),(431,102816485163122),(432,4612231017210057252889),(439,614087780985137541250898649135),(440,1080950780175179806),(443,1761394),(445,614085963943651020750681727001),(446,74961665921305920362217504),(448,1523822),(453,102265050619931),(454,47153715432770366409023521),(456,909419),(457,46),(458,113812741693455),(464,128658296430639),(468,2039918),(471,128656685875247),(472,1917051),(474,126457662562351),(475,48384350666774),(476,1892438),(477,15033663581),(478,1040361752640086042),(479,8855495607955443761286),(486,1117019165250486383),(487,544983388365709337),(488,1058460275534192779),(489,1058459725644046478),(492,74961001392627168305405977),(497,119309226369078),(499,1013430876330541209),(500,4612231017210728374301),(503,711652310518546465),(507,1013428677575827609),(508,1117015867454570648),(514,4501419935184130924573),(515,15101141148),(520,8264843986837359870045),(526,15034196124),(529,4243188036150737166358),(530,12214714422),(534,118211392823431),(549,4575310497569269276697),(556,1892466),(559,126457662529626),(565,136355885326525),(568,103366241157273),(571,71335294376443485124878506),(576,1117025214175879373),(578,102816686415900),(586,8855148803294063091727),(591,614090803336724210853124178064),(592,126454441304094),(607,15436046438),(615,128658297176175),(626,131956898775070),(634,1040431573171953687),(637,517963990832963606),(639,837769589873172507),(642,1085497266461343889),(646,1008893188419747873),(648,72544035688071232769228887),(649,132506722099345),(665,12281913441),(678,4280162589091381600311),(680,15705071739),(682,6862891389399563755542),(701,1008905832937685025),(705,851247403742085146),(706,680106771759169623),(712,1035908187906162790),(713,87421510426771),(716,2039922),(718,1080944184179867760),(721,648585972816289823),(724,1116972981198831736),(727,3210089283435748392991),(729,1053922586415644778),(730,12080971866),(731,391843406298734618),(735,9150666047630171045977),(736,2040035),(742,1080966172666748955),(767,1117024661600927888),(777,16711639221),(787,10604208158),(788,4612235521360850067548),(808,414381198463688735),(809,927821796849270862),(817,563003285842886688),(822,12080971900),(827,4501523517975896342554),(829,265729972281516054),(830,7896134292492436832400),(834,126457662529583),(835,1753174),(843,1499259),(846,16712081577),(884,8486511167094544711713),(902,113813212414094),(947,16108011631),(948,1121528812259319953),(949,9150621011629736509529),(950,8671005660219488985293),(954,1035930175721955355),(964,8855401009271242760281),(966,7600878300365559554063),(969,391843406298734606),(970,103365435662481),(971,842260551895662620),(976,7969961829221803409543),(980,7600896253739697168406),(982,132506252411087),(983,118208171548814),(984,118208171557017),(987,963850593868234838),(990,132506252411081),(992,1523835),(993,80273610948698),(995,12483649695),(997,80273610948732),(998,1008886590141939808),(1002,67705712620638843091812430),(1003,102816283861146),(1005,8053899350),(1007,2039931),(1013,9150593984536427307062),(1015,113812004135051),(1019,102815008759955),(1020,113810125070475),(1022,842260551895662682),(1023,15101239504),(1024,131957167767722),(1028,123157383282784),(1029,136352059785368),(1030,1035945575462789254),(1032,131956831969391),(1033,113810125045905),(1036,1040418383730794526),(1038,1035941174596984862),(1039,1035891143059628115),(1040,995407124186488863),(1046,4612231007314721300512),(1047,9150427321111833264248),(1050,128657893744736),(1051,1117015867252736089),(1059,1116979576859156510),(1065,121509928083591),(1067,131955220668463),(1071,114363102060679),(1073,10201554968),(1076,103916332589212),(1082,7651246166),(1084,102816753819802),(1091,8486511163792654278743),(1094,87421443252359),(1095,8523404686030570987578),(1107,113810125013127),(1110,517946396499173398),(1117,118210050646163),(1120,1085491220020134095),(1122,113810125037703),(1125,932336942758183047),(1126,851272699154243614),(1133,10469777501),(1137,544983389170819097),(1141,544999333096521784),(1148,8264857502583775559738),(1149,1085491219147604166),(1150,127008626122806),(1153,1482928),(1159,87421510361227),(1163,1117016417008984216),(1169,113812742332555),(1174,562999985160208413),(1177,1053956675907190982),(1183,3357699267022003896351),(1189,4501442453732627988506),(1195,896316391606640786),(1196,562999986703556637),(1197,386280816944244037240253308944),(1201,936862535235395729),(1209,127004197142558),(1218,1058470171071824010),(1224,7896026202252887867535),(1227,4612231017210728382493),(1233,1053945129088532618),(1241,123709823770769),(1243,132506990731433),(1251,16174776489),(1252,136901748301977),(1257,8671005660219421343883),(1260,11342651537),(1262,118208171581587),(1263,16174743697),(1269,698105774689484831),(1271,1058449279075721355),(1276,12617949337),(1278,126456051916854),(1281,16174776465),(1285,8486479672687237652682),(1288,113810125013137),(1292,12147990681),(1298,66498447057536491931697290),(1301,562982392370028573),(1304,4612231017210728341529),(1309,977344347165614102),(1311,963870386017198219),(1319,1040445877024710791),(1324,123709555376284),(1327,16107135088),(1347,15235186856),(1354,851249057170874460),(1360,8486430115490425069607),(1362,128658296397871),(1366,131953476305008),(1374,47153494062834282639663137),(1375,702645114417979425),(1383,126455918166118),(1384,1085495067438088337),(1385,3579078225698190778397),(1404,87421711753363),(1414,123709555335313),(1420,9664684048),(1432,12214820918),(1435,102266796204086),(1439,6641584557044945133601),(1441,16711491729),(1448,8855139800492855271457),(1453,103915124400218),(1456,16107626607),(1459,102262903136283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x57208bc2e71265 0x14ac0e9412380ca 0x52e08e83bc8293 0x1d5a0a7c3030a99) (w 0x17e2081c3210206 0x6120a8c61b028a 0x544392415389aa 0xddc2db868682a3)) (q (w 0x20b4343416b823a 0x98436880f482df 0xe5410740f58542 0x8ba0cac2bf02b6) (w 0x6d63c9819b83ae 0xe1c4a5840f0d55 0x1a1c010869909fe 0x7e406881b4838f))) (q (q (w 0x4242b381c70726 0x52406b41b58d0e 0x1a1c0e380d1036a 0x35e21b81090ace) (w 0x1c7c2f98a310e41 0x116429580d68293 0xd9c0a280cc81af 0x182c10886aa819b)) (q (w 0x1a6c34c8001036b 0x6010868f0d52 0x185414383110be5 0x71e36880d10cf6) (w 0xee449f871f0e22 0x9e20e4c0d70002 0xd8436341d3850e 0x1a1c06881d30bd6)))) (q (q (q (w 0x1abc36286b70a56 0x116406b80010392 0x1cbc10886168003 0x1a6c0a587108393) (w 0x6d206bc0d70042 0x1aa434c802100d6 0xe4a06bc0d70042 0x35c00080d10f52)) (q (w 0x76c35840d78772 0x408480d70297 0x13ea000c51f08b2 0x5c42fe40d78b7e) (w 0x35c4d983e70bb2 0x1b7438d83350816 0x34409e84cd0d82 0x2c01380210066))) (q (q (w 0x35e1d483930002 0x576068819b02b9 0x35c26681d10b9a 0x4019800b004e) (w 0x23a06bc3930042 0x18320cdc9b306d2 0x5c40b685eb050e 0x2320dac6af0b8e)) (q (w 0x74e1c5811d0da2 0x35c0fac8570279 0xf441a40d78726 0x160c14a403d8722) (w 0x22b4045823703aa 0x2d6c23883ee83fb 0x55408e80fb0b6a 0x9c06881fc83ff))))) (q (q (q (q (w 0x84019854f0016 0x7f40ff838a83fb 0x70c1c981eb03da 0x5720ffc00101ae) (w 0x2c013801b01f6 0x70c010803303f2 0x7f207dc3930002 0x3ec0f681ff048e)) (q (w 0x70c0aa839309b2 0x1ad207dc00101ae 0x1ac41b5810d060e 0x7b4447813d09b2) (w 0x84c0ba85c70726 0x9c0aa80fb0d6e 0x3ee06b80010016 0x61c51582870c29))) (q (q (w 0xf240f684fb0e42 0x3440aa87ad00ba 0xcc0fc800b004e 0x754131410d8042) (w 0xe4c0fc854f0116 0x76c0c2810d048e 0x8401981550386 0x35c000800b004e)) (q (w 0x7b402e408b81f6 0x52c086c6af036a 0x35c07d808b027a 0x1c9a000c4590002) (w 0x418b408b8052 0x3441bb868681af 0x52e3e080d681f7 0x1dd20aec2350d29)))) (q (q (q (w 0x6d605b839309ae 0xaac50c80db159d 0x55405b84d70bf2 0x52c1c980cb03f2) (w 0x40da81570002 0x6d600081b48197 0x32e06580fb02ae 0xe4c07dc2dd0d41)) (q (w 0x8400080cb03ab 0x7f605687248197 0x26c17780371019 0x7b41b585130682) (w 0x48c00586e90baa 0x6d405b868509ae 0x40aa81750726 0x2c01380d10296))) (q (q (w 0x7f401080cb0066 0x1af201bc7c10002 0x1f0401b8001015a 0x101c16d80e6806f) (w 0xf8452c83f7078e 0x1a1c14383e7010a 0xdc06480d100aa 0x32e010868f0d5e)) (q (w 0x4741c586d1008d 0x11c13c4123806e 0x32c01b8329030a 0x1b141b08b6682eb) (w 0xca40c2838b011a 0x55c010868f006e 0x9ec2f581750d0e 0xca40c2836705a2)))))) (q (q (q (q (q (w 0x411e814b006e 0x1540ea408d8196 0xd9c13d80010042 0xdc0a58329030a) (w 0x1c7c0e386868197 0x47427f81d30246 0x55a08ec0370042 0xb44046811d0196)) (q (w 0x2360a58001047a 0x111c0f080a5011d 0xca40c283670112 0x8435e868f0113) (w 0x282a052c0370002 0x1eb422387171042 0x2941bb83670112 0x52c01b8001011a))) (q (q (w 0x1a6408a82a0811b 0x84052808d0d42 0xd72046c14b0002 0x32e04680a58002) (w 0x29640d0821901cd 0x51413683e1010a 0x156064805506aa 0x15406581450aa9)) (q (w 0xf32042c0370296 0x39e07a823903e6 0x2dc26a867b0c35 0x21410f80e702fe) (w 0x8401b815500aa 0x32c0a5808d0002 0x449f845e80ab 0x23402a8687016e)))) (q (q (q (w 0x4cc35540558196 0x32c02a86a10d2a 0x15604680010042 0x154004800f01f9) (w 0x117a02ac001047a 0x405280b702d6 0x57202ac055011a 0x402a86a1011a)) (q (w 0xe4a02ac7c10042 0x19440c340858d0a 0x9ec0f6840b05fe 0x17408684471416) (w 0x35c1b380df0f5a 0x2c01b800102aa 0x156000810100aa 0x1b6405b81531021))) (q (q (w 0x1f0401b800100aa 0x33202ac04d006f 0x282a023c239008e 0x111c08b808f0672) (w 0x2361b381770f5a 0x41c98aa500a9 0x2be43e64001806e 0x5ba01bc8c50ff2)) (q (w 0x15600086350a56 0x154047c51f0c85 0x15600086450942 0x2da052c3210c85) (w 0x431b87c100aa 0x10b4491859c80ab 0x1fe42ce40cb85b2 0x24b43c4861f118a))))) (q (q (q (q (w 0x74420780cb04ba 0x1ca43ac86c10e36 0x841c984cd034a 0x32e3b384590ece) (w 0x3363fc89dd0b21 0x1c5c35e892d0c35 0x33621680cc81af 0x231406fcaf90b21)) (q (w 0x1fe4066825d054a 0x103c35e81f901ae 0x1d22066c7170e4a 0x3342cc88750642) (w 0x1d2c3928717081e 0x2892066c39309ae 0x58c1fc80a3005e 0x1f2c0908af91026))) (q (q (w 0x97420588db0ff2 0x14ac28f872101aa 0x16a441687c2805f 0x32421181488147) (w 0x48457c8163106e 0x32634387f90146 0x1ad438f83e90c29 0x24b4416862281af)) (q (w 0x32406b810b03f2 0x154295802f0d0e 0x185c01b85f4805f 0x1cbc396821106c2) (w 0x147c01786b70e22 0x33422c852b0d0e 0x1f0405b80550196 0xbfc33b81c0805f)))) (q (q (q (w 0x5941a183450226 0x1f4016885f0d0e 0xbc21688c5114e 0x1f0405b80cd08b2) (w 0x2cdc056402f80aa 0xbc01080558d42 0x103c47e825c8193 0x32e34c869b0d56)) (q (w 0xbe0648021005e 0xbc042c0850279 0x4f442b83928193 0x35e29580c8819b) (w 0x1baa073c1db0c61 0x35c34381db0692 0x1bb206bc02f027a 0xcb428f80d701f2))) (q (q (w 0x17a064c0c9005e 0xe4a02fc08b0722 0x3240178381013e 0x3c05c82ce805f) (w 0xf3a004c0130012 0xc6c321400f859a 0x2e622586028027 0x46a064c7670279)) (q (w 0x2a422240d7861e 0x2fc2c840a987e6 0x224210807d159e 0x111c3b681d903d2) (w 0x1eb402e83d10ffe 0x3d60d7836703c6 0xaca07cc7c10159 0x101c09d40fd811a))))))) (q (q (q (q (q (q (w 0x19a085c23904ca 0x774021c3670086 0x3f43ef83930a42 0x17f4143810e80cf) (w 0x1c6c3ac824f0422 0x133436087570516 0x14ac3438393027a 0x33422c40fd88b2)) (q (w 0x2c01340fd81fa 0x42508230804f 0x26c011833c821b 0x26e3b383808047) (w 0xa1203dc07b13a5 0x280c48180990282 0x1e4409836b03da 0x231406f861a8133))) (q (q (w 0x1c942ea805302f6 0x2c03d809901f2 0x40404d810d005e 0x134c02640538f82) (w 0x136029808b0726 0x21a2029c0bb0bdd 0x280c0f5829d119a 0x136400d863103da)) (q (w 0x191402d863f0386 0x18dc3168393005e 0x16e000804d12e6 0x284203dc1090099) (w 0x1ca42df801b0b0a 0x9c00588570e36 0x16c0268459005e 0x26e1c9807b099a)))) (q (q (q (w 0x1adc35880990035 0x26407585ee8177 0xd1a06fc01b002a 0x1cb439786ed006e) (w 0xde017802701be 0x26604c814f0dd5 0x6c39681c90e21 0x26c05d80370132)) (q (w 0xbc013807b09b2 0x16c02684590726 0x59201bc04d0a3e 0x13600581631322) (w 0xba02dc8370591 0xbe01b80210066 0x19a01bc02113f9 0x3f406440678a3e))) (q (q (w 0x1d9c22c851f005e 0x22431d407b8702 0xbc000881d0113 0x178a04cc07b0702) (w 0x111c127813b06aa 0x842958367002e 0x39c03d802f0002 0x211c04c80010702)) (q (w 0xa9a04cc0010c86 0x404c89730112 0x603d8381005e 0xbc1c980f50d09) (w 0x226000807b0702 0x11402884c108ed 0x1eb41aa80ed0466 0x1161b387ff088e))))) (q (q (q (q (w 0x6a4022833b06b1 0xd9c52782250f8e 0x14601780210a56 0x3ac00b824f0bdd) (w 0x1bac10886110a56 0x1ac437c83030df6 0x224028839309b2 0x403d83810042)) (q (w 0x14604684ce8003 0x1afc3a8819d0ea5 0xe4c26980470e32 0xbc1c0807b0002) (w 0x61c080010072 0xe600084590111 0x401c845900a1 0x19c03d8381005e))) (q (q (w 0x1b6a000c02f00f6 0x40c180398012 0x1aaa000c02f0702 0x1461f184450512) (w 0x156010800100a9 0x182c347805108b1 0x1aa402a802f00d6 0x15428f80010042)) (q (w 0x1ffc24084208003 0x1cba017c367088e 0x133412940518172 0x19e1ad875880ab) (w 0x2b441b5802312c5 0x18bc085402380f2 0x2261b381cc80f7 0xc204cc2dd0c75)))) (q (q (q (w 0x964000409b86b6 0x2ee10080008173 0x206fc1f10001 0x80c00040e784fe) (w 0x3b6096800081d7 0x207ac1290001 0x4ac00040f9824a 0x426140800081fb)) (q (w 0x2085c1270001 0x9c4000410d84de 0x45e13a8000822b 0x208dc2690001) (w 0x1ff4000411d8fee 0x48e4f780008243 0x23e2092c34b0001 0x22ec00041278172))) (q (q (w 0x4ae43c80008253 0x2096c9c90001 0x2d40004133834e 0x4ee2428000816b) (w 0x20a0c82f0001 0x97c00041498f2e 0x53e4d180008297 0x20a9c2ed0001)) (q (w 0xc14000412f825e 0x55e0b0800082ab 0x20aec7d70001 0xcc400041618396) (w 0x38e071800082d7 0x20b7c35f0001 0x924000403b8076 0x5de309800082eb)))))) (q (q (q (q (q (w 0x2060c0c10001 0x664000417f8fde 0x614980008307 0x50a00cc0b90031) (w 0xc2432940b983de 0x27e20a1c0fd01da 0x265c34d418581ce 0x66635486ab0c16)) (q (w 0xc820cec4790681 0x3cc08641a18776 0x69e1c38404834b 0x141409781bd0095) (w 0x17540718ad106d6 0x19403780690de2 0x12e56781e90726 0x12c06d80490bf1))) (q (q (w 0xe4c05b84d7159e 0x264064839301f6 0x1da42ea40498726 0x12e03780690de2) (w 0x2b4567869d0451 0xcb4024800b0192 0x39c09582988093 0x4ac14b40498092)) (q (w 0x1dac47540c981ce 0xa643928237049a 0x1f6c290850f03c6 0x46437889eb002e) (w 0x1241c9863b0e96 0x3ec1c982dd01ce 0x56207dc32d0726 0xa3a025c1130096)))) (q (q (q (w 0x46c08484ad096a 0x12c3a489c704ee 0xe4c31d8acf0e96 0xb7411e80fb0092) (w 0xcb418b832d0726 0xbaa024c3930742 0x13d40ad404b8666 0x4ae28f804881f7)) (q (w 0x2da0acc52b0091 0x1220adc6451032 0x56c02441a981f6 0xe4c0d4863109b2) (w 0x9b41aa82ae82b7 0x4c62a18130836b 0x56c03781470df5 0x4c437d41478726))) (q (q (w 0x4c60ad839300de 0xc9c2f789d9033d 0x75c295801703da 0x4ac37c8131028e) (w 0x56c04a804900de 0x206408c40958726 0xe4c04a86450c62 0xccc02c40958092)) (q (w 0xcb4033839280b3 0x14ac2df866280cf 0x125438d819b0e52 0xe4c28f813d099a) (w 0x25407d806500ce 0x256c2e740678092 0x354211872e81f7 0x674289412b8e42))))) (q (q (q (q (w 0x20b42e8413186d6 0x4ae2ee85cf0256 0x93c1b3827b0b75 0x4c42ee827d0256) (w 0x3440d4806500d2 0x147c2958057002e 0x19c04a80490726 0x3540ca872e80af)) (q (w 0x22a06ac01701a2 0xc6406a40c38186 0x356295851f0116 0x194034819b01f5) (w 0x5c06a80470f26 0xe4c03380570a56 0xe4a023c049012a 0x1394024405786e2))) (q (q (w 0x20b40474065808e 0x18cc02486450c6e 0x19e023863502b2 0x178c1aa82af07cd) (w 0x147c4238643049e 0x1940ac863300ce 0x11e0238049012a 0x1a5435585430231)) (q (w 0x1a92032c0470726 0x1aac2a1839306b6 0x102c0d34067808e 0x1ac460860b0d32) (w 0x5c35585430196 0x19403383e30a56 0x11e02480470c56 0x14bc02340498a5a)))) (q (q (q (w 0x19e291804680cb 0x11a035c2bd008d 0x542047c06b16c2 0x207c3a5895911c6) (w 0x1d2438285330e2e 0x1ac26b80670092 0x11c032808f0726 0xe4c024809880cb)) (q (w 0x11e02380650d2e 0x7b44ec890302e5 0xd2024c50d040e 0x12407181830af6) (w 0x1260c2812e806b 0x1ef2032c1ad01b6 0x87403081ab1476 0xa640f48257030e))) (q (q (w 0x4240c1814501fe 0x147c01a81af00ca 0x11c013803301a2 0xed42968085019a) (w 0x1540dd40618726 0xc3409d4055867e 0x1ca400a801b0bfa 0x15409a813d099a)) (q (w 0x16d200ac0470726 0x17cc2e7818513b2 0xf2458685d880ab 0xa1c08784fb02da) (w 0x147c3ab83610bfa 0x4f426687590e36 0x54010803301a2 0x18402380270726)))))))) (q (q (q (q (q (q (q (w 0x1fa00ac32d062e 0x6b44298185001a 0x61a032c447037e 0xf24032814509f6) (w 0x1eb40d780d103d2 0xcc02e83670112 0x18400a8021006a 0x15a00ac047004e)) (q (w 0x5ca01ac015065a 0x15e0bb850d1686 0x15c148812d066d 0x19142a1835a80af) (w 0x186073829880bb 0x4c00d80b51405 0x18dc02b805d0c7e 0x1ec1b840138c8a))) (q (q (w 0x5400986450a86 0x4a02bc393008e 0xe4c0238015036a 0x93c2f14013806a) (w 0x15c32188470026 0x9c00a80210066 0x6240b54013808e 0x5940408162802b)) (q (w 0xcb428f81dc806b 0x5aa02bc393008f 0x58400a405d839e 0x20dc02040158026) (w 0x4a400a4041802e 0x28c3db40658026 0x1644336852b0a3e 0x3b409381910326)))) (q (q (q (w 0x5aa033c01301fa 0x84032404f809e 0x47428f804080cb 0xe4c0098021002a) (w 0x1641c983b500ca 0x7b409c829c80b3 0x3141c940658042 0xd403a816480d7)) (q (w 0xe00980590006 0x6340a189850051 0x3f407681270312 0xa60098003065a) (w 0x36c003821900c1 0x11c020403583ea 0xa403580350083 0x17e2014c0210726))) (q (q (w 0x1d2c3a4876b0412 0xd626b80370e4a 0xe4c290852b027a 0x30a01bc0130f62) (w 0x12d431440478666 0x634256828d0cda 0x6240c881930822 0x3f407c80ed024e)) (q (w 0x1662908013065a 0x14ac3d78035016d 0xe4c290805900fa 0x4c01b832d0052) (w 0x57a01ac393008e 0x3cc11582250756 0xde05d80b3014e 0x26dc25a822300a1))))) (q (q (q (q (w 0x9dc07381990022 0x13340188037022a 0xe4c28f83f9027a 0x10741968021002e) (w 0xd40a580290776 0x972018c0130b26 0x135c38b8725110e 0x164c0188037827a)) (q (w 0x5c1c980150776 0x4c0a58021006a 0x26dc06481808063 0x11f40db82f506fe) (w 0x217c46588130a3e 0xd0c25384a90e1a 0xdc03e8169005a 0x5a40b580d90776))) (q (q (w 0xe4c0a58031000a 0xd400b80290026 0x19a002c05f0042 0xe4c090825309ae) (w 0x1c5a016c013000a 0xdf428f82a504ba 0x17d428f837a8063 0xc4397869b0e4a)) (q (w 0x8400b813d09ae 0x3e401688c50776 0xe4c0148035000a 0x13c02e40058026) (w 0x2fc0d981328053 0x84026823f0212 0x5d455e87d4805b 0x204c0c5802d01a6)))) (q (q (q (w 0x94001832902fe 0x14009816302ca 0xb601080408007 0x194c018c4d904a5) (w 0xd607e80ed0242 0x94c30a817b0b9d 0xc4388401b8036 0xd4446801b0dda)) (q (w 0xb600580f9005a 0x3e4076838d024d 0x5e42f9403181fa 0x2d4426682530c2a) (w 0x1c4201acabf06d6 0xd43978617063e 0x9c01888a710be 0xb407c832d0226))) (q (q (w 0xe4c00980050006 0xb8c03c8130806b 0xefc1298abd0966 0x484093818d0312) (w 0xe4c0168035118a 0xc07c80fd01da 0x17ca016c0050026 0x185400d8179111a)) (q (w 0xf412981210e22 0x1400180f9005a 0x62408b40038026 0x6e00a8028800b) (w 0x18c04e837903e9 0x2d0c14e89170372 0x5841c9881303ce 0x49407380110296)))))) (q (q (q (q (q (w 0x59401280150252 0x84009800302c6 0x147c02183168023 0xd9c04d402d8006) (w 0xcb4203802d06b2 0x52c09480110cfa 0x940108393002a 0xc009816302ca)) (q (w 0x8407280288023 0x44009816302ca 0x28fc055814e802b 0x84008801501e2) (w 0x4c0b18165004a 0x4408e801a8023 0x840b18165004a 0x6244c240118026))) (q (q (w 0x3f400ac0ed031a 0x16ca00dc0130022 0x9607e80ed0286 0x1945568277015d) (w 0x64c3e5814102aa 0x3b409081890322 0x8400880fd01f2 0xd62014c01300ae)) (q (w 0xe4c01482d302fa 0x3e40018407065a 0xa602b80130022 0x46c295823d007d) (w 0x1e82016c5ff093e 0x99c2408421073e 0x3e4295811101d2 0xd600180130022)))) (q (q (q (w 0x136434a83d90bdd 0xb401a8017027a 0x841c980290036 0x4407c8003080e) (w 0xe4c1d780570026 0x104c54a401b865a 0x6243e5814102aa 0x3f407681210292)) (q (w 0x61401080130022 0x41a014c0570036 0xb5c1f580c70432 0xa406c8167003a) (w 0x4c00880fd01f2 0x6e001801b030a 0x200200ec11b0475 0x4400e804b0b82))) (q (q (w 0x147c021808c803b 0x6c001801d03c6 0x1d641b086a4803b 0x4f426687570bfa) (w 0x46c4008243002e 0x25c00e83930bfe 0x4c008802101f2 0xd62014c0030036)) (q (w 0x7400d81e306ce 0x4407c8003080e 0xa4025401d8026 0x1142ce401d803a) (w 0x134c26685910b66 0x4840c4825309ae 0x3f400d801d118a 0x4c001801101da))))) (q (q (q (q (w 0x462cc80038726 0x1162009c00306ed 0x77c392401b8006 0x40200ec5f50e5a) (w 0x3c38f402988b2 0x1dc25f85470dd6 0x77c321400f804e 0x4dc05b402d8c76)) (q (w 0x218c1228326806b 0x41201bc39301de 0x17ba01ec101031e 0xc8c2f4403f8b5e) (w 0xc9c37c40418f1a 0x10431540439542 0xe4c06780428083 0x4c08f8011002e))) (q (q (w 0xe4c01f801b0042 0xfe0108013002e 0xe4c01f802d0bc5 0x8400980170036) (w 0x4c00b80410022 0xda016c0210726 0x4c01080170036 0xfe05b80378022)) (q (w 0x1c5c1208ad30031 0x1cc433087490e4a 0x5c01f84d70bf2 0x6c00883930026) (w 0xec00340198042 0x13bc03f81e9094e 0x1cc1a08513038a 0x85c163847f11f6)))) (q (q (q (w 0xc1bb8017076e 0x2dc3b383670042 0x17e43a4825b0482 0x4fc01b801b0022) (w 0xb4001801906ee 0xe4c05682d50042 0xdc01a80370036 0x2cc400cc0030726)) (q (w 0x1a8426b80b70042 0x841c9801b0032 0x6c162801c8033 0x440098017106e) (w 0x640a580210726 0xd600d8100805b 0x52c01a802f062d 0xb401fc0110036))) (q (q (w 0x109200cc019006e 0x6435084d70042 0x6600d80210726 0x8b2016c1b10bf1) (w 0x1060f3829d046e 0x240c01d81e1032d 0x8400c80330006 0x10409740438726)) (q (w 0x6b401681a30086 0x2c08f80330726 0xc22c80210032 0x10618a80b6805b) (w 0x12fc0b885d501c6 0x202c021863b0bf2 0xc22c802d0212 0xb52016c0110032))))))) (q (q (q (q (q (q (w 0x14a021c01b0762 0xeec019805b001e 0x12a40fd400f8016 0x2cfc06f803b03ee) (w 0xd0c102809303ce 0x255c42f8063003e 0x2841e980fd0062 0x5fc50880791026)) (q (w 0xe4c1b78abf001e 0x64016814b004e 0x4400d80030042 0x218c07084be801f) (w 0x27c05b826b020a 0x9c1c981ed0046 0xb4010801b0066 0x2c00888370006))) (q (q (w 0x72005c00f0032 0xe4c008800b157e 0xb40a58033004e 0x2e00d80210032) (w 0xcc0058037007d 0x10c01680210032 0x9ac0fe400b8726 0x5c068803c801f)) (q (w 0x41405b40198026 0x944878152803b 0x7e0058003111a 0x12011c17f077d) (w 0x1600a890f01d6 0x2c08e888d0006 0x1d5c01586f8802b 0xec400f40258e92)))) (q (q (q (w 0x474001888d000a 0x276402440058016 0x64212402b8016 0x6c1c986850172) (w 0x53405b40198042 0x297c11a402d869a 0xb403840318e8a 0x9c1c9806f0062)) (q (w 0x1a1400c801d044e 0xaa00cc01b0726 0x6600c802d81c6 0x2c6412281e5065d) (w 0x2612018c0210726 0x20c0ab8123150e 0xce00581091432 0xab413581190dd9))) (q (q (w 0x5c1c985990032 0xcc010800306ee 0x6600c80330a1a 0x6600c83b10069) (w 0x4405b810304d5 0x215c0108013002e 0x640a583bb0726 0x2c64036814c8067)) (q (w 0x942ee40358726 0x4400e803506ae 0x14195801b0a22 0xe4c42b8033004e) (w 0x50c0a940058032 0x54048808b0762 0x14001888d13be 0x9aa00ac0190016))))) (q (q (q (q (w 0x27c0a580b7055a 0xc01080170726 0x6400a80130022 0x4e0c2800a8023) (w 0x4400982f71011 0x52c00280db002a 0x1a002c00b0032 0x4600589d90026)) (q (w 0x3d40b780f302b9 0x42c0c440138006 0xc075815d021a 0x1e5400980110212) (w 0x46005802b0212 0x2c6452f80690061 0x6c00883930c4e 0x4e00d83170023))) (q (q (w 0x5631385a304d5 0x166435587eb01b9 0x6600183770042 0x841bb81a1002d) (w 0xc2cc80ef04d6 0x56009802d002a 0x28640ab80070001 0x2c00180150182)) (q (w 0x1c5c569861a8003 0x3c0008019015a 0x11640108377002e 0x55c0d240018006) (w 0x2c0848a190106 0x3c00080a4800f 0xddc00b859908b2 0x1c1dd80210006)))) (q (q (q (w 0x4c01680070a1a 0x151c00d80bc8003 0x6440c987cb0b6a 0x4462811d02fe) (w 0x60058393000a 0x6140a280db025d 0x44002c00b0002 0x1600180050082)) (q (w 0x276402a85470cd9 0x2c0c280f7010e 0x11641a88034800f 0x297c58c8021002e) (w 0x3e001800706ee 0x3c08288c50045 0x2c1d88005023a 0x120400680d6801f))) (q (q (w 0x3c13680db005e 0xec422c80070152 0x52c0058001030a 0x7a003c003000a) (w 0x340c08a87130a 0x40c2809713b2 0x1c002814b0016 0xc0038028801b)) (q (w 0x45c23580b0800f 0x3ac0c4818d021a 0x1c1f388c502fe 0x1408e800d0152) (w 0x6001800b0002 0xe00085510012 0x2dc00084d30071 0x3930006)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h126 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1267,Z2286,Z3938⟩,⟨(R Z349 u87 87),(R u96 Z1529 96),Z2652,(R Z4027 u87 87)⟩,⟨Z595,Z1854,(R (R Z2934 u59 59) u185 185),Z4116⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3317,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1331 82),(R (R Z2380 u109 109) u126 126),Z3958⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R Z2722 u181 181),Z4044⟩,⟨Z645,(R u98 Z1944 98),(R u127 (R u123 Z3050 123) 127),(R (R Z4132 u109 109) u126 126)⟩,⟨Z934,(R u98 Z2157 98),Z3639,Z934⟩⟩,⟨⟨(R Z193 u66 66),Z1404,Z2472,Z3978⟩,⟨Z497,(R u98 Z1740 98),Z2782,Z4061⟩,⟨Z705,(R (R Z2009 u111 111) u119 119),(R Z3123 u128 128),(R Z4152 u126 126)⟩,⟨Z1025,Z2211,Z3899,Z1025⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1471 u157 157),(R u34 (R u18 Z2560 18) 34),Z4005⟩,⟨Z547,Z1795,(R Z2881 u184 184),Z4099⟩,⟨(R (R Z772 u80 80) u111 111),Z2042,(R u63 Z3234 63),(R (R Z772 u80 80) u111 111)⟩,⟨Z1182,Z2256,Z3918,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1280,(R Z2302 u173 173),(R Z3943 u87 87)⟩,⟨Z382,(R u63 Z1568 63),Z2673,(R Z4031 u87 87)⟩,⟨(R Z613 u80 80),Z1881,(R u123 Z2953 123),Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),Z2077,Z3328,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u59 59) u155 155),(R u63 Z2392 63),(R Z3963 u87 87)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1692 65) 98),Z2745,Z4048⟩,⟨Z652,Z1958,(R u127 (R u123 Z3057 123) 127),Z4137⟩,⟨(R Z964 u87 87),(R u98 Z2163 98),Z3756,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1426 96),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3982 u87 87)⟩,⟨Z512,Z1751,(R u63 Z2811 63),Z4080⟩,⟨Z717,Z2016,(R u63 Z3128 63),Z4156⟩,⟨Z1039,Z2223,Z3905,Z1039⟩⟩,⟨⟨Z308,Z1481,(R u98 (R u82 Z2586 82) 98),Z4012⟩,⟨Z556,(R u34 Z1815 34),Z2898,Z4103⟩,⟨(R (R Z776 u95 95) u111 111),Z2046,(R u63 Z3239 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 Z1226 96),Z2261,Z3923,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1286,Z2333,Z3949⟩,⟨Z398,(R u63 Z1573 63),Z2690,Z4036⟩,⟨(R Z617 u80 80),(R Z1903 u109 109),Z2978,(R Z4124 u109 109)⟩,⟨(R u82 Z901 82),(R Z2115 u109 109),Z3488,(R u82 Z901 82)⟩⟩,⟨⟨Z146,Z1370,(R u63 Z2399 63),Z3969⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z4053⟩,⟨(R Z669 u109 109),(R Z1983 u167 167),(R u123 Z3068 123),Z4141⟩,⟨(R u82 Z997 82),Z2183,Z3813,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1437 96),Z2511,Z3992⟩,⟨Z531,Z1769,(R u63 Z2820 63),(R Z4084 u109 109)⟩,⟨(R Z721 u80 80),Z2021,(R u63 Z3138 63),Z4160⟩,⟨(R Z1075 u87 87),Z2235,Z3909,(R Z1075 u87 87)⟩⟩,⟨⟨Z328,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u59 59) u179 179),(R Z4018 u87 87)⟩,⟨Z562,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z4108⟩,⟨Z782,Z2053,(R u63 Z3246 63),Z782⟩,⟨Z1235,Z2267,Z3929,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1323 82),Z2370,Z3954⟩,⟨(R Z403 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2697,(R Z4040 u109 109)⟩,⟨Z628,(R u98 Z1937 98),(R Z3016 u126 126),(R Z4128 u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),Z3613,(R u82 Z914 82)⟩⟩,⟨⟨Z175,Z1397,(R Z2456 u176 176),Z3974⟩,⟨Z472,(R u98 Z1735 98),Z2767,Z4057⟩,⟨(R Z694 u142 142),Z1997,(R (R Z3094 u59 59) u188 188),Z4148⟩,⟨(R u82 Z1010 82),(R (R Z2196 u59 59) u171 171),Z3866,(R u82 Z1010 82)⟩⟩,⟨⟨Z249,Z1447,Z2538,(R Z3997 u109 109)⟩,⟨Z543,Z1789,(R u63 Z2826 63),Z4092⟩,⟨(R Z748 u143 143),Z2031,(R Z3199 u190 190),(R Z4164 u126 126)⟩,⟨(R Z1151 u151 151),Z2252,Z3914,(R Z1151 u151 151)⟩⟩,⟨⟨Z335,Z1507,(R u123 Z2628 123),(R Z4023 u87 87)⟩,⟨(R Z588 u140 140),(R u98 Z1839 98),Z2912,Z4112⟩,⟨Z790,Z2057,(R u63 Z3267 63),Z790⟩,⟨Z1248,Z2272,Z3934,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1268,(R Z2297 u173 173),(R Z3939 u126 126)⟩,⟨(R Z350 u87 87),(R u96 Z1538 96),Z2655,(R Z4028 u87 87)⟩,⟨Z599,Z1866,(R (R Z2935 u59 59) u185 185),Z4117⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3318,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R u63 Z2385 63),Z3959⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z2732,Z4045⟩,⟨Z646,(R u98 Z1948 98),(R u127 (R u123 Z3051 123) 127),Z4134⟩,⟨Z935,(R u98 Z2158 98),Z3641,Z935⟩⟩,⟨⟨Z194,Z1414,(R (R Z2482 u111 111) u128 128),Z3979⟩,⟨Z498,(R u98 Z1742 98),(R (R Z2804 u86 86) u126 126),Z4062⟩,⟨Z707,(R (R Z2010 u111 111) u119 119),(R u63 Z3125 63),Z4153⟩,⟨Z1027,(R u123 Z2212 123),(R Z3900 u87 87),Z1027⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1473 u157 157),(R u34 (R u18 Z2561 18) 34),Z4006⟩,⟨Z550,Z1796,(R Z2883 u184 184),Z4100⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2043,(R u63 Z3235 63),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1188,Z2257,Z3919,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1282,Z2329,Z3944⟩,⟨Z385,(R u63 Z1569 63),Z2678,(R Z4032 u87 87)⟩,⟨(R Z614 u80 80),Z1882,(R Z2963 u125 125),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3412,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u59 59) u155 155),(R u63 Z2394 63),Z3964⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2747 u119 119) u125 125),(R Z4049 u126 126)⟩,⟨Z656,Z1961,(R u127 (R u123 Z3061 123) 127),Z4138⟩,⟨(R Z965 u87 87),Z2166,Z3773,(R Z965 u87 87)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1427 96),(R (R Z2487 u80 80) u128 128),Z3983⟩,⟨Z518,Z1752,(R u63 Z2814 63),Z4081⟩,⟨(R Z718 u80 80),Z2018,(R u63 Z3135 63),(R Z4157 u126 126)⟩,⟨Z1069,Z2229,Z3906,Z1069⟩⟩,⟨⟨Z309,Z1490,(R u98 (R u82 Z2587 82) 98),Z4014⟩,⟨Z557,(R u98 Z1826 98),Z2901,(R Z4104 u109 109)⟩,⟨Z778,Z2047,(R u63 Z3240 63),Z778⟩,⟨Z1227,Z2262,Z3924,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1297 18),Z2339,Z3950⟩,⟨(R Z400 u80 80),(R u96 Z1643 96),Z2691,Z4037⟩,⟨Z618,(R u34 Z1911 34),Z2990,(R Z4125 u109 109)⟩,⟨(R u82 Z903 82),(R Z2116 u109 109),Z3496,(R u82 Z903 82)⟩⟩,⟨⟨Z158,(R u123 Z1387 123),(R u63 Z2401 63),Z3970⟩,⟨(R u65 Z452 65),(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125),Z4054⟩,⟨(R Z670 u109 109),Z1985,Z3071,Z4142⟩,⟨(R u82 Z1007 82),(R (R Z2191 u59 59) u171 171),Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1438 96),Z2513,Z3994⟩,⟨Z539,Z1777,(R u63 Z2821 63),Z4086⟩,⟨(R Z723 u80 80),Z2025,(R u63 Z3139 63),(R Z4161 u126 126)⟩,⟨(R u18 Z1094 18),Z2240,Z3911,(R u18 Z1094 18)⟩⟩,⟨⟨Z330,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),(R Z4020 u87 87)⟩,⟨Z563,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z4109⟩,⟨Z784,Z2054,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z784⟩,⟨Z1236,Z2268,(R Z3930 u109 109),Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1325 82),(R (R Z2376 u109 109) u126 126),Z3955⟩,⟨(R Z404 u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2699,Z4041⟩,⟨Z633,(R u98 Z1938 98),(R Z3017 u126 126),(R Z4129 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u98 Z2148 98),Z3632,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨Z184,Z1398,(R Z2458 u176 176),Z3975⟩,⟨(R Z484 u2 2),(R u98 Z1736 98),Z2768,Z4058⟩,⟨(R Z695 u142 142),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),Z4149⟩,⟨(R u82 Z1011 82),(R u123 Z2199 123),Z3895,(R u82 Z1011 82)⟩⟩,⟨⟨Z261,Z1452,Z2539,(R Z3998 u109 109)⟩,⟨Z544,Z1790,Z2859,Z4094⟩,⟨(R Z749 u143 143),Z2039,(R Z3200 u190 190),Z4165⟩,⟨(R Z1153 u151 151),Z2253,Z3915,(R Z1153 u151 151)⟩⟩,⟨⟨Z341,Z1509,(R u123 Z2634 123),(R (R Z4024 u87 87) u109 109)⟩,⟨(R Z590 u140 140),(R u98 Z1840 98),Z2919,(R Z4113 u126 126)⟩,⟨Z792,Z2059,(R u63 Z3269 63),Z792⟩,⟨Z1251,Z2273,Z3935,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,(R Z2299 u173 173),Z3940⟩,⟨(R Z351 u87 87),(R (R Z1551 u86 86) u126 126),Z2664,(R Z4029 u87 87)⟩,⟨Z607,Z1867,(R u123 Z2940 123),Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),Z2070,Z3325,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1341,(R u63 Z2388 63),(R Z3960 u126 126)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z2733,Z4046⟩,⟨Z647,(R u98 Z1949 98),(R u127 (R u123 Z3055 123) 127),Z4135⟩,⟨Z937,(R u98 Z2160 98),Z3651,Z937⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1421 96),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3980 u126 126)⟩,⟨(R Z509 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z2805 u86 86) u126 126),Z4063⟩,⟨Z714,Z2011,(R u63 Z3126 63),Z4154⟩,⟨Z1037,(R u123 Z2216 123),Z3901,Z1037⟩⟩,⟨⟨Z300,Z1478,(R u98 (R u82 Z2577 82) 98),Z4008⟩,⟨Z551,Z1799,(R Z2884 u184 184),(R Z4101 u126 126)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2044,(R u63 Z3236 63),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1192,Z2258,Z3921,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1283,Z2331,Z3945⟩,⟨Z386,(R u63 Z1571 63),Z2679,(R (R Z4033 u87 87) u126 126)⟩,⟨Z615,Z1894,Z2965,Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z2100,Z3417,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u59 59) u155 155),(R u63 Z2396 63),Z3965⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨Z658,(R Z1979 u167 167),(R u127 (R u123 Z3062 123) 127),Z4139⟩,⟨(R Z966 u87 87),Z2170,Z3774,(R Z966 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1432 96),Z2488,Z3984⟩,⟨Z519,Z1763,(R u63 Z2815 63),Z4082⟩,⟨(R Z719 u80 80),Z2019,(R u63 Z3136 63),Z4158⟩,⟨(R (R Z1070 u86 86) u87 87),Z2230,Z3907,(R (R Z1070 u86 86) u87 87)⟩⟩,⟨⟨Z310,(R Z1494 u95 95),Z2594,(R Z4016 u126 126)⟩,⟨Z559,(R u98 Z1827 98),Z2904,Z4105⟩,⟨Z779,Z2051,(R u63 Z3244 63),Z779⟩,⟨(R u96 Z1228 96),Z2265,Z3927,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1316 82),Z2345,(R Z3951 u109 109)⟩,⟨(R Z401 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2695,Z4038⟩,⟨Z621,(R u98 Z1932 98),Z3001,(R Z4126 u109 109)⟩,⟨(R u82 Z907 82),Z2117,Z3553,(R u82 Z907 82)⟩⟩,⟨⟨Z159,(R Z1388 u95 95),(R u63 Z2402 63),(R Z3971 u109 109)⟩,⟨Z460,(R u98 Z1731 98),Z2753,(R Z4055 u109 109)⟩,⟨Z671,Z1988,(R (R Z3092 u59 59) u188 188),Z4144⟩,⟨(R u82 Z1008 82),(R (R Z2193 u59 59) u171 171),Z3848,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1439 96),Z2525,Z3995⟩,⟨Z541,Z1778,(R u63 Z2823 63),Z4090⟩,⟨Z724,Z2027,(R u63 Z3140 63),Z4162⟩,⟨Z1142,Z2242,Z3912,Z1142⟩⟩,⟨⟨Z331,(R (R Z1499 u95 95) u125 125),(R u123 Z2622 123),(R Z4021 u87 87)⟩,⟨Z564,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4110⟩,⟨Z786,Z2055,(R u63 Z3265 63),Z786⟩,⟨Z1239,Z2269,Z3931,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),(R (R Z2378 u109 109) u126 126),Z3956⟩,⟨(R Z405 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2700,Z4042⟩,⟨Z634,(R u98 Z1942 98),(R u127 (R u123 Z3045 123) 127),(R Z4130 u109 109)⟩,⟨Z917,(R u98 Z2152 98),Z3635,Z917⟩⟩,⟨⟨(R Z190 u66 66),Z1402,(R Z2459 u176 176),Z3976⟩,⟨Z486,(R u98 Z1737 98),Z2769,Z4059⟩,⟨Z703,(R Z2006 u111 111),(R u123 Z3105 123),Z4150⟩,⟨(R u82 Z1012 82),Z2200,Z3896,(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R Z1469 u157 157),(R u34 (R u18 Z2551 18) 34),Z4000⟩,⟨Z545,Z1791,Z2862,Z4096⟩,⟨(R Z750 u143 143),Z2040,(R Z3201 u190 190),(R Z4166 u126 126)⟩,⟨(R Z1154 u151 151),Z2254,Z3916,(R Z1154 u151 151)⟩⟩,⟨⟨Z344,Z1510,(R Z2643 u119 119),(R Z4025 u87 87)⟩,⟨Z593,(R u98 Z1841 98),Z2922,(R Z4114 u109 109)⟩,⟨Z795,Z2060,(R u63 Z3270 63),Z795⟩,⟨Z1260,Z2274,Z3936,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,(R Z2300 u173 173),Z3942⟩,⟨Z353,(R u63 Z1566 63),Z2665,(R Z4030 u87 87)⟩,⟨(R Z612 u80 80),Z1875,(R u123 Z2952 123),Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),Z2076,Z3327,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1349,(R u63 Z2390 63),Z3962⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),Z2736,Z4047⟩,⟨Z650,(R u98 Z1950 98),(R u127 (R u123 Z3056 123) 127),Z4136⟩,⟨Z951,(R u98 Z2161 98),Z3670,Z951⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1425 96),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3981 u87 87)⟩,⟨(R Z510 u66 66),Z1746,(R u63 Z2808 63),(R Z4064 u126 126)⟩,⟨Z716,Z2013,(R u63 Z3127 63),Z4155⟩,⟨Z1038,(R Z2218 u111 111),Z3902,Z1038⟩⟩,⟨⟨Z306,Z1479,(R u98 (R u82 Z2583 82) 98),Z4010⟩,⟨Z555,(R u34 Z1802 34),Z2897,(R Z4102 u126 126)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2045,(R u63 Z3238 63),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1225 96),Z2259,(R Z3922 u87 87),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1285,Z2332,Z3948⟩,⟨Z391,(R u63 Z1572 63),Z2680,Z4034⟩,⟨(R Z616 u80 80),(R Z1900 u109 109),Z2966,(R Z4123 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2112 u109 109),Z3418,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z139,(R (R Z1367 u59 59) u155 155),(R u63 Z2398 63),Z3968⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),(R Z2749 u119 119),Z4052⟩,⟨(R Z666 u109 109),(R Z1982 u167 167),(R u127 (R u123 Z3063 123) 127),(R Z4140 u126 126)⟩,⟨Z970,Z2181,Z3800,Z970⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1433 96),Z2499,Z3986⟩,⟨Z522,Z1766,(R u63 Z2817 63),(R Z4083 u109 109)⟩,⟨(R Z720 u80 80),Z2020,(R u63 Z3137 63),Z4159⟩,⟨(R (R Z1072 u86 86) u87 87),Z2233,(R Z3908 u109 109),(R (R Z1072 u86 86) u87 87)⟩⟩,⟨⟨Z320,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u59 59) u179 179),(R Z4017 u87 87)⟩,⟨Z561,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4107⟩,⟨Z781,Z2052,(R u63 Z3245 63),Z781⟩,⟨(R (R Z1231 u86 86) u87 87),Z2266,Z3928,(R (R Z1231 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1319 82),Z2368,Z3952⟩,⟨Z402,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2696,Z4039⟩,⟨Z622,(R u98 Z1936 98),(R Z3013 u126 126),(R Z4127 u109 109)⟩,⟨(R u82 Z909 82),(R u34 Z2137 34),Z3560,(R u82 Z909 82)⟩⟩,⟨⟨Z172,Z1394,Z2435,Z3972⟩,⟨Z471,(R u98 Z1732 98),Z2755,Z4056⟩,⟨Z674,Z1991,(R (R Z3093 u59 59) u188 188),Z4146⟩,⟨(R u82 Z1009 82),(R (R Z2195 u59 59) u171 171),Z3854,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1444,Z2537,Z3996⟩,⟨Z542,Z1779,(R u63 Z2824 63),Z4091⟩,⟨(R Z747 u143 143),Z2028,(R Z3198 u190 190),Z4163⟩,⟨Z1148,Z2250,Z3913,Z1148⟩⟩,⟨⟨Z333,Z1500,Z2623,(R Z4022 u87 87)⟩,⟨Z565,(R u98 Z1838 98),(R Z2911 u128 128),Z4111⟩,⟨Z788,Z2056,(R u63 Z3266 63),Z788⟩,⟨Z1247,Z2270,Z3933,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),(R (R Z2379 u109 109) u126 126),Z3957⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),Z2706,Z4043⟩,⟨Z637,(R u98 Z1943 98),(R u127 (R u123 Z3049 123) 127),(R Z4131 u109 109)⟩,⟨Z922,(R u98 Z2154 98),Z3637,Z922⟩⟩,⟨⟨(R Z191 u66 66),Z1403,(R Z2460 u176 176),Z3977⟩,⟨Z491,(R u98 Z1739 98),Z2776,Z4060⟩,⟨Z704,(R (R Z2008 u111 111) u119 119),(R u123 Z3107 123),(R Z4151 u126 126)⟩,⟨Z1023,(R u123 Z2204 123),Z3897,Z1023⟩⟩,⟨⟨Z288,(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),Z4004⟩,⟨Z546,Z1793,(R Z2880 u184 184),Z4098⟩,⟨Z761,Z2041,(R u63 Z3232 63),(R Z4167 u126 126)⟩,⟨(R Z1155 u151 151),Z2255,(R Z3917 u126 126),(R Z1155 u151 151)⟩⟩,⟨⟨(R Z347 u87 87),(R u96 Z1527 96),Z2647,(R Z4026 u87 87)⟩,⟨Z594,Z1852,(R (R Z2933 u59 59) u185 185),Z4115⟩,⟨(R u18 (R u1 Z833 1) 18),Z2063,(R u63 Z3272 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1262,Z2280,Z3937,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
