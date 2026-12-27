import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2562507 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 63225878470707) (lf 50583642456138) (lf 100066027552796)) (node (lf 17044108140551) (lf 103366643826858) (lf 127558852821158) (lf 119858981978166)) (node (lf 53328528793629) (lf 58829979639883) (lf 1990771) (lf 133055269191766)) (node (lf 1400875) (lf 8855446076609772716176) (lf 3195205) (lf 1400875))) (node (node (lf 1400987) (lf 16443154611) (lf 68725987057749) (lf 12214255646)) (node (lf 84122774184073) (lf 103916399599773) (lf 1925227) (lf 12483076154)) (node (lf 88521223381137) (lf 7315529805) (lf 68727597867061) (lf 133055940280416)) (node (lf 7315267629) (lf 7852433429) (lf 3211625) (lf 7315267629))) (node (node (lf 43433863667727) (lf 100617327796375) (lf 53332488683600) (lf 12214255651)) (node (lf 1269787) (lf 1745097) (lf 132507057873101) (lf 15704342592)) (node (lf 1482925) (lf 114363102478534) (lf 136904835801273) (lf 136354877866086)) (node (lf 97318524477583) (lf 119311441748167) (lf 9664200720) (lf 97318524477583))) (node (node (lf 7674638247921714299016) (lf 136901614297269) (lf 133056343867619) (lf 117659421818926)) (node (lf 121508719730837) (lf 126458200129735) (lf 843823) (lf 123159127523406)) (node (lf 1384489) (lf 132505178595533) (lf 3350935) (lf 1384489)) (node (lf 62126769446929) (lf 66526963769369) (lf 100065759117336) (lf 62126769446929)))) (node (node (node (lf 92919001391241) (lf 133602945179827) (lf 121510733439179) (lf 113260167282716)) (node (lf 30238650327059) (lf 1548349) (lf 66528037642343) (lf 126456051843126)) (node (lf 35736342749201) (lf 13893214411) (lf 63228495937586) (lf 14630559834)) (node (lf 11745468587) (lf 102157552558725185994768402) (lf 3211591) (lf 11745468587))) (node (node (lf 10537279629) (lf 12685058197) (lf 123709890977997) (lf 13825064990)) (node (lf 101715631349911) (lf 103915929829532) (lf 130307900334251) (lf 131953878499386)) (node (lf 123156108116120) (lf 14832771277) (lf 134706483601589) (lf 15436914790)) (node (lf 15906218155) (lf 14295916693) (lf 3211631) (lf 15906218155))) (node (node (lf 13892968591) (lf 100617260679318) (lf 15101305049) (lf 14362001443)) (node (lf 32437673615379) (lf 1876181) (lf 1080994218402152652) (lf 1015872)) (node (lf 1368103) (lf 113813011087502) (lf 68727262117948) (lf 136355146301546)) (node (lf 96768768655502) (lf 118761685926086) (lf 119856431841296) (lf 96768768655502))) (node (node (lf 3422724115) (lf 833265998702641304) (lf 893029) (lf 15369355310)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 7584194609) (lf 128656685744206)) (node (lf 7046897705) (lf 114912858284177) (lf 3227941) (lf 7046897705)) (node (lf 97318524493969) (lf 123709622509769) (lf 113259898847256) (lf 97318524493969)))) (node (node (node (lf 109962438312073) (lf 133053122248883) (lf 120960977551514) (lf 15369207836)) (node (lf 47832447049751) (lf 68723839311931) (lf 136905372803303) (lf 136351656640566)) (node (lf 35736342732825) (lf 129207314800843) (lf 134156727894194) (lf 131956025983066)) (node (lf 15772000427) (lf 133605092925651) (lf 3342667) (lf 15772000427))) (node (node (lf 95118293082253) (lf 31339772796951) (lf 123709890928797) (lf 1875998)) (node (lf 119307280490633) (lf 35738154827808) (lf 129758144512170) (lf 548928)) (node (lf 352291) (lf 8707854109071898132620) (lf 66528305946681) (lf 16242221170)) (node (lf 15906349229) (lf 14832803989) (lf 3187075) (lf 15906349229))) (node (node (lf 114908697059469) (lf 35737953558553) (lf 15101206689) (lf 16107044899)) (node (lf 14698127515) (lf 56630687948871) (lf 925803) (lf 15033172035)) (node (lf 100617059377319) (lf 62128917192783) (lf 1974497) (lf 16107143280)) (node (lf 35737416622121) (lf 1777753) (lf 128652524994576) (lf 35737416622121))) (node (node (lf 10182981059645553156114) (lf 32989308665898) (lf 2007269) (lf 133052584837166)) (node (lf 17594266632214) (lf 14564335817) (lf 16175177937) (lf 13825441870)) (node (lf 15637749927) (lf 123709085556881) (lf 3162407) (lf 15637749927)) (node (lf 132503030800529) (lf 119311441666201) (lf 126454038577176) (lf 132503030800529)))) (node (node (node (lf 1663117) (lf 7852171315) (lf 53332555817037) (lf 133051376877596)) (node (lf 14362787991) (lf 68723839311925) (lf 136904835915945) (lf 113262180548666)) (node (lf 35736342700049) (lf 1053962173398221003) (lf 68727597867123) (lf 15369764960)) (node (lf 15772115115) (lf 133055269994707) (lf 3162467) (lf 15772115115))) (node (node (lf 43432789811215) (lf 30239925518358) (lf 1008927827197264028) (lf 16241279006)) (node (lf 7969822190145161576596) (lf 680003) (lf 129207784521898) (lf 15033172032)) (node (lf 10773348927599370633250) (lf 5302214671) (lf 66527433523256) (lf 1876092)) (node (lf 3288719403) (lf 48384350765126) (lf 9663922192) (lf 3288719403))) (node (node (lf 114910844559497) (lf 66524816023605) (lf 106994141352965631956762658) (lf 102266258800686)) (node (lf 1286173) (lf 127008023060679) (lf 876647) (lf 16643981379)) (node (lf 100067236446375) (lf 62128917192777) (lf 3195139) (lf 100067236446375)) (node (lf 35737416605713) (lf 53332287348761) (lf 9664692240) (lf 35737416605713))) (node (node (lf 116560313385109) (lf 103916399648939) (lf 128108608643239) (lf 12214337590)) (node (lf 1318945) (lf 14564270217) (lf 16175145137) (lf 15369683030)) (node (lf 12416524425) (lf 132506252353681) (lf 3277107) (lf 12416524425)) (node (lf 1080961228892078224) (lf 123709622395033) (lf 136349643374616) (lf 1080961228892078224))))) (node (node (node (node (lf 2617319431) (lf 63225878437907) (lf 50583642456090) (lf 102265050841116)) (node (lf 30238650343447) (lf 103366643826842) (lf 127558852591782) (lf 123157516910646)) (node (lf 18144022437905) (lf 12175328513094859710530) (lf 63779392733266) (lf 136353804124246)) (node (lf 58827831894059) (lf 1728595) (lf 3227973) (lf 58827831894059))) (node (node (lf 1663131) (lf 12685090997) (lf 68725987057741) (lf 12482723870)) (node (lf 101715094462613) (lf 103916332548268) (lf 7315742819) (lf 15369453626)) (node (lf 123705863938201) (lf 14027432139) (lf 112434676543674628493180980) (lf 136354475212896)) (node (lf 7315365933) (lf 14564368595) (lf 3309929) (lf 7315365933))) (node (node (lf 11745239183) (lf 101167352135846) (lf 53332488683552) (lf 12482723875)) (node (lf 32437673631771) (lf 1876169) (lf 132507057873069) (lf 16107044928)) (node (lf 1876141) (lf 936862535504150670) (lf 1121530463204868280) (lf 15436054630)) (node (lf 96218744414351) (lf 119311441748119) (lf 9664225296) (lf 96218744414351))) (node (node (lf 7674638256168252850316) (lf 101717107875993) (lf 133056612303075) (lf 119858445107246)) (node (lf 6936696433977169445004) (lf 1646665) (lf 647215) (lf 13825253454)) (node (lf 3288670247) (lf 114912858316945) (lf 3178773) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 123709622509781) (lf 102264782405656) (lf 91882494582086001678942224)))) (node (node (node (lf 110511187435657) (lf 133603213615283) (lf 120960977617098) (lf 117658213859356)) (node (lf 47830836371475) (lf 35738222026805) (lf 66527500755017) (lf 128655075131446)) (node (lf 53328528793617) (lf 129207314784459) (lf 134706483716275) (lf 15369715802)) (node (lf 129204361732267) (lf 102158438002440724053245970) (lf 3162443) (lf 129204361732267))) (node (node (lf 11611021453) (lf 16443220149) (lf 123709890977949) (lf 14362001438)) (node (lf 119307817394327) (lf 35738222010417) (lf 130307900137643) (lf 133053390143546)) (node (lf 123156108116112) (lf 15906513101) (lf 1103514964915290292) (lf 15705350250)) (node (lf 12685025453) (lf 14832836821) (lf 3309935) (lf 12685025453))) (node (node (lf 113261375783055) (lf 1515577) (lf 15101305041) (lf 14630469667)) (node (lf 50029859659795) (lf 125358554317000) (lf 1080994218402152620) (lf 13825065027)) (node (lf 56628540153895) (lf 1712209) (lf 68726725247036) (lf 15704490090)) (node (lf 96218677297294) (lf 118761685926038) (lf 123154966773776) (lf 96218677297294))) (node (node (lf 5570224147) (lf 1116994424628740264) (lf 1876195) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 7583965233) (lf 131955220676686)) (node (lf 11879653543) (lf 132506252353743) (lf 3260709) (lf 11879653543)) (node (lf 132503030849705) (lf 136904298930391) (lf 117657945423896) (lf 132503030849705)))) (node (node (node (lf 1171597) (lf 133053390684339) (lf 120410617757850) (lf 126454307012636)) (node (lf 118209782161559) (lf 68723570860085) (lf 132506789404873) (lf 12214829110)) (node (lf 35736342732817) (lf 14698537163) (lf 134156727763122) (lf 133055537627226)) (node (lf 12550791339) (lf 133605361361107) (lf 3162451) (lf 12550791339))) (node (node (lf 112710479126669) (lf 30790016974886) (lf 123709890863261) (lf 15435874334)) (node (lf 119309428007061) (lf 35737886392352) (lf 1062978719843958954) (lf 13825065024)) (node (lf 417827) (lf 1695823) (lf 66528238960728) (lf 16643981413)) (node (lf 15906218125) (lf 16443416725) (lf 3219847) (lf 15906218125))) (node (node (lf 97316511015049) (lf 66524816023607) (lf 1013430876934635680) (lf 16643981347)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 925799) (lf 15435874371)) (node (lf 127005338443943) (lf 53331750412305) (lf 16644964576) (lf 136355683172466)) (node (lf 35737416622097) (lf 53332287348821) (lf 131951059927056) (lf 35737416622097))) (node (node (lf 99516339658901) (lf 32989308665882) (lf 1892455) (lf 136351119769646)) (node (lf 17594266632206) (lf 15638077641) (lf 16175177905) (lf 119861129461846)) (node (lf 12416589993) (lf 132505178579089) (lf 3244331) (lf 12416589993)) (node (lf 1080961229026328744) (lf 136903762043033) (lf 128653061865496) (lf 1080961229026328744)))) (node (node (node (lf 1269903) (lf 12416622771) (lf 68725987057755) (lf 136349911810076)) (node (lf 1253401) (lf 68723839311917) (lf 8855486620552901755048) (lf 117660227125306)) (node (lf 53328528744465) (lf 1679437) (lf 66528306159669) (lf 126458870415456)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3228003) (lf 1053944579064430763))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 995415378645057692) (lf 16643981342)) (node (lf 7969822186296669536392) (lf 811075) (lf 1941613) (lf 827456)) (node (lf 1417385) (lf 5302181903) (lf 16712114393) (lf 128658296356966)) (node (lf 3288719399) (lf 48384350765078) (lf 95667175669776) (lf 3288719399))) (node (node (lf 114910844690577) (lf 66524816023593) (lf 106994141370980030466244642) (lf 11677466670)) (node (lf 103914386186389) (lf 127008023109831) (lf 876623) (lf 1015875)) (node (lf 126455515512999) (lf 53331750363153) (lf 3285391) (lf 126455515512999)) (node (lf 62126769446957) (lf 66526426882073) (lf 85772107743256) (lf 62126769446957))) (node (node (lf 116560313417877) (lf 103916399648923) (lf 128108608413863) (lf 12214362166)) (node (lf 18144022470681) (lf 15638012041) (lf 132506789224625) (lf 126458199326806)) (node (lf 15637881001) (lf 8855446076609906966728) (lf 3309875) (lf 15637881001)) (node (lf 1466419) (lf 9150593986187843240136) (lf 10201563160) (lf 1466419))))) (node (node (node (node (lf 1543626759) (lf 92487031319405306755432466) (lf 50583642390554) (lf 10469507100)) (node (lf 47830836387863) (lf 103366643761306) (lf 127008761233574) (lf 12214640694)) (node (lf 35736342749209) (lf 120410416455883) (lf 63779392733234) (lf 14362312790)) (node (lf 10994736874783114616866) (lf 63228026200147) (lf 3293509) (lf 10994736874783114616866))) (node (node (lf 1663147) (lf 12416622741) (lf 68725987057693) (lf 524318)) (node (lf 119307280507029) (lf 103916332548252) (lf 7315742795) (lf 126456320278586)) (node (lf 123705863938193) (lf 14832738507) (lf 136905641320661) (lf 15033401440)) (node (lf 11879686315) (lf 14832804051) (lf 3244397) (lf 11879686315))) (node (node (lf 13892722831) (lf 101167352135830) (lf 53332488618016) (lf 524323)) (node (lf 50029859676187) (lf 1745101) (lf 130307900154029) (lf 16241279040)) (node (lf 1876149) (lf 114363102478478) (lf 68727262249052) (lf 131957099724906)) (node (lf 96768768688294) (lf 119311441649815) (lf 113259361976336) (lf 96768768688294))) (node (node (lf 7674638256168252850312) (lf 136901614297257) (lf 827491) (lf 123156980039726)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 13503521123394619293742) (lf 15369617486)) (node (lf 3825606697) (lf 123709085573321) (lf 3178789) (lf 3825606697)) (node (lf 97318524526737) (lf 136903762043093) (lf 10201071640) (lf 97318524526737)))) (node (node (node (lf 110512261243017) (lf 133603213631667) (lf 990912328639266970) (lf 119857237147676)) (node (lf 30238650327047) (lf 35738222026797) (lf 66527500754985) (lf 131953610063926)) (node (lf 53330676293663) (lf 14698520779) (lf 133605898215603) (lf 126458467762266)) (node (lf 12550774955) (lf 102158438020455122562727954) (lf 3195211) (lf 12550774955))) (node (node (lf 13758505101) (lf 9002857885867424759956) (lf 121510733455517) (lf 14630469662)) (node (lf 101715094462601) (lf 35738154893360) (lf 129207851638955) (lf 136351925076026)) (node (lf 123156108083344) (lf 15906611405) (lf 1117027413064843444) (lf 16107044965)) (node (lf 15906250925) (lf 16443449557) (lf 3309941) (lf 15906250925))) (node (node (lf 1187857) (lf 35737953558581) (lf 15101304993) (lf 15435874339)) (node (lf 50031738740763) (lf 1630279) (lf 1067481769849749676) (lf 14362001475)) (node (lf 56628540203047) (lf 53331750412365) (lf 2040049) (lf 133057014022256)) (node (lf 1450033) (lf 118761685827734) (lf 15369109520) (lf 1450033))) (node (node (lf 3422773267) (lf 1116994424494424216) (lf 1908965) (lf 128654538260526)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 62129722695729) (lf 133054732320846)) (node (lf 12416524455) (lf 123709085573265) (lf 3309861) (lf 12416524455)) (node (lf 132503030849681) (lf 123709622509721) (lf 119856968712216) (lf 132503030849681)))) (node (node (node (lf 1269901) (lf 3825639475) (lf 1810525) (lf 128653330300956)) (node (lf 12215058583) (lf 68723570860077) (lf 132506789404841) (lf 12482773050)) (node (lf 53328528777233) (lf 15772278987) (lf 133605831098546) (lf 136354072559706)) (node (lf 129205167055019) (lf 133605361377491) (lf 3342675) (lf 129205167055019))) (node (node (lf 1171471) (lf 30790016974870) (lf 1008927827197329612) (lf 15704342558)) (node (lf 6789122479188201341064) (lf 581699) (lf 129758144315562) (lf 14362001472)) (node (lf 811043) (lf 5436465227) (lf 66528238960696) (lf 16644874360)) (node (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 83572547584016) (lf 8707709976289488486540))) (node (node (lf 114908697059465) (lf 66524279136297) (lf 1859683) (lf 1015843)) (node (lf 14698373275) (lf 118211393167559) (lf 925775) (lf 15704342595)) (node (lf 127005875314855) (lf 62128917192781) (lf 3162371) (lf 16241361010)) (node (lf 62126769446959) (lf 53332287348809) (lf 133050571571216) (lf 62126769446959))) (node (node (lf 117108525703317) (lf 32989308600346) (lf 7047274595) (lf 11677958190)) (node (lf 17594266599438) (lf 14027399305) (lf 132507057660081) (lf 123159664394326)) (node (lf 11879653513) (lf 123709085524113) (lf 3326251) (lf 11879653513)) (node (lf 1080961229026328720) (lf 123709622493337) (lf 131951596797976) (lf 1080961229026328720)))) (node (node (node (lf 1400975) (lf 12685058227) (lf 53332555816989) (lf 10469998620)) (node (lf 3246879176145877778452) (lf 68723839311901) (lf 9150634525732254580904) (lf 119859250413626)) (node (lf 53330676293657) (lf 5436448843) (lf 68727329415253) (lf 128657893703776)) (node (lf 1417261) (lf 133055538446547) (lf 3309923) (lf 1417261))) (node (node (lf 25840603750407) (lf 101717107957911) (lf 1008927826794610844) (lf 1015838)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 68727060930667) (lf 1876032)) (node (lf 1482921) (lf 114912858300615) (lf 16712114361) (lf 131956831289446)) (node (lf 3288719375) (lf 48384350666774) (lf 100065222246416) (lf 3288719375))) (node (node (lf 6493974569610265067656) (lf 66524816023577) (lf 133606435250403) (lf 11677491246)) (node (lf 121508719730843) (lf 117661570236615) (lf 876591) (lf 117661569302606)) (node (lf 126456052383911) (lf 62128917192721) (lf 3293443) (lf 126456052383911)) (node (lf 35737416572945) (lf 66526963769429) (lf 10200793112) (lf 35737416572945))) (node (node (lf 1237015) (lf 102816351084699) (lf 127008828350631) (lf 113261912113206)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 16174948529) (lf 128657222615126)) (node (lf 15637749897) (lf 8265082710607389065360) (lf 3350935) (lf 15637749897)) (node (lf 63225610018867) (lf 1794139) (lf 10469228572) (lf 63225610018867))))) (node (node (node (node (lf 2617434119) (lf 102816619602099) (lf 50033282596890) (lf 10469531676)) (node (lf 47832447000599) (lf 102816283967642) (lf 1908841) (lf 15369420854)) (node (lf 53328528793625) (lf 129206509478091) (lf 63779392602162) (lf 123159932829786)) (node (lf 102816082665643) (lf 63228026216531) (lf 3342661) (lf 102816082665643))) (node (node (lf 909820593553129612) (lf 16443187381) (lf 123709890978005) (lf 548894)) (node (lf 88520954929289) (lf 103916332482716) (lf 130307900334283) (lf 128655343566906)) (node (lf 123705863905425) (lf 15906480331) (lf 136905641320629) (lf 15435874405)) (node (lf 12684992683) (lf 16443416787) (lf 3309933) (lf 12684992683))) (node (node (lf 113811198713999) (lf 101167352037526) (lf 53332220182560) (lf 13825064995)) (node (lf 50031738724379) (lf 1876173) (lf 132507057627309) (lf 16643981376)) (node (lf 125356406571176) (lf 114363102445710) (lf 68727262249020) (lf 133056611369066)) (node (lf 96768768688270) (lf 118211661586583) (lf 117657408552976) (lf 96768768688270))) (node (node (lf 7674638256168252833928) (lf 136901614297241) (lf 860261) (lf 11677769774)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 1974385) (lf 126457662455886)) (node (lf 7046832169) (lf 132505178595529) (lf 3195173) (lf 7046832169)) (node (lf 132503030849709) (lf 119311441764505) (lf 10201096216) (lf 132503030849709)))) (node (node (node (lf 109962438246537) (lf 102266796671155) (lf 120960977617050) (lf 123155772080156)) (node (lf 47830836371463) (lf 35738222026781) (lf 108807456308923179341512744) (lf 133053121708086)) (node (lf 18143888220177) (lf 15772262603) (lf 134156727894226) (lf 128657491050586)) (node (lf 129205167038635) (lf 120410953392339) (lf 3244363) (lf 129205167038635))) (node (node (lf 13758603405) (lf 1499191) (lf 121510733389981) (lf 15033171998)) (node (lf 119307280507017) (lf 35738154893344) (lf 129758144512202) (lf 12483264570)) (node (lf 319523) (lf 15906480269) (lf 2039929) (lf 16108003440)) (node (lf 12684992653) (lf 16443482325) (lf 3252619) (lf 12684992653))) (node (node (lf 79724190736521) (lf 35737953558569) (lf 15101272273) (lf 15704342563)) (node (lf 12550643867) (lf 47834058006599) (lf 1080994217999302828) (lf 14630469699)) (node (lf 88859811084653856798556166) (lf 53331750412361) (lf 2040033) (lf 136355548954736)) (node (lf 35737416622125) (lf 118211594469526) (lf 126453501706256) (lf 35737416622125))) (node (node (lf 5570453523) (lf 1531963) (lf 1941733) (lf 131953073193006)) (node (lf 17044242358287) (lf 13490512009) (lf 16175177961) (lf 136353267253326)) (node (lf 11342766217) (lf 132505178595473) (lf 3326245) (lf 11342766217)) (node (lf 132503030833297) (lf 136903762043081) (lf 123155503644696) (lf 132503030833297)))) (node (node (node (lf 1400973) (lf 4094074931) (lf 53332555817045) (lf 131951865233436)) (node (lf 14362542231) (lf 68723570860061) (lf 136904835915977) (lf 12482797626)) (node (lf 53330676293661) (lf 15772377291) (lf 2007157) (lf 14630748250)) (node (lf 15772016811) (lf 119861130461395) (lf 3318163) (lf 15772016811))) (node (node (lf 25840603766799) (lf 30790016876566) (lf 1008927827197329564) (lf 16107044894)) (node (lf 7969714099905612644488) (lf 614467) (lf 1062978719843958954) (lf 14630469696)) (node (lf 434217) (lf 5436465167) (lf 66528238829624) (lf 1015909)) (node (lf 1433647) (lf 1761367) (lf 85771570872336) (lf 1433647))) (node (node (lf 114908697043081) (lf 66524279136281) (lf 106993846205060452603936802) (lf 100067235512366)) (node (lf 119859250954395) (lf 127007486189767) (lf 925743) (lf 16107044931)) (node (lf 127005875364007) (lf 53331750395921) (lf 3187075) (lf 16644014200)) (node (lf 62125695688721) (lf 66526963769431) (lf 136349106503696) (lf 62125695688721))) (node (node (lf 117110136316053) (lf 32438948806682) (lf 128108608643271) (lf 102266795671606)) (node (lf 17044175241230) (lf 15638143177) (lf 16175145169) (lf 14362124374)) (node (lf 15637815465) (lf 132505178546321) (lf 3211569) (lf 15637815465)) (node (lf 1080961229026295952) (lf 136903762026649) (lf 133051108442136) (lf 1080961229026295952)))) (node (node (node (lf 1663119) (lf 12148170901) (lf 68725718605853) (lf 11677319198)) (node (lf 3246879176145877778440) (lf 103916399665309) (lf 9150666052578913616040) (lf 123157785346106)) (node (lf 53330676293649) (lf 6241787981) (lf 68727329415221) (lf 131956428636256)) (node (lf 3288703019) (lf 1744981) (lf 3342691) (lf 3288703019))) (node (node (lf 43432789794823) (lf 101717107859607) (lf 1843297) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 1679561) (lf 110016382146554406048989228) (lf 15435874368)) (node (lf 1876137) (lf 114912858267791) (lf 16712016057) (lf 133056342933606)) (node (lf 3154436111) (lf 47834259308566) (lf 102264245534736) (lf 3154436111))) (node (node (lf 7674566190327676371080) (lf 101717107974297) (lf 128658297356515) (lf 113261375242286)) (node (lf 121508719763613) (lf 126457663258823) (lf 843855) (lf 119860592590926)) (node (lf 126456052433063) (lf 123709085573325) (lf 3326211) (lf 126456052433063)) (node (lf 62126769446953) (lf 66526963769417) (lf 95667712540696) (lf 62126769446953))) (node (node (lf 17044108140563) (lf 846779546229620890) (lf 127558852821190) (lf 117659958689846)) (node (lf 35736342749213) (lf 1663051) (lf 1085497268139327664) (lf 131955757547606)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 3178821) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 51133398278171) (lf 95667980976156) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196a3acc3950791 0x17020ebc1d703c2 0x75e0eb85bb03aa 0x1d6e26984d50dcd) (w 0xd123aec2f10595 0x19aa3afc34905d2 0x19ba3b0c73d09ae 0x1d863b084d309c2)) (q (w 0x17c23b1c1d30565 0x334078476587c2 0x1da600e83448ecf 0x1dae02383630689) (w 0x1d963a087650e35 0x11fa3b6c2530a69 0x7425a476f88ba 0x1dce1f882ca8ee3))) (q (q (w 0xaca244c4890a65 0x434223477584ba 0x18dc1ae85b88eef 0x1dee0b682448ef3) (w 0x102a3bec2530465 0x92c122477f8622 0x1e0e0b8849e8f03 0x1d723c2c3950815)) (q (w 0x1e261a387878646 0xd1a3c5c3090595 0x47c223478d803e 0xd8c1b482ca8f1f) (w 0x1e4e16683b88f23 0x1e561a4875f05c1 0xaca3cbc1950395 0x2443b3479983aa)))) (q (q (q (w 0xd1a3cec10d0f37 0x121c299436986d2 0x134426c873c8f3f 0x1e8e06680f28f43) (w 0x10423c4c7890691 0x1e9618983490036 0x1e9e08681090b95 0x12723d4c36d068d)) (q (w 0xab23d5c2ed08f6 0x89c29647ad8522 0x14841498546844f 0xba417883cc8527) (w 0xb7c1b082ca8f5f 0x7c25a47b185d2 0x62c0f384c3038e 0x1ed604180f48f67))) (q (q (w 0x86c10747b7820e 0x1eee14882ae8f73 0x55c24047bd821a 0x19e435f84910f7f) (w 0x124636386c30cb6 0x15bc15e85610b0d 0x1f0e1b282ca8f83 0x1f0a3e2c2db0681)) (q (w 0xf9c3b947c38852 0x1f1e1af82ca8ee7 0x71a3e4c1fb04e5 0x94c38147cb8312) (w 0x9223e6c6b50cfe 0xf5c34847cf82ae 0x1c8a3e8c6830cfe 0x1f4e34186b904a6))))) (q (q (q (q (w 0x15ac102855b0af1 0x15ae37c81468ab7 0x51a2bcc57f0579 0x1354314457f8e72) (w 0x135435946f98c6e 0x15ba3ebc6c30fab 0x72a2b0c1390ac2 0x6c0e5456f8092)) (q (w 0xa14140823b0fb3 0xc4c208423b830e 0x1f7623885108fb7 0x8414047df88d6) (w 0x12d23f1c2830fc3 0x117425847e5832a 0xec4070807a8fcf 0x7c1a047e98452))) (q (q (w 0x102a3f6c3470fd7 0x134431a47ef8626 0x120a3f9c6370fe3 0x55c0e547f582ae) (w 0xb843fcc0250fef 0x1fee0248347068a 0x1ff631984df0c51 0x1ffe31484db0c69)) (q (w 0x2006148828f0c39 0x200e2ff829d0ce9 0x196c402c4e30d65 0x1b7426f86fa900f) (w 0x202e10f807a9013 0x203623584710a1d 0x203e0248193038d 0x131e1b084c709fd)))) (q (q (q (w 0x204626c84d30e89 0x204e3a284dd0cdd 0x135c40ac4d10cd9 0x12d423148139026) (w 0xf5c33948178046 0x137438e48198cc2 0x1c1a40ec6651037 0x207e3078725083e)) (q (w 0x20860d381b10969 0x208e237832b099d 0x209616082c50701 0xaba413c5190a6d) (w 0x8041394829853a 0x5c00e805c9057 0x4ec0a0826a905b 0x20c61f08536905f))) (q (q (w 0xd1a419c4bd0a89 0x11bc26648358696 0x86c1118282906f 0x20ee28c863a9073) (w 0x1b0217cc2f9001d 0x18f241ec74904a6 0xa5c2a4483b9076 0x155c2aa8000907f)) (q (w 0x155e12b88308aab 0x152a418c5190a91 0x14642834841897a 0x211612b82369087) (w 0x211e0e3818104e9 0x10f2424c7cd055d 0x734158484b874a 0x213e0a48236909b)))))) (q (q (q (q (q (w 0x214612882530bf1 0x214e32b82530cb5 0xb2a42ac4250a91 0x10542a2485786ce) (w 0x1186235846090b3 0x216e01080230971 0x152a42ec3110691 0x12e242fc4b50976)) (q (w 0xaca430c01d003e 0x6540e3486384a6 0x219e100823290cb 0x1422434c2530c49) (w 0x20c11a486b8402 0x71a437c25710db 0x71a438c1a70356 0x16c42c9487382d6))) (q (q (w 0x162e2d8858a8b27 0x1f0a43ac5190de1 0xc4420947c3884e 0x19bc0e985d290ef) (w 0x21ee0db81d510f3 0x1b1a43cc1d710f1 0xb541e6487d84ae 0x104a440c3e910ff)) (q (w 0x1dec0ad4883872a 0x221616d83488ef7 0xb2a443c01b0689 0xa5c30248898852) (w 0x22361d582ca9117 0x223e19487af0796 0x71a448c2d50681 0x5040fc4893804a)))) (q (q (q (w 0xf8c1f482ca912b 0x226628c8502912f 0xb2a44dc325081d 0x109c444489d874a) (w 0x7dc09d81f4913f 0x7de100850683eb 0x102c450c023081d 0x102a452c3951147)) (q (w 0xc5c20948a78046 0x1f1e1b287c69153 0x56a455c36b0681 0x1dec12448ad82da) (w 0x22be115852c8ef7 0xa1a458c20d0491 0x1f0409c48b3841a 0x22d620f854a8f83))) (q (q (w 0xb7222fc46b08bd 0xb1421c48b785d6 0x8c1a44437886e 0x22e61ca83ca8873) (w 0x103c45dc3af0a1d 0xa3c15848bd8726 0x23061888340917f 0x16f2461c8530469)) (q (w 0x4e2462c657006e 0x226c209455b8ab6 0x231e04280f09137 0x1182464c20d0a29) (w 0xa4413948cb88fa 0x233e1c38402919b 0x234617982e90905 0xed2266c32d0999))))) (q (q (q (q (w 0x42469c3c7078a 0x33420248d585de 0xfe41fa82ca91af 0xc04062840491b3) (w 0xb2c19584b291b7 0xa0246ec2f10f0e 0x3ca46fc2210456 0x30c07848e18072)) (q (w 0x16d407e85da91c7 0x239e16d83ce91cb 0x72a474c41b0809 0x8c443487390e6) (w 0x12ec25b871c910f 0x9d42a381810306 0x140c34f84550522 0x1c8c40f8519019e))) (q (q (w 0x30433286b90e4a 0x1b2408680f28307 0xd1401a81830836 0x1534203840305fe) (w 0x60e06083870aa2 0xd14475c2ff080d 0x15442e9836d11db 0x172c1b7818291df)) (q (w 0xff426b88ef0e3e 0xd401b80c1070e 0x3a0c1c0c101e6 0x1d405b80b902f2) (w 0x1f1c227836d08a2 0x107c1a2875f0bfe 0x1f4203840305fe 0x231c07880350bbe)))) (q (q (q (w 0x19a4332867501e6 0x60e06083870306 0xc0c2af857d0b21 0x83428845918002) (w 0x23be20d8544918f 0x3c2478c0870779 0xe407a48f3818a 0x23de04883bc91eb)) (q (w 0x3c247cc41d0885 0xa401348fb8122 0x23fe0cc88b291fb 0x24060aa84950901) (w 0x110a1a7c34f088d 0x105422149038836 0x241e0b5815a920b 0x107c14480eb0bfd))) (q (q (w 0x110a484c5450a8e 0x137c335490b884a 0x187c3b38658921b 0x244620d8674921f) (w 0x177a2c3c5870579 0x4ec24d49138172 0x8f42a1854d099e 0x14941f285130796)) (q (w 0x13c43374915858a 0x8341438489110e 0x41c48749178332 0x1224337490f8c3e) (w 0x243c33285510913 0x90a48bc66b122e 0x56c13684b90a16 0x1544267813b0322))))))) (q (q (q (q (q (q (w 0x177c48b83e10cca 0xeb41e5807d0126 0xb1433485170a52 0x1644203426d8ce6) (w 0x16541c584030832 0x1fc000855f0afa 0xf9c2ef890f0102 0x128431f865d0796)) (q (w 0x187c06683b7073e 0x243c2ef407f8cb2 0xccc03f807d0126 0xe2e2a8876080ff) (w 0x19921cfc0930bbd 0x144c106838b00fe 0x1404334891504da 0x9b6086890280ff))) (q (q (w 0x4f42a1854d0935 0x1722cac20f0f72 0x153c1c080a9015a 0x150c443801b04d2) (w 0x6c40d9849b050a 0x1534267813b035a 0xf2c25485950416 0x14941f2850f0a26)) (q (w 0x12ec47740a9858a 0x1992056c6750a2e 0x187a056c0ad0716 0x177c12b81fb10da) (w 0x2b4289865707ce 0x12a6461865684d3 0x16561e5807d03f6 0x165231fc34b0889)))) (q (q (q (w 0x19cc056851304d2 0x198c03f86690152 0x1142a6838080ff 0xd041a482c50a9e) (w 0x106c22040a985c2 0x20641a58675015b 0x2a605482e10682 0x2a433288ab0ec1)) (q (w 0x1fe331807f05c2 0x197a054c54f0cc9 0x19ac03f826989be 0x196414b827280ff) (w 0x17fc06081fb01aa 0xebc33a851301a2 0x1fe03f84130816 0x16561e4831505bd))) (q (q (w 0x22ae00c80231211 0xecc28b84bb0cc6 0x129c2878675075e 0x19aa03fc07f062e) (w 0x33446644898912 0x230e1a58440894f 0x83a466c10d055d 0x133c0a389099202)) (q (w 0x243e22e81a90332 0x12ec48788ab0971 0x14a428b8669058a 0x19d428a83af0766) (w 0x22ae03f845d0a1e 0x12e423f831505b9 0x22ae4558662921f 0xebc45588a71179))))) (q (q (q (q (w 0x1fe03f845d0a1e 0xd02453c2df0791 0x42c22248ab85c2 0xb2c2608760922b) (w 0x2466334807f122f 0x12040aa8199041d 0x8840a3852d0932 0x117428785150972)) (q (w 0xb2c19384c51232 0x9c203fc66900fe 0x33420149198522 0x247620d88c29237) (w 0x22ac32f82d10771 0x19842a68819123a 0x130433a82cb0722 0x1fc1c186690ec2))) (q (q (w 0x1002455c6650cd6 0xbfc33a891f8836 0x199403f83831156 0x198c1c989169157) (w 0x22ae03f86691156 0xf3248bc1270bbd 0xbfc200492185be 0x22ae1c588aa9247)) (q (w 0x148c2c285970b59 0x5cc1234523857a 0x6a417f84b88b5b 0x249616284cf0802) (w 0x1264493c1550901 0x149c10485109253 0x24b601084109257 0x1f14497c4d50cbd)))) (q (q (q (w 0xb2c1cb83270656 0x249403f88ab0cd2 0xe0c33483fd0836 0x19bc455845d00fe) (w 0x24b649684b8924b 0xe4c1658327065a 0x2494331845d1263 0x19a403f86751156)) (q (w 0x160c15e40a98152 0x6a424f890e8b07 0xb7423f490f8276 0x11fc3c18484924b) (w 0xff41cb807e8f07 0xa4406682749267 0x196432d861f126b 0x12e433a81810332))) (q (q (w 0x19a41c882cb064e 0x24cc49bc45d00fe 0x243c26749339156 0x117449b8933058a) (w 0x2a605488ab0cd2 0x19a405489310cc5 0x2a6455845d00fe 0x243e18a87690971)) (q (w 0x564242493188ba 0x12540a3820905ba 0x2472499c45d124a 0x154449886651032) (w 0x14442a689330cea 0xe4c1c883a70cc6 0x2a426184c10596 0x22ac22e807f0cd2)))))) (q (q (q (q (q (w 0x2a604180f080ff 0xaf2455c1710935 0x88429645858b0a 0x12d248ec50f0a2a) (w 0x44415749318332 0x15343b0493384ba 0x24e6086861e926f 0xd8449dc7690969)) (q (w 0xb2c03f8307127b 0x19ac13487610cd2 0x24fe20d844484d3 0x24524a0c0d50825) (w 0xed248ac5bb0836 0x43422143b580ea 0x12d40c082709287 0x251e08e8902928b))) (q (q (w 0x206432d826d0c3d 0x19d449b838b0cca 0x252601284ae84db 0x24c254494b8962) (w 0xf8422044a980fa 0xd141a584a90bbe 0xf2c2ca84b5003a 0x24dc339807f114e)) (q (w 0x144c0fd838b0cca 0x177c4a3865a8883 0x19a422083d10ee6 0x199420d8269058a) (w 0x2452220c26d0716 0x741a2834b06de 0x12a618a861f096a 0x196c429825d073d)))) (q (q (q (w 0x229c2548760873f 0xe2c3328441075a 0x19d4136826900fe 0x9f44a2865884db) (w 0x10b425a84131006 0x137c32f877f0622 0x1fc28981fb0cb6 0x9b4331866b04d2)) (q (w 0x1dfc486865e8883 0x198c1348441075e 0x109c3bf426984da 0x110616d83c884db) (w 0x12a63f3845d1291 0xaba134c07f04d2 0x944159459584ba 0x24de0b78010922b))) (q (q (w 0x1eaa295c4710a55 0x11c411347ab88da 0x14b6238852c844f 0x127a24dc46d0935) (w 0x11bc267449f88da 0x132623784c8899f 0x1272265c46f0995 0xebc457449d88da)) (q (w 0x6160988184915f 0xc0a247c467091d 0x4cc1024303856e 0x12fe23484be840b) (w 0xe221c6c2b90719 0x4bc0a743898572 0x53e15a82d2825f 0x115a169c13508b1))))) (q (q (q (q (w 0x4d422d4457826a 0x116615b8590826b 0x222dc3d911e1 0x157c000455d8aba) (w 0x62ac80008abf 0x4e22acc5650271 0x15a409c45658ace 0x4e62b681388acf)) (q (w 0x139215ec5810579 0x16ac27245698b52 0x15b62d8859889cb 0x16322b8c5b10ae1) (w 0x16cc00045818b66 0x15962d985648003 0x166a15ec5b30579 0x16bc2b3458d8b5e))) (q (q (w 0x160e2d785828acf 0x16122aec5970ab9 0x15f42ba45858b2e 0x157e2be855e8aeb) (w 0x115a169c2bb05a5 0xaec09a44578576 0xb4e23282d2826b 0x4d222bc46508ad)) (q (w 0x11ac231413588ca 0x11960b887aa88c7 0x205a2bec471115d 0x42c47045918042) (w 0x166616683408b2f 0xe2e1c5807f0951 0x10022cdc23d0f71 0x12343e045a98602)))) (q (q (q (w 0xa44158448b8916 0x15ee2ae857a8b57 0x22ea2d7c4d90cd5 0xe9c28a45b1874a) (w 0x24411a45b38a22 0x1ee6079861e8f57 0x1f0633684d10cdd 0xac240bc29b0ac1)) (q (w 0x204a457c1d71006 0x22d21c5c5510716 0x136c33648b5852e 0x177c0eb87749177) (w 0x238609181250eeb 0x23c6074822900f1 0x144a4a2c20d0fc5 0x97429b49478706))) (q (q (w 0x1e060fd87809293 0x19624a6c09101e9 0xabc2ff829101a6 0x41430f494f9052) (w 0x204a4a7c25d129e 0x200c2a449518aa2 0x10c433a84150cb6 0xb2c33a86710a32)) (q (w 0x254e339838b0cd2 0x254a4aac4550a05 0x20fc32c49538a9e 0x255e06384028cb3) (w 0x25661ed80850775 0x256e09185df0c3e 0x257630f80c5119d 0x107c4afc29d0a91)))))))) (q (q (q (q (q (q (q (w 0x19ba4b1c51912c3 0x258432d492f925e 0x259633989618a32 0x214e32d88530565) (w 0xa242ef807501cd 0x60c15982b104ba 0x196c21f861f0212 0x17fc229836d0b76)) (q (w 0x24bc1b681d712ca 0x254c33482cb08a6 0xe2c33886750cde 0x107c4ae41838ce6) (w 0x19d40c1895b0bfe 0xe2c3388673070e 0x48c3ba865a8307 0x256e0d484ce8eeb))) (q (q (w 0x2596257895d8972 0xf24220833d08c2 0xe7c12e8912867b 0x187a1cfc65b0496) (w 0xea41cf82b30212 0xdb42dd81d7067a 0x19a41658453125e 0x60c330866f12a6)) (q (w 0x60e339838b0cb6 0x3e44b088e10bfd 0x19cc32d86750306 0x204c337838b0ce2) (w 0xcf612e88268307 0xcf433a439f8cb6 0x177c1e886730cb6 0x19a4165818307ea)))) (q (q (q (w 0x60e2a8838b0ce2 0xcf625f85850b4d 0x168424745a78346 0x1042489c56511c3) (w 0x1dfc3e049618622 0x25a6109824292cf 0x3c09e816f01aa 0x92c159496b817e)) (q (w 0x214e32d885312d6 0xe2c32d861f0212 0x114c1b681d70b76 0x19a416583a912a6) (w 0x1f024b5c3db0bbe 0x214c2ef47c18622 0x25ac30f839f0212 0x259c1d487c10822))) (q (q (w 0x24bc1b685bb03ae 0x196c33786690596 0x19cc1c586710cea 0x60c331895308a6) (w 0x1f061c788a2873f 0x204a429c4d50cdd 0x24be44384110622 0xe7c22888530cbe)) (q (w 0x19a416587c10cc2 0xe7e0c1866312a6 0xe7a3e0c00f0175 0x253c33a439f8aa2) (w 0xfd42ef840f0cb6 0x60c331839f0746 0x19cc4a986690596 0xe7e18983448307))))) (q (q (q (q (w 0x140a1fac41f107d 0x21407a483f870e 0x254e1888964929f 0xf2a4b2c0c111f5) (w 0x153c0c149678706 0x49407c87748307 0x5a60b4848e8eeb 0x15124b5c3830801)) (q (w 0xe6c1e4496d8a32 0x15240d184be92df 0x124c23f41a38a8a 0x115428244bf85b2) (w 0x160c2d281a292e3 0x1974333834d0347 0x24e428c844509b6 0xf7c1ee865b0cea))) (q (q (w 0x110a2d2c4d50ce6 0x16944b9c65b1272 0xb6423f45a59222 0x25de22e84be92eb) (w 0x19c403f8979921a 0x12ba4bdc4db0cda 0x137c335845d061e 0x19a413483910596)) (q (w 0x25ec26d866d0ce2 0x19c426d866d12f2 0xc3e2d2881910a6 0x24722d2c9390cb5) (w 0xc3c4b9497988ba 0x25ee22e84ae861f 0xc3a4bec0930799 0x1ac1c6430f9222)))) (q (q (q (w 0x14da035c3b9077a 0xaf42d0853302d2 0x8c4122865682d3 0x92c03e850703f6) (w 0x140c03783888463 0xc2c257406f8a0a 0x34420843898982 0x19b42d0c317071b)) (q (w 0x198c21285ff09b6 0x24461878675082a 0x25fe44180d10879 0x17fa4c0c91112e5) (w 0x104c06880d50cb2 0x12fa32cc519062e 0x68c18d82cb12aa 0x128432c8383071e))) (q (q (w 0xf7c32e86670cd2 0x1464273866307ba 0x68e48686711176 0xc5c15f82c112fd) (w 0x229445d839504d2 0x2064488843f0346 0x19cc4c0830f0cc6 0x146441941a38cea)) (q (w 0xc6e0688882861f 0x5fa0d1c1a310a5 0x66425c46598012 0x6a415f84ce914b) (w 0x11744bd84b900fe 0x243618b892c9177 0x244624282ed0901 0x842496c24b055d)))))) (q (q (q (q (q (w 0xa1c4bfc285043a 0x260e01282849303 0x6644c2c0cf0509 0x77c12d87ac930f) (w 0x13b627685349313 0x15224b5c2ff12d5 0x154433245318a62 0x22bc32d41a38346)) (q (w 0x17fc4018932915f 0x196c08988ae9267 0x245a457c5bb0bfe 0x1dd432d88af1266) (w 0x68e0d18852915f 0x19a445d840912f1 0xb0416c896e90a7 0x22be4578452922f))) (q (q (w 0x2fa4c5c20d0485 0x1094222498d80f6 0x10bc21682ca931f 0x12e4196895a9323) (w 0x15cc0c2495b895e 0xd4422245678ace 0x264e0ac84808ae7 0x924123821b0425)) (q (w 0x265e2a6866e932b 0x12ba3c3c3a30f0d 0xf9416549998982 0x125c4ba43ef87de) (w 0xeac194875c92eb 0x266e06182748ebb 0x14aa4cec3990815 0x2405e499f8456)))) (q (q (q (w 0xb0416281829343 0x269603e80f09347 0xa0a4d3c3290595 0x82c28949a9841a) (w 0x13544cb49ab8a4e 0xe5c28741a38346 0x25d622e8974932f 0x4d609a856d0ab1)) (q (w 0xee420082ff0b31 0x256c162899c8b33 0xb6c23f49ad92a6 0x26c61c383b8935f) (w 0x26724d9c3a30efd 0x3043dc49b5860a 0xd41dc83830826 0x1ee61a08345059a))) (q (q (w 0x26de33283d112e5 0x78e0f185650aed 0xc0a2b2c0450691 0x140a2bbc5790b16) (w 0x115c1ac85830a3a 0x163c2c0858d0ad2 0x199c200831d0606 0x1141a243038cba)) (q (w 0xd663c687c4863b 0x199431f851d85b6 0x68c32f89390ec2 0x15a632d854d0cca) (w 0x11122c0c24b0a85 0xe1c0d189390606 0x11cc32d86750942 0x19843b0854d1026))))) (q (q (q (q (w 0x153433286630ad2 0xc444d643038ce2 0xd7418e85ba8ad3 0x197c1888939088a) (w 0x196c2a6866f0346 0xc0c40989390c7e 0xc0e332854d0cb6 0x10422c1c22b0505)) (q (w 0xe1c2cc458b9322 0xb0416a896e8b1b 0x16661d589b28b1f 0x16ee0d1851d0cbd) (w 0x16ea333c3151109 0x26622ddc5a50c7e 0x18fc4874999860e 0x197c2d285bb08c2))) (q (q (w 0x10422d2c6650346 0x26b618885bb910e 0x16944b9c81912e5 0x1f122d2c3030cca) (w 0xbcc3c149b38626 0xb6c4d7851d09ee 0x8c429b44f78cd2 0xe1c33a85190776)) (q (w 0xc4c49c87b88463 0x198c0d1865f0cb6 0x198440c88c30462 0x19940d1865f09ee) (w 0x169423183030ce6 0x169433685af0ce2 0x76c0ef85608463 0x13de16a82688607)))) (q (q (q (w 0xe7a2d2c3251119 0xc5445d439f808a 0x68c32f866f102a 0x1ee64b384028b5f) (w 0xd1240ac0d511fd 0x22ee0228819862a 0x1d8227bc4f70791 0xd022d7c2310b5e)) (q (w 0xd8442b48c3860e 0x1fc49e82ca90af 0x1fe27b83910cd2 0x19b227bc3671121) (w 0x1534339466d89b2 0xe4413449398b5e 0xfea134c6690596 0x215a49ec2bf058a))) (q (q (w 0x259e220851d0722 0xb543f649b98cd2 0x1fc18382689377 0x9a61b389ba80ff) (w 0x26e4335866d00fe 0x25ca03fc1a30cbe 0x19944db807f0a5e 0x1fe49c85af0462)) (q (w 0x1422118c3251139 0x146429945af83f6 0x105406887da8cd7 0x106c33184250bfe) (w 0x197c332807f0cea 0xe8c1cd407f8346 0x11fc17b87828ccb 0x22760b581588cdb))))))) (q (q (q (q (q (q (w 0x1d7a49cc32b0595 0xe1c1dd49738626 0x1e4e1c38792936f 0x204a4dcc9230681) (w 0x1f1c44b87c5060e 0x19a40d1865f1346 0x118a4dec07f0aa2 0xafc3c18341060e)) (q (w 0x177a3c9c5010f26 0x19843c988d91292 0x1f1c1e88489137a 0x19a40d1865f1346) (w 0x19cc28c85510cb6 0x26e2244c07f0a9e 0x197c03f89a30f8e 0xb5c33186690346))) (q (q (w 0x163c33083870ec2 0x114c20a84330306 0x268c3e385010912 0x154433481a30cbe) (w 0x1fb2244c66300fe 0x197c33489a30f8e 0x1d823c9c07f0346 0x19c41c5879305ae)) (q (w 0x15440d1865f0912 0x19bc3ba867500fe 0x1fc2a786730aa2 0x1224215892e8913) (w 0x1fc4d187c70aa2 0x122633481a30cbe 0x198c3bac41f0a91 0x122432d88030bfe)))) (q (q (q (w 0x1fc2a786730a32 0xb5c23046758cea 0x10a41a0895b0306 0x19d440989ad0622) (w 0x268c3e385010aa2 0x19a40d1865f00fe 0x19d642987608307 0x12241fc89330bbd)) (q (w 0x196c0c186710716 0x177e03f854f0ce6 0x268c3e3843b115d 0xafc33481a30cbe) (w 0x19bc0c186710716 0x1fc2a786730aa2 0x1d621c5c5df0912 0x19d44d6448985aa))) (q (q (w 0x154433489a30f8e 0x19c403f838b0a9e 0x204c0d1865f0306 0xf2203fc07f0aa2) (w 0xe1c200418385aa 0xbdc0bb849e8347 0x100622e87828717 0x177e2968141099d)) (q (w 0x1a4a32fc10d0c41 0x71a334c4430836 0x1042337c4b509e6 0x136c33e4675920a) (w 0xc5c18987938d16 0x214e14886769007 0xa12457c1970969 0xfb41e6492f8326))))) (q (q (q (q (w 0x106c20886809267 0x97434849a3882a 0x26e60ca8286935b 0x195a4dec45d0971) (w 0x261c345819309ba 0x18040678289050a 0x26fe1488677053a 0xd124e0c65f0889)) (q (w 0x1a344e1c04506de 0x27160e981d50b7a 0x13fa4e3c0490689 0x24dc15f82fb106e) (w 0x19dc4cd86010242 0x6240cb806300c2 0x7240c080170326 0x1a3402181ed038e))) (q (q (w 0x19f41a983510b7a 0xd2c4df8621138e 0x138c32b49379382 0xac24cdc9a3126e) (w 0x195c4cd867d138a 0x26fc32f89a3126e 0x268e26e868a9337 0x138c33e49c5862a)) (q (w 0x51a4e2c9c51393 0x71a4e5c2a1053e 0x944e28657109a 0x26fc32f899b003e) (w 0x18040688680909b 0x3ca4cdc4250836 0x195c1a2867d0082 0x266c4e089370696)))) (q (q (q (w 0x2134060801b0046 0xac2426c6210cbe 0x3242af493783aa 0x96414c82ae8abf) (w 0x73c0e885589337 0x2706065855c937f 0x271621984310595 0x27360e781d10271)) (q (w 0xac23b5c3070ed5 0x87414349cf81fe 0x1a1c0a349d1850a 0x13542a8868c93a7) (w 0x18844a1867893ab 0x250e4ea868307a2 0x275e26a854d0d19 0x137c211842102d1))) (q (q (w 0x25242f0416989aa 0x19e40b4868307f2 0xb8c1e886850cf6 0x275c34885191286) (w 0x1a2c3b7868f0d26 0xbac26f868909b6 0x1fac3c4416985ee 0xbc417582c10d0e)) (q (w 0x22720b4c1690cfa 0x1fb433e41c18382 0x143a171c68b09b6 0xd023f5c3ad0746) (w 0x19a244ec2e3062a 0x154434186790cbe 0x21524a1c4d50d1a 0x200c20549499002)))))) (q (q (q (q (q (w 0x200e1e889430d02 0x227433e83a30756 0x250e4a18680913b 0x213633c884d0d25) (w 0x21344ecc5510d05 0x213633e84d50d1a 0xb8c44e82cb1186 0x165a171c1690d0e)) (q (w 0x165e3408621019a 0x19e2056c3d10159 0x113c31086830eee 0xb8e171834b07a2) (w 0xa123bbc1ed038d 0x74c2d5489d832a 0x277627a81c693b7 0x1a4a3f5c45d0fd5))) (q (q (w 0x1241a440ad815a 0xb2c1d187ee93bf 0xd143ae816906c2 0x23724f0c6870092) (w 0x16643bf839908ba 0x1a2434582db032e 0x278434684d309a2 0xb8c34383450eba)) (q (w 0xe8c1cb477f8092 0x27864d8868e91bb 0x19fc16683d108ba 0x65c25c82e305b6) (w 0x134c26886890d16 0x278e3bf86810d1a 0x1a0c340834b0159 0x5740e540ad86d6)))) (q (q (q (w 0x2b44f149e590e6 0x2b63bf8049068a 0x188434187a70cd1 0x71c0f686790aa2) (w 0x1344346802507a2 0xc4c18a86810d16 0x1a02056c049015a 0x1a3c16585991362)) (q (w 0x243c25a845d0982 0xc5416681690d0e 0x1a2416d867f0d16 0x138426b868d05c6) (w 0xf44056865709ba 0x137434583150ed2 0x2782334c0ad0cae 0xb8c16683d10fd6))) (q (q (w 0xb2c2cc86810d12 0xb6c33f866906c2 0x135c34586890d1a 0x2b432b84dd09c2) (w 0x2b617181690d0e 0x2222334c5011195 0x275c33e47698756 0x7b40e4477f815a)) (q (w 0x16f41a9878e9113 0x19f23c7c1ed0cf2 0xe8c1d580ad1006 0x5a634381690596) (w 0x250a401c1530901 0x1a2427f84770712 0x135434684c109be 0x195c3c784db0d16))))) (q (q (q (q (w 0x1e3e26a868d09c6 0x16f433b840b0b2d 0x1d7419183730fca 0x130449e83c10f1e) (w 0xf44343843f02d2 0x1a3426d868b05c6 0x19f4271865709aa 0x1a344ec877f015a)) (q (w 0x2b6056867d09aa 0x23520b4c353088d 0xb8e02f806302ea 0x25722cbc17102b9) (w 0x14423bfc97b08ba 0x7123c7c20b0a4e 0xc0420248d582a6 0x250e06280f2927b))) (q (q (w 0x17f24aec2d70595 0xeac2074115822a 0x6c20649d78596 0xc4c1a083490eba) (w 0x2786195890e93b3 0x221a427c84f0909 0x87415449e38652 0x269a4f4c1ab13cf)) (q (w 0x269e2098411074a 0x88410749eb85d2 0x27924f6c5150a1e 0x1e1c1e649ef8042) (w 0xbac16f4787868e 0x14524f8c3cf0796 0x27ce1ca850f0442 0xe544f9820f0a29)))) (q (q (q (w 0x27de0c9898093eb 0x16aa4ebc89b13ad 0x55c12349f983c2 0xb6c01289e493f7) (w 0x5624fec347068a 0x27fe23f848502e2 0x74c45fc113117d 0x280e19684ce9403)) (q (w 0xd12502c2db0909 0xb2a4f5c34913d6 0xb6c4ff4a0785b2 0x282e27884b49413) (w 0xe0248ac1d51229 0x26bc3944a0d8652 0x239a507c46b08da 0x1e1e16d88850f0e))) (q (q (w 0xf061d183c10f11 0x16aa508c2db0905 0x6c42674a13839a 0xf2c16c89d6942b) (w 0xf443cf49d7879e 0x286616c83cc942f 0x26ea50dc3d10799 0xe942084a1d8f5e)) (q (w 0xe6250fc9410732 0x53438d4399874a 0x211604388449443 0xb82511c5190e2d) (w 0xc9c25c4a2585d6 0x1042dc4a278962 0xdc2e2403b8076 0x3d201dc03b0c52))))))))) (q (q (q (q (q (q (q (q (w 0x28843414a298082 0x28ae04883ba9443 0x1ae4312810b0b81 0x18a40618608945b) (w 0x130c2584a2f8d32 0x12c450a82849463 0x1043124a15944e 0x1cc40a34a338d66)) (q (w 0xfd628c83f4946b 0xa1451bc01b038d 0x18c40a381871473 0x8ee0d5823a9477) (w 0xe6a51ec3870a0d 0x18c40a34a3f874a 0x290e35e81469483 0x89a522c1e7146d))) (q (q (w 0x712113c5110b66 0x154435c4a4782ba 0x292e1a984449493 0x1212526c91105b9) (w 0x11742404a4f88ba 0x294e111828094a3 0x29560b9816d0389 0xa1252bc3a5072d)) (q (w 0x294a52cc18710e2 0x107430e4a538436 0xf842f64a5b8836 0x167c1694a5d8e2a) (w 0x106c2014a5f8ac2 0x298e20d883094c3 0x296c30684250e2d 0x21d643a86ec94b7)))) (q (q (q (w 0x220a532c2d10cf9 0x5b40e44a67803e 0x29ae1ae893e94d3 0x251a536c1950971) (w 0xb0421d49478a2e 0x296c40f4a6f857e 0x29c64208710903f 0x71a539c0950795)) (q (w 0xb2a53ac1930086 0x290253bc37106ea 0x28ea53cc1eb03ce 0x6c40d6813b0282) (w 0xa1c0d58a369477 0x55c3194a7b8502 0x29f626e84d900fe 0xdf253fc18b1461))) (q (q (w 0x136431a4a81858a 0xdde1bb82ca9507 0x127a542c0d3081d 0x15062a0817b05ee) (w 0x230a543c41b0c59 0xbac3b74a8986c2 0x55410742f785ee 0x25ec22e89e09517)) (q (w 0xc543bf8a8d862a 0x12642404a8f8a9a 0x2a4e1eb83b89523 0xc543bf85510c5e) (w 0x290254ac62b0706 0x1dfc0d481991212 0x242622e897b0972 0x6cc0d880eb0bf9))))) (q (q (q (q (w 0x18f425d84cf116a 0x2a5e24f8992916b 0x143c29483151211 0x2a3416585b3152a) (w 0xb6c16b8a8f0c76 0x2426166845d0c62 0x2474546c317072d 0x117431882c105b2)) (q (w 0x28ec1068992951f 0x28c424f88b50c46 0x16cc2d884b11482 0x11743188a270596) (w 0x2a56271861e916b 0x133c24a848102a6 0x14a41d988b50276 0x8c16e83910a1e))) (q (q (w 0x2a3c16583170c5a 0x18c401284b1144e 0x22d6484862908ba 0x18ba547c2270489) (w 0x65c54a4a998aa2 0x22d425c8a958c52 0x83a45ac45d1212 0x28c437c4a9b848e)) (q (w 0x2a76484845d0322 0x6040cc89190c45 0x252c2678625144e 0x11740fd8a9d0a9a) (w 0x2a3245ac8b50c7a 0x12e451382cb05b2 0x22d42d985150c62 0x242454a48b588ba)))) (q (q (q (w 0x124c16548b5916a 0xafc3bf49098982 0x16cc2938909093e 0x27fc52082090a22) (w 0x940cb819112f6 0x117424281710c62 0x27fa0c8c8b50ede 0x28ec1074527836e)) (q (w 0x187a48cc14102ae 0x144448cc91909ae 0x5c424f82c10a5a 0x18dc45a876f090a) (w 0x12c451384cf0282 0x16ca51dc45d0322 0x28ec24b82cb1232 0x1dbc3188637099e))) (q (q (w 0x289c25888b5090a 0x1dbc277845d0322 0x11740c884b1116a 0x13be18883448323) (w 0x22d61b680470689 0xa961528141054d 0x17ba153c2f3093d 0x1c8a1edc3d707b6)) (q (w 0xf6e1ed85f907b2 0x246637a83e10bd5 0xbcc24d84fb038d 0xf6c48c87028937) (w 0x246620e895687b7 0x27f24abc01d0389 0x255c0e449fd8092 0xdac1bc803a92af)))))) (q (q (q (q (q (w 0x28ee0c886388077 0x2a360bb81710391 0x221c01084fd038d 0x2a7607d80a8952b) (w 0x18ba54fc2ef001d 0x1e9e3d385b9023e 0x9ca550c32b0969 0xac2551c2970186)) (q (w 0x1da2147c28f022e 0xebc4cf476987d2 0x133623784cc933f 0x28b2455c46d1155) (w 0x11ac2c84a2d8f4e 0x242623789088b23 0x15da406c80d1239 0x45c4854577856e))) (q (q (w 0x122e233848a923b 0x1442552c11d0b29 0x20a2296c5b30a5a 0xb743b748298496) (w 0x2aa618889ea954f 0x1762555c47b0b2d 0x1822556c6f106a6 0x8b2557c5b706a6)) (q (w 0xa5c418422d854a 0x2ac60cb81c6854b 0x2ace235846f1295 0x290a55ac21d0489) (w 0x28da55bc2090312 0x244424f4ab98042 0x941a24abb8902 0x2afe2868460957b)))) (q (q (q (w 0x133a560c387080d 0x51a561c4b1144e 0x13443604ac58e6a 0x29365268484958f) (w 0xef2564c3150f29 0x14643824acb859a 0x62c0e24acd8e02 0x20de1938836959f)) (q (w 0x11960e48465068d 0x89a568c0930489 0x55422f4ad3841a 0x2b56106898b0a5a) (w 0x1ce256bc433112d 0x51c39a87310a32 0x2b6623581468e73 0x14aa56dc207028d))) (q (q (w 0x14643a64add874e 0x14643484adf8ea2 0x2b8e011828495c3 0xd0a572c1951471) (w 0x143a573c82308fa 0x34c2084ae9872a 0x2bb618b894095d7 0x2b6a577ca030969)) (q (w 0x2bc614382850542 0x2bce14f820704fd 0xa1257ac20d0501 0xbac4464af78036) (w 0x14aa446c3cb079e 0x2bca295c20d040e 0x24c2ee4af3819e 0x2bee10382a895f3))))) (q (q (q (q (w 0x12c257ec1ab0389 0xc3a57fcac3035a 0x5dc55d430f883e 0x2c0e0ab82429603) (w 0x2b6a55ec01d1579 0x2c16122824702aa 0x251e20189470a91 0x18a2583c4d30c65)) (q (w 0x64431a4b0985a2 0x2b62586c6391617 0x2b62587ca5314aa 0x231a588c26104ca) (w 0x9444145838b06 0x10241e44b138042 0x2c5e3958146962b 0x1cea58cc6e5028d))) (q (q (w 0x183258dc4e109ba 0xdcc1654b1d8186 0x2c760668b1c963f 0x255a590c30111ad) (w 0x20c2f54b2382ba 0x80411a45eb8122 0x31c06685fc964b 0x2ca60628602964f)) (q (w 0x17ac2f080850cfd 0x40c08385ca9657 0x2cbe38c8146965b 0x103a598c729028d) (w 0x2cce1ca889b111a 0x2cd617482f10eb1 0xa1a59bc091046d 0x3540cc84b9157e)))) (q (q (q (w 0x14f44634abf9282 0x5344224ad395a6 0x2bf657e8b0e908b 0xaba59cc36f09fd) (w 0x2bfa59dc251020a 0x9c257fc4b109e6 0xcbc2674185830a 0x20fe22a883e865f)) (q (w 0x7da59ec03701e9 0x75c36141f7870e 0x137437441d790f6 0x5d40f9487b89c6) (w 0x18ca0f9c06300be 0x144a59fc5f1020a 0x6b40314b41841a 0xdc0794b438366))) (q (q (w 0x1e8a5a3c0cd168b 0x4343154b49806a 0x1ad42a886f51697 0x11942558b38969b) (w 0xdbc02381c7068a 0x7742e3880908cb 0x2ce60e686b508e6 0x4d628c85210269)) (q (w 0xa241488ae50d35 0x151a5a7c6b50e0a 0x4d42a48423067a 0x202423285c703b2) (w 0x1c1432486f70d9a 0x1bf40e68b4f0d6a 0x154437a83df07ba 0x12e25a8c7030dfe))))))) (q (q (q (q (q (q (w 0x2ce45a84b53862e 0x1bf4270866108e6 0x96c29c4b398dfe 0x96e35a8703091a) (w 0x14ca246c4210b09 0x11942e381d9026a 0x192437b880908ea 0x1ad4382870308e6)) (q (w 0x1384330825b039a 0x96e37f8b390dfa 0x11942e3811f0561 0x2d3c35a85510dea) (w 0x96c23988090dfa 0x47c2d544658dfe 0x7b40ca85c70d36 0x1bf422a846515fe))) (q (q (w 0x1ad438285510dea 0x205a12dc25b0dfe 0x2d3415844658532 0x138433044758d6a) (w 0x28e212dc4d304b6 0x1a6c40bc19515fe 0x182a59cc2890522 0x12ec4a54b4d930e)) (q (w 0x2bfc0d88a3896a3 0x2d560ca84b11586 0x2d5e28b88c71599 0x11d25accb4b0565) (w 0x11d635a87050522 0x16aa12dc4d904b5 0x8540c24b5b9696 0x108c2108586830b)))) (q (q (q (w 0x2d760c98a38842b 0x96c2a684d30dfd 0x6740cb8ac284b7 0x1eb44c482590ac2) (w 0x1bf422a86490dee 0x1bfc12d84570b3e 0x1a6c2a787030aa2 0x2d7e26b86608ac3)) (q (w 0x15862a886ff0ac2 0x11542b08b5516bd 0x15862a886ff0dfa 0x834296819911bd) (w 0xf7c1a74b61918e 0x1236211848c869f 0x1bd25a8cb510a8d 0x1a6c2b08b6396b6))) (q (q (w 0x2d3614e8b4c96cb 0x2d945a582b10512 0x158637e85610dea 0x1bfc5aa81d50cc1) (w 0x2d2c0c282ae96cb 0x1bfc0ea81db0606 0x1bdc2a7854d0dea 0x61614885750c92)) (q (w 0x96414984ed0dfd 0x26240ed8303026a 0x1c0c32486f70dfe 0x115c2cf8561030a) (w 0x55c4ab425984b6 0x13b615787cd0527 0x9642a886f51696 0xa440e686fb0cc2))))) (q (q (q (q (w 0x115c2cf8561030a 0x4d45a8425984b6 0x1c0c12c81d1039e 0x192437b8291030a) (w 0x115c2cf86fd08aa 0x1f3209ac56104b6 0x2d3c0e282af02ae 0x266c4df8661032a)) (q (w 0x153437a87031696 0x4d434d8b650aa2 0x1bec22a86490dee 0x96c22b856d0dfa) (w 0x25a209ac561039a 0xa4c37d41858a02 0x134437f41cf84b6 0x148452f42598a9a))) (q (q (w 0x76c0ef85470a32 0x134409a41db897a 0x73c42441df8dfe 0x15b44df86611696) (w 0x1bdc28c852105a6 0x734381825b0c92 0x4d42518546839f 0x154437a8b5b039e)) (q (w 0x1a6c14881df0a9a 0x1f345ab8546839f 0x9643818455055a 0x76c09a84bd039e) (w 0x96c32486f70dfe 0x76e09a82590e06 0xa4c169c4dd0cc1 0xac415781cd0f9a)))) (q (q (q (w 0x76c2a886f51696 0x4d412d86fb04b2 0x1efc0ab8b0083b7 0x13e414944a38526) (w 0x1bec22a84bd8f7e 0x2d643e682d304b6 0x9640ef85510dea 0x2d7416941df826a)) (q (w 0x76c14481df039a 0x4ba09ac135039e 0x4d43824007800e 0x2ce4158412f8d6a) (w 0x153c37a8b4b0e0a 0x73e0c98a7a826b 0x4d40edc4d10df9 0x128c26986fa826b))) (q (q (w 0x77e35a813509ce 0x1c140ed8b390559 0x1ad40ef81350f9a 0x34c4b0413596be) (w 0x77e46f852c83b7 0x55c12cc1970add 0x135437d86dd04b7 0x148633086fd09a6)) (q (w 0x2b34381854f16c5 0x1c0409782010a0a 0x96436e45618e0a 0x76c305456d89aa) (w 0x105420d84250de6 0xd1c02385c683b7 0x76c222834b06ba 0x1ad45a5856d1196)))))) (q (q (q (q (q (w 0x1bec22e84d50dba 0xab22b6c13509a6 0x7ec14085758512 0x1c0c3e68acd0a0a) (w 0x6542b686f50a9e 0x4bc38285610d36 0x1174380867f0d6a 0x1bf409a84d30df6)) (q (w 0x4d626b85210cc2 0x83415882890fc5 0x4d626881348a43 0x1f322b0c035068d) (w 0x148635a82b30a42 0x135436e80471561 0x19840f085c7039a 0x1bf435a813503aa))) (q (q (w 0x15b64308ab0826b 0x4d22cfc28916b9 0x55c4c5413589a2 0x1f2a33fc24b0f9a) (w 0x1240e347cb8086 0x252a4b0c1971093 0xc5c55f4989899e 0x4d423a86fe94bf)) (q (w 0x1a6c5a5852088eb 0x154437a854d08ea 0x148609a86ff0d6a 0x14140fd81990501) (w 0x2b3409782b10512 0x1484380854d0e06 0x1ad423a869b1696 0x4d437f85510dea)))) (q (q (q (w 0x11d623a869a94f7 0x2afe0248a95050d 0x4bc28281fb0326 0x1c0c566870108ea) (w 0x148409a86ff0a9a 0x11d426d86dc88eb 0x1bf41698a7b0dfa 0x258437e42d394f6)) (q (w 0xa4c4044475839a 0xabc3e684750a43 0xa4416981cd0a9a 0x154437a8b4b0e0a) (w 0x11d609a86ff0d6a 0x11d426c84ed0df5 0xa4416981cd0a9a 0x154437a8b4b0e0a))) (q (q (w 0x1a6c09a86ff0d6a 0x11741b7890e88eb 0x138c37e86fb0dba 0x74c2e384dd09c2) (w 0x1bfc276c6b50cc2 0x29ee1698475026a 0x1bc0ff8593137d 0x20c420d84210a0a)) (q (w 0x198453d8701159a 0x1bdc34d829108ea 0x154437a812f0c92 0x153438186b50e0a) (w 0x1be16981350dfe 0x2584404845d0ad9 0x4be16981cd0dfa 0x136437d867f055d))))) (q (q (q (q (w 0x1bc5a5854d025e 0x1bfc2a886f50d6a 0x1bfc276859f026a 0x1bc16981cd026a) (w 0x1bc0ed8548825f 0x1c0c56685510dea 0x1bfc382812f0a9a 0x73429086fd026a)) (q (w 0x2d2c15787cd05a6 0x153435a85510dea 0x22ea097c1350dfe 0x171c36e81db86de) (w 0x4bc33081d309c6 0x1bfc35a86fd05a6 0x2d34382412f826a 0x1bf4097806f0512))) (q (q (w 0x203c330412f8d6a 0x4bc26d84dd0dba 0x1be16981cd00de 0x1522097c1531521) (w 0x4244fc4135882a 0x14542d9839683ff 0x11d612987ba85a7 0x10a616284291369)) (q (w 0x1562276c08d0aa9 0x136437d45218ae2 0x1d7c50683448ae3 0x171e0ea85aa8b3f) (w 0xd12324c2911259 0x6ec4334661860e 0x1bd606485548cff 0x1412276c08909d9)))) (q (q (q (w 0x167409c84570a36 0x1bde595862a8a37 0x251a37dc2891055 0x27aa3e6c41b019a) (w 0x202625c88610042 0xac24dac29114c5 0x6e614889350372 0x1f2606687c90f99)) (q (w 0x1f360d281ad0969 0x1d9a1bbc37306ed 0x6043fb493580fa 0xc403149bf806a) (w 0x249e0bd8926941b 0x298e10e82230485 0x25a253dc0410f45 0x7c3e64a9182a2))) (q (q (w 0x186428c861c959b 0x1e84408873a9603 0x204612982ae8f43 0x2ce63a384db0dd9) (w 0x8125a5c2530c01 0x106c38a42058af6 0x240c340457b8eae 0x26160c98984969b)) (q (w 0x2d3e15a82b9077d 0x1b6099806d0409 0x2c1a099c1d30561 0x8163f986370322) (w 0x12d25a8c04910e5 0xa7430444c5898a 0x2d6647d869296af 0x6463ff81910ff9)))))))) (q (q (q (q (q (q (q (w 0xb3e16783d50779 0x1fc519ca3301e9 0x12d458d4b5b8c4a 0x2d7e268871096bb) (w 0x1baa5b1c0351299 0x1b9a5b2c4db09a2 0x1ca25b3c4e309c2 0x11b4372892509be)) (q (w 0x120a492c46b0586 0x7940e34b698932 0x17825b6c18716d7 0x17924d6c851135a) (w 0x177243ec85110fa 0x21e1db8b2b010e 0x17b25a6cb4d0d25 0x7c40a34b6f9206))) (q (q (w 0x94c3cc4b7183de 0x2dd64a6868c96e7 0x138c5bbc4d70dd5 0x175c12985bc96f3) (w 0x2df618b84b496f7 0x2dfe2ec841b0b91 0x18f25c0c9430c09 0x3143884a87950e)) (q (w 0x136c30a4b838c2e 0x1884408863a970b 0x1adc3cd8624970f 0x2e2e58686329713) (w 0x23ea5c6c15512d1 0x2443404b8f821a 0xc842d346f38de6 0x28322a2c5450a92)))) (q (q (q (w 0xd44a145a783de 0x283608682b29287 0xa125c8c1bd0565 0xf5c4814b93831a) (w 0x11962328214972b 0x204a5cbc221028d 0x3925ccc76108ba 0x8c1984b9b8066)) (q (w 0x2e7e03a80e4973b 0x1cc05a4ba1885a 0x2e961298a0c9747 0x2b424d0c2631341) (w 0x17a5d3c25f0412 0x130c0da4ba98052 0x3a20dac031031e 0x47c2db4b9d973a))) (q (q (w 0xa7c5204bab822e 0xa7c58c4bad8542 0x2d2c30d4baf8c12 0x19f412986ee9697) (w 0x274c1298ac49763 0x2ed603a80be9767 0x14225dbc1170c11 0x2ea25dcc201070e)) (q (w 0x5bc0ad4bbb8016 0x1d2c20d870e82b7 0xa8c0d780e4977b 0x2efe0808604835f) (w 0x51a46dc41d11b5 0xf5c1de4bc1834a 0x40408585b69787 0x2ab44858aae978b))))) (q (q (q (q (w 0xe8c1fd490b888e 0x1abc3d1863c87f7 0x29e053817e955f 0x4565e281150b71) (w 0x18ba0bfc0fd0c1d 0x42c5a34bc591f6 0x43408385e4968f 0x43408e85dc978f)) (q (w 0x2f2e39781469793 0x1bba5e6c041129d 0x51a5e7c5e907c2 0xf843564bd18e16) (w 0x26f40d4897a97a7 0x17ec1f0875697ab 0x2f4e5e985e297af 0x2f6630484250de1))) (q (q (w 0x111c221841b1559 0x42c08d85dc955b 0x16e408385b497b7 0x298c4b44bdb97b6) (w 0x3a41d8807892d3 0x23fc22f4bdd81c6 0x2f864308ac897bf 0x256a5b0c45d16c1)) (q (w 0x2f8e20884130a1a 0x29725f2c8230969 0x9a52ecbd30ece 0x2abc38b4be7864a) (w 0x1abc0668716955f 0x2fae194843497d3 0xdc2e480cd0b7d 0x10325f6c0f501e2)))) (q (q (q (w 0x1141a34bef81a2 0x2fce18a856497e3 0x1e0c15389b3122d 0xb6c50789af0cda) (w 0x4f45c642a788e6 0x2e36236847e9367 0x22da5fac2db0799 0x7ec5514bf7878a)) (q (w 0x2e41d4880a97f3 0x202e0498ad10796 0x2fee47187670c19 0x2d0a5fec611028d) (w 0x132626584c90656 0x17403182f50021 0x6ce0d9832e85eb 0x1f2a0ebc1b703ad))) (q (q (w 0x8bc043432f83ca 0x160e1038582810f 0x2ad20dac1ef0369 0x11a419e41ef8446) (w 0x4ce0848132867b 0x2b52234c1091679 0x4ec59147cb827a 0x2b5622e850e956b)) (q (w 0x6d254ac0491529 0x40447941b58542 0x2a061608a8091e7 0x18ca0d4c1a9028d) (w 0x1d9c34f4b099612 0x40c2db4b238e0e 0x239647285dc9687 0x2d0e47280fb1685)))))) (q (q (q (q (q (w 0x210635788410d4d 0x2b0a5ffcb4f0d99 0x55c55d4c018362 0x1a6c1eb869e9807) (w 0x1cf426f86ea8d37 0xf5c4db475b8eb6 0x1d2c26c8742980b 0x29f653e8634980f)) (q (w 0x30263a384d90e7d 0x1b822b8c5710df9 0x1bc2605c71b09be 0x5fc3174c0d89be) (w 0x2b2208ac1150b96 0xf5c382417f8092 0x136435247058e4a 0x136430a4c0f8d4e))) (q (q (w 0x13643874c118c26 0xdc2e84c138e1a 0x305e20d870c982b 0x2a42535ca6b0b7d) (w 0x5c41534a91827a 0x1412153c9af140a 0x2c6c03f4c198a32 0x228c2d8880c9837)) (q (w 0x136c3734c1d872a 0x30366068742983f 0x23942fe810f0b71 0x134c352410f9686) (w 0x134c38d48e58d52 0xf5c5974b438e3e 0x1c7a610c56b158a 0x308e3a786ff07ae)))) (q (q (q (w 0x18b234dc69b0d59 0x51a612cb27163a 0x5444ab4c27830e 0xc545f288189853) (w 0x1d3c269874097cb 0x71c51b8a669857 0x10c5584a679626 0x2f1c5e486249563)) (q (w 0x117c2c1852c9793 0x208a616c20d11fe 0x71c25a8345035a 0x30be0cb83150092) (w 0x162a618c0cf1859 0x10fc2a94c3381a2 0x30de049806e986b 0x1ba61cc0cf0bf9))) (q (q (w 0x30ee1e883d70796 0x17725dfcbbf0c49 0x297603e809314ba 0x38a5a9c19716a5) (w 0x23ac3ca4c3d8242 0x111c27582b291d7 0x45c08685fc89d7 0x4343144117977e)) (q (w 0x4343194bbf8d66 0x33c08b4c3f8d7e 0x2e417c80b49883 0xbe6005805e816b) (w 0xe6c16083a31241 0x138430f492193e2 0x13cc2b6461f8c66 0x187c0c98a830962))))) (q (q (q (q (w 0x27c62308633186a 0x18cc4f888ff1505 0xa145188afa93e3 0x15c257dc199050e) (w 0x304420e80c5119e 0x30b42308afb1812 0x110c20d8c06919f 0x15c4622c3d71887)) (q (w 0x311e5b3807e8ae3 0x51c62381eb038d 0x2f845188af308de 0x15c40cc84b110c2) (w 0x11844f88c35119e 0x137c36f4571985a 0x15c43868c1317c2 0x1b022b8cc2d08c2))) (q (q (w 0x1d2a467c6bf09b2 0x2da4f8c4d912c6 0x1ddc00783a90256 0x1245a8858f0736) (w 0x136c04986e70796 0x233c4f8873b0eca 0x302460888f907a2 0x10fc57d8c1b0326)) (q (w 0x15c62308571186a 0x51a2c7c0430eed 0x203c5a888f983ce 0x136426f872b0dd2) (w 0x79c59849f18326 0x136c373880f16a2 0x64c57989f10e76 0x15c62b88c351836)))) (q (q (q (w 0xc5457f81c7188d 0x15c40cc88610972 0x1c322b8cc2d08c2 0x2bce2b889f189c2) (w 0x137c25c83150dbd 0x2bcc33181931826 0x198e2b8870d08c2 0x15c433188ff1825)) (q (w 0x1d0c0dc86328ae3 0x138435f86a500fe 0x101a331c57100fe 0x23c04580cd08b2) (w 0x136426f864f0c6a 0x1b9c02488ea8c9f 0x1cec31984db019a 0xe1c20c8c050c9e))) (q (q (w 0xf5c6078c090886 0x97c0a3464f80de 0x71c00781e70176 0x97c3e040bb8b1e) (w 0x62455e814706de 0xe6c1d481510176 0x12450e8c3b132a 0x17cc37480930177)) (q (w 0xf4426c84df0e56 0x2ec37347c187c2 0x1cec3b284db0126 0x310c1e887c10e52) (w 0x198c2b8843f0c9e 0x5fc55640bb986a 0x12ca327c06f07ae 0xc54024834513ba))))))) (q (q (q (q (q (q (w 0x26d42fb44b3832e 0x2f4c1f08bd70bca 0x12cc4908093155a 0x2ec0cb858f0c9e) (w 0x15c461a84610cc6 0x1d9426c85f28177 0x1f0606687b88c9f 0x18d2475c4d90c66)) (q (w 0x193c04988eb0f82 0xf841e8843f0836 0x31140378c43180e 0x1a922b8c571181e) (w 0x13843a147c189c2 0x271c27a84b491d7 0x13d60cb831512c2 0x15b24b0c1eb1851))) (q (q (w 0x17a22b6c19715fe 0x1bc5d3876509be 0x10fc55683d707c2 0x2b6427a81970b1e) (w 0x198c4b087b30ada 0x2ee61a80bb0ae2 0x1b7a2b8c9030ea9 0x1c3460984df0966)) (q (w 0x30d44f8807f08c2 0x7ac0a881c48cc7 0x27764f8807e8f67 0x304c26f817f0dbd) (w 0x27c638684e100fe 0x304c26f84f50dbd 0x30d405d89dd0e1a 0x2c5c26c8b308177)))) (q (q (q (w 0x210c6044a1d94b2 0x287400f84130706 0x64c14381fb040e 0x30d460d8c0712c2) (w 0x287605d8a5f0176 0x138427189eb0dcd 0xc5c43084af08de 0x2ec03f84611636)) (q (w 0x104425d885890c3 0x1acc1888859895e 0x146435f88cf09be 0x2bce23086c50d92) (w 0x136426f83130dd1 0x136c18986e695f7 0x10542088afb0e76 0x137c34c4afb8886))) (q (q (w 0x48405c4b178d4a 0x146418b885897a7 0x137c25986ec90b3 0x2bec23088590e7e) (w 0x137c25986f090b3 0x118457d88590e86 0xd141c788568967 0x1cac37480490f2a)) (q (w 0x218242cc4d909be 0x12ce61a80bb0966 0x1ec426d89c70dcd 0x1b9e42c87290e76) (w 0x7c0128a13038d 0x30ec1e6838f0dce 0x303c603864f0126 0xf5c1f0806f16a6))))) (q (q (q (q (w 0x218457984b307a2 0x118405d8c35087e 0xc5c58d44b3943a 0x284c60346e780fe) (w 0xc5c0e38b17119e 0x1b9c00f80250626 0x2ec2598411185a 0x1bc049864e8dcf)) (q (w 0xf5c1f088a91876 0x193e05d843f120a 0x19d239dcc1f0e75 0xe54204806f07ae) (w 0x2ec25986e70c9e 0x12ce42b83408177 0x302460389631821 0x2ec06788cf1826))) (q (q (w 0x198e62186628c9f 0x1bc54a8a5d1241 0x2ec33183d707c2 0x193e3278c351836) (w 0x111c485834b110d 0x34458d807f0b1e 0x14644a446638042 0x301c60788cf1822)) (q (w 0x193c06a80d11812 0xe1c530464f8176 0x118442d80ba8dcf 0xa7442a464f8c9e) (w 0x136426f86e88f63 0x2a0c319473b8e76 0x8c00d879490ab 0x231c01081de90b3)))) (q (q (q (w 0x117c32780bb041a 0x163c42c8aac83bf 0x1bc1eb8c1b0042 0x218605d8c3513e2) (w 0x2f5a454cc431825 0x233a482c57f174e 0x22a44828c0f0b56 0x25840e38a45039a)) (q (w 0x218405d801b0042 0x77c61a864f1836 0x1bc1eb866283bf 0x307461a81df0176) (w 0x77e327845f03be 0x2774331c90311d5 0x218603f806f07ae 0x1d0c049841b0f71))) (q (q (w 0x198c1e884e10eca 0x1fc21f80c113ba 0x19ba331c0bb10c2 0x19be011801b0042) (w 0x77c61a80bb0cc6 0x1d965648b668cc7 0xeac45384f109dd 0xe54205843d0582)) (q (w 0x34425a84c10eca 0x1fc011801b0042 0x77c61a80bb087e 0x77c33786630c9e) (w 0x30fa05dcc350176 0x77e05d807f09c2 0x1cea327c5b10869 0x10c558806306de)))))) (q (q (q (q (q (w 0x7b408b80f90052 0x77c05d843f145a 0x2c17040bb986a 0x18c408686bc83bf) (w 0x18c0058b1e8cc7 0xa4021882d1742 0xd1a3b2c1ed0b1e 0x138433947b986de)) (q (w 0xdbc1cf46738e82 0x19ce05d8672873f 0x1d22430c2910f91 0x13d43a448a989b2) (w 0x19cc26f84d90dde 0x19ce05d8741186a 0x1e06157878104e5 0x17a23b1c25d0ec5))) (q (q (w 0x64c14348eb820a 0x242e06a8a1e920b 0x248616283271339 0x252618680d50821) (w 0x19b22ddc3130b75 0xe3c3e3466d971a 0x26ce49389b2933b 0x2c924eec2011085)) (q (w 0xc4c48549f18106 0x21e04386f6943b 0x16c4406823112b5 0x287e50387588def) (w 0x1cba522c19313c9 0xba41e44a5d8aa2 0x2a0e18b878494c3 0x1ea556c1b30969)))) (q (q (q (w 0x1ee05b80bd044a 0x1c5a43ec87d0cf1 0x2bce3a586f1127a 0x2bee5b284d50e89) (w 0x1c3a58fc8630d59 0x29c6579840314e2 0x1d2c3788b210e2d 0x3fc2db4af38c7a)) (q (w 0x27e43124b218212 0x2f5e01c85d8971b 0x2faa5f0c3831235 0x16ac3124a819502) (w 0x17bc596862e97d7 0x94c3de4b2d97b6 0x2efe5df86e097b7 0x304e38e810d0d81))) (q (q (w 0x3076316810d0d6d 0x1d5a609cc130c69 0x307e2d5869310c6 0x30a631680ff0c19) (w 0x18142f280fb0c49 0x30b608285da81f7 0x10ea12bc257109d 0x12a422e832d0b62)) (q (w 0xafc16084348877 0x30d626d86c0909f 0x136c36f4c3b8d66 0x21843704c438e1e) (w 0x136c430871c988b 0x31160c88c3b188a 0x14c622185311199 0x193a466cc1d0e0d))))) (q (q (q (q (w 0x193e254845d065a 0x311e35984df0d7d 0x312636f84df0e19 0x31143278be1114d) (w 0x154442784150322 0x1c5414885308323 0x1c1c31686b7183a 0x10542a6819117c3)) (q (w 0x105457941918aa2 0x193c26f874295e7 0x644378855115e6 0x2d9457d86e88323) (w 0x256a579c1910dd3 0x11742d8880d12d6 0x64457984150eb6 0x514235852c92b7))) (q (q (w 0x9540a5823692d7 0x1c4426a86de84ab 0x256e0c8895b16cb 0x10ec327846f1389) (w 0x256c57984a912ea 0x1bc20c8c1910eb6 0x30b2254c75109aa 0x11240c8495b81fe)) (q (w 0x25d43278c4492eb 0x2bce4ba841517c2 0x193c579854d0dd1 0x30742214af392ea) (w 0x21843fe4be18e0e 0x10545f08c471816 0x2bcc4ba819107a2 0x110c086863c90c3)))) (q (q (q (w 0x64439283d1082a 0x6464ba88610d92 0x1acc31481090b89 0x4fc236899290c3) (w 0x3fc317497588d6 0x2bce08b86b90c1e 0x2f8637084db0e39 0x27fa616c92d13f5)) (q (w 0x1aca622c45d05b2 0x136c3954bb7976e 0x10da626c6e51897 0x4442fe4c4f8aa2) (w 0x3ee07d895b0bba 0x1bc2088cb850c11 0x298c154495b96ae 0x313c3744b57839e))) (q (q (w 0x313e2688614970b 0x314635384d10d51 0x10ec629c5510eb5 0x1b2221bc437170a) (w 0x1a9a21dc61d01fe 0x309a5c2c69909b6 0x21ec03f4c278416 0x315e0f6829298ab)) (q (w 0x2e1262cc10d0c45 0x309c1414c5b8322 0xa845d74283850a 0x36424a80cf0506) (w 0x2c640f584fe81b3 0x261414f82a1099a 0x10dc2a88a8101b2 0x292c2e840d9989a)))))))))) (q (q (q (q (q (w 0x10545f080d909b6 0x255a06cc55118b6 0x14c45974a4b82a6 0x15fc5628bad1486) (w 0xa7c14484151496 0x7b42a689850542 0x10dc62d855101b2 0x51c3318b2e81b3)) (q (w 0x261414f82a11496 0x316c06c8a2d03da 0x36662a84370aa2 0x14c634a8c590d3d) (w 0x241206cc0d90e75 0x54c5b4466381ba 0x36606c86e89497 0x198e10686631289))) (q (q (w 0x64406c864f162d 0x13543544a818aa2 0x64434c8a8116d3 0x2a06271807e8323) (w 0xabc0e682891471 0x29cc00680be975f 0x2b6458786630a1a 0x3841508a15050e)) (q (w 0x11344c280dd053e 0x154455988970596 0x65421b84310866 0xc943f2400d81b2) (w 0xeac4534663865a 0x198c21a83ab874a 0x364006884f0c9e 0x311437b400d8322)))) (q (q (q (w 0x15443ad845d12ea 0x30c2006c00d01b2 0x36421b800d16c2 0xc94498400d8322) (w 0x6441d58435065a 0x340c8c64f109e 0xb2421a400d81b2 0x153c00643ab858e)) (q (w 0x16e2006c0d90322 0x1baa06cc5fd0226 0x2ebc15941138f32 0x1c8c086863a8323) (w 0x193e32f8682886f 0x1bba06ccb2101b1 0x136c3a4465f90ea 0x136c3a546638dde))) (q (q (w 0x2b5c48b46f78de2 0xcd4222484f938a 0x71c03f4335880a 0x24c606180f290eb) (w 0x21e59580870c41 0x17024a7c103129d 0xb441df4b618206 0x309e03e80f4975f)) (q (w 0x2ca22cbc5970389 0x1f12594c0f10ece 0x26143554c31860a 0xa40724c458c32) (w 0x7940f48146989b 0x31662a7872098ab 0x1aaa427c42b109d 0x40c07a4c5b8f76))))) (q (q (q (w 0x317e149807e98bb 0xd407a4c61839a 0xac449b8c6098c7 0x319663187f698c3) (w 0x714526818b08c5 0x15443a64c6783ca 0xf2c1108adc98d3 0x5cc5484221848a)) (q (w 0x31ae08f82b295bb 0x18e2636c34b088d 0x15343a94c6f821a 0x1254131865898e3) (w 0x8842a1465982aa 0x1d41bb805e8443 0x1d7405f4c738142 0x31bc3624c7581ca))) (q (q (w 0x31de26a86ec98df 0x18e263cc0cd0e25 0x1b1463dc5d50212 0x31fe0228ba898fb) (w 0x2714005844b01f2 0x1b1431c80ff0c32 0x31bc390873118fa 0x31bc3908c6918ee)) (w 0x186401180e898fb 0x1d541568289053a 0x55b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(3,10847144907794660253719),(6,1094496220117393614),(29,1085491219280551951),(53,102158438020457321854566470),(54,34456821090472030252523526),(55,1753174),(61,65289816399338940839149704),(63,1425454),(67,117659959230487),(83,574459795310133834048288792727),(84,247715573772009497),(86,14564114486),(90,55616786528941771532173456),(93,1117019163706990689),(108,85771571175457),(125,10470228001),(135,85772108693537),(136,128656686153756),(137,72543149586752627638919200),(138,123155772473377),(139,10469777441),(151,1121523315976298665),(153,292766964282286097),(154,121504424427580),(156,14905419600110310195234),(167,12027736546106405347334),(173,126455515504777),(180,436897547668422673),(191,1058472370632253615),(193,972895731106570441),(194,6863017558368784269427),(200,6899870506965013037088),(209,517964540790104138),(212,1067478468093370536),(215,544750745893543643508466991252),(217,16108069005),(218,8892389092256384262289),(220,37782289463144991374442527),(224,100067437764751),(231,102816284008621),(235,131951059410991),(237,132506923425937),(239,8486466153638326837385),(241,2271877479334687806636249575604240),(247,103916131229846),(249,594274089419844137426158207116),(250,131953275027600),(251,4280162589091381600311),(255,4612194960923368349713),(258,16309420062),(266,123315045737123898500644930),(272,616567288136468207895427080342),(275,1117026313418776754),(278,73751338014049648795418772),(280,1026942225236975816),(285,6899915550115629490349),(298,544992183451983894),(299,69823804902845401920643094),(300,129206509232294),(301,1058472919918108847),(308,132505581248713),(310,8670983144970466771151),(321,73450656103665879947215002),(327,436884901942657053),(329,127005875372207),(338,4612231017210392829981),(339,74962330121229603585056975),(342,4908887879059878744028832455917616),(350,14499591248083033849922),(359,436896997912944662),(361,1094498968896454834),(369,62871485144761566481203340),(378,53198934889711963091353740),(379,1094503917571219657),(380,62871558931738411075223692),(385,123616834470152191827386402),(391,37783396492999086157029405),(397,1094495120404332701),(398,114363102478481),(407,11745468561),(410,3579082731498452025370),(414,277331515939597768003812868140),(423,544988886527975456),(428,1040449725382910150),(436,932355637073027214),(443,1085492868750647441),(452,1085496717980950733),(453,1117024664621359281),(454,120960977551517),(460,133055739773139),(463,132505849684113),(469,125909115576538),(474,73752592536779443454320793),(480,8412692696942356586638),(493,1117015867252736089),(503,1121521666105204940),(506,4612231017210325721117),(509,9150593986187843231944),(512,614091710584585833374241325254),(532,8929237562002467578061),(539,1117015860943790113),(540,113812742299790),(541,85770228736031),(544,1040450275608510671),(555,194620672491619),(556,32039412254177977467813894),(557,436896997308817433),(559,15705358563),(560,16242229475),(561,16242262243),(562,20771215915288153484462613428554760226),(564,292759816382890001),(570,4612230989720387510304),(580,8966104026902922125513),(581,2454431560583041301546289728946210),(582,122408351372412926619615298),(583,13282160193960348811304),(584,68308736531263476317208622),(589,70428415436174596618125454),(590,1117020816129196200),(591,1117024664621220008),(593,9150666051479267631279),(595,4612095881731566354463),(596,16107815036),(601,8892357580805170086086),(606,1085494518957400239),(607,1085494518957662409),(610,1058458625931321514),(611,8892375592454766067885),(612,8855504637145870639246),(613,131957302050988),(614,130307833176236),(615,131957301805228),(626,14905473672996545216558),(629,4169401058205087760416),(630,14351864157160289329175),(631,1058466322915647630),(634,132506923425967),(635,1085485721589465289),(653,67128468243458542767206983551720685602),(654,127008023118031),(656,10884029392041627942946),(657,2515308503280075497729613917339700),(659,1040455772025569327),(661,1103498469489172659),(662,1117026313418735794),(664,123157785034785),(672,131957033476281),(674,20771540470983943131799324541116284994),(682,1751936541212688390),(683,544999333096251417),(684,14315123789751604543522),(685,2312442300355490579888528234397714),(686,1823994135250616326),(687,123615100291544634567647238),(688,114363102445583),(690,113813011087505),(691,262473513392659557448776220706),(692,73148867582310617599099087),(693,963869287847886934),(694,15772434607),(695,113811198918822),(696,8928737595365364793376),(697,508960090381475872),(698,103908211359792),(699,32040223946947669793529928),(700,14315123807345938333762),(701,1117012562409168989),(702,136355885326525),(703,98967590600828),(704,1121530463204868153),(705,8966135536155247419546),(706,14942313105852063088706),(707,15052993570294320398402),(709,8412701696994047139994),(710,62871780089971773629202519),(711,132502896590993),(712,133056746512539),(713,3187027),(714,544971293066526745),(715,8597218666330316988586),(716,1058466323519676623),(717,102266997989527),(719,72543814313632103021019278),(720,129207382007965),(722,1026942225639629000),(723,72845455256526777952116878),(724,481935743771099215),(725,562985691509030944),(726,824256049930616982),(727,98414009008210),(728,133605831188693),(729,133605831123122),(733,120960977600719),(739,4612194960923368480800),(751,9150688574425945243852),(757,963853886832238615),(783,15436464158),(799,114905475416096),(804,833234654902837280),(807,1008906376451637281),(812,72846303851798961763590289),(815,1117025762320228430),(816,1058460275534569614),(817,136355147006072),(818,133055538471123),(819,1058472920455176334),(820,124807925784691),(821,563016481593163864),(822,9150666051479267909830),(823,132506923163803),(825,136354878382177),(826,8080583716078418067488),(831,4243016880121228697647),(845,9150593984536695742522),(883,4612203985716957077530),(884,16108044494),(889,8043744286519219970071),(890,117570471193471488694116358),(891,15705161852),(892,16107814942),(893,851243555451494426),(898,1008923972597653593),(924,9150675030637351862389),(925,15705358542),(940,1094495120471548102),(941,16108011726),(942,125359158403281),(943,113813011112078),(944,16108011694),(945,4464404825654161514513),(946,4888625281333112410565649596883089),(947,409860003831472150),(948,8412728729038447386839),(949,1058459725644292241),(950,544999333566095415),(951,1094503917638443206),(952,129758144315535),(953,1026940026482163865),(954,563013731203121181),(955,1085463728873414798),(956,1080943081916342302),(957,1035928531555958934),(958,544971292731129894),(959,8966198612941531087050),(960,55313890563358362695893018),(961,74962256293719262832951494),(962,1094495670428688586),(963,8523422700980246069390),(964,8412692695292820635790),(965,1026937277166215368),(966,114363102486726),(967,1121529913046163637),(968,1026937277300465809),(969,128656686366774),(970,1035945575932575886),(971,1058448728514674830),(972,508942495779250208),(973,3357699267022003896351),(974,29319808824925078294028319),(975,128101225758808),(976,16108044518),(977,409860003831472142),(978,120960977592518),(979,123154966519841),(980,1013423728900579470),(981,391843957598208031),(982,562985691509096496),(983,118211527385238),(984,563013731605815325),(985,1085468127255675049),(986,247715573772001294),(987,436879402505281550),(988,1085481322938507406),(989,562985691509096480),(990,4612122903329330626591),(991,1044962122311065775),(992,126456319918127),(993,8412728729038447321295),(994,1040449725382910154),(995,1026944424327389391),(996,73446855664506345412321311),(997,74962366987671961165291689),(998,129206173704365),(999,1040432131183337622),(1000,9150593984536427307062),(1001,1117015865104793657),(1002,13825351744),(1003,16107814976),(1004,96218677297307),(1005,120960977592474),(1006,133606032556210),(1007,16309330098),(1008,103366643826843),(1009,12617998514),(1010,1062978718233223343),(1011,1094504467595583658),(1012,14832607381),(1013,1094503917571219669),(1014,13960339654),(1015,120960977617103),(1016,15704399902),(1017,16108044318),(1018,1044962120432017583),(1019,1040432130981970062),(1020,1040443126635159694),(1021,7896143326083057901743),(1022,15436726302),(1023,15705161758),(1024,85766269542459),(1025,1044962122311000233),(1026,13824950319),(1027,13825851456),(1028,8670996659618042208458),(1029,65289927187904618030137497),(1030,1117026313418997970),(1031,113812004274351),(1032,544971293066715168),(1033,16108044462),(1034,1094503916765667511),(1035,1058470169864003759),(1036,129206576603278),(1037,128657893621807),(1038,128657894260832),(1039,123159933321309),(1040,129206173802669),(1041,131957301846188),(1042,1080987070167130256),(1043,563016481593032760),(1044,833234654902616093),(1045,517946946456313882),(1046,792727553399988360),(1047,136351858475181),(1048,563016481593065532),(1049,563013732679901276),(1050,113812742193233),(1051,130307833028780),(1052,102816753819802),(1053,136347294523422),(1054,1117021357562339383),(1055,1022380894805778519),(1056,8633913958155342544954),(1057,563016481592983602),(1058,4464575984431777832985),(1059,6494042121949904592922),(1060,113811266068650),(1061,1008927826727501980),(1062,13825916982),(1063,73148535509391543813988509),(1064,1116976274834137143),(1065,6863008519275973943350),(1066,15705358366),(1067,1085492868750647503),(1068,126458200187035),(1069,15772434587),(1070,1058466322848465038),(1071,8670879535235095822396),(1072,113259361976353),(1073,544971292731113504),(1074,1058448728581857422),(1075,517946396499173414),(1076,66524279136286),(1077,517967838720778295),(1078,252231819058208793),(1079,544965794837291033),(1080,103915594293390),(1081,96218677321870),(1082,96768432914478),(1083,1058466323049865370),(1084,1080959577744744497),(1085,15705161775),(1086,1116992773347082297),(1087,972895730905194646),(1088,1013428127551529110),(1089,1094495120404332698),(1090,1040449725315760270),(1091,13960339611),(1092,1085463728604979342),(1093,702630265642000443),(1094,8412710711340798935190),(1095,8412710711340798976150),(1096,968388282987135177),(1097,111612242813070),(1098,1080963428250878096),(1099,1026944424662982860),(1100,563016481593114706),(1101,120410617782426),(1102,1058449279075868826),(1103,1026944424931451080),(1104,120960977617099),(1105,14765744338),(1106,129207784521915),(1107,8486475169637500305608),(1108,136355146301543),(1109,1080992019110232231),(1110,126456253759655),(1111,129758144315567),(1112,1094477526070509718),(1113,1094477526070542490),(1114,1013423729169260689),(1115,119311374598343),(1116,1094495120471548054),(1117,129206576603281),(1118,1094498968963555482),(1119,292766414593564689),(1120,1058466322915647686),(1121,1058460275534569670),(1122,6715398548333900587023),(1123,1099011914909311159),(1124,1094498968359362743),(1125,133056142303399),(1126,123159932780577),(1127,15705358400),(1128,127007620407462),(1129,73752592532275843088703636),(1130,1040428282691272873),(1131,414381198463688735),(1132,1026944424662892697),(1133,3948040130970779901981),(1134,119861331804371),(1135,134702725243050),(1136,14462751814677760114728),(1137,265729972281516054),(1138,131956831895610),(1139,1040449725517127830),(1140,563003285842771994),(1141,7600743148397011410975),(1142,7674777857857472315418),(1143,563013732344275035),(1144,544757696257672149703024877708),(1145,436899193714614294),(1146,355801964828868625),(1147,396364600662482975),(1148,8892357563210970554536),(1149,391843406298734618),(1150,7453250304037310570638),(1151,1094503914618151066),(1152,1085494518957400233),(1153,563003285842886688),(1154,102816284008602),(1155,126455716888743),(1156,8892398125847945208020),(1157,1089991520709853371),(1158,129207784669403),(1159,129207784571087),(1160,127008761258150),(1161,2271889873848535090615370251567138),(1162,4169256924873861890073),(1163,8929264583050610270409),(1164,436899197137412125),(1165,414381199000559647),(1166,563003285641371677),(1167,563003285842837578),(1168,8929291605748087439565),(1169,111606604980306),(1170,15369683150),(1171,1040455771153162409),(1172,1121523315976364201),(1173,1121529913046130869),(1174,101709188136992),(1175,103366643802266),(1176,265729972281516046),(1177,1013428126947156118),(1178,680093575471693855),(1179,508942496047685664),(1180,1067478470241165512),(1181,1062978718636040394),(1182,481935743771074586),(1183,563003285842821152),(1184,120410617757883),(1185,644064776640782365),(1186,133603280773303),(1187,73448811145479500027363354),(1188,120960977576123),(1189,15839617250),(1190,391843406298734606),(1191,391830211689324558),(1192,15705317550),(1193,8855495625552529318092),(1194,124802355322962),(1195,11812593830),(1196,544983389170819097),(1197,927827290380312637),(1198,8523422699330979070151),(1199,563013731270271005),(1200,132503433502889),(1201,4612231017210325770269),(1202,698105774689484831),(1203,73451135912689123112706255),(1204,8929075414271926919334),(1205,136355751174322),(1206,563016481593196636),(1207,8929206035155875692742),(1208,124802355322930),(1209,120410416423054),(1210,127008962429102),(1211,8966203116541158547657),(1212,74962366992199753001500882),(1213,1094504467595583690),(1214,972895730301067417),(1215,8929066404873313271962),(1216,1089973926376063130),(1217,111613048217754),(1218,103366643802269),(1219,129205234262173),(1220,1080993118353457324),(1221,1094477526137757862),(1222,534854176828936409132123234440),(1223,563003285104230429),(1224,1026942225773822109),(1225,8560329705972183711912),(1226,1089973376687325334),(1227,9003105606939157643476),(1228,1085496717980852429),(1229,563016478237302816),(1230,68917073739273562312286415),(1231,134706416558269),(1232,65288746528717261354746001),(1233,128655074705455),(1234,83015275634714),(1235,8412701700842472407194),(1236,1094478076094898330),(1237,1121529911972421813),(1238,1116992773347090489),(1239,1044962122311327951),(1240,517963990832963654),(1241,8929264587446643253417),(1242,37783396492990288990052411),(1243,517963990832963606),(1244,1058448728716075162),(1245,118211460325577),(1246,1094503917571096746),(1247,1040432130980929551),(1248,122407096840658888262115334),(1249,132505044336785),(1250,1026944424931295389),(1251,114363102478511),(1252,113261911916591),(1253,1026924631440031901),(1254,122105197422654854925770786),(1255,292766964349394973),(1256,102816485294234),(1257,819754099772031030),(1258,123707272585270),(1259,69823878784448976383066262),(1260,8412701705241055846598),(1261,4611978784841914384401),(1262,4612231017209721741367),(1263,113813011087535),(1264,1067482319471370445),(1265,121509928083611),(1266,1035927981598785678),(1267,103915862720668),(1268,103915862761628),(1269,8412701699742960402574),(1270,1094498968359354550),(1271,1035927981598662798),(1272,4243016880121228550169),(1273,1094498968963571893),(1274,8966135553749580988598),(1275,1089973926376104090),(1276,4612194960923368357905),(1277,1040432681274695830),(1278,968388282986971311),(1279,1040455772025569454),(1280,292766414526455825),(1281,131957301944492),(1282,1040455773166624934),(1283,8523422700980582056135),(1284,8523413693780991590574),(1285,1085496716839960746),(1286,436884901741330463),(1287,125908511481958),(1288,1044962121573064870),(1289,797205857883873312),(1290,8855495625550381531290),(1291,128107668250740),(1292,1040450275608436886),(1293,118210788769881),(1294,1089991520709894331),(1295,601708682971479263127449272524),(1296,8486511180284925698087),(1297,981851247072927834),(1298,126458401571015),(1299,129207784546474),(1300,355810211233259542),(1301,396364601467789343),(1302,15033565217),(1303,927843788289327131),(1304,1085496717980573866),(1305,7600346814585157967894),(1306,1089970077414260850),(1307,96768768688283),(1308,846779546095444138),(1309,129208119345182),(1310,522480784801194034),(1311,133055739805907),(1312,98967590600734),(1313,98967590600768),(1314,1035930730847658126),(1315,8486322025807343861928),(1316,16174022720),(1317,1121523314097250473),(1318,1040455773099507878),(1319,1094503917571063974),(1320,1094503917638443174),(1321,102816753819818),(1322,101716571013289),(1323,121510666354899),(1324,842269349196808334),(1325,119857237205085),(1326,15369773168),(1327,129208053096635),(1328,972895731106586825),(1329,103916131229862),(1330,7600878270131204579382),(1331,1094495120404119727),(1332,833262699832221838),(1333,460557220555862567430465732640),(1334,1058470170803527855),(1335,121510666248348),(1336,594281949061138196001941061658),(1337,972895731106365592),(1338,102816149790865),(1339,1026944424327389329),(1340,1085466478122491934),(1341,3357663238224448061471),(1342,128655142739998),(1343,1085496717980590253),(1344,1425487),(1345,1094503916833038551),(1346,990912328639144093),(1347,119853277749278),(1348,1085496716705767622),(1349,8523233530552564129959),(1350,128104850071694),(1351,9150679559526484951190),(1352,8929061902373466005673),(1353,544988887064920134),(1354,132505044115611),(1355,614090803558139179633424580776),(1356,16174022686),(1357,6863017556719449718934),(1358,247715023881977881),(1359,109412682432649),(1360,1058460825156141226),(1361,562982392370028573),(1362,544988885588344857),(1363,73450914556265487358607560),(1364,8670996655768945770638),(1365,128106460790951),(1366,1080993116742566029),(1367,981886981669912590),(1368,129204428857489),(1369,1925349),(1370,1035927981665935533),(1371,73448995856160252103032896),(1372,11812593819),(1373,9150666051479267508390),(1374,13960339627),(1375,8892262991467153580202),(1376,517963990765748250),(1377,1080993118353195178),(1378,1116991675178483832),(1379,15704399936),(1380,1058472370632253582),(1381,109407313256470),(1382,129204495949967),(1383,1058442681200779430),(1384,968375087236792473),(1385,1094498966815842487),(1386,1099011915513651410),(1387,8412728729038313152669),(1388,124806650757288),(1389,8412557571359201657000),(1390,8929061901823307538601),(1391,1090003059340124272),(1392,9150404784419448447030),(1393,111613048217770),(1394,1058449279075877039),(1395,4868365158278864008908126553432206),(1396,1099011914909573335),(1397,990912328102273181),(1398,129207314825403),(1399,8855495622802609111210),(1400,68915671624569631903293594),(1401,15033663521),(1402,1094478076094898346),(1403,103366643761295),(1404,968374535332282392),(1405,131957100494927),(1406,68613513974664914764382374),(1407,129207784317098),(1408,1089956879851757596),(1409,1040432681274720431),(1410,69823878640316744065187990),(1411,15435964446),(1412,1035941169831927838),(1413,133606165790750),(1414,127001244287006),(1415,8375664084311025746090),(1416,1121521114201645228),(1417,133605361377451),(1418,8154447287659701821638),(1419,126457663143994),(1420,927840490828922958),(1421,15705358383),(1422,981870484633411611),(1423,74960263297668294092652576),(1424,702640711069343775),(1425,67707889516557680544833558),(1426,517946396499173398),(1427,85768014356507),(1428,6862891406991749799958),(1429,963870386016215063),(1430,123155504037921),(1431,1008905284121591904),(1432,1035926881885814886),(1433,8966144560948835467414),(1434,1094495120404390089),(1435,391843957598109727),(1436,133056612122738),(1437,292766964819157017),(1438,211686776753012753),(1439,1035911484024561697),(1440,1099011913835569335),(1441,131956832206944),(1442,211686776753045521),(1443,3579078210304491118609),(1444,644064778452729887),(1445,9150404801458388541468),(1446,8043600124601765904416),(1447,5839020054),(1448,113811198918825),(1449,129207784661167),(1450,1080993118353318063),(1451,57128644883331395966255260),(1452,6715173337014974275610),(1453,927837185045168150),(1454,1062975969454014511),(1455,131956025942106),(1456,648553532928286745),(1457,644062579161038879),(1458,131956026753114),(1459,15436726319),(1460,131953878229050),(1461,788225053955334286),(1462,842269349196734606),(1463,65892065542198983366279192),(1464,1085492866602901649),(1465,4464621008333423632416),(1466,72542264296171569928200206),(1467,131955220398127),(1468,16107814959),(1469,9150404794861318774800),(1470,129758144454826),(1471,981863890114289680),(1472,5755794013749990645774),(1473,8855419025868774957083),(1474,128656686399546),(1475,9150404751430273728542),(1476,8043172264493277700128),(1477,62679277158430),(1478,4612194957623021518865),(1479,3579060199205053390874),(1480,292764765259038735),(1481,103366643785882),(1482,4612231007314721300512),(1483,1103507265045233832),(1484,133606770761902),(1485,66498483964537087903039633),(1486,584374197137547170308611612812),(1487,66498779112442267255906444),(1488,66196547657538609962229900),(1489,55617266144289887205113992),(1490,4464548950739385712671),(1491,1094492919233421465),(1492,7674566196924947480712),(1493,702640713217089569),(1494,851283145185796126),(1495,463918595878543382),(1496,9150512902143969075257),(1497,74960116241692341310070841),(1498,65289853400915678606860424),(1499,927827291655487521),(1500,4243192539750297198647),(1501,62871558931740610635374734),(1502,1053962166686457949),(1503,123159127375905),(1504,1026919682966642856),(1505,544988887064821782),(1506,8264573738418553749530),(1507,83569393541151),(1508,10201341985),(1509,1080962878159519856),(1510,3210089279036695240729),(1511,9150512885652569923662),(1512,981883686357368922),(1513,65288783368158364753363089),(1514,1094503917571096749),(1515,648586521364127759),(1516,927827291655610446),(1517,37783396411907901363773471),(1518,56826155070416369027842188),(1519,8966153572544257908890),(1520,128657894522976),(1521,73451099037210425460940954),(1522,8855495615104014434446),(1523,8154384211972057055372),(1524,981886981669904411),(1525,562982392235819038),(1526,65893320006336896987029526),(1527,990912328639266973),(1528,114363102445713),(1529,129206509420689),(1530,1040450275608486038),(1531,119310837670039),(1532,806213056735731741),(1533,8043483010116975058966),(1534,810742502202245148),(1535,14361845782),(1536,8855504637700055998634),(1537,74962256293718160435437736),(1538,4464630033127280664598),(1539,15705358460),(1540,133056612319346),(1541,126458871267424),(1542,15436726396),(1543,128658297012282),(1544,128658296766492),(1545,128657893703713),(1546,8633724803119682150415),(1547,8486484127351483146333),(1548,563016481593114674),(1549,15705358510),(1550,119853277724705),(1551,9150404751430206750752),(1552,74961665921321318558793817),(1553,9150666047630171045977),(1554,119857236893723),(1555,83015275634702),(1556,981870486714064929),(1557,136355549855864),(1558,69822218379288215059660832),(1559,131957167612079),(1560,8523382168583667310797),(1561,1026941125121343645),(1562,15704121408),(1563,100615582834774),(1564,102814739316764),(1565,15705161792),(1566,56825306493165181198278796),(1567,126450683093025),(1568,102814739865633),(1569,128657491869786),(1570,8929070904620286951452),(1571,15436726336),(1572,126458468614234),(1573,15705350223),(1574,8117288054694580748433),(1575,128653330358300),(1576,131957100331066),(1577,15436882126),(1578,1026919682966675601),(1579,1085494516071653521),(1580,136905438937184),(1581,73146874838493114969554976),(1582,139625333820366862),(1583,127005875372078),(1584,8523219982912391184416),(1585,78617229123606),(1586,69822218379299207961108502),(1587,599232802376341099175820443793),(1588,133056007389296),(1589,436884901741330449),(1590,114905475383328),(1591,133048558166049),(1592,133057081180274),(1593,40047618158598491807209221849269518476),(1594,37887237359087562859652910133361606792),(1595,133054732320881),(1596,8929205979070312210459),(1597,1089950282311802913),(1598,1089992616127119393),(1599,7674777867757506666632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562507,get4 s2562507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca640c01f00bd 0x14c4fd80ed0356 0x320664080af0162 0x320430c80ff0c71) (w 0x92c07c84530aa2 0x153c3a982530d1e 0x1b14637872118fa 0x1544269874c9903)) (q (w 0x320c640873e9907 0x23643628331055a 0x1cc463e80f908a6 0x23640168c6f0e42) (w 0x1cc407c8c7d08a6 0x2362156cc6f0e42 0x31bc3908731005a 0xcc400f80629903))) (q (q (w 0x23641568c81190b 0x1cc463e80f908a6 0x31da156cc6f0e42 0x120c2304c81868a) (w 0x132c561817702d6 0x2c40d88a3500ce 0x39407488b700e6 0x6cc00d8045003a)) (q (w 0x18e407f86191902 0xfb446c82ad064e 0x1d3436280f908a6 0x1c843988c7d0aa2) (w 0xdb463b42ad98de 0x1c842a8874d055a 0x6c407642ad98de 0x2ae2193c4cf0366)))) (q (q (q (w 0x754561c07f039a 0x31bc39085510e9a 0x19a63bc6c5055a 0xcc640c0e50162) (w 0x322622988d9190f 0x88c51a805114d1 0x39c02b8031017e 0x113c53b807501ca)) (q (w 0x18e407f86191912 0x7340ea807f18ee 0x1cc42a8874d055a 0x1b14637872101f2) (w 0x1463628c7b18fa 0x1442fb81050c71 0xa7449b40518d8a 0x29a631f8340855b))) (q (q (w 0x72a637c387077d 0x90456d81c5159a 0x107c4a34acd8326 0x14bc05d8a48928f) (w 0x31dc2a686c698ef 0x31ee05d86c698ef 0x19e2242c1570909 0x8043d54c898f36)) (q (w 0x242e012890a9917 0x19e243ec9ad10f9 0x80413b4c8d9056 0x66e485819a991f) (w 0x242e35581a30d39 0x2ca65fd8b290d39 0x642648c4d90e39 0x2ec43594c93832a))))) (q (q (q (q (w 0x1ba422e875a992b 0x2dae0c58b6a992f 0x2e6a64cc0ff0c11 0xdcc0334b9b8866) (w 0xd7422243738066 0x327620e84449937 0xd141a3830512b9 0xb5c460495d8f22)) (q (w 0x85c2ad4c9f8596 0x156e0b38912842f 0x161a489c1c1068d 0x9d22c3c3d307aa) (w 0x20c43484ca18522 0x3296148854a9947 0xd141a382eb0b49 0x329e079863685d7))) (q (q (w 0x2b6c5e582230489 0x9125e5c1510e5e 0x9ec31b80ff1052 0xa8430b86c30ea2) (w 0x12c43d048299796 0x69c41488b308c2 0x20a60ab8bcb0362 0x13643a24bcb925e)) (q (w 0x55c230873d102e 0x32a60c3882915ea 0x1cbc6548adb0fc1 0x1f865e5882902a2) (w 0x4241594829848e 0x10c0e685d30d86 0x18dc12581cb038a 0x1f863f081931052)))) (q (q (q (w 0x7e2414c17312ad 0x2f2e4ab81cb0086 0x273c3614ca98326 0x18dc1448a37039a) (w 0x32ae14380cf0c2e 0x1b0c31b81090561 0x71402181cd0ba6 0xa2465582410396)) (q (w 0x9043ec4cab8fc2 0x1f846558281050a 0x3fc07847d98326 0x27140058c7e8fc3) (w 0x2e6c46c8c7f88a6 0x32ae1b6814700e6 0x8b2537c31314dd 0x27f404c422d850e))) (q (q (w 0x8b605c822d0482 0x68c614cc290d6d 0x27f4289806f18fa 0x72c116825f0436) (w 0xebc1d88147004a 0x29bc44f82310596 0xbfc20a832505d6 0x32ac1b68047116a)) (q (w 0x31f618488d885d7 0xdb445a82eb08a6 0x185407f86c085d7 0x32b646c84529957) (w 0x32be35682530d29 0xbae1b6888705d5 0x22d2658c36d110d 0x2fec4854c7d98fa)))))) (q (q (q (q (q (w 0x1eb433b490b8122 0x1fcc48586930cf2 0x86c4fe806f0a26 0x8b4125883904be) (w 0x8c416583af0762 0x72c02f800b138a 0xbac17f8abd0032 0x114c19284151962)) (q (w 0x31f40a388b506da 0x11c0f281cd03da 0xdb4023881903d2 0x10ac537889e845b) (w 0xdb418288d908a6 0x2542116c8b5045a 0xc72116c22d062a 0x186a116c22d06da))) (q (q (w 0x2532175c6c701fe 0xc96347863900a2 0x1eb638880cd0d51 0x1332485cbc70d71) (w 0x7ac46a44cd8362 0x29be178838092a3 0x110a5e3c30b0b15 0x5642414bfb87ae)) (q (w 0x2443c3870098fb 0x12e2658c73100fa 0xefa659c315032e 0xc444044cb58122) (w 0x71c0b587969013 0x9444364cb7832a 0xddc42b804a9973 0x98c12f8bd08097)))) (q (q (q (w 0x97c103824497a3 0x104442584129977 0x1ecc024875a9097 0xb142674cbd8326) (w 0x2fdc2a184b50a56 0x4bc525849908c6 0x83409d87b3197a 0x12400f8193047a)) (q (w 0x255c0d58ca89497 0x292c2a68241125e 0x23e40e24a4b8036 0x242a3d9c2070f66) (w 0x2f242f7862f020a 0x2a861918aa09217 0x1892654c1930f65 0x18f414e8637126e))) (q (q (w 0x313265ec6250bfa 0x3e45798a2d019e 0x64c52581ca997f 0x2de403f4a4b8482) (w 0x330e525854d1983 0x1d4052852b0a85 0xf942a1452b847a 0x14ac04b80790766)) (q (w 0x17203cc23d040e 0x2bc4014817d02ee 0x3e45798a2d019e 0x15345bc43b388da) (w 0x14ae271862887cb 0x331607c805d1459 0x204a663c0f50df1 0x3326525854d0332))))) (q (q (q (q (w 0x332e06a80cf103d 0x51c00d81b10509 0x118423b84990692 0x204c18a84b5114a) (w 0x81c106846d1992 0x11de5258cc30a9a 0x261c06080f11979 0x12660cc807d050a)) (q (w 0xcb40fa80a701c9 0x51c267804500f2 0x9ec41080270552 0x120c16d80970932) (w 0x229423781b308c2 0x8340cc8315096a 0x1534120823d040e 0x11dc525807f1986))) (q (q (w 0xbc0148380814f 0x6ce3af8345004e 0x153452580a71025 0xeac3ae8542814f) (w 0x1e41898cbf133e 0xa841d981b303e6 0x153411e820d04f2 0x11406780f91496)) (q (w 0x2bcc51680291986 0x10d203cc54f014e 0xca404983b10336 0x2f74071818d157a) (w 0x1e4142898701d2 0x2bcc51680cf0052 0x153c52580a701f2 0x1e66618207041a)))) (q (q (q (w 0x2814442831508c5 0x66e42d8a14814f 0x12c2015c02b05e9 0x29ac34e41b3832a) (w 0x25120f9c6a90d5e 0x153434841f58542 0x9ee10682d2847b 0x51a17ac263028d)) (q (w 0x1a7a1c0c16d1072 0x65c3fb43ab9206 0x843fb88588763 0xd2419183468767) (w 0x126603e88e288ef 0x22aa42cc047068d 0x1e4123447b88f6 0x14b406a858280f3))) (q (q (w 0x9433a4247841a 0x1b741eb829f176e 0x153437785510dc2 0x22ae06a89a91166) (w 0x22ac56c82630f95 0x117445989a9034e 0x154437080bb01aa 0x91e2a682470dde)) (q (w 0x247456c81f50c11 0x110a0fac6b304c6 0x1bbc36e83d7177e 0x91c36f841b0dc2) (w 0x15342a886e10de2 0x25141448aa4848f 0x1b8412385e91157 0x1acc2a686ef0aa2))))))) (q (q (q (q (q (q (w 0x22ae45586b2848f 0x9240fa847d1435 0x2e9c56880930a5a 0x91c05d88ab0bd2) (w 0x83437086f10dde 0x1dea0fac54d0aa2 0x24c1318147039e 0x2ec2fc8ba715a2)) (q (w 0x91e106896b12ce 0x18fa455c02513d5 0x18fe4438ccb1882 0x11f44c58a6305e9) (w 0x9442b83490b66 0x22cc55e81a7003a 0xf6c33989450c7e 0x8344b583d1048e))) (q (q (w 0x1f41de42478a9a 0xb3423e806f1162 0x215c1a488850b66 0x25ac55e801d004a) (w 0xa1a17ac54d041a 0x91c10682f50c7e 0xa1a123c54d0ce6 0x1fa17acabd110e)) (q (w 0x13f42e5880f0266 0x251414482f506de 0x267e35c820d0c5e 0xe8c5a04247848e) (w 0xbd44b38857075a 0xbd21d6c20d12d6 0x26a6106811d18da 0x170408dc11b088d)))) (q (q (q (w 0x26a417a834b06de 0x153410683ad07b6 0x91e4cf82470136 0x215c31f8bdf0b65) (w 0x25ac4cf824705ea 0x111a123c54d041a 0x18fe03783ad87ae 0x7d62a8824703e9)) (q (w 0x15d44a242478eb6 0x1f3c03f81d50496 0x1bac359823f041a 0x1fa123c1f5048e) (w 0x15d60fa815716ee 0x33c30487e10c51 0x1acc10682870182 0x20b443047e180fa))) (q (q (w 0x23ac314496b81f2 0x7544b582b091d7 0x64c03f815b120e 0x1acc37582890fc2) (w 0x15d41068247048a 0x56e10687e303ea 0x20a44b5893700fd 0x69c58c817302f2)) (q (w 0x1f8c14482230fc2 0x1acc0ad88b11316 0x56e0fa820d0dd6 0x5e629e8b11118d) (w 0x117c0eac885012d 0xb82123c98b15a6 0x24c56c849f0902 0x1d7c0bc824704c6))))) (q (q (q (q (w 0x66400e80250692 0x2514531898b034e 0x1b0c590863682f3 0x15d62688b0a848f) (w 0x91c2ba8b21158d 0xdb4049882105c2 0x1f8657980fb0552 0xabc414c0f10c49)) (q (w 0x6c1a4875f0fc2 0xa1c06080cf0046 0x262c531824b02f2 0x83417a89450512) (w 0x15d4170417980fa 0xdb456882471642 0x2b0a123caf301f6 0x3c431b82b1126e))) (q (q (w 0x2514144820d048e 0x8c3af80cf0182 0xdb42e042478036 0x181441480fd15e6) (w 0x6c1a482470c4a 0xbd406080cf0046 0x5e411f807d041a 0x117c1e388c8848f)) (q (w 0x51a17ac3490f2a 0x11f4288858308e2 0x941a482f502aa 0x22cc47f81a7003a) (w 0x25141068179048e 0xe0456c87dc82f3 0x5b410688b3034e 0x73c45642478446)))) (q (q (q (w 0xd24569847d15b2 0x88c12380230036 0x5e4124824502da 0x7d40ad820d128a) (w 0x5e659e85c082b7 0x6a203cc0790485 0x318c0e541a988de 0x189407e85c083eb)) (q (w 0x2bea06cc0d90c0a 0x63c51842438666 0xbd60f88658848f 0x2482092c1251735) (w 0x49c1164381865a 0x15d608287b4845b 0x159a015c13b0055 0x119c2ad41318262))) (q (q (w 0xece00d83b288cf 0x1d922adc121190d 0x48463945678242 0x2ee29780ba8b07) (w 0x1a422b3c0d10acd 0x354482465991f6 0x1f7643486208ecb 0x1f863af89390689)) (q (w 0x18f2176c2ed08f5 0xc8c18c447b97ae 0x20a600d802a8633 0x21a600d801f134d) (w 0x1ada456c59b0a25 0x31419a48b19702 0x35c00a80ec91ff 0x6be0d780e681af)))))) (q (q (q (q (q (w 0x200e401817711a9 0x24163118beb0c79 0x18a436f80cd0d31 0x16b60b585ac920f) (w 0x248607c80e915e5 0x18ea21bc4370d8d 0x32bc33b49378fba 0x1b0c129874e9273)) (q (w 0x1384319496b8d1a 0x267e1488b3a9317 0x189431b81e10b71 0x1792482c9051353) (w 0x189407a86790106 0x292e20d86f09437 0x29ae31b80410dd5 0x1aba561c15d0391))) (q (q (w 0x20064008603053a 0x3ae009801b01d5 0x1b7a06bc0d701cd 0x7ac47c4a4b9496) (w 0x1bbc26f874091f3 0x10441cc841295a7 0x12bc0d484b88733 0x2bee1898c328353)) (q (w 0x1b0a585c36b1579 0x134c35f4b1189a2 0x134c3a14b218d86 0x1d5259ec7511677) (w 0x9d413b82910402 0x1a24048863284ef 0x2dde0838bcc9683 0x2d0218dc3170635)))) (q (q (q (w 0xeec1dc8a2b14ca 0x2f2a515c3b91612 0x67c0984a65832e 0x97431d413184e2) (w 0x1e3427b419f8bba 0x2902138c2d510ae 0x29d43c6c1e503d2 0x2c2607d829f1483)) (q (w 0x38a520c13d1481 0x64c014827f043e 0x3e453a878d019e 0x18a10fc0fb1612) (w 0x154431b427f8032 0x7b411686f89613 0x87c3188af314ea 0x87c5d68984843f))) (q (q (w 0x284c31e421f9482 0x20ec4af86249427 0x17f431e84150a9e 0x18e44afc631138a) (w 0x29042a882049483 0x31e06384049483 0x101605e8225016d 0x1a740628b270c05)) (q (w 0x4242de4a75963a 0x4242e44b1d8cf2 0x3fc30b4b278d6e 0x23ac3594b418c6e) (w 0x1e0603e878091d7 0xf2a5c0c8830019 0x1a0a5cdc39107ce 0x14643644bad978a))))) (q (q (q (q (w 0x19e436385e50aae 0x2f1612f8a42976f 0x311a5e5c4e10d7d 0x2f365e5807f0092) (w 0x18da5ebc90b1205 0x2f7636185d30212 0x277a58ecb1d0c41 0x2fae16d8bdf862a)) (q (w 0xbde3f582f70595 0x23c23f5c3d718d9 0xd4c08d48f18052 0x30ce26e807e8237) (w 0x2da620c0cd080d 0x14fc03c4c738746 0x14141c38a228a7f 0x2c9c3164a238a12))) (q (q (w 0x321e0db8760964f 0x32be2e980370c6d 0x176265ec41b12d9 0x6e43864cc3806e) (w 0x97c5d14cc98c66 0x31ce1d48c729747 0x24ea457c315115d 0x124522493b862a)) (q (w 0xca419684fe948b 0x18c407f8610999b 0xcbc6604ccf8d7a 0x3644d0836d028e) (w 0x24c405825f0aa2 0x3ec57983ed01f2 0x28fc1e5432f999e 0x333c2298093113e)))) (q (q (q (w 0x3e407d83ed065e 0xc74006480b95e6 0x36444f82311016 0x24c1e58453199e) (w 0x3e407d83ed065e 0xbbc03d423195e6 0x114c1e583a50462 0xcbc049893307da)) (q (w 0x8c607d8af301f2 0xc240168abd004d 0xd12016c045110e 0x11411680630032) (w 0x3ec57980f906da 0x182418ecccf01b2 0x116e166845a9017 0x24ce2a684d10c2d))) (q (q (w 0x2bca51fc3150c2a 0x11f412c4cd18a9e 0x1fc309856d13be 0x153430b84d709a6) (w 0x24ce4998615147e 0x28fe20a841114b5 0x185c49984d50c11 0x4f444a49338a9a)) (q (w 0x334e26b807e912b 0x335626a86090092 0x184c12c847d1965 0x134426985ff0c2a) (w 0xd2426a860909ae 0x96626a860919aa 0x182412c8315189d 0x2514400425989aa)))))))) (q (q (q (q (q (q (q (w 0x30cc30a4c4f8512 0x6c4de87f719ab 0x183c05d80230042 0x185c499861b0aa2) (w 0xc5c0884cd784b2 0x335c20881118626 0x1544307841514b6 0x182a66cc2590c2e)) (q (w 0x335c088888317f6 0x96430b85510c1e 0x44666c89330c36 0x55c4e384fd12ad) (w 0x137426d85ff0c12 0x185c2a8860f0176 0x13f6499861b04b2 0x2ff41048ba705a5))) (q (q (w 0x185422e8bd51202 0x2ec55285db09fa 0x24cc30d85510c1e 0x96430b8605189e) (w 0x2d5c3f144fd8222 0x16da2edc1571952 0x28a409986091386 0x17fe12c86170c0a)) (q (w 0xaa40f7807d0bfa 0x24020f7c07f0512 0x1f8c0fd8adb12e2 0x13f4580861903de) (w 0x154430780bb0bb6 0x96430b89330c36 0x130c25a41ef8c22 0x182e26e86148987)))) (q (q (q (w 0x1fc0f7818d0986 0x183c05d86110bb6 0x186c12c86170aa2 0x1e042ff41ef9266) (w 0x6c2fe87f700fe 0x183c05d8a3f0182 0x180c499861b0aa2 0x185c30281ef1002)) (q (w 0x24cc30d883104b2 0x200427e86190c3a 0x1522261c60503de 0x20042618021147e) (w 0x186c27e8b0103de 0x18742a8860f1266 0x7be12c86170c0a 0x24cc30d88310c39))) (q (q (w 0x18340dc85fc8987 0x180c26186190222 0x7c3fb807f0c3a 0x183c05d81ef004a) (w 0x1814499861b0aa2 0x1862088c2590c2e 0x8c08888b30986 0x2002088c1ef004a)) (q (w 0x182a261c289050a 0x130c0888a5b062e 0x9400f87f700fe 0x186c05d81ef0046) (w 0x18142a8860f1266 0xaba088c2590c2e 0x181449981111696 0x332c4c1884a83df))))) (q (q (q (q (w 0x7bc14488011292 0x1544307841514b6 0x7be12c86170c0a 0x20040c9819919a9) (w 0x13c45ae44fd8c0a 0x2a54443888500fe 0x23ec03783350c12 0x6c06a8c390c1a)) (q (w 0x13f414280c10046 0x154430782891002 0x185c30281110c02 0x2d2c15781ef04b2) (w 0x2bcc30289330222 0x44612c86170aa2 0x2aea0f7c4f90901 0x127a12cc48102f6))) (q (q (w 0x5720bec2fb02fa 0x327a17dc16f0176 0x140c1c1826d0f8e 0x1404214856908aa) (w 0x12c660084b08853 0x18da274c4e90a95 0x15f414244fd971a 0xe5420789ed15d2)) (q (w 0x17440f086c08ad3 0x281427d89128afb 0xb2a2edc2db135e 0x2d241a345ff88ee) (w 0x183e53088a68c17 0x17fa308cc3f0e35 0xe442ffc2db141e 0x22b42a1461b8882)))) (q (q (q (w 0x212e10482d28c3b 0x18e2456c4d10e91 0x33c30c829d139e 0x7340ca82850eaa) (w 0x1b14489c1951472 0x252615886c49267 0x25240e6894310c9 0x18e407f89330512)) (q (w 0x33c30c87130d8a 0x13743a3493381aa 0x4743b149438ce2 0x1d8e2a88720823b) (w 0x260e33884d718d1 0x270e4d380c11689 0x32024e3c4d70ce1 0x76c37649cf8242))) (q (q (w 0x19c426e84e30e8e 0x270a4e3c9c70e9a 0x138c376831106ce 0x175402886710e62) (w 0x135c3a64367938e 0xd9e4a1867106ce 0xc443e288870731 0x1384271873f0dda)) (q (w 0xd9e4a1867106ce 0x1f1438083d70ae1 0x138c37687130e42 0x135c3a6854d0ea6) (w 0x1441b384e10e7e 0x250c18a86711306 0x15c633884e30dda 0x15c41a5893f0ea9)))))) (q (q (q (q (q (w 0x14439083670e26 0x46a1b3c6391306 0x318c65b411b87c2 0x1cc44dc8981159a) (w 0x15c61b3819300fa 0x10744ef88ff0dd9 0x1c4c3cb86191196 0x8c06a801b019e)) (q (w 0x1441b3857110b6 0x176c04c441d8c72 0x302426887f70e9a 0x1243a3846306ce) (w 0x10741b381931092 0x18e220ec41d1672 0x1441b389330ae2 0x1c842688c688ae3))) (q (q (w 0x10762b88747083a 0x18e22b8c1cd1291 0x1b12338c03501e6 0x32c4078485b9942) (w 0x216c3aa46718ce2 0x232e20a8c9a90b7 0x26e446a821d1469 0x1aaa499c367032a)) (q (w 0xf5c638485b90b6 0x252610d87ce9287 0x316a4c1c0250691 0x94c02883671926) (w 0x72455583469387 0x55c4428098938f 0x30244ab8049004a 0xef251ac3671672)))) (q (q (q (w 0xb3465889439286 0x1e1c1a4868f0e02 0x255c024802502ae 0x18e41b38731146a) (w 0x13443a68c091672 0x21241b34a358e8e 0x1d3251aca351672 0x1bb426a833b1286)) (q (w 0x1aac06687131552 0x23ec192803510ca 0x1441b387310122 0xc963478a350c72) (w 0x14447a8ab10ba9 0xd9c5f586ed0c72 0x60442d45d5946a 0xd407781c710ca))) (q (q (w 0x16820e3c63906ce 0x33430c87131322 0x26e242dc7310186 0x216c355819512fe) (w 0xf3416c81c701e6 0x1441b385d500fa 0xc943808a350c72 0x11e427f8552838f)) (q (w 0x7145138aa10362 0xd9c57281951266 0x1c4a2eaca35087e 0x30c0668619178e) (w 0xfc41f985d50d56 0x3cc3db85f70ee6 0x28d431c80510e62 0x71c19287010d1e))))) (q (q (q (q (w 0x175619b8446864b 0x31e433845f780a2 0x186602887311552 0x1aac30c85f70dd9) (w 0xf44192803510ca 0x28d431c8367038e 0x71e1b382930d1e 0x134c3a680bb18e1)) (q (w 0x1d52192c1c70e7e 0x1d34638868f1386 0x71c39f84d30d8a 0xd9c55c8325146a) (w 0x16ac14e8c44838f 0x1442b882890eaa 0x71c1b386c5039a 0x5dc0b58482838f))) (q (q (w 0xc961af88c282d7 0x1d1a2b8c1c70ec5 0x15c62b8874d09a2 0x31822fbc1c718b1) (w 0x270c347405180a2 0x1d54362829100a2 0x1d342fb87530d56 0x153c4e1875280a3)) (q (w 0x1d540e387210d1e 0x6ac58745f78d8a 0x55c57e89fa8c33 0x2d540ca841d0bee) (w 0x1b14489836700a2 0x1c842a8836700a2 0x1c82028c571038e 0x14439f81c71906)))) (q (q (q (w 0x2c0c5298a4280a3 0x1af43d9895103ce 0xa020e3c157038a 0x55c0e28b030c32) (w 0x55c2b787d486cf 0x71e0ca81c70d86 0x12d43e684f303f1 0x2c0c52a8157038a)) (q (w 0x65c3fb801f0086 0x15c626a86c2883b 0x1b1c36484551831 0x299412d854d149a) (w 0x55c56e82130282 0x71c028841d03f6 0x17de32d82930cb6 0x2f0452181ad0fcd))) (q (q (w 0x2944104829302ee 0x107620e81570d7a 0x10c2f28c5d0b81 0x2654312807d0126) (w 0xd40e3841d02ae 0x10742fb81970fee 0x134424841c78cb6 0x1b04239822f0a5e)) (q (w 0x30ea20ec1c708c6 0x2aec27d85f7868a 0x740e48025083a 0x118c3df81571366) (w 0x24ba20ec65b038e 0x196c20e827904fa 0x13ec00e85f684f3 0x1efc12c8957004a))))))) (q (q (q (q (q (q (w 0x71c23182791606 0x255a13ec65b02ae 0x55c35e82611782 0x118c13c8b03124e) (w 0x9e613e865b038e 0x23d404985511659 0x1243598a4d0c4a 0x7b42e0807d0fee)) (q (w 0x71c23188031576 0x196c0ab8279038a 0x124402487d484fb 0x11cc117827d0a5e) (w 0x9e43fb81c708c6 0x253c35a427d8cb6 0x13543598a050c4a 0x9642e082670bca))) (q (q (w 0x290c47c81e50d86 0x9f44fd87cf0436 0x1fdc0e28803006a 0x55c35e846304f2) (w 0x196a13cc1c70cb6 0x3ac458427d8092 0x25c0818b811106 0x89412f87cf0bca)) (q (w 0x79c0a3820914c6 0x25844ab801f0036 0x55c13c86250d7a 0x8962e0827d0cb6) (w 0x2c0c149820911f1 0x196c35e8225083b 0x9f4359857104f2 0x9f658886c0844b)))) (q (q (q (w 0x940ea4491838e 0x1acc08d8a4883ab 0x153436385c103aa 0x1af420e825f0bca) (w 0x7ac52182090f9e 0x7243fb81a50922 0x196c13c8157044a 0x89601c86b28237)) (q (w 0x2c42248c1731789 0x1af404b8491083a 0x9e40e481a50d82 0x46c01a87f702ae) (w 0x2ada248c1c70cb6 0x1fdc13c87cf0b5a 0x124432d81570392 0x892248c11b006a))) (q (q (w 0x5dc3fa862505b6 0x8960ab80350392 0x75435980390c49 0x290c1048ba70f9e) (w 0x7240d28491044a 0x170408d80350fee 0x46e13c865b02ae 0x1b0432d81ed1621)) (q (w 0x196c149811b038e 0x139c26b8b210237 0x17a426a85f4834b 0x31e20f80c683ab) (w 0x144a112c2c104e1 0x1472138c3af074a 0x12ec4b6449186d6 0x1fc5f585e88a3b))))) (q (q (q (q (w 0x135c26a85f30be2 0x15442fa84d109a6 0x20ac1ff85068a5f 0xffe28c82011062) (w 0x142283ca4f00a1 0xe433e45f78f92 0x20c29746198b7a 0x196e2388b968c73)) (q (w 0x3f601b80fd1261 0x142338c36b0689 0x24403745158a2a 0x17ae31c85ea8d1f) (w 0x277a31cc8fb00dd 0x1962355c2db0046 0x33c1d9870305d6 0xbae06086ab0c76))) (q (q (w 0x118426c8a6d0e91 0xccc0118a4502b6 0x2122175c2eb0e82 0x27441428ac50356) (w 0x2b12175c2eb16a2 0x309c2d689fb0476 0x175c0848035040e 0x6dc08d863b0086)) (q (w 0x19661758ad28477 0x274465b8a591589 0x7c41046ab832a 0x6544e88285158a) (w 0x8ec4fb46b58d56 0x23540a9817714a2 0x196414386ab0d6a 0x124331801b032a)))) (q (q (q (w 0xdb4116827e832b 0x333c06c8047116a 0x135403f86b301f2 0x1b0c57980fb09ae) (w 0x8ec2a88af28477 0x1aae07f811084ff 0x5f424f817b017d 0x5f664c86b282f7)) (q (w 0x81408880ff0475 0x1fa11dcaf30aa2 0x6e434c46b59372 0x1af627186f10dbe) (w 0x2c0c14982090f19 0x29dc0118b9e8d8b 0x42435f46ed8032 0x46427e47018b9e))) (q (q (w 0x189431e85b90c46 0x136c3a244fd8bba 0x16e408285b48e07 0x46408485dc8b6b) (w 0xa4441541198b6a 0x1c4e5a481c88b6b 0x2b52390c29f15b1 0x4c2294c9790a52)) (q (w 0x4c60b28201049a 0x2b3a19dc33b0779 0x10c47e473183ce 0xc4c4c88bee8e7f) (w 0x16ec4ce840a8e8f 0x1f0c4dd45bb8626 0x1422ddc5bb113e 0xe54028474d8fce)))))) (q (q (q (q (q (w 0x84e2808212872b 0x142104c20900a1 0x1444028420b8416 0x143e28780508a23) (w 0x142289c51300a1 0x1404231445d88ba 0x142e285805088c7 0x842286c50d00a1)) (q (w 0x14041cd42118a02 0xe461c880508737 0xe721c9c39300a1 0x834028439d8a02) (w 0x14962928050841b 0x1422c8c5010b21 0x140423047539106 0x1d56464805088c3))) (q (q (w 0x1423b1c8bd00a1 0x25e4028478d901a 0x1f26280896e8f6f 0x1423f3c97700a1) (w 0x16c4028476f8ede 0x16ce2d980508b63 0x245a3fac97b00a1 0x1d6402848038a02)) (q (w 0x20364cb80508eb3 0x142200c40100a1 0x27d402844898912 0x216e4f980509043) (w 0x142441c5011329 0x1e3c028477f8efe 0x22f628089f68f1f 0x142113c22700a1)))) (q (q (q (w 0x2a9c028452d8a5a 0x23f657480509193 0x1ce2489c50115bd 0x231c02847398a02) (w 0x245e57a8050918f 0x1423e5c7cb00a1 0x27b402849279356 0x24ce5898050925f)) (q (w 0x14245cc8b900a1 0x2ccc0284943966a 0x24ae4958050929f 0x142169c2d300a1) (w 0x2a3c0284961937a 0x816102805092db 0x1424b7cb9900a1 0x1404153497797aa))) (q (q (w 0x25e656a8050854f 0x1424b4c50112d1 0x1404548497b97c6 0xe06280838092ff) (w 0x26ca4caca6700a1 0x140450e49978a02 0x360068050933b 0x1423c2c78500a1)) (q (w 0xa0c0284945928a 0x26ae50f80508507 0x14232fc5010cbd 0x140456e48b39166) (w 0x88628082209367 0x1424dcc50118cd 0x56c02849bb94a2 0x259e4b3805082b7))))) (q (q (q (q (w 0x26024a3c94700a1 0x140433249818a02 0x29e28080a68ccb 0xe623efc7df00a1) (w 0x2a0c02843998a02 0x270e5c08050937b 0x14213bc50104ed 0x212c028431b8636)) (q (w 0xbde17b80509097 0x14230ec61d00a1 0x2054028461b8c36 0x27b65cd8050902b) (w 0x14213dc27b00a1 0x140442745698ad2 0x9e62808278909f 0x14220ec41d00a1))) (q (q (w 0x8ec028427184e2 0x140636280508477 0x142362cc9700a1 0x2dec2e040518a52) (w 0x27ce5af870e8a53 0x27d634584d10d19 0x1a0a41ac0351069 0x109415249f78886)) (q (w 0x1096058805e854b 0x180433c80ff0c41 0x287407c8ba8943b 0x28d60148a1c943f) (w 0x28fe53b844f1769 0x28fc526c64f0cf1 0x3e43438a1f147f 0x28fc50e4a1f943a)))) (q (q (q (w 0x2fa51fc68701f2 0x20c2527c0f9015a 0x3844e1828510a6 0x153c2298691082a) (w 0x7c00d86790c9e 0x3e40528099003a 0x293c0228a3f0d26 0x1a22070ca1f143a)) (q (w 0xe2c16e848309a6 0x15441fc83ed0d1a 0x70433c864f0a9e 0x11451f802900ce) (w 0x38405e8a1f143a 0x88c4e940e181f2 0x20bc03380ed02e6 0x1a1c2a78a770866))) (q (q (w 0x193c1628a1d01f2 0x2ce33c80e10166 0x2cc0e0c8d90c9d 0x702059c6790d0e) (w 0x1a1c33c80b30066 0x29dc22940b3943a 0x88c06782a28383 0x10c441780e501da)) (q (w 0xe2e50e80f90a9e 0x193a1fcc1ab0545 0x3840518a350716 0xa2420a8ca28717) (w 0x30f4072854f1386 0x7c00d864f0132 0x287434980f9008a 0x38451a86790146))))))))) (q (q (q (q (q (q (q (q (w 0x17c53b864e8147 0x1a1c33c838b0146 0x19a051ca3501f2 0x153c53b826b02e6) (w 0x28d407086870c9e 0x28c05b8075080a 0x19e450e80b301f2 0x114c00d89ce8147)) (q (w 0x14c0278a4d138a 0x287407c868700aa 0x9aa027c0a30016 0x134434540538446) (w 0xc9c0108023096a 0x287407c806306e2 0x2b422940558d1a 0x13c06d805500b2))) (q (q (w 0x2c4e2855101f2 0x13e3438a1d0146 0x271403a80b10381 0x15c65640558016) (w 0x15e00589c50066 0x15c076804f01c9 0x3e434389c500aa 0x2934051800b143a)) (q (w 0x41433c404f963a 0x13e02785e10c42 0x13c33c887d0f75 0x1a24269868c80ab) (w 0x19f2059c5510147 0x142ae40b793aa 0x19dc3d187670406 0x115422b8b550b3a)))) (q (q (q (w 0x1a0451e83870a06 0x2b845f5842900de 0x19ec320854f0d26 0x11cc310804f0d0e) (w 0x13444fa80b70166 0x154434684d70cae 0x2ce04380f4800b 0x195c023803300c5)) (q (w 0x16ac2e385bd039a 0x1a1c22788d903fe 0x19e43498621009e 0xdb463f40db8246) (w 0x7fc2de40e18246 0x188434380db01c2 0x1a4c2a8868d0cee 0x1a4c33b80550cf2))) (q (q (w 0x135434640558a9e 0x15602a80b681b7 0x2baa05bcb551325 0x117434440e18616) (w 0x27d4269865716aa 0x2d520e0c68d09ae 0x15440e041ff88ba 0x13fa02ac00500aa)) (q (w 0xdbc1a289c7106e 0x253403741c1808e 0x9ae0c488488407 0x61e09d8187148d) (w 0x8ca1c5cc251055 0x27fa003c235000e 0xfbc3c64429940e 0x226c22f87630d0e))))) (q (q (q (q (w 0x2dc40304433872a 0xd441a9868d0b7a 0x18602784450d0e 0x184341854f0f19) (w 0xbbc33e801f0032 0x250c21987590912 0x1d4c44d82cb082a 0x216c1ca8763081e)) (q (w 0x26ac576868708be 0x20841ca889b07de 0x35441040618d0e 0x184499856886a3) (w 0x103a030c3510b62 0xe54410806101aa 0xe54450878480c3 0x1a1c3b489f686a3))) (q (q (w 0xd4420a83d1009e 0x30407886208867 0x13c220845f10ee 0x22e403e8061072a) (w 0x238c30044578866 0x2bb418d86770c42 0x10cc45c807d009e 0xa5c09a431b872a)) (q (w 0xb6434989910c02 0x10cc3ac806108be 0x188214bc3510d0e 0x145c28981fb1546) (w 0x18041ca8677052e 0x117c16c86931322 0x1a1c219875900c2 0x195a14bc31b06a2)))) (q (q (q (w 0x24cc00f8a290396 0x11f414b86211282 0xe54027831b08be 0x22e403e875900c2) (w 0x18622b867d0866 0x1ae2bc859300d5 0xc7c03584210d25 0x1a145fd834f088e)) (q (w 0x1bc1fe804f0cf6 0x153434887d100c2 0x1354346843f00c2 0x1ac4ea868280d7) (w 0x196c53f89fe80d7 0xb2c1c985b312f2 0x5c406d83890926 0x1a2422e85070ede))) (q (q (w 0x1a1c03582cd05a2 0x51a030c06100de 0x2e54377406b951a 0xa5e36f86e10de2) (w 0x185a168cb690d31 0x14640fb431b89aa 0xd3e26a871e863f 0x15ec39143518dc2)) (q (w 0x17d426885f28867 0x200444586c888af 0x154426b872e8907 0x1cac0d9807e8913) (w 0x11bc23584d909c2 0x15ee2698a5c8ad3 0x50c0a2813f1662 0x1efc244807e8b27)))))) (q (q (q (q (q (w 0x1226236846b0b26 0x1a8c11c82011019 0xb24238846b0366 0x50c2b5809108de) (w 0x29722c9c13f028a 0x26bc2c9872b09a2 0x12040a484890d0e 0x1ca44ba846b08da)) (q (w 0x122624489250af6 0x283c3728ab31895 0x122631884890af6 0x1caa2bdc42b1509) (w 0x135426886e512a6 0x1544163846b0e5e 0xc4425744898912 0x2cc2257c46f08d6))) (q (q (w 0x11ac03f899309c2 0x50c0a2813f08da 0x2ecc3d586308b27 0x1f7c0fd8a430a9a) (w 0x5140a188fd0ad6 0x11c44638687027e 0x12bc372459d88d6 0x1fc61984e30e56)) (q (w 0x1efc2b48b30895f 0x11b423584af0bc3 0x193e0a28143027e 0x1b944d78c210a6d) (w 0x1cac2b484db0e52 0x11bc236846b0366 0x167439c87350912 0x4fc0a28a431766)))) (q (q (q (w 0x153425781430c9e 0x7b463585cc895f 0x51409f8a43039a 0x167624487190286) (w 0x14dc2b48a0f1841 0x4fc16382c306fa 0x1cd42448143028a 0xdbc26d86e48587)) (q (w 0x13fc2a687390586 0x50c09f846d0b3a 0x11ac0d9872b028a 0x15345d942c388de) (w 0x4fc521822f0586 0x1a1a161c143028a 0x11b423582c30bc2 0xb0e0a28143027e))) (q (q (w 0x283c2b58c211361 0x11fc16684e30dca 0x4fc23581450e52 0x1fc244846d0286) (w 0x12bc385854d09c2 0x283a161c2c300fe 0x1cac26d86e50ad2 0x231c40685930366)) (q (w 0x11c423584af0586 0x18c20d9c46f0592 0xc4438588e9019a 0x1cac37281a905fe) (w 0x1c6423584d909be 0x1a8c0a2813f0912 0x50c09f857f0366 0x137439542c3828a))))) (q (q (q (q (w 0x11ac237807f1296 0x51410787de858f 0x1efc3438bb310ce 0x1ca42408149058e) (w 0x11b4235854d0586 0x4fc52181b30d46 0x13aa09fc1450286 0x1caa0a1c25307ae)) (q (w 0x4fc3978ab309a2 0x5160228a2c827f 0xe720d9c0490c3d 0x6c6198b0d0732) (w 0x232c20842c3803e 0x153431b88250f92 0xb6c08f843f0036 0x16e457c811d0c76))) (q (q (w 0x1fc312801f0f8a 0x1240d982c30786 0x56c4b38904823b 0x6cc16183c3023a) (w 0xccc2dc8625023e 0xe7208ec13f0092 0x47e199815b133a 0x2092161cac910a9)) (q (w 0x6cc16142c78a9a 0x99c28082c68367 0xb0c5e1863a8587 0x1fec3fb8983059a) (w 0xb04317862b00fa 0xb0e0d9839d072e 0xb0a163cc331619 0x6cc1ce82c70092)))) (q (q (q (w 0xb0c1d988aa8587 0x4fc0d980490fee 0x65c3f942c7812e 0xb2602487f71616) (w 0x1fc1bec4d71611 0x2b2a0d9c1b30592 0x47431d834907ae 0x18d431b81db0a9a)) (q (w 0x18ac03e8c3309ae 0xc4c163807f0c5e 0x6ce04b81b30586 0x26a4159854f033d) (w 0x15443f6836d0232 0x6cc04983c70c4a 0xd2418a87f08587 0xb260228637058f))) (q (q (w 0x18dc164811d058d 0x6cc161862f078e 0x39464e85fc858f 0xd1c00c80230696) (w 0xf1c08e812d0692 0x24c161890b0c5e 0xe3c31683a50752 0xdbc5f842c98366)) (q (w 0xb260d983c70592 0xb1a235c89313bd 0x1e2c25942c78592 0x2fc2112c13f044a) (w 0x22cc27e813f0f22 0xc4c01280230736 0xf1c16382250126 0x4741a442c98366))))))) (q (q (q (q (q (q (w 0xf1c16482c30c5e 0x1e441a1411d8366 0xb2408e82c3808a 0x4fc0d983c7058e) (w 0x1f1c48580f4823b 0x4fc01a809300fa 0x3620d9c11d0682 0x3d4163c0f901ca)) (q (w 0x159403e801b0026 0xe941d48035023a 0x173a0d9c3490366 0x5e60bc846909c2) (w 0x28b408c8b610a5d 0x29c468861a8593 0xa1c5f640a788e6 0x9401180a70482))) (q (q (w 0xd1c16481790626 0x4741e180930366 0x324438d40a780fa 0x1534164c67302f3) (w 0x943fb87a106d6 0xd1c053807f062a 0x29e0d9801f0366 0x204a1a1c4d70d51)) (q (w 0xd1c1b787a10fee 0x9418a80a7008a 0x10ac3d240a78366 0x6cc0a283488367) (w 0x392236c313063a 0x51451680290872 0xb1a237c23b01f2 0x392163c01b0026)))) (q (q (q (w 0xd22238c0190046 0x11bc229836d058e 0xea407c823b08e2 0x237452b8397073a) (w 0x15443d042c788da 0x8fc2a186731646 0x1fdc0e58b510936 0x474163807d0ff6)) (q (w 0xe5c1d382c111ba 0x9418a80a7023e 0x48c238423f803e 0x11c40908bec8247) (w 0x1f411f807f1652 0x295c08e8097058e 0x29c08f83970752 0x1fc2b28bec847f))) (q (q (w 0x318c1a4439d93be 0x47c11f839c874f 0x47405382c700fa 0x8fe09f82c2823f) (w 0x474163807d074d 0x29e08f8313014e 0x47603f8c331829 0xe0c03e83bf00dd)) (q (w 0x29e05383c7059a 0x114a08fc1211899 0x1742093c36d024e 0x21e415842c389a2) (w 0xe763828756858f 0x11b624188010d29 0x1c320a6c14d166d 0x1d0a237c71109a6))))) (q (q (q (q (w 0x1c343a0871b172a 0x172c5bf84448903 0x122605380988907 0xe9a24dc5df0a21) (w 0xc5453443a7862a 0x28b41d3862f150e 0x2fcc24483c700fa 0x208a1d3c489078e)) (q (w 0x12d446881590276 0x2f7c00e886908c2 0x230442e83111012 0xe3c18884b3027e) (w 0xf1c05383a7072a 0x204a0acc13f0912 0xe3c1e384b313be 0xc4c09f81590912))) (q (q (w 0x12be0ac8854874f 0x5641c888570fe5 0x122425783c706b2 0x176c42444fd827e) (w 0x282402489830fe6 0x29c25784fd08c6 0x12be0ac8489078e 0x28242ed804908d5)) (q (w 0x260c4f2446b88c6 0x11ae235815f0092 0x57e45e8a0902bd 0x47c0af8af31651) (w 0x209402283490046 0x1f404a87ed08d6 0x56423184af014e 0xf1c3e483a50752)))) (q (q (q (w 0x57e1d384890786 0x11ae07c847115e5 0x306c02489830395 0x12240af8a05078e) (w 0xa1a0afc15908c6 0xbcc4d784fd8a1a 0x11cc1a4861b004a 0x13f4504435986b2)) (q (w 0xd661ac8049003a 0x1e841ac801b0871 0xe4411281590786 0x29c24483c702be) (w 0x27cc3b38c5086b3 0x1f41ac8391044a 0x57c2578159074e 0xb2a0acc489078e))) (q (q (w 0x8fc184801905f2 0x8fe09f8791008a 0x2540ac80f9145a 0x57c1c883c7014e) (w 0xdac40941598912 0xbe626b863682bf 0xc2618a87710691 0x208c3b0813b18f9)) (q (w 0xea40bd815f0612 0x1fb41b287c708a2 0xf1c1e1854f0aa2 0x29c04a81590912) (w 0xa9c4f2415f827e 0xdac1c884630a9e 0x277c1a380250f8e 0x5640af8bdf0092)))))) (q (q (q (q (q (w 0x4fc0538489078e 0x1ae44c786c882b3 0xc265c3862482bf 0x4fc1e283e70f11) (w 0x60e0ac818286b3 0x2ab21d3c1590791 0xe6c00643c3802e 0x118c2148b1a878b)) (q (w 0x3a2214c13f00fe 0x1a0a017c02f17ce 0x2ef42214439969a 0xb2e09f82ca8913) (w 0x223a257c13f0ee5 0x4fc3e344fd827e 0x150e09f88968a1b 0x1e222b2c13f0f05))) (q (q (w 0x4fc46c4569827e 0x164e09f87b68ad7 0xfba0a3c13f028d 0x4fc3ae43ef827e) (w 0x173609f89908b3b 0x2762200c13f0801 0x4fc3c345db827e 0x178609f89a68bbf)) (q (w 0x275a30dc13f13d5 0x4fc1e0461f827e 0x18c609f8a768783 0x215a327c13f0f85) (w 0x4fc2d24657827e 0x19ce09f8ada8b4b 0x2232343c13f15e1 0x4fc58246a3827e)))) (q (q (q (w 0x1c1609f894e8dcb 0x12ca2c5c13f0b15 0x4fc2b344b3827e 0xa0e09f82828acf) (w 0x2b5a385c13f113d 0x4fc4e24719827e 0xdde09f83768e53 0x31d22c1c13f0b05)) (q (w 0x4fc4e5472b827e 0x8b609f822c8e5f 0x1e4239ac13f1781 0x4fc4044739827e) (w 0x1d7609f87b28eb3 0x1f82025c13f0095 0x4fc57d4769827e 0x1dce09f88f88ee3))) (q (q (w 0x2aa23c1c13f12b9 0x4fc17b4787827e 0x1e2609f884e85ef 0x142376c13f0dd9) (w 0x4fc20e4051827e 0x1d1e09f8746883b 0x31522ddc13f0b75 0x4fc02b478b827e)) (q (w 0x1ae09f806a80af 0x38a09fc21b044d 0x13845c5421b80e6 0x1b2a3c6c07f1866) (w 0xaec44c479189c6 0x2d3a3d2c6db0572 0x1ece31387ab8122 0x1106220815917e9))))) (q (q (q (q (w 0x1b2a3dbc54d0db1 0x64c46a47c389b6 0x1f1e1058c330ee6 0x51c619877304d5) (w 0x9ae3e1820b0f8e 0x1f0a1f7c3ef0881 0x9ac6198193157e 0x1e963d286d884d7)) (q (w 0x1b3a135c26b0a9a 0x43461880350f46 0x12bc368836108ee 0x1f1e22082db07da) (w 0x179c3e4c0350ae9 0x1a5c3d986cd0f8e 0x1f7e35887c304d6 0xb6c3ef83c10bb5))) (q (q (w 0x20c3b386cf0882 0x1b343e385e7020a 0x1f0c13586970f66 0x1a5a135c6270d62) (w 0x94c3d9cc930f76 0x153435886d90db6 0x1ac23e1c26b0daa 0x154436887c3021a)) (q (w 0x16662cc84b28f87 0x1f1e15c82bb10d5 0xadc3ac8c410d9d 0x9ac36a845d0572) (w 0x1f7e3e1865d0f22 0x1f8615c82b71881 0x1b423efc7c70fbd 0x1c2c4a686070202)))) (q (q (q (w 0x1f1416b86cd0b9a 0xd41d286570966 0xc443c388770822 0x26f2303c26b0daa) (w 0xe2447e82cb075e 0x16621c4c45d0fce 0x1666188844105b6 0x138c36580d50c0d)) (q (w 0x1f7c34b87c30cba 0x1b6c5eb86d08c0f 0x2a241e884af0a86 0x1eac36682db0882) (w 0x181c367826b0daa 0x189c3e1865d0f22 0x1b4448f86da84d7 0x1b3c15c82b70aa2))) (q (q (w 0xae415b891e8c0f 0x13843d9865c856f 0x189c08686db0d62 0x1eae2a886d10d62) (w 0x1b4c3d584d90da9 0x153435886d904a6 0xad4549426b84d6 0x269427e47ab8572)) (q (w 0x1ece3f0862689fb 0x1f0e36b84d70cb9 0xfac22047df84d6 0x1f8622e8a0887d7) (w 0x1b5c3f3c4d30da5 0x1174659480984d6 0x135436587df106f 0x1b5c26886d51012)))))))) (q (q (q (q (q (q (q (w 0x1e5a3e3c7c704d6 0x22bc659831515ce 0x14240fd8049039e 0x1b2c3e3869703fe) (w 0xaec26884d50daa 0x202413586d70572 0xc942a1426b8fbe 0xade15b86da864b)) (q (w 0x32923e3c45d1219 0x1a5c3efc7f50976 0x105436d8815062e 0x9ac33d86b10f8e) (w 0x154426886d68db7 0x1b5a36dc6db0daa 0x1b6c369855109a6 0x1f1e26a815a8db7))) (q (q (w 0x134432e825b0da9 0x1f9c135867b09ae 0x1f9e36b84d50d96 0x30444384fd0c4d) (w 0x1fbc3b887531756 0x1ac4134839f0626 0xe543f386db0da2 0x1b4c4b086d484d3)) (q (w 0x19723f7c4df09b6 0x8c3f747778eee 0x170c51487768fdf 0x1d4c03e801f11ea) (w 0x189c08687ef0e0a 0x1f9c36d86d10d62 0x9a613486cb1266 0x1b6c36887ab0f6d)))) (q (q (q (w 0x9a613486cd0fce 0x1f1c36b45c38c0e 0x170e135867b0b86 0x1b3c2e187b30d2d) (w 0x15343e1426984d2 0x1b642f3826713f6 0xee43d5807d07b2 0xae415a86cd17fe)) (q (w 0x1b6215ac26b0cf6 0x1b5c368854d0176 0x9ac33d86d309a6 0x3c406088768773) (w 0xad21ecc07d02b2 0x1b3c26b86d70b32 0x1a5c1dc86d10f66 0x16743e245c38f22))) (q (q (w 0x10444ce859d8882 0x1b2c06a831104d2 0x170e2e183b909c6 0x179e220866511cd) (w 0x1b442e182b70d9d 0xadc61986d4856f 0x281415a42b7836e 0x128423184db0d96)) (q (w 0x19740ab86d104d2 0x9ac33d83b9056e 0xae415d85ae856b 0x65c63242b984d2) (w 0x43415c87cf00fa 0x19ec36886b10c4e 0xee415b865d04d6 0x15a2135c2b50daa))))) (q (q (q (q (w 0xad616d844107c6 0x9ac134854f0f49 0xb041cb859284d3 0x11742b689fe84d7) (w 0x10041608592856f 0x145432d8a310a9e 0x1dbc0b8845d0a1e 0x28c420042b98a0e)) (q (w 0xe4442581470a9e 0x1dbc0b8845d0582 0xaee15b82b90a0e 0xf3424b82410935) (w 0xaec1cb82cb1212 0x1d3451382f70572 0xadc3b7850708ba 0x127c15f877e8573))) (q (q (w 0x82449585b31212 0xae401287f50352 0x141c3b7817108ba 0x153c2c94171856e) (w 0x289c16582d9072e 0x232215bc17108ba 0x133c09d849f062a 0x1d341c885510573)) (q (w 0xadc1608a2712c2 0x24ba15dc54f08ba 0x2aec24f8241016e 0x133c15c813b0796) (w 0xbdc4b0874d0aa2 0xadc2d982c1144e 0x2de15d854f08ba 0x1fd2120c3070595)))) (q (q (q (w 0x1dfa15bc0b7004a 0x12ac16282b98aa2 0x264a15dc0b7056e 0xee622e813d0412) (w 0x26ec1dc8a8b0351 0x4f454d43b988ba 0xee4176849f04b2 0x4f454b425988ba)) (q (w 0x66412c852d12da 0x164c16e83c70ada 0x117416584c10a9e 0x2dc15b84ab02e2) (w 0xafc15c41718576 0x2de05b82b70956 0x5c422e89e10595 0x2de15d82b7016e))) (q (q (w 0x220a0b8c7210505 0x10ac22942598126 0xae63188452856f 0xe3c16542bb871e) (w 0x10d41d286a28773 0xee61dc86a28803 0x17942e081030c49 0x23c409241038232)) (q (w 0x49640f85728233 0x148a21ac9030d05 0x125e1348419082e 0xb3416d88f700dd) (w 0x18f408286c88937 0xb2c17b8a18893f 0x1d3c23a86a88957 0x141e3a886c30d1a)))))) (q (q (q (q (q (w 0xbdc25583910795 0x1fc2608b788957 0x65c3fa832b121e 0x11742558a27004a) (w 0x12ae03e85de804b 0x12bc4618c6d0e3d 0x2fd416d83d107da 0x20c04885f500de)) (q (w 0x2e4407a868d00fa 0x321c4b581b71026 0x148e04889b68a1f 0x29ba296c7391175) (w 0xd041e480450a86 0xb6c33643418692 0x11041f982a68ad3 0x11740118a148ae7))) (q (q (w 0x66a2d7c19912c2 0x2d04361419b8332 0x170e5358b748b67 0x90e12184e30d69) (w 0x27c2303cb630f0d 0x2dc3b0462784a2 0x15c031465b9026 0x15e1b6822d00ca)) (q (w 0x19763ad80b70dd1 0x3ca332c99f0d51 0x19b631b807f195e 0x1b0a33dcb250d51) (w 0x157234bc68d171e 0x9a42c2455d84d2 0x15e613485788b0b 0x155215ec2690579)))) (q (q (q (w 0x9a4000455584d2 0x1ac613489c08003 0x122a2afc2690abd 0x9a419e448b84d2) (w 0x1236134848c867b 0x13b210ac2690429 0x9a437a44ed84d2 0x151613485448d97)) (q (w 0x161a036c26900d9 0x9a4232458784d2 0x1196481875084d3 0x1b36361810d0c6d) (w 0x22ca367ca450ec1 0xc4c37446d1819e 0xe5406a841315da 0x1b5606080f08da7))) (q (q (w 0x1b4c3b08c2f0cb9 0x14344fe46d7804a 0x1b4c409865d0fb2 0x1b3a36bc6d707c6) (w 0x1b6619986cf82b6 0x1b3a32ec6d30cb9 0x1974367c3330882 0x1b3438f465d8dae)) (q (w 0x1c7c48f87508daf 0xb7c01287450602 0xf2c1c186cf0dd6 0x1b4c388865d079a) (w 0xc0416c875a8603 0x1c42180c3cd0d9e 0x1b5c38f86d308ca 0xc0618083d10cba))))) (q (q (q (q (w 0x12431b850f00fd 0x291403f44658bbe 0x56c4b78a088cbb 0xd62367c6d90666) (w 0x110436780950092 0xc04199815b0db2 0x1d6c0ff86e88603 0x138c37546cf8602)) (q (w 0xc06367807f0602 0x295a085c10b11e9 0x40447f43c5878a 0x1d840bf87a08203) (w 0x11f400d885c8d9f 0x55c40987590732 0x267444186cf0626 0x1ce444346d38e22))) (q (q (w 0x30431b8b450ba6 0x8ec26b83b300fe 0xecc03f839301a2 0x195c1a246d9872a) (w 0xe4c189801b0db2 0x185450085d08db3 0x185603f8c330d4e 0x189434a80fd0c09)) (q (w 0xb5c3b886150b82 0xe7c199815b12c2 0xe4c2598657157a 0x186c024807f0826) (w 0x138430940fd8626 0x12cc49887c08967 0x12ce03f823b0f1a 0x15342e580bb0bad)))) (q (q (q (w 0x16ac3a1461383a6 0x56c30987c109c2 0x51463b807f0666 0x12407e84b30856) (w 0x56c1cf861b006a 0x3f618984110666 0x3f4259c1a50d85 0x51439c8bba8c27)) (q (w 0x1dc421587a71216 0x186a30ac0f90476 0x25ec3bd46db8626 0x1b6c02488130efe) (w 0xc4c20980fd014e 0x11416340a7857e 0x1dc43fd846d0c36 0xccc0ad80a70bc2))) (q (q (w 0x184c30a80fd0ea6 0xc4c20884130726 0x3f616b87ec814f 0xb1e053801b12e5) (w 0xb5e13988410d51 0x29c36c89e31145 0x167c3e688288bc3 0x24c09484f117ca)) (q (w 0x2b2427784b50d46 0x178416585b108be 0x1c2c189801b0042 0x1b6406888a3058e) (w 0x30416b4129814e 0x844b0846d082a 0xb2c1d7851303f6 0x6c09483450652))))))) (q (q (q (q (w 0x34445182c70626 0x29c36c833302b6 0x18d45a285d0858f 0x1fc163839f09ba) (w 0x8ec09489610fee 0x30401080d10036 0xd12053c313014e 0x1243df895709f6)) (q (w 0x30cc353412982ae 0xc4c05384630252 0xc4c0948c32858f 0xa44099863485af) (w 0x1fc16b874b0d82 0xc4c05384630252 0x13742e84133858e 0x4a403f839f0266))) (q (q (w 0x4a618980a708c6 0x110411283a30bb5 0x2674094413385b6 0x306a094c0a70266) (w 0xedc3ca82258092 0x154451642c78626 0x29f406184fc85af 0x73455c8957081a)) (q (w 0x304403f8179051e 0x45460788cf1636 0xd1432b838f0e8e 0x1bc27b839f0ce2) (w 0x8941898129058e 0x127426342258252 0xa1c4f389e90276 0x173400e83b9050a)))) (q (q (q (w 0x104427b861b02b2 0x267406a89410a9a 0x29c1898129044a 0x172c5a2862e8253) (w 0x17645a2863c844b 0xb1e4c785b6851f 0xb1c5a2898f0bf9 0xd2c03f8225051e)) (q (w 0x221c1d980d90ce2 0xe6406080d10036 0x4a43ac84610266 0x4a60538313073e) (w 0x4a43fb8c2f0f41 0x1b4a099c01b0042 0x1cf4409888507b2 0xff426b863709c2))) (q (q (w 0x6c09480a70626 0x18a099c13300fe 0x36407d836d045a 0x5409980f915e6) (w 0x1fc42d940158036 0x185c45f85d28267 0x135c112c6c30d52 0x114024807f03ae)) (w 0x1d78252 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216056316706822),(2,123707272880182),(3,88859811129698100147765288),(6,995415378846400626),(10,986402130129813659),(18,1058472920454709362),(21,6494033124652429222030),(22,114363102503057),(23,61964384996721368115658894),(29,1085491219280551951),(37,1085484072456011919),(39,12214255649),(40,9150643533480057020530),(41,1116996623853338792),(42,123707273224246),(43,68009715026031669142495374),(48,8670956103025092583478),(53,1049437680969285774),(54,4206118886174890352646),(55,1753174),(60,1121499123901980838),(61,65289816399338940839149704),(63,1425454),(67,117659959230487),(81,131956831862838),(83,120410416275570),(84,247715573772009497),(86,14564114486),(89,7896026202244900970510),(90,55616786528941771532173456),(91,1058472921126355058),(93,126456119107681),(99,562999986166915101),(107,66498963705999737239085204),(108,10470162465),(109,131953609793590),(112,8670960626971792859293),(117,990895282651824271),(125,10470228001),(126,127007553347785),(128,3579082731498452017181),(129,10201727009),(133,436892596644790289),(135,85772108693537),(136,1277980),(137,72543149586752627638919200),(138,123155772473377),(139,10469777441),(140,4564086918519543738016916707672209),(141,127005874454574),(142,1053937979980242959),(143,8117274542246364086417),(145,8302025736698287300756),(146,67707889381459041935024160),(147,8302025743848468324497),(148,132505849684151),(151,1121523315976298665),(152,19109802622433807865576990167013924910),(153,1080992563898621982),(154,121504424427580),(156,14905419600110310195234),(159,1117016964818444402),(161,36574175444400187866800160),(162,123159195017249),(163,12081004712),(166,3800421123141765816351),(167,12027736546106405347334),(172,14161666199),(173,102816619053134),(175,1008850301291331613),(180,436897547668422673),(181,127006882013353),(184,562081301574764766021884788850),(188,128658297323616),(189,614090803631881119930512515220),(190,927827290380050463),(191,1058472370632253615),(193,972895730905194647),(194,6863017558368784269427),(195,8486344547104082747565),(200,6899870506965013037088),(202,1116995523670302840),(205,131957167767739),(207,1116976274834137118),(209,517964540790104138),(210,12281847872),(212,1058470170803470504),(215,66497783078335928956305556),(217,1013430326574760093),(218,8892389092256384262289),(220,37782289463144991374442527),(224,596757828733772546724802691217),(227,1058472918306521134),(231,102816284008621),(234,131955221004312),(235,8080606251674512883855),(237,132506923425937),(239,8486466153638326837385),(241,2271877479334687806636249575604240),(247,1085494518957351078),(249,72543592795042589885022240),(250,6457126128996608892950),(251,4280162589091381600311),(255,8855495628299160641650),(257,963800558974787598),(258,16107061278),(260,100617462112370),(261,102816485367922),(262,102816619585650),(264,100067639189619),(265,102266662445171),(266,15053106169082507141192),(267,2312442301262406305528384630046738),(269,56826191963904516446953612),(271,842269347316768798),(272,616564265231618840321659682931),(274,8855274910682847248432),(275,1117016964818419826),(278,1013423727491358865),(280,118209782186017),(285,10469916705),(286,132503365943350),(287,7822351841238105399441),(288,1058462474557808840),(289,1080966726852755535),(291,1085496717980688557),(298,544992183451983894),(299,69823804902845401920643094),(300,7932937721842253373555),(301,1058472919918108847),(308,2535548817784198423395765091368994),(309,74962071826273027373998194),(310,8670983144970466771151),(312,121510330515570),(315,4243043903368260304922),(316,1040432126954569774),(317,8338910223695779127410),(318,16108044352),(319,10469507105),(321,6936818041063652671602),(329,127005875372207),(331,74961665939350005014446112),(338,4612231017210728374301),(339,74962256293718162583183475),(342,4612194960922563051549),(346,1040455223410811022),(347,8302021240248908120221),(348,8302025743848803926161),(349,557139516679146728325171642513),(350,1769969634775760968),(353,128652525051920),(356,1117021365885206711),(357,14228750536),(359,436896997912944662),(360,131955221282874),(361,1017933376915914866),(363,16174415905),(369,62871485144761566481203340),(373,9150517408498885935224),(374,131957033328807),(378,8892371075658583056529),(379,1058472920589369458),(380,16106512414),(381,1035919732711039073),(384,1080982120619196528),(385,123616834470152191827386402),(388,1116992767172804638),(391,37783396492999086157029405),(396,1053962173599563979),(397,131951864963100),(398,13892812833),(399,37783396492986990186684471),(402,8670983143871089336518),(403,72544293924472767756083348),(407,968388831131959329),(410,3579082731498452025370),(413,396364601266192399),(414,33853944816845430664527916),(416,72543482222699180482707654),(417,131953878057007),(423,131956428505167),(424,131956429406304),(428,8006855315719552426126),(435,69823841746828046554751146),(436,932355637073027214),(441,72845344589573134576918664),(443,132505379938449),(446,15099879454),(448,1067473522573025395),(452,8892389116448727556210),(453,8043483040905179914295),(454,120960977551517),(456,118211795902578),(457,120410819158130),(458,120410953375858),(460,986405979695562867),(461,119860996235379),(462,1117015867252506713),(463,132505849684113),(467,972895730905170071),(469,67706708650214640843178016),(470,544988887064903712),(472,1058472918307430542),(474,73752592536779443454320793),(480,977399330801049742),(481,131957167571085),(482,995415378645115086),(493,1117015867252736089),(498,16711794735),(501,1121523315909517519),(503,1121523315238363340),(506,4612231017210325721117),(508,103916332548273),(509,9150593986187843231944),(511,37783396492986988374745143),(512,8265136760400725508246),(514,7969808679346279465096),(526,8892371076209278574706),(530,537328847096122236276697055372),(532,70730093502282785231323251),(537,1117015867520909405),(538,67706561076262051166732320),(539,136354475212833),(540,8265123229802110042144),(541,85770228736031),(544,127008090284239),(555,131957100052504),(556,32039412254177977467813894),(557,896269657999597593),(558,129208120270962),(559,15705358563),(560,15436898419),(561,15705333875),(562,41210936219630554011341523649359781920),(563,277330306866150144393750085666),(564,292759816382890001),(565,1008927276434358305),(566,12483526717),(567,131956832157786),(568,990903529190432916),(570,4612230989720387510304),(571,113813212414094),(573,79173159346191),(576,74961887327307085369761824),(577,8265123208910852063248),(578,1040455772025577647),(580,8634058069495463477280),(581,299613227610234533879222730786),(582,14942425704640249831496),(583,13282160193960348811304),(584,1085494518890553551),(587,2515308503280075556285756197109812),(588,680075981473701917),(589,8523328116583991533599),(591,8321769497),(593,9150666051479267631279),(595,4612095881731566354463),(596,16107815036),(597,1040449725315268631),(599,119311441690777),(600,1080993118353334442),(601,16107626560),(606,1085494518957400239),(607,1085494518957662409),(609,765697708895248445),(610,1058458625931321514),(612,8855504637145870639246),(613,131957302050988),(614,130307833176253),(615,131957301805228),(626,14905473672996545216558),(628,563012082002788401),(629,4169401058205087760416),(630,1751930493898842135),(631,1058466322915647630),(634,132506923425967),(635,1085485721589465289),(638,66801084579530779870355482),(640,69822255308818908762226718),(643,9150666026737302634528),(645,134705409581170),(646,123709286916303),(647,5030631855493097532009655514169375),(648,134155586650226),(649,134154512908402),(650,124258908258418),(653,67128468243458542767206983551720685602),(654,1067421839284658268),(656,10884029392041627942946),(657,4243161012903638130719),(658,136905641074802),(659,1040455772025569327),(660,1116992772810154000),(661,13824811038),(662,129206845038737),(663,123709487775768),(664,123157785034785),(671,1121524412870746278),(672,131957033476281),(673,123709622509772),(674,2535588436399407120580972234022984),(682,213857293451270),(683,544999333096251417),(684,14315123789751604543522),(685,4462667441652123926058495919726737),(686,222653386473478),(687,15089702383366206349318),(688,114363102445583),(690,9150666051479267770566),(691,8892317028064202793105),(692,74962256293718162717466831),(693,123709622419609),(694,15772434607),(695,113811198918822),(696,16106774592),(697,72544072590571531473723507),(698,292764214429425678),(699,32040223946947669793529928),(700,1747451636638908488),(701,1013430326775996573),(702,1053921485226065969),(703,98967590600828),(704,1121530463204868153),(705,596734554919356978718689050764),(706,1824012830304206920),(707,15052993577442018517068),(709,986399382491603098),(710,62871780089971773629202519),(711,132502896590993),(712,129757607059571),(713,9150643533480191475826),(714,544971293066526745),(715,8597218666330316988586),(716,8892389116448727556303),(717,102266997989527),(718,1040453024387555530),(719,72543814313632103021019278),(720,129207382007965),(722,121510599155912),(723,72845455256526777952116878),(724,481935743771099215),(725,562985691509030944),(726,100617193595030),(727,1080993118688862322),(729,131951865233441),(730,4612203968122623287322),(733,123709756727503),(737,594273485251811979174529466399),(739,4612194960923368480800),(742,121510733349021),(746,436897547668422671),(751,1040449725315334286),(755,8523377664983972364403),(757,1013393482733314071),(763,37783138157505163148353567),(767,69823399137573463825432678),(771,581898014790398278840720031775),(773,62871780463769990797197343),(775,8486475169637500330190),(776,126458870415393),(780,7600878292668978028559),(781,986402131404865678),(782,616567892599378012461369319538),(783,8523382168583801094294),(787,4243043903368260214809),(792,123709286916241),(796,963800558974787610),(799,963836847220981792),(804,833234654902837280),(807,1013431426891784399),(811,132505379938511),(812,9150620991290315456632),(813,1080987620258201714),(814,1035941726299537454),(815,1117005965138223182),(816,1058460275534569614),(817,136355147006072),(818,594267438519785069531676008473),(819,1058472920455176334),(820,124807925784691),(821,563016481593163864),(822,8855220860888100896794),(823,132506923163803),(824,1085491219147604110),(825,842273747646120104),(826,8080583716078418067488),(829,72542411883648703992881174),(831,4243016880121228697647),(835,6899906535768945041562),(839,117651435413527),(843,72542264296177071177326618),(845,9150593984536695742522),(853,85766269313055),(856,14942272545964605792262),(858,1058448728715903022),(862,65894058065260926329946143),(866,131956630732914),(869,14351832620417824284678),(870,131948912320545),(871,131956832125135),(872,842273747042017394),(874,85214298890262),(875,131956428636193),(877,120410416038030),(882,8523238036351483216022),(883,4612203985716957077530),(884,16108044494),(886,557139516310153269815631093905),(889,8043744286519219970071),(891,15705161852),(892,16107814942),(893,851243555451494426),(896,1035907085977788447),(897,131957099724879),(901,123709890977992),(905,53199193171117051912388639),(908,1013431426757615773),(916,123709890822301),(917,4239479217460481894408915371786376),(919,103916399558813),(920,1085496714558021798),(922,98967926169768),(924,116562259992721),(925,15705358542),(927,7453272829182474403985),(931,986403781008228509),(934,1062978720179241074),(937,986406529451376754),(938,1017928977057505394),(940,129207784661199),(941,16108011726),(942,72844680538322124993282214),(943,113813011112078),(944,16108011694),(945,1017933926604423282),(946,120409074057391),(947,409860003831472150),(948,1067469673812541582),(949,1058459725644292241),(950,544999333566095415),(951,1058473471284658290),(953,132503232192687),(954,563013731203121181),(956,1080943081916342302),(958,544971292731129894),(960,55310754594347282367463447),(961,8523382166934332252302),(962,990912328974811250),(963,1058466322848104590),(964,8523409193480435769459),(965,98967926202513),(966,11677876254),(967,1121520564580032626),(969,128656686366774),(970,1035945575932575886),(971,1058448728514674830),(972,508942495779250208),(973,3357699267022003896351),(974,29319808824925078294028319),(975,128101225758808),(976,16108044518),(977,409860003831472142),(980,1013423728900579470),(982,8855419042361449373723),(983,118211527385238),(984,563013731605815325),(986,247715573772001294),(988,1085481322938507406),(989,562985691509096480),(990,4612122903329330626591),(991,1044962122311065775),(994,1040449725382910154),(996,644050484533125145),(997,74962034734607802572284018),(998,129206173704365),(1000,9150593984536427307062),(1001,1117015865104793657),(1002,13825351744),(1003,16107814976),(1004,1080966727188471920),(1005,120960977592474),(1006,100063678767134),(1007,581901641383259092447845163067),(1008,71032915266509249380204658),(1009,12617998514),(1010,1062978718233223343),(1012,14832607381),(1013,941318849084186656),(1014,13960339654),(1017,16108044318),(1019,1040432130981970062),(1020,1040443126635159694),(1021,7896143326083057901743),(1022,15436726302),(1023,15705161758),(1024,102265050898493),(1025,8523377665534265466995),(1026,13824950319),(1027,13825851456),(1029,85767141728284),(1030,9003029041347177382002),(1031,113812004274351),(1032,544971293066715168),(1033,16108044462),(1035,1058470169864003759),(1036,129206576603278),(1037,128657893621807),(1038,128657894260832),(1039,123159933321309),(1040,8338914727845095194738),(1041,131957301846188),(1042,1080987070167130256),(1043,563016481593032760),(1045,517946946456313882),(1046,792727553399988360),(1047,136351858475181),(1048,563016481593065532),(1049,563013732679901276),(1050,113812741693455),(1051,1058472919918043250),(1052,102816753819802),(1053,136347294523422),(1054,1117021357562339383),(1055,1022380894805778519),(1057,563016481592983602),(1058,4464575984431777832985),(1059,6494042121949904592922),(1061,8338910223695510675570),(1062,13825916982),(1064,1116976274834137143),(1068,936862535235526801),(1071,8670879535235095822396),(1072,113259361976353),(1073,544971292731113504),(1074,1058448728581857422),(1075,517946396499173414),(1078,252231819058208793),(1079,544965794837291033),(1080,103915594293390),(1081,96218677321870),(1082,96768432914478),(1085,15705161775),(1086,136351656902713),(1087,972895730905194646),(1088,1013428127551529110),(1089,837770147146154099),(1090,1040449725315760270),(1091,13960339611),(1092,1085463728604979342),(1096,968388282987135177),(1098,131953543487632),(1102,1058449279075868826),(1105,14765744338),(1106,129207784521915),(1107,8486475169637500305608),(1108,136355146301543),(1110,136355146301553),(1111,129758144356527),(1112,8043483012865754128398),(1113,842273747041992818),(1114,1013423729169260689),(1115,119311374598343),(1117,129206576603281),(1118,842273197621723251),(1121,1058460275534569670),(1122,6715398548333900587023),(1124,71032952232058840738758770),(1126,123159932780577),(1127,15705358400),(1129,73752592532275843088703636),(1130,1040428282691272873),(1131,414381198463688735),(1133,3948040130970779901981),(1135,134702725243050),(1136,14462751814677760114728),(1138,131956831895610),(1139,1040449725517127830),(1141,113259898847265),(1142,7674777857857472315418),(1143,563013732344275035),(1144,544757696257672149703024877713),(1145,436899193714614294),(1146,355801964828868625),(1149,391843406298734618),(1152,1085494518957400233),(1153,563003285842886688),(1154,1080966174814240798),(1155,981897980947316763),(1157,15033630753),(1159,129207784571087),(1160,127008761258150),(1161,1080930438875078768),(1162,4169256924873861890073),(1163,846779546565165170),(1164,436899197137412125),(1165,414381199000559647),(1166,563003285641371677),(1168,8265132240304329556001),(1169,111606604980306),(1171,1121511768487010418),(1172,1121523315976364201),(1173,1121520564311597170),(1174,101709188136992),(1175,1017928976990388338),(1176,265729972281516046),(1178,680093575471693855),(1179,136351656124446),(1180,1116994974383554617),(1181,129758144364751),(1182,481935743771074586),(1183,563003285842821152),(1184,120410617757883),(1185,986406529921523826),(1186,103366643867762),(1187,53801811172329814988398618),(1188,8523229028602338467990),(1189,15839617250),(1192,1085494515534741673),(1194,124802355322962),(1195,11812593830),(1196,544983389170819097),(1197,927827290380312637),(1199,1013431425615945758),(1200,1058472919582457970),(1201,4612231017210325770269),(1202,698105774689484831),(1204,6973707030560253460595),(1205,1117024661197946937),(1208,124802355322930),(1211,1058472919582482546),(1214,972895730301067417),(1215,6863017558368448749683),(1216,842273197286178931),(1217,113812742430862),(1218,103366643802269),(1219,129205234262173),(1220,1080993118353457324),(1221,15435423774),(1222,534854176828936409132123234440),(1223,563003285104230429),(1226,986406527706718322),(1227,8523413677836462268531),(1228,1085496717980852429),(1229,563016478237302816),(1230,986405980031377523),(1232,65288746528717261354746001),(1233,128655074705455),(1234,83015275634714),(1236,131951059410974),(1238,1116992773347090489),(1239,1044962122311327951),(1241,6863013051470286495859),(1242,37783396492990288990052411),(1243,517963990832963606),(1244,571992983282041853086264336499),(1245,1058473471284396146),(1247,1040432130980929551),(1252,113261911916591),(1254,122105197422654854925770786),(1256,102816485294234),(1261,4611978784841914384401),(1262,4612231017209721741367),(1263,113813011087535),(1267,103915862720668),(1268,103915862761628),(1270,968391028141899890),(1271,1035927981598662798),(1273,131957100593242),(1274,131957100298294),(1276,4612194960923368357905),(1277,1040432681274695830),(1281,131957301944492),(1282,1040455773166624934),(1284,8523413693780991590574),(1285,1085496716839960746),(1286,436884901741330463),(1288,1044962121573064870),(1289,797172872132165662),(1291,128107668250740),(1293,819738699360370702),(1296,8486511180284925698087),(1297,8043325414920772313138),(1298,126458401571015),(1300,355810211233259542),(1301,8486430115491096485970),(1302,15033565217),(1303,927843788289327131),(1305,7600346814585157967894),(1307,96768768688283),(1308,846779546095444138),(1309,129208119345182),(1310,522480784801194034),(1312,123709890822174),(1316,16174022720),(1317,981897974974750798),(1322,101716571013289),(1324,842269349196808334),(1327,129208053096635),(1329,103916131229862),(1330,8855495597511828373670),(1336,594281949061138196001941061658),(1337,972895731106365592),(1338,981886983817388059),(1340,1085466478122491934),(1341,3357663238224448061471),(1343,1085496717980590253),(1344,1425487),(1347,119853277749278),(1348,1085496716705767622),(1354,132505044115611),(1356,16174022686),(1358,247715023881977881),(1359,109412682432649),(1360,129206643695786),(1361,562982392370028573),(1362,544988885588344857),(1367,981886981669912590),(1368,129204428857489),(1370,1035927981665935533),(1372,11812593819),(1374,13960339627),(1376,517963990765748250),(1377,8486322025807343845518),(1379,15704399936),(1380,1058472370632253582),(1384,968375087236792473),(1385,136354878570616),(1388,124806650757288),(1393,111613048217770),(1398,129207314825403),(1399,8855495622802609111210),(1401,15033663521),(1403,103366643761295),(1407,129207784317098),(1409,1040432681274720431),(1411,15435964446),(1412,15100411934),(1414,127001244287006),(1415,8375664084311025746090),(1418,8154447287659701821638),(1419,126457663143994),(1420,927840490828922958),(1421,15705358383),(1423,74960263297668294092652576),(1424,16108011584),(1426,517946396499173398),(1427,119856431841313),(1429,963870386016215063),(1431,1008905284121591904),(1435,391843957598109727),(1437,15436054641),(1438,16108011644),(1439,1035911484024561697),(1440,1080949679992610849),(1441,131956832206944),(1443,3579078210304491118609),(1444,644064778452729887),(1448,113811198918825),(1449,129207784661167),(1452,6715173337014974275610),(1453,927837185045168150),(1457,644062579161038879),(1458,131956026753114),(1459,15436726319),(1460,131953878229050),(1461,1058442131310518414),(1462,842269349196734606),(1463,65892065542198983366279192),(1465,4464621008333423632416),(1467,3579060206901097914393),(1468,16107814959),(1470,129758144454826),(1473,8855419025868774957083),(1474,128656686399546),(1475,9150404751430273728542),(1476,8043172264493277700128),(1480,292764765259038735),(1481,103366643785882),(1482,4612231007314721300512),(1486,584374197137547170308611612812),(1488,66196547657538609962229900),(1489,55315034689386229911437448),(1490,4464548950739385712671),(1492,7674566196924947480712),(1494,8264961052936457420826),(1495,463918595878543382),(1496,9150512902143969075257),(1499,9150404799262721056832),(1500,4243192539750297198647),(1502,1053962166686457949),(1503,123159127375905),(1508,10201341985),(1509,15435563055),(1510,15436210240),(1511,9150512885652569923662),(1512,8043613682685285965914),(1513,65288783368158364753363089),(1516,927827291655610446),(1517,37783396411907901363773471),(1518,131951059927073),(1519,129206509420719),(1520,128657894522976),(1522,8855495615104014434446),(1524,981886981669904411),(1525,1058472920455176367),(1531,119310837670039),(1532,806213056735731741),(1533,544988887400505376),(1537,74962256293718160435437736),(1538,4464630033127280664598),(1539,15705358460),(1541,126458871267424),(1542,15436726396),(1543,128658297012282),(1544,128658296766492),(1545,128657893703713),(1547,8486484127351483146333),(1550,119853277724705),(1551,9150404751430206750752),(1553,9150666047630171045977),(1556,119857237147681),(1557,136355549855864),(1558,69822218379288215059660832),(1559,131957167612079),(1560,8523382168583667310797),(1561,1425515),(1562,15704121408),(1563,100615582834774),(1565,15705161792),(1569,128657491869786),(1571,15436726336),(1572,126458468614234),(1576,131957100331066),(1577,15436882126),(1579,1085494516071653521),(1583,127005875372078),(1584,8523219982912391184416),(1585,78617229123606),(1590,114905475383328),(1591,517963990765715478),(1593,7859263322892843270280),(1597,1117019163706794048),(1602,584374197137547163711541747852),(1603,16108011567),(1604,55009482491735398500532255),(1605,4243142982560129671199),(1606,6715132791975823499290),(1607,517946396431958042),(1609,8670811983985437507616),(1610,1117005969499996217),(1613,508960090381090833),(1619,1080925485367771150),(1621,1053928081825472543),(1625,129207784562863),(1626,391858252256043039),(1627,1058448728514699406),(1628,292764215704543257),(1629,842273747780182166),(1630,4612231017211466883163),(1631,1008927275360616481),(1632,16107815086),(1633,648586519216644111),(1634,8264934056631018258465),(1635,1080977162414243854),(1636,569518309140589345071086034976),(1637,123157852938333),(1638,1085495068377850032),(1640,16711385121),(1641,1425521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2562507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a147c9b303f1 0x186a00ac01503ae 0x5406883130092 0xafc16a834083af) (w 0xe62163c3130e8e 0x5406880a70626 0x3a410e82128683 0x15cc2a0812d048a)) (q (w 0x14340ac8463135e 0x11400983a30b42 0x11042ce87c5058e 0x75c3b08341110a) (w 0x29c189801501a2 0x4a43d040138252 0x29c4ce859d14be 0x4c06a83130822))) (q (q (w 0x5664686948027 0x124189888513dd 0x124189861b0026 0x11b4158815e814f) (w 0x4b659580f08253 0xd141a58af30251 0x734068811101aa 0x4a618980491572)) (q (w 0x3643f98c730259 0x1434228800f0816 0x1d6409488b50e16 0x21cc0e58a9508fa) (w 0x1e541a2875f13be 0x8406083130092 0x29c009809901a2 0x29e07887f2801f)))) (q (q (q (w 0x4a63f9809113e9 0x186a053c06f014e 0x3e1898049001e 0x1a343418c9b0b79) (w 0x75e0a286da82bf 0x43e07c807b021d 0xbbc08782b703ad 0xcfc1708a250582)) (q (w 0x4c04c80f9008a 0x3640eb81b30db6 0x3f2087c6db008a 0x104407ec70b0c9e) (w 0x1b6c08781450626 0x43c2dd81d6821f 0xbbc03d80b2821f 0x112422687ed1316))) (q (q (w 0x3c03f80130132 0x1c2c215810f006a 0x1f6c07e84270c9e 0x1c2c32788910db6) (w 0x2c6a03dc3130fb6 0x10442ce84610eb2 0x3c03f83130ea6 0x1b6c5b189a28167)) (q (w 0x4c059806f021e 0x18d207ec00f00fe 0x1fc07e81b389ba 0x2fec34840fd801e) (w 0x1e3403786070a9a 0xe64208841501fa 0x4c007810f0166 0x181c0af41d78626))))) (q (q (q (q (w 0x3f43c6806f03ae 0x2cc1cc8411082a 0x1b6c022810f00f6 0x57e1898013001e) (w 0x1e340af86070d05 0x2cc037839901fa 0x4c189810f00f6 0x13f43c6407b801e)) (q (w 0x504411839f022a 0xe541368271041e 0x2b2423087690f0a 0xc4c3ac84b509de) (w 0x84060800f0026 0x1ec06a801b01a2 0x2ce007807f1636 0xc4c1cf86710229))) (q (q (w 0x3f603d801b01a2 0x1fc07e84d70b65 0x3f603d80d1001e 0x9b431e898f0c5d) (w 0x11543b485090706 0x80431a8759096a 0x84007807f09ba 0x188407e83450696)) (q (w 0x17f400d83130026 0x1ec06a862301a2 0x2592087c00f0f1a 0x2214037810f01fa) (w 0x2cc03d801b0626 0xdb446280f28167 0x1a0c4c78692822b 0x43c0598601022a)))) (q (q (q (w 0x6c1a2834b01fa 0x3c03d80c101a2 0x103a007c3130026 0x1fdc2304013872a) (w 0x1ee0cb8cb30092 0x2ce35784e302b5 0xa7c2bf854f0f95 0x1b444a281990542)) (q (w 0x15fc0d3894481fb 0x1b4407e825f04c6 0x43411d85fb0e4a 0xaba07ec6c9020a) (w 0x2cc03f410f8512 0x1b2408789448167 0x2ca087c6af0496 0x1b5445940b384de))) (q (q (w 0x834122807d0326 0x18f4137810f0166 0x2cc07e863c8167 0x3f626a87508167) (w 0x43e0ab80471111 0x71208ac03501e5 0x16820afc153032e 0x89426781a7885e)) (q (w 0x75e09d8317096a 0xe43758a110c71 0x1a340eb87ad01e6 0x4f40cb82131606) (w 0x174c0b981cd0c6e 0x5dc4dd81e917ba 0x260201cc15302be 0xe43cb87d90036)))))) (q (q (q (q (q (w 0x54c0af81771376 0x1cfc0fc4039832e 0x1ba09ec1970f9a 0x19ec47d807d0bbe) (w 0x20ac354415f8f5a 0x13b407841778f5a 0x1cb412785590ca2 0xa3414587ad0ca2)) (q (w 0x158a0ebc6a902ee 0x1a41d080710aaa 0x41c04f809d0006 0x21b42ab82370432) (w 0x1172001c3e10106 0x28b2034c4551772 0x11744974071887e 0x13c03484b8813b))) (q (q (w 0xb6c3fb8c1d00de 0x2f7c0cb800f062a 0x135c03f821f0c46 0x1a603881db0d9a) (w 0x24460e8c6f12c1 0x1bc0cb800f062a 0x13c5ef82cd05b6 0x1fc034810d034a)) (q (w 0x1c40ed86cd09ae 0x2ac2034c071008a 0x1354366809f83da 0x2efc271807f00e2) (w 0x1b22034c43f00d2 0x18a038c63d021a 0x10c08b80f90052 0x6a2083c43f145a)))) (q (q (q (w 0xa402e421395b2 0x45c5e480090086 0x3e421f8a2d03d6 0x28b41bb8106822f) (w 0x2446024107887e 0x86604c80bc83d7 0x1aca10ec19716f9 0x89614880cd066a)) (q (w 0x292c60684df182d 0x106c07e8a4a84bf 0xc6c304426d96ca 0x9c64a489fa84df) (w 0xb1e3598c950565 0x14d2170c20110dd 0x1aca177c2b308ce 0x23cc00143138566))) (q (q (w 0x1adc06686948637 0xd060f28a2c867f 0xb2a1ccc831086d 0x7b4083439f80ea) (w 0x20c420f8110820f 0xe8e0218cc08743 0xdcc02e806706c6 0xebe00484af0066)) (q (w 0xece03f804716d5 0xd662ef83590881 0x1cd21dbc2d90595 0xee60e481cb02e6) (w 0xbf21ecc38d15e5 0x1c7c24982d906ee 0x242c00584d51816 0x1fa17ecbbf145a))))) (q (q (q (q (w 0x135427186cd020e 0x10b45df8a2d05fa 0x242c2e6842f095e 0x41e57983d9001e) (w 0xfe2038c0710e49 0xa408f80e900e6 0x1741748b1505fb 0x12bc165800b00be)) (q (w 0xa400f830d1742 0x28b4579890b01f2 0x41e579810701a2 0x11fc0498ab50851) (w 0xba43d783f90546 0x1cc1bf80e905e6 0x48c19180190c62 0x114c4518411071e))) (q (q (w 0x344009846307da 0x10ac2d080f90aa2 0x228a00cc107001e 0xa407288f10752) (w 0x10ac06880190206 0x102a00cc10701f2 0x20c418b84150576 0x3fc31e863b0266)) (q (w 0x8ec07c854f0222 0x3ec1f6855101b2 0x6413f88010247 0xf442204019820e) (w 0x18c0ba8010820f 0xa441ff401180be 0x20ac08286228267 0x1644060894b04fa)))) (q (q (q (w 0x35c19380e50512 0x13c53983910752 0xaee07d801901f2 0x12dc13e81050fe5) (w 0xe441d483270b22 0x8401180fb01f2 0xc8e3fb8cc0861b 0xc36010830d114e)) (q (w 0x8a415183f90055 0x3e418680e901ca 0xaec1d180fb0052 0x3ec29784310052) (w 0x150c318837506f2 0x12d4374402b86e2 0x1bb408f83270042 0xde407c843100ea))) (q (q (w 0xae01583710c62 0x188a114c43b0c79 0x5f2151c60301fe 0xa8a0bec6f909aa) (w 0x11b4197804f0716 0x64015823b04fe 0xa8e26a8bdc8057 0xac15dc8610aa2)) (q (w 0x2c3408485d08057 0xcbe162839a861b 0xb2c2008075023d 0x24c5168af3065e) (w 0x1fdc54043719216 0x941b8801b0042 0x2efc00c84db1826 0x242c04982e905be))))))) (q (q (q (q (q (q (w 0x136c60943718056 0xde626d8bbe86eb 0x11f4441437f8056 0xdfc60980251296) (w 0xdc41e584af0656 0xb7c015890b0126 0xffc012437185d2 0x2fdc21b84db1826)) (q (w 0xb7c5df890b07e6 0x27721bfc07105d2 0xe2e1e580250706 0xe2c1e381330139) (w 0x13c00c88cd0a62 0x15341bd413380e2 0x284662432b8656 0x2a8408f82fd003a))) (q (q (w 0x16442a6837b0652 0xa448580f91296 0xf1c04e8a2d15e6 0xdfc09984370656) (w 0xdc402780710522 0xb7c2988019119a 0xdea195c02b05d2 0xf2c012854d065e)) (q (w 0xb7c09984370656 0x1c4148837f05d2 0x644668371009e 0x2efc1ba802b0a62) (w 0xfcc2a941338056 0xf9c51683771216 0x35a16fc02b1216 0x13c1c883a50df6)))) (q (q (q (w 0x1fdc2c180cd06ee 0xf341e4862f0e3e 0x1fc03481970086 0x136c27186111826) (w 0x242c07c84d509be 0x2efc00c88cd0a62 0x2bcc01482df0266 0xf22099c02b145a)) (q (w 0x138c08d42df8722 0xcbe26986108657 0x2efc09983770ae1 0x521b8c02b145a) (w 0x246c1c183cb0126 0x5631285311216 0xa2400a841b00e1 0x1ae446680f901ae))) (q (q (w 0x2bcc3128019067e 0x24f40348c12802b 0x1ae44668015082a 0x563128019067e) (w 0x311a1bdc0691875 0x1d41f38bbf002a 0x229a00acaf31216 0xf9c00a839106f6)) (q (w 0x4cc35c83710582 0x1b3200ac02b1216 0xae220861109a6 0x184401584d30e3d) (w 0xd8c1b784af0882 0xae00a890b145a 0x2f7408484d30b9d 0x40c1b583ed0882))))) (q (q (q (q (w 0x4ce015801506da 0x134403f88af0c69 0xc9c5ee813309ae 0x143403a83650e52) (w 0x3641af836b01f2 0xac00a836d0206 0x40c1f684411642 0x54015836d06d6)) (q (w 0xae0c18880802b 0xfb4099c4530e52 0x3e40818a2d01b2 0xb06355827e8307) (w 0x114c0158a410e52 0x1f4a193c01501f2 0x1fa1afc24b15a2 0x22ec6094365808e))) (q (q (w 0x184400a818309b2 0xb41654327864e 0x540c183f107ce 0x150c0994327864e) (w 0xc9c48580fb005a 0x4ce00a80f90306 0x6c193c8f101c9 0x314a008c0330022)) (q (w 0xa4435c40338266 0xdae28c8cbd0a8e 0xcc5df84df0c21 0x6c03140338266) (w 0xa406b811f07f2 0x17c00d82fc8267 0x13fa1b8c02900ce 0x154c0f683d10f3e)))) (q (q (q (w 0xdfe21b80710a32 0x200c3c482c11481 0x6407c8453001a 0xb060198441002a) (w 0x1c21c5c58f00fd 0xbb444143998732 0x24c4be82670442 0xe642a6882b009e)) (q (w 0x110400684150a62 0x33416080330032 0x1c42988291119a 0x1ffa110c2c10032) (w 0x1104110862f00d2 0x1ae2034c2c10066 0xb04034822186f6 0x4ca034c0330882))) (q (q (w 0x1d405c80d70446 0x3e404983cb0736 0x28b457980150032 0x1bea099c0690582) (w 0xbb607280d70182 0xe6c1e580a106e1 0x2bcc00a80f900ea 0x6403482c1145a)) (q (w 0x3e4099804f05da 0x2bcc01485310032 0x4ce03482c1145a 0x1fa16fc8d305bd) (w 0xdc626e82ed83da 0xb7c16583310992 0x51c11582230172 0x2400581ab1826)))))) (q (q (q (q (q (w 0x8402f806312c2 0x39423580d70036 0xcc00c801501f2 0xb045168af30052) (w 0x2a0206bc13300d2 0x3e405080670f16 0xcc2208bbf002a 0x35c0398a2d0052)) (q (w 0x2f2050c2c115e6 0x19e004806702e6 0x51c1fc81b11909 0xf3416c82cb00ce) (w 0xcc00a80f90142 0x1cc0348a2d0052 0xb0457980d700ea 0xb2c0d68b9c80cf))) (q (q (w 0x18c004800b028e 0x19c490801b00be 0x1a406b807300ea 0xb045798a2d0052) (w 0x1092033c01501f2 0x3e449080ed0036 0x2a02034ca2d15e6 0xb2c1968a2d06fe)) (q (w 0x16942ce8bbf07ce 0x341f683f307e2 0x5403485a50b3a 0xa400c83f10066) (w 0x19c1f68a2d15e6 0x1054418807080d3 0x28417e855a8143 0x2865168af301f2)))) (q (q (q (w 0x258406bc4dd1825 0x10c00d807f0142 0xcc00a801f003a 0x10dc1f383f10596) (w 0x19c1f68a2d07e6 0x132a076c0690512 0x11ac609833106e2 0x2bcc014800d004a)) (q (w 0x12ec1b54133945a 0xa42358330835b 0x282111ca2d15e6 0x4cc0d6822301ba) (w 0x2bc05881ab00e2 0x3b42ff805f00c6 0x10dc01480690512 0x28b429888cd0596))) (q (q (w 0xf9c1f883f315e6 0x6407c806707da 0x660198473002a 0xf8c1f487190021) (w 0x3ec08182c10a86 0x3e400a80191216 0x250c00f8ba88023 0x4c3a985cd0016)) (q (w 0x2bcc48580f901a6 0x3a2009c011145a 0x33c2968029001a 0x2a0200ac01101f2) (w 0x665168af30e7e 0x6400f8cb71501 0xa8414f8bbf028e 0x28b400980150a5a))))) (q (q (q (q (w 0x4457980cf0332 0xc540ed8aee802b 0x32fc071800d0542 0x3e40cc801500ea) (w 0x4406780131216 0x565168af30052 0x9c0a28bbf06ea 0x445168029019e)) (q (w 0xa7c071401995e6 0x138c5df402780e6 0x5cc39580750e72 0x51c004882d00be) (w 0x6340c9801d00fe 0x33c5168029004e 0x3e4008890b15e6 0x1ce403a872a8067))) (q (q (w 0x17c02e831902e6 0xb54165405d8012 0x3403a823f00c7 0xa8407480e3005e) (w 0x6400f805d028e 0xa400a80270066 0x4407c8013019e 0x4e5168af31216)) (q (w 0x4415080cf1725 0x16b41d7401595e6 0x2bcc51680f90126 0x7c41b940199216) (w 0x14b41218bbe805f 0xbc36b84d11826 0xf9c25780190422 0x24067801301f2)))) (q (q (q (w 0x28b44858015028e 0x4a00ccaf30022 0x4457980cf1302 0x4c04989a08027) (w 0x242c5168015028e 0x33c013801901f2 0x3e4008890b15e6 0x6626886d68027)) (q (w 0x6644168c1303e2 0x9c0a380090026 0x242c00880f9019e 0xa400a8a2d15e6) (w 0xc9a004caf3145a 0x4e01483e30e32 0x114c07283a90c61 0x10c401583c4802b))) (q (q (w 0x5600a87290856 0x3423084b91869 0xb6400f801d11d6 0x112c39482e30056) (w 0x4c00a857b0792 0x4407c80cf0052 0x2404d80fb0206 0x183c19588ea804f)) (q (w 0x29cc013845306da 0x33c0148013002a 0x3e404d80fb0206 0x18c2009c0090022) (w 0x9e08f845300ea 0x17c006801d1301 0x112c394800b0056 0x15ec1e58093004e)))))))) (q (q (q (q (q (q (q (w 0x3e40678029002a 0x5600483ed0022 0x66c4c0851d0b21 0x14644198cab0332) (w 0x153c2a886c70d86 0x189411886c90022 0x4c29780150476 0x1b0a013c4150012)) (q (w 0x9c2a8812702fa 0x4c29783ed002a 0xa8c43040278012 0x9c15d8008805f) (w 0x13441e186c08067 0x112c03a847101ca 0x2f7401981830a1a 0x9c06c8551019e))) (q (q (w 0x4407c80130a5e 0x2d4466940138012 0xa8414f8017028e 0x2f7403a80e701ca) (w 0x114c1b6850d0206 0x257a00bc0f90e52 0x364088812701fe 0xac00b823b01f6)) (q (w 0x5e00480130022 0x150c07d81190205 0x5c1f683e30892 0x36200bc00901f2) (w 0x5c067888706da 0x1762008c0090022 0x127c084852f002a 0x4200bc2290c7a)))) (q (q (q (w 0x22008c0090aa2 0x24da00bc013002e 0xba013c5290212 0xae00485510022) (w 0x5429781050df1 0x154400880130056 0xe8461440118012 0x3fc14e863b0246)) (q (w 0x153c008823b0222 0x260048013002e 0x461e683c1079d 0x111a009cb4906b1) (w 0x8542c383bd05ca 0x79c03f40158846 0xae52c807e802f 0x1c5a017cbb70d71))) (q (q (w 0x1eec31e40338f76 0x117422d825680bb 0x19e0c8807e80bf 0x8d2034cc9300fd) (w 0xa84141409b90fa 0x175407a40a182e2 0x2c60ff807e815f 0x37603f86bd100d)) (q (w 0x38e1288b9101e9 0x1eea072c6490ded 0xaac09840e784a2 0x1f40cb81f481d3) (w 0x19f40b485bc81db 0x48e19d80f48233 0x24434d80af0d31 0x49e18185aa815f))))) (q (q (q (q (w 0x4c661183d71159 0x1c5a099c9971805 0x13a4158414588ea 0x1a4c20d829102d3) (w 0x5ce0a4823882e3 0x18da0bec79b13e5 0x60e312893709d6 0x1a2a0c6c8a90e81)) (q (w 0x79c0c3419189b2 0x1b043ce86a6830f 0x1aba0d6c70f0d16 0x79e38b86930f36) (w 0xfd441580550c01 0xee44fd41f18522 0x1d44268874a83eb 0x846268871c83ff))) (q (q (w 0x137c34442238e3e 0x2d609580b48453 0x2e1208cc7d10231 0x30ec331879308ea) (w 0x18941488b868457 0x244030867c8463 0x1e290800680c3 0x7d60ab827103e9)) (q (w 0x1174012859b044d 0x1074242891105ba 0x1072113c45d02ae 0x1c5c34e8291125a) (w 0x1a442da87568473 0x1f4616423f8d8e 0x42c03e88828487 0x27c12bc1570b7e)))) (q (q (q (w 0xcd204fc69f0d4e 0x27a141c7230866 0x136c271807f0ece 0x1f408a81f4853f) (w 0x1fc04f80cd053e 0xcd204fc4db09c6 0xbba14fcbe1177a 0x14dc14c829b07be)) (q (w 0x1abc28c841b0a92 0x190c34a86ad1272 0xa8e27384730d3e 0xacc4338163000d) (w 0x94c415828d0516 0x195439b86930402 0x33427183350836 0x1c942da8682800f))) (q (q (w 0xcd2003c0cd000e 0x1ae436482ab8836 0xa8c0668283000e 0x3da003c473013e) (w 0x13c04884070672 0x14c41c380cd18ae 0x1c004806f05ae 0x1d9a003c4e300fe)) (q (w 0x8fa04fc2910486 0x1544003423f819a 0x2e1404f86f6800f 0x90e03f811b044e) (w 0x2be34f80af00dd 0x10c08f80290b05 0x9403e810b0b7e 0xc2f180af001a)))))) (q (q (q (q (q (w 0xcd408080c114ea 0x19dc49c86af0836 0x1a7c32186ad0d4e 0x1c121807f09b6) (w 0x1a4a006c33309c6 0x17ea021c6830556 0x9403740a98152 0x3c408fc07d0122)) (q (w 0xa7a151c0cd0507 0x10c15184db0666 0x1c121800d019a 0x362a8833309c6) (w 0x4fc1fd80990171 0x12540a3805100e6 0x117453f826b1192 0x2407c890b1826))) (q (q (w 0xb5c62b85510476 0x136c1998007001a 0x17b2003c4e300fe 0x27ea006c7150b2a) (w 0x10e0ab8bd101da 0x10c2f6825d0f75 0x1a740ab87310e2e 0x51434040438e2a)) (q (w 0x3b638a869d0086 0x1a0209fc5511199 0x3b20a2c2911022 0x1c35b8c43027e) (w 0x1e19984e300fe 0x1bc2076c10700dd 0x1a64377867d08ea 0x9645e741078d66)))) (q (q (q (w 0x96649a81f48487 0x47601a87b90239 0x23b2135c3d71759 0x1a0c3d180350fd6) (w 0xe1c066826b0a46 0x27c415867c853f 0x241c37880dd0522 0xeaa06ec6b30d32)) (q (w 0xaae220849107a2 0x154434f869b1205 0x37435782ab0577 0x27c03f42c1800e) (w 0x1b1c3ab82dd8372 0xdbc66180f285bf 0x1fc0dc860b05c7 0xb9616d80cd17d6))) (q (q (w 0x1ae45a381db0b81 0xb9624882e504f2 0x23b40fa82e300fd 0x2e544db803500fa) (w 0xe1c06683d70f46 0xbbe2a8872485c7 0x1bc1718a4905ba 0xb743a542e385ca)) (q (w 0x13e438942e58d82 0xb9461981570f7e 0xb0416f82e308c6 0x230a16fc00701ba) (w 0xb8e1f384af0cae 0xb8c2f242fd8bf6 0x2b417082fd0b6a 0x2d62171c44105b6))))) (q (q (q (q (w 0x3224066829f03e2 0x19ac36441f180de 0x26bc0a484870efa 0x2b42318201140a) (w 0x7c422082e307a2 0xb7c16080cd047e 0x1ba06ec00701ba 0x154437041f18f36)) (q (w 0xb0616e86f0853f 0x1c34c81070d66 0x212c4bb821285bf 0x1104109c45d062a) (w 0x1174480899905ee 0x1244c187f685c7 0xc662a8869e8607 0xaae16f82ab0d5d))) (q (q (w 0xaac15dc2bb0d5d 0xc9e16d860a8557 0x195c1c889a511cd 0x37416f80cd064e) (w 0x4dc47043278556 0x10641ad8497057a 0x14e422183ad082e 0x1d5c1ce87250a6e)) (q (w 0x27c2ec85510e6e 0x43c20e811b0496 0x1bc2738473036e 0x4dc61982e4826f) (w 0xb7c17182ab064e 0xa8c349413781ba 0xaf63cd86908557 0xaf423a87d10869)))) (q (q (q (w 0xaf664480cd16b2 0x107c06384a50a95 0xa4434580550c02 0x3224063c1e70f36) (w 0xaec09b806f057a 0x37416f8327106e 0x32240dc82aa83cf 0x31c61986c08557)) (q (w 0x1bc15d82ab057a 0x3740f3807f064e 0x118c25e40c7826e 0x12c46140438086) (w 0x341ac84af07ce 0x2062025c44105b6 0x25a40c2807301d6 0x374334890e81bb))) (q (q (w 0xa94306800d0fda 0x92c3838831082a 0x1a741488715055e 0x1bc38a87070fd6) (w 0x154434e82910096 0x3426e870e801b 0x3638b804300fe 0x8e2021c2db0605)) (q (w 0x1c3c61986df001a 0x1c36f800d05c6 0x1a72006c0c70d6e 0x3434082530066) (w 0x3606386b70e2a 0x2072019c551177d 0x4342a8810f03b6 0x34003803305ae))))))) (q (q (q (q (q (q (w 0x1bc37386b88097 0xcfc36485510012 0x31e006813f0096 0xb8c06ec4dd0d81) (w 0x43c03f80c70096 0x1c006803305ae 0x10dc18f80708097 0x1544004806f0a62)) (q (w 0x34025804f027e 0x7b42d381c0818f 0x76c40e80eb808e 0x43411d836f01f2) (w 0xcc06385510096 0x31e00682d7000e 0x3da075c36f01d5 0x1ae41eb849b0ac2))) (q (q (w 0x14c421b80cd018e 0x12c02780910aa2 0xb5c09f803306de 0x1c006800900de) (w 0x1fc04f80fc800f 0x13543a7400d94f6 0x19f42da86f08097 0x31e00382d0813f)) (q (w 0x1c063800d0581 0x1a342da8750801b 0x1c00682d1019a 0xb44066809f09aa) (w 0x1c5b28007001a 0xf44220869a801b 0x31e12d807e813f 0x3f635484d718a2)))) (q (q (q (w 0x43e14988950309 0x11c23184ad0fed 0x3f209bc8b50266 0xec207ec00d000e) (w 0x96c3a4413f808e 0x1d3c26b84d100fe 0x4cc03d8462830b 0x79e066866d00f7)) (q (w 0x2b0211cc04704b1 0xf420c808b08b2 0x308c3d18443136e 0x30cc5a4866700de) (w 0x79c11c807f1026 0x334199871f0ca2 0xf5c220806e8117 0x966275823987a2))) (q (q (w 0xa4e15981e10b96 0x55c149824b021d 0x1fc0998463027e 0x1c0c2808b09ae) (w 0xa3a045c0fd001a 0x1243fb81c90316 0x27cc03f813f02ae 0x1c045871109ae)) (q (w 0x22ec409408b801a 0x43e0f3836d026e 0x1ee26b807b00fd 0x3404580fd021e) (w 0x27e438b410f800e 0x135c03f81370b92 0x3f4045810f0e22 0x57a045c00d000e))))) (q (q (q (q (w 0x1a34354896b1692 0x3f6045800d000e 0x27c49c84eb0d3d 0x22c07e823f013f) (w 0x110431f410f801a 0x1f4c29480ad06ba 0x3b4275413784a6 0x16f42e5814301db)) (q (w 0x57e0f082b2827f 0x2f4a09bc137027e 0x1f439c860100ea 0xe1c4db88ed1232) (w 0x2b41ac806f0fa2 0x92c12989ad0fa6 0x1f45924075819a 0x4fe22085df015a))) (q (q (w 0x9ac29184eb0d05 0x11c03a813f00de 0x27c066810f026e 0x3407e84d700fe) (w 0x94c07640758116 0x1c4438386810286 0x3400380750e2a 0x17ac11a40758116)) (q (w 0x43e11f86ac81db 0x4de22082db0649 0xb3403783871969 0xdb40238347056a) (w 0x2dcc03f815f0b7e 0x3f408786771272 0x3f6006808b00ea 0x43e08782530009)))) (q (q (q (w 0x2b41f6820101d9 0x23ec00240ed8882 0x33408780ed00de 0x1d4045800d01fa) (w 0x3b60af8710800b 0x11c15a86f31649 0x2dcc03f80ed0b92 0x1c54388868104a6)) (q (w 0x22c03a80050d3a 0x2992002c007001a 0x1fc0ab89b90072 0x1c0c0fb804f16f2) (w 0x1c445ee874f1226 0x1bc00386eb0d52 0x1a62006c0050012 0x197c281403989aa))) (q (q (w 0x135403f813308aa 0x1bc003838709ae 0x2d9400680050012 0x197c0fb4075800e) (w 0x24037803909aa 0x3403a804f16ca 0x304a006c005000e 0x135c268807f04b6)) (q (w 0x322a01cc10d0e3e 0xe403ac04f0fa6 0x43403780070a62 0xe600680050012) (w 0x1162fa804500ad 0x1ec045c0f917ba 0x340828007063a 0x2d0203dc0050072)))))) (q (q (q (q (q (w 0x11607c8bdd008a 0x3b602b804719a5 0x2c9207ec5bf0bc6 0x23b2013c04f004e) (w 0x1fc013836d008e 0x202c07e80cd09ae 0x1ec0278091008a 0x1bc07c8007070e)) (q (w 0x2408280ff0212 0xe40068333000a 0x2c9c07685ec804f 0xe401387111852) (w 0x1407c8105001a 0x4541ac4005800e 0xb842f281eb00de 0x1adc35c81a50cf2))) (q (q (w 0x363ea8695067e 0x1344360813703e1 0x1f5400681a50cf2 0x12ca006c6950d6e) (w 0x1b22013c005000e 0x1bc013804f063e 0x1b1c361800d0012 0x1c00286b70d2a)) (q (w 0x1fc36284a2800b 0x1ba2013c4e3001b 0x1bac013868d0546 0x1400387110d52) (w 0xe60fa807e804f 0x1fc03dc45d0945 0x3626b800c81db 0x1ba207ec4d5004d)))) (q (q (q (w 0x3f4483867d0506 0x1c0028027001a 0x3f62b48440804f 0x1d42087cb490569) (w 0x334a09fc6a905ba 0x26944fd415f80f6 0x1c7409884eb0496 0x334c02184d100de)) (q (w 0x4fc0af8c51019a 0x4c60138005000e 0x1409880b718a1 0xb740ff413f800e) (w 0x1c09880b7027e 0x57c3884131800a 0x1c098800513e6 0x1c04f86a88263))) (q (q (w 0x1405b8131004e 0x1c151868c813f 0x27e04f80050262 0x1422e8cb3004d) (w 0x1a0c3e884ea827f 0x27c09f8cd282bf 0x27c0038c50813f 0x1d9c03e8464827f)) (q (w 0x61434b806e830b 0x4c401380070e3e 0x26b20c2c13f019a 0x13ac10840138026) (w 0x4e22083d10026 0x8420d2c25313e9 0x1bc0d2815f0286 0x1c0c288ad0026))))) (q (q (q (q (w 0x4fc04f8131004e 0x1bc3cd89f48027 0x27c09f8013021e 0x4e0988027000e) (w 0x3f404fc14300dd 0x1c4405b845d0e0e 0x4c34089f30e2a 0x1400380270262)) (q (w 0x9e00384b30027 0x1a5435b80050545 0x2b1c00980270cf2 0x4e00380130d86) (w 0x43405b834f177d 0x25c531821a804f 0x7d43c580210052 0xa60ab81c90fee))) (q (q (w 0x1400380270dd1 0xe7c0bd40278026 0xbdc22e89bb1222 0xb61b1802c81fb) (w 0x2dc03d8cd30e3d 0x4c0868005000e 0xa6023802880f7 0x43e38f84d11825)) (q (w 0x1ec009810d000e 0x42608482c28263 0x22c08480290cb5 0x3e4003807b0262) (w 0x414002823b0012 0x2cda03dc0270026 0x1fc3b580fd0292 0x28b438f87d309ae)))) (q (q (q (w 0x3e400380b71216 0x9c08680050476 0x24037807b009e 0x434087407b8026) (w 0x15c023865a8117 0x8ec07c8bdd0bea 0x11c02b4109820a 0x134432d830d0be6)) (q (w 0x9c03d808b0212 0x8ec07c8007020a 0x1f5a013c0050026 0x84a02bc027000e) (w 0x3e401680fd02aa 0x28b4485823b0012 0xda42b2402d816e 0x24407b849b006a))) (q (q (w 0x1ae41eb802d009e 0x1405b845d145a 0x9c3638007067e 0x15c009800900de) (w 0x1c01386c3158e 0xc5c20a885e800b 0x1112003c01d0b42 0xdda009c34d0846)) (q (w 0x48401885a71742 0x162c18584ae804f 0x2e039800b0172 0x1fc62b82570d31) (w 0xb634c869f09c6 0x55c4ab84f30439 0x17144ed86f08063 0xc403f805789c6))))))))) (q (q (q (q (q (q (q (q (w 0x315c018c02d000a 0x2c640058ba280e7 0x23c003806f004e 0x17a42ae82f50242) (w 0x1eec55289cd0496 0x191c371807f1336 0x324517807d0522 0x6f407980f50182)) (q (w 0x1bbc37086f10b56 0xc4039807f09c6 0x1112003c005005a 0x2e29b83df04d2) (w 0x1524247848d0b45 0xacc0ee800b0eda 0x1abc28c853707be 0x1ab432186a108e6))) (q (q (w 0x1a641a989390cee 0x1c27385bf0d3e 0x324046855c8017 0x1d5c07487bc804f) (w 0x146a016c7330d22 0x8d4044808d0aba 0x80412981d903ba 0x1a4c32a87370bb2)) (q (w 0x17342d0403188e6 0x180408c83cd05b2 0x16f447a893100fa 0x2c0038005015a) (w 0x307c016803117b6 0xc625080070016 0x94c2da80ef1649 0xb4018861908f6)))) (q (q (q (w 0x1284003800b183e 0x2c9401384e4805b 0x19f464a86f10b6a 0x1284239802d0c8e) (w 0x9e005800709ce 0x1c94016c4750d05 0x15c01340318e46 0x2e003800b0062)) (q (w 0x14d2013c2150889 0x13427381e302ce 0xa6c14c86430d42 0x2c7c15784e30d5e) (w 0x19dc49c86af0a32 0x2c00386990d5a 0x1ef425080e880af 0x1a443ab87330b56))) (q (q (w 0x9a039c6ef09c6 0x9e01f83370abe 0x5940f181a10a8d 0x14644cd85ab0f76) (w 0x1a1432086930522 0x78c0b18866807f 0x134273828d0516 0x204439b865504a6)) (q (w 0xfc12987bd10c6 0x13402b807309c6 0x41c27380070016 0x1c02b8031000e) (w 0xf5c121806e800f 0x1c2a9400b8dde 0xc6099807e800f 0x19da01fc2271501))))) (q (q (q (q (w 0x141c4803f015e 0x3d2026cb69000e 0xfa02bc6cb011e 0x9c47d403f800e) (w 0x194c348875701ea 0x48a013c2cf0e66 0xfc030802707ae 0x1c002838900de)) (q (w 0x1fa013c553009a 0x89c016403f96a6 0x1c39284e300fe 0xd3c0138723009a) (w 0x10542d04027804e 0xf5c48e84430c12 0xe2403786ef0de2 0x34375402d800a))) (q (q (w 0x1c01386e1005a 0x19f4410809e801b 0x1b8401686eb001a 0x1c22e80270dde) (w 0x259433a4007800a 0x140078006801b 0x17344b884be800f 0x1b2428c8aa30c0a)) (q (w 0x9e34a86790402 0x1b2455185a10c09 0x8043638005004e 0x32013c6950cf2) (w 0x19e4013806f07ae 0x1b1c002880504f2 0x1418b80070d72 0x15e402b88fa801b)))) (q (q (q (w 0xeb40098421066e 0x19e403082cf17f6 0x1b2403788050236 0x1914002800d0712) (w 0x1ae436386950d76 0x1acc2b880070d66 0x1e002800f000e 0x1044010801b0645)) (q (w 0x4e2a88006801b 0x9d2010c04b0ddd 0x1fc26a8ca7137e 0x9e08880c309c6) (w 0x11b40138c610dd5 0xb4400680050856 0xc5c00280070026 0x36c33e400d800a))) (q (q (w 0x154426a85068027 0x340838007001a 0x15c2006c005001e 0x3435980070aa2) (w 0x2a02003c005001e 0x1c5df8a2d18ae 0x1c5df810d069e 0x24298806f00ea)) (q (w 0x140078007021a 0x1c420487de801b 0x2bcc20a842d0b26 0x2bcc29880050b42) (w 0x1682006c00d000e 0x3fc08880278856 0x360068005000e 0x1400780070442)))))) (q (q (q (q (q (w 0x1c006827f004e 0x12646164007800a 0x30dc2f9400d8522 0x92c12e83d713f6) (w 0x121c26d85350a66 0x9e28c84630f7e 0x1464013800b0a65 0x1efc0ab84870dee)) (q (w 0x21ec03f866308c6 0x94c3de86f68017 0x2f845c2800b0f26 0x304a005c0070cc6) (w 0x2c61d402786f2 0x13443a7400b800e 0x3c005402d8e92 0x1c5c2400b800a))) (q (q (w 0x13662b807e8097 0x21ec03f80e50839 0x154c025800b000e 0x1bda005c007004e) (w 0x9c00580070456 0x2e002800f000e 0x3c00580071875 0x135c3a7400b800a)) (q (w 0x2c2a886e8804f 0x16002800f000e 0x22b2005c0470f05 0x7fa025c96b04a6) (w 0xb6628802d08ea 0x1d6a02bc1910d11 0x20c45694061801e 0x1c658b8c0d0522)))) (q (q (q (w 0x1fc0388b5304bd 0x142308b671816 0x16ac0e6884680e3 0x3343d180350522) (w 0x3c35687570e2a 0x143a084e100fe 0x139c2a2844480e7 0x106c29b83df07ba)) (q (w 0x146435080bb1272 0x1d4007869c80eb 0x1cc25080050d5e 0x60413b407580e2) (w 0x1ee46b82ff0972 0x7742ec80471585 0xf7c2c2813902c2 0x106420b848b0a72))) (q (q (w 0xa3443181cd00f6 0x1a4c129882b0516 0x1954270807f0176 0x1c5c3a18be90e6e) (w 0x1c4039800508c2 0x26d40a2407b80ea 0x1cc002807b0176 0x1c4007807500e2)) (q (w 0xd7c0fd84a680e7 0x5fc391825d0bde 0x1384383807f00e2 0x1a7c39280050e36) (w 0x1a7c39287bb00e6 0x1c6038800f00e6 0x1461589b508dd 0x144728b3d00c2))))) (q (q (q (q (w 0x140388b4300e2 0x1ce0028c0700e3 0x1d600280710319 0x1ee05d847500ad) (w 0x1c4607807300ea 0x140388179000a 0x30bc3ad40718aa2 0x1c4039c7a10ec2)) (q (w 0x1d63648071800a 0x31ec27b82030cf1 0xc4430280350b16 0x30419f80c30f0e) (w 0x233c6238b210d2a 0xcf2044c071000a 0x1114221832105ce 0x100c14a838511de))) (q (q (w 0x2ec33c820104e6 0x136428c86950836 0x19e2045c6bf09a6 0x12e40c080bb191e) (w 0x22404586b70622 0x1b1c03a869508c2 0x1403888cf188e 0x1c40028b211492)) (q (w 0x1d60a5877c80e3 0xbba044c5510e35 0x2ebc377408b8176 0x2a74001408f8122) (w 0xe35686430bc6 0x27e14887810ecd 0x2be12a82170469 0x13b403680750ab1)))) (q (q (q (w 0x1b606580af011a 0x1d62a880bb0d3d 0xabc4cd829b00d9 0x19dc32186a10d3a) (w 0x1ab447286a500ea 0x902036cb17001e 0xd4008834505aa 0x1f44f6865701e6)) (q (w 0x18e418c800301e2 0x1d449c806d0cee 0x1ab44728b17181e 0xe00280710d5e) (w 0x1b612982291929 0x1f400889ed00c5 0x2fa455780f1006a 0xc1c1b0834480c7))) (q (q (w 0x1d445578063006a 0x3034603874309a6 0x18c5ac806e80c7 0x22c3498be90152) (w 0x1d5c3a184d30ea2 0x3032031c00500e2 0x18e0028063001e 0x312403882910bed)) (q (w 0x1d603180050006 0x302a036c06d0f75 0x1d600280750aa2 0x3322045c6610595) (w 0x21fc16540a989c2 0x195c04540af895e 0x1fa045c9ed05aa 0xc03180a909ea))))))) (q (q (q (q (q (q (w 0x5e203ac075000a 0x1403a818d00f6 0x1fa03ac00300c6 0x154403a407b82fe) (w 0x28e23a80a280eb 0x30ac05180cd013d 0xc002807508de 0x3c569407580c6)) (q (w 0x1b405d8c0a813f 0xc0318075013e 0x154403a800f000a 0xe002807500c2) (w 0x20c008808b0bc9 0x7c45e6876700fa 0x1a5462380bb0cf2 0x143638a490d6e))) (q (q (w 0xc59080710006 0x1400188cf000a 0xc0078c468023 0x2162001c011000a) (w 0xdbc023806503be 0x2d0c605807f03da 0x1544367401189c2 0x44516406398a6)) (q (w 0x3e400286111216 0x18c001810d0012 0x460018009000a 0x154403282fb0d71) (w 0x1fc02381ed1112 0x311c27082d706de 0x4436386bf1642 0xe002800301f2)))) (q (q (q (w 0x6bc53a40058a9a 0x3403f40118182 0x24ac18b81a8801b 0x25fa023c45d1252) (w 0xe3c1db406384ca 0x111a032c3cb079a 0x192036c0f5106a 0x2f7c03f4071895e)) (q (w 0x22e659807e80eb 0x1fc37486c50ad9 0x28e26f867c813f 0xb5425783a7015d) (w 0xca43c240a98596 0x1fa057cc31060a 0x20dc03f40b98ada 0x3260a8807e8187))) (q (q (w 0x1fa066c19700fd 0x71403f40db8316 0x3a60e4807e81cb 0x1fa077c1cb00fd) (w 0x55c03f40f78326 0x41e0e1807e81fb 0x1fa024c04900fd 0x7a403f410982a6)) (q (w 0x4660f2807e821f 0x1fa090c18900fd 0x6dc4094123901e 0x4ce3fd807e8263) (w 0x1fa09cc87100fd 0x1f9403f413f90e6 0x5163b5807e8287 0x28220a4c8bd00fd))))) (q (q (q (q (w 0x235403f414b836e 0x54e51c807e82a3 0x1fa0abca7900fd 0x295403f415f946e) (w 0x58e3cb807e82c3 0x1fa0b2c95700fd 0x1fdc03f4167952a 0x5fe3df807e82f7)) (q (w 0x1fa0c0c1cf00fd 0x128c03f4185961e 0x62e5a8807e8313 0x1fa0c8c1b716b5) (w 0x277c03f419396da 0x686617807e832f 0x1fa0d2c99500fd 0x159c03f41a98cde))) (q (q (w 0x70e4c2807e835f 0x1fa097c12f00fd 0x205c03f41c58b2e 0x72e44e807e8393) (w 0x1fa0e7c7d900fd 0x1d9403f41d992a2 0x77e432807e83bb 0x1fa0f0cb0300fd)) (q (w 0x87c03f41e58eba 0x7a62b7807e83cf 0x1fa0f5c77300fd 0x222403f41ed915e) (w 0x7d61b3807e83e3 0x1fa109c65900fd 0xbac03f4195832a 0x85e20e807e842b)))) (q (q (q (w 0x1fa10dc50100fd 0x1e2c03f406b80d6 0x61e0c3807e843f 0x1e320e0c1c100fd) (w 0x6dc3f04221836e 0x286050807e844f 0x1fa114c1b70cb5 0xee403f422b851e)) (q (w 0x87610e807e846b 0x1fa11fc34100fd 0x4f403f424184e2 0x45e08b807e827b) (w 0x1fa031c06300fd 0x6dc08e42438ff2 0x10e021807e823b 0x1fa075c0eb00fd))) (q (q (w 0xa403f400b8016 0x1fe004806e8053 0x7c20dbc83b03ed 0x138408b836502ba) (w 0x18cc3178231145a 0xc31b86230c7a 0x8bc31984d30ffa 0x27b405441178006)) (q (w 0x45c5838b088153 0x134c31b41178006 0x1eec3a1415d8c66 0x1ef43a841f19642) (w 0x2d0c47281f109a6 0x5a20f8c15d1642 0x2c84148846f0836 0x7c400781d71676)))))) (q (q (q (q (q (w 0x2d0c590875b02ba 0x171c31e41d791ca 0x4340ae41f18c6e 0x153c0eb8b431642) (w 0x17dc23741d7822e 0x81459e829100c2 0x75c4728b211686 0x171c0dc871083ef)) (q (w 0x7dc2a78116840b 0x8c608b854d03ef 0x18ec31783d70305 0x1d616d80748307) (w 0x8c4003818300dd 0x1d61188075045e 0x8c40c1c0070df1 0x4dc0c1407580ea))) (q (q (w 0x18b203ac0750462 0x1bc0c1c00f036e 0x8c400386230df2 0x60c03f407580ea) (w 0x8c400386230df2 0x1f7402e407580ea 0x18940c1c22f0c76 0xf5c41d8536836f)) (q (w 0x1f7431781b700fe 0x188c2a8822f0c76 0x1d40dbc231000e 0x1a545b986a880eb) (w 0x1b0a12ac0750d5a 0x96e03a825789ae 0x1d4129867f0565 0x1d4013825b04aa)))) (q (q (q (w 0x96e1a1807484ab 0x141438884550eb1 0x135c5bc8913147a 0x1fc03a825b0402) (w 0x6dc03a802704aa 0xef41668526804f 0x6de22e80b880eb 0x1014417816d028d)) (q (w 0x9c51d40bd817a 0xd42003c231000e 0x1c11883f30882 0x80435c8cb90bde) (w 0x3c5bc40278d3e 0x1534267821d02db 0x16d43eb4255800e 0x104406084a905a2))) (q (q (w 0xe04411832d1862 0x9541858231043a 0x5b6003854d02da 0x1abc34e841b0345) (w 0x540b4421d8d3e 0xabc1268015824e 0x1c24316864b0de6 0xa44117806f0e22)) (q (w 0x15dc1aa8444824f 0x133c0f642558666 0x8940b4817683db 0x12a43eb86f904da) (w 0x5de1688b6506a2 0x1be2112c1ed02da 0xd443eb825b821a 0x7b60f6822504bf))))) (q (q (q (q (w 0x31b20f9c1f30d3d 0x11043e2802707a2 0x49c38340278462 0x2e24093c79b0e2e) (w 0xc1c482802700de 0x5b40f6814503e6 0x7b60f68145145a 0x7b4112c25f02ed)) (q (w 0x6e431b41ed82da 0x135c36187510e22 0x135c36b41b98686 0x7b40dcc1b904bf) (w 0x5b6003854d02da 0x51418380271209 0x9e003823107de 0x1a540138b8900dd))) (q (q (w 0xf4c12a41ed801e 0x1bc221821d07aa 0x7cc20d814507de 0x1aa434f86af0d3a) (w 0x1c11884a10d42 0x49c0374145801e 0x49c1d98904824f 0x9c0a281ed02da)) (q (w 0x3c0dc4027801e 0x1c2a68027024f 0x2c9423c8580804f 0x141403e81650a2e) (w 0x11543e684c500ca 0x7541f9803f062e 0x80406d86f90c4e 0x9c1688b790fae)))) (q (q (q (w 0x196118800702da 0x135437186470029 0xa44157824d0122 0x16ac08581e2802b) (w 0x54328872d0dd6 0x244157824d049e 0x1bc0ce86f90522 0x1f5c1a884a900ca)) (q (w 0x2de40b6802705a2 0x15340138177004e 0x3c3eb4015800e 0x9c12d8350804f) (w 0x1c2a6800f002a 0x1961b28874804f 0x5b406d8a2d047e 0x15340dc4015802a))) (q (q (w 0x560138007002a 0x153400a80270449 0x56003854f000e 0x1aa426b82310186) (w 0x5412b80c2804f 0x135c3a840db8462 0x30c06d82050217 0x1284586800f004e)) (q (w 0xfa013c231002a 0x36e118801508ba 0x47c06d876716c9 0x1284586802705a2) (w 0x9c5bc8231002a 0x540db8230804f 0x504162898881b7 0x274169820f072e)))))))) (q (q (q (q (q (q (w 0x36a04ec45d001e 0x54004809d16f2 0x1534013822f0462 0xc41d4007800e) (w 0x1fcc65c8456802b 0x9e23186e90ae6 0x1bc3cd800f13e5 0x1ba40eb87f3004e)) (q (w 0x1c13e8c510402 0x6600c8c12804f 0x1fcc04ec54f0005 0x1c01380db8032) (w 0xb6c23b83ee804f 0x5060038c50823f 0x11020a2c0030c6d 0xc312416d87e6))) (q (q (w 0x22b412c821082ef 0x5dc0258145000e 0x1ba408b8007045e 0x1c00c404b800e) (w 0xed2025c04b022f 0x149421683f70726 0x1c13e400b8016 0x67600381fe828b)) (q (w 0x5b4073c0e70be5 0x2fe428941b78dd2 0x2c29283930222 0x16aa005c3650f06) (w 0x1344374800b0afa 0x12c0a281f7033a 0x2e00380270282 0x1344003822f0359)))) (q (q (q (w 0x6b400580e6835b 0x67426881b700de 0x504025814503ee 0x9c2688b0d000e) (w 0x3c374400b83ee 0x12c0b6806f02fa 0x1c374814103ee 0x9c33285f4804f)) (q (w 0x18dc005819d028a 0x2e00382230016 0x17ec31e87c908ed 0x9e0b683ef05b6) (w 0x45c00381310015 0x1c01681448017 0x1c06d800b0a9e 0xb60dd82b28017))) (q (q (w 0x1ffa025c0030305 0x3e45168af301d6 0xc31140e781ae 0x8bc07381770096) (w 0x1544001800b000e 0x1e005854d0016 0x1882005c00302b9 0x2c0018007018e)) (q (w 0x118c01889f48097 0x12e00580070096 0x9643bc824b0435 0x18bc021806f075a) (w 0x188431b863b0c4a 0x1c001800b0096 0x39e0d087a08097 0x1a0c00781710d01))))) (q (q (q (q (w 0x1c33c86770d1a 0x45e07380c701d7 0x16402d83f7017d 0x8ac39c826700ee) (w 0x48455e80970e6a 0x18c01c817b01d2 0x12407e8463140a 0x12c07380eb022e)) (q (w 0x16406189f480b3 0x3c202dc00701ce 0x187405280ab0022 0x4bc482859f0a16) (w 0x8240a3821f00d6 0x48404b826703c2 0x3a4121807d02b2 0x3c021803902f6))) (q (q (w 0x164073805b01fa 0x1ea008c0490096 0xe63d080110012 0x3e4516802915e5) (w 0xa6003804f0012 0x274008c0110072 0x2a01cc0070c42 0x10e008800b8a9e)) (q (w 0x7344d4836501d1 0x188c31e82910562 0xe408d80fd0006 0xe6008854f0086) (w 0x18b40188015107d 0x153c00180ed001e 0xe4027807f0022 0xe2008c043000e)))) (q (q (q (w 0x1882008c01101b6 0x160038011000a 0x2a64001863b0176 0x153400ac0110006) (w 0x1406380318022 0x59427d81328073 0x118c0bf8a051222 0xc407e80110072)) (q (w 0x1743114039800a 0x85c125811b0087 0x1400880390006 0x16008854d0062) (w 0x1400a85510051 0x16008854d0022 0x18b2008c0031316 0x18f44818015801e))) (q (q (w 0x4431d862f0472 0xdf400240298006 0x12014c0290006 0x2a1c2c6403189ae) (w 0xdbc00782390c5a 0x1fc31d8a2d0c5e 0x18dc0088a3b0052 0x18dc2a880030062)) (q (w 0x140d980030062 0x49c00240118006 0x1892002c0110a9e 0x12014c62303e2) (w 0x1be2002c0110a9a 0x4a008c0050006 0x2c82018c005000e 0x4f201cc031038e)))))) (q (q (q (q (q (w 0x9bc62f80d1062e 0x1d6c16e8b65001a 0xe425482d10df2 0x14008803100c6) (w 0xb740238b64801b 0x12a416886f90eb6 0x3401885530072 0x1ba40028b79000a)) (q (w 0x2e005800d800a 0x592014c0030051 0x188c31280fd1426 0x2c00180070c42) (w 0x2e006854f0052 0x36366854f0e3d 0x3400284d5177d 0x442a780110016))) (q (q (w 0x1400187fc8017 0xc0268620801b 0x18a4271800b000e 0x46001800d000a) (w 0x24c120815702c9 0x1c31080fd0016 0x154431783530c7e 0x16e400286290c76)) (q (w 0x34001800b0022 0x67c02186248023 0x4600186250022 0x44002c0050a55) (w 0x13400540118006 0x1884005800d05ae 0x1400880070006 0xe005854d0006)))) (q (q (q (w 0x118401f40058cba 0x2e52f8002800f 0xa006c1490005 0x82c0014011840e) (w 0xc60c780028053 0xa01cc1990005 0x34c001403f81aa 0x11e06780028087)) (q (w 0xa025c2810005 0xa1c001404d850a 0x16e106800280b3 0xa02ec0f70005) (w 0x48c00140638542 0x1de3aa800280d7 0xa03dc7e30005 0x261c001409791be))) (q (q (w 0x2960a18002813b 0xa055c9410005 0x54c00140bb8f1e 0x30e0b18002817f) (w 0xa015c02b0005 0x19cc00140c79072 0x3463438002819f 0xa069caed0005)) (q (w 0x245c00140d595c6 0x39e493800281b7 0xa074c1810005 0x61400140eb8dca) (w 0x3de0c9800281db 0xa08bc1b50005 0x19c001411b8386 0x48e452800280cf))))) (q (q (q (w 0xa093c8b30005 0x72c001412f8392 0x4f635a80028267 0xa0a0c72f0005) (w 0x1a40014143839e 0x5160ad800280d3 0xa0a4c1dd0005 0x1e4001415383be)) (q (w 0x55e0f2800280f3 0xa0acc9810005 0x91c001415b9996 0x58e65d800282bb) (w 0xa0b2c1e70005 0x14fc001417195ee 0x5ee13d800282ef 0xa0bec1f50005))) (q (q (w 0x274400141818426 0x6160ca80028307 0xa0c7c2150005 0x3840014187830e) (w 0x2c6058800281c3 0xa050c0a10005 0x16bc00141938da2 0x6660cd8002832b)) (w 0xa059c0b30005 0x4fc0a340038602 0xae0c1802b027f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216056316706822),(1,131955824672880),(2,126457730220078),(3,1058472370967044142),(4,1761313),(5,15772467419),(6,100065893834798),(7,1794255),(8,12282405043),(9,131955221250102),(10,13892272158),(11,132503030833198),(12,131957100642337),(16,136355549659256),(18,1058472920454709362),(19,75264155635160447598469175),(20,12148170866),(21,93468824289326),(22,292764765259096096),(23,9150593966942228209728),(24,15772000427),(25,132504976212001),(28,1925291),(29,1085491219280551951),(31,1794203),(33,14698127515),(34,72543851144017619659792408),(35,1286299),(36,13892706350),(37,12617924778),(38,12617859226),(39,12214255649),(40,9150643533480057020530),(41,1116996623853338792),(42,123707273224246),(43,128658296979510),(44,11946770586),(45,12282388594),(46,1400878),(47,4766938221730504733202942062174230),(48,16108011739),(49,12684992669),(50,932341891298631726),(51,765647674539360288),(52,1058381650318442528),(53,13892976686),(54,62569216512607793287782422),(55,1753174),(56,8523382168583398432918),(57,1966310),(58,69823804830769668088520726),(59,124258908299378),(60,136901547188390),(61,1540274),(63,704545),(67,117659959230487),(68,132506587021408),(69,129207784562734),(71,614080523592941266038633717791),(75,16443154602),(77,9150404799258694139926),(78,15772123293),(79,131955220693038),(80,8375578500523533156398),(81,113261912318006),(82,129758144315438),(83,8855491115353347719194),(84,7933032308978427805810),(85,14698561738),(86,14564114486),(87,8523382168583600185458),(88,1080993118688264238),(89,12281938034),(90,554652754386361290527830343824),(91,1058472921126355058),(92,15772434478),(93,136904365744242),(94,614083548195174838264646516872),(95,103365905563694),(97,129203757498414),(99,12416622746),(100,100616656707630),(102,15771983918),(103,100617327837352),(104,824252201572737178),(105,15772377298),(106,13624639658),(107,128657893220385),(108,10470162465),(109,103366375325810),(110,15703998511),(112,1058466873409642653),(113,19647073922272608892690454),(114,96768433111086),(115,136903292002418),(116,11946795054),(117,1040432681274671254),(118,1022418831782789166),(119,93469629595694),(123,95117487751214),(125,10470228001),(126,127005875298350),(128,3579082731498452017181),(129,10201727009),(131,94019452526638),(132,127004935774254),(133,16107143215),(135,97318121644078),(136,1277980),(137,72543149586752627638919200),(138,78617229123610),(139,1085496714423672977),(140,97318390079534),(141,12617752622),(142,72846414640361881517416463),(143,1121523315238363278),(144,11611234350),(145,15772434634),(146,67707889381459041935024160),(147,100616723710066),(148,1080992565643894807),(150,7896026202244900970522),(151,129207784407086),(152,16108044335),(153,129205233991726),(154,121504424427580),(155,1058472921126330575),(156,103915459821614),(158,129204562903086),(159,810742502336348206),(160,12684951709),(161,131953677172782),(162,12281856078),(163,12081004712),(164,14698299438),(165,8523413693780991590447),(166,3800421123141765816351),(167,12027736546106405347334),(168,1040428282355720238),(169,129204428587054),(171,8892154900677513232430),(172,100066967896179),(173,15033655389),(174,132506923581613),(175,96768433020974),(176,101716235460654),(177,100617461899414),(178,79717680291870),(179,132505043951662),(180,4612194975767178215456),(181,127006882013353),(182,1121523315238363289),(184,12617859215),(185,91812912316438),(187,136904835522726),(188,128658297323616),(189,1017933376915955826),(190,8523418179786486661166),(191,1044962122311065646),(192,1117019162834567214),(193,12148097178),(194,136349039394862),(195,1085493966248714286),(196,9150666051479267631150),(197,113810863366190),(198,136355147202680),(199,1117006518450847790),(200,927776710764789782),(201,100616723734642),(202,131957167808626),(203,113813011087406),(204,16108052706),(207,1116976274834137118),(209,517964540790104138),(210,986406527706218542),(211,129207314784413),(212,132506922999854),(215,8892317018168329642030),(217,15703859230),(224,596757828733772546724601143342),(226,8597218666330316947502),(236,1085494515199189038),(237,132506923425937),(240,1040432681274720302),(244,113810863341614),(245,132503232192558),(247,1085494518957351078),(257,963800558974787598),(268,65289890294415920855195784),(272,7650795550),(275,71032915266509249379713071),(276,1080987620257710127),(278,1013423727491358865),(282,833264898251276334),(285,10469916705),(286,132503365943350),(299,16106651695),(303,131956428103713),(318,16108044352),(331,74961665939350005014446112),(335,132504976359502),(339,74962256293718162583183475),(342,4612194960922563051549),(347,8302021240248908120221),(348,8302025743848803926161),(355,9150512902143968935968),(356,1117021365885206711),(357,14228750536),(363,16174415905),(374,132503030603822),(378,8892371075658583056529),(379,1058472920589369458),(380,16106512414),(382,596758131334310967687963967512),(388,1116992767172804638),(391,37783396492999086157029405),(393,927784407950295072),(397,2454411749914602164356690313682966),(407,126458870505505),(424,131956429406304),(428,1040449725315358862),(434,113809185431598),(453,132502560841774),(454,120960977551517),(457,120410819158130),(458,120410953375858),(493,1117015867252736089),(498,16711794735),(501,1121523315909517519),(503,1121523315238363340),(537,1117015867520909405),(540,8265123229802110042144),(544,127008090284239),(558,129208120270962),(559,15705358563),(560,15436898419),(561,15705333875),(564,292759816382890001),(571,113813212414094),(576,74961887327307085369761824),(577,8265123208910852063248),(580,8634058069495463477280),(596,16107815036),(597,1040449725315268631),(599,119311441690777),(600,1080993118353334442),(609,765697708895248445),(614,130307833176253),(630,1751930493898842135),(647,5030631855493097532009655514169375),(648,134155586650226),(650,124258908258418),(659,1040455772025569327),(661,13824811038),(673,123709622509772),(684,14315123789751604543522),(693,123709622419609),(697,72544072590571531473723507),(698,292764214429425678),(699,32040223946947669793529928),(709,986399382491603098),(716,8892389116448727556303),(724,481935743771099215),(726,100617193595030),(737,594273485251811979174529466399),(755,8523377664983972364403),(776,126458870415393),(783,8523382168583801094294),(792,123709286916241),(815,1117005965138223182),(817,136355147006072),(820,124807925784691),(839,117651435413527),(856,14942272545964605792262),(875,131956428636193),(884,16108044494),(892,16107814942),(896,1035907085977788447),(925,15705358542),(934,1062978720179241074),(941,16108011726),(945,1017933926604423282),(951,1058473471284658290),(954,563013731203121181),(969,128656686366774),(972,508942495779250208),(976,16108044518),(980,1013423728900579470),(984,563013731605815325),(986,247715573772001294),(1000,9150593984536427307062),(1001,1117015865104793657),(1003,16107814976),(1012,14832607381),(1014,13960339654),(1017,16108044318),(1026,13824950319),(1030,9003029041347177382002),(1032,544971293066715168),(1037,128657893621807),(1039,123159933321309),(1041,131957301846188),(1042,1080987070167130256),(1043,563016481593032760),(1048,563016481593065532),(1053,136347294523422),(1054,1117021357562339383),(1057,563016481592983602),(1058,4464575984431777832985),(1062,13825916982),(1064,1116976274834137143),(1072,113259361976353),(1073,544971292731113504),(1082,96768432914478),(1085,15705161775),(1086,136351656902713),(1090,1040449725315760270),(1091,13960339611),(1098,131953543487632),(1112,8043483012865754128398),(1115,119311374598343),(1127,15705358400),(1133,3948040130970779901981),(1149,391843406298734618),(1157,15033630753),(1161,1080930438875078768),(1162,4169256924873861890073),(1166,563003285641371677),(1169,111606604980306),(1179,136351656124446),(1181,129758144364751),(1183,563003285842821152),(1187,53801811172329814988398618),(1194,124802355322962),(1196,544983389170819097),(1197,927827290380312637),(1201,4612231017210325770269),(1221,15435423774),(1222,534854176828936409132123234440),(1233,128655074705455),(1239,1044962122311327951),(1245,1058473471284396146),(1252,113261911916591),(1254,122105197422654854925770786),(1267,103915862720668),(1268,103915862761628),(1274,131957100298294),(1281,131957301944492),(1285,1085496716839960746),(1286,436884901741330463),(1291,128107668250740),(1293,819738699360370702),(1296,8486511180284925698087),(1297,8043325414920772313138),(1300,355810211233259542),(1301,8486430115491096485970),(1302,15033565217),(1305,7600346814585157967894),(1309,129208119345182),(1316,16174022720),(1317,981897974974750798),(1336,594281949061138196001941061658),(1348,1085496716705767622),(1359,109412682432649),(1360,129206643695786),(1385,136354878570616),(1388,124806650757288),(1401,15033663521),(1407,129207784317098),(1414,127001244287006),(1420,927840490828922958),(1421,15705358383),(1431,1008905284121591904),(1435,391843957598109727),(1439,1035911484024561697),(1458,131956026753114),(1459,15436726319),(1463,65892065542198983366279192),(1467,3579060206901097914393),(1468,16107814959),(1473,8855419025868774957083),(1482,4612231007314721300512),(1490,4464548950739385712671),(1496,9150512902143969075257),(1509,15435563055),(1516,927827291655610446),(1522,8855495615104014434446),(1531,119310837670039),(1539,15705358460),(1544,128658296766492),(1565,15705161792),(1571,15436726336),(1577,15436882126),(1585,78617229123606),(1603,16108011567),(1610,1117005969499996217),(1635,1080977162414243854),(1638,1085495068377850032),(1640,16711385121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2562507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32613280c900f1 0xf5c31d808f0e81 0x23e0378a2b0fa2 0x304446785190f61) (w 0x10c0bc818d180e 0x566005805d02b2 0x23c17880bd0bdd 0xc2427f80df12b2)) (q (w 0x333426682cb087a 0x2ac20883830726 0x69400f806f0132 0x5bc0c08289000a) (w 0x57c05f8875038a 0xa40f5814701ca 0x17400581590292 0x28b2047c061030e))) (q (q (w 0x2ae4858af3035e 0x23a05fc2ed0381 0x182047c0610156 0x49a047c08f0a9a) (w 0xb2401f80cd000e 0x1e04780610a9a 0x1d6a030c25300d1 0x1846234069800a)) (q (w 0x28c344408f95a6 0x1a42a68005011e 0x23c1c58a2c811f 0x19a047c069019a) (w 0x634467825300ba 0x15340478057011e 0x61c05f8a2d00d2 0x23c39d808f00d2)))) (q (q (q (w 0x19e230808a80af 0x154a034c4610171 0x33403481270352 0x1a602b82c900ae) (w 0x1e82045c36501ed 0x1a42a684610172 0x51c1308078811f 0x28e0648121020e)) (q (w 0x51406681930249 0x29c2055c54d0286 0x64c0608289103e 0xe0c02e812701b6) (w 0x1c055845f00ee 0x23c2a681450666 0x251a055c05700d2 0x2cc08880c10512))) (q (q (w 0x33409e80db0326 0x56c2d440b380b6 0x2cbc1c18121024e 0x117c38e80bb00ee) (w 0x1c05587070166 0x1a404781450192 0x11c050407780ae 0x1dc0048af302f6)) (q (w 0x15c03480c9011e 0xe4c2074007800e 0x2bfc0af4057884e 0x5d40b780e480d3) (w 0x1c0028c5280ef 0x23e023823a800b 0x1419980670289 0x1600385510eb6))))) (q (q (q (q (w 0x19e0878119019d 0x1c2a880050f41 0x1e02e8058800b 0x1340d5806b013d) (w 0x9f2050c00d00ba 0x154c4f3805510c6 0x2840a38151039a 0x13400380290162)) (q (w 0x174006802b030a 0x22dc10c40a1800a 0x7a4087816b0206 0x4240a8816100ee) (w 0x2411d8063028e 0xa402680a101f2 0x14003805d001a 0x20ec3ba85fc800f))) (q (q (w 0xeea004c62d0c7a 0x1fa405a808707b6 0x104403780990706 0x14e02981a50826) (w 0x19f434088db0d05 0xc2445888110d16 0xe2c035801f00a6 0x18c3a6823b0222)) (q (w 0x7ac01a81850362 0x60c0158289028e 0x154402e81d9009a 0x1e0028007001a) (w 0x3540f486690691 0x4fa029c12f02e2 0x6c5f2406b8036 0xaa203bc15f0356)))) (q (q (q (w 0x3941b281ab112a 0x1ea40fc40a181de 0x19a408a81530272 0x154c00480a10212) (w 0x11c02982890962 0x1c0608005007e 0xfc003400980ba 0x8403087d68143)) (q (w 0x1a02004c0090026 0x1a343458693061e 0x11c08887f311f6 0x140c782a700de) (w 0x118c02e80070182 0x2437480a10012 0x240d480068013 0x860fd8a228027))) (q (q (w 0x260048167000d 0x18602e815f000d 0x1e4c61d88630cc5 0x4c0048061039a) (w 0x36411680648013 0x1c0238af301f6 0x1f5a009c00900ba 0x3640b2811101fe)) (q (w 0x4c0048007008e 0xb5c176815e8027 0x17400380090026 0x11f43d485528013) (w 0x4fc01480970a22 0x4e045836501de 0x3043f9811510e9 0x17400480b1000e)))))) (q (q (q (q (q (w 0x4a404d4065800a 0x3a405e81fb13ea 0x113c54f806f0132 0x2214077813f08a2) (w 0x6c0c58887032e 0x19444a85530046 0x2c402e80070026 0x2404f80050012)) (q (w 0x4e0048007011e 0x196002845d00d1 0x1a600381670025 0x12c14482b11875) (w 0x73400b81470052 0x4c03281d900c2 0x1c02e8009000a 0x1c004808f00d2))) (q (q (w 0x114c07c8cc6800f 0x2942a988231406 0x5ac03e8bf7003e 0x1340d58ad90b5a) (w 0x3940338895006a 0x30c066817d03d2 0x1c07e818908c6 0x118c061801b000a)) (q (w 0x14003818901fa 0x16c02e817c8013 0x1400381890012 0x78407681ee8013) (w 0x1740728157002e 0x14003800901fa 0x179c2b98094800f 0x1dc0294009814e)))) (q (q (q (w 0x22009c00d00ba 0x1401f801308c6 0x1baa004c00d0182 0xd44080829d02d2) (w 0x1f5c37c8b650952 0x11c2a78111103e 0x1c0068009007e 0x22c1b2813e8013)) (q (w 0x240238cd08027 0x1ba2004c00d000e 0x17401580b10092 0x46a006c009000a) (w 0x6c08f401780c6 0x14f44c6812c803f 0x11f454f880d0a76 0x221c3f98197104a))) (q (q (w 0x7c0f4803f0046 0x1ac09d80170256 0x2c4003854f0026 0x3406080050012) (w 0x64004809f00ba 0x2405880070a9e 0xd245384013800a 0x56c077828908fa)) (q (w 0xfc011801b00f6 0x2ec002854f00ba 0x39c06083830052 0x2c40038013001a) (w 0x1c2a680050012 0x4cc06889e88013 0x5dc0bf400d827a 0x324072800d08c6))))) (q (q (q (q (w 0x98411a80a3024e 0x1400380fd00f2 0x98411a801b0012 0x2407e800700f2) (w 0x9341194005800a 0x2c6c002400783fa 0x3627086888013 0x1522009c2530059)) (q (w 0x13b420d85590536 0x1c3407a80070112 0x14645b38013001e 0x138432687270e86) (w 0x76c2e74007800a 0x5e27080048027 0xd2c01d836f0905 0x6e2a680728033))) (q (q (w 0x1afc00d88630e81 0x7440de8006803f 0x18cc0398005003e 0x138400d87410d7e) (w 0x1e002800d000a 0x3618b80390969 0x6e42881bf046d 0x1200fca290009)) (q (w 0x2014002402396f2 0x10444ad81348053 0x1c415f830b0b16 0x2734159402b8de2) (w 0x1b8420d85490532 0xac36f86b10aa2 0x1bc432386e3000a 0x1a3c07980c10cbe)))) (q (q (q (w 0x1f4041808d0bd2 0xa42718bb101ea 0x8c00380050a9a 0x12014c0050a56) (w 0x6f4163402b87ca 0x1401480410056 0x12014c0050a56 0x12014c02910f6)) (q (w 0x15d42fa402d8216 0x143c10186c302da 0xee00284d70d86 0x47c1ac801b005d) (w 0x1c0148005026e 0x53c1df401b806a 0x162420d844307aa 0x32c2a780010e3e))) (q (q (w 0x2443288005007a 0x3c0788711070e 0x143c08f806f0122 0x11cc00284d70d86) (w 0xec01a802d0666 0xc6a000c0070052 0x1c943ab82510106 0x195417e86c90e2e)) (q (w 0x20c41385f8805b 0x12bc017885101ea 0x15341e8802d1512 0x166409b82db0882) (w 0x80c00380290002 0x1c255801a805b 0xa200dc0350052 0x2e943ab402f801e))))))) (q (q (q (q (q (q (w 0x1b1a01dc6c90e4a 0xf635b86b9172a 0xfe3838ba50e29 0xd400c89230689) (w 0x218c2194019806e 0xf401f83870032 0x153401785510076 0xb40de801b00de)) (q (w 0x660148001000a 0x1b0400dc83d1419 0x3d426e81bd1036 0x15340a5806f0122) (w 0x42a8800508c6 0x600380290032 0x400cc2f90009 0x18ec49b8536805b))) (q (q (w 0x11042a683d11076 0xb40008029000e 0x2e542a6863a8053 0x18ac016863d0c5e) (w 0x4017862d0052 0x2134000c02d0aa2 0xb626b868c8053 0x8f2017c001000a)) (q (w 0x1a0c0078681172a 0x2b4220806f0d26 0x4014802f0aa2 0x55403c4001800e) (w 0xc40a3400784ca 0x92402c80c702aa 0xe0c30f4029848a 0xbe01481fb1086)))) (q (q (q (w 0x152201bc4e30009 0x3d201dc51f0532 0x1304006403f837a 0x9742f4809300e2) (w 0x3637786b30626 0xac408882890139 0x1b741eb891d0083 0x1bc437786b3001a)) (q (w 0x1b7c0628040808f 0x14359803f008e 0x8c01b802b01e2 0xbc377403f8002) (w 0x2f64418402f8de2 0x2c6401881170986 0x2142f482f502c6 0xc603e86f10d66))) (q (q (w 0x3ac0a382630bd1 0x44435881170102 0x1b7c01d80c5139a 0xa401780111496) (w 0x1b8c060803100de 0x1f437886ef0c8e 0x1acc00281d30b8a 0x440de80f28023)) (q (w 0x18c04e4011800a 0xacc088824b01d6 0x3436e83d7123a 0x3637886ef0d66) (w 0x3436f89630081 0x1acc01f807d0022 0xdc378802b0dde 0x1443d80010046))))) (q (q (q (q (w 0x2d9c0118037053e 0x36002852b000a 0xfbc3f6801d1541 0x4600682db023e) (w 0x100c5c181410139 0x1c4420d86ff070e 0x1d442a7871f001e 0x135c00681310022)) (q (w 0x15340008007000a 0x42a68c868003 0xc540914001800a 0x154a008c461000f) (w 0x4c4000800d026e 0x255200ec005190e 0x1c441c381991226 0x1d3c00e86ff001e))) (q (q (w 0x135c000800d0262 0x282c3f6401d800a 0x7416d83150072 0x460068011001a) (w 0x26bc2208519142d 0x118c58d87490e96 0x1374000800d0022 0x15dc0d14011800a)) (q (w 0x76c2eb893f06ae 0x1c5422183d307aa 0x1ccc3ab87230866 0x1426e80010666) (w 0x3c037801d0aa2 0x1b22014c00d0022 0x8402c402b807a 0x12d422a84f1110e)))) (q (q (q (w 0xa418a8039000e 0x4400e806f001e 0x154440d4021801a 0x1d2c007870f172a) (w 0x4401087490dfa 0x1400084dd003a 0x4600c8001801a 0xf44257819f0a6d)) (q (w 0x18ec16d84411512 0x18ac5ca8014803b 0x18f441d862f003a 0x442a685510c76) (w 0x262c00680010c4a 0x40d98001000a 0x138c0194001800a 0x3600280230002))) (q (q (w 0x46000825f0009 0x135c36181050089 0x44000800d000a 0x140ed80d68023) (w 0x44006c00d05ae 0x6400885510002 0x4400680008023 0x42a880108003)) (q (w 0x3604a80248003 0x4002845d00e9 0x1e642e1401180de 0x1acc5bb85e4802b) (w 0x5403740198d72 0x17a4128867c802b 0x1400c8015003e 0x34043806f1476)))))) (q (q (q (q (q (w 0x562a6890b0002 0x4200cc1910009 0x34043801507b6 0x7c08940118002) (w 0x451d80050032 0x1d8c17b82b8802b 0x40c021842b01c2 0x2dc22e80f90476)) (q (w 0x154400a40198002 0x442a7887d0032 0x36000800d010e 0x34008cb670009) (w 0x762718144801b 0x3400fc001000a 0x34a006c00510f6 0x40ca4021872a))) (q (q (w 0x117418b81228047 0x95c00240298002 0xc622e8006805f 0x19e435f88450d8d) (w 0x20c03640338bca 0x18942f286790d72 0xf4416d8333028a 0xde000800d0882)) (q (w 0x9c2ba8b6f0bdd 0x41f780af07d6 0x11041e8811f006a 0xfac19981450872) (w 0xf4400083ef015e 0x245431040278882 0xd450d80270bba 0x514002811f0006)))) (q (q (q (w 0xe000800d0666 0x15434982ad0c01 0x38c2fa40278d1a 0x28ec017802d09ae) (w 0x5140018087000a 0x4c4000800d0666 0x1a2a001c54d000a 0xb626e85f301c6)) (q (w 0xe2a6800300e5 0xdc2a18c6308ed 0x19e4041844105b6 0x17940008333028a) (w 0x2922017c00d0c4a 0x135c36086c300be 0x14017806f09ba 0x19e404180030d8e))) (q (q (w 0x40068333028a 0x145e586250bca 0x1a2c08e87b4805f 0x51411382db0be6) (w 0x1426e80010666 0x21c018802c806b 0x1426b850f006a 0x3419981450006)) (q (w 0x2c32001c001005e 0x4002800309ba 0x17c404180e28007 0xbc00284e10d12) (w 0x3419981450006 0x88400240038002 0xc017c001005b 0x1400c80dc8007))))) (q (q (q (q (w 0x1401980031216 0x34199814500fe 0xc485854f0002 0x6426e85f28063) (w 0xc4082890b000a 0x53459f40198006 0x13c03f80050032 0xc485854f10fa)) (q (w 0x40068333028a 0x400282210062 0x3600080208007 0x1400a8a291929) (w 0x66014800a802b 0x860028023190d 0x1afa00ac0910029 0x15340104029802e))) (q (q (w 0x12540b989ba8063 0x14428a814703f6 0x9403e8527078e 0x422e815d000a) (w 0x2445148296804b 0x64002802500de 0x144e480310042 0x1e000845d000e)) (q (w 0x11a400940118022 0x24ea009c00509c2 0x1f405483610982 0xa400080030026) (w 0x4600880070042 0x4403780170901 0xbc0188019000e 0x1e0008005003a)))) (q (q (q (w 0x24451940118a9e 0x3403780050cf2 0x4400a4013801e 0x15440078013004e) (w 0x1c002800d00de 0x8a4002400b8016 0x2c2a88001001b 0x40028221000e)) (q (w 0x1e0008005003a 0x1401181db1009 0x1b5a005c007145a 0x138430840118a9a) (w 0x2e00380050016 0x8c27181db0dc1 0x2c0868a2d000a 0x1c1978013800e))) (q (q (w 0x2cda008c0070022 0x4c51080110fa6 0x13c002800b021a 0x4016800700fe) (w 0x401c81928017 0x218426f87008023 0xbcc17486310ede 0x15ac18882cb056e)) (q (w 0x10c0d3838d00ae 0x4400580f90856 0x4003823b0006 0x440058551001a) (w 0x88400380010476 0x12000c001000a 0x42a680038262 0x206c0de801a800f)))))))) (q (q (w 0x2e04880f509ba 0x36002800110f5 0x1374244400f801e 0x3422083d11036) (w 0x36000800f000a 0x34037800b0055 0x40078007000a 0x1e00080051346)) (q (w 0xbc00380010011 0x35c0024007803e 0xa002c0070002 0x80050aa2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h61 h67 h69 h79 h95 h96 h126 h128 h136
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2562507 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1248,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3944⟩,⟨Z517,(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4040⟩,⟨Z781,Z1866,Z2912,Z4121⟩,⟨Z1023,Z2063,Z3633,Z1023⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1323 82),Z2341,(R Z3964 u79 79)⟩,⟨Z593,Z1534,Z2700,Z4057⟩,⟨Z814,(R u34 Z1917 34),Z2978,Z4138⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3794,(R u18 Z1089 18)⟩⟩,⟨⟨Z320,Z1381,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3983⟩,⟨Z618,(R u98 Z1736 98),Z2782,(R Z4074 u96 96)⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3117,Z4156⟩,⟨Z1161,Z2198,(R Z3903 u96 96),Z1161⟩⟩,⟨⟨Z402,Z1424,(R (R Z2538 u81 81) u97 97),Z4023⟩,⟨Z716,(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2824 55) 63),Z4105⟩,⟨Z970,Z2040,Z3328,Z970⟩,⟨Z1202,Z2242,Z3923,Z1202⟩⟩⟩,⟨⟨⟨Z184,Z1265,Z2307,Z3949⟩,⟨Z524,Z1500,Z2652,Z4044⟩,⟨Z785,(R u69 Z1882 69),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4125⟩,⟨(R u69 Z1052 69),Z2086,Z3644,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1331 82),Z2357,(R Z3969 u79 79)⟩,⟨Z597,(R (R Z1552 u96 96) u126 126),Z2733,Z4061⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1942 98),Z3001,Z4142⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3820,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1393 u95 95) u123 123),(R u128 Z2473 128),Z3995⟩,⟨Z630,(R u98 Z1742 98),(R Z2800 u126 126),(R (R Z4078 u96 96) u126 126)⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4160⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3908,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z4027⟩,⟨Z721,(R u98 Z1826 98),(R u55 Z2863 55),Z4109⟩,⟨(R u18 Z985 18),Z2044,Z3491,(R u18 Z985 18)⟩,⟨Z1214,Z2254,Z3928,Z1214⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1285 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3954⟩,⟨Z531,Z1504,Z2678,Z4048⟩,⟨Z789,Z1892,(R (R Z2960 u123 123) u125 125),Z4129⟩,⟨(R u69 Z1059 69),Z2093,Z3670,(R u69 Z1059 69)⟩⟩,⟨⟨Z287,Z1344,Z2368,(R Z3974 u79 79)⟩,⟨Z606,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2748 u119 119) u125 125),(R Z4065 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z3087,Z4148⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3866,(R u82 Z1120 82)⟩⟩,⟨⟨Z383,Z1400,(R u128 Z2481 128),Z4009⟩,⟨(R u69 Z653 69),Z1763,(R u63 (R u55 Z2808 55) 63),Z4085⟩,⟨Z948,Z2019,(R u128 (R u127 Z3298 127) 128),(R Z4164 u126 126)⟩,⟨Z1187,Z2223,Z3913,Z1187⟩⟩,⟨⟨(R Z484 u2 2),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z4031⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1836 98),(R u128 Z2899 128),(R Z4113 u126 126)⟩,⟨(R u82 Z1000 82),Z2052,Z3498,(R u82 Z1000 82)⟩,⟨Z1227,Z2258,Z3934,Z1227⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1297 18),Z2331,Z3958⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1513,Z2682,Z4053⟩,⟨Z794,(R Z1899 u97 97),Z2966,Z4134⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3765,(R u69 Z1069 69)⟩⟩,⟨⟨Z309,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2379 u126 126),(R Z3978 u79 79)⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4070 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1974 55),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4152 u126 126)⟩,⟨(R u55 Z1133 55),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3897 u79 79),(R u55 Z1133 55)⟩⟩,⟨⟨Z398,Z1407,Z2512,Z4018⟩,⟨Z671,Z1780,(R u63 (R u55 Z2817 55) 63),Z4099⟩,⟨(R (R Z964 u67 67) u81 81),Z2028,Z3319,(R (R Z964 u67 67) u81 81)⟩,⟨Z1196,Z2230,(R Z3917 u126 126),Z1196⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1478,Z2624,(R Z4035 u96 96)⟩,⟨Z777,(R u98 Z1840 98),(R u128 Z2903 128),Z4117⟩,⟨(R u82 Z1010 82),Z2057,Z3559,(R u82 Z1010 82)⟩,⟨(R Z1234 u96 96),Z2267,Z3938,(R Z1234 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1254,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3945⟩,⟨Z518,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4041⟩,⟨Z782,(R Z1875 u5 5),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4122⟩,⟨Z1038,Z2064,Z3635,Z1038⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1325 82),Z2343,(R Z3965 u79 79)⟩,⟨Z594,(R (R Z1548 u96 96) u126 126),(R u55 Z2701 55),Z4058⟩,⟨Z816,(R u98 Z1932 98),Z2990,Z4139⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3799,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1389 u95 95) u123 123),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3985⟩,⟨Z621,(R u98 Z1737 98),Z2783,(R Z4075 u96 96)⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),(R Z3121 u123 123),(R Z4157 u126 126)⟩,⟨Z1167,Z2200,Z3904,Z1167⟩⟩,⟨⟨Z403,Z1428,(R (R Z2539 u81 81) u97 97),Z4024⟩,⟨Z718,Z1799,(R u63 (R u55 Z2826 55) 63),Z4106⟩,⟨(R u18 Z971 18),Z2041,Z3412,(R u18 Z971 18)⟩,⟨Z1205,Z2250,Z3924,Z1205⟩⟩⟩,⟨⟨⟨Z185,Z1268,(R (R Z2323 u111 111) u125 125),Z3950⟩,⟨Z525,Z1501,Z2655,Z4045⟩,⟨Z786,Z1886,Z2947,Z4126⟩,⟨Z1053,Z2088,Z3661,Z1053⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1332 82),Z2359,(R Z3970 u79 79)⟩,⟨Z598,Z1617,Z2736,Z4062⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1943 98),(R Z3016 u126 126),Z4144⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3824,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1394,(R u128 Z2475 128),Z3997⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2801 u126 126),Z4079⟩,⟨Z926,Z2011,(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4161 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3909,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1442 u96 96),(R u98 (R u82 Z2577 82) 98),Z4028⟩,⟨Z722,(R u98 Z1827 98),(R u55 Z2869 55),Z4110⟩,⟨(R u82 Z997 82),Z2045,Z3493,(R u82 Z997 82)⟩,⟨Z1215,Z2255,Z3929,Z1215⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1286 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3955⟩,⟨Z548,Z1507,Z2679,(R Z4049 u126 126)⟩,⟨Z791,(R u69 Z1893 69),(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨(R u69 Z1063 69),Z2096,Z3697,(R u69 Z1063 69)⟩⟩,⟨⟨Z288,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2370,(R Z3975 u79 79)⟩,⟨Z607,(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2749 u119 119),(R Z4067 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,(R (R (R Z3092 u59 59) u64 64) u188 188),Z4149⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3868,(R u82 Z1121 82)⟩⟩,⟨⟨Z385,Z1401,(R Z2483 u111 111),Z4013⟩,⟨Z654,Z1769,(R u63 (R u55 Z2811 55) 63),Z4091⟩,⟨Z950,Z2020,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4165⟩,⟨Z1190,Z2224,Z3914,Z1190⟩⟩,⟨⟨Z497,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2594,Z4032⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1837 98),(R u128 Z2900 128),Z4114⟩,⟨(R u82 Z1007 82),Z2053,Z3521,(R u82 Z1007 82)⟩,⟨(R Z1230 u96 96),Z2259,Z3935,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1316 82),Z2332,Z3959⟩,⟨Z565,Z1515,Z2696,Z4054⟩,⟨Z795,Z1905,Z2969,Z4135⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3769,(R Z1071 u81 81)⟩⟩,⟨⟨Z310,Z1369,(R Z2380 u126 126),(R Z3979 u79 79)⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),Z2753,(R Z4071 u96 96)⟩,⟨(R u82 Z906 82),(R u55 Z1977 55),(R u128 Z3109 128),Z4153⟩,⟨(R u55 Z1136 55),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3900,(R u55 Z1136 55)⟩⟩,⟨⟨Z399,Z1412,Z2513,(R Z4019 u96 96)⟩,⟨Z703,Z1789,(R u63 (R u55 Z2820 55) 63),(R Z4101 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),Z2029,Z3324,(R (R Z966 u67 67) u81 81)⟩,⟨Z1197,Z2233,Z3918,Z1197⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1479,Z2630,Z4036⟩,⟨Z778,(R u98 Z1841 98),Z2904,Z4118⟩,⟨(R u82 Z1011 82),Z2058,Z3560,(R u82 Z1011 82)⟩,⟨Z1235,Z2270,(R Z3939 u126 126),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1260,(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3946 u96 96)⟩,⟨Z519,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4042⟩,⟨Z783,Z1880,(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4123 u126 126)⟩,⟨(R Z1046 u5 5),Z2070,Z3639,(R Z1046 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1328 82),Z2345,(R (R Z3966 u79 79) u96 96)⟩,⟨Z595,(R (R Z1549 u96 96) u126 126),(R u55 Z2703 55),Z4059⟩,⟨Z818,(R u98 Z1936 98),Z2994,(R Z4140 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3813,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1390 u95 95) u123 123),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3987 u96 96)⟩,⟨Z622,(R u98 Z1739 98),Z2789,(R Z4076 u96 96)⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4158⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,Z3906,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z404,Z1429,(R u34 (R u18 Z2551 18) 34),Z4025⟩,⟨Z719,(R u34 Z1800 34),(R u55 Z2829 55),Z4107⟩,⟨(R u18 Z981 18),Z2042,Z3488,(R u18 Z981 18)⟩,⟨Z1211,Z2252,(R Z3925 u96 96),Z1211⟩⟩⟩,⟨⟨⟨Z187,Z1274,(R Z2324 u111 111),Z3951⟩,⟨Z529,Z1502,Z2656,Z4046⟩,⟨Z787,(R u69 Z1887 69),Z2958,Z4127⟩,⟨(R u69 Z1057 69),Z2089,Z3663,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z277 69),Z1337,Z2362,(R Z3971 u79 79)⟩,⟨Z599,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2745,Z4063⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1948 98),(R Z3017 u126 126),Z4145⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3848,(R u82 Z1115 82)⟩⟩,⟨⟨Z353,Z1395,(R u128 Z2477 128),Z4005⟩,⟨Z634,Z1746,(R Z2804 u126 126),Z4081⟩,⟨Z935,Z2013,(R u128 (R u127 Z3295 127) 128),Z4162⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3911,Z1182⟩⟩,⟨⟨(R u1 Z423 1),(R Z1446 u96 96),(R u98 (R u82 Z2583 82) 98),Z4029⟩,⟨Z723,(R u98 Z1828 98),Z2872,Z4111⟩,⟨(R u82 Z998 82),Z2046,Z3495,(R u82 Z998 82)⟩,⟨Z1218,Z2256,Z3930,Z1218⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u18 Z1290 18),Z2329,Z3956⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1509,Z2680,(R Z4050 u96 96)⟩,⟨Z792,(R u69 Z1894 69),(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z1064,Z2102,Z3706,Z1064⟩⟩,⟨⟨Z300,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2376 u126 126),(R Z3976 u79 79)⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),(R Z4068 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u55 Z1961 55),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4150⟩,⟨Z1126,Z2166,Z3895,Z1126⟩⟩,⟨⟨Z386,Z1403,Z2488,(R Z4015 u126 126)⟩,⟨(R u69 Z664 69),Z1777,(R u63 (R u55 Z2814 55) 63),Z4093⟩,⟨Z952,Z2025,Z3317,(R Z4166 u126 126)⟩,⟨Z1191,Z2228,Z3915,Z1191⟩⟩,⟨⟨Z498,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u55 Z2595 55),(R Z4033 u126 126)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1838 98),Z2901,Z4115⟩,⟨(R u82 Z1008 82),Z2055,Z3525,(R u82 Z1008 82)⟩,⟨(R Z1232 u96 96),Z2262,Z3936,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1319 82),Z2333,(R Z3960 u126 126)⟩,⟨(R Z588 u140 140),Z1516,Z2697,Z4055⟩,⟨Z796,(R u34 Z1906 34),Z2971,Z4136⟩,⟨Z1076,(R (R Z2116 u73 73) u97 97),Z3773,Z1076⟩⟩,⟨⟨Z317,Z1370,(R Z2381 u126 126),(R (R Z3980 u79 79) u126 126)⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z2755,(R Z4072 u96 96)⟩,⟨(R u82 Z907 82),Z1985,(R u128 Z3110 128),Z4154⟩,⟨(R u55 Z1139 55),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3901,(R u55 Z1139 55)⟩⟩,⟨⟨Z400,Z1413,Z2525,Z4020⟩,⟨Z707,(R (R Z1794 u67 67) u97 97),(R u63 (R u55 Z2821 55) 63),Z4103⟩,⟨(R (R Z967 u67 67) u81 81),Z2031,Z3325,(R (R Z967 u67 67) u81 81)⟩,⟨Z1199,Z2235,(R Z3919 u79 79),Z1199⟩⟩,⟨⟨Z512,Z1490,Z2636,Z4038⟩,⟨Z779,Z1850,(R u128 Z2905 128),Z4119⟩,⟨(R u82 Z1012 82),Z2059,Z3613,(R u82 Z1012 82)⟩,⟨Z1239,Z2276,(R Z3940 u79 79),Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1262,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3947⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2647,Z4043⟩,⟨Z784,Z1881,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4124⟩,⟨Z1051,Z2076,Z3641,Z1051⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1329 82),Z2356,(R Z3967 u79 79)⟩,⟨Z596,(R (R Z1550 u96 96) u126 126),Z2732,Z4060⟩,⟨Z821,(R u98 Z1937 98),Z2995,Z4141⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3816,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,(R (R Z1392 u95 95) u123 123),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3993⟩,⟨Z628,(R u98 Z1740 98),Z2795,(R Z4077 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2009 u111 111) u119 119),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4159⟩,⟨(R (R Z1179 u95 95) u119 119),Z2211,Z3907,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1430,(R u34 (R u18 Z2557 18) 34),Z4026⟩,⟨Z720,(R u34 Z1810 34),Z2859,Z4108⟩,⟨(R u18 Z983 18),Z2043,Z3489,(R u18 Z983 18)⟩,⟨Z1212,Z2253,Z3926,Z1212⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1282 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3952⟩,⟨Z530,Z1503,Z2670,Z4047⟩,⟨Z788,(R u69 Z1888 69),(R (R Z2959 u123 123) u125 125),Z4128⟩,⟨Z1058,Z2091,Z3665,Z1058⟩⟩,⟨⟨(R u69 Z282 69),Z1341,Z2364,(R Z3972 u79 79)⟩,⟨Z600,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2747 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3071,Z4146⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3854,(R u82 Z1119 82)⟩⟩,⟨⟨Z380,Z1399,(R u128 Z2478 128),Z4007⟩,⟨(R u69 Z652 69),Z1751,(R Z2805 u126 126),Z4083⟩,⟨Z940,Z2016,(R u128 (R u127 Z3296 127) 128),Z4163⟩,⟨Z1184,(R (R Z2222 u111 111) u123 123),Z3912,Z1184⟩⟩,⟨⟨(R u1 Z426 1),Z1447,(R u98 (R u82 Z2586 82) 98),Z4030⟩,⟨Z735,(R u98 Z1829 98),(R u128 Z2896 128),Z4112⟩,⟨(R u82 Z999 82),Z2047,Z3496,(R u82 Z999 82)⟩,⟨Z1224,Z2257,Z3931,Z1224⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1293 18),Z2330,Z3957⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1510,Z2681,Z4051⟩,⟨Z793,(R u69 Z1898 69),Z2965,(R Z4132 u126 126)⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3756,(R u69 Z1065 69)⟩⟩,⟨⟨Z308,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2378 u126 126),(R Z3977 u79 79)⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),(R Z4069 u96 96)⟩,⟨(R u18 Z891 18),(R u55 Z1968 55),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4151 u126 126)⟩,⟨Z1129,Z2170,Z3896,Z1129⟩⟩,⟨⟨Z392,Z1404,Z2511,Z4017⟩,⟨(R (R Z667 u73 73) u79 79),Z1778,(R u63 (R u55 Z2815 55) 63),Z4095⟩,⟨Z961,Z2026,Z3318,(R Z4167 u126 126)⟩,⟨Z1192,Z2229,Z3916,Z1192⟩⟩,⟨⟨Z501,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2623,Z4034⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1839 98),(R u128 Z2902 128),Z4116⟩,⟨(R u82 Z1009 82),Z2056,Z3546,(R u82 Z1009 82)⟩,⟨(R Z1233 u96 96),Z2265,Z3937,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1322 82),Z2339,(R Z3963 u79 79)⟩,⟨(R Z590 u140 140),Z1532,Z2699,Z4056⟩,⟨Z797,(R u34 Z1916 34),Z2972,Z4137⟩,⟨(R u18 Z1077 18),Z2117,Z3774,(R u18 Z1077 18)⟩⟩,⟨⟨Z318,Z1375,Z2435,Z3981⟩,⟨Z617,(R u98 Z1735 98),Z2776,(R Z4073 u96 96)⟩,⟨(R u82 Z909 82),Z1991,(R u128 Z3115 128),Z4155⟩,⟨(R u55 Z1148 55),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3902,(R u55 Z1148 55)⟩⟩,⟨⟨Z401,Z1423,(R (R Z2537 u81 81) u97 97),Z4022⟩,⟨Z713,(R (R Z1795 u67 67) u97 97),(R u63 (R u55 Z2823 55) 63),Z4104⟩,⟨(R (R Z969 u67 67) u81 81),Z2039,Z3327,(R (R Z969 u67 67) u81 81)⟩,⟨Z1200,Z2240,Z3922,Z1200⟩⟩,⟨⟨Z513,(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z4039⟩,⟨Z780,Z1852,(R Z2908 u119 119),Z4120⟩,⟨Z1021,Z2060,Z3632,Z1021⟩,⟨Z1242,Z2283,Z3943,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
