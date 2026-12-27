import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573844 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443154611) (lf 4722803383716721393744) (lf 102266258800686)) (node (lf 10403094675) (lf 139100906021045) (lf 1135039063399415980) (lf 136355146301546)) (node (lf 18143888220177) (lf 14027432139) (lf 66528440393817) (lf 18143888220177)) (node (lf 15906218155) (lf 119311441748119) (lf 3162407) (lf 15906218155))) (node (node (lf 13745036271623) (lf 12282405017) (lf 133606435250403) (lf 138550679928886)) (node (lf 1237015) (lf 4362592303) (lf 16175177937) (lf 1237015)) (node (lf 106113677861009) (lf 1712209) (lf 1007731) (lf 106113677861009)) (node (lf 35737416622125) (lf 136903762043093) (lf 105562780467216) (lf 35737416622125))) (node (node (lf 11476885643) (lf 1116998272919437480) (lf 66528037642343) (lf 131954281152576)) (node (lf 10268893333) (lf 1745101) (lf 133605898215603) (lf 10268893333)) (node (lf 100616656707719) (lf 132506252353737) (lf 139104597409980) (lf 100616656707719)) (node (lf 132503030849681) (lf 9150593986187708924056) (lf 123155503644696) (lf 132503030849681))) (node (node (lf 113811198697611) (lf 102816283967642) (lf 549497984988561450) (lf 133055269191766)) (node (lf 102264984453258) (lf 14564335817) (lf 139104933028021) (lf 102264984453258)) (node (lf 58827831894059) (lf 6241820755) (lf 8658067569) (lf 58827831894059)) (node (lf 100617462112403) (lf 123709890863261) (lf 136349911810076) (lf 100617462112403)))) (node (node (node (lf 9799024774) (lf 16443220149) (lf 123709890961617) (lf 128654538260526)) (node (lf 12013756563) (lf 106115557138589) (lf 1974503) (lf 138554572243056)) (node (lf 53328528777233) (lf 14832771277) (lf 576527280676601944) (lf 53328528777233)) (node (lf 15906349229) (lf 972895731106496662) (lf 3293523) (lf 15906349229))) (node (node (lf 92919001391241) (lf 16711688375) (lf 1892455) (lf 123157785346106)) (node (lf 100615582834823) (lf 1581121) (lf 132507057856689) (lf 100615582834823)) (node (lf 864779649611399312) (lf 62128917192721) (lf 1007675) (lf 864779649611399312)) (node (lf 62125695688721) (lf 123709622509721) (lf 126453501706256) (lf 62125695688721))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 136904835915945) (lf 117661569302606)) (node (lf 14563942553) (lf 118211393167559) (lf 1099011914909499570) (lf 14563942553)) (node (lf 819750800968704134) (lf 8855446076609906966728) (lf 1056891) (lf 819750800968704134)) (node (lf 106114751733905) (lf 549490837760327706) (lf 136349643374616) (lf 106114751733905))) (node (node (lf 97316510998665) (lf 68723570860085) (lf 15772442795) (lf 128657893703776)) (node (lf 103914386186381) (lf 14564270217) (lf 1135043461982617780) (lf 103914386186381)) (node (lf 102815948431499) (lf 16443416787) (lf 8658034785) (lf 102815948431499)) (node (lf 102816619585683) (lf 1135030266232471756) (lf 1523770) (lf 102816619585683)))) (node (node (node (lf 11208302727) (lf 531458844581576726) (lf 123709823844560) (lf 105565330604086)) (node (lf 15944596496403) (lf 139101174472861) (lf 1925327) (lf 15944596496403)) (node (lf 53330676293657) (lf 14832738445) (lf 16712114393) (lf 53330676293657)) (node (lf 279249568330498086) (lf 118211594469526) (lf 3342709) (lf 279249568330498086))) (node (node (lf 5033287691) (lf 12953493657) (lf 531481937547149350) (lf 133053390143546)) (node (lf 118209782145159) (lf 576496490592469024) (lf 67627817787443) (lf 118209782145159)) (node (lf 1417385) (lf 132505178595529) (lf 4722929499901061333052) (lf 1417385)) (node (lf 106114751783085) (lf 136904298930389) (lf 138548129792016) (lf 106114751783085))) (node (node (lf 112711552868493) (lf 4501284809600976371738) (lf 136904835670185) (lf 131955220676686)) (node (lf 3959660571) (lf 118211393151111) (lf 68727597867061) (lf 3959660571)) (node (lf 1384615) (lf 12470512451469814947858) (lf 1007735) (lf 1384615)) (node (lf 8855301943827497320616) (lf 6510321693) (lf 102265050841116) (lf 8855301943827497320616))) (node (node (lf 7674638247921714299016) (lf 68723839311917) (lf 139104396091627) (lf 138553498501216)) (node (lf 121506572181645) (lf 7181295691) (lf 8121147447) (lf 121506572181645)) (node (lf 129205167022219) (lf 16443482325) (lf 8657838145) (lf 129205167022219)) (node (lf 837769598330101906) (lf 1135028616360984732) (lf 1835104) (lf 837769598330101906)))) (node (node (node (lf 13355835527) (lf 12282388631) (lf 1013430876934635680) (lf 126456051843126)) (node (lf 99516339658901) (lf 9298023808194401697964) (lf 1695919) (lf 99516339658901)) (node (lf 123705863938201) (lf 423382350740144142) (lf 8389615723) (lf 123705863938201)) (node (lf 11879702699) (lf 66526426882073) (lf 1179664) (lf 11879702699))) (node (node (lf 13624254603) (lf 16711688361) (lf 15504007335) (lf 117660629778496)) (node (lf 1253401) (lf 106115489988768) (lf 4501537041969656250418) (lf 1253401)) (node (lf 1368103) (lf 132505178595473) (lf 139104664527037) (lf 1368103)) (node (lf 97318524493969) (lf 123709622395033) (lf 102264782405656) (lf 97318524493969))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 1925227) (lf 123159664394326)) (node (lf 102814874558603) (lf 14027399367) (lf 136905641320629) (lf 102814874558603)) (node (lf 1384585) (lf 133055269994707) (lf 974911) (lf 1384585)) (node (lf 1466419) (lf 68725718491165) (lf 123155772080156) (lf 1466419))) (node (node (lf 1204243) (lf 106115557187757) (lf 139104396091565) (lf 136354877866086)) (node (lf 8117414157133615939732) (lf 113263389532298) (lf 7986798679) (lf 8117414157133615939732)) (node (lf 1417261) (lf 4353854988144777773126) (lf 3350935) (lf 1417261)) (node (lf 7852171315) (lf 778319) (lf 1982578) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 1548469) (lf 4722803383716721393696) (lf 105564793733166)) (node (lf 10403111059) (lf 103916399599773) (lf 1080994218401956012) (lf 138554169589866)) (node (lf 35736342732825) (lf 14832738507) (lf 4722911483303528562776) (lf 35736342732825)) (node (lf 12685025453) (lf 119311441649815) (lf 3277107) (lf 12685025453))) (node (node (lf 40133852274697) (lf 16711606453) (lf 15705358563) (lf 105565599039546)) (node (lf 47832447000599) (lf 4228341815) (lf 16175177905) (lf 47832447000599)) (node (lf 123705863905425) (lf 62128917192783) (lf 8255332411) (lf 123705863905425)) (node (lf 35737416622121) (lf 119311441764505) (lf 113259361976336) (lf 35737416622121))) (node (node (lf 13624369291) (lf 1116992775226982552) (lf 66528037642281) (lf 133053792796736)) (node (lf 10805780631) (lf 14228750536) (lf 134156727894226) (lf 10805780631)) (node (lf 100617059360903) (lf 123709085524113) (lf 139104597278908) (lf 100617059360903)) (node (lf 106114751766673) (lf 6241738779) (lf 126454038577176) (lf 106114751766673))) (node (node (lf 113811198697607) (lf 1548349) (lf 15906726115) (lf 136353804124246)) (node (lf 103914654638235) (lf 15638077641) (lf 1135043461982863540) (lf 103914654638235)) (node (lf 58827026554891) (lf 7852466261) (lf 8658067553) (lf 58827026554891)) (node (lf 133602945179827) (lf 139103322218653) (lf 138548935098396) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 1499191) (lf 123709890961569) (lf 131953073193006)) (node (lf 14161240211) (lf 139101174472885) (lf 1974479) (lf 136355683172466)) (node (lf 53330676293661) (lf 15906513101) (lf 576527280542384216) (lf 53330676293661)) (node (lf 15906218125) (lf 118761685926038) (lf 3318163) (lf 15906218125))) (node (node (lf 110511187435657) (lf 12282306713) (lf 65427854647335) (lf 126456320278586)) (node (lf 118207768879239) (lf 576496490592567344) (lf 132507057660081) (lf 118207768879239)) (node (lf 1008894837687255184) (lf 123709085573325) (lf 2072701) (lf 1008894837687255184)) (node (lf 62126769446957) (lf 136903762043081) (lf 128652524994576) (lf 62126769446957))) (node (node (lf 112710479093899) (lf 4501284810151336230954) (lf 136905372803273) (lf 123159127523406)) (node (lf 14563877001) (lf 127008023060679) (lf 133605831098546) (lf 14563877001)) (node (lf 1035923583082487942) (lf 8855378520966094717072) (lf 1056887) (lf 1035923583082487942)) (node (lf 132504104607913) (lf 549490837089239066) (lf 138548666662936) (lf 132504104607913))) (node (node (lf 114910844559497) (lf 68723570860077) (lf 1062978719843958954) (lf 131956428636256)) (node (lf 121506572230797) (lf 15638012041) (lf 8121147507) (lf 121506572230797)) (node (lf 129205167038635) (lf 14832836821) (lf 8658034753) (lf 129205167038635)) (node (lf 133603213631667) (lf 1008927826794610844) (lf 1572928) (lf 133603213631667)))) (node (node (node (lf 13355786375) (lf 531458844581478422) (lf 123709823844512) (lf 113261912113206)) (node (lf 46731190542357) (lf 139100905971869) (lf 1925295) (lf 46731190542357)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 16712016089) (lf 53330676293649)) (node (lf 279249568330498062) (lf 1777753) (lf 3187075) (lf 279249568330498062))) (node (node (lf 9597722763) (lf 16711688373) (lf 15638257891) (lf 136351925076026)) (node (lf 819738705199775878) (lf 12953559217) (lf 4501537042520553046098) (lf 819738705199775878)) (node (lf 1482921) (lf 114912858284177) (lf 4722929499901061201980) (lf 1482921)) (node (lf 97318524526737) (lf 123709622493337) (lf 85772107743256) (lf 97318524526737))) (node (node (lf 112711552966797) (lf 103916399648939) (lf 1080992019110232232) (lf 133054732320846)) (node (lf 3959644179) (lf 127008023044231) (lf 13724936101522781667380) (lf 3959644179)) (node (lf 1450153) (lf 133605092925651) (lf 1007711) (lf 1450153)) (node (lf 8855234388183685070992) (lf 8389369885) (lf 105563585773596) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850316) (lf 68723839311901) (lf 139104127639757) (lf 128658296356966)) (node (lf 121508719730829) (lf 113813212455051) (lf 7986896999) (lf 121508719730829)) (node (lf 1053944579064430763) (lf 14832803989) (lf 3162371) (lf 1053944579064430763)) (node (lf 1089973376620331187) (lf 794719) (lf 1884262) (lf 1089973376620331187)))) (node (node (node (lf 11208417415) (lf 12282290327) (lf 1859683) (lf 128655075131446)) (node (lf 117108525703317) (lf 9298023808193998979228) (lf 1080992568866095278) (lf 117108525703317)) (node (lf 106113677893777) (lf 423382350740111374) (lf 1024123) (lf 106113677893777)) (node (lf 11745452199) (lf 66526963769369) (lf 95667175669776) (lf 11745452199))) (node (node (lf 10403045515) (lf 16711688345) (lf 127008828350631) (lf 123158187999296)) (node (lf 396334361072549908) (lf 178126521466952) (lf 134706483716307) (lf 396334361072549908)) (node (lf 56628540203047) (lf 132506252353741) (lf 139104664395965) (lf 56628540203047)) (node (lf 132503030849705) (lf 136904298930329) (lf 105563317338136) (lf 132503030849705))) (node (node (lf 113809185431691) (lf 103366643826842) (lf 549498535348551754) (lf 126458199326806)) (node (lf 85772310036618) (lf 14564270279) (lf 139104664576213) (lf 85772310036618)) (node (lf 1908905) (lf 117661972979858) (lf 778303) (lf 1908905)) (node (lf 63225878470707) (lf 139103322218709) (lf 126454307012636) (lf 63225878470707))) (node (node (lf 3422740499) (lf 106115557187741) (lf 132507057627309) (lf 138553901154406)) (node (lf 8117414157133615939724) (lf 128656552321162) (lf 7986798647) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 4353854988144777674774) (lf 3178789) (lf 11879686315)) (node (lf 7852236853) (lf 6376054863) (lf 2031736) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 1482901) (lf 4722803383716721328160) (lf 113261375242286)) (node (lf 12013723795) (lf 139100906021037) (lf 1135037413930401964) (lf 133057014022256)) (node (lf 53328528777241) (lf 15906480331) (lf 576527280676700264) (lf 53328528777241)) (node (lf 15906250925) (lf 118211661586583) (lf 3178821) (lf 15906250925))) (node (node (lf 84122371432583) (lf 12953510057) (lf 16242229475) (lf 113262180548666)) (node (lf 100615582834835) (lf 4228341807) (lf 16175145169) (lf 100615582834835)) (node (lf 123708011454617) (lf 53331750412305) (lf 1007723) (lf 123708011454617)) (node (lf 35737416622097) (lf 123709622509769) (lf 117657408552976) (lf 35737416622097))) (node (node (lf 13624500363) (lf 1116998272785121432) (lf 136905372803303) (lf 136352327729216)) (node (lf 119307280490633) (lf 1630279) (lf 134156727894194) (lf 119307280490633)) (node (lf 127005875364007) (lf 132505178546321) (lf 139104060407996) (lf 127005875364007)) (node (lf 132504104607917) (lf 549490837760393290) (lf 128653061865496) (lf 132504104607917))) (node (node (lf 927837190347636870) (lf 35738222026781) (lf 15906726059) (lf 138552827412566)) (node (lf 121506840682651) (lf 14027399305) (lf 1117027414004367540) (lf 121506840682651)) (node (lf 102816082665643) (lf 14564368595) (lf 8658067521) (lf 102816082665643)) (node (lf 102816485367955) (lf 139103053717661) (lf 1425454) (lf 102816485367955)))) (node (node (node (lf 9597689991) (lf 65424633258023) (lf 123709890896033) (lf 136351119769646)) (node (lf 14161436819) (lf 106115557073053) (lf 1974447) (lf 138554706460786)) (node (lf 35736342700049) (lf 14027432077) (lf 136905641238745) (lf 35736342700049)) (node (lf 8707709976289488486540) (lf 972895731106496662) (lf 3309923) (lf 8707709976289488486540))) (node (node (lf 900812294115631238) (lf 16711606441) (lf 531481937547378758) (lf 128655343566906)) (node (lf 118209782161559) (lf 576496490592567328) (lf 1085497268139327664) (lf 118209782161559)) (node (lf 1008911880453062808) (lf 114912858316945) (lf 68727329235005) (lf 1008911880453062808)) (node (lf 62126769446953) (lf 119311441666201) (lf 131951059927056) (lf 62126769446953))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 136905372803241) (lf 126457662455886)) (node (lf 7969714099905612644488) (lf 118210990497927) (lf 2007157) (lf 7969714099905612644488)) (node (lf 1035927981128999046) (lf 1728595) (lf 1056863) (lf 1035927981128999046)) (node (lf 132503030800529) (lf 1810525) (lf 1277980) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 68723570860061) (lf 1941613) (lf 133055940280416)) (node (lf 121508719730843) (lf 8560262142083443769480) (lf 8121147495) (lf 121508719730843)) (node (lf 102816082649227) (lf 16443449557) (lf 8657969249) (lf 102816082649227)) (node (lf 133602945163411) (lf 1135030266232471708) (lf 1687630) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 4353710854812276670486) (lf 123709823778976) (lf 117659958689846)) (node (lf 86321931657363) (lf 139100905906333) (lf 1892559) (lf 86321931657363)) (node (lf 88521223381137) (lf 1695823) (lf 136905574121688) (lf 88521223381137)) (node (lf 279249568330465294) (lf 66526963769431) (lf 83572547584016) (lf 279249568330465294))) (node (node (lf 10403029131) (lf 16711590041) (lf 128108608643271) (lf 138550948364346)) (node (lf 963853893275631750) (lf 12953559201) (lf 4501537042520553046066) (lf 963853893275631750)) (node (lf 1482925) (lf 132506252353743) (lf 4722929499900524331068) (lf 1482925)) (node (lf 132503030849709) (lf 136903762026649) (lf 1245208) (lf 132503030849709))) (node (node (lf 1171471) (lf 103916399583387) (lf 1117020816129196200) (lf 136353267253326)) (node (lf 3959644171) (lf 1035941177416278150) (lf 139104933028083) (lf 3959644171)) (node (lf 11879653513) (lf 118211795902611) (lf 1007679) (lf 11879653513)) (node (lf 8855301943827497320592) (lf 68725987057693) (lf 113260167282716) (lf 8855301943827497320592))) (node (node (lf 7674638256168252850312) (lf 68723570810909) (lf 139104127639725) (lf 131956831289446)) (node (lf 6936696433977169445004) (lf 129206375243915) (lf 7986896983) (lf 6936696433977169445004)) (node (lf 1053937981860438154) (lf 9003002018649834406036) (lf 3285391) (lf 1053937981860438154)) (node (lf 1089971177462849682) (lf 6510338127) (lf 1917034) (lf 1089971177462849682)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 63229100089443) (lf 131953610063926)) (node (lf 954862087250813074) (lf 4362592315) (lf 1974385) (lf 954862087250813074)) (node (lf 123705863938193) (lf 14027448519) (lf 8389615675) (lf 123705863938193)) (node (lf 792729753094504590) (lf 66526426767385) (lf 100065222246416) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 16711491737) (lf 1044962122311188646) (lf 126456722931776)) (node (lf 396334361072549896) (lf 1679561) (lf 134706483716275) (lf 396334361072549896)) (node (lf 10847144912192706764806) (lf 123709085556881) (lf 139104127525053) (lf 10847144912192706764806)) (node (lf 106114751783057) (lf 136903761928345) (lf 113259898847256) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 103366643761306) (lf 549498535348551722) (lf 128657222615126)) (node (lf 102265051635858) (lf 15638012103) (lf 139104664576181) (lf 102265051635858)) (node (lf 15637749897) (lf 133055135768722) (lf 576527830432333886) (lf 15637749897)) (node (lf 11289920815357093109778) (lf 123709890928797) (lf 128653330300956) (lf 11289920815357093109778))) (node (node (lf 5570453523) (lf 139101174472891) (lf 139104127393965) (lf 131957099724906)) (node (lf 8117414157133615890572) (lf 128656686538890) (lf 7986667575) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 4353854987594686316566) (lf 3260709) (lf 12684992683)) (node (lf 1482931) (lf 1843297) (lf 2064508) (lf 1482931))))) (node (node (node (node (lf 1204363) (lf 2007221) (lf 4722803383716452892704) (lf 123156980039726)) (node (lf 14161207443) (lf 139100906021021) (lf 1974507) (lf 136355548954736)) (node (lf 35736342732817) (lf 13758980237) (lf 576527280676700248) (lf 35736342732817)) (node (lf 12684992653) (lf 118761685926086) (lf 3342661) (lf 12684992653))) (node (node (lf 110511187370119) (lf 12953510041) (lf 16242262243) (lf 117660227125306)) (node (lf 118207768879251) (lf 4228309039) (lf 16174948529) (lf 118207768879251)) (node (lf 123708011454609) (lf 62127843434513) (lf 8255266875) (lf 123708011454609)) (node (lf 62126769446959) (lf 136904298930391) (lf 123154966773776) (lf 62126769446959))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 136904835915977) (lf 138551351017536)) (node (lf 14563877013) (lf 56630687948871) (lf 134156727763122) (lf 14563877013)) (node (lf 127005875298439) (lf 132506252353681) (lf 1139544861982818492) (lf 127005875298439)) (node (lf 132503030833297) (lf 549490837760393242) (lf 131951596797976) (lf 132503030833297))) (node (node (lf 1187857) (lf 68723839311931) (lf 130307900334251) (lf 126458870415456)) (node (lf 121506572230805) (lf 15638143177) (lf 1135041812513849524) (lf 121506572230805)) (node (lf 96218878664843) (lf 14832804051) (lf 8658034801) (lf 96218878664843)) (node (lf 133603213615283) (lf 139103053652125) (lf 1490998) (lf 133603213615283)))) (node (node (node (lf 10134560903) (lf 531458844581576742) (lf 123709622460577) (lf 102266795671606)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 1925351) (lf 138555109113976)) (node (lf 53328528744465) (lf 15906611405) (lf 16712114409) (lf 53328528744465)) (node (lf 1433647) (lf 118761685827734) (lf 3342691) (lf 1433647))) (node (node (lf 900812294652502150) (lf 16711606425) (lf 531481937547378726) (lf 131953878499386)) (node (lf 118209782145171) (lf 4722659250934311682080) (lf 1990771) (lf 118209782145171)) (node (lf 160532187676712) (lf 123709085573321) (lf 4722929499901061333084) (lf 160532187676712)) (node (lf 62126769446929) (lf 136903762043033) (lf 136349106503696) (lf 62126769446929))) (node (node (lf 112710479126669) (lf 4501284810151336165402) (lf 132506789159081) (lf 128656685744206)) (node (lf 1269787) (lf 127008023109831) (lf 68727597867123) (lf 1269787)) (node (lf 1384489) (lf 7718232147) (lf 1056831) (lf 1384489)) (node (lf 132504104607889) (lf 8389402717) (lf 100066027552796) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 68723839311925) (lf 68727060930667) (lf 136354475212896)) (node (lf 121508719763613) (lf 1663051) (lf 8121147479) (lf 121508719763613)) (node (lf 129205167055019) (lf 14564368533) (lf 8657969217) (lf 129205167055019)) (node (lf 133603213598867) (lf 1135030266232406172) (lf 1753174) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 12282388647) (lf 123709555343520) (lf 123157516910646)) (node (lf 117108257235091) (lf 7084401006900703232156) (lf 1892527) (lf 117108257235091)) (node (lf 106113677893785) (lf 423382350740144198) (lf 8389615731) (lf 106113677893785)) (node (lf 279249018239107086) (lf 53332287348761) (lf 85771570872336) (lf 279249018239107086))) (node (node (lf 11476770955) (lf 12953395353) (lf 15504007367) (lf 113262583201856)) (node (lf 963870385950048390) (lf 12953460897) (lf 4501537042520552914994) (lf 963870385950048390)) (node (lf 12081004712) (lf 123709085573265) (lf 139104664527069) (lf 12081004712)) (node (lf 106114751783081) (lf 136904298930377) (lf 100065759117336) (lf 106114751783081))) (node (node (lf 43433863553039) (lf 102816351084699) (lf 1117024664621220008) (lf 138552290541646)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 136905641320661) (lf 102814874558611)) (node (lf 15637815465) (lf 133605092909203) (lf 974943) (lf 15637815465)) (node (lf 8855301943827497287824) (lf 68725718556701) (lf 117658213859356) (lf 8855301943827497287824))) (node (node (lf 7674638256168252833928) (lf 106115557187765) (lf 139104396091597) (lf 133056342933606)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 7986896951) (lf 8117288054694580748428)) (node (lf 1053944579064422538) (lf 1761367) (lf 3293443) (lf 1053944579064422538)) (node (lf 1089973376486105234) (lf 778327) (lf 1966192) (lf 1089973376486105234)))) (node (node (node (lf 13356032135) (lf 12953510069) (lf 194621209362531) (lf 136351656640566)) (node (lf 954862087519248530) (lf 4362592311) (lf 16175177961) (lf 954862087519248530)) (node (lf 123708011454621) (lf 936862535504150670) (lf 8255332459) (lf 123708011454621)) (node (lf 1450033) (lf 123709622509781) (lf 102264245534736) (lf 1450033))) (node (node (lf 13624270987) (lf 864791196094234776) (lf 1908841) (lf 128655746220096)) (node (lf 84122774184073) (lf 1745097) (lf 134706483585203) (lf 84122774184073)) (node (lf 100617059377319) (lf 132505178579089) (lf 139104597410012) (lf 100617059377319)) (node (lf 132504104607919) (lf 9150562459341049888920) (lf 117657945423896) (lf 132504104607919))) (node (node (lf 113809185431687) (lf 846779546229620890) (lf 549498535348355114) (lf 131955757547606)) (node (lf 102265051635850) (lf 13490512009) (lf 139104933028053) (lf 102265051635850)) (node (lf 1400875) (lf 133055269986450) (lf 8658067577) (lf 1400875)) (node (lf 102816619602099) (lf 139103322218701) (lf 131951865233436) (lf 102816619602099))) (node (node (lf 10134659219) (lf 103916399665309) (lf 1135039063399416012) (lf 133056611369066)) (node (lf 1318945) (lf 1679437) (lf 2039929) (lf 1318945)) (node (lf 11611234445) (lf 119311441748167) (lf 3326245) (lf 11611234445)) (node (lf 12685058227) (lf 53332555735073) (lf 100067235512366) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181e2d381a90c0d 0x1a460d481af0c05 0x1a442cd81a70b41 0xc8c1fa83168b37) (w 0x1a4e17082c28d23 0xac234ac4ed0859 0xe6c2e14697834a 0x19ac1cd85c68d33)) (q (w 0x1a64333469b8d0e 0x33c12d46998cf2 0x1a7e1d682c28d3b 0x17fe150829f0bfd) (w 0x1a8633a83290b51 0x1a8e2fb83290b31 0x83a352c4ed0ab9 0x4e421746a7853e))) (q (q (w 0xcb419982c28d53 0x1aae18982c28667 0x642356c13b0321 0x69c15846af82be) (w 0xca408784068d63 0x1ad615286028d67 0x183a35bc0ab071d 0x196a35cc29d053e)) (q (w 0x198a35dc4ed09de 0x1af635d867909f2 0x1afe27784fd0c3d 0x1afc33184f10c29) (w 0xcc0eb818c8d7f 0x4dc01e806100b6 0x13b427886188d83 0x187c27d86788d87)))) (q (q (q (w 0xfcc2f846c38d86 0x1b1e0b081928d8b 0x1b2e2f286c98bd2 0x1b36150829d0c01) (w 0x13a2367c1ef0011 0x9a429846d1840e 0xe3a134c55f09a2 0x10c2369c2d905c2)) (q (w 0x1b5627684318882 0x157c36bc4410a11 0x98c34e46d989da 0x1b6e0fe81f08d3b) (w 0x1b760be81810a81 0x4da36fc2670559 0xcd420b46e18462 0x1b9614e82ae8dc7))) (q (q (w 0x17aa373c341082d 0x1bae2f886e98ae2 0x18a2376c2a30bd1 0x19c2377c6230ae2) (w 0x15e42c346f18aca 0xb0a2c3c57f0576 0x105c1ef83db065e 0xcac20a46f38826)) (q (w 0xee41d982c307be 0xf6c16146f58de6 0x61415c46f787be 0x1b8237cc28f0a8a) (w 0xe8c34f46e1846e 0x37c00380dc8d3f 0x37e19582c281bb 0x1a3a37dc3f90bd9))))) (q (q (q (q (w 0x14fa37ec66509de 0x1bfe16184e50616 0x1c0632a84f10c25 0x17ba14ec29d0bd5) (w 0xae2381c5e709fa 0x1c1e14787058362 0x19ba0a2c1450439 0x4da384c65909de)) (q (w 0x145c299470b8362 0x7742ba85828e1b 0x8dc09b41dd8afa 0x15f614782b88aeb) (w 0x160e31384ef0c65 0x1c3e2f784ef0bf5 0x179c388c4f10bf5 0x4bc2bc857e8e27))) (q (q (w 0x15fe14f85e68af3 0x96a38ac1b70e15 0x5b4004471784fa 0x180e15386028e33) (w 0x1c6e32284eb0c85 0x1c7630884f10c89 0x1c7e30b84f10cdd 0x1bda390c4d50989)) (q (w 0x1c8e2fe85f70682 0x1c962b2855f0c89 0x1c9e2f5856b0bf5 0x198a394c34f078d) (w 0xcd4344472b8ad6 0x135428a472d8cae 0x159c2b786448e5f 0x158c2af866e8e63)))) (q (q (q (w 0x17c42b485fa8e67 0x159c2b6866e8e6b 0x18ec2b486448e6f 0x15c42b5866e8c8b) (w 0x15a430f46458c8a 0x1c542be47398c2e 0x71415c457d826e 0x18b239ec28f0e77)) (q (w 0x17a239fc5250a52 0x17ba3a0c5e5054a 0x9942f1474387ee 0x145c2ae474584ce) (w 0x17ac15085e48e8f 0xdcc073809e8e93 0x10742fa40e78102 0x15a433c474b8bf2))) (q (q (w 0xd541c5474d8cce 0x13cc330474f8746 0x15a4343475189f2 0x96239bc7370cd6) (w 0x19c23a9c27703be 0xab23aac5d907a6 0x584127475784e6 0x4d4121475984da)) (q (w 0xe64283475b8262 0x1d7e0ed824c8ebb 0x1d8601b803d00d9 0x1d8e09881350481) (w 0x14ba3b2c39b0a0d 0x56c176476788de 0x7f4101825a8ed3 0x1db613685348ed7)))))) (q (q (q (q (q (w 0x17ea2b9c5930ae5 0x14d23b7c5fd099e 0x3fc156477188de 0x1dd60ec82108ee7) (w 0x183631981610c19 0x65a3bbc13b0425 0x4ec0ca47798276 0x1df609d820e8ef7)) (q (w 0xab23bfc4cd0969 0x76c107478184ca 0x1e160d481928f07 0x150a3c3c36d09c9) (w 0x4e41074789899a 0x1e361a684b88f17 0x83a255c4ab0905 0xdc42a2478f83b2))) (q (q (w 0x1e4e05182108f23 0x1da3cac3350821 0x9f42a1479785d2 0x182c0d285ac8f33) (w 0x1e6e1cc85088c17 0x1e760c781a70c15 0x982305c59b0c15 0x1334282479f82be)) (q (w 0xb241cf82c28f43 0xe3a3d1c3910716 0x52a3d2c3a50592 0x9b42e9414b82a2) (w 0x1ea622085048f4f 0x1eae00d801f0721 0xe3a3d6c36b0585 0x20c1c547af803e)))) (q (q (q (w 0xe7c1d282c28f63 0x1ed616883908f67 0x9123dbc3b70585 0xd9c16147b98262) (w 0x145410384e68f77 0x75c09881d48f7b 0x75e02b819283ab 0x114a3dfc1fd047d)) (q (w 0x37a3e0c51502b6 0x52c10e40df865e 0x1f1618e83868f87 0x80c15c47c7882e) (w 0x4cc09a81d30f93 0x42b985848f97 0x24401180210576 0x40405d80bd0126))) (q (q (w 0x125c24984228043 0x24610484e88047 0xd9c20940938a76 0x54c12140bb8716) (w 0xd0416140bd8572 0x15ce20d84c48577 0x104a2c2c1eb0439 0x9823e6c4170612)) (q (w 0x9e412e47cf83d6 0x161e2c3812e8fa3 0x14543e9c4cd0a65 0x105417084128fab) (w 0x1f661b6853e8faf 0x1f6e19d84a10586 0x122c2d181a50c09 0xf4c29a47dd8c16))))) (q (q (q (q (w 0x1f8622885148fbf 0x1f8e29d82090535 0x1f962b185710c8d 0xfb61f682c107dd) (w 0x130a1f7c69f0d6d 0x152415646b786e2 0xe5c20147e78aaa 0x14523f4c5530a92)) (q (w 0x1452228c4510756 0x77409747eb82b6 0x1c20eec1f90962 0x220fcc3090622) (w 0x132a258c0af0162 0xe9c34347ed83d6 0x1fbe2b8856b0cd6 0x1fc6093833d0829))) (q (q (w 0x15723f9c4eb0ab9 0x1ca23fac3f30ac6 0xe9c1c547f78a52 0x1d5e2b287568ff3) (w 0x1fee10084bf09c9 0xd2a3fec56b0559 0xafc2088413023a 0xc3c24247ff8582)) (q (w 0x20062b7855c890b 0x200e28c846f08b5 0x20161dc83b30585 0xaea3dbc3b10f6d) (w 0xbc423042bb8676 0x8041048258900f 0x11041cd85089013 0x1cc006802e9017)))) (q (q (q (w 0xb3c1c8400d80ee 0x203e0f584c4901b 0x204626681d9098d 0x11a409c3250631) (w 0x5c43e748158092 0x20661cd8402902f 0x157240dc3cd0805 0xb1c1bd481d8e82)) (q (w 0x208628e855c903f 0x1012411c1110559 0x49437a48258642 0x20a628d855c904f) (w 0xe2a415c2c7062d 0xe1a416c387003a 0x14ba417c82d05aa 0xe9c3e04831899a))) (q (q (w 0x20d61d384109067 0xde241bc3230801 0xc2c2084379858e 0x78c2624839861e) (w 0x111428a483b89b2 0x20f61b48514888b 0xf1a41fc0cf078d 0x135429f407d80fa)) (q (w 0x132c10084e89083 0xb1c34a48438986 0x13b42b385028d2b 0xe9c41745038882) (w 0x211e1e78404908b 0x10b2424c3930805 0x3441e4442d858e 0xa8c300484b8a52))))))) (q (q (q (q (q (q (w 0x1a5622086948c03 0x14fa426c39f105d 0xdac20b484f87b6 0xb3c1c34851882a) (w 0x2156093874890a7 0x182a42bc5610ab9 0xdc4049460b8552 0x1fbe2b787ee8127)) (q (w 0x1d3a134c51d04d1 0xaa43ee474f814e 0x1ace2b686b28fbb 0x1fd23acc51d0eb1) (w 0xf743ff47f58a36 0x1b2e3a086ca8fff 0x1f6a42cc2a30429 0x146c1e247db8812))) (q (q (w 0x21762b8840290b7 0xf1a42fc56d0801 0x15943a3486187e6 0x202e2b4880a8e8f) (w 0x2431c4fd0ab9 0x15ec09740018aee 0x15de2c98580825f 0x22bdc58b0b11)) (q (w 0xda43fd40018b16 0x12ae18584aa8b03 0x1d622c4c4f10d4d 0xd043ed42a5854a) (w 0x164e1fb87f68b17 0x20aa353c4ed1015 0x14942ae475985e2 0x1fde25285148fb7)))) (q (q (q (w 0x8723fdc2190db5 0xbc41e2480b802e 0xd6c04684c49057 0x219e020817490cb) (w 0x21a600280870f85 0x96c435c04101b5 0x96c0be817490db 0x22c438c26110df)) (q (w 0x1a741e34873800e 0x13ec2ae469d8a66 0x926124845e90eb 0x1572372c2670dc9) (w 0xd9c35b48778a32 0x13141b484ca8d6f 0x21ee178880290f3 0x120a43ec437070d))) (q (q (w 0x213c43fc5430312 0x22061388578909f 0x11123efc26d0fbd 0xa3415c488389ae) (w 0x221e043835a910b 0x1052444c41b0995 0x222e1f0833d023a 0x22360ec834d098d)) (q (w 0x22260ec834d1111 0x15122b9c1d90ae5 0x21bc3e7488f84fa 0xd5c1c8486f83d6) (w 0x224e16983909123 0x12ca441c3b11105 0xdac3e044b3883a 0xbc442d489586e2))))) (q (q (q (q (w 0x225e11c813690b7 0x3441e348998466 0x2276290855c9137 0x150a44fc1d9096d) (w 0x110c2c348a1850e 0x228e244882e8b0f 0x140a1bcc34f06f1 0x147c2ae48a5899e)) (q (w 0x22a6291855c914f 0x1ff2455c2f1062d 0x9e415c48ad84e6 0x129441e48af838a) (w 0x21fe43f853e907b 0x1392434c08d10d1 0x14841e248b18412 0x22d600c83909167))) (q (q (w 0x22c629f88b10a89 0x20aa45bc10b10b9 0xf9c16148b9869a 0xd341e248bb87ca) (w 0x1f661b587d8917b 0x133c29748bf9162 0xb141a683869183 0x231634883c51187)) (q (w 0xe3c1c3808706b9 0x23261a683c6918f 0xa44465c1cf0571 0xd442bd858c919b) (w 0xd4c2614351883e 0x2b41c7457b89b6 0x234626e84c4919f 0xa2409b41e383c6)))) (q (q (q (w 0xc1e183806e8513 0xe1a469c0b11125 0x133c3b348d58596 0x2366191840691af) (w 0xe3a46dc27d04b9 0x36412e48dd85a6 0x1052470c17111bf 0x23443948e38576)) (q (w 0x238c1cf841290e7 0xafc16c88c691cb 0xafc16588c691cf 0x23ae142813691d3) (w 0x1012476c2f10631 0xc8c20248ef87aa 0x23ce166838e91e3 0x7da47ac4770a7d))) (q (q (w 0xb0a0fbc21d03fa 0x237247bc3ab0742 0xed416148f98162 0xdc43de43b5877a) (w 0xdac184869291f7 0xafc22587bc8d27 0x23fe101813691fb 0x6c0a8821b0291)) (q (w 0x1512480c38f087a 0x150a481c475050a 0x7d2482c4e10502 0x241e12c825d0112) (w 0x1092484c4650a72 0xb8c3de490b891e 0x872487c2bf121b 0xf3441f491183d2)))))) (q (q (q (q (q (w 0xc0418188349227 0x114c09984e6922b 0xa4c14a8136922f 0x246e23e85449233) (w 0x131248ec4f306f1 0x1fac09b491f8a22 0x7ac0b582589243 0x2176088885c9247)) (q (w 0x20c2492c1890a85 0x7ac12d483188de 0x13640f384c6924f 0x24ae026806c9253) (w 0x21042a0828707d5 0x11e42a0492d89aa 0x24c610188ea925f 0x1f02432c8650985))) (q (q (w 0x22499c2bf09be 0x24de02f893580b6 0x96a49cc4750a81 0xb24463493b8412) (w 0x145c460493d857e 0x25e04b808e9183 0x4da386c4cf0e19 0xfaa49fc28f0516)) (q (w 0x6b42bc4941857e 0x70c37041ab8356 0xe2a4a1c27d0572 0x4da4a2c357015e) (w 0x7bc13049478396 0x1eee18187ba9293 0x20324a5c36506b9 0x22c2406c08b0106)))) (q (q (q (w 0x120a458c2c108ee 0x1af42ae494d8582 0xb241ab8386929f 0x254e367825a92a3) (w 0x164a4aac5370a29 0xedc37b495781a2 0x256e20b841512b3 0x15024aec4dd0a85)) (q (w 0x7144a3495f89ba 0x25860508210928f 0x15024b1c32b0f6d 0xca44774965830a) (w 0x15542a7853091df 0xb9c0ab845692cf 0x25a625e846a88af 0x224b5c2791131))) (q (q (w 0xe3a00dc01b010e 0x57c0c9496d85a2 0x25c61d4838e92df 0x224b9c3d10809) (w 0xe6c20349758082 0x25e6139862092ef 0xaba3b8c5190ee1 0xf74161497b834e)) (q (w 0x25fe208897d87c2 0x1512454c4f31151 0x25e42e7498187b6 0x130a4bcc3e107be) (w 0x1b924c1c36d06ca 0xd941ad4985834a 0x221e1b28886930f 0x10524c4c1e704b1))))) (q (q (q (q (w 0x70c442498b866e 0x263e0f7825a931b 0x3f2144c28d0511 0x32040c0fb0102) (w 0x57603b815d05d6 0x26460f384d90989 0x217e19183f510bd 0x264e13c8277026d)) (q (w 0x265612e808904b1 0xf224cbc0d10549 0x4242e6499985e2 0x1ed400a831e9337) (w 0x58422e499d85a2 0xb4402f831e933f 0x23ee47d85149343 0x245e3de89170f81))) (q (q (w 0x11824d1c20103e9 0x6c1c749a582be 0x252c1c7401b870e 0x130c10081f0934f) (w 0xb6c16a49a98996 0x26b61c8838b1357 0x19a24d7c1af0dc9 0xd941c749b182c2)) (q (w 0x18a24d9c2d10f6a 0x52c0fb49b19362 0x150418783ea936b 0x6a42cf49b78a86) (w 0xb9c16e838e9373 0x26f602b81949377 0x1fac10182b5047d 0x27060b0824a937f)))) (q (q (q (w 0xe441c580191355 0x11942c085409357 0x199a4e1c25d04b6 0xf7406f49c58276) (w 0x28c10949c7882e 0x258e4b1895a9393 0x12ce2a985570965 0xb5a4e5c18d026d)) (q (w 0x153415842d785b6 0x107425a49cd8ab6 0x274626a880e939f 0x7fc235825303e1) (w 0x11cc29f85410606 0x274c47b886493a7 0x135426284c3011a 0xa142a049d39306))) (q (q (w 0x1b6c0fe813708ea 0x130c04689d30fd6 0x20824e9c4d5098a 0x15c2cc49d58ac2) (w 0x18424ecc5ed13af 0x23622ffc5ff0c06 0xa9c2f346038ada 0x158427d882893b7)) (q (w 0x27164e2861693bb 0x21924efc98310c9 0x27864c186c5074e 0x17924f1c77d0bc9) (w 0x278e27d89e3054e 0x10044f2c3cf0bf9 0x185c4f3c56d0646 0x19d24f4c6130c3a)))))))) (q (q (q (q (q (q (q (w 0x278c326866713ce 0xe9c248849313d2 0x7644e989e110ca 0x123c4c18393098a) (w 0x15bc34449e1890e 0x17c427d87f493cf 0x27a62f385fd0be6 0x17924f5c04305f1)) (q (w 0x27742f949db93b6 0x1b142fb85e70bfa 0x105c07283f093bb 0x276c4ee49ed8822) (w 0x1b6c0c4825d13da 0x17fc41a89e893bb 0x634141827907e2 0xaf424989d313ba))) (q (q (w 0x123c3e082e3057e 0x4dc36d816b090e 0x130c04687eb03fa 0x27764f08515098a) (w 0x60c23589eb04b9 0xbe24f4c16b030a 0x27740c5846b0072 0x1f0415e849113d2)) (q (w 0x1b6c0b58487091e 0x2343f581fd026e 0x21944f084c50986 0x121c24787c1057e) (w 0x1bb42f349dd93c2 0x180615386008ddb 0xae411382790dd9 0x8dc1188137024a)))) (q (q (q (w 0x156c2a7840493c3 0xf442f8832313d3 0x126424685ed0bee 0x3fc08b85f10b9a) (w 0x8c409b82790572 0x276a4f0c9e1046e 0x89c37689e1044e 0x8dc118870a93c3)) (q (w 0x89c4ed89e10e17 0x15fe2bf85ea93c3 0xd7225bc34f096d 0x1ea42f949eb86ce) (w 0x27c619388ec93df 0x27ce2a0837109c9 0x14124fac54f0ee1 0x153c0f585f90ede))) (q (q (w 0x14124fbc5fb0ab2 0x17e24fcc5590a9e 0x13343b789fb898a 0x17ec22089f713f2) (w 0x26ac21685ee93fb 0x150c0c289eb033a 0x17cc2f685590a82 0x86410b874b0f42)) (q (w 0xa1412c899503d6 0x17cc2fb844113fa 0x126424b848d0046 0x17ec09b81650926) (w 0xa742ac854f0bd2 0x8ac11782210e92 0x4da216c9e10afe 0x153c3d449e182ca))))) (q (q (q (q (w 0x2a410e47a98ab2 0x156c4f849ff8286 0x131443c86d093e3 0x280e249863e9403) (w 0x1012502c41d100d 0x1ad43114a07864a 0x282610182588d6b 0xa1423a89f31205)) (q (w 0x282e142890693e7 0x1392506c36706b5 0x9c06647918f22 0xc3c2468482804f) (w 0x1b742a1854102ea 0x1ea626787a8941f 0x672504c1fd1411 0x138a508c15302a2))) (q (q (w 0xca432844e38f22 0xf442f14791864a 0x11f42a04a13879e 0x234e46989aa942b) (w 0x115235ac6cd0d69 0xa8c30846cd9376 0x1aca151c6b90c46 0x125c4d646b38736)) (q (w 0x15e42c7841e8d73 0x285e1ab89ac8af3 0xb0a0a1c1430439 0x87c09b4a1986aa) (w 0x100a50ec2251437 0x153c2834a1f9426 0xe4c2834a218ab2 0x121c24484229447)))) (q (q (q (w 0x104c3e683f0944b 0x28a626a8540944f 0x108a515c05713e1 0x12442658a2d892a) (w 0x28c60cc8a08945f 0x5bc519c30f0905 0x282451ac5430a82 0xca44234a37840e)) (q (w 0x28e6178845e908f 0x28ee15e82bf07e1 0x1f5a3aaca130ea9 0x106c22e4a139476) (w 0x28fe23785f4947b 0x28ce2a08a330a85 0x29061e683930825 0x6c40db8a31026d))) (q (q (w 0x2ca518c9db0afe 0x1dc2521c38b105a 0x153c24985f507a6 0x22522c5fd04c6) (w 0x17da523c05d00b2 0x9f42e6848d148a 0x15fc51882b904f6 0xd0c1614a3193b6)) (q (w 0x6d409b4a45867a 0x260415d41bb8376 0x15c42b285f10bfa 0xc2437b83ea9493) (w 0x17d2525c3711176 0x8bc2f3487790ee 0x17bc38784fd149b 0x294628d85fc949f)))))) (q (q (q (q (q (w 0x73409b4a538dee 0x12f42124a55838e 0x295e01580cc884b 0x12b252cc5210bf1) (w 0x292c2a24a5b8896 0x27644764a4b8a82 0x123424385e50bea 0xd0436283450642)) (q (w 0x17d2198c3310bda 0x64c0b08a5d890e 0x276414285e9053a 0xa3c2f58599034a) (w 0x297e23c83311496 0x1792530c3f911d9 0x297e52f8a63891a 0x1b142f8857112e5))) (q (q (w 0x16640838a5f066a 0x17ac14a85cd0642 0x11e41988a4b051e 0x15c4085897294bf) (w 0x297c1a386c50be2 0xa5414785cd0bd6 0x11e419083311496 0x226e294889a8663)) (q (w 0x25ce256848908a9 0x297e27082810a81 0x123450488670ed5 0x2172532ca5f08e2) (w 0x17aa533c3fd0d8a 0x12b242ec5b510ba 0x1f8429b8a6982a6 0x14ac37b8723076e)))) (q (q (q (w 0x20923f0c44d093a 0x16d42568a490222 0x8e411e81530bd6 0x11343f585370a76) (w 0x1f842f886c5079a 0x8e411e885c8a77 0x1f842f886c5079a 0x104229dc53b0726)) (q (w 0x15c441148258576 0x17ac2bf85b51047 0x8e411e822d04c6 0x229c2fa485d8a86) (w 0x17cc1bc85ec914f 0x17e41c984890916 0xde623b88f70bde 0x2172524c48d0e91))) (q (q (w 0x256a42ec53b0a22 0x223c52a82870252 0xcec23b84ad0a8a 0x21742f887b70776) (w 0x229a19dc53b089a 0x15c442ec5f909ee 0x15fc41286c50be2 0x8e411685eb0bce)) (q (w 0x121c3f584d509be 0x299409b853b0676 0x8e4374885c8677 0x1b1424387eb09aa) (w 0x8b437685e707fa 0x137c3f546e98676 0x1ba42f887e1104a 0x1f8627085148dd3))))) (q (q (q (q (w 0x173242ec6f70a85 0x4442a188bb0f02 0x16d442e85f10ae2 0x8cc11a85eb053a) (w 0x1f8422584e10406 0xcec2f486e9026e 0x17c23f0c5130dd3 0xe4c23b87b714ce)) (q (w 0x16d411985eb079a 0x13841018541046a 0x217429d813690bb 0xa74411453b8dd2) (w 0x16d42f882390bd6 0x98c23b83b50f6e 0x208e2f485430a7e 0x122c37d83790959))) (q (q (w 0x17e424485f309e6 0x21764ec819286f3 0x5841bc819f14aa 0x123424585e50e82) (w 0x13542f484870bea 0x24742f743799046 0x8e42f548238bf2 0x16d408784070ae2)) (q (w 0xcfc2cc8823075e 0x17c42f988410586 0x12843ec85ed0df6 0xb84245858b0912) (w 0xcec09b83790642 0x14ec3f086e90726 0x138410185428677 0xb0a19dc53b0676)))) (q (q (q (w 0xda43e24345868a 0x14ee24885ec86f3 0x124c2f2458b87f2 0x231c00282d48dd3) (w 0xa4c2a147e186ba 0x208e47b89868527 0x1512453c183026d 0x111c1614a65879a)) (q (w 0x29ae02180e094cf 0x29b62f4851d0bf9 0x1ccc33885690d1d 0x1f94378863a8e67) (w 0x18cc1cc85b88de3 0x29be12386ec8fcb 0x240b3821b0339 0xd2a0b3c1b1015e))) (q (q (w 0x59c02c848d00c2 0x4dc1c580af0012 0xe642f7882d043e 0xb0c1b382290bf6) (w 0x104c3e68a6f0b6a 0x28ea0b3c393082e 0x87c09b828d051e 0x6c450d421b8572)) (q (w 0xe4c20981670436 0xe642e0416794de 0xe5c337421b872a 0x16fa10dc21b0b92) (w 0x16d21cbc6590736 0x17ec2f885bf8736 0x29bc0b385c98452 0x59e14e8a6f044a))))))) (q (q (q (q (q (q (w 0x29c615f82c10695 0x86e10d83970cc5 0x20ba1cbc0af0011 0x17ea539c38705ba) (w 0x4da53ac39b0452 0x230c1e54a77827e 0xbc42ad8555062e 0x124c2f685f5064e)) (q (w 0x17bc24685f70932 0x34411485fb0732 0x49c08f85990b9a 0x59c14e85b50b92) (w 0x91c3a08a6f0726 0xe541c585ee82cf 0x59e21681668b93 0x45c2cc88ef0b99))) (q (q (w 0x1b9a461c0ff0242 0x4da477c2bd100a 0xd1c4ec4a79838a 0x8cc09b4a7b866a) (w 0x29fe24785f294fb 0xb7c0164a8189da 0x166408985f0805b 0x70c0e481369507)) (q (w 0x10541cf80de8393 0x2a1e3d98416950b 0x2a2615d8a4503a5 0x221a255c1850955) (w 0x22c4f548878702 0x2a2e54185ea93d7 0x1c32372c5650dc9 0x15843b8470d8abe)))) (q (q (q (w 0x50e05881428ee3 0x239a3acc3f90eb1 0xfe448e48e785c2 0x180e1fa8602923b) (w 0x27ca478c56d11e1 0x149c4cf49f3826a 0x1f7e28e87de933f 0x26ba46bc51f11ad)) (q (w 0xa7c35849af8ade 0x234e00a88d2951b 0x14ba3f9c55f0fe5 0x15b42ae4a8f8ac2) (w 0x2a4e2b285329523 0xf2a54ac5690559 0xfcc20243f787ee 0x2a661508192952f))) (q (q (w 0x1ac254dc569080d 0x15b44614a9d8542 0x2a7e1d5893c9187 0x23c235cc4990d71) (w 0x159c46b48f187ea 0x26162b2898491af 0x1fca546c56f1519 0xfd454847f38a2e)) (q (w 0x2a461fc87da87eb 0x215a54ac1111529 0x15bc54e48578a32 0x2a860c08482953b) (w 0x1312551c04305f5 0x22d2274c87909d2 0xc942d848b5802a 0x12343a04aa58cae))))) (q (q (q (q (w 0xb541c74aa7848e 0x2aae04584ca9553 0x29ba556c2470e81 0x1b5a14ec29d0452) (w 0x59e0b385590a9e 0x207e2ad8559103d 0x29be2f881270b31 0x17ea557c323064e)) (q (w 0x2a9c2fb829d02ce 0x1a3a0b3c4970be6 0x19b214ec67b0882 0x2a9e333864b123a) (w 0x1042558c493147d 0xafc16083670696 0x59e0b38aac9567 0x2ab62d383270c95))) (q (q (w 0x221fbc34f07ed 0x17b2030c06300c2 0x125c2f940638932 0x132626684c8956b) (w 0xe2a55bc39b1441 0x20c12d4ab986d2 0x123411489da9577 0x1d4c433825a957b)) (q (w 0x276a55fc277026a 0x2ada560c48d043e 0x16d42fd85f10ede 0x251a561cabd0bf2) (w 0x22bc50e4ac59582 0x2b1e24689db0e82 0x2b262468a1d13b5 0x964439816901b5)))) (q (q (q (w 0x28940f587ed04b6 0x2802565c54109c6 0x269412c4acd83d6 0x103c25649a58aaa) (w 0x269410c86cd0716 0x22cc1a6834f0bde 0xbc4566874b0bf2 0x122c24485ed0be6)) (q (w 0xf4c2fa855b144a 0x276c3a08acb0bfa 0x1dbc297440f8b9a 0xf4c12c81eb0bf2) (w 0x11b40c084790bfa 0x153c08f85cd081e 0x2b044ed87410aaa 0x2b2456382b5158a))) (q (q (w 0x103e55e8487091a 0x96c1a680cf10c1 0x24bc56181eb098e 0x1d042aa8a21099a) (w 0x1512366c48d13b6 0xf341e785fd08f2 0x17ec2f8839b0d9a 0x2b2420785b5157a)) (q (w 0x103e563842d056a 0x103a366c0cf0f3d 0x103e24689db044a 0x1e7e23c84e3125d) (w 0x141c282839d0b0d 0x9d613a85590a9e 0x207a1cec3e10f65 0x85c12c45878732)))))) (q (q (q (q (q (w 0x218601d881f833a 0x4da459c00501b5 0xda427349a583be 0x288620e84b889cf) (w 0x2af62ac8555139d 0x166419480ff13d1 0x173408f85f10236 0x103c2fb86ed1462)) (q (w 0x47c2f883cf0afe 0x1bb4518857f0b9a 0x1dbc2fc432987a6 0x10c06d49e98a56) (w 0x245a560c99504ba 0x12fc5214ac386e2 0x124c3b385f4958b 0x103c2fb85550a9e))) (q (q (w 0x13342bf89db0652 0x15542a7852e958f 0xd341be4ac98652 0x8c2f984c3058e) (w 0x179c2f780a3092e 0x9644ca81f50b6a 0x4dc5648165099a 0x4942ad85590466)) (q (w 0x8e420785f71562 0x1bb451889db04c6 0x27b43e84ac98afe 0xaf415f82e302ca) (w 0x125c1198453026e 0x2b241d38ac70a2a 0x103c376852b0bda 0x2b1e2bf89db0472)))) (q (q (q (w 0x1bb409b8165120d 0x12645634ac993b6 0x28c2c34ac793b6 0x16d42f385fb0bde) (w 0x17d445c84c29597 0x156c2aa84930046 0x27a44ed84990bda 0x14bc5638329099a)) (q (w 0x276c2aa854f1562 0xca42bf840f0bee 0x28c407f88f09173 0x15fc20785f70dda) (w 0x18c45c85f10652 0x124c4ed432993b6 0x27a61e987709173 0x17d4194840f0bee))) (q (q (w 0x1dc2558c57f1172 0x173408f85f1079e 0x17dc3768a311562 0x17d4194857f081e) (w 0xf5447843299172 0x22e613987708ddb 0x17da524c40f1491 0x235c2fc4ab191e2)) (q (w 0x242e485846a958f 0x116a567c1eb04b1 0x88c09b4ad185e2 0x2b5617885f495a7) (w 0x6ee20781bb0e91 0x2256bc05d0011 0x98400a80830076 0x2b660b385e9043a))))) (q (q (q (q (w 0x13342a0887b0bf9 0x7642ac8555096a 0x17cc2f685f9083a 0x125c24c82590bea) (w 0x6ec2fb81850926 0x6c42bf8acf026a 0x59c2f4818302ca 0x17ba25ac7490377)) (q (w 0xc6c00482c711a6 0xc542ad80550076 0x76425c834d103e 0x96412e89950e96) (w 0x17e42ac85550926 0x12d40b385e9159e 0x1d240b2857f064e 0x117225ac1670bd2))) (q (q (w 0x17d423785550e96 0x234e10384c48973 0x17da56dc22d15a5 0x138c2a04add8dae) (w 0x132c21c849a95bf 0x20c4398a2f043a 0x7ac43780e501b6 0x60415c888f15be)) (q (w 0x103c0b2817b02d2 0x17a413c8229043e 0x27ac2a14a2f82ce 0xb6c3d64ae18b02) (w 0x1ca23d6c38b0722 0x33c2fc855b0aaa 0x1f4457087ad0bde 0x150c12c821908fa)))) (q (q (q (w 0x4dc13c8acf15be 0x8a40b385e9043e 0x1ca610f8137145e 0x29c424a8abd0be5) (w 0x2adc2f881270822 0x133427285370f0e 0x7640c282b90e52 0x2b3c12c85f915be)) (q (w 0x10b42da85f5145e 0x9e411485fb081e 0x59c2f4821f026e 0x5ac56789f28e53) (w 0x1d742f749f384f2 0x1e1c10c8ae10716 0x133456787d104b2 0xf3444785430302))) (q (q (w 0x15642a789f30e52 0x8a42fd842d0b6a 0x17a410f813704f2 0x1d942f8472982ce) (w 0x153c23f88390ecb 0x103c21685b50ab2 0xadc01a818c945f 0x28bc47c84130012)) (q (w 0x2b3c2fc876f0bf6 0x8a40b385e904f2 0xe6c2f785f10726 0x27f42f985070732) (w 0x16d42ac854f084e 0x17ec20785f7085a 0x17e43b789950fa2 0x59c2f48279159e))))))))) (q (q (q (q (q (q (q (q (w 0x123c4f748f98452 0x17dc2ac854f11f2 0x17e43b785fb081e 0x59c2f48279159e) (w 0x153c3ae48f98452 0x28be21685b50ab2 0x28bc2f78a230715 0x8643b788f913d6)) (q (w 0x2b3c3e882590bf2 0x8a42fd85590a9e 0x23e60b385e904f2 0x17ec20d8acd158d) (w 0x155422e85f50bfa 0x11bc11481670bd2 0x103c2fb85fd0bea 0x17341ea85f093d7))) (q (q (w 0x117242ac11b10aa 0x103c2fb846f0aaa 0x1dbc13a8966945f 0x28bc20d8acd0bf2) (w 0x47c2e683d707b2 0x21542cc86b30be2 0xae42fa846f13d6 0x57c0b2817b02d6)) (q (w 0x9e439485fd11f2 0x17dc2fd813702f2 0x156c2078229043e 0x10b42da81670bd2) (w 0x2b6c50084b882f3 0x17a40af8165134a 0x8c249852b02ce 0x125c2f9848d0bee)))) (q (q (q (w 0x67213ac1790e92 0x27c42cc43d795b2 0x218402a800900ba 0x265410b81bb033a) (w 0x59c2f4825904ba 0x124c2fa848d0bee 0x85e3a484990bda 0xa0c2e683d313e9)) (q (w 0x282409b821704c6 0x124c2fb85f504ea 0x1d240b385e9091a 0x364004421782f2) (w 0x17341ecc0d704eb 0x17425a85988973 0x17dc40f88610012 0x9742f9848d0376))) (q (q (w 0x12640b284970bda 0x5e43a481e9134a 0x17a410b85fd1262 0x81c50741bb82ce) (w 0x5940b6816f026e 0x17f449881bb04b2 0x17a40bc8749042e 0x161c2f7417982ce)) (q (w 0x28400481430377 0x17a412d821d0106 0x54421685b502ce 0x125c2f9822d0bf6) (w 0x8943a484990bda 0x13344fc421782f2 0x5b410b89f7141e 0x110424981670bd2))))) (q (q (q (q (w 0x8b42fd84970be6 0x8943a4848d0bee 0xc3c3c4421782f2 0x2b3c56f848313f2) (w 0x59c2f4821713fa 0x8c24981310266 0x17ec24b85f30882 0x1d2424685f7045a)) (q (w 0x26aa10bc179044a 0x1d2c34a85ef0f1a 0x7640f582190bf2 0x15642aa83d7033a) (w 0x54c0a881670bd2 0x17cc24c85ed0926 0x17dc11685fb092e 0x5e41128749091a))) (q (q (w 0xe5e0a1839687af 0x94c10e80a10376 0x17b410b83d702da 0x17ec24b84990be6) (w 0x544112822d0e92 0x16d40b385e902f2 0x2b2c0314179885a 0x2ad40bc89db085a)) (q (w 0x276c0b288990377 0x59c2f481790afe 0x130c35b835a842f 0x90c26a80230a86) (w 0xf5c11c81ba87af 0x282412c899503ea 0xad44ed842d042e 0xca42fe857f1462)))) (q (q (q (w 0x6ee0b385e902f2 0x150c10bc3e301b5 0x22d435384bf0be2 0x125c01d85f30012) (w 0x9644ca819d03ea 0x12342fb8a0904ba 0x28c415a82b713b6 0x102c52143d78afe)) (q (w 0x17b225acab70be2 0xc2c182899d1472 0x12d4447846d0906 0x10b42da85550012) (w 0x28cc26685f50376 0x28c415a83290bfa 0x5e42bf89db091a 0x139225ac1670bd2))) (q (q (w 0x161e5198adf129a 0x17ec2c081ef0969 0x5bc519816d02be 0xca42fe842d0eb6) (w 0x276c2468a31056a 0x59c2f481790afe 0x153c08f8764896b 0x15fc21685b50ab2)) (q (w 0x59c2f481791462 0x20c04586b88d2b 0x12d412d80db000a 0x28cc266869502da) (w 0x16d40dd83d702de 0xca42fe842d0eb6 0x276c2468a31056a 0x17ec0b385e90afe)))))) (q (q (q (q (q (w 0x81c2c344b582f2 0x5bc51984b50d2b 0x16d42fd875b07ae 0xad44ed848d085a) (w 0x15fc0b385e91462 0x6ec0bc83290bfa 0xf5e07280da8377 0x26540ce85430076)) (q (w 0x2b240b287d109aa 0x6ec11c82331132 0x28c415a82b713b6 0x5e419485fd0afe) (w 0x36a0ddc1670bd2 0x150c0a680e50006 0x1f4426a8497132a 0x8cc44c8ac902ca))) (q (q (w 0x15fc51882b513b6 0x17a40bc83290bfa 0x5360dd815102ce 0x5343ad8a370485) (w 0xad42fe81bb02a2 0x276c5188329091a 0x17a421681790afe 0x20c130414d82ce)) (q (w 0x6ee38685fc82f3 0x12d62c3818515bd 0x2235cc1a90b31 0x89409b47298106) (w 0x1dbe13c82770ecb 0x17da3c4c14d0ab9 0xb1c2f6478d914a 0x17cc27d887690ab)))) (q (q (q (w 0x179c0a68489090e 0x17c42b186c50ede 0x20a2430c27d0bfa 0x1b142b18829829a) (w 0x13ec13e85fd0be2 0x21de2f9876f0bce 0x1464452c48f0be9 0x123c3b885f491f3)) (q (w 0x21842fb887707aa 0x9ec2e682630be2 0x4da430c27d0bfa 0xa0412d4877845a) (w 0x24ee49d880e929b 0x2652439c873098d 0x4ec309496782ca 0x59c127499d8c9a))) (q (q (w 0x1b1e0b386c693d7 0x27024f8c41d133d 0xa3c09b49c182ce 0x149c0b0845e93eb) (w 0x27e6178864a93ef 0x183a127c527049d 0x1d7a4fec167054e 0x1bdc209475f8a46)) (q (w 0x8cc23c8136945f 0x9f412c4a378472 0x13ec09d87829473 0x9f42a04a71854e) (w 0x143c19884ac956b 0x22640e2828f0a82 0x147c3164331946e 0x58430d45238a46))))) (q (q (q (q (w 0x15a42024a378c1e 0x4240828594956f 0x59c27b87828213 0x2af606885cc8f07) (w 0x17ca563c1670325 0x20642e246ad8d5a 0x2b26207855c9033 0x9324eac16713a9)) (q (w 0x69c155424d82ce 0x10bc26685729597 0x2342217c5050b12 0x4ec4e4457383ce) (w 0x29c055800895b3 0x2b960b3855c95c7 0xce01e80331395 0x1e763ce859b0c81))) (q (q (w 0x1a1a573c15303a1 0x742574c56f0ad6 0x556039806f02aa 0x2b3a575c1bd0571) (w 0x131a576c27902d2 0x2141c54aef83d6 0x8c234817495e3 0x2bd60e182b895e7)) (q (w 0x1ee257bc2c70635 0x61403947b9826a 0xf3407d4af98316 0x9be137888095f7) (w 0x15e20d5c1ab0b21 0x4f2268c4cf09a2 0x4f60c881930016 0x4f22bcc0d704b5)))) (q (q (q (w 0xab2097c12f0aee 0x4f6133856502ce 0x105a2bbc51d15c9 0x21e41ad4591866e) (w 0xa342ba48818996 0x1c2c08b82310572 0x211e2b088468e17 0x2012136c26d13d1)) (q (w 0xd9c1f549e98656 0x2bfe2b782b095fb 0x104a580c0df0821 0x3f2581c8e30762) (w 0x59c3af436f86de 0x10541d98a448ebf 0x13542a14b058826 0x2c260d386e4960f))) (q (q (w 0x59c0c8820d0495 0x2c2e17889f6841b 0x14741064b0d88de 0x574256420d84ce) (w 0x92e0b3824a961f 0x1edc20b4b1183b6 0x2c4e1ee83e101be 0x105420b83e10f6d)) (q (w 0x2c5e21089d2962b 0x7c22c4c13b0b11 0x136c2a14b19811a 0x2c76093898a9637) (w 0x104a58fc3930821 0xcfc1a24b218a22 0xd160268072867f 0x1502454c1671151))))))) (q (q (q (q (q (q (w 0x1982591c2070406 0x294004466189d6 0x253e0b3894e964b 0x1414284836309a5) (w 0x134e1e688f086c7 0x1bda593c7b70825 0x48c5824b298686 0x2cae02b8a98960b)) (q (w 0x2cb61ee82bb1629 0x2bd2597ca451629 0x1572598c137127e 0x13d43454b33853e) (w 0x5b446f4b3589de 0x9840be829a91bf 0x69454c4b3784b6 0x14ce28d85329673))) (q (q (w 0x19fa59dc8f10c39 0x175259ec5190a2e 0x23c433e4b3f84e6 0x12fc26089dc9683) (w 0x2d16290868c9687 0x1e442d183230b59 0x2d1628d8b448f23 0x18625a3c5610cd5)) (q (w 0x16d25a4c4fd09f2 0x13544324b4b8146 0x206e40d8544969b 0x19fa490c4d51241) (w 0x19a233fc5210a4a 0x5d44ca4b4f8a4a 0x1e442034b51800e 0x2d56292864e96a7)))) (q (q (q (w 0x1a12595c1a51655 0x15c2d04b578a3e 0x2a442fa4b598c6e 0x177c139868896b7) (w 0x2d7e01d80da96bb 0x2d8612e899501b5 0x2d8e32c85710c71 0x17825b2c73f0ab9)) (q (w 0xd125b3c5cf09e2 0x2d142ae4345838e 0x22ce00188b296d3 0x2dae15686b116b9) (w 0x2db62f082730d1d 0x2dbe001800501c1 0x63219cc3390689 0x13c07b434584c6))) (q (q (w 0xc4c0408a6a96e3 0x1836306868096e7 0x28a25bac2851245 0x1ac25bbc475052a) (w 0x7a42bc46b18ad6 0x2de606b80088af3 0x29825bdc04900dd 0x2dcc07d4b7d8642)) (q (w 0x2dfe352866696e7 0x198659a86610cc5 0x2a3a331c0a91649 0x4ec2f94a8f88de) (w 0x29fe27d8a7e964b 0x2cd628d85250d05 0x2e062b883950a11 0x4da5c1c51b0d11))))) (q (q (q (q (w 0x19425c2c28304fe 0x18525c3c64f08de 0x18565a4865b09f6 0x17d25a4c3d111e1) (w 0x13d433b4b898a4a 0xaba32dc7510cb6 0x13b42f947518542 0x17525c6c5fb1717)) (q (w 0x23436d4b8f8216 0x25c8c4c3098a 0x13d451040d581aa 0x34e06980d49443) (w 0x157206ac08b04b5 0x5ec09b4b938e3a 0x17e427b85e6972b 0x13dc2798618972f))) (q (q (w 0x2e6e28f86829733 0x1a0c33e83310d01 0x2e7e361855c973b 0x2e8609a828b1465) (w 0x17da5d1c5250d01 0x12ec1c646b98d72 0x82610484c4974b 0x1a0434789970bc1)) (q (w 0x14743164ba78c66 0x1ac03483129753 0x149c28c863480d3 0x15b42b1868880d7) (w 0x18bc0b0867c9757 0x266e4cd8598975b 0x19224dcc9b90c5d 0x197c33285d70dda)))) (q (q (q (w 0x29b42ae46ed815a 0x2ec653f85e6975f 0x19525d9c5290bd1 0x2af41524bb589de) (w 0xa962fa85e90b9a 0x9e457a4bb78bfa 0x171c08886409773 0x148429486309777)) (q (w 0x2efe08885b4977b 0x1a1a5e0c5290b71 0x170a5e1c61d09e2 0x17322dbc5b709f6) (w 0x19525e2c5b5020a 0x26625e3c5bd0736 0xe6c2ca49998a4a 0x10145e383250b5e))) (q (q (w 0x25dc2fd4bc98806 0x16cc087859692ef 0xf5432b41098212 0xc8c34d45978baa) (w 0xff42018405178e 0x1a6e08785b48b67 0x2ed43244bc78b32 0x175c4cb865c976b)) (q (w 0x1bf42c18ba709de 0x16f408285d48dfb 0x171c08285de932f 0x195c5c38534974f) (w 0x2f2e47886408a6b 0x3d407d83730139 0x2ea60358ba8813b 0x1af25e6c11b1195)))))) (q (q (q (q (q (w 0x11a44374bcf892a 0x21a404189490fda 0x2b32437c0b5000e 0x9e44914bd1944a) (w 0x2f5600a858497a7 0x1a3659e8b9b0d19 0x1ae0358ba90d05 0x2cf631585270ce5)) (q (w 0x11aa5cdc3cf11e1 0x5fc029818b05f2 0x2ea6181804680a7 0x18ca4c6c11b1319) (w 0x108a5ebc62b09da 0x8a45668bd98872 0x13b433b4bdb8b0a 0x263409b4bdd89d6))) (q (q (w 0x2f86279868a97bf 0x1a0a5f1c4f313a9 0x1a1a5f2c63502c2 0x1a3c345867917c6) (w 0x121c346468b8c66 0x2f745f0867897c7 0x2afe0ef8abe97c3 0x19d25f3cbe10ab9)) (q (w 0xb3c1c74be989e6 0x10dc2bd83c097d7 0x2fb61c5839105b6 0x24e24b2c9651465) (w 0x14a43124939851e 0x2fc6294862e97df 0xe2c1c882db0781 0x11d4271893885b7)))) (q (q (q (w 0x2ae427244e3851e 0xa3c2414ab98f0e 0xc7c45f8543060a 0x1d925f9c3830f0e) (w 0x126c5e9846903c6 0xae25fac27d159e 0x150a1ebc88f07ae 0x100a55ccab90f5a)) (q (w 0x8945ef4bf793ca 0x1a6c2cc8bdf843e 0x29d405c8bf7178a 0x2fde35285f294eb) (w 0x63c35c89d90d95 0xc8c11489768d97 0x12242fb84950bda 0x1a6c4c6859892ef))) (q (q (w 0x4dc4bb869b978a 0x25de05c821f044a 0x206e14784791035 0x206c5fcc6a70bed) (w 0x4dc34d81370736 0x29d405c821f044a 0x25dc2f982290bf6 0x1a6e2118acc8173)) (q (w 0x5ec0c0808b07ad 0x2bb456787ed04b6 0x74a1ebc27d03d6 0x1dc42fb481b830a) (w 0x2e411385b492ef 0x29d65f087888173 0x197a5fdc4f50bdd 0x175a5fec67509f2))))) (q (q (q (q (w 0x2be22ebc5db09f2 0x2be6240847f0616 0x1cea5ffc06b0ab9 0x15c32a473b851a) (w 0xc0c5514c018b5e 0x1e760c7879c9547 0x93a128c16704a1 0xfec57b424f82ce)) (q (w 0x22ae1fc88aa87f7 0x201a271c13509c5 0x21455d4af78a4a 0x1d76277875c9577) (w 0x211a49dc1df1275 0xa8434b43f387e6 0x211e2788b808d2f 0x213a3b6c51d0ed9))) (q (q (w 0x4d43cf484f87b6 0x2ace1b28ab28f3f 0x21ca5c0c4f11391 0x149c4e0487383de) (w 0x300e153877a9383 0x141a153c2a70d61 0xa8415546b18ad2 0x301614f82b08557)) (q (w 0x2882603c4ed0a11 0x5343644a218a3e 0x30260a682ac8d93 0x130a356c14d0d59) (w 0xfe44cc4c0b8842 0x213e26d884e87f3 0x3012487c2e1121d 0x644d349998ad6)))) (q (q (q (w 0x60409b49a7916a 0x15c27785a4980b 0x204a5dacbb51802 0x204e2cf862500ae) (w 0x16962d284ef0b5d 0x197c0d4c1a90d8d 0x6a43404c0d8cba 0x169460684ef0d0e)) (q (w 0x5d22d2c583176a 0x3444f54c0d82f6 0x10fe21f84ac93d7 0x17f2607c05707f5) (w 0x17e433087890a2e 0x304605c85f08a2f 0x17f242ac8550be5 0x2272414c70f1052))) (q (q (w 0x1d7244ec5f9029a 0x96c0208a0f099a 0x2d9413e81eb159e 0x17c409285b5113a) (w 0x20a42f785fb0172 0x2abc1fd489d829a 0x17cc2fb85ed13b2 0x227424784870922)) (q (w 0x2e42f785f1024e 0x236c1128c04913b 0x872557c27d15be 0x36c04183d717b2) (w 0x2b3c12d804102ea 0x16925ecc27d03d6 0x49c5ec8489092a 0x1c24330848f023e)))))))) (q (q (q (q (q (q (q (w 0x63c414889d0d7a 0x27542fb47098172 0x227627a85f89053 0x1e6a384c2290e11) (w 0x21441df479b853a 0x2b9431a43bf882e 0x242c24882f890a3 0x30561e985d09827)) (q (w 0x9d63e8899504e9 0xdbe1ee836f0825 0x238a60bc805082d 0x145a1d9c4130766) (w 0x1bfc20a45178452 0x269451c46ff8dee 0x2b7c25a8475180a 0x87c11287411833))) (q (q (w 0x19842ae818f0572 0x89415c8c19177a 0x27d43848517043e 0x1d0628b821f044a) (w 0x3066112873d026d 0x30643a04c1b843e 0x8a43848517043e 0x2b3c0bd8a1c8a2f)) (q (w 0x28ac24a86248e83 0x1b640b3862b0c5a 0x189c3f2862f0c66 0x18aa36cc1670b3e) (w 0x1b6424786d78dae 0x18cc31a862f0fca 0x1b5a36cc1670c4e 0x18cc31786d78fca)))) (q (q (q (w 0xc9c1fd47e58c4e 0x1e6e3cd85ca9457 0x157428e86650d1e 0x147441086888a3b) (w 0x1b645ff848f0fca 0x89c3a08a1b0386 0x145c11287090572 0x1b665da86c68a3b)) (q (w 0x123c2c1865d179e 0x125436c465d8d7a 0x160c32e84ef0d02 0x4dc0e186bd091e) (w 0x67c10f82250a3a 0x145c38482b90e82 0xae410f8a788a3b 0x147638482250a3a))) (q (q (w 0x160e31a8c150ee1 0x275232ec0571455 0xacc28e46d98d7a 0x18bc13185828567) (w 0x89409b828d0c5a 0x1c24159876f0f92 0x1dbc0358ae50a3a 0xa3437e45838a3a)) (q (w 0x8943e48583026e 0x147438482b30ede 0x189c36b86328567 0x1e5c00645838d7a) (w 0x1e6c332400d882e 0x1a3a332c6bd0db2 0x89c2c1866513aa 0x123c35e851d0ede))))) (q (q (q (q (w 0x15dc31745838566 0x123c35e85830d12 0xace28e876f0566 0x145c1598bd10bd1) (w 0x121c5e88bfe8a3b 0x14740b385170566 0x4dc39d86fc8a3b 0x2f44243821f0a3a)) (q (w 0x145c1598709044a 0x2b3c5ca82b88567 0x16e228ec21f04fa 0x133431386330eba) (w 0x89428e82b912ca 0x1c2415982270a2e 0x89428e8b648b07 0x59c38482b30a2e))) (q (q (w 0x70c2d245838b06 0x160c35e8137092a 0x89428e821f0572 0x27d438485170566) (w 0x160e159821f044a 0x1af42d2c52915c9 0x189c35e87e48c4f 0x123c2488bf5044e)) (q (w 0x63c15985170b06 0x1c24159821f1832 0x145e55386588567 0x124c34686610f11) (w 0x17922c1c2b30bca 0x266c2f84627892e 0x19961e688d68cb3 0x179436bc0231599)))) (q (q (q (w 0x1bf6249806a8db3 0xacc36c81670bd1 0x179437e855d0b06 0x160c35e82b30db2) (w 0x160e15985e5092e 0x1a6a36cc28d0e09 0x1a3453a469b890e 0x1bf65a28a748d1b)) (q (w 0x7ac2118abf09d1 0x1c145e98a1c8e0b 0x2b3434647098dfa 0x1a3638484930846) (w 0x18c431787a90c55 0x1ac2ae81670c6a 0x1a343458be10d1a 0x16a435986668c63))) (q (q (w 0x45c08d811f0b86 0x1ac38a881c8d17 0x942359c21f0d1a 0x1f629680d300fa) (w 0x1f42978a410a15 0x107c018858d0002 0x4bc221899f08be 0x12bc36381910016)) (q (w 0x9ac237826902c2 0x93c1e1845e8003 0x13b42ac80010ee2 0x2e4333816108de) (w 0x18ac33987150bca 0xadc35984ed0cf6 0x1a34035820b033e 0x17a2000c21f0c62)))))) (q (q (q (q (q (w 0x1ac42889d50d1a 0x1a2c2ed400b8d1a 0x176a018c4ed0fbe 0xc4315407d8fbe) (w 0x1f2018c46f09da 0xc415c8137051a 0x19ec315867308de 0x1a34000800b09da)) (q (w 0x2b92000c225043e 0x433a862f09da 0x62fd868d00d6 0x1a342f48a811051) (w 0x226a000c5fd0002 0x17c2005c24d111a 0x42fd4031823e 0x1f642b85f48003))) (q (q (w 0x1f603e84eb0bf1 0x17f4000848f029a 0x2bb400440d38bee 0x2afc05880af026e) (w 0x123c24b8bdb044a 0x17d435c86c8825f 0x1254127c9d90323 0x1f42fe4269891e)) (q (w 0x1f6247814d0bee 0xcf452287b30175 0x17942478bb68177 0x17f415285e484d7) (w 0x34c097826a867b 0x424b80010b06 0x160c097807c81a7 0x9a42f2407d8002)))) (q (q (q (w 0x9ae46a82c284d3 0x1f45ef82690001 0x17ec000849701a6 0x2f8c2078be68003) (w 0x1f600084890002 0x210a069c48b13b1 0x121c5db43c38d6e 0x1f4000869b0bca)) (q (w 0xc605c803100fb 0x89403e873b1435 0x1b1a018c0010062 0x1224018407d833e) (w 0x6000848d0002 0x2ae2018c2b30bc9 0x301451c821915c2 0x161c56f813108fa))) (q (q (w 0xace13e8abf155e 0xc415984e31439 0xf5c0ba44438002 0x104248842307af) (w 0x7ac5678bf504b6 0x110e000827d0886 0x9f4112879f1435 0x96c02083d688bf)) (q (w 0x121c0f58acf0846 0x413e844308be 0x12d40cc875287af 0x2d4c28b419984fa) (w 0x3fc10d800900ba 0x36a10dc03b12ce 0xec24c821b023e 0x2abc6028967103e))))) (q (q (q (q (w 0x89c1128adf026e 0x413e82b7043e 0x2b844d5421b87ae 0x301451c881f0432) (w 0x87c1128adf155e 0x124c13e84990332 0xae410f84b48333 0x124c13e81990436)) (q (w 0x1d920ccc00107ae 0x2b3c21188d102ca 0x12340cc849303d6 0x666000827d07ae) (w 0xf6c1c3831d0821 0x86e3c384e506d2 0x150c205893d0ded 0x2072113c49b0436))) (q (q (w 0x2e340cc873f0332 0x110e4f785fa87af 0x14a4315445f8bee 0x145e49c81368a17) (w 0x145c2668b8d08bd 0x41eb821f044a 0x1734080859887af 0xe642da41018b6a)) (q (w 0x1c1c3b2452d8bf6 0x126446c864c8b07 0x18c624c864c8b1b 0x1cfc2768ae50bd1) (w 0x124c0cc85f30bf6 0x3441fc43d787ae 0xfe42368a648d17 0x173415a8b0b01a2)))) (q (q (q (w 0x47c2fa85ed0bd2 0xf5c00084870916 0x306c60881990bca 0xf5c24683d70002) (w 0xf5e0eb85a68333 0xae425a82250a39 0xc225ac21f04fa 0x6642478bd90566)) (q (w 0xc6608811f0002 0x1a362fa86cb0bc9 0x304409382690331 0x1ae40c940318062) (w 0x2bd234dc9d904d3 0x89459846b3851e 0xc425a868c8d97 0x40cc8495091e))) (q (q (w 0xae42558544896b 0x12ae1f18291082a 0xc410f86cb0969 0x12240cc84970002) (w 0x106c35440318332 0x131c1b682da8333 0xd5c4a281ed015e 0xdb635e8b6885b7)) (q (w 0xdb225acbbf0bd5 0x4442dc436d829a 0x24ec274468d8c46 0x1aa60f588170846) (w 0x21bc365c14b0b09 0x16e21b6c36d0dae 0x59c317862b0d4e 0xdb4384cbaf0d4f))))))) (q (q (q (q (q (q (w 0x99c54a436d8d7a 0x1aa406c8a1e8e83 0xb6c2df87538012 0xc41fe86fd096a) (w 0x1c26384836d86da 0x19ec31e87410b85 0xc43848bd709da 0x24421b6c36d0d4e)) (q (w 0x170e052814b8296 0x242e680d90d51 0x1d4a353c5eb0216 0x108c24886ed072a) (w 0x2435480d91102 0x1b2c2e180ad0d4e 0xc437e81eb0dae 0x29b45fb436d86da))) (q (q (w 0x18f21b6c36d029a 0x108c44045c38d4a 0x237c2bc80088d4f 0x284409b4579850e) (w 0x98414082850076 0x1b5e0f5816d159e 0x2447081690b0d 0x96c0f481df03d6)) (q (w 0x17aa376c28704ba 0x2a742f246fd8062 0x7a400447098dfa 0x7ac440474184b6) (w 0xdb437685cc8ea7 0x12e437e87090216 0x17dc37e87090216 0x1bb628f867c8973)))) (q (q (q (w 0x1cfa37ecbb30d49 0x1bf42f947098922 0x2fba25cc4b9029a 0x1cfc20383230922) (w 0x9460ec82508dfb 0x19fa2e4c3930b91 0x2f842ae875d8926 0x1dbe0b6826103d6)) (q (w 0xac40fd81ab06c5 0x7dc2578505055a 0x6ae22084310272 0x280a0fbcb8d0ab9) (w 0x1cfa0fdc6230a4e 0xb140d543638926 0x142c5e080ad071e 0xe6c2f78551000e))) (q (q (w 0x6ae37e8393072a 0xc43b781f703f6 0x12e40a6836d0a56 0xe6e191863083ef) (w 0x1a942ed83d1156e 0x1b4c039443181b2 0x16a424c811505aa 0xac406e819f035e)) (q (w 0x1a642f780ad071e 0xe6c54d8393072a 0xc421885c30d4a 0xd425c814d07fa) (w 0x131a0fbc1f70076 0x1b5c3ae439b86a6 0x10c40d581fb0863 0x14ac0a684b903ee))))) (q (q (q (q (w 0x24420d5c03106da 0x4fc2ae86bb015e 0x1d044a68285026e 0x18aa0fbc00903d2) (w 0x31c04741fb929e 0x7b41ab894505b6 0x7ec057855d17ba 0x7dc352800907fa)) (q (w 0x6ac25c814d06da 0x5bc0f4826083ef 0x21c53b891083f7 0x147c32145278fda) (w 0x14a431145c38c7e 0xe542208c068c63 0xa1453b46998bde 0x7a43a08911129a))) (q (q (w 0x19da35dc363015e 0x19cc142851f0a4e 0x7ec3a0894d0846 0x124c59e451f83d2) (w 0x2435d86990a3e 0x6ac25c836d03ee 0x20c2e4858c83ef 0x1a940fb80090116)) (q (w 0x147e0a684b90356 0x22c3ae80230fd9 0x8740cc84ca8b1b 0x142c2a88441177a) (w 0x224041808b0b1a 0x6ac0fb851f0012 0x42c2e640838972 0x6ae2bc81998bd6)))) (q (q (q (w 0xd8a0fbc14d17ed 0xc404181f70356 0x2fc2041c4b906da 0x16345f841ab8862) (w 0x1ba0d5c1ab0012 0x1a9433a41f78056 0x1bb21b1c14d0106 0x9840f586850926)) (q (w 0x2d5a218cbf102da 0xa14211867d0a4e 0x243a081fb0502 0xdb41b1843117e2) (w 0xd8a0fdc0830972 0x12e41b681fb0356 0xb52041c5fb0106 0xd9455441ab85b2))) (q (q (w 0x7ee4d6835d057e 0xd8e0f688690995 0x221b6c4870e7d 0x12343e144318d52) (w 0x142e0448aaa8973 0x147e08981110b29 0x149e2fa83f90bd9 0x190c31f8a050c6d)) (q (w 0x16364d785988af3 0xb4437d45958bee 0x1d0c05883a7071e 0x47c25545c98d8a) (w 0x19de54e85f68957 0x1a662ab854d15b9 0xe4c2f985c90bf6 0x1d0c05882d1071e)))))) (q (q (q (q (q (w 0xd743da42d18df6 0x269a2e4c0051366 0x3fc54e46a9800a 0x1bb624586fa8d77) (w 0x125437d42d185a2 0x272a168c2d10dfb 0xe402282b7044a 0x2b9c0ac80708e83)) (q (w 0x1d0409487b9048a 0xca3a0c03f0072 0x16c09482b7044a 0xf8c29b8741063e) (w 0x78c37984110126 0x1bec05686c50e42 0xb443a180af0012 0x7540c688768067))) (q (q (w 0x11fc1f880ef023a 0x75648a80450072 0x3bc23f822d0d81 0xc7c02d812907c2) (w 0x88c20b822903aa 0x37c01986d1106a 0x132c43c8887070a 0x1bec05686c5098a)) (q (w 0xb443a180af0012 0x2a742f540338846 0x126410c803283ab 0xe6a019c6fb0922) (w 0x162c21141e389b6 0x1b1408f82a48737 0x135c41942a58bca 0x133428185fa8d83)))) (q (q (q (w 0x131c3a0c393074e 0x1b140f68357128a 0x6460c885e48ebb 0x126402a805b0d96) (w 0xb0c179837f063e 0x2436287a506a6 0xcc2f985f70eba 0x10423aec2d10e86)) (q (w 0xcf23b7c6c50dee 0x25fc16884990d96 0x1b143d2875d0ede 0xe2a19ec7430066) (w 0xcf426186c50e82 0xcc2f985f70922 0xd4c3d1433d8e86 0xcf23a0c32b01be))) (q (q (w 0x1d0c01987410736 0xd5c26540338d8a 0xcc37d433d83da 0x17cc3c685f88067) (w 0x1d7624c89b48737 0x14fc3d1847d0ec9 0x126410f821b10d2 0x2bc3d286f70066)) (q (w 0x1e3636287430df6 0xe2c1cf86bb0dfd 0x17943e1886903c2 0x2bc3d282d10932) (w 0x1e8a0f0c6c50df6 0x17aa37fc7a51432 0x17dc019878d03c2 0x1bfc19588350e86))))) (q (q (q (q (w 0x2405787a50dee 0x1d0c16886c50df6 0x52c15281d483c3 0x126407f82d10bca) (w 0x2bc37f832b082a 0xe6a0eac6c50df6 0x7542fe42a58726 0x2eda0eac5f70e86)) (q (w 0xf8424c85e50296 0x1bec36286ff03aa 0x7843a180af05a2 0x7562c582d10012) (w 0x6420f0c34d0965 0x2fcc02a812911b6 0x87c06e875d02e6 0x17ac58e811f0566))) (q (q (w 0x11f420a80ff153a 0xe7c3d988bf01be 0x1c01982d10752 0x12642f285f703aa) (w 0x5ce36287430df6 0x86c14784830a7d 0x1264019821f044e 0x166c4e641918d8a)) (q (w 0xcdc19581910bd6 0x5cc379841101fe 0x1d0c37d84990bee 0xe9449e41738d8a) (w 0x64437b81728323 0x1b1401987430df6 0x17ec01982a482e7 0xe1a0eac1730bfa)))) (q (q (q (w 0x17e418e84cf03c2 0x75436284110df6 0x17cc2fd80330e86 0x7562fa81730bfa) (w 0x5cc0ea86650bf9 0xcc2fc85f70bf6 0x37c3b741738bea 0x20d20eac6c51266)) (q (w 0x245c1b883690f8a 0x5cc1d3883303aa 0x1b143a186fb0322 0xce37d84910066) (w 0xca0b9c90f0695 0x2242019c6fb0916 0x78621380090962 0xce37d84950065))) (q (q (w 0xe9c3d9830b117d 0x89e01985e68437 0x155c2a68a230f29 0x17ec26786fb0d8a) (w 0x2c7c1cd42a58bf2 0x1bec36282a5092a 0x12544f742a58bf6 0x153415283350bee)) (q (w 0x133c37d86c50aae 0xa962fe85f90bf6 0x243c37e83790f81 0x1b143a183a701be) (w 0xe9c41a87950df6 0x1bec3a186c5054a 0x17cc2458698854b 0x1bec2088393092a)))))))))) (q (q (q (q (w 0x1b1441a85fb0d8a 0x1e8443f42b38e86 0xa9419585570a9a 0x17ec24a85f30882) (w 0x1b1415983350bee 0x1bf40ea42d18df6 0xcbc19587b305a2 0x1bec3a182b3066a)) (q (w 0x1bec24886c5054a 0xa965a585ee83ab 0x84428281d90991 0x11042ab855b0a9a) (w 0x17cc21186c10bf6 0x1ecc1a980a110a6 0xcac06f87410bee 0x1b141598335065e))) (q (q (w 0x7543a182270df6 0x17da0eac6fb0922 0xf342fa86ed11ae 0x1bdc2fe85f90bf6) (w 0x7543a186fb0322 0x64637d84910d8a 0x1412159c2c90ded 0x1312168c5570a9a)) (q (w 0x156c16884cd0f1e 0x17ec22081910aae 0x17942fb82270276 0x125424c85f30846) (w 0x1bec24886fb0dda 0x89e56187c08323 0x12542fb88310f81 0x154c2a685f50916)))) (q (q (w 0x1d0c1d386fb079a 0x75437b85fd0322 0xb4637d84910d8a 0x5418f849105f5) (w 0x1e9406180b30006 0xaf4164893d12a2 0x1bec019841705a2 0x1d0c3628191074e)) (w 0x67 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298276011972355948638),(5,4949509619025806178752932538982426),(6,557135888315051691075982991500),(13,972895730300936330),(16,26599172067239180261007370),(17,1859759),(19,65289410570967669760229511),(22,896308694488260742),(24,1116998822741934174),(25,1704031),(41,71032730758517422262689930),(48,113811198722191),(49,1433678),(52,71334740848004539675189385),(53,138554170097787),(62,797195961876471822),(64,8117414157133615882380),(65,614090803521052000414520320094),(72,1135043461982617789),(73,136355885326525),(75,64383048328715367900954771),(78,465519862336850895076083253388),(92,869295341987176542),(93,8302003221998886633617),(94,74960522106096258303393944),(105,132500815208463),(106,950362888019001491),(110,12483526811),(111,123709286916303),(115,121508115734677),(128,85772108693537),(132,702645114417979425),(151,76171292793791185224687799),(158,68723839295520),(161,968374537145409671),(162,1040432131183337622),(165,69520134534379144305860742),(166,63),(170,4868293345967603203088656224075916),(174,70427603630808318149271692),(179,516155),(185,623997044361407779714067169424),(188,842270998262898835),(200,2031711),(204,105563586043937),(212,4169446078257234583566),(213,1035942827086372998),(221,1134973634269118524),(228,106114953126033),(234,1802335),(235,2914864813214439653393),(238,37178785752499914044407826),(240,70730536237648054674604166),(241,1139544310817661106),(251,62871558931738411075223692),(252,8154384215269987958920),(253,73148498557346151113310342),(260,1094498966950027442),(262,309520977762821076142776508458),(267,9335065932719629418634),(269,76473487328187847724949713),(275,623997044361407791259945992392),(292,36876222476891957244682267),(293,549472143847866410),(294,549472143847866394),(295,8855491110955570561071),(296,806211407468380186),(308,8855085707814941048846),(309,8523368657785053659340),(310,563012083009413149),(311,1842040971433844776),(314,58337607614445821954859142),(324,106115557032093),(329,1139544860908757149),(334,9298276032309361516649),(337,105565600006207),(338,117657945169943),(339,4464621008333423632416),(341,576496490458251311),(345,9335065932723656450247),(349,132506252378321),(363,1035947225669755014),(365,74962366942651357987012755),(387,62871706699349633019265160),(404,12214837311),(408,139104932995265),(409,116562259992721),(412,72845418363038630533013646),(413,139104932995244),(414,1094498968694874259),(415,132505379938449),(418,8707655931444491026493),(424,34458149440711615975153682),(433,8966153571994233585811),(438,16174760059),(439,8301994203254759858316),(459,7932924208295196156042),(462,1013431426757615773),(473,1085491220019675289),(474,136903761952921),(479,74961702814824861019668632),(481,9298276039463033086162),(491,554640662471487170415975325738),(492,102814874558598),(502,138553499295900),(503,968386083359498375),(505,563012082338103313),(506,4501537040870077489214),(507,549502382296875034),(508,58830046748698),(509,463918595744325646),(519,16174817343),(530,134705611301043),(534,1253439),(535,4928942482911772913744474685235238),(536,5111781311830436381587432015020166),(543,1085497266528452713),(545,9150620958850896789617),(546,1121530463808970968),(552,1121530462063894697),(555,1117024664621359281),(559,9150666050922934616180),(578,1135037413930541228),(597,1139539363686260893),(600,118209782145162),(602,105563317608481),(603,4501537042520552955954),(604,8892366572059559641222),(616,37783396502000237560561704),(617,995357646566055968),(625,9335169527061300125869),(627,1135041812513841332),(628,9298276039463032750258),(641,544999334170386520),(645,133605830647955),(651,9335151508811681267880),(654,76473524077542662844252320),(655,684626314707607585),(657,128655343706227),(659,128656685629466),(662,136349643120727),(665,576529479565541436),(666,5111761502068839011908662646652988),(669,1925198),(697,1139544311555645621),(698,106114953085081),(699,576529479699775547),(700,599233708775494825431808868394),(701,1139544311555875029),(702,9334921794992907550880),(703,12886392895),(704,136355885244595),(705,9334921796642510594208),(706,1094477526070509718),(707,626472622208523650349258932396),(708,4464575972337149952047),(710,5313225305308541706272),(712,1013428677307007121),(713,517964540521439258),(714,8855085742450765422624),(715,9298086840441269624910),(722,70376663793723),(729,5030631855189759344536765025976352),(731,1035927980054863896),(735,83571004678233),(737,1089999765570019392),(740,1089989321216409735),(747,1035945572509343772),(767,105565331505215),(768,102266258841655),(769,508960090113040416),(771,8264925050529462878257),(773,1080959577744744497),(774,9150639005139001606187),(778,126458199982199),(787,1892398),(792,105565599522880),(802,136354475802753),(812,123155772473377),(813,133056343752823),(814,4169428079254035619857),(816,136355683942519),(817,100615582834826),(827,131945757794336),(831,16242262139),(837,481935742965604381),(838,7084387477404552478753),(840,508960089509019718),(841,14832836817),(842,626472622319213125292392939692),(843,576496489585704977),(845,8855364976072821432362),(846,3793251341227086427845493579808850),(847,119311441690777),(848,8855473062466563088465),(849,131951059804241),(850,4722915988551550877758),(851,8966171588593846730898),(852,1089989317391147143),(853,71334740879533037279838348),(854,1035858154086588458),(855,770149624362426406),(856,545000433883291736),(857,1139516820207960209),(858,105565599940671),(859,133605831188693),(860,131951059410991),(861,88518269870127),(862,136354878636151),(863,136353804632183),(864,616567590663134072626495529160),(865,136354878374007),(866,1835103),(867,481917598943272974),(868,837728357784608782),(869,73450729886136376067539078),(870,102816282927131),(871,1094477525801844870),(872,138555110105300),(873,118211527385238),(874,544997684231585830),(875,9335146978823103701131),(876,869290946961080477),(877,102266796662930),(878,139104596893867),(879,4722929468561355661344),(880,12953419929),(881,1085491219751624864),(882,562985691509030944),(883,1085491219751575712),(884,1925166),(885,15033958529),(887,1008911882130563130),(888,138553499058305),(889,1139534415280070816),(890,1139534414675706009),(891,139103322218696),(892,1139531664957218976),(893,1687647),(896,1117005969500332110),(897,14362787959),(898,5111781311830584149200305441398958),(899,1139516820342284448),(900,13893058683),(901,106114617417881),(902,563016481593065532),(903,16644751479),(904,16643973175),(905,16644489335),(906,106114953126063),(907,1139516821147631770),(908,842269349062525062),(909,1117025761380720704),(910,1116998272918937664),(911,1117015865104982112),(912,1139547611231699122),(913,1013431426219999344),(914,136352327803005),(915,16644571265),(916,85222285721734),(917,1117010363989803073),(918,9298172437973059895374),(919,1139547611231748312),(920,136352327802993),(921,138555109933185),(922,16644833409),(923,136355549806721),(924,1117015865105063990),(925,1085473624679514269),(926,1139543209829310624),(927,15704998011),(929,1753183),(930,1134992872366907451),(931,4612217506411644985406),(932,12886327359),(933,133056611278947),(934,1117019166458519654),(935,118211795427475),(936,4722659249833994739744),(937,8966135550998922846354),(938,138553498763357),(939,562985691710226461),(940,481941790816600143),(941,136351657074840),(943,517946946456313882),(944,6494024117452704669832),(945,136352328237229),(946,106115154477228),(947,38690238463189494776291420),(948,7969930299079226892424),(949,12550840474),(950,4722929492202868924445),(952,563012083009683516),(953,725149913113411644),(954,806209208646557718),(955,4353895506245625176086),(956,3800308532600788828174),(957,3800308532600855977998),(958,4353895506245625200687),(959,9039454100151123853362),(960,4722659250934244442141),(961,63225878470694),(962,4169243409676597600270),(963,1117027414004408500),(964,70376932425822),(965,752166013118111794),(968,1080977169931051089),(969,4353823448651587272729),(970,1085491220020134095),(972,1139544860908855483),(974,1080969473349263407),(975,9335169527061702738093),(978,1013428127551529110),(979,7084252354570109820987),(981,118211594215559),(982,995413729243398294),(983,972895728220422279),(984,972895731106144403),(985,123709622509772),(987,136904298930380),(988,136352328163480),(989,121510196502728),(990,9298280542513307254996),(991,864791196027125912),(992,9187577558973267247304),(993,8486326530506415587462),(995,8302007728900404797600),(996,106115020226720),(997,8855306449626147848336),(998,123709555318944),(999,1094477526070542490),(1000,869297544030929050),(1001,9039481125597648486460),(1002,616564265231226994714391314492),(1003,123709823721632),(1004,139104060383445),(1005,576525630670880830),(1006,783705505234690097),(1007,576529479028400157),(1008,599232500218713724553526886600),(1009,9039899997201130422428),(1011,67624327675936),(1012,4538335941879778246681),(1013,136905573990569),(1014,1094498968359362743),(1015,1080983222009995329),(1016,1013430876196315281),(1017,563016481593081918),(1018,68727396376638),(1019,1121530463808848081),(1020,1121520016703504534),(1021,102266595106962),(1022,544971293200973856),(1023,8855450584058294812829),(1024,4501537040869876047934),(1025,563012083009732682),(1026,123709622419609),(1027,549497984988602410),(1028,134702725243050),(1029,824256598411174023),(1030,1040449725315375251),(1031,1099011914909311159),(1032,133604756594739),(1033,510087516549287947589281857583),(1034,61057026490673648194666635),(1035,8966176068551893532811),(1036,4746460219716524451976090560987168),(1037,8855504605810728960144),(1039,56826413428426639160983694),(1041,1121515618388508818),(1042,1085491220020134100),(1043,1139534414675976345),(1045,4501487490828480430159),(1046,118761685926023),(1047,8486475169637500305608),(1048,74051429380895937810751580),(1049,75264635363109005894017224),(1050,1121520017039089872),(1051,38689795628729639025442895),(1052,130307229155533),(1053,1121529913046130869),(1054,9187564034979104710865),(1055,698125018760708178),(1056,1139547611231781084),(1057,9298276039463033012434),(1058,75264118786712700272099528),(1059,4464580493531110973495),(1060,8006463442074871758880),(1061,423388947474243613),(1062,69521536631065378811396296),(1063,76473524289237686672859340),(1065,1040450275608510671),(1066,126457662332999),(1067,4612217505313006010430),(1068,4353697344013394558998),(1069,4612167955270737739855),(1070,7600707110802758688810),(1071,508960090381549647),(1072,123158255870139),(1073,4722915973707069898807),(1074,1099011914909532372),(1075,1053937981860438171),(1077,94018714427538),(1078,6936818042713121456274),(1080,8633918497494601515146),(1081,9003105611335123452051),(1082,4722915978655341985847),(1083,136901480054956),(1084,133605831123122),(1085,563012083009732687),(1086,1040456322989613266),(1087,9335151511563212128460),(1088,1094498968627724434),(1089,9187573055923462873301),(1090,869291496716894365),(1091,14564352151),(1092,133597307232307),(1093,123708816728209),(1095,1139540462862344379),(1097,1040449725516660871),(1098,9187559539076595622088),(1099,136902151143596),(1100,16711688364),(1101,423388948011114525),(1102,16241320023),(1103,6604483882421530288210),(1104,1139544860908806301),(1105,8892303539259110441160),(1106,1892458),(1107,103915929870504),(1108,576523981135003707),(1109,58829241442374),(1110,4612230989720588648477),(1111,1085473625619144864),(1112,9335169527061703000269),(1113,10470252679),(1114,118211594018951),(1115,3579091739248066830365),(1116,4612194984015327404061),(1117,139103053611165),(1118,950326597893455946),(1120,4722929499351238410332),(1121,58336611337117062203711582),(1122,4381532825482060424398508164505674),(1123,1089989871509602502),(1124,950326597893455898),(1125,1085473625686147217),(1126,9335137974920840192145),(1127,972895730301067417),(1129,133605830860978),(1133,1139516821147566234),(1134,1040450275608019079),(1135,846779546028187787),(1136,1058449279075721355),(1137,1085491220020101280),(1138,1085491220020125856),(1139,133055337078985),(1140,1089998117913944265),(1141,1139514622124392616),(1142,481936842544504846),(1143,1085491218744606873),(1144,508960090381475872),(1145,972895730502123655),(1146,1139544862318362829),(1147,136903762043084),(1148,15503171707),(1149,9298280542513307295960),(1150,9298280542513911234761),(1151,12684984488),(1152,70126220951342823417364654),(1153,1139539913106481325),(1154,1139547609687875765),(1155,8929070911221921120426),(1156,626471715514145429128184512692),(1157,1090000867967975594),(1158,76171514204260216671445193),(1161,995380737988083794),(1164,139100905865373),(1165,1139531665762648237),(1166,517970587902730319),(1167,1121529913046409394),(1168,9335174031209408135340),(1169,8966176069101918019757),(1170,1139544862049927341),(1171,1094478076094898330),(1172,1121529911972421813),(1173,53199119357155448965939336),(1174,626472924476854022259514900667),(1175,1139544862318100653),(1176,139100906021032),(1177,9335174029561080512725),(1178,932325396946477190),(1179,113809252556943),(1180,1139544861915488429),(1183,139101174472872),(1184,1008927826257715356),(1185,9334921798840191492241),(1186,1094493471136735379),(1187,132504104632497),(1188,1094477525197996179),(1189,133055471313042),(1190,1139513522210095258),(1192,8966090515553747280019),(1193,8965964399367460831366),(1194,9335174027911947329752),(1195,517964540521439261),(1196,1139547610023698649),(1197,1139547610023592096),(1198,1139544311153000629),(1199,1139544312226742453),(1200,680108419080183858),(1201,9335174021313870815392),(1202,9335151511563211866289),(1203,846779546028318867),(1204,74055672631994578025996458),(1205,136902151217339),(1206,972895730904776839),(1207,770149624362426382),(1208,1013428126947156118),(1209,74962293209714411527602344),(1210,94018647244934),(1211,1080932637227057212),(1212,68010231737541454230691894),(1213,38689795484596856615723040),(1214,123709890822301),(1216,1139540463198052540),(1217,133605831155925),(1218,4611978784841914384401),(1219,119311374639250),(1220,1094478076094881962),(1221,1013430876330262673),(1222,106114483200145),(1223,1094478076094660755),(1224,1121529913046163637),(1225,106115557187752),(1226,103366643761299),(1227,7600761203479598972961),(1228,544971292731113504),(1229,85771571437601),(1230,8486430115490425069607),(1232,7933036814230610911367),(1233,1103514961828012178),(1234,842273747646120104),(1236,8966135548799832473746),(1238,8486470663288824971398),(1239,4612194960923368357905),(1240,8634085135073625366571),(1241,968391031765778567),(1243,9335151502765642449052),(1244,8855274904080005603375),(1245,128107534688406),(1246,2914864813214439620625),(1247,75264635255000071962632344),(1248,481918149437308975),(1249,76473708734147778764562586),(1250,8486511180284925698087),(1251,8302030247448095752349),(1252,4353823448651587174425),(1255,36876591452328371157786674),(1256,9335174031210079281335),(1257,9335174031210683580598),(1258,563014832191422523),(1259,79170139185167),(1260,113259361722383),(1261,12215238719),(1262,9187577560622870315190),(1263,1099011914909556950),(1264,842272098110234792),(1265,95664424280114),(1266,16912228445),(1267,1135039056150757441),(1268,1013429227197423769),(1269,549472143847800861),(1270,76170628643448889009602715),(1272,4243237584543737667631),(1273,76473708734137883092770989),(1275,486447588594638895),(1276,1008919573410086987),(1277,134155586650226),(1278,102266795712559),(1279,824256600088977543),(1280,1135043461848514738),(1283,38689205319407381053177873),(1284,12550840490),(1285,76473487157030168680571050),(1286,121510397894802),(1287,9335151508261589835914),(1289,1135030814645682332),(1290,1139544859902181549),(1291,73450730012249808406995078),(1293,106115154411688),(1294,12953510060),(1296,4243233078744013488178),(1298,1974499),(1299,9298172441827256565916),(1300,1139547611231781052),(1302,15705333967),(1303,1139534415280013472),(1304,102816552321087),(1305,9335151511563211866284),(1306,626471413208682846405227020459),(1307,8633913996085943459883),(1308,1139516821147631786),(1309,138553297805468),(1310,1022384192871030826),(1311,128651249983597),(1313,7969961829223346929810),(1314,123709286916241),(1315,96217066512527),(1316,1974335),(1317,1139540462124204220),(1318,16711360566),(1319,14362550391),(1320,2064507),(1321,123709890822267),(1322,132503232192657),(1323,65289410570967669760229521),(1324,1982587),(1325,9187564045973885362352),(1326,1974378),(1327,1139547610761617589),(1328,58829241442318),(1329,1974318),(1331,1121524415823773900),(1332,1085497268139327657),(1333,111612913737874),(1334,16912957563),(1335,106113677393936),(1336,517970585956311087),(1337,8597218685024632193230),(1340,1085473625149415592),(1341,1085491219280551951),(1342,136902151078056),(1343,15771557943),(1345,123154966519841),(1346,8302025744398761451680),(1347,1013428127618662560),(1348,68009899714159784504950952),(1349,123158188392481),(1350,508942495712141344),(1351,4612235521361185693788),(1352,576525630670757950),(1353,4612235521359776063548),(1355,576514084792041504),(1356,292760367212609550),(1357,4464548966684519170080),(1358,62126769430560),(1359,1121529362552316105),(1360,1080994218401956011),(1361,128657693171867),(1362,9298086833846011830353),(1366,8265069165717538734161),(1368,1080917243057528864),(1369,8855450582408893153424),(1370,1139544861982597307),(1373,103366643605651),(1374,10469466139),(1376,914334090999971996),(1378,606664069463339737252917084306),(1379,265738769448386574),(1380,8892199908633018810462),(1381,4722875425365827223599),(1382,9298276039463032807607),(1383,1094478076094898346),(1384,549498535348551759),(1385,136901479989416),(1386,15704121419),(1387,788210208870621322),(1388,35667112099758000954531865),(1389,16711606444),(1391,9335169527061367193780),(1393,118207768879242),(1394,576527830432333883),(1395,1080969475564880044),(1396,136355549028417),(1397,869298093920878737),(1399,1099011913835569335),(1400,972895731106341011),(1401,124806113878154),(1403,58830449401898),(1404,76171182140358783877128334),(1405,6936696433977169379421),(1406,1008927826727501980),(1407,508942496181911584),(1408,1013430876934668495),(1409,1121528813467697312),(1410,123709823328401),(1411,1139547611231649980),(1412,4612194960923368480800),(1413,486447588930183215),(1414,4612194984014454939695),(1415,596758433233548811791408177292),(1416,4501523500931586908202),(1417,9187491980133442781341),(1418,1121520016233332893),(1419,9335174031210683621558),(1420,950361788171845811),(1421,1139544311153205436),(1424,1121531012490952864),(1425,16980476085),(1426,126447528566823),(1427,1121520017038999712),(1428,1139534415615631505),(1429,355820107844632593),(1430,9187564039927443488925),(1431,9187491975182486315153),(1433,4722915986901679218743),(1434,16913350779),(1435,76169411027718040785748122),(1436,292759817121046542),(1437,72542264228620327451017248),(1439,7600761188634916823101),(1440,72544182730539139542409248),(1441,9187573052623585460403),(1443,1080987064529297504),(1444,508960089508675613),(1446,9335174031210079502548),(1447,128657893843040),(1448,8633923006042031358099),(1450,128656685883470),(1452,7600923328665922953231),(1453,1053912689468366910),(1454,9298239962829606625341),(1455,85772310036623),(1456,846779545692635274),(1457,1008923977161121878),(1459,1116992773615968284),(1461,623994321104969183787613544480),(1462,9298275991627162460221),(1463,12483518599),(1464,66498483964537087903039633),(1465,4787193422950786419182440184782988),(1466,9335147005211651268781),(1467,9335174031210683146397),(1468,842259452384067718),(1469,62870046285209169762017416),(1470,114906146398222),(1471,569520122640089334238461804606),(1472,4464503913093844484121),(1473,138554572234864),(1474,103916399558813),(1475,8855491110951476633678),(1476,1917051),(1477,15436030071),(1478,16644882551),(1479,7600761173241754034209),(1480,1099011914909302966),(1481,614076294640081489209449775166),(1482,98967926169768),(1483,16241836151),(1484,126456051982451),(1485,563012082338488352),(1486,8633945489401927565418),(1487,74961887138106424339185726),(1488,9335151511563211907253),(1489,136355146326136),(1490,74055672591451736891768982),(1491,8855139800492855271457),(1492,66800715464475091397607563),(1493,138554572284001),(1494,8855491099955487432747),(1496,15772074103),(1497,1523835),(1499,1135035761441341487),(1500,869297544030847121),(1501,8855301930079440609313),(1502,16241868923),(1503,83569393803297),(1505,1117024661198004336),(1506,85772108308513),(1507,83572548182049),(1508,5030547658946294225975398674169888),(1509,72542633163501801642131488),(1510,1085473625686122641),(1514,8965959893569615552647),(1515,1117019163908300858),(1520,136355684073591),(1522,9298212957725321977899),(1524,1080990362393010288),(1525,1040450275608486038),(1526,5132063721434125112150308842307734),(1530,5132051341127000919071551087108270),(1532,1080930437935407129),(1533,14362271859),(1534,1080990368768385136),(1536,9150512881256066572303),(1537,463901001410535438),(1538,130304208887976),(1540,70373106745376),(1541,1099011915513651410),(1542,1053939631262097546),(1543,3800421136337515962385),(1545,8929287110393790283914),(1547,1013424279059169433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573844,get4 s2573844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c1b888530f81 0xcc19a832f01be 0x1d0c37d8191074e 0x6a2019c6c503aa) (w 0x162433a419180ae 0xb341c441a98c3a 0x1fac3df84c483ab 0x18bc45c863485a3)) (q (w 0x2c1a17dc5d10c5a 0x20ca195c4d5137e 0xe9c1b3837110a6 0xe2616c838686f3) (w 0xaaa1cdc1710011 0x12fc4ee447d84c6 0x132647386f68967 0x1572282c4f10c35))) (q (q (w 0x157c344454d8066 0xcc1e345538ace 0x6400a838e8aaf 0x173413685f68ab7) (w 0x27642f2426d8bea 0x162e55e83f88b13 0x19962f6859b8bea 0x1a662af85610d0d)) (q (w 0x17b2362c9af0bd5 0x13c454846ed96b6 0x1bf65c686ec8df7 0x1bfe32a84ed0c99) (w 0x1d0630884fb0c79 0x2a423a1c0331055 0x2f1c2f8475d89f6 0x1b7e0b386de8edf)))) (q (q (q (w 0x1e3632b813d0c6d 0x25f42de81030ba9 0x192c31b83a9074a 0x1e5e019884a8f1f) (w 0x1d023cdc03313a9 0x100a3a0c5b70222 0x99c4bb47a18066 0x215a3d1c5f50bd6)) (q (w 0x1ea632a861309e2 0xc4282c5050d01 0x9241fc47b58066 0xcc2bb424985e2) (w 0x1efe5b38a908aef 0x15da3e2c89b0bb9 0x162c340855f0f6a 0x1224464882e8b17))) (q (q (w 0x28ec1238a6d157a 0x1b923dac033079a 0x1b9632b86370fba 0x17ac0b08b2b0b31) (w 0x18fc4c285aa8fbb 0x69456347dd8fba 0x1f743238be50b62 0x47c08e89d90dca)) (q (w 0x123420b85e501fe 0x121c1ee82470576 0xafc1f446e58f6a 0x22241e247b5857a) (w 0xbc40b089c108c2 0xcc50344618066 0x170408685a68fbb 0x13ec376451f8a3e))))) (q (q (q (q (w 0x17d22e0c5f30bce 0x12342f285ed08c2 0x99c1238a6d079a 0x1fd2230c4870bd6) (w 0x13b42bb47e59762 0x20860b386ec903b 0x2e32414c8bd0715 0x21a641088518912)) (q (w 0x17021e1c41b0785 0x59c2f884890172 0x118601984610dca 0x21be1448bcd0b39) (w 0x1b9423085630be1 0xcc05c4461890e 0x4dc0e787c88dcb 0x1b9443784fb0b52))) (q (q (w 0x572437c2390e76 0x73c08d84ad0476 0x576188830f0612 0x15da230c4610bf9) (w 0xcc42d48898d32 0x216c1a6826a90b7 0x9b42fa83dd07c2 0x9b623083cd0bda)) (q (w 0x11841368b8d1111 0x11841e687a284db 0x223645e826a9113 0x1c02448c79b0bed) (w 0xcc34c864b0172 0x9262378248917b 0x17c4297850110bd 0x29b434c85f708de)))) (q (q (q (w 0x14062fd8247117a 0x1c4c28080b90cd1 0x1a641e6826d1122 0x9b6019888908c2) (w 0x2b92280c343082d 0x29b45c5885f8066 0x123c2fd8699048e 0x7c2136c26d08c2)) (q (w 0x299c28a488986ae 0x2c5245ec3dd07c2 0x1b7e17186df01fe 0x22fe33e868b0bbd) (w 0xb2c25d84971201 0x22f44be826b088e 0x19043b8863e917b 0x1904124863e91a3))) (q (q (w 0x17d2124c2670c6e 0xf34247824912ee 0x926230824714da 0x235632684fb0c25) (w 0x235e33984fb0c35 0x1b7e3e986df0a29 0x28ec55e88c91089 0xcc1238a6d079a)) (q (w 0x25f41e686de9193 0x91c53688c90bd6 0x17aa36fc26d0492 0x1b7e36f88d984ce) (w 0xf341238a6d0fa5 0x1ed4124826d0f82 0x92646c84610dbe 0x1b7e2b085650c81)))))) (q (q (q (q (q (w 0x130a124c4610492 0x17d23e9c515086a 0x17942f685f7161a 0x28fc2fb48d9892e) (w 0x118424788d8921f 0x1314119888891b3 0x1702444c2290986 0x924488c1670452)) (q (w 0x2c5248ac8d904da 0x145451d82e3023e 0x236446449179066 0xa3404e48c984da) (w 0xc5b7889900a6 0xe1c1ab84bb0166 0xb6436982290476 0x232408f897d082e))) (q (q (w 0x91c48a891709b2 0x2364136824908c2 0x19441f985a280a7 0x13ec30e428d8c96) (w 0x2e43f248c98cea 0x59c48880330be2 0x167627d859c8fcb 0x92446c80530fc9)) (q (w 0x11842fb405384da 0xe1a029c0530ac2 0xd9c1b882498fa6 0x14e02985fc84db) (w 0x1a3a230c0331189 0x1e3c3c645538aa6 0x1e341e6859a8f1b 0xe7402983fd091e)))) (q (q (q (w 0x2e342bb478d80a6 0x1e3402983a70e4a 0x123c2c585ec8f1b 0x1e3402983a7079a) (w 0x1bfc2af85768b17 0xc45cf478f8caa 0x1a023f2c03302ce 0x157c24385e10d16)) (q (w 0x162c3c787e50d32 0xf341d3878d073a 0x162e029824714da 0x1e8a345c7010ab9) (w 0x1e3624783cd0912 0x17ca3c7c4ed0ce9 0x162c2fd86f1103a 0x20ac2fa478d8f1a))) (q (q (w 0x1f9625a84028f47 0xf341c9881d8be2 0x162c462c6f10066 0x1e36029878d075e) (w 0x162c2f8856310d1 0x2364389889091b3 0x1e342f885630062 0x100a448c0330b16)) (q (w 0x23661e6815d0ede 0x20dc2fb49118066 0x17b448880330ac6 0xfa41f68393079a) (w 0xebc2f8856306d6 0x1e34029858b1122 0xc436185769123 0x300a2bbc0330e66))))) (q (q (q (q (w 0x162c2f8491180ae 0xcc1c988d8922b 0x24ee1fa85f691b3 0x158c2f688d91762) (w 0x29b43728167075e 0x123c2bb89150ac6 0xdac2c583ed07d2 0x91c3c6889100a6)) (q (w 0x13ec31040538bfa 0x59c54887c48aef 0xf34332458b8066 0x1b9602983e30ccb) (w 0x20823c6cabd078d 0x48c20b47c58e26 0x15ac32a41238686 0x2ba432048918c6e))) (q (q (w 0xb341f747318e62 0x19a440c868091b3 0x212a40cc0331522 0x212e33485d913f2) (w 0x1a442ec49158066 0xe1c06882c50bbe 0xbc42c5834d07f2 0x2f0c478871e8b17)) (q (w 0x6660cc85f08d23 0x1c7e372864510d1 0xe2c4d480850995 0x1e8e01987a290d3) (w 0x253e1a6893d8bda 0xf94123873f04d6 0x2e341e6805307ce 0xd343d148219042)))) (q (q (q (w 0x1b94322882092ef 0x1e3c34346e58cca 0x25405380cc8f1f 0x169601985a492ff) (w 0x1b942d284870e61 0xcc29483c6930b 0x26142478b8c933f 0x123c5bf46e58dca)) (q (w 0xaf44a0498582ce 0x267e55e899e9283 0x269e2f683230bed 0x1762479c0b111e5) (w 0xb424d4c0331136 0x256c06184c50432 0x111c17189bb0846 0x26ae26a85150dee))) (q (q (w 0x1fea4d7cb490bed 0x108c53984c506ae 0x199445d84471376 0x1b9426a8515048e) (w 0xf344cf47fb80a6 0x15c4320499f869a 0x2ac42f649b58ada 0x13ec30b49c18be2)) (q (w 0x8d45bb81369397 0x112c4e085f1096a 0x29cc4cf83e31176 0x1fac1e687fb091e) (w 0x14c37284d50a2a 0xe363e9838c8dcb 0x101601989a70809 0xcc123873f0f19))))))) (q (q (q (q (q (q (w 0x108c261878d869a 0x7c23e9c3cd0912 0x7c61c584c7014e 0x1cdc01980310f89) (w 0x14c37287d30dee 0x1fee0b08af68f8b 0x267e32a85670ca1 0x131c0f880850165)) (q (w 0x91c3c6838b105a 0x9ac21140859742 0xafc15e84c303e3 0x214018899f12ee) (w 0x14c1e687d30f8a 0xcc12386e50e7e 0x12240b385c0810b 0xf8c2f887350172))) (q (q (w 0xcc04280530dca 0xf8c39b88208f8b 0x21602987c5010a 0x1f1632585690ca9) (w 0x20864b9815b0959 0x1224211878d10d1 0x1cd24e6c247079a 0x14c37280310dee)) (q (w 0x29ca4eac033139a 0x4dc0e284ad0f1a 0x8944ea89410576 0x1b941e689cd0912) (w 0x21426e853709b6 0x162c2fa49cd80a6 0xc439b85ed0e26 0xf3437b80330e6e)))) (q (q (q (w 0x162e4e686e500a6 0x17da0f8c1f110d1 0x7c24eac5fb0ace 0x1e3615e82470f1a) (w 0x162c3c689d50061 0x136c37283cd139a 0x162e0198053010a 0x58430685690cd1)) (q (w 0x7c23c6c2470bca 0x91c39f83cd129e 0x14c2c583e709b6 0x71425641f1810a) (w 0x29cc16c813709b7 0x8944bb8489070e 0x7c401887370f8a 0x13742c583e31176))) (q (q (w 0xf3439f80850a6e 0xcc02986e5048e 0x7c60938500810b 0x19d2280c6c30b49) (w 0x14022c5c6790ace 0x214243848f13aa 0x159c19385ae8a03 0x1f1624389d48b4b)) (q (w 0x1b9404285010062 0xd9c1c340858066 0xc3c22384350586 0x24fc49c8a290846) (w 0x1fac4448233026e 0x1b9404284d50a2a 0x1bda042c053048e 0x2e3c31b4501874a))))) (q (q (q (q (w 0x24540cc84028dcb 0x14043228393079a 0x22260198053010a 0x177a38fc4870e3d) (w 0x1b941fa86410216 0x932320c0330806 0x9941a685031022 0x19ac4d4866701a2)) (q (w 0x14a4337863b0bb2 0x1e3c41b86fe849b 0x2224247824d0c82 0xe4c0b383cd0a52) (w 0x14c280871f0e62 0x17c2126c033010a 0x14c126850387c6 0x1c0441b8bc28f1f))) (q (q (w 0x2efc20148118066 0x17ac0198731079a 0x1c7c042869f0726 0x1e3c029824d07ce) (w 0xf34280884a849b 0x140c0198053010a 0x14a44c2450380a6 0x140424387370cde)) (q (w 0xcc02980850a06 0x1c7e465876e8a07 0xe4c1e6840301fe 0x1cd401983fd0522) (w 0x199428183fd010a 0xf9c34f824d00a6 0x1996042866500a6 0x59c408893b0bd9)))) (q (q (q (w 0xc41fe87370a52 0xe4c1e686650e6e 0x140c1fe824d010a 0x269c200424d8066) (w 0x121c01983fd0e6e 0x140c0428393079a 0xe9c48a424d849a 0x14c26a87d28a07)) (q (w 0xc8c5dd4665849a 0x26d420184010dca 0xe4c332878f8066 0x2141268503075e) (w 0x265c2014665879a 0x34400547d38066 0x10041918ba68017 0x100601987d30806))) (q (q (w 0x10042b688bf0ca1 0xf3428186650662 0x93402983af0726 0xeac02988bb010a) (w 0x1762200c085049a 0x98c26a83a70016 0x2a281c0330a52 0x1e3a005c0330a52)) (q (w 0xebc1c98503090e 0x135400585d88a07 0x2e427d85ce8ccb 0x176c2ef856d07ea) (w 0x14a40b385ed0016 0x140c19886650066 0x26dc13184d5074e 0xe9c1b583cd091e)))))) (q (q (q (q (q (w 0x214126805309aa 0x9341d588bb0802 0x1bf2005c053010a 0x15ac32340538bfe) (w 0x2a42042c7250d1e 0x2f5c24681678d6a 0x214312862d0912 0x1006368880e849b)) (q (w 0x1224211848d00a6 0x2c126808500a7 0x18dc548863e8a07 0x140c1b388a28ccb) (w 0x14c12645039476 0x214005850306d6 0x93617d862280a7 0xcc04282ad1725))) (q (q (w 0x25e41538b6c85f7 0x22b42ef450396ba 0x214468897b0d0e 0x140c2f546fd8bfa) (w 0x5d217dc5ff05f6 0x2b3c12d80410f72 0x7ac3a486fd04c6 0x17941f88b3505f6)) (q (w 0xf34005824d092e 0x173217dc3ed00a6 0x40e2f585b50206 0x15fc37642fb85f6) (w 0x108c20086fd8d86 0x14c126808505f6 0x195a17dc3cd0016 0x9cc2fe4725967e)))) (q (q (q (w 0x6b426888028fa7 0x9c44cc82f10ece 0x1f4c2f185e10bba 0x30244bc8b5d0e4a) (w 0x2141f683cd0bd6 0x10ec50041ad966a 0x7ac056821d071e 0xfb41d48429035a)) (q (w 0x108c56686fc835b 0xbec1f88085035a 0xf34029800b049a 0x9c645c85f6835b) (w 0x1772268c5fd0bea 0x17ac26885d50f7e 0x134607f80851462 0x280400f843b05a9))) (q (q (w 0x7ac056821d071e 0xbec1d481ad09a2 0x28ec00583cd049a 0x18ba029c05307da) (w 0x1894316863510f6 0xe1c21b882e835b 0x14c1b386b7073e 0x1e22029c3ed1476)) (q (w 0x10ee53682fb8066 0x10ea268c3671099 0x123c042800b17ae 0x1ebc365443b80a6) (w 0x140c15646fd8b0a 0x3fc3a480850bd6 0x20fc3e745038926 0xf34281840108d2))))) (q (q (q (q (w 0xfb41f884930bca 0x20bc5298033069a 0x134421d84870816 0x28ec1f68053091e) (w 0x1b0c518855c8a07 0x64a392c033010a 0x289a3b3c9d90f3a 0xfb424784d10a06)) (q (w 0x1f0a3d7c0531476 0x131c3e788871166 0x7ac20086d108d2 0x10ec24987af0e4a) (w 0xfb4029848f09a2 0x191a21dc5031476 0x10ec28d8b83153a 0x14c24985e5090e))) (q (q (w 0x40c1d487ae80a7 0x25ea029c3ed00a6 0x2c2f4443b8542 0x1b462af85fa8a07) (w 0x1c9620785fd0dda 0x1c92368c6d10bf9 0x123424487050d86 0x1bb2392c0530a06)) (q (w 0x276c2fe86990e26 0x154a097c12f092e 0xca437645538d32 0x4bc00086c30bfa) (w 0x14c28187250aa6 0xcc5cf412f8066 0xcc2a98b9e8653 0x424989db0d33)))) (q (q (q (w 0x121c52980330aa6 0x123c02983ed1476 0x20ac3164001825e 0x14e0198b350c4a) (w 0x17aa097c83f166d 0x21122b2c5fd0aca 0x28ec1e68489129e 0x1c9659a800107da)) (q (w 0x75e3ce81d70b41 0x17f42f587570b99 0x1d5e07f84970e92 0x2cd4019812f0499) (w 0x12fc26c8845069a 0x1d5c42283a70f82 0x451d800b079a 0x1b02097c72507da))) (q (q (w 0x2522126c3a704da 0x33c34d8a4302be 0x53449e83f9069a 0x17a411485ed0bea) (w 0xe9c24b85e5166a 0x24f2136c125024e 0x9b4422834d166a 0x1c941268a27025e)) (q (w 0xe9c51d800b079a 0x121c097c3ed0002 0x9b621d85f6849b 0x36c59b43f984e6) (w 0x1b7c1fc469b82e2 0x1a6c2e886230c6a 0xfe62f280ff0016 0x16c2299c5610a65)))))))) (q (q (q (q (q (q (q (w 0x98c2fb85330f0a 0x17a40b880db04b6 0xfe4093814d13b2 0x11ac249815f0bca) (w 0x133426c84bf0976 0x289c187824d0f82 0x13441ab87bb07e2 0xe9c097848f108a)) (q (w 0xf3451d83ed0002 0x79c4f040018016 0x9365788a42825f 0x23721f6c8df12a5) (w 0x1f742cc43f98156 0x974097825a89a3 0x18dc3ee85a0825f 0x1a6e36788708a67))) (q (q (w 0x1612392c0331051 0x2de23abc1470162 0x1ebe56789270082 0x1eee01987130ab9) (w 0x18943168bd702cd 0x21459a832882cf 0x59c21184010e92 0x1adc0058085091a)) (q (w 0x96a0b3c4890846 0x464493898f158a 0x1b9c4f6851501de 0xe9c4be82bb0896) (w 0x1d7430b47bf87c2 0xf123e9c6690cce 0x212441743c58066 0x235c17883c5069a)))) (q (q (q (w 0x1d242e047dd8066 0x140c3df86f1091a 0x108c35b800102ce 0xa0c09b48038912) (w 0x8b437e80b10f5e 0x264440181eb123e 0x40b3848d0a06 0x2a420b3c4890846)) (q (w 0x157c2448bd7081e 0x189431686350c66 0x105a401c1670016 0x28040fe82430752) (w 0x47c15c81cb094e 0x129c3998ac8894f 0x122421187050d86 0x123459a880304f6))) (q (q (w 0x129e019800102ce 0xe9c08f82bb082d 0xfa40ae88128e0b 0x179417887050c52) (w 0x200e01986250c5a 0x1f74408c9cb0ccd 0x1f763b785ed0a9a 0x204e32585630cad)) (q (w 0x158c3418aa511d9 0x27643ee88130be2 0x2cd41e6840f0bca 0xfa40ae87b50476) (w 0x108c35b88030f7e 0x129c005848d0912 0x8a401981670002 0x9aa0aec167094e))))) (q (q (q (q (w 0x59e1ee83e1073a 0x216c1a683c310f5 0x189431686350c5e 0x20fc12d43c3879a) (w 0x1d0c282855c881f 0x193c3d48650894f 0x17fc25380330cae 0xcc1a68085079a)) (q (w 0x5643b08766894f 0x98409b815f15ce 0x9fc14180ef0bca 0x7843d7874901b2) (w 0xb2c26084a70eae 0x59e24b897d02ce 0x9743ce89d912dd 0x129e07780e5023a))) (q (q (w 0x129c20b82e31201 0x59c24b85ff0bca 0x129e1ce897d0596 0x1d5c40780930f5d) (w 0x59e0b384a70a0b 0x129e04285ff0f75 0x14ca3d4cb35092e 0x2a2c4ec85f11532)) (q (w 0x57c3b085e50f3a 0x1f3c09b8ae702b2 0x9fc14180ef03c2 0x1d5c3d7843701da) (w 0x125c04283cd0f52 0x2cd40ae83c302ce 0x2062042c00b0002 0x141425341678d22)))) (q (q (q (w 0x2c1e18497010a 0x2160ae8b350002 0xf741f083a71179 0x19a443d866a8787) (w 0x2e1c22e44a78ce2 0xfb222ec6570c9e 0x11721f6c8df16f2 0x1b3a22ec25d02be)) (q (w 0x141612c825d01b2 0x184c2de81111519 0x14ce32586370ca2 0x27407f8403094d) (w 0x1bc400480d90807 0x1a4601983930836 0x14cc34880d7131d 0xf0c1e687af0bca))) (q (q (w 0x23dc18883af1252 0x2a2c26884a68d23 0x1bc41e680e500de 0x3c2f285330806) (w 0xb4c3ab88b50722 0x1a4c1888691000a 0x21f41c983af11ee 0x106c0d686f11252)) (q (w 0x404283c3092e 0xcc1e6800b02ba 0x1a4601989128807 0x100c1a684c104b6) (w 0x57420d81ad166a 0x1bc429a44038016 0x93400388708a6b 0x276454c47a99486)))))) (q (q (q (q (q (w 0x2bdc0aa863f0f3a 0x984184815f007a 0xd9c260800907d2 0x2c0d687a906ae) (w 0x14d411e841b0bca 0x1ea656d83cd166a 0x14cc25380330fc9 0x1bc43d48393075e)) (q (w 0x3bc07980ed04c6 0x9fc09b8adb0bca 0x106c0d684030506 0x2c0ae80010786) (w 0x1ea624b8085079a 0x1a4c0aa8a8b09a1 0x129c260882d116a 0x1ea4001853510e2))) (q (q (w 0x3b4079828301de 0x106c0d6840304c6 0x57459a800b079a 0x404283c30de2) (w 0xebc23041ad892e 0x18a417888f10d1a 0x100e312862d0c5e 0x163c09b814f04dd)) (q (w 0x1174004841f02d2 0x12bc1ec898f04ba 0x1dc41fc86570852 0x18dc32b89910a66) (w 0x53e30286510c9e 0x53c137c7570f5d 0x53c1318534829f 0xb420a7c3c3079a)))) (q (q (q (w 0x8f452183f9897e 0x1b3c0b481370837 0xf644c7825b04ba 0xf341e184031322) (w 0x1a441fc825a883f 0x20b446e834d0156 0xf341e18403083e 0xf341e1840304de)) (q (w 0x16ac3b885b084df 0xf459581550b5a 0x106c13043f982be 0xfe40eb441b800e) (w 0x106c0af803d02aa 0x17944c8869b026e 0x21dc14182630bfe 0x10f20ebc2831322))) (q (q (w 0xb4c09b801b0892 0xa0c07781d70006 0xc240a7826f01da 0xf0c20189910622) (w 0xf6434d401b879a 0xebc1e188c4829f 0x9be0f5891e83af 0x1adc1f481d70035)) (q (w 0x2141e18497035a 0x57459a80010016 0x183c4fe86fa8037 0x189431686330bca) (w 0x5a409b40858aa6 0xf6434d825d0ed6 0x6b613d82b902a6 0xfbc20b875b1511))))) (q (q (q (q (w 0x54c1f083dd073a 0x9ec15c81ad05a6 0x47c0188497010a 0x2120ebc0330aa6) (w 0xcc2a986290172 0xcc2a9868a810b 0x3fc08b816687f3 0x154c1e683f9035a)) (q (w 0x21413d87af13b6 0x2cd40ae81d7092e 0x59e000801b0016 0xe441b580ab0781) (w 0x2cd441f41ad905a 0xb4c0d6834d079a 0x90a0d6c0330f6a 0x5ec15c83f9822e))) (q (q (w 0x96c0ba81e70262 0xc13d81ad04ba 0x125c00580850eae 0x57400d800103ae) (w 0x195a042c1670016 0x181c1eb4167851a 0x2eac54b41ad8cd6 0x46c0b381ad0f22)) (q (w 0xdc0f3809d01fe 0x9744c7825b02be 0x8ec13d83d9029e 0x2a5a01bc5e5029a) (w 0x3fc08d809d8f22 0x303412e414f879a 0x53c15c8527019e 0xdc00185f11756)))) (q (q (q (w 0x125c01bc27b079a 0x6c04283c30bd2 0x6e0ae80010016 0x184a029c3cd00a5) (w 0x1b0c3c440859666 0x2cd400580530802 0x210c1a6815d0aa6 0xcc00d84230d6e)) (q (w 0x7644b089ba80a7 0x14bc26684c50a2a 0x53e46a8613053e 0xf6424d816d0f9d) (w 0x53c479833d0012 0x195c31b8b870dbe 0x12fc207414f8846 0x20b41f7834d05a2))) (q (q (w 0xcc21183ed059a 0x2c5417187d482cf 0xf340b3826301de 0x59e1d3897d07c2) (w 0x1a0c33d875d0c41 0x53c24d857f02ce 0x2c2f483a712fa 0x2cd40ae801b00a6)) (q (w 0x191a0a7c3cd0002 0x1f3a0b3c6df13ce 0x1ebc24d80ed0e32 0x6b621188f3067a) (w 0x25f40d68167029d 0x2c02985e9074e 0x53e000815d0036 0x47c15c87150935))))))) (q (q (q (q (q (q (w 0x17a44c8814f04f6 0x14c005800102ba 0x1f020a7c01b0846 0x17020d6c82f097e) (w 0x57400d81670afe 0x3b438c826082cf 0x126c0f581430f5e 0x17a40b38423067a)) (q (w 0x6c005800102ba 0x75e07282b882cf 0x9ec11c8715025e 0x26440a78167006e) (w 0x574000800b0bd2 0x6e029801b0846 0x2f5c2ae40378926 0x14c247801a80a7))) (q (q (w 0x18d4319855f14da 0xcc01b86b50016 0x26e4488862a80a7 0x1b9c247860f0b3e) (w 0x25f408f803103e2 0x189400d8001073a 0x2c31a86330abe 0x1572097c0330bca)) (q (w 0x18a45eb80b913fa 0x1794029812f091e 0x29b4319855f006e 0xcc00d800b0c6a) (w 0x2e6243801a80a7 0x6c05c848f0d31 0x10ba097c0370bfe 0x1884347829d0276)))) (q (q (q (w 0x146c5c186470cf6 0x1b0c2a985e5025e 0x6c01b80b9091e 0x90c57186d2825f) (w 0x238420b87cb02a6 0x9ec08f81f10572 0x6c1ce897d025e 0x2e4000803700a6)) (q (w 0x23cc1ec84308173 0x123c1ce897d128a 0x14c00d80010172 0xd9c1b5882e8173) (w 0x9fc23484e8825f 0x15720a7c25b04c2 0xcc4ed86c30e66 0x6c05c848f14a2))) (q (q (w 0x3b4567415d806e 0x4bc200814f08d2 0x6c24787b50002 0xdc4577414f83d6) (w 0x53c0ae416786ce 0x290a029c0530172 0x263c12d84690966 0x3bc072811904ba)) (q (w 0x1b341e340b9874e 0xd3425f80330326 0x1e744ec8515070e 0x2c5452282e305b2) (w 0x25f41ee83cd0172 0x121c2ff85e5074e 0x6c0298503006e 0x96205cca510002))))) (q (q (q (q (w 0x6140bd846b084a 0x2c5448b8a8905f2 0x1c1411c88e10572 0xdc05c827b023e) (w 0xf841ee801b0a06 0x14c1d380010786 0x3b440b8008806f 0x251447985030f5e)) (q (w 0x41d3897d006e 0x21d201bc0530036 0x29b4315860f0546 0x1bc400d848f0016) (w 0x1a7205cc033006e 0xd3426685fd0066 0x1bc441787c1035a 0xe4c1d7881c829f))) (q (q (w 0xcc37883cd029e 0x20bc25d87c0829f 0x574357846a82bb 0x444478428d834e) (w 0x172c1d7828c853b 0x19c4310813b053a 0x2e0c32b86470cf6 0xf34243814f0a36)) (q (w 0x1794181830f00a6 0xfa405c84930bfe 0xdc3da848f025e 0x18041fa40b98036) (w 0x18a427d84870c5e 0x1894536862b0c1e 0x124c01b848f0016 0x5ac44b414f8036)))) (q (q (q (w 0x1f040d684d904b2 0x19aa0d6c27b090e 0x17c2146c8c91276 0x276c2f6828d106e) (w 0x2d1c338428d8066 0x2944146429d9756 0x121c0d68393053a 0xf3405c8493029e)) (q (w 0x123c3da80530002 0x8fa05cc0370036 0xd9c1b889290fd6 0x2c41cd846a829f) (w 0x57637e815d128a 0x11a456780ed0f9d 0x1ed4000815d04de 0x121c2498303061e))) (q (q (w 0x123c05c816707d2 0x140c00d8053006e 0x4ec220842e8003 0x224438080848037) (w 0xde0198b550c6e 0x12342ff8b890651 0x1bb2029c7270912 0x17fc398808589e2)) (q (w 0x2e8c41540b9892e 0x9ac1a680b90d02 0xf6c1ef83cd0a02 0xcc0008053006e) (w 0xbc4280888c8173 0xf3405c861b0a4a 0xdc00083db07be 0x1cc45ad40b98066)))))) (q (q (q (q (q (w 0x93426540ed8d86 0xdc02980ec82bb 0x17c201bc57f0172 0x19140cc8053880a) (w 0x2e601b83cd0912 0x26640cf843f085d 0x184c326899d0dca 0x191432586370caa)) (q (w 0x42c31f40ed8d86 0x2d6c076410b8bba 0x1b0c322848d0bca 0x15ec1f5830f0612) (w 0xdc00080b90846 0x6b632287d281db 0x19140d68a911681 0x42c0d6423f8d86))) (q (q (w 0x8fc36186451522 0xdc05c80ed0bda 0x10ba01bc57f079a 0x19443268441133a) (w 0x1b0c31b86550c26 0xa9c2fd40b98e62 0x121c24985e50bee 0x1e744de40ed806e)) (q (w 0x3b42f5410b8b42 0x41c2cc40ed8bce 0x105c52281078b9a 0x3fc00083db0a02) (w 0x184409d810a835b 0x18f42808417148a 0x2e407680ff035a 0x123c24383db0bca)))) (q (q (q (w 0x17fc00080370926 0x194205cc0370926 0x156c0fc40ed953a 0x4e1c782d50026) (w 0xe4c32081dd0a0d 0x84c050807b0026 0x1e740d181a10352 0x19ac09d82b1033e)) (q (w 0x1b0c1e686870cea 0x23c433740138c8a 0x2c1e68013054e 0x185a009c0ed1282) (w 0x121c07680131676 0x4bc24983eb0bca 0x250401b848f079a 0x4e05c81990172))) (q (q (w 0x18dc1e684871795 0x4c0cc807b8c76 0x4e2bf80b9006e 0x179c2fd86450109) (w 0xde000801307c6 0x123c2f9801b0bed 0xdc24384930bca 0x19142fd85e709e2)) (q (w 0x6e000801307c6 0x199400083e300f5 0x6c38e83e30c8a 0x1f6a01bc0010026) (w 0x238431f407b8066 0xac4bf800900f6 0x2a2c25a83ad11b2 0x1c7445d803701fe))))) (q (q (q (q (w 0xa1c1f3801b0c76 0x4c1f186450a06 0x22009c57f0002 0x28e412d816d1166) (w 0x6e13e8357097e 0xf0438a80c90571 0x15cc4db801b105e 0x1bdc24b8023025e)) (q (w 0x4281801304fa 0x9f43ad8a32806f 0xc3c4a3882080f7 0x126c2b983eb0612) (w 0x437b8423025e 0x3fc2d985f0810b 0x9f403d84dd017a 0x14a05cc0330e6e))) (q (q (w 0x1acc37040538e6e 0x2e402980ff0cb2 0x1bdc01b80850912 0x42818013079a) (w 0x12fc459825a806f 0x14e13e807b0166 0x259417184bb0879 0x8dc15c84170292)) (q (w 0xd5c029812511b2 0x125c244826b071e 0xaf43d982bf0596 0xbc4392405384fa) (w 0x56417685f5070a 0x2ad4497849f026e 0x2e6211857304fa 0x32613e886d1471)))) (q (q (q (w 0x12fc21180b902b9 0x17b42e085490192 0x1b9c092815d06ae 0xaf43d982bf0576) (w 0x57205cc0530846 0x15f200dc07b0036 0x126c00d8125046e 0x14c21185730172)) (q (w 0xdc15e89410f66 0x40098503079a 0x28e425e8ab48037 0x1dea01bc46908c6) (w 0x121c2f385f30d72 0x7c424985e513b2 0x6c24786f70a02 0x322029c0010026))) (q (q (w 0xf0205cc357097e 0x5ac05c882f0dc2 0x26dc187830308d6 0x14c2bd894107d6) (w 0x9f400d848f006e 0x6e00080130a06 0x2cc17387ab0879 0x12f425f8bed049a)) (q (w 0x2f4072898f04b6 0xf8c13e807b09ba 0x1412029c4890596 0x236415c86e102f6) (w 0x22ec1f38053022e 0x2f243e9405384fa 0x3fc39a80330bda 0x108c2b9827d017a))))))))) (q (q (q (q (q (q (q (q (w 0x108c2b980bd0236 0x6c1f1805304fa 0xf3400080130a06 0x1b840bd827480a7) (w 0x9f408b88d90572 0x130c266845e8173 0x15cc05e80e51386 0x121c01b86c30e6e)) (q (w 0x22ec05c8053091e 0x9f400d83e707c6 0x53400085030026 0x6e1d389aa8027) (w 0xe4c1d7878f0be1 0xf3424684970f82 0x4c00d894109aa 0xdac0a740378002))) (q (q (w 0x26d4084809c80a7 0x4dc2268a68813b 0x1dc04e85f08173 0x4b45738159013b) (w 0xc2418880b91262 0xfac29e8281050a 0x140c1e68053136e 0x4009801b09aa)) (q (w 0x23ac4db4037806e 0x1354281812f00a7 0x2e64a080010026 0x2e4124836700a5) (w 0xdc1d787eb046a 0x4c26a85030036 0x22cc12f401b8002 0x26fc51480b308ce)))) (q (q (q (w 0xd5c5a1895b0186 0x145453982e31376 0x135428183a70dee 0x4c00d89d3091e) (w 0x147c3a840378002 0x1e3c3ce863b0fde 0x121c0a9815900ee 0x1fac1c983af025a)) (q (w 0xa141848311026e 0x26dc1f582630502 0x179401b8941025e 0x135428183cd0926) (w 0x4009801b091e 0x22cc05989ba8037 0x22cc05940378dee 0x26dc3e08367071a))) (q (q (w 0x236c4ca80371282 0x1fac119823b180a 0x2ad418788f70a2a 0x140c00d833104fa) (w 0x6e000801309aa 0x30c00480d901e9 0x7bc4dd88d90182 0x108c0c5872105a2)) (q (w 0x1454223844b1466 0xde26a828711ee 0x119c029ca09026d 0x114401b89d308ea) (w 0xde45d84d507ce 0x30144b281d711b5 0x112c01b82330a2e 0x22ec47b84510a2a))))) (q (q (q (q (w 0xf941f18287125a 0x4c26a801b07ce 0x25d2009c0010a06 0x14044938acf11e6) (w 0xcf440780930dee 0xcc292882a8037 0xd342f685f5006f 0x6c211850104d6)) (q (w 0x59c00083cd07be 0x2b3a05cc5030026 0x203c049892710d6 0x2b3a060ca25067a) (w 0x272061c9270082 0x54c0ac822b025a 0x30c1408285026e 0x41e687570012))) (q (q (w 0x59c1f583110612 0x4c28180b90182 0x24c0618008813b 0x108c24d880f0286) (w 0x140c06081eb013a 0x10dc4d6409d8026 0xd5c052833d03c2 0x274002800705b6)) (q (w 0x1ee204ec0130172 0x50c161817511b2 0xa1c3d78acf0186 0x7ac0b3809d07ce) (w 0x27600980010a06 0x1794081826d0bd5 0x2b3c37e8263015a 0x123c24984690a02)))) (q (q (q (w 0x424387310036 0x2960098503013a 0x1bf405880830be1 0x2e601987310782) (w 0x2e4110822b026d 0x2944a0848f0926 0x42438b7502ce 0x2960098503013a)) (q (w 0x4400b806d0ecd 0x1d242f2858515ce 0x39407580b102be 0x124c49387af159e) (w 0x2dd424380a5050e 0x4009809d0a06 0x10dc2588ba4813b 0x6e00d85010846))) (q (q (w 0x122424689410109 0x28e4507801b0e6e 0x413e80c303d6 0x27400985030062) (w 0x39428e401b8066 0x7ac12d82250036 0x274281827d0026 0x123c5fa401b8002)) (q (w 0x7ac51c816f090e 0x404e85030036 0xa1456d401b8026 0xd5c3ab80090186) (w 0x2b6a042c4d515de 0x2744042842316ea 0x4009801b0a06 0x20bc09787e08003)))))) (q (q (q (q (q (w 0xe5c10e40138002 0x21601984068037 0xdea04ec0330791 0xcc1be40a58066) (w 0x30601983ca8173 0xc6a075c0330631 0xcc18b40ed8066 0x45e01987468217)) (q (w 0x218a096c0330fe5 0xcc45441498066 0x576019889a829f 0x2a6a0b3c03310ad) (w 0xcc45b41758066 0x68e01988c28343 0x1a920d4c0331001 0xcc01841ad8066))) (q (q (w 0xce01980828063 0x20e42084770585 0x21920ebc2a50bcd 0x7861d381dd944a) (w 0x136a0fcc3d30f2d 0xbc40fc423f88f6 0x78628881e083f3 0x92643284d9026d)) (q (w 0x16220f0c1e11049 0xec4208425f838e 0xec426b87f703c2 0x12b20f0c5f903c2) (w 0x9ae0988153090a 0x77626a83db03b9 0xe9c28a844b0ded 0x2e20eec4d503ba)))) (q (q (q (w 0x1cea05cc54b10aa 0x143c11f426d823e 0x92413683f10612 0x289435b800110ca) (w 0x7742b282390916 0x2920f0c5f903c2 0xf4c0ae40a5858e 0x17342fe85e9069e)) (q (w 0xbbc1e2423f8662 0x78408f823e8493 0x4a136c5ef047f 0x20d2137c8250916) (w 0x14541378367094a 0x23f411984e7088a 0xcc413683a70716 0x20d2136c1e1095e))) (q (q (w 0xd741b383690fee 0x12bc443808706be 0xb52136c26d03c2 0x20b41c388fd0912) (w 0x17bc0f084af0662 0xe9c2f7426f847e 0x122c136823f04de 0x20d441e8824847f)) (q (w 0x17ca136c8450026 0x153c2f3826f8ef2 0xa362a7819284eb 0x122424589d904e9) (w 0x8cc15a890702be 0x8fc11481270bca 0x8fe24681e1095e 0x9d613e8233120d))))) (q (q (q (q (w 0x2782151c5610bed 0xa9611c82750466 0x17f2153c5610bf9 0x5435442a38546) (w 0xb4602480f6858f 0x179216dc4c9082d 0xde406f43098932 0x10ec3134317865e)) (q (w 0xc6e24a865a8633 0x1a5a194c36906b9 0x2c44b6433d821a 0xdc61908a9686bf) (w 0x1e821bdc9bb08a5 0x1a4c03b437d8a96 0x39c066438d819a 0xc2c48540e78826))) (q (q (w 0xe6e02d8b7a872f 0x13c07b80c500ed 0x6a615081a8873b 0x1f0a1d8cac11215) (w 0x7a40bc43c19016 0xc7c2488aa282f3 0xf0e290854c83d3 0xf1e0c1818700ed)) (q (w 0x17ea1e4c2f107ed 0x122413643cb8676 0x15bc31d426d8916 0x18421ebc9b50cd6) (w 0xf7631e864314e2 0x199c3368a710c2d 0xfa42b883dc87d3 0x297c475854087bb)))) (q (q (q (w 0x255c2ec43e98aca 0xfa21f5c5710cda 0x15c431e43ed889a 0x8d409b43f58cce) (w 0x1e5c2e943f7847a 0x15c431f43eb87d6 0x282448344018cd2 0x17ac2b785f68807)) (q (w 0x190a203c48b080b 0xf72207c66d0ae2 0x1cac31c43dd95b6 0x24542b885788837) (w 0x152447b800b07ce 0xf3432284070aca 0x192a005c40102c2 0x107e20386370ae2))) (q (q (w 0x247420784d513bd 0x107c32283930aca 0x11dc47b842596c6 0x4dc11686da885f) (w 0x1c8426181fd011a 0x19141ee86450aca 0x12342f28a250912 0xfa21eec6ef07ae)) (q (w 0xf721f4c64502a6 0x2c47a43dd8306 0x19142b2842511ee 0x121c24483f5144a) (w 0x1bbc1eb848d0bca 0x13544f8840e884b 0x19142b286ef084a 0x121c200848907ea))))))) (q (q (q (q (q (q (w 0x10961eb848d0bca 0x107c20e854915a1 0x12241fa84870802 0x159426a840f07ae) (w 0x128c1f4440f8c8a 0xfb425643e987ae 0x10bc1f6c3d70c8a 0x1594212840f07d2)) (q (w 0x12241fa8a250c8a 0x2d341f5440f87ae 0x1bbc00582f116c6 0xfb416183cd07ce) (w 0x12b428682e70a7e 0xfd4512841f0c8a 0x179424384010912 0x11b43ec83d7091a))) (q (q (w 0x1502005c565081e 0xb9e2b283e907ba 0x15c5ac85710b4d 0xb9a1eec41f080e) (w 0x103c236800b0a22 0x298420f400b8c8a 0xf5c24384010642 0x128400542e78016)) (q (w 0x2c19f87d907ae 0xb9c1ee83d70aca 0x19e2005c3d714c6 0x2c31e856b0f6e) (w 0xb9c48e841a85cf 0x224400583930f66 0xf7c45842e7880e 0xf5c24482e687af)))) (q (q (q (w 0xb9e00585f90aca 0x23d21ebc00b0f6e 0x15941eb83df0a22 0x1c9a173c00b05ce) (w 0xb9c00584af03c2 0x10cc211400b880a 0x18dc2b7865085cf 0x62409b43d7880e)) (q (w 0xfa63738a2e87bb 0x97a1acc7e106b1 0x11e422584ad091a 0x159420683cb0dee) (w 0x1c9c27f8405080e 0x104453d8a6284bf 0x97e202800b04be 0x97c20b87230825))) (q (q (w 0x127400585650a56 0x12b212fc6eb080a 0x10743fd43cb92aa 0x8bc50585f30bd2) (w 0x5ec0da81290bca 0xf2c24483e3038e 0x112c1a086e7104a 0x784257800b057e)) (q (w 0x159409a87270dd6 0xc8407541b5880a 0x1bac12f800b0822 0x15940da86f705e2) (w 0xcec2028a5d0dd6 0x6d620287270aca 0x159441284df0a7d 0x101c448841f0016))))) (q (q (q (q (w 0x104425081b507ae 0x2c0da83d7083e 0x6d424683d684bf 0x18940bd8a0a87d7) (w 0x54c2708a71026e 0x184c1f585e50a2a 0x1bdc225840d0796 0x22440f084af04be)) (q (w 0xf5c005841f07d2 0x101c0da864d0aca 0x8bc0e3812887d7 0xfac1168223026e) (w 0xfa420683cb07c6 0x97c20f86f70896 0x6d41eb84071122 0xf5c24485650016))) (q (q (w 0x6d62a6800b836a 0x18ec31487810bb1 0x147c31d425f8016 0xcf42d141098212) (w 0xf2e28d867a867b 0x195a1ebc0d71101 0xa1448d43eb8ac2 0xfd6285888087db)) (q (w 0x6d210bc2170a89 0x1afc2a64401829a 0x23bc4be83b2880b 0x101e00a80cc8767) (w 0x27a207c48d00c9 0x26bc2f8409f86e6 0x7421b9c5cd0bda 0x1532099c133026a)))) (q (q (q (w 0x22c1ad41d18ac2 0xfd61fa825a8837 0x48a20fc08d03e9 0x2c1437b81238772) (w 0x1b840908bb8884b 0x100c0c08ade885f 0x61451484028863 0x137c06f443782f6)) (q (w 0x28ca21fc4110a86 0x2b7a222c13509c2 0x4641d944499646 0x112e45788988767) (w 0x113612d886704b1 0x96c265850b06b5 0x106e1b3841a88a3 0x121c51282090899))) (q (q (w 0x17e2104c1e7026a 0xf262f685f50792 0x114e15c81531729 0x24e222ec3d10f2d) (w 0x4a22fc47512d2 0x1002230c835074e 0x14f424244678cc2 0x154601447b8312)) (q (w 0x127e27b885e890b 0x1e82252c4f30bf1 0xc0418344a7872a 0x12c608a8a56860f) (w 0x10521a4c7ff0691 0x2d7a259c3e30232 0x35c07a44bd8112 0x13261ca8084897f)))))) (q (q (q (q (q (w 0x17c2268c65b0a99 0x192226cc5f70ada 0x17c225bc653096e 0x47459344b5896a) (w 0x1bca26dc97d1116 0xf7c1f644df92c6 0xc06180839687db 0xec2150c2a10bd5)) (q (w 0x2274324439782e2 0x139e0b4818c8763 0x13fe2f889e51381 0xb42281c9e50be1) (w 0x3fc0cc8a8b01b2 0x1e44556866a8a0b 0x3fc0368a8a8a0f 0x17c42818a968a1b))) (q (q (w 0x14765f0854c8a2f 0x18a2290c34f1441 0x1496306878d0ad2 0x2cba293c5630bf9) (w 0x14ac5b5452f823a 0x12242fb452b8912 0x13e42f982730632 0x132a18cc00b0bd6)) (q (w 0x122433b425184a2 0x2b3c0b285e50a67 0x179229ac89d0506 0x2c29a84970a56) (w 0xf5a295c5eb029a 0xa0c49189270846 0x22740f583770bae 0x13f42f383190a56)))) (q (q (q (w 0xf5e24586128633 0x17ea295c4fd0bcd 0x4da29ac4ef15b6 0x14aa2aec1510ed6) (w 0xc662f483190a6a 0x2592295c4f90be5 0x8a4018453589aa 0x8943598a1a8acb)) (q (w 0x15e639b8553024e 0x15921f5c3eb0ca1 0x15f6114856593aa 0x138609b84e11741) (w 0x15f22bfcabd0139 0x19522bec5ed0916 0xd8c06d45898abe 0x5a40c08449124e))) (q (q (w 0x143c3dc84e90232 0x2b3c0c08b95095a 0xd8e0f58131098a 0x60c256850f09d1) (w 0x13141b18189050a 0x14e4256436383d6 0x54c116815b09d2 0xd8c2268137098a)) (q (w 0x122410484870afa 0x289443c82bb091a 0x2c54049436383d6 0x2012049c44d0fc6) (w 0x14443dc84e907da 0xd8c47184170126 0x82426288790576 0x15f4243848d144a))))) (q (q (q (q (w 0x4228409383d6 0x21e414284790a8a 0xcfc19e436383d6 0x2b3c0c08b95095a) (w 0x15f431b85e50016 0x16f4262850f10f2 0x28941b184e9045e 0x12340f581310412)) (q (w 0x165c549433d8916 0x146419e82630506 0x121c32783630cae 0x122c31b80930c96) (w 0x289426284cd0afa 0x8b437f433d83d6 0x82419e81370802 0x122c2be8489091a))) (q (q (w 0x27443fe86548893 0x44422485190cae 0x24c325864f029a 0x1134131857d0c6e) (w 0x2894246833d090e 0x16f2049c1eb0916 0xcf409b80930456 0x24e246848b0412)) (q (w 0xb3c1ab80af0721 0x7c00e85848223 0xb3e00b8bd4803f 0xcf60bc817d1575) (w 0x1572224c6770bd5 0x17aa228c7cf02fa 0x22287c00b055a 0x2bcc3f6455d9576)))) (q (q (q (w 0x1c0bc8087067a 0x874228892682f3 0x10e4365433d83d6 0x87419e850b0046) (w 0x5e60f5800502f2 0x18dc56781a708f9 0x108c24884690ca2 0x2c01184390bca)) (q (w 0x7ac10e80930afa 0x14441c788808873 0x7c0bc8285159a 0x5442628207026e) (w 0x22ca228c1eb043a 0x13a41f7854507ce 0x1d4c1af8511048a 0x2b3c4918c050936))) (q (q (w 0x7c0a3813708a2 0x8740a8833d02f2 0x7e0f584c5040e 0x7c36584950bd9) (w 0x18c21c80930afa 0x8bc081850e803f 0x124424a8423159a 0xa0c131814d0bda)) (q (w 0x108a0a3c57d050a 0x5e444083ef8a76 0x37c2f8443983d6 0x1b5c235849b063e) (w 0x27441c285390066 0x78c1f787ed098a 0x364021803b0536 0x24c0a3857d0016)))))))) (q (q (q (q (q (q (w 0x10e412a81eb0406 0x51e0bc8009003e 0x1e743b782af0bd5 0xe1418f833301be) (w 0x220205ac00b016a 0x1fb443c80b5015a 0x5b421185e50936 0x2401e8045102e)) (q (w 0x15f40a681470f9e 0x24c00f826302f2 0x2b2c31b403d83d6 0x12542f280b58ca2) (w 0x2c0a6803d092e 0xf604982630afa 0x15f4005814d0169 0x51e24a86a6816b))) (q (q (w 0x7ac2f280b50922 0xf4058806302f2 0xf600f809304c6 0x7ac0988af307e9) (w 0x234a031cacf0186 0x24e3dc824515e6 0x2c40bc81eb028d 0x88c09b89230bda)) (q (w 0x2a405880630126 0xf40618acf0aba 0x7e2be81eb003e 0x37a01ec7290f85) (w 0x40c2868b1506de 0x54224806381fe 0x19da007c48b001e 0x4403185eb0916)))) (q (q (q (w 0xf4007821d0782 0x5fc2f68495045e 0x96c12c804102f6 0x273a007c5e50afa) (w 0x18fc31e86430b86 0x5609a8a0a8023 0x1ac201ecaa10906 0x1fa412f4041872a)) (q (w 0x41c2f540638aaa 0x2a626a84c28127 0x82205ac23f0015 0x15e40054107891a) (w 0x5fe160884e828f 0x10ea0f1c4890971 0x226400542098ade 0x52e002814a843b))) (q (q (w 0x236211fc2bf06f1 0x15b40424245857a 0x97e15f86c084ab 0x9aa097c2bf025d) (w 0x13d41e1426b82b6 0x29627c80a48537 0x11fa1b7c183086d 0x159c284403d807a)) (q (w 0xf062b381ac86f3 0xe721e1c14d0dd9 0xafc1a4439d822a 0xfbe2b8854c8693) (w 0x10c21facb350aad 0x23841cb4431850a 0x10de2a5886e872f 0xaba21cc56b0a99))))) (q (q (q (q (w 0x154a154c2a90016 0x157c460421d843a 0xd261608348855f 0x10c210dc4090435) (w 0x4ec5c04431826a 0x10602085fa8877 0x65a228c11f0825 0x108c1b1446980ae)) (q (w 0x15f418a879f13e6 0x1cd4018436384fa 0x11fe22784ac88fb 0x16b225cc5a50bed) (w 0x1512262c5af0ace 0x11f43d98477056a 0x1404681e289eb 0x221c1b284f506b6))) (q (q (w 0x14fa0f1c0310da2 0x209420883690942 0x11f401886d103c6 0xd961e485ee83c7) (w 0x58422c874b15ed 0x12342f2816104a2 0x17cc018854901a2 0x122422c84230afa)) (q (w 0x17a41b18a1c81a3 0x122401886d101a2 0x47c2e681e314ba 0x15fc2f440d188fa) (w 0x12b4227813706c6 0x1bdc2a483cd023e 0x17d41788489043e 0xadc2be840d090e)))) (q (q (q (w 0x11f406880310da2 0x34423c876481a3 0x159401886d1043e 0x16c42af85ae81a3) (w 0x946145895c83c7 0x1cc3e48187026d 0x8941a381cf1196 0x51e068847d028e)) (q (w 0x1cf40f1805714c5 0x51c068857d143a 0x160c2f2422580aa 0x13142a98057043e) (w 0x3442be8147044a 0x215436a414780aa 0x17bc2fd85f70be6 0x51e0a38030843f))) (q (q (w 0x8960c38189161d 0x1cf439d8a131041 0xa2e0e282b90312 0xd8e319855f0c69) (w 0xc840a380eb0af9 0x51e068847d0516 0xbc42af84870d01 0xa2e2be8031028e)) (q (w 0xbc414584870d05 0x34439e857d028e 0x33c57d40d1943a 0x5720a3c0c1078a) (w 0x177a145c34f079a 0x18ca1e2c5e10ace 0x2752206c62f0ace 0x1792018c03101a2)))))) (q (q (q (q (q (w 0x15842ef40d1827e 0x8a4018413f8bc6 0x17cc27c85ee8063 0x113e1fd85f28453) (w 0x3f222cc00b09a1 0x37607080dd006a 0x14fa23ec4f10a99 0x16742d444a1924a)) (q (w 0x13d617686aa89a3 0x17c2284c03b01c1 0x15dc33d450d8a4e 0x2c1c1ee88408a1f) (w 0x3fc07d819887bb 0x17ec5fc85b48a4f 0x210229cc5f10be6 0x166229dcb070312))) (q (q (w 0x14fe2f585f7035e 0x15322aec69f12fd 0x29c0474565971a 0x17441398634811f) (w 0x1374149456b8e8a 0x37606e80f88527 0xe1a07cc4bd03d1 0x13ec2a641e98566)) (q (w 0x1f041c981a08567 0x135449c848f0c62 0xa5a0d0c73f14b2 0x174431481a1112e) (w 0xdb41e682030a52 0x24ca0d0c6f71176 0x26dc1b583671816 0x1cfc45d86f70342)))) (q (q (q (w 0x68652c84d506da 0x1cfc111846313a5 0x13543f5813714b2 0x2964514873f08ea) (w 0xeac231886486db 0x1354514873f06da 0xdb60d082bf14b2 0x18c403b851f0fcd)) (q (w 0x54c14b80ef01e6 0x2c8c13181370472 0xedc03140ef8a7a 0x422031c3ab0bde) (w 0x16ea079c0ff078e 0xa3c0798063055a 0xedc17480ef052a 0x15542a483bd05c2))) (q (q (w 0xdb413181a1079a 0x18c43b9895a80c7 0x4dc14a828f1282 0x18c39787eb05c6) (w 0x13542aa85491646 0x14f413181a114b2 0x1f9a031ca6d06da 0x98c11c8631096a)) (q (w 0x1fac3db83b5160e 0x1354420873f08e6 0x23fc536806314b2 0x18c536853b160e) (w 0x11041bc406394b2 0x6cc0dc813681df 0x9f4143810281e7 0x6862498b888213))))) (q (q (q (q (w 0x1514246888b0905 0x2bac25a810307c6 0x6ce07f81090926 0x133411e84fb0885) (w 0x17dc51985f30bce 0x124c24684970456 0x10940058199050e 0x6cc37081310366)) (q (w 0x59c2fa41b38262 0x17dc14ac14d0373 0x8ac389848d0926 0x6ce0d985fd047a) (w 0x2f1214bc8b90b99 0x9ee2f884b504f6 0xc438982950bf9 0x8e424684930bee))) (q (q (w 0xb8613b8279026e 0x2e34114825f0a5d 0x17dc2f98295094a 0x29214ac48d092e) (w 0x2962f781d70732 0xb8408184930529 0x9ee08485fd04f6 0xa5658a834309b5)) (q (w 0x2c25a81a10aca 0x9ec0a680ff15d6 0x2bac08141a1892e 0x68607f827b0342) (w 0x6f411b89930571 0x1dc424685f684f7 0x124c2fa827307a6 0x9cc21285fc84e7)))) (w 0x6642e6827b0bd6 0x9ce07f81a104f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495595214),(5,1572993),(6,557135888315051691075982991500),(7,616550965977547804638369390670),(8,599233709660938538771716505650),(9,8486497688185728516296),(10,9335142475223409205418),(13,7932924208295196278922),(15,133603213631566),(16,26599172067239180261007370),(17,1859759),(19,65289410570967669760229511),(22,896308694488260742),(24,1581239),(25,74962256289190918019350625),(27,58830046773327),(30,73148867591322213893497014),(32,1116957586559344727),(41,102815881314472),(48,113811198722191),(49,16711630971),(52,71334740848004539675189385),(53,138554170097787),(61,5132063721736688653471193010454680),(62,797195961876471822),(64,8117414157133615882380),(65,76473745663681218024734920),(66,576514084523606048),(71,64987511238522682488291475),(72,1135043461982617789),(73,105563586428961),(75,64383048328715367900954771),(78,67076383916058),(79,995394484165582994),(82,64684246648839161850224665),(84,1139547611231699154),(90,1121528813467213953),(92,8486430086353971200022),(93,8302003221998886633617),(94,74960522106096258303393944),(96,67075712827418),(97,1094478076094898315),(100,9334921798841399476370),(104,100616656707630),(105,132500815208463),(106,950362888019001491),(110,66497856892333821558685842),(111,123709286916303),(115,557138306314228841378277933192),(117,43985767317518),(118,43985767284750),(119,545000433682014296),(121,98967926202513),(124,66800826311596911606595739),(128,85772108693537),(129,105563586494497),(131,133606837543093),(132,1139514622124163105),(133,43985767317574),(136,8966158069548157690003),(139,563014832325402686),(145,123708548259985),(150,68727597850686),(151,1035949424760234190),(153,1080969475833340078),(158,68723839295520),(159,1135039057962737692),(161,968374537145409671),(162,1040432131183337622),(163,56825417187133273766772810),(164,576527828351696951),(165,8486344547653704138899),(166,63),(167,70376462540859),(170,4868293345967603203088656224075916),(174,50583038287901),(179,563014832191529022),(185,623997044361407779714067169424),(186,544988887132012576),(188,133603213631635),(191,9335147007963584798933),(200,4169446089253156413457),(204,123158188490785),(208,842269347787448353),(209,7121168376112922632289),(212,549504033309073455),(213,1035942827086372998),(214,576527830633734206),(217,6899870506421163532321),(218,105561304514622),(220,1053911040201203774),(221,1134973634269118524),(228,106114953126033),(232,563017031550378046),(234,7969961829224621981831),(235,117659959230487),(238,9335174031211086225629),(240,1121528813466951794),(241,1135043455203942416),(244,76472860120872743933198543),(248,1013428676904624273),(251,62871558931738411075223692),(252,563008782595481629),(253,73148498557346151113310342),(260,508942496047685664),(262,309520977762821076142776508458),(267,76473265967241366862971018),(269,9335142496116479287505),(270,138554572636289),(271,9150666050928706699302),(274,596749970051835241733584781457),(275,623997044361407791259945992392),(276,15436791927),(287,75264487721597473333616847),(290,118210990121095),(292,111608618254418),(293,549472143847866410),(294,7969961829223347151000),(295,8855491110955570561071),(296,1139544311153041589),(298,508960090113048608),(303,75264598469620858474914005),(308,8855085707814941048846),(309,9298244509317503516841),(310,9187564039927108395208),(311,8485781527323014938638),(312,8855000164164052721693),(313,842269348055883809),(314,76473745659151227903459498),(317,7121285481800211308689),(324,106115557032093),(325,995358745406431261),(326,580990743364321294),(329,1139544311152943261),(330,1121520013012082833),(331,5755947163080389787713),(333,70376462409790),(334,138554573062273),(336,12885418031),(337,16913399937),(338,76473745659151227903459503),(339,16912490609),(340,292768064666468384),(341,576496490458251311),(343,563016481593196636),(345,576527829425438775),(349,132506252378321),(355,133055336538247),(359,1094477526070321287),(360,66496823744058005491163275),(363,1035947225669755014),(365,76473487328188397413654688),(371,15705383139),(381,8590934134),(384,1090000316467355818),(387,7564079388915934544008),(388,1695790),(395,75264487721597473333584079),(396,7084112739684669931552),(397,133055269953655),(404,134706416476306),(405,626472924476781960265416843416),(408,139104932995265),(409,116562259992721),(412,72845418363038630533013646),(413,139104932995244),(414,1094477526070411414),(415,132505379938449),(418,8707655931444491026493),(420,8855410050012112601245),(424,34458149440711615975153682),(428,73148498561853053369696456),(431,972895730905047175),(433,1135043458022514746),(434,8929278091649797275674),(439,9335174000420800831661),(440,941322697374924832),(441,1080987069696933920),(445,8855486620552029077654),(446,535981688145772576),(452,972895731106586825),(454,4482848325663525781442146834940040),(459,8929287110392716681355),(461,62871780292669494613074056),(462,4462667441652123926058495919726737),(472,1089988771393232974),(473,132506251927705),(474,136903761952921),(479,74961702814824861019668632),(480,549505682576826430),(481,128656685924470),(482,1117024659453255708),(483,7674696810111240904840),(484,8929278087246113333274),(485,138553901146214),(491,132503365599286),(492,102814874558598),(494,9335174031209676570792),(500,1139543211977146528),(501,1135039061318180942),(502,1139534414541709485),(503,549504032235331646),(505,563012082338103313),(506,1135035755132502042),(507,16711516313),(508,74960522079073560222245021),(509,463918595744325646),(512,12885901430),(513,1089974476467519658),(514,9150548930944343949374),(515,65287897906425678936473735),(518,1117024661466521658),(519,1085480769491648646),(525,121510397894811),(527,1089987120515678387),(530,139103321661585),(534,1253439),(535,106115422691473),(536,9335169527058078810285),(539,5050916747928557280571256409432080),(540,549505682912059454),(541,36573806464468972835561497),(543,76473745582604879591497916),(546,9335174029561348718773),(548,131954280620064),(549,1121528811319943328),(550,8633923006042299809964),(551,1035875748420378638),(552,1013430876934512797),(553,869298094256513184),(555,1117024664621359281),(556,8929260077250348269630),(558,53331280486429),(559,626471110792823555704424341674),(560,75264118786712700137881800),(563,1117025762857713786),(564,2914864812664348262417),(573,130307833176253),(574,576527830633398327),(575,8892393607402762928297),(578,644071375254192175),(591,576527830230720567),(592,139104597278893),(594,16241320039),(595,4722911471757045719072),(597,1139539363686260893),(600,65289410557456870878118033),(601,1139534414742790297),(602,123158188458017),(603,599227664146081498113868677170),(604,9150666003644001427535),(606,98416760938639),(607,56826413324833400558870668),(610,1117024658647949328),(612,4722911471756710117408),(616,1035927979517992976),(617,995357646566055968),(620,16107962497),(623,1139547610023583904),(624,76473745650166569039659176),(625,9335169527061300125869),(627,71333560175304735051579531),(628,9298276039463032750258),(634,39216931939441972540383522010923368584),(639,1135039062526771232),(640,1139534415615697111),(641,16913268829),(642,67707963330605608711839777),(643,1080987069696835665),(644,102264984453263),(645,133605830647955),(646,16913268865),(647,1135033562149388407),(651,1135030259990265888),(654,9150675058122189389886),(656,517972787932618802),(657,128655343706227),(658,74962034901242087692312619),(659,67707963330606158870315041),(661,15436013655),(662,136349643120727),(665,126997955469344),(666,76473745663680669208248497),(668,1117024664420090008),(669,1139547611231649965),(671,131954281414705),(678,70376932425790),(681,138555110064257),(683,67076383981594),(685,118761685377159),(686,64987289796530653948436616),(693,1135009371148263485),(697,1139544311555645621),(698,106114953085081),(701,1139544311555875029),(704,136355885244595),(706,1094477526070509718),(707,626472622208523650349258932396),(708,1117005965943611470),(709,1117024664419311718),(710,5313225305308541706272),(712,1013428677307007121),(713,517964540521439258),(714,8855085742450765422624),(717,1053928080886325307),(731,1035927980054863896),(735,83571004678233),(740,1089989321216409735),(769,508960090113040416),(773,1080959577744744497),(778,126458199982199),(787,1892398),(812,123155772473377),(813,133056343752823),(814,4169428079254035619857),(817,100615582834826),(827,131945757794336),(831,16242262139),(840,121506437742674),(841,14832836817),(842,626472622319213125292392939692),(847,119311441690777),(848,8855473062466563088465),(849,131951059804241),(854,1035858154086588458),(857,1139516820207960209),(859,133605831188693),(860,131951059410991),(861,88518269870127),(862,136354878636151),(863,136353804632183),(865,136354878374007),(866,7084112736384255787025),(867,481917598943272974),(868,837728357784608782),(869,73450729886136376067539078),(871,1094477525801844870),(872,16913465473),(873,118211527385238),(875,9335146978823103701131),(876,869290946961080477),(877,102266796662930),(878,139104596893867),(880,12953419929),(881,1085491219751624864),(883,1085491219751575712),(884,1925166),(890,1139534414675706009),(891,139103322218696),(892,1139531664957218976),(897,14362787959),(899,1139516820342284448),(900,13893058683),(901,106114617417881),(902,563016481593065532),(903,16644751479),(904,16643973175),(905,16644489335),(907,1139516821147631770),(909,1117025761380720704),(911,72846045642424522569351201),(912,1139547611231699122),(918,9298172437973059895374),(919,1139547611231748312),(921,138555109933185),(922,16644833409),(923,136355549806721),(924,1117015865105063990),(926,1139543209829310624),(927,15704998011),(928,69520318997304185065316385),(929,549497984585973839),(933,133056611278947),(934,1117019166458519654),(935,118211795427475),(938,138553498763357),(939,8966158069546815512711),(940,481941790816600143),(941,136351657074840),(943,517946946456313882),(944,6494024117452704669832),(945,136352328237229),(948,7969930299079226892424),(950,4722929492202868924445),(951,123155504037921),(954,806209208646557718),(955,4353895506245625176086),(958,4353895506245625200687),(959,9039454100151123853362),(961,63225878470694),(962,4169243409676597600270),(963,1117027414004408500),(965,752166013118111794),(969,4353823448651587272729),(970,1085491220020134095),(972,1139544860908855483),(973,68727396507707),(975,9335169527061702738093),(976,576514084792107040),(977,1053909389188677711),(978,1013428127551529110),(979,7084252354570109820987),(982,995413729243398294),(984,972895731106144403),(985,123709622509772),(987,136904298930380),(988,136352328163480),(990,9298280542513307254996),(992,9187577558973267247304),(994,16644923521),(995,8302007728900404797600),(996,106115020226720),(997,8855306449626147848336),(998,123709555318944),(999,1094477526070542490),(1000,869297544030929050),(1003,123709823721632),(1007,576529479028400157),(1013,136905573990569),(1014,1094498968359362743),(1016,1013430876196315281),(1018,68727396376638),(1020,1121520016703504534),(1026,123709622419609),(1027,549497984988602410),(1028,134702725243050),(1030,1040449725315375251),(1031,1099011914909311159),(1032,1035951071812313184),(1034,61057026490673648194666635),(1035,8966176068551893532811),(1037,8855504605810728960144),(1039,56826413428426639160983694),(1040,9150670557826466250928),(1041,1121515618388508818),(1042,1085491220020134100),(1043,1139534414675976345),(1046,118761685926023),(1047,8486475169637500305608),(1048,74051429380895937810751580),(1049,75264635363109005894017224),(1050,1121520017039089872),(1052,130307229155533),(1053,1121529913046130869),(1056,1139547611231781084),(1059,4464580493531110973495),(1064,16644972663),(1065,1040450275608510671),(1068,4353697344013394558998),(1069,563008783468085327),(1070,7600707110802758688810),(1071,70376932425787),(1072,123158255870139),(1074,1099011914909532372),(1076,73450582442805770187129014),(1081,9003105611335123452051),(1084,133605831123122),(1087,9335151511563212128460),(1088,1094498968627724434),(1089,9187573055923462873301),(1090,869291496716894365),(1093,123708816728209),(1095,1139540462862344379),(1097,1040449725516660871),(1098,9187559539076595622088),(1099,136902151143596),(1100,16711688364),(1102,16241320023),(1103,6604483882421530288210),(1104,1139544860908806301),(1106,1892458),(1107,103915929870504),(1109,58829241442374),(1111,1085473625619144864),(1113,10470252679),(1114,118211594018951),(1117,139103053611165),(1123,1089989871509602502),(1124,1080990366620901488),(1126,9335137974920840192145),(1127,972895730301067417),(1130,1035941176207663182),(1131,1053968768856678506),(1133,1139516821147566234),(1134,1040450275608019079),(1135,846779546028187787),(1138,1085491220020125856),(1139,133055337078985),(1140,1089998117913944265),(1144,508960090381475872),(1146,1139544862318362829),(1147,136903762043084),(1148,15503171707),(1149,9298280542513307295960),(1151,12684984488),(1153,1139539913106481325),(1154,1139547609687875765),(1155,8929070911221921120426),(1156,626471715514145429128184512692),(1157,1090000867967975594),(1158,76171514204260216671445193),(1159,131957099831405),(1164,139100905865373),(1168,9335174031209408135340),(1171,1094478076094898330),(1173,53199119357155448965939336),(1175,1139544862318100653),(1177,9335174029561080512725),(1178,932325396946477190),(1179,113809252556943),(1180,1139544861915488429),(1183,139101174472872),(1184,123160135016604),(1185,9334921798840191492241),(1187,132504104632497),(1189,133055471313042),(1190,1139513522210095258),(1192,8966090515553747280019),(1196,1139547610023698649),(1197,1139547610023592096),(1199,1139544312226742453),(1202,9335151511563211866289),(1203,846779546028318867),(1205,136902151217339),(1208,1013428126947156118),(1209,74962293209714411527602344),(1214,123709890822301),(1215,65289927079803932852248712),(1216,1139540463198052540),(1217,133605831155925),(1219,119311374639250),(1220,1094478076094881962),(1221,1013430876330262673),(1222,106114483200145),(1226,103366643761299),(1228,544971292731113504),(1229,85771571437601),(1231,1117024662808698958),(1232,7933036814230610911367),(1233,1103514961828012178),(1234,842273747646120104),(1240,8634085135073625366571),(1241,968391031765778567),(1250,8486511180284925698087),(1251,8302030247448095752349),(1252,4353823448651587174425),(1258,16644964481),(1259,79170139185167),(1260,113259361722383),(1261,12215238719),(1265,95664424280114),(1266,16912228445),(1268,1013429227197423769),(1269,549472143847800861),(1275,486447588594638895),(1277,134155586650226),(1279,824256600088977543),(1280,1135043461848514738),(1284,12550840490),(1286,121510397894802),(1289,1135030814645682332),(1290,1139544859902181549),(1291,73450730012249808406995078),(1298,1974499),(1299,9298172441827256565916),(1300,1139547611231781052),(1302,15705333967),(1305,9335151511563211866284),(1306,626471413208682846405227020459),(1307,8633913996085943459883),(1308,1139516821147631786),(1309,138553297805468),(1310,1022384192871030826),(1313,7969961829223346929810),(1314,123709286916241),(1315,96217066512527),(1316,1974335),(1317,1139540462124204220),(1318,16711360566),(1319,14362550391),(1320,2064507),(1321,123709890822267),(1322,132503232192657),(1324,1982587),(1325,9187564045973885362352),(1328,58829241442318),(1329,1974318),(1333,111612913737874),(1334,16912957563),(1335,106113677393936),(1337,8597218685024632193230),(1340,1085473625149415592),(1341,1085491219280551951),(1342,136902151078056),(1343,15771557943),(1345,123154966519841),(1346,8302025744398761451680),(1347,1013428127618662560),(1349,123158188392481),(1351,4612235521361185693788),(1352,576525630670757950),(1355,576514084792041504),(1358,62126769430560),(1359,1121529362552316105),(1369,8855450582408893153424),(1373,103366643605651),(1374,10469466139),(1376,914334090999971996),(1383,1094478076094898346),(1385,136901479989416),(1386,15704121419),(1387,788210208870621322),(1388,35667112099758000954531865),(1389,16711606444),(1391,9335169527061367193780),(1404,76171182140358783877128334),(1406,1008927826727501980),(1407,508942496181911584),(1408,1013430876934668495),(1409,1121528813467697312),(1410,123709823328401),(1411,1139547611231649980),(1412,4612194960923368480800),(1413,486447588930183215),(1414,4612194984014454939695),(1416,4501523500931586908202),(1417,9187491980133442781341),(1418,1121520016233332893),(1419,9335174031210683621558),(1420,950361788171845811),(1421,1139544311153205436),(1424,1121531012490952864),(1425,16980476085),(1426,126447528566823),(1428,1139534415615631505),(1430,9187564039927443488925),(1434,16913350779),(1436,292759817121046542),(1446,9335174031210079502548),(1447,128657893843040),(1448,8633923006042031358099),(1456,846779545692635274),(1464,66498483964537087903039633),(1465,4787193422950786419182440184782988),(1467,9335174031210683146397),(1470,114906146398222),(1474,103916399558813),(1476,1917051),(1478,16644882551),(1480,1099011914909302966),(1482,98967926169768),(1483,16241836151),(1484,126456051982451),(1485,563012082338488352),(1486,8633945489401927565418),(1488,9335151511563211907253),(1492,66800715464475091397607563),(1494,8855491099955487432747),(1496,15772074103),(1497,1523835),(1499,1135035761441341487),(1500,869297544030847121),(1502,16241868923),(1506,85772108308513),(1520,136355684073591),(1522,9298212957725321977899),(1524,1080990362393010288),(1525,1040450275608486038),(1533,14362271859),(1534,1080990368768385136),(1536,9150512881256066572303),(1537,463901001410535438),(1538,130304208887976),(1542,1053939631262097546),(1543,3800421136337515962385),(1545,8929287110393790283914),(1547,1013424279059169433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59a0d9c1b30341 0x5340ef81e7172e 0x68413d840085c3 0x9ee2498b3501fe) (w 0x9ec4ff83f70e25 0xb8412d80d70012 0x124c2fa85fd0bee 0x4d40d98b8511be)) (q (w 0x9ee24681a104e6 0x259c2468ad715f1 0x4dc0b2804d031a 0x3fc46f827b01e6) (w 0x9cc0d98b850926 0x9ee04a84be831b 0x201a170c4cd151d 0x202433f874b02be))) (q (q (w 0x28cc2b985ed0be6 0x4d40118499092e 0x2e1424684930bea 0x174012892a85d3) (w 0x3cc09b89670012 0x2e140c688df05d2 0x3fc0d081b304e6 0x29605285b4831b)) (q (w 0xcdc52283470691 0x6ce4458a870f66 0x2ce2139c2290a99 0x24dc2f2859902c2) (w 0x132a030c05500c2 0x7b41ab81110846 0x1bdc4be8bb68223 0xd2624a8b8c85d3)))) (q (q (q (w 0xc7c1a68b890491 0x92624883cd070e 0x7c2b082b30bcd 0x1bdc52982e90bfa) (w 0x17dc2f982490592 0x122c24a84910bca 0x37c18a814d0932 0xace0f086d08493)) (q (w 0x4442f580610bd1 0x17d418a8031003e 0x44624a85f280c3 0x1842f382e989f6) (w 0x8fc12440618922 0x40308349074e 0x145441885fc80c3 0x152c1e684470e5e))) (q (q (w 0x17f211fc8a50aa2 0xf3437b897d052e 0x8fa124c0310bd6 0x1c3c4528249076e) (w 0x17dc03082290e06 0x17f41e6827080c3 0x17ac4be85cd0dee 0x8fe01888a50912)) (q (w 0x9262fb806103a1 0x17f4529814d0912 0x294c17d42718dee 0x8fc1388b97052f) (w 0x1bdc2fe85f70ac2 0x9c655e8592847f 0x17a21a4c3bb0b21 0x8fa1b6c34f02ba))))) (q (q (q (q (w 0x129417d423f8912 0xe664a382b886f3 0x8fc2f98a5306f1 0xef637b86d106f3) (w 0x294c0a681d10bed 0x17cc25286f70bfa 0x1b8c00941d1847e 0x112c2f443d3874e)) (q (w 0xf4c2f7834f02ba 0x17341e68379016a 0xef42fc823f12fa 0x45c2f5415d83a2) (w 0x5342fc84a502ba 0x8fc2f986f70bfa 0x5341368272822f 0x12bc37b82b314a6))) (q (q (w 0x57608b823f0816 0x12bc37b82b3052d 0xf4c11481d1822e 0x7420aec23f02ba) (w 0x92411f815d171a 0x1bdc52985fd022e 0x1bd4080415d829a 0x29605285fa83a3)) (q (w 0x109408180311132 0xf6c5228a8707c6 0x8fe24c85ed07be 0x8fc38384250205) (w 0x1b8211fc3e30be6 0x8fc08080930e0e 0x239c543423f87c6 0x92637b83df0002)))) (q (q (q (w 0x9b64ec844f0bd9 0x17bc1368321082d 0x7442f288050492 0x8fc1ef83e30202) (w 0x8fe590854683a3 0x9b60c181850a89 0x614139ca290bf1 0x231c2f742978306)) (q (w 0x9b41f185cc8567 0xa2e13682970516 0x155c067825d0bd1 0x29641e6817b069e) (w 0x60c0c28a2904da 0x5ee2f782970516 0x6d425282b10c79 0xadc0a68a590016))) (q (q (w 0xb64165841701fe 0x28a40bd88c70dee 0xf6c0c18185033e 0x296428e417b84da) (w 0x1bdc16582c90002 0x1ee43b180ad071e 0x1bd4000428b8016 0xc415b875b05b6)) (q (w 0x9b60bd826d0516 0x1bda102c2050199 0x13543f5428b888e 0xc414880bc852f) (w 0xde601f831285b7 0xaf415f84e510fd 0xfde52c84b6877b 0xd92221c9d508f9)))))) (q (q (q (q (q (w 0xfda1b2c3150cfe 0x1edc21f43b18762 0x1fe40ec83650762 0x128426683ed0652) (w 0x97406789951206 0x15140c082590432 0x148433a4365850a 0xec632f86850cfa)) (q (w 0x240c33f803108cd 0xc422443f786ca 0xc7416a84970bca 0x3fc1fb882d070e) (w 0x1e1c1de84110826 0x128409a83650b02 0x60412c84791206 0x116218ec2850a8a))) (q (q (w 0x53424a8a590062 0x7a41c180f886cb 0xd741f683650f5a 0x265412e825907b6) (w 0xc741f18181050a 0x3e618e83db01be 0x12642f286bb082d 0x3c0ec80110762)) (q (w 0x52c19481e90cb6 0xf6c26680df062a 0x12643db8031063a 0x4d407c8adf0a82) (w 0x461f68495050a 0x12640088219001d 0xa1409a80f915be 0x304a007c491062a)))) (q (q (q (w 0xfb423a816b072e 0x5ec2734011850a 0xa141f680350f6e 0x259c0b2825d01b6) (w 0xa1409a8adf0936 0x3c008831d07c6 0xec40f849a806b 0x6140c08b6104ba)) (q (w 0xf8c008800f006a 0x23a201ac285063a 0xa6c324403b8f66 0x53432986f70076) (w 0x1d0c30440db87da 0xf341a7829b0542 0x4406d849714b2 0xd4018800b001e))) (q (q (w 0x3e2fc85ef063a 0xd4007803b0ded 0x296a007c31d07da 0x5ec1ed86f70576) (w 0x3c3cf84790f6e 0x3e14283ed063a 0x249c0bc8181042d 0xa140078acf0186)) (q (w 0x460028a16801f 0x96c12e81e708a5 0x2c1c14b88fe806b 0x3e6210850a81b7) (w 0x52e1a983a30715 0x15320f4c3e51635 0x130a106c161041a 0x17ea10bc54315fa))))) (q (q (q (q (w 0x17ea12dc5ef0992 0x96c3508b89035a 0x36a0d6c5f10e6e 0x9dc4c4425b8a76) (w 0xc7601884b48543 0x10020bac39502e9 0xc42f543298062 0xc5400f831a86cb)) (q (w 0x7c52c83288637 0xaba18dc31b062a 0x18c19442af879e 0x14ac0da43298636) (w 0xc42f78063029a 0xe9c1af41b5892a 0xe0c18d81b50707 0x2c0a682b0836b))) (q (q (w 0x63c018848b0c16 0xe0e05885c88637 0x12541c1865b0651 0xca454e8bfc8707) (w 0xd12194c4950916 0xc1415882ad033e 0x23dc19980511342 0x7c2488177026e)) (q (w 0xca41af80b11366 0x534111822d0706 0xc40058003062a 0x12642f2831b031e) (w 0x8bc18e405186ca 0x17d2028c1b500a2 0x12445c440b18d92 0x22c043833c82ef)))) (q (q (q (w 0x6d60f587ed1102 0x2c2b485631739 0x3fc05d8416860b 0x66408183a90126) (w 0xc408180ad0177 0xc7607f84168637 0x211a194c39306f9 0x27a4209433d8882)) (q (w 0x3540644345882a 0x128444c40d584fa 0xdf63db84d507be 0x104a1c1c6c50bed) (w 0x20d428343958002 0xe9c20b43978642 0x17bc24580008763 0xef627b85f909fa))) (q (q (w 0x21a41a683cf0e85 0x19ec2438a2511ae 0x13dc2fc855104b6 0x199c245864d048e) (w 0xef427e85ef106a 0x13ec244820b0d86 0x19ec1e7832887ef 0x13dc2fc83a10106)) (q (w 0x20d433383f70756 0x1b0c1de84fd0bde 0x20e27d84890416 0x1d0408284370bb5) (w 0x20c07f8105821e 0x199c1fb83af0b6e 0xef427e85ef106a 0x13ec244820b0d86))))))) (q (q (q (q (q (q (w 0x13ec08285b68107 0x41607f820b0d86 0xd04087c353105d 0x43a194c3a70576) (w 0x20ba087c2bf0742 0x8ec31e43418712 0x1b0c27d8113020a 0x19ec1e78a970416)) (q (w 0xc841de854b04b6 0xcfc26883290cce 0x17e4361848b021e 0x20c27e85ef09ee) (w 0x43e24484fb0416 0xe4c1d781050109 0x199c190854b021e 0x122c27d80830652))) (q (q (w 0x13dc2fc84890d86 0x20e10584fd0bde 0x16c2042c4fb0be5 0x4f41588689035e) (w 0x6ca082c5590a96 0x1fc43db410f823a 0x4941a241138826 0x5940078014835f)) (q (w 0xac60928c168367 0xbee2b384ed05f5 0x104441283530681 0xe542fc43898f2a) (w 0x96c145872e872b 0xe861f184128517 0xf21d5c35d1485 0xcac48288391212)))) (q (q (q (w 0xf6018888f0f32 0x22cc1198c0504b9 0xa5c4a887a50166 0x9f401880011452) (w 0x2e4449c84228657 0xc414584d51242 0xffc04e43bd8466 0x1a54519410b8216)) (q (w 0x17cc05285ec879f 0x1354052c6e10062 0x1264249827d1466 0x2a21fbc497091a) (w 0x6b21ffcb070836 0x1d6c2168125085e 0xfdc0b287d107fe 0xc424b848d0046))) (q (q (w 0x9f424982b901fe 0xa8426e8a348047 0x6fc0db81b1026e 0xf3a011c27d0046) (w 0xa94201816f091a 0x5be13e80230062 0x8c0b781650029 0x227c38b40238062)) (q (w 0x1334447834f0d22 0x5ac36e81810cfe 0x17bc2fc889d002a 0x13543ad40158062) (w 0x179a0b7c0310dba 0x6065c485fb0886 0xa2c21141ad89aa 0x102c0d6807b0152))))) (q (q (q (q (w 0xd6c011803113b6 0x5bc13e899502fe 0xdbc05e407b802a 0x4d413e80310572) (w 0xc4583875a835b 0x6b403d81b784fa 0x2b0422f407b802a 0x6b40db80e500f6)) (q (w 0x9f40b787d104b2 0xb94073407b802a 0x2dc15886f7100a 0x114c1f189951166) (w 0xc409280350df2 0xfb400a813504fa 0x1ec198875a806b 0x17c201ac031006a))) (q (q (w 0x150426680418082 0xae411d81850d7e 0xc401a827d0bde 0xd402085ee80f7) (w 0x106018823b0d7e 0xf3439b84a70be1 0x1042668799125e 0x3fc01a827d0bde)) (q (w 0x8ec2fd823b00f6 0xbc1b880708083 0xadc4a088b3097a 0x4ac514818b079a) (w 0xcc458384d901ca 0x1f4409881350486 0x9640d680ff006a 0x9f400a804102de)))) (q (q (q (w 0x5601a85f10062 0x10ec2f9402f9132 0x276c2da85e70bf6 0xbc01185ef0bca) (w 0x28c30e40238062 0xc42f340358b8e 0x1c624480228083 0x534038802f0301)) (q (w 0x1b84011848f0062 0x15b44d84015802a 0x17942928331175a 0xbe2b683048047) (w 0x17ba038c23b0015 0x284c1e988590146 0x19cc09d8b03165a 0x76c03884890b8a))) (q (q (w 0x152c19881e1016a 0x19a400580310c36 0x2392038c67d005e 0x1bda03dc3e90a02) (w 0xe9c483825b0656 0x54255823b088a 0x2f92073c03104fa 0x2c01186290ac6)) (q (w 0x8e2fa8161031e 0x5be2fa81610bd1 0x4dc0d683a904d9 0xae420181e702a6) (w 0x5bc13e80151472 0x57c00580310a9e 0x20840e5805282df 0x1ecc15d88e5061e)))))) (q (q (q (q (q (w 0xe941cf8553115e 0x5bc0af800b074e 0x282413581368303 0x10240058553115e) (w 0x6b64a3800a8317 0x16b401a8021027d 0x6b400580310b8e 0x17d40b182ff07c2)) (q (w 0x62c1dd85ef0726 0x7240af816f0302 0xedc1b582c30016 0xa9c0af816f0316) (w 0x12b410e402182de 0x8415c827908f6 0x62c204800b0a26 0x62c119815f02de))) (q (q (w 0x860b7815f0016 0x195460083fb0cf1 0x1cb4607867a827f 0xd1c0f1813f0abe) (w 0x122424584150642 0x4fe2f78553093a 0x58e00588af026d 0xd40c5c77504b1)) (q (w 0xc42a7854b0c3a 0x28c0c541ad8016 0x6b42b086210b96 0x8e40b1813704f2) (w 0x153c2a5813f0776 0x6042f780211412 0x57c0b7800b0062 0x58e2c486568043)))) (q (q (q (w 0x1adc2fc834f006e 0x105c20982bb079a 0x2c11c84890846 0x22bc02940378dc6) (w 0x17d40af80370016 0x4a01bc02102de 0x104c37380538912 0x8437180370bde)) (q (w 0x5cc5dc821c806f 0x1f3420983170002 0x154c00585ef082e 0x16c42b085ac82e7) (w 0x18842b0861c8303 0x172a0c5c00b0062 0x5cc2a7854b0f26 0x2c2a9823b0316))) (q (q (w 0x158401a8210835b 0x8ec12c81d9035a 0x8cc11c813704f2 0xdc2a981730316) (w 0xc42a7854b0042 0x860b7815f0016 0x4ec2a7854b1391 0xdc11d85b8806f)) (q (w 0x58431583630016 0x1b9c2458052806f 0xdc2f783a711ca 0xd8c2b0862f0912) (w 0x5bc0108a3717ca 0x17d40b0800b0062 0xde225800a8043 0xae45048153026d))))) (q (q (q (q (w 0x22bc01b873304fa 0x14d448340378016 0x1cdc13e84450572 0x840118037053a) (w 0x860af800b0062 0x23dc10b82e70e5d 0x28a4583830f01ca 0x236c222890709aa)) (q (w 0xa7439b827d002a 0x2a011c00b0062 0x8cc005403781ce 0x8c01b82a280a7) (w 0x17a44ea802102be 0x104201bc5f502c2 0x12b423b87b30002 0x1d320b7c57b0576))) (q (q (w 0x5ba0b9c4890efa 0x90c0ad848b144a 0xc415b8a090806 0x5413e80b5024a) (w 0x2d42f486d10016 0x17d40b08021006e 0x56e39a802182be 0x56c19880210a19)) (q (w 0x19a2010c00b006e 0x67c146402f805e 0x153c0698192806f 0x34e00581cf033e) (w 0x157c30f415b8042 0x2d436841618c42 0x64e2b085ca82df 0x7ca0d6c15b0545)))) (q (q (q (w 0xc429a81b78466 0x6b40ad89d50016 0x72620f824c837f 0x275429a823b074e) (w 0x6fc00a89650402 0x6b40ad800b0062 0x268c0038c0c837f 0xc44b28445120e)) (q (w 0x14d40db85350016 0x2c01881bf0e6e 0x56e0d6815b031e 0x7cc2188b5103e9) (w 0x6b60fe800b0062 0x1ce42a7854b02e5 0x764198800b0062 0x28f405441738016))) (q (q (w 0x301401186db011a 0x7f42a48a2908da 0x1cdc11c8031005e 0x14441c540238016) (w 0x9d409b8abb0dba 0x7cc0fa841f002a 0x5cc39b82390046 0x7f415c80210062)) (q (w 0x1fe2011c15b0016 0x107c0d680151576 0x2c01881f303ea 0x39c1de402f83fa) (w 0x2c1c514840b180a 0x2c4ea80e78472 0x6b62a7826e82e7 0x1060d680410015)))))))) (q (q (q (q (q (q (q (w 0x5cc244848b13b2 0x7f40118127005e 0x840c7800b0572 0x2d4151402382b6) (w 0x2c15c850d0da2 0x19d2011c02302b6 0x1032017c67b0ac2 0xa3c09b82390496)) (q (w 0x2c2a482a304fa 0x7fc13181d90042 0x25ac0f9415b8046 0x2c01881e1095e) (w 0x56e0ad802303fe 0x586005803102c1 0x17a20adc15b0da1 0x98c0ec85490496))) (q (q (w 0x2c011827d0042 0xcc439a415b82b6 0x14340ad800b02e7 0xa3c44c41b782b6) (w 0x2c39b829d037f 0x8e011815b036e 0x17e20adc5491621 0x840b0815b1402)) (q (w 0x6de21484230046 0xa242e781f907ad 0x8e4038815b0c42 0x8401881b703c2) (w 0x2c131850d093a 0x1c6005896b0bd2 0x4ec245846902c5 0x153c038816103c6)))) (q (q (q (w 0x157c33c40718042 0x225c0adc4890cf6 0x586005827904ee 0x12243158b110c31) (w 0x2c018854903c2 0x1c40b082630042 0x1c6038815b0a1a 0x143413588e5027d)) (q (w 0x2c09387c8827f 0x122411d845482b7 0x8941e384ad05d6 0x2c09381370312) (w 0x1434038815b068e 0x49c11c813e82b7 0x143403883470016 0x5bc15c407182b6))) (q (q (w 0x34c038850d0016 0x132c2fc40718042 0x4fe24585ec81a7 0x4d409883f90e79) (w 0x150a0adc3310062 0x5cc0384161840e 0x8401b41638016 0xae40928242806f)) (q (w 0xcc40b7c00b0062 0x29e44af81738016 0x128c0dbc00b12be 0x2e20f0c07102c6) (w 0xaec24482b103ae 0x42f784c7069a 0xc426e825107b6 0x4fc18a800b0046))))) (q (q (q (q (w 0x7840b7807102c6 0x2c19881b708ee 0x58a05cc07102c6 0x1c20b7c07102e6) (w 0x166c09f416182c2 0x5cc22685e882e7 0x63c0b083cd07c6 0x58c03884790046)) (q (w 0x153c42e402382de 0x67c09f83150042 0x8e0058023039e 0x26042a08b2309c9) (w 0x2c03881630662 0x1c449f80230172 0xaec23f40238016 0x58c1ed847b0dee))) (q (q (w 0x2c03880230396 0x29ec537841480e3 0x2e61fe800b00ae 0x2e424480210081) (w 0x10609f816300e2 0x49c09d89d9032d 0x179c24482b90be6 0x58c01181cb0082)) (q (w 0xc42a7813f062a 0x1ec2011c0210016 0x5438b80c901aa 0x153c09382688083) (w 0x2c15c80230042 0x1c401184d880e3 0x14d42fc4071806e 0x1a0c2b0867c8173)))) (q (q (q (w 0x1e1401185f68193 0x8c0c080210a9e 0x3ac17880c881ab 0x8740c3800d0642) (w 0x35409380370472 0x4ec017849507d6 0x62c2a980710016 0x64a01bc023053a)) (q (w 0x2c01880350146 0xdc0cb40358316 0x154c11d80210a9e 0x6fc01bc0230016) (w 0x2a051c00b00e2 0x27ac1e240c98472 0x9f414880a3081a 0x15240388263006e))) (q (q (w 0xde01180210016 0xa8a038c02313a9 0x1c2051c9d909be 0x138415140c98192) (w 0x32403880230016 0x2c35980a28193 0x179c35c86ac8147 0x276424a80210062)) (q (w 0xa8c00580a3024e 0x8c01b80710192 0x5ea010c02309b2 0x206c0e9823f12b2) (w 0x8e00582b702a6 0xde58389590779 0x49c4ad8b290225 0x28e26e8ba080e3)))))) (q (q (q (q (q (w 0xba064c93f0015 0x153c2a5848f0eee 0xbe01080350316 0x4bc00980011219) (w 0x123c20984170922 0xbc2f74035874e 0x225a017c021006a 0x63c01780710f96)) (q (w 0x8c15c40358016 0x1c40c78035051e 0x84243800b005e 0xbe24380208047) (w 0x72201ac48f0041 0x124401e80410002 0xc400a83a700a6 0x8c05a800b023e))) (q (q (w 0x57c609403d8042 0x1c2088537035a 0x290c1a082bd0a2a 0x2764018882f14e6) (w 0xd415180210922 0x8c0058127016a 0x57c0d64041874e 0x145417c85371216)) (q (w 0x239c16e80070822 0xd6446383ab057a 0x24cc24889d90062 0xf401b8041074e) (w 0x2d401a82a30042 0xd60058023024e 0x2c2a284751131 0xf3413840418042)))) (q (q (q (w 0x17e401a85ef0082 0xf42f4811f006e 0x2c01180b50546 0x179c011800b056a) (w 0x82011c00b0062 0x2a011c0230f8a 0x17ba01ac023046e 0x206c1fd85450492)) (q (w 0xd406482b9031e 0x131402b81250b16 0x2c413899f0972 0x123c0118553084a) (w 0x8c11d802f0042 0xbc26c40218016 0x442040218042 0x179424689d48047))) (q (q (w 0xcc4073402f8042 0xd6005802f0466 0x136201bc0210611 0xf6005802f0662) (w 0x1063db85111429 0x2af41e482dd0565 0x47c2a485150f82 0xdc01a81b30bd2)) (q (w 0xcc438380411266 0x2c01e8497005e 0x10743bf80210bca 0x152c2a484970be6) (w 0x6cc2f481db0bea 0x1c1c2f380350bf2 0xc401e80210bca 0x226401740358016))))) (q (q (q (q (w 0x179424980350016 0x8e4005893f0042 0x179424689d50016 0x179424682a30042) (w 0x86202800b8042 0x2a42017c00b0a99 0x442fc40358016 0x16440008b048023)) (q (w 0x24c07f8a4f0752 0x153201bc1990206 0xdc0a6842514a2 0x2c0cc80930206) (w 0x17f40dc85f6806f 0x1060d0876e807b 0xe0a029c3fb0795 0x17f42cc85e9021a))) (q (q (w 0x16d202bc5b50bd6 0xba05ac599021a 0x2052064c14d14a2 0x2d3444e40d580b2) (w 0x2c24f40e78d7a 0x43628d865681d7 0x17ea093c00b08f9 0x1b3c2fc412f8b7e)) (q (w 0x57e2578426827f 0x17e20b0c4c10bf1 0x12bc1ae41638976 0x5ce00587a082df) (w 0x17e20bdc4d50bf1 0xd5c2fc418186a6 0x62e0058530830f 0x17e20c9c00b152d)))) (q (q (q (w 0x135c2fc419783d6 0x6b60f785f88343 0xab20d9c1ed0bf1 0x12bc38d41b78016) (w 0x6fe25787bc8373 0x17e20e4c7ed0bf1 0x21042fc41cb902e 0x74e2c285f8839f)) (q (w 0x17e20a4c00b0291 0x12bc463417f82fe 0x76e44185f883af 0x17e20f0c00b10bd) (w 0x2c3ef41e390f2 0x7ae25788e883cf 0x17e20f6c4af11cd 0x2c0a741ef90ca))) (q (q (w 0x7ce4c185f8829f 0x23ea0fac4af153d 0x1c842fc41f9895e 0x80600582aa83fb) (w 0x17e2103c4e90bf1 0x2b3c2fc4211901e 0x8762578586842f 0x17e2112c8730bf1)) (q (w 0x2c5c2fc423f960e 0x92e257865a8493 0x138a126c4af17c1 0x2c3b64269895e) (w 0x9b636585f884d7 0xca12fc25f0bf1 0x12bc16340338016 0x7ee25781fa84df))))))) (q (q (q (q (q (q (w 0x17e2138c4af1779 0x12bc10d42758dae 0x9de28585f88437 0x17e2000c0010bf1) (w 0x30c2fc42798eae 0xa265bb85f88187 0x89a146c00b0785 0x2c14d4227895e)) (q (w 0xa763e785f88537 0xd62150c4af120d 0x2d342fc42a3895e 0x2a605485f8854b) (w 0x17e2153c72f0bf1 0x249c2fc41dd83ba 0x41e08385f88557 0x296200fc01f0bf1))) (q (q (w 0x12bc18042ad895e 0xad6257894a8567 0x17e215bc4af0cfd 0xb3c2fc417982f2) (w 0xb3e41d85f8858f 0x17e2030c0610bf1 0x36c2fc42e78a76 0xbae49085f881b7)) (q (w 0x17e201dc4af0075 0xa4c2fc425184a2 0xbe61ee85f88527 0x45a14bc2970bf1) (w 0x2c28b4117895e 0x7a60f485f885ff 0x17e207cc0f90bf1 0x96c2fc43018652)))) (q (q (q (w 0x52e0a585f884b7 0x17e2005c00b0419 0xdf42fc41b5836a 0xc161c485f8841b) (w 0x17e2145c28b0bf1 0x28c2fc4317877a 0x8e01185f88147 0xba01bc0370bf1)) (q (w 0x13e4017432989d6 0xd1e279802e8657 0x17aa1a7cab302dd 0x13ec017429f853e) (w 0xd5e27b802e86a7 0x6fe1c58355037d 0xba1acc2ad005d 0x38407d435b829a))) (q (q (w 0xf440b940818102 0x316062806e82e7 0x90214cc1830531 0x2a14228435d8406) (w 0xcbc5434363823e 0x47c1b1897d07c2 0xd8e4e38412865f 0x2f42a284731009)) (q (w 0x47c14884510956 0xc2c2a240bd87c6 0x1b0a1b5c2870966 0x8a1b7c20b0912) (w 0x13dc23c836f0916 0xba011c4fd0bde 0x2e24017436f80c6 0x8e14f84870046))))) (q (q (q (q (w 0x8a14fc0ff0e7a 0x292c4b9415b82b6 0x151412181251282 0xcc423c8131026a) (w 0x82c147873d038a 0x1e0c2f4413182b6 0x56e55e875e826b 0xb9a011c1310045)) (q (w 0x39c146413183ba 0xf9459184710846 0x22ec015855d0bde 0xf9c25a80ff1516) (w 0x1da073c48b0912 0x1d20e2c1c7009a 0x71409b81cd081e 0xcfc015848b01ce))) (q (q (w 0x3fc54584b51176 0x39e1f28007000a 0xa7c46686e10edd 0x3fc07380310bce) (w 0x17c43708bc481cf 0x66401885e7053e 0x1c7a073c0e7038f 0x77607f81c70522)) (q (w 0x2dc10982cb1649 0x2924017401d803a 0xeb438784871712 0x12d401581c50676) (w 0xf9419f83e70586 0x2de07f81c71516 0x24dc523840700c9 0x1dc03a80f10092)))) (q (q (q (w 0xbb4389801c8427 0x179c0508b230952 0x29542f28221040a 0xcec05b82130382) (w 0x12d419f802b038a 0x39c52480ff1516 0x71c1f283e70586 0x179c14f86e0803b)) (q (w 0x7600e803103ba 0x179c05bc14d06ad 0x7065c4803101cf 0x1c0c47b8447054d) (w 0x70401780850e22 0xb0c01885e7029a 0x7065c483e507ce 0x22620e3c4910001))) (q (q (w 0x2ecc1e085fb0512 0x17cc0a681c7002a 0xd6a0eec5f7091e 0xc45d88213855a) (w 0x70600e81c103ba 0x7020eec4f706b1 0x90e1f184b507c6 0x541b6428d8206)) (q (w 0x17341a18a870bde 0x3fc1ef81170202 0x45e1468243079a 0x45c146cbc50be1) (w 0x57c21e41178486 0x8ec09a82690272 0xb8c16c803b002a 0x3fc37b82b103a2)))))) (q (q (q (q (q (w 0x179c32c83df022e 0x45a01dc0930062 0xee01d80930dc2 0xec08b812302b9) (w 0x4e6138835a826b 0xc42f384f71286 0x45c01d81350332 0x1e9c323403b81fe)) (q (w 0x8a401741178ad6 0x24d4545415f829a 0x90e0bb815e83a3 0x90a134c17706b5) (w 0x122c0304243892a 0x5340178b8d106a 0x90c06f849502ee 0x53424a85f3068e))) (q (q (w 0x14fc57f427182ee 0x17dc2088337016a 0x53413883670f2a 0xe0405680310bd6) (w 0x13cc08842718486 0x5dc0a683ee8223 0x44401885f10bd6 0x44612182710302)) (q (w 0x17f410cc21903f9 0x108c24c85e51612 0xc42f584950066 0xa3e24585f706be) (w 0xce01984230431 0x5bc14e828f0bd1 0x17c417b80450086 0x2b40188271096a)))) (q (q (q (w 0xe041af80090222 0x15a021c243010e 0xce018801f0066 0x124401984f30801) (w 0x17c40bb84950be6 0xc424580ad04e2 0xc54121838106be 0x16c199831e8067)) (q (w 0x4440218033008b 0xe041af83850012 0x12d2019c0870486 0x15e07f8043882e) (w 0xba088c11505a1 0x15ac311402f966a 0xd4c2f94115822e 0x12445c480330bce))) (q (q (w 0xd6a019c495029a 0x7dc16141179712 0x16c02282f30072 0xd9c06f40398666) (w 0x6be09281af082e 0x20fbc033070d 0x2ea407d416f82de 0xb040b7404b8096)) (q (w 0x20e04181e08433 0x90e0a681490bdd 0x96a093c14d024d 0x1e2a138c393079a) (w 0x17cc0ec819d09f6 0x259c24b8259148e 0x5340de889902ca 0x67643080310bce))))) (q (q (q (q (w 0xa8407282e705fd 0x226409581650fa2 0x10401882b90466 0x29f2020c19d10c2) (w 0xc9411c80410362 0x17b40ce85990be2 0x1062f4823b0932 0x208a072c18d1505)) (q (w 0xdfc16b412b85e6 0x214c0198bea831b 0x23da0d8c3a7033b 0xa3e0bd825b11ea) (w 0xd2a14fc39714c1 0x1bd41b584150766 0xa861f187d7084a 0xa3a158ca451069))) (q (q (w 0x2d40db428f8002 0x54c0ac806d06ca 0xf6416381370456 0x38c074827f0506) (w 0x38e0a6821704c6 0x61c1c882c90021 0x40c08780b481d3 0xd5404b41b7896a)) (q (w 0x85e19485fa812f 0xcaa05ac0b50bd5 0x5644bf42c1829a 0x5220acc3a90232) (w 0xee44be4149829a 0xb5e0a68ad885a3 0x4641b182d10689 0x7760a681dc8233)))) (q (q (q (w 0x652047c187011d 0x5341544195829a 0x83e0a6820e8553 0x1fd210ac14d0429) (w 0x53409642d1829a 0xd60a68034825b 0x10e20b3c14d02cd 0x53414d42e3829a)) (q (w 0x2e0a6800a8537 0xd1a01ec14d0079 0x53401742ed829a 0x860a68020805f) (w 0xdba10bc14d042d 0x38c14e414d829a 0x5be0b78a0c81c7 0xc0216bc4ed05ad))) (q (q (w 0x9341ad42f3866a 0xbfe5cc835a85ef 0x782180c06b06b5 0xbb20f0c5e90e7e) (w 0x10ac076431f855a 0x1af41ad40ed832a 0xc96387835a832b 0xdea194c24b06b5)) (q (w 0x179a14bc2a7052e 0x1c2c4cd40eb81d6 0x6f607f82b9037a 0xcae05580250409) (w 0x3fc0e0829305b5 0x179c3888213178a 0x1c4406483fd0062 0xd6a16dc0310bce))))))))) (q (q (q (q (q (q (q (q (w 0x2894103433594da 0xd0e4c68898840f 0x2141ad43458ede 0xb6c1a28bc4868f) (w 0x7742f342db87fa 0xd4e388835a868b 0x85640889c50429 0xb6e08782db0be1)) (q (w 0xe943d9815d0fe1 0x104c0f8815c86ab 0xa3407f81f186aa 0x7b4543428d85b6) (w 0x3fc000897d07c2 0xa343b78101065e 0x2f410d825085b7 0x49c52883a70062))) (q (q (w 0x104c20a83a70bf6 0xa34080876f05b6 0x40601885e701fe 0x86e4be81ed0001) (w 0xea42098417065e 0x4d451d815c851b 0x40414683a90826 0x6bc3e3413581fe)) (q (w 0x6be1d484130002 0x4d607f8101026a 0x34a146c51b024d 0x2ee419a40d3869a) (w 0x8ec09b87110d66 0xc42f380ff046e 0xd4c2f342db8202 0xb6a1aac031065f)))) (q (q (q (w 0x40216dc1010462 0x2ac01342318462 0x15d40804027875a 0x251c07f88850462) (w 0x4d416d86590462 0xd5e11d81008463 0xc42f3828d0bf5 0x4d42f8428d86ae)) (q (w 0x206c0e0854486af 0x8c407f82b9046e 0x19641488357037a 0x4d416d828d0bfa) (w 0xc3403641018202 0x54c453407580ea 0x1da209ac07701f6 0x1341618137059a))) (q (q (w 0x156c03741bd809e 0x2a2a0e0c0ff004a 0x40407f81c1082e 0x10e08080ff0086) (w 0x9a02bc10100ad 0x9e20c897d01e2 0xcac066809b0379 0x2ac0138a8b004a)) (q (w 0x40407f804300ae 0x9c20b8198804f 0x3f2013c10101fe 0x4dc04c822106ba) (w 0x1dc1d781c5039a 0x1a7c02780ff004a 0x9c1d48a8b0332 0x38409a40438202))))) (q (q (q (q (w 0x4cc0028003058e 0x3fc037805d00ee 0x15e5458199009e 0x120436388a10bd1) (w 0xbf40b18313030a 0x17cc247843d0bea 0x115c02b85e7090a 0x22d413782190086)) (q (w 0x1541d780050006 0x1dc0cf8019002e 0x1bc02f805d0bca 0x1a7c02780ff004a) (w 0xea40808a8b0332 0x43c05a4017804e 0x9e25a80198206 0x104a00bc101002e))) (q (q (w 0x2a2c04983a912fa 0xb9408080ff016a 0x43c0814043802e 0x10c01284b500af) (w 0x40400c40258202 0x25f40b781d48033 0x1404d80df0826 0xea405580cd002e)) (q (w 0x10e01280ff0032 0x334021809f0825 0x6405583a9040a 0x66012800501fe) (w 0xbec27d8a4d0bf5 0x10e25a851902ce 0x11ac0b082590101 0x17f402185f50566)))) (q (q (q (w 0x23742f980030a8a 0xc2c1868307105a 0x54c09b8183172a 0x91416180750656) (w 0x26c19f85f70ab6 0x12d401280ab019a 0x40454580170332 0xb0c10c801901fe)) (q (w 0xccc0028245105a 0x3fc05580cd0136 0x2a2c0cc84b5004a 0x9600b81010032) (w 0x3fc07080c701ed 0x1a4c0cc80050006 0x12d4012869f061a 0xe08080170032))) (q (q (w 0x17d42f384f102cd 0xbec2f9848f04f2 0xcfc2fb83af0bf6 0x5c01283a31516) (w 0xc25a82870bfa 0x10e08080190332 0x10c2f982b51125 0xa1c2fe851b05f6)) (q (w 0x2ac0cc80050006 0xcfc2fb83af0bf6 0x2a2c25a80250746 0xe08080170032) (w 0x123c2fa82f1028d 0x17cc1698391069a 0x15142fe851b05f6 0xc2c1d785fb0156)))))) (q (q (q (q (q (w 0xccc2f6833f0bee 0x1a4c0018a8b0746 0x5c34f830d01fe 0x6425a80250332) (w 0x26414c40038202 0x16024811101f6 0x1ecc1b1821b0825 0x2e0d3800a802f)) (q (w 0x17a200cc10100ad 0x45418d85e702b6 0x64212810f006e 0x1f341a540198202) (w 0x3fc0ee8394804b 0x40400c80b50752 0x2b436980248087 0xea41d980430bce))) (q (q (w 0x3fc00c80b50126 0x22ac45240198202 0xb5416285ed0642 0x96a012c2d90006) (w 0x13dc2fd8043875e 0x15e08084b509e2 0xbc423789f70c4d 0x17cc2fe848f0bea)) (q (w 0xebc2fd85f705f6 0x246202ec101096a 0x49c2f385450456 0xebc2fd819900ba) (w 0xe8c545833f0d26 0x40425a869f0616 0x17600c85ed0bd2 0x17e0ee8181070d)))) (q (q (q (w 0x17f4281885b1149 0x5bc1ad808500ae 0x12d446785e70bda 0x6402e8387069a) (w 0x179c02f80250202 0x12d4012805d119e 0xe3a02bc1010032 0x9402e8057014e)) (q (w 0x660808019096a 0x179a012c1010bd5 0x52c0568057868e 0xcb434f819d0666) (w 0x40400c8a8b096a 0x1a7c0ce85f3063e 0x6425a8a8b065a 0x2e341ad405d8202))) (q (q (w 0x2d408c809280bf 0x40400c805d066e 0x1e9416481f68033 0x1d600c831c80bb) (w 0x18ea040c1870715 0x133c157818b04ce 0x2ae18f85f2813f 0x3cc02a8c030bc9)) (q (w 0x2fc03b806f033e 0x17da063c0490132 0xce42fe87c105c2 0xa401581371176) (w 0x16c248839b0bea 0x2a2c0cc84b501fe 0x29c040405b879a 0x411a805b0012))))) (q (q (q (q (w 0xec425a83af0006 0x89a02dc10101fe 0x6640fa88bb0916 0x3fc1d884b5075e) (w 0xd12040c05b0202 0xac2ae81fb015a 0x16c0408013057a 0xebc54581990006)) (q (w 0x40407f83b1096a 0xb0c0458b708027 0x29c04a874f0716 0x26c03482c280b7) (w 0x4dc07e8a6b030a 0xa40158299000a 0x744024839b00e6 0x66425a80ff0012))) (q (q (w 0x3a402d40699516 0x14240394081814e 0x12406e81110532 0x2b406385e6819b) (w 0x142400240ad81fe 0xb5416f807700de 0x12406680ad071e 0x8d4040800900d2)) (q (w 0xc00980ab04b6 0xebc2f98a8b0332 0x3fc00c83b1096a 0x6fa009c05f0202) (w 0xd42fa846b086a 0x5142f3824109ee 0xa640be807300ca 0x23407a8203026e)))) (q (q (q (w 0xe2c1c780290116 0x6400180ff12fe 0x25405380070026 0x17ea02fc1010bda) (w 0x402f83af025a 0x13c1878303092a 0x1d3c45d82c30bfa 0xeb4258405f8026)) (q (w 0x116c1b0835080d3 0xc4c236809d0182 0x3e42fa82fd05e2 0x33c03c80070852) (w 0x11dc0aa40798bda 0x51404f80650bfa 0x11b40c4875f0bce 0x404131800301fe))) (q (q (w 0xbbc08585f080cb 0xb1403c80650626 0x17a42fd83910bda 0x33c0458089101a) (w 0x3dc07e83a9075e 0xb0c02f804f00b6 0x6407f837700d2 0x4c3a780a7000e)) (q (w 0xb44bf405b812a 0x2a2c1d4815912e2 0xc08080ff00b6 0x40405380bb014e) (w 0x293427b82d0805b 0x99c2f8870d0bf6 0x22ec2fe83cd0bd2 0x4c0ce800103d6))))))) (q (q (q (q (q (q (w 0x16e08080750332 0x17e08081b906b5 0x16c02f822f01d5 0x4c0ce85e90002) (w 0xa40c188fe80b7 0x374284806f00e6 0x12400c80ff01ee 0x664001802d0012)) (q (w 0x16c08080751516 0x123c36385f480bf 0x67c07980550bca 0x3fc05f807700de) (w 0x12400985e90032 0x2a2c001802d0012 0x1d40cc805f0132 0x54c03b40658202))) (q (q (w 0xde403940698052 0x246409b82990312 0xe3c16582c300d2 0x4c00c80ff00ca) (w 0xc01680090092 0x26c04c805b1516 0x40403a819900be 0xb0c0c28b7280cb)) (q (w 0x1cc014802b026e 0x194293850900de 0x16c02f80990136 0x66454580090092) (w 0xc08080ff00ea 0x312015c02d0032 0x3fc29380fd0a12 0x85a02dca8b0332)))) (q (q (q (w 0x16c24a8001075e 0x2402480130032 0x2a2c0cc8003005a 0x16e080802b0752) (w 0x6641e688bb0375 0x11cc58585f480bf 0xc4c1ce800508da 0x1242f480ff00be)) (q (w 0x17d2002ca8b0332 0x4247839d00fa 0x14242f685e5000a 0x1540e8803f00b2) (w 0xb0c2f480130032 0xebc2fd83a3075a 0x664001802d0012 0x40401583a91516))) (q (q (w 0x1ba002c05b04c6 0x2402480050196 0xac1d481991516 0xc08080ff005a) (w 0x2ecc08080270032 0x12400080fa800b 0x1407f80d90922 0x35c04a808e8027)) (q (w 0x140018009027e 0x660808199096a 0x6406c817104c1 0x9e08080050332) (w 0x17cc09d84fb041d 0x66406a848f0bca 0x13ec168402b9516 0x28424782150be6))))) (q (q (q (q (w 0x124c03785e50da6 0xac17a803f0586 0x4dc014802703b2 0xa1c141827f0bfa) (w 0x12425a80ff0026 0x72c2f381711516 0x4040cc801901b2 0x71c2824013800a)) (q (w 0x1425a80130136 0x4e08081990032 0x300c27a82cb0be5 0x67c0ab869f0586) (w 0x179c07f80770626 0x15406a85e501c6 0x4dc01485050136 0x4293828304fe))) (q (q (w 0x1c001804703a2 0x66400c804901b2 0x40454584b5000a 0x4c2fa848116fa) (w 0xa1c14185ed00aa 0x11c0e880010a4e 0x12406c80070006 0x6640028a8b0032)) (q (w 0x73403b40138202 0x4dc0148013067e 0x1414141827f0136 0x11c0e880010a4e) (w 0x1c25a800301fe 0x64024800501b2 0x1e0808a8b0332 0x4e04c827f01e9)))) (q (q (q (w 0x4dc01481530ec1 0x2a2c024801302d2 0x12d40cc801901b2 0x9e07f80050202) (w 0xae014815300d9 0x26c01c82c90585 0x3ec07a804b0002 0xfc01581370506)) (q (w 0x1240098027000e 0x1407f801901b2 0x4045458199096a 0x3640b4825c800f) (w 0x134141827b0012 0x12d4002800301fe 0x660808a8b0332 0x1c156822b01cd))) (q (q (w 0x66406c8013026e 0x3fc0028101096a 0x54c1c640078032 0x4c07b81370052) (w 0x2406b80a7012a 0x1400180ff000e 0x4045458199096a 0x79404b40078032)) (q (w 0x12c401482c3026e 0x157406b80a7012a 0x12402780090d3e 0x6645458019000e) (w 0xc08080ff096a 0x16440494003800a 0x3fc0db81190752 0x1601280030202)))))) (q (q (q (q (q (w 0x4156831b01cd 0x940db83a90826 0x1400180ff0202 0xea420b87cd002e) (w 0xc08080ff036e 0x11cc0e74003804a 0x1e15b80b6800b 0xd6a009c1650bc9)) (q (w 0x2d3c1ad40178e06 0x9613182a88033 0x17ca013c1d901a5 0x262c05a40298582) (w 0xefa015c0ff0232 0x43c08e8a450fae 0xd6a016c3e3084a 0x402140398d86))) (q (q (w 0x460578010807f 0x10e00288f704b5 0x17ba023c22d05f1 0x61c05940498582) (w 0x2262025c38f070e 0xc121404d85ce 0xc14d85ee809f 0x17bc27e81e080ab)) (q (w 0xa4c05e40598006 0x17f202dc03107c6 0x17e2cc85f707e6 0x179c38482e906b5) (w 0x13dc09c40658062 0x1b65d9835a80d3 0xd4a037c0311762 0xdcc14882b90172)))) (q (q (q (w 0x1a403780650e7e 0x1d64f288f080e7 0x1cc03285ed0bee 0xcc405240738be2) (w 0x944148839880ef 0x1dc22e80010b9a 0x12242f485ed15aa 0x20c2f440798046)) (q (w 0x1cc2f8807900d6 0x196034806500de 0x1be30182710325 0x1c4438180010099) (w 0xd62f68031006a 0x17dc01a8b0d0bf9 0xd62f485f50bda 0x13601880650bcd))) (q (q (w 0x19623783d504d5 0x1c42039c48f0a71 0x1b401880850492 0x68c039407980d2) (w 0x1e402685f70bfa 0x1ce2f88a7f029a 0x2a203cc71103c2 0xd203ec1fd1632)) (q (w 0x108c24b85e5092a 0x1cc01880a300fa 0x17da01ac06900f2 0x46c02f406580ca) (w 0x17a42fe80650b9a 0x1cc2fa804d006a 0x13624380358be2 0x78202fc063068d))))) (q (q (q (q (w 0xd42448085009a 0x17cc5d982fa806b 0x300a026c5fb0bee 0x2c02032c6b913b2) (w 0xe9c02e893302ba 0xa6c106831680bb 0x1942f240738bde 0x1c4039805d0926)) (q (w 0x17403940798be6 0xc5c043834e80bb 0xb141d3838f070e 0xc9c3ac88ab0bde) (w 0x1c42cc805d0bda 0x1e42fb85f30bea 0x1ce01a804d00bb 0x17a42fb879b0bf9))) (q (q (w 0x32039c073010a 0x8cc18881370386 0x284c44a8a4507e2 0x8ec14a81130472) (w 0x1de03d8076801b 0x1234060802713c5 0x47c0038ad5157a 0x17cc24585ed00ee)) (q (w 0x108c39f80230bd2 0x1e01a8073090e 0x1c013c0850669 0x784039c48f000f) (w 0x5b42f240778e22 0x1ee0c7849a80f3 0x1792040c19b0bc9 0x63c11240838286)))) (q (q (q (w 0x22636c85e4810f 0x1792045c18f04d9 0x9d42f2401b8036 0x10602085e4811b) (w 0x17ba047c0e50bc9 0x2ecc09340958006 0x13c01a40978bf6 0xc42f3809700c6)) (q (w 0x1dc0d88016806b 0x1c0398b890062 0x123c0264007806a 0x3fc01a84df0916) (w 0x25427e8335000e 0x25427e81e1000e 0x121c0264007800e 0x123c02f4017891e))) (q (q (w 0x1c1278017802e 0x25c038805d0c4e 0x22444c404d806a 0x173414a85990322) (w 0x243c2fb85f503ce 0x79c2e6405d8bfa 0x17f4487805d023e 0x5c00385e90bda)) (q (w 0x1e04b8035009a 0x25c003848900bd 0x17a2003c0310bce 0x2140364035829e) (w 0xd601a85f2809b 0xe84209803b006d 0x8d4175403b81fe 0x4021405d8512)))))))) (q (q (q (q (q (q (w 0xed41f380048087 0x222c081400580ba 0xec1dd87b7016a 0x17dc58485fc8077) (w 0x17e08e829480bb 0xae07f8b130055 0xd6a038c151026d 0x7fc22240738a46)) (q (w 0x5c10581fd00fa 0x134c11f407780d2 0x67203ec20904c6 0x189c2114089875e) (w 0x26604b801700ee 0x5c04b8a2d00ed 0x17dc03e85ec80ef 0x1dc03ec5eb0be2))) (q (q (w 0x26404b8069000e 0x1de04b8063009e 0x9a04dc06b06a5 0x1c2f5402780ee) (w 0x9e24a8026813b 0x17b404fc50311e1 0x17c42fb8077004e 0x1dc035804e804f)) (q (w 0x26a013c027002e 0xc02035c0170132 0x17f203bc0170132 0x26404e8b050b2a) (w 0x17a404281b10002 0x9c03b84fd0bde 0x1da04dc06b00d2 0x2742f48099020a)))) (q (q (q (w 0x1fe403f8a428133 0x29140d0818106ea 0x4208809b0132 0x2142f781b1074e) (w 0x82c035807709fa 0x25a035c02700d2 0x2c2fe4077829a 0xa2c04e85f70bea)) (q (w 0x13f404285ef074e 0x1a404b806300ee 0x5c03580270bd2 0x132005c01700b2) (w 0xa5a005c00b0912 0x59c2fe40178066 0x1365c68268804f 0x13202cc4870bed))) (q (q (w 0x2c2f3404d892a 0x1c176863c80d3 0x132035c04d00c6 0x2a745f44077829a) (w 0x1ae035830900ee 0x11203bc1f31265 0xcc14b818d0256 0x11602880a900ee)) (q (w 0x1141c986a304a9 0x6cc00482a5052e 0x2a40fe80770066 0x17dc2f88b090bfa) (w 0x108c03585e90bd6 0x1340348051000e 0x11624a83090922 0x1464c38a0d04b5))))) (q (q (q (q (w 0x7bc01987a51065 0x5ec0bf84230152 0x2fec0d44033892a 0x134031806b0362) (w 0x17dc00385eb008a 0xcc02e406b8612 0x1142f485eb00d6 0xc24248804d000e)) (q (w 0x125401480948067 0x122c019804d00c6 0x1ba433b809c8067 0x13cc31385f2808b) (w 0x17dc54e804500e6 0xb14455404d813a 0x180c1c9812f119e 0x17ec0ba85ef0646))) (q (q (w 0x17dc2f885f50646 0xcc02280690bda 0xc8c037803c80bb 0x4023403d8bee) (w 0x27c31382230452 0x17dc2f8805d007a 0x1a401980450bda 0xf60038449009a)) (q (w 0x13612f80010561 0x2c1202ec2fb0bf5 0x1b2035c12302ba 0x16342f4406f971a) (w 0x13402385fd013a 0x108c16780330002 0x1a401a803d0dd2 0x17dc03780630092)))) (q (q (q (w 0x276407640358be6 0x69c000804d072e 0x17b42fb822909e6 0x1b45c6809d0be6) (w 0xd601a8033007a 0x1145c440478c4e 0x994100404586b6 0x1b1a024c10f0b9a)) (q (w 0x69c452804913b2 0x1c3c2fb85e90bd6 0x11401a803d0066 0x1732022c047000e) (w 0x2742f4820904ca 0xf4022804700be 0x2740d380b0807b 0xf44ec8035091e))) (q (q (w 0xd62fb8033008e 0xf62f98bb300b9 0xc387848f03c1 0xf62fb803d006a) (w 0x11614a822f0205 0xf4003822f0169 0x11e00580350bce 0x2c2f3822f0969)) (q (w 0x11401a8007007a 0xf407f8007008e 0x2e00580350bce 0xf603780358912) (w 0x13cc147813d0bf9 0x1c2f585e900da 0x2c01e85f30066 0xce098833a800f)))))) (q (q (q (q (q (w 0xf4031800702bd 0x12240144007806a 0xf40318007012a 0xbcc30a40078016) (w 0x2a2005c2bb03b6 0x91c003402980a2 0xf60ef8006806b 0x1a022c281000d)) (q (w 0x5c4003404782d6 0x17612b80068093 0x1a031c259000d 0x9840034069850e) (w 0x1be0cb800680db 0x1a009c013000d 0x9f4003407380f2 0x1e60d6800680ef))) (q (q (w 0x1a03fc253000d 0x7240034097850a 0x26e0e980068133 0x1a04ec903000d) (w 0x236c003409f911e 0x28e4d280068143 0x1a052c211000d 0x21c00340a7929a)) (q (w 0x2b65dc8006810f 0x1a045c08b000d 0x30c00340af84f2 0x2ce14e80068163) (w 0x1a05bc2ab000d 0xd418c40b9820e 0x2f61f680068177 0x1a00fc01f000d)))) (q (q (q (w 0x424003400f801e 0x3064508006817f 0x1a061c1b5000d 0x2340034015802a) (w 0xd601a8040811b 0x1a020c08f000d 0x38c003408f8542 0x1e0bc8006818b)) (q (w 0x2e22063cb890071 0x17aa065c0390dd2 0x45a066c5e71332 0x1ba400c40d38dd2) (w 0x5cc30185d48033 0xb9c06d80c10726 0x1e402885f70002 0xbfc0fe817b0152))) (q (q (w 0x2e2418486e90846 0x143a028c0cb0dd2 0xbc46488d51736 0x14602883090dd2) (w 0x14402080350bd5 0x204400c40358196 0x34a00cca63006a 0x2340484035849a)) (q (w 0x20c00880090162 0x30c052831503c6 0x108c01a801f00de 0x2b6a008c0190dd2) (w 0x1d541fa40418026 0x10405980c5019e 0x108c0fe8099069a 0x44055806f0dd2))))) (q (q (q (q (w 0x1fc10e40118032 0x14606685fa8033 0x1fc048c09113f5 0x18e048806280ff) (w 0x2460f682a30681 0xd0404883691065 0x75a048c3a703da 0x20d415f81f905ba)) (q (w 0x2461d3809108c2 0x2963748b8900ad 0x17e081805f0169 0x6601e801900dd) (w 0x4dc068801b0329 0x2945c48019014e 0x4e03980130dd2 0x1bc05b81e300fd))) (q (q (w 0x1ba421180a5006a 0xbdc05940138026 0x2943748b890026 0x6602080a48027) (w 0xf600780a300d9 0x2cc01e80910651 0x44009822d0032 0x1ba418480a51712)) (q (w 0x20400d401394c6 0x108c05280350186 0x4c02e80730dd2 0x65404180088037) (w 0xd40378277011a 0x2940098b890846 0x78c03140138dd2 0x294009803500de)))) (q (q (w 0x4e00d86e90846 0x3c56940198032 0xc24048401b845a 0x4400d80d30496) (w 0x289a00dc013014a 0xe9c117804d0252 0x78c06283090186 0x108c018801b03fa)) (q (w 0x29400980110dd2 0x92c10940198032 0x28c184800f0122 0x8b4008801900de) (w 0x189c53180a50026 0x23 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510464962674),(1,1761313),(2,9335174026807401980018),(3,12282126450),(5,75264524615079021467590770),(6,623997044287575776218175504529),(7,139103321907373),(8,46),(10,16980295873),(11,5132066196407472388682942389018738),(14,1139543211910078497),(15,12281856078),(16,136353804632186),(17,139104395567159),(18,103908211294240),(19,138546384871531),(20,9335174021863424802930),(21,9187491972435854729249),(22,9335169517713907490961),(23,16913350774),(24,1581239),(25,1139547611097473138),(27,105563586183201),(28,136354878374010),(29,1139547610023460897),(31,9335174015815574036594),(33,9335174026811294728306),(34,16980091061),(35,15772000427),(36,15771984011),(37,65289927250954462520459378),(39,8187732001),(40,1116998272918356000),(41,76170812691986132691968014),(42,942113),(43,15436529786),(44,1925232),(45,9335169517712632422514),(47,1121520015159525409),(48,1080987620459077746),(50,8855364976075572961327),(52,16980091037),(53,15100747921),(55,12282388594),(56,12081004711),(58,1134969235014541344),(59,16980123837),(60,12013690994),(61,1080992568866095151),(62,5132066196407250982705410706104352),(66,15436013623),(67,1099006961804787759),(68,1121523315238363289),(69,8486326515110568149039),(71,1139534411521564825),(73,105563586428961),(74,704545),(75,16980091053),(76,124258908299378),(77,100616455241842),(78,139103993299117),(79,139104060408001),(80,139101174317210),(84,1139547610090717298),(85,1884275),(86,106114483224721),(87,1040449723704598642),(88,103366375071858),(90,105563317993505),(92,16174719090),(93,864759855918538784),(94,139103322087597),(95,139100905734177),(97,124259176734834),(98,100616723734642),(99,136355147202742),(100,2064502),(119,545000433682014296),(129,105563586494497),(134,138552290533454),(139,1917046),(140,123708950945945),(164,8187994167),(179,68727396507755),(183,995412080043081874),(187,1695867),(189,139104933027954),(212,549504033309073455),(213,1035942827086372998),(215,8302003213202793635954),(227,129207449084018),(241,124259109585010),(244,1139527816330846322),(248,1013428126611669137),(254,1139547610090455154),(259,9298276038360434098290),(271,9150666050928706699302),(276,15436791927),(287,1139547609687883890),(313,1139547610761625714),(325,9335174024612942643314),(327,9335174030109829611634),(330,1121520013012082833),(335,5050914269026976024671812122697742),(339,1139547610493419634),(349,132506252378321),(363,4464575984431777832985),(369,67078330433601),(371,1139547609687761010),(386,72846267147486191104483442),(402,16644751482),(407,16644489338),(413,139104932995244),(414,36574175471427284665638967),(417,136902150955153),(418,1491059),(419,15436038199),(420,9187491972433707212945),(426,16644579450),(429,999542),(459,75264487699076176057335889),(473,132506251927705),(474,136903761952921),(530,139103321661585),(546,9335174029561348718773),(551,1035875748420378638),(602,123158188458017),(639,1135039062526771232),(641,16913268829),(643,1080987069696835665),(662,136349643120727),(665,126997955469344),(668,1117024664420090008),(812,123155772473377),(814,4169428079254035619857),(817,100615582834826),(827,131945757794336),(862,136354878636151),(863,136353804632183),(865,136354878374007),(880,12953419929),(897,14362787959),(903,16644751479),(904,16643973175),(905,16644489335),(951,123155504037921),(977,1053909389188677711),(985,123709622509772),(1050,1121520017039089872),(1064,16644972663),(1099,136902151143596),(1113,10470252679),(1148,15503171707),(1259,79170139185167),(1260,113259361722383),(1298,1974499),(1320,2064507),(1328,58829241442318),(1335,106113677393936),(1358,62126769430560),(1418,1121520016233332893),(1434,16913350779),(1476,1917051),(1478,16644882551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573844 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x19c2f88a6f03e1 0x6647c835a8027 0x4200dc1670bed 0xf62f58035953a) (w 0x1061a285f70062 0x4dc022c0450889 0x1224020400f801e 0x4da020c0550156)) (q (w 0x13607f8659015a 0xac08183490125 0x8e4026402b81fe 0x8ec3b7404d8466) (w 0x12a026c04d0686 0xb2025c4110356 0xdc05a80bf03d2 0xd42fb402d8082))) (q (q (w 0x17ac01a805880ab 0x3ba02cc4b5006b 0x17ec2f985f70a5a 0xdc05a82950d7a) (w 0xd407f8003012a 0x1042478059090e 0x1765c482e280b3 0x1f2031c059022d)) (q (w 0x19e0208011051e 0x13ec2f9848900a9 0x17ac2f384b500c6 0x1044005867680db) (w 0x1c4c38183a70002 0x2e0088041022e 0xa540168b350291 0x3fc04a8037016a)))) (q (q (q (w 0x1b42f585e70016 0x2e32005c0590082 0x12d400880670a66 0x1f2033c5eb00c6) (w 0x19c114870f0912 0x18c25a80410022 0xd3428187a280c7 0x2e2400f8a250132)) (q (w 0x18c2f5804100aa 0x1560058059096a 0x26c0458141026d 0x1ecc1c08207017a) (w 0x5bc15d8305106a 0x289405c809903c6 0x1bc00880070912 0xc33b80638082))) (q (q (w 0x9405840678022 0x1c03d80af0012 0x10403185f7034e 0x2c2f580110006) (w 0xd6a003c05500b2 0x8b400785fd0176 0x289406140099712 0x154020805f0012)) (q (w 0x1c2f780590016 0x1645c48007064a 0x260208032800f 0x1c245803d0bed) (w 0x17cc16b85fa8017 0x12d401d802c801f 0xb5c2f940258016 0x1afc2da85fd0032))))) (q (q (q (q (w 0x12d42f3805f0bf6 0x940058003012a 0x1c18a801f0022 0x121c29c40078082) (w 0x10424780150086 0x22cc025400b800e 0x11cc23287b30142 0xc402d8001013e)) (q (w 0x1c00a848f0086 0x8fa005c00b0082 0xd5200cc0410002 0x5403b80191712) (w 0x13fa005c00b000e 0x19200cc00b090e 0x179c00885f30026 0x123c0038031090e))) (q (q (w 0x32012c01907fa 0x17dc32e859914de 0x2c00885ed0be6 0x17bc00c83fd091e) (w 0x360038487004a 0x123c008800f0b69 0x179c00680250bde 0x1d2006c0070062)) (q (w 0xa7a007c5ed0016 0x44009800113b2 0x602084890bda 0x3c00087030035) (w 0xc42fa85fd0bee 0x1c244800d0016 0x3e01880568003 0x2c0008b35000e)))) (q (q (q (w 0x1c4c0174001801a 0x2c00380310027 0x1254000c001001a 0xd6c0bb80008017) (w 0xc42f3800b010a 0x29440274001800e 0xc00a80310bce 0x225a000c0070002)) (q (w 0x2003c233015a 0x104002400b845e 0x742a240058002 0xcf42f9400d88e2) (w 0x17dc2f5848f0be2 0x1a400285fb001a 0x2542f38041006e 0x179c27e80c9006a))) (q (q (w 0x2002c035012a 0x884038400d8cc6 0x124023800d0136 0x360008041018a) (w 0x17b44eb8321089d 0xac2478295162a 0x1404a80ff0022 0x10401a8037001a)) (q (w 0x4ec08c821e8033 0xecc00c848f0be6 0xdc00685e7000a 0x10400880350006) (w 0x5c01f40058002 0x2a403c8029075e 0x36000804103fa 0x2245c487030351)))))) (q (q (q (q (q (w 0x14000801100fa 0x5e2fb85eb0082 0x1c0c04480750bd9 0x17dc00b85fd02ce) (w 0x142fa85f10002 0x108c00640178912 0x17d42fb8027000a 0x662f984fb000a)) (q (w 0x6401780230675 0x179c00b85f309f6 0x1402e4017800a 0x17ec2f387110bd6) (w 0x4e00280128033 0xd6a00bc0170031 0x2c008867710a2 0x1400b8b890bd6))) (q (q (w 0x660028b88802f 0x2542f384fd06b6 0x8bc2fd401b802e 0x5c04a800109de) (w 0x145c4835b0036 0x1041dd828a802f 0x24006401b8002 0x694028801b0846)) (q (w 0x4421285eb0b32 0x2600b80050002 0xe5c2f689d914c1 0xd6c38180610112) (w 0x403580410912 0x17d400983470022 0x1400c80090bce 0x23c0174009802e)))) (q (q (q (w 0x25401b85e709fa 0x4020800901fe 0x19a004c017000a 0xc94020801f062a) (w 0x5c004800b1712 0xa9a002c5eb000a 0x9cc219830f076a 0xfc17380970052)) (q (w 0x8f40438495026e 0x4008817b008a 0xcba004c48f0082 0x1224004848f1712) (w 0x1b82004c0050062 0x5402081c7013a 0x31a005c001000a 0x24005807b051e))) (q (q (w 0x10400a80310022 0x3401c4009800a 0x108c5c480310916 0x140048491092a) (w 0x1409080068013 0x2427f40078002 0x36086804e8017 0x1c36180090191)) (q (w 0x1e0028031091e 0x24002804d09fd 0x34029835a8027 0x1b0c00580950bce) (w 0xc4283848f0026 0x1c4ec8009000a 0x3a003c4870022 0x12240048007166a))))) (q (q (w 0xba005c0050016 0x13401880030d7e 0x2400380050016 0x245284003892a) (w 0x1c0078004800f 0x8ec01040038006 0xc09281af000e 0x1401880010082)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h79 h92 h95 h109 h119 h123 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573844 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1323 82),(R Z2456 u176 176),Z4018⟩,⟨(R u65 Z437 65),Z1533,(R Z2801 u114 114),Z4160⟩,⟨Z788,(R u98 Z1932 98),Z3074,Z788⟩,⟨(R u82 Z1109 82),Z2200,Z3498,(R u82 Z1109 82)⟩⟩,⟨⟨Z146,(R u92 Z1423 92),Z2525,Z4049⟩,⟨Z512,(R u63 Z1562 63),(R u119 Z2888 119),Z512⟩,⟨Z820,Z2011,(R u63 (R u45 Z3136 45) 63),Z820⟩,⟨Z1184,Z2252,Z3903,Z1184⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1442 92),Z2652,Z4075⟩,⟨(R u92 Z594 92),(R u98 Z1739 98),Z2958,(R u92 Z594 92)⟩,⟨Z951,Z2054,(R (R Z3225 u125 125) u128 128),Z951⟩,⟨Z1218,Z2275,Z3931,Z1218⟩⟩,⟨⟨Z342,(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u181 181),Z4121⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),Z3004,(R (R Z670 u79 79) u109 109)⟩,⟨Z1038,(R u34 Z2122 34),(R u63 Z3266 63),Z1038⟩,⟨Z1264,Z2370,Z3959,Z1264⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1332 82),Z2472,Z4029⟩,⟨(R u65 Z449 65),Z1538,(R u127 (R u119 Z2837 119) 127),Z4164⟩,⟨Z792,(R u98 Z1942 98),(R (R Z3096 u28 28) u188 188),Z792⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3704,(R u82 Z1120 82)⟩⟩,⟨⟨Z184,(R u92 Z1427 92),Z2594,Z4056⟩,⟨Z546,Z1606,Z2898,Z546⟩,⟨(R Z824 u79 79),Z2031,(R u63 (R u45 Z3140 45) 63),(R Z824 u79 79)⟩,⟨Z1192,Z2256,Z3912,Z1192⟩⟩,⟨⟨Z275,Z1455,Z2682,Z4103⟩,⟨(R u92 Z610 92),Z1777,(R Z2962 u123 123),(R u92 Z610 92)⟩,⟨(R Z964 u81 81),Z2058,(R u63 Z3232 63),(R Z964 u81 81)⟩,⟨Z1225,(R (R u45 Z2300 45) u173 173),Z3938,Z1225⟩⟩,⟨⟨Z391,Z1507,(R u119 Z2739 119),Z4136⟩,⟨Z705,(R u98 Z1840 98),(R Z3017 u114 114),Z705⟩,⟨Z1057,(R u98 Z2151 98),(R u63 Z3270 63),Z1057⟩,⟨Z1273,(R Z2376 u109 109),(R (R Z3965 u15 15) u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1364 u28 28) u155 155),(R (R Z2482 u111 111) u128 128),Z4035⟩,⟨Z460,Z1542,(R u127 (R u119 Z2846 119) 127),Z460⟩,⟨Z796,(R u98 Z1949 98),(R u92 Z3113 92),Z796⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2222 u111 111) u123 123),Z3849,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1432 92),(R (R Z2619 u55 55) u179 179),Z4062⟩,⟨Z558,(R (R Z1631 u28 28) u160 160),Z2919,Z558⟩,⟨(R u82 Z906 82),Z2043,(R Z3199 u190 190),(R u82 Z906 82)⟩,⟨Z1210,Z2261,Z3917,Z1210⟩⟩,⟨⟨Z289,(R Z1473 u157 157),Z2693,Z4110⟩,⟨(R u45 Z628 45),Z1790,Z2978,(R u45 Z628 45)⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2088 u33 33),(R u63 Z3237 63),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1230,(R u45 Z2333 45),Z3945,Z1230⟩⟩,⟨⟨Z402,Z1515,Z2781,Z4140⟩,⟨Z715,(R u45 Z1866 45),(R u63 Z3025 63),Z715⟩,⟨Z1069,(R u98 Z2160 98),(R u63 Z3274 63),Z1069⟩,⟨(R Z1282 u81 81),(R Z2380 u109 109),(R (R Z3972 u15 15) u79 79),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u92 Z1370 92),(R Z2487 u128 128),Z4044⟩,⟨Z497,Z1548,(R u127 (R u119 Z2852 119) 127),Z497⟩,⟨Z816,(R (R Z1982 u55 55) u167 167),(R u63 Z3126 63),Z816⟩,⟨(R u119 Z1159 119),Z2233,(R (R Z3897 u15 15) u79 79),(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1438 92),(R u119 Z2633 119),Z4068⟩,⟨Z565,(R (R Z1656 u95 95) u128 128),(R Z2938 u185 185),Z565⟩,⟨Z917,Z2047,Z3221,Z917⟩,⟨Z1214,Z2267,Z3924,Z1214⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),Z2700,Z4115⟩,⟨Z652,(R u98 Z1826 98),Z2995,Z652⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2111 u97 97) u109 109),(R u63 Z3243 63),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1235,Z2349,Z3952,Z1235⟩⟩,⟨⟨Z406,Z1528,Z2794,Z4156⟩,⟨Z720,(R (R Z1900 u97 97) u109 109),(R u63 Z3035 63),Z720⟩,⟨Z1076,(R Z2191 u171 171),Z3328,Z1076⟩,⟨(R u18 Z1297 18),(R u63 (R u45 Z2396 45) 63),(R (R Z3978 u15 15) u79 79),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R u82 Z1325 82) 92),(R Z2458 u176 176),Z4019⟩,⟨(R u65 Z443 65),Z1534,(R Z2802 u114 114),Z4161⟩,⟨Z789,(R u98 Z1936 98),(R Z3092 u188 188),Z789⟩,⟨(R u82 Z1113 82),Z2205,Z3559,(R u82 Z1113 82)⟩⟩,⟨⟨Z159,(R u92 Z1424 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4050⟩,⟨Z522,(R u63 Z1566 63),(R u119 Z2889 119),Z522⟩,⟨Z821,Z2019,(R u63 Z3137 63),Z821⟩,⟨Z1187,Z2253,Z3906,Z1187⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1444 92),Z2665,Z4076⟩,⟨(R u92 Z597 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),(R u92 Z597 92)⟩,⟨Z960,Z2055,(R (R Z3226 u125 125) u128 128),Z960⟩,⟨Z1222,(R u45 Z2285 45),Z3934,Z1222⟩⟩,⟨⟨Z345,Z1500,(R u119 Z2727 119),Z4122⟩,⟨Z700,(R u98 Z1837 98),(R Z3013 u114 114),Z700⟩,⟨Z1039,(R u34 Z2131 34),(R u63 Z3267 63),Z1039⟩,⟨Z1265,Z2371,Z3960,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1341,Z2474,Z4030⟩,⟨(R u65 Z450 65),Z1539,(R u127 (R u119 Z2840 119) 127),Z4165⟩,⟨Z793,(R u98 Z1943 98),(R (R Z3097 u28 28) u188 188),Z793⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3756,(R u82 Z1121 82)⟩⟩,⟨⟨Z185,(R u92 Z1428 92),Z2614,Z4059⟩,⟨Z547,(R (R Z1628 u28 28) u160 160),Z2901,Z547⟩,⟨(R Z825 u79 79),Z2039,Z3177,(R Z825 u79 79)⟩,⟨Z1197,Z2257,Z3913,Z1197⟩⟩,⟨⟨Z282,(R Z1469 u157 157),Z2690,Z4105⟩,⟨(R u92 Z611 92),Z1780,(R (R Z2964 u123 123) u125 125),(R u92 Z611 92)⟩,⟨(R Z966 u81 81),Z2060,(R u63 Z3233 63),(R Z966 u81 81)⟩,⟨Z1226,(R (R u45 Z2302 45) u173 173),Z3939,Z1226⟩⟩,⟨⟨Z398,Z1509,(R Z2751 u125 125),Z4137⟩,⟨Z706,(R u98 Z1841 98),(R u63 Z3019 63),Z706⟩,⟨Z1058,(R u98 Z2154 98),(R u63 Z3271 63),Z1058⟩,⟨Z1274,(R Z2377 u109 109),(R (R Z3966 u15 15) u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1366 u28 28) u155 155),(R (R Z2484 u111 111) u128 128),Z4038⟩,⟨Z472,Z1545,(R u127 (R u119 Z2847 119) 127),Z472⟩,⟨Z797,Z1955,(R u92 Z3117 92),Z797⟩,⟨(R (R Z1153 u55 55) u151 151),Z2223,Z3866,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1433 92),(R u119 Z2621 119),Z4063⟩,⟨(R Z559 u79 79),(R u92 Z1643 92),(R Z2933 u185 185),(R Z559 u79 79)⟩,⟨(R u82 Z907 82),Z2044,(R Z3200 u190 190),(R u82 Z907 82)⟩,⟨Z1211,Z2262,Z3918,Z1211⟩⟩,⟨⟨Z293,Z1478,(R Z2696 u114 114),Z4111⟩,⟨(R u45 Z637 45),Z1792,(R Z2990 u50 50),(R u45 Z637 45)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2093,(R u63 Z3239 63),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1231,(R u45 Z2339 45),Z3946,Z1231⟩⟩,⟨⟨Z403,Z1516,Z2787,Z4153⟩,⟨Z717,Z1882,(R u63 Z3029 63),Z717⟩,⟨(R Z1071 u81 81),(R u98 Z2161 98),Z3317,(R Z1071 u81 81)⟩,⟨(R Z1283 u81 81),(R u63 (R u45 Z2385 45) 63),(R (R Z3975 u15 15) u79 79),(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u92 Z1375 92),Z2488,Z4045⟩,⟨Z498,Z1552,(R u119 Z2855 119),Z498⟩,⟨Z817,(R (R Z1983 u55 55) u167 167),(R u63 (R u45 Z3127 45) 63),Z817⟩,⟨(R u119 Z1168 119),Z2242,Z3900,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1439 92),Z2636,Z4070⟩,⟨(R (R Z588 u28 28) u140 140),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2946,(R (R Z588 u28 28) u140 140)⟩,⟨Z935,Z2051,Z3222,Z935⟩,⟨Z1215,Z2268,Z3925,Z1215⟩⟩,⟨⟨Z330,(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u181 181),Z4118⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1827 98),Z2997,(R (R Z666 u79 79) u109 109)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2112 u97 97) u109 109),(R u63 Z3246 63),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1248,Z2367,Z3955,Z1248⟩⟩,⟨⟨(R u1 Z420 1),Z1529,Z2795,Z4157⟩,⟨Z721,(R (R Z1903 u97 97) u109 109),(R u63 Z3036 63),Z721⟩,⟨(R u82 Z1103 82),(R Z2195 u171 171),Z3488,(R u82 Z1103 82)⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),(R (R Z3979 u15 15) u79 79),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1328 82) 92),(R Z2459 u176 176),Z4022⟩,⟨(R u65 Z446 65),Z1535,(R Z2804 u114 114),Z4162⟩,⟨Z790,(R u98 Z1937 98),(R (R Z3093 u28 28) u188 188),Z790⟩,⟨(R u82 Z1115 82),Z2211,Z3632,(R u82 Z1115 82)⟩⟩,⟨⟨Z172,(R u92 Z1425 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4053⟩,⟨Z541,(R u63 Z1568 63),(R u119 Z2891 119),Z541⟩,⟨Z822,Z2020,(R u63 (R u45 Z3138 45) 63),Z822⟩,⟨Z1190,Z2254,Z3907,Z1190⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1446 92),Z2678,Z4077⟩,⟨Z606,Z1746,(R (R Z2960 u123 123) u125 125),Z606⟩,⟨Z961,Z2056,(R (R Z3227 u125 125) u128 128),Z961⟩,⟨Z1223,(R (R u45 Z2297 45) u173 173),Z3935,Z1223⟩⟩,⟨⟨(R Z352 u79 79),Z1503,(R u119 Z2730 119),Z4123⟩,⟨Z701,(R u98 Z1838 98),(R Z3015 u114 114),Z701⟩,⟨Z1051,(R u98 Z2145 98),(R u63 Z3268 63),Z1051⟩,⟨Z1267,Z2374,(R (R Z3963 u15 15) u79 79),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1356,Z2476,Z4032⟩,⟨(R u65 Z452 65),Z1540,(R u127 (R u119 Z2841 119) 127),Z4166⟩,⟨Z794,(R u98 Z1944 98),Z3111,Z794⟩,⟨Z1126,(R Z2220 u123 123),Z3773,Z1126⟩⟩,⟨⟨(R Z190 u66 66),(R u92 Z1429 92),(R (R Z2615 u55 55) u179 179),Z4060⟩,⟨Z548,(R (R Z1629 u28 28) u160 160),(R Z2911 u128 128),Z548⟩,⟨(R Z826 u79 79),Z2041,Z3196,(R Z826 u79 79)⟩,⟨Z1200,Z2258,Z3914,Z1200⟩⟩,⟨⟨Z287,(R Z1470 u157 157),Z2691,Z4108⟩,⟨Z613,Z1781,Z2965,Z613⟩,⟨(R Z967 u81 81),Z2064,(R u63 Z3235 63),(R Z967 u81 81)⟩,⟨Z1227,Z2329,(R (R Z3940 u15 15) u79 79),Z1227⟩⟩,⟨⟨Z400,Z1510,Z2753,Z4138⟩,⟨Z707,Z1850,(R u63 Z3023 63),Z707⟩,⟨Z1063,(R u98 Z2157 98),(R u63 Z3272 63),Z1063⟩,⟨Z1277,(R Z2378 u109 109),(R (R Z3969 u15 15) u79 79),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1367 u155 155),(R (R Z2485 u111 111) u128 128),Z4039⟩,⟨Z486,Z1546,(R u127 (R u119 Z2849 119) 127),Z486⟩,⟨Z814,Z1958,(R (R Z3118 u123 123) u128 128),Z814⟩,⟨(R (R Z1154 u55 55) u151 151),Z2229,Z3895,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1436 92),Z2623,Z4064⟩,⟨(R Z560 u79 79),(R u92 Z1644 92),(R Z2934 u185 185),(R Z560 u79 79)⟩,⟨(R u82 Z910 82),Z2045,(R Z3201 u190 190),(R u82 Z910 82)⟩,⟨Z1212,Z2265,(R (R Z3919 u15 15) u79 79),Z1212⟩⟩,⟨⟨Z300,Z1481,(R Z2697 u114 114),Z4112⟩,⟨(R u45 Z638 45),(R Z1795 u97 97),Z2992,(R u45 Z638 45)⟩,⟨(R u82 Z1008 82),Z2094,(R u63 Z3240 63),(R u82 Z1008 82)⟩,⟨Z1232,Z2345,Z3949,Z1232⟩⟩,⟨⟨Z404,Z1519,Z2788,Z4154⟩,⟨Z718,Z1888,(R u63 Z3030 63),Z718⟩,⟨(R Z1072 u81 81),Z2166,Z3324,(R Z1072 u81 81)⟩,⟨(R Z1285 u81 81),(R u63 Z2390 63),(R (R Z3976 u15 15) u79 79),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),Z2499,Z4046⟩,⟨(R Z509 u66 66),(R u63 Z1557 63),Z2859,(R Z509 u66 66)⟩,⟨Z818,(R u119 Z1990 119),(R u63 Z3128 63),Z818⟩,⟨(R Z1176 u95 95),Z2243,Z3901,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1440 92),(R Z2644 u123 123),Z4073⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 Z1735 98),Z2947,(R (R Z590 u28 28) u140 140)⟩,⟨(R Z941 u17 17),Z2052,Z3223,(R Z941 u17 17)⟩,⟨Z1216,Z2269,Z3928,Z1216⟩⟩,⟨⟨Z332,(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u181 181),Z4119⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1828 98),Z2998,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),(R (R Z2115 u97 97) u109 109),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z1012 82)⟩,⟨(R Z1260 u17 17),Z2368,Z3956,(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z426 1),Z1530,Z2799,Z4158⟩,⟨Z723,(R (R Z1904 u97 97) u109 109),(R u63 Z3037 63),Z723⟩,⟨(R u82 Z1107 82),(R Z2196 u171 171),Z3493,(R u82 Z1107 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2435,(R (R Z3980 u15 15) u79 79),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u92 (R u82 Z1329 82) 92),(R Z2460 u176 176),Z4025⟩,⟨(R u65 Z447 65),Z1536,(R u127 (R u119 Z2834 119) 127),Z4163⟩,⟨Z791,(R u98 Z1938 98),(R (R Z3094 u28 28) u188 188),Z791⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3641,(R u82 Z1119 82)⟩⟩,⟨⟨Z176,(R u92 Z1426 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4054⟩,⟨Z542,(R u63 Z1571 63),(R u119 Z2895 119),Z542⟩,⟨Z823,Z2021,(R u63 Z3139 63),Z823⟩,⟨Z1191,Z2255,Z3909,Z1191⟩⟩,⟨⟨Z244,Z1447,Z2681,Z4078⟩,⟨(R u92 Z607 92),Z1763,(R (R Z2961 u123 123) u125 125),(R u92 Z607 92)⟩,⟨Z963,Z2057,(R Z3229 u128 128),Z963⟩,⟨Z1224,(R (R u45 Z2299 45) u173 173),Z3936,Z1224⟩⟩,⟨⟨Z353,Z1504,Z2733,Z4135⟩,⟨Z704,(R u98 Z1839 98),(R Z3016 u114 114),Z704⟩,⟨Z1052,(R u98 Z2148 98),(R u63 Z3269 63),Z1052⟩,⟨Z1268,Z2375,(R (R Z3964 u15 15) u79 79),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1363 u28 28) u155 155),Z2479,Z4034⟩,⟨Z455,Z1541,(R u127 (R u119 Z2843 119) 127),Z4167⟩,⟨Z795,(R u98 Z1948 98),(R u92 Z3112 92),Z795⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3774,Z1129⟩⟩,⟨⟨(R Z191 u66 66),(R u92 Z1430 92),(R (R Z2616 u55 55) u179 179),Z4061⟩,⟨Z554,(R Z1630 u160 160),Z2912,Z554⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2042,(R Z3198 u190 190),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,Z2259,Z3916,Z1202⟩⟩,⟨⟨Z288,(R Z1471 u157 157),Z2692,Z4109⟩,⟨Z618,Z1789,Z2966,Z618⟩,⟨Z970,(R u45 Z2076 45),(R u63 Z3236 63),Z970⟩,⟨Z1228,(R u45 Z2332 45),Z3944,Z1228⟩⟩,⟨⟨Z401,Z1513,Z2755,Z4139⟩,⟨Z713,Z1852,(R u63 Z3024 63),Z713⟩,⟨Z1064,(R u98 Z2158 98),(R u63 Z3273 63),Z1064⟩,⟨Z1280,(R Z2379 u109 109),(R (R Z3970 u15 15) u79 79),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1369 92),(R (R Z2486 u111 111) u128 128),Z4041⟩,⟨Z489,Z1547,(R u127 (R u119 Z2850 119) 127),Z489⟩,⟨Z815,(R (R Z1979 u55 55) u167 167),(R u63 Z3125 63),Z815⟩,⟨(R (R Z1155 u55 55) u151 151),Z2230,Z3896,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1437 92),(R u119 Z2632 119),Z4067⟩,⟨(R Z564 u79 79),(R u92 Z1649 92),(R Z2935 u185 185),(R Z564 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2046,Z3220,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,Z2266,Z3923,Z1213⟩⟩,⟨⟨Z310,Z1490,(R Z2699 u114 114),Z4113⟩,⟨Z650,(R Z1796 u97 97),Z2994,Z650⟩,⟨(R u82 Z1009 82),Z2106,(R u63 Z3242 63),(R u82 Z1009 82)⟩,⟨Z1233,Z2348,Z3950,Z1233⟩⟩,⟨⟨Z405,Z1527,Z2793,Z4155⟩,⟨Z719,Z1894,(R u63 Z3031 63),Z719⟩,⟨(R Z1075 u81 81),Z2170,Z3325,(R Z1075 u81 81)⟩,⟨(R Z1286 u81 81),(R u63 (R u45 Z2394 45) 63),(R (R Z3977 u15 15) u79 79),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u92 Z1421 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4048⟩,⟨(R Z510 u66 66),(R u63 Z1560 63),(R u119 Z2886 119),(R Z510 u66 66)⟩,⟨Z819,(R Z2006 u111 111),(R u63 Z3135 63),Z819⟩,⟨Z1182,Z2250,Z3902,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1441 92),Z2647,Z4074⟩,⟨Z593,(R u98 Z1736 98),Z2948,Z593⟩,⟨Z948,Z2053,(R (R Z3224 u125 125) u128 128),Z948⟩,⟨Z1217,Z2273,Z3929,Z1217⟩⟩,⟨⟨Z333,(R Z1498 u125 125),(R (R Z2724 u55 55) u181 181),Z4120⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1829 98),Z3003,(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,(R (R Z2116 u97 97) u109 109),(R u63 Z3265 63),Z1023⟩,⟨Z1262,Z2369,Z3957,Z1262⟩⟩,⟨⟨(R u65 Z434 65),Z1532,(R Z2800 u114 114),Z4159⟩,⟨Z777,Z1905,Z3071,Z777⟩,⟨(R u82 Z1108 82),Z2198,Z3496,(R u82 Z1108 82)⟩,⟨(R u82 Z1319 82),Z2450,Z4017,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
