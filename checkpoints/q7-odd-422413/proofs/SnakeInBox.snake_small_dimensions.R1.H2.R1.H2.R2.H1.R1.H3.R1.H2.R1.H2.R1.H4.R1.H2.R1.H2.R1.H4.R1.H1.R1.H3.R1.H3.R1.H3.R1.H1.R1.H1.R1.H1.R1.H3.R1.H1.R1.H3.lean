import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2014703 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 778327) (lf 3506559)) (node (lf 113809185431687) (lf 5436416071) (lf 7449927759) (lf 131953610063926)) (node (lf 118209782145159) (lf 8191291231262545068174) (lf 1056879) (lf 118209782145159)) (node (lf 96218610196615) (lf 999917878962176198) (lf 3195205) (lf 96218610196615))) (node (node (lf 11208417415) (lf 2039961) (lf 1585337443887579224) (lf 85772107743256)) (node (lf 10035389090457605750796) (lf 15638143177) (lf 132506990739664) (lf 131955220676686)) (node (lf 32437539397643) (lf 132505178595529) (lf 1056881) (lf 32437539397643)) (node (lf 1384585) (lf 136903762043081) (lf 3490135) (lf 1384585))) (node (node (lf 5033385995) (lf 2072749) (lf 131407143526599) (lf 113260167282716)) (node (lf 12013723795) (lf 5436448843) (lf 68727597867123) (lf 133056342933606)) (node (lf 102815008776331) (lf 120410953375891) (lf 3522833) (lf 102815008776331)) (node (lf 1417387) (lf 104576584825607806998102042) (lf 3342691) (lf 1417387))) (node (node (lf 918828892453707914) (lf 1630279) (lf 1080992019110232232) (lf 1294366)) (node (lf 47832447000599) (lf 8707854109071898132620) (lf 136905574121688) (lf 47832447000599)) (node (lf 10551960982613777367054) (lf 16443416787) (lf 3457327) (lf 10551960982613777367054)) (node (lf 130853629116558) (lf 6241755165) (lf 3375481) (lf 130853629116558)))) (node (node (node (lf 9799024774) (lf 1396149973036711958) (lf 6376087583) (lf 86871082516496)) (node (lf 96217938911371) (lf 7047094345) (lf 16175194319) (lf 117660227125306)) (node (lf 7896026205551489900678) (lf 8781650092016033906830) (lf 1007679) (lf 7896026205551489900678)) (node (lf 127005875364007) (lf 999917328870719638) (lf 3211591) (lf 127005875364007))) (node (node (lf 1122313) (lf 11585104751532957843482) (lf 23757373539) (lf 113259898847256)) (node (lf 936828446616682632) (lf 1663051) (lf 13651140117479000129618) (lf 119861129461846)) (node (lf 32437673615371) (lf 132505178546321) (lf 3227907) (lf 32437673615371)) (node (lf 32438747504683) (lf 1117012018962432152) (lf 3490139) (lf 32438747504683))) (node (node (lf 10403045515) (lf 4228341815) (lf 1071984270166999206) (lf 1277980)) (node (lf 14161436819) (lf 5436448781) (lf 13724936101522781667380) (lf 1982578)) (node (lf 120409073868939) (lf 1089988771796639890) (lf 3490073) (lf 120409073868939)) (node (lf 1941677) (lf 999920078253867210) (lf 3244397) (lf 1941677))) (node (node (lf 43432789811215) (lf 12027664488512367419398) (lf 68727060930637) (lf 100067235512366)) (node (lf 47832446984199) (lf 61028331806791) (lf 8255332443) (lf 47832446984199)) (node (lf 122056462254230) (lf 16443482325) (lf 3359031) (lf 122056462254230)) (node (lf 32439284441139) (lf 139103053766861) (lf 3539321) (lf 32439284441139)))) (node (node (node (lf 4765048839) (lf 12282388631) (lf 14967070927) (lf 117657408552976)) (node (lf 113810124955783) (lf 7047028745) (lf 16040714415) (lf 131953878499386)) (node (lf 1261056275853262868) (lf 7583965263) (lf 14093889000143992897598) (lf 1261056275853262868)) (node (lf 1035927981531660455) (lf 66526426882073) (lf 3490127) (lf 1035927981531660455))) (node (node (lf 900812294652502150) (lf 102816351084699) (lf 1892455) (lf 1245208)) (node (lf 1204243) (lf 1486237360156401674) (lf 134706483585203) (lf 136353804124246)) (node (lf 87421711769747) (lf 50033618231379) (lf 3449251) (lf 87421711769747)) (node (lf 96218878664843) (lf 67626206978131) (lf 3408225) (lf 96218878664843))) (node (node (lf 13624369291) (lf 4228309023) (lf 66528037642343) (lf 138548935098396)) (node (lf 116558702747794) (lf 14832738507) (lf 139104664576213) (lf 136355548954736)) (node (lf 1279072873654468628) (lf 6241820755) (lf 3359007) (lf 1279072873654468628)) (node (lf 61026049810447) (lf 1810525) (lf 3375473) (lf 61026049810447))) (node (node (lf 25840603750407) (lf 113812943986823) (lf 139104396091565) (lf 126455514972206)) (node (lf 118208171548823) (lf 100949364644900102929465414) (lf 68727732084845) (lf 118208171548823)) (node (lf 160532187676712) (lf 12617996333166656897046) (lf 3522871) (lf 160532187676712)) (node (lf 11289920813158069854226) (lf 139103053652125) (lf 3391869) (lf 11289920813158069854226)))) (node (node (node (lf 13355786375) (lf 1499289) (lf 14966972575) (lf 131951059927056)) (node (lf 7600770206283894702214) (lf 13490512009) (lf 111225898279995991730552880) (lf 117661569302606)) (node (lf 972861642219094152) (lf 7583965201) (lf 8658067569) (lf 972861642219094152)) (node (lf 1384489) (lf 5973286937) (lf 3162451) (lf 1384489))) (node (node (lf 2885787659) (lf 2072763) (lf 13208364209916567142438) (lf 86871887822876)) (node (lf 5570224147) (lf 120410416439435) (lf 134156727763122) (lf 136354072559706)) (node (lf 120407060603019) (lf 120410953392339) (lf 3383707) (lf 120407060603019)) (node (lf 3020251149) (lf 67626072694811) (lf 3514795) (lf 3020251149))) (node (node (lf 9887797121270329483274) (lf 1679561) (lf 132506789404841) (lf 113260301500446)) (node (lf 17044108140551) (lf 15906513101) (lf 1693423836756607080) (lf 138555109113976)) (node (lf 1302559) (lf 6241820693) (lf 3490079) (lf 1302559)) (node (lf 91277957943849737030778894) (lf 6241869853) (lf 3424627) (lf 91277957943849737030778894))) (node (node (lf 96216999387275) (lf 127008023044231) (lf 1957999) (lf 113261912113206)) (node (lf 118209782145171) (lf 131405666967751) (lf 14020102025499227553884) (lf 118209782145171)) (node (lf 30239724216359) (lf 119311441748119) (lf 3522875) (lf 30239724216359)) (node (lf 133603213598867) (lf 1135028616763637916) (lf 3383707) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 778319) (lf 3539327)) (node (lf 96217938927759) (lf 5973286983) (lf 7449927727) (lf 136351656640566)) (node (lf 6715326495144419672198) (lf 8781587041621250719886) (lf 1056831) (lf 6715326495144419672198)) (node (lf 127005338443943) (lf 999917878962176150) (lf 3227973) (lf 127005338443943))) (node (node (lf 13355901063) (lf 136351657033880) (lf 1585337443887579216) (lf 86871619387416)) (node (lf 10035389090457605750792) (lf 14564270217) (lf 1990771) (lf 133054732320846)) (node (lf 50031738724379) (lf 114912858284177) (lf 3162371) (lf 50031738724379)) (node (lf 1908905) (lf 119311441666201) (lf 3539287) (lf 1908905))) (node (node (lf 10403029131) (lf 2072733) (lf 127008828350631) (lf 117658213859356)) (node (lf 14161207443) (lf 6241755211) (lf 68727597867093) (lf 136354877866086)) (node (lf 120407194820747) (lf 133605092909203) (lf 3178773) (lf 120407194820747)) (node (lf 11611234445) (lf 122610379350227) (lf 3359079) (lf 11611234445))) (node (node (lf 1171471) (lf 47834058006599) (lf 1117020816129196200) (lf 131951999451166)) (node (lf 30238650327059) (lf 1695823) (lf 8389615731) (lf 30238650327059)) (node (lf 86441664369572064459407374) (lf 14295916693) (lf 3522863) (lf 86441664369572064459407374)) (node (lf 1071952929991475342) (lf 8389369885) (lf 3424633) (lf 1071952929991475342)))) (node (node (node (lf 2617319431) (lf 1396149973036613654) (lf 6376054815) (lf 100065222246416)) (node (lf 113810124955787) (lf 5436416009) (lf 16175194287) (lf 119859250413626)) (node (lf 7896026205551422750854) (lf 1712209) (lf 909407) (lf 7896026205551422750854)) (node (lf 127005338427527) (lf 1777753) (lf 3162443) (lf 127005338427527))) (node (node (lf 9740205152083657170950) (lf 94905178124557991190806554) (lf 23757471843) (lf 117657945423896)) (node (lf 114358941237388) (lf 50033081294923) (lf 13651140117478999998514) (lf 126458199326806)) (node (lf 50029859659787) (lf 1080978823360118984) (lf 3260675) (lf 50029859659787)) (node (lf 32438747488267) (lf 1117012018828214424) (lf 3539291) (lf 32438747488267))) (node (node (lf 11476787339) (lf 4228341807) (lf 1071984270166769830) (lf 131951865233436)) (node (lf 29139004497941) (lf 7315628109) (lf 13724936103172250435636) (lf 2031736)) (node (lf 6862900449933387776138) (lf 1089990970819895442) (lf 3522841) (lf 6862900449933387776138)) (node (lf 15906218125) (lf 999920078253867162) (lf 3309933) (lf 15906218125))) (node (node (lf 43433863553039) (lf 12027736546106405347334) (lf 1639371844329504812) (lf 102266258800686)) (node (lf 87421443301523) (lf 61028331806735) (lf 8255332411) (lf 87421443301523)) (node (lf 122056462254222) (lf 1761367) (lf 3408183) (lf 122056462254222)) (node (lf 32439284424723) (lf 121510733389981) (lf 3187075) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 12282290327) (lf 14967070879) (lf 119856431841296)) (node (lf 113811198697607) (lf 14027399367) (lf 1974385) (lf 133053390143546)) (node (lf 1261056275853262856) (lf 5436465169) (lf 1958111) (lf 1261056275853262856)) (node (lf 1035923583082487942) (lf 8120901717) (lf 3539279) (lf 1035923583082487942))) (node (node (lf 1138699) (lf 102816283967642) (lf 56631493189671) (lf 131951596797976)) (node (lf 1543675923) (lf 120410416455883) (lf 133605898215603) (lf 138552827412566)) (node (lf 87421711769739) (lf 63228026216531) (lf 3482023) (lf 87421711769739)) (node (lf 102816082649227) (lf 51133398278171) (lf 3440993) (lf 102816082649227))) (node (node (lf 13624500363) (lf 4228243487) (lf 13282160193960348811304) (lf 95668115193886)) (node (lf 1237015) (lf 15906480331) (lf 138555110105300) (lf 138554572243056)) (node (lf 1279072873654468620) (lf 7852433491) (lf 3408159) (lf 1279072873654468620)) (node (lf 61026049777679) (lf 6241869909) (lf 3457393) (lf 61026049777679))) (node (node (lf 43432789794823) (lf 127008023060679) (lf 132507057627309) (lf 1425454)) (node (lf 118207768879239) (lf 100949364644900102929465358) (lf 68727732084829) (lf 118207768879239)) (node (lf 1417385) (lf 12617996333166656798742) (lf 3359035) (lf 1417385)) (node (lf 11289920815357093109778) (lf 1135028616763703500) (lf 3416479) (lf 11289920815357093109778)))) (node (node (node (lf 10134610055) (lf 2039991) (lf 1004422578034032798) (lf 133050571571216)) (node (lf 7600842263877932630150) (lf 14564335817) (lf 132507124990184) (lf 119860592590926)) (node (lf 1269787) (lf 101553901283135817486237712) (lf 1056893) (lf 1269787)) (node (lf 2751782921) (lf 8120901657) (lf 3277139) (lf 2751782921))) (node (node (lf 1812062219) (lf 12550774941) (lf 13208364209366475784230) (lf 95667980976156)) (node (lf 5570256915) (lf 113263389532298) (lf 1099011914909499570) (lf 138553095848026)) (node (lf 120409073885339) (lf 133605092925651) (lf 3178761) (lf 120409073885339)) (node (lf 7315234859) (lf 104576584825608357357961290) (lf 3539297) (lf 7315234859))) (node (node (lf 86321394720907) (lf 1745097) (lf 136904835915945) (lf 117658348077086)) (node (lf 30238650343447) (lf 15906611405) (lf 1693423836756607064) (lf 30238650343447)) (node (lf 17044242358287) (lf 7852433429) (lf 3522847) (lf 17044242358287)) (node (lf 96218677297294) (lf 68725718605853) (lf 3309941) (lf 96218677297294))) (node (node (lf 113809185431691) (lf 963883583378350214) (lf 7584211047) (lf 117659958689846)) (node (lf 100615985488007) (lf 131405532717255) (lf 16980549853) (lf 100615985488007)) (node (lf 30239724199943) (lf 119311441649815) (lf 3350935) (lf 30239724199943)) (node (lf 102266796662930) (lf 1135028616360984732) (lf 3408255) (lf 102266796662930))))) (node (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 778271) (lf 83572547584016)) (node (lf 113810124972175) (lf 4899528713) (lf 7449731119) (lf 138550679928886)) (node (lf 7896026205551489900690) (lf 8781650092566125297806) (lf 1007727) (lf 7896026205551489900690)) (node (lf 127004935774343) (lf 972895731106496662) (lf 3293509) (lf 127004935774343))) (node (node (lf 13356032135) (lf 1531963) (lf 1585337443887546448) (lf 100065759117336)) (node (lf 79724123619464) (lf 15638012041) (lf 67627817787443) (lf 136353267253326)) (node (lf 32437673615379) (lf 132505178595473) (lf 3187075) (lf 32437673615379)) (node (lf 15637749897) (lf 136903762043033) (lf 3359067) (lf 15637749897))) (node (node (lf 11476770955) (lf 16979959965) (lf 131407143297191) (lf 119857237147676)) (node (lf 12013756563) (lf 7315497035) (lf 68727597867061) (lf 138553901154406)) (node (lf 120409073901723) (lf 133605361344659) (lf 3375385) (lf 120409073901723)) (node (lf 15906218155) (lf 121510733439131) (lf 3424615) (lf 15906218155))) (node (node (lf 17043571204107) (lf 56630687948871) (lf 1117024664621220008) (lf 136350046027806)) (node (lf 30238650327047) (lf 61028331806795) (lf 8389615707) (lf 30238650327047)) (node (lf 87421577519247) (lf 14832836821) (lf 3309875) (lf 87421577519247)) (node (lf 62125695688721) (lf 139103053766869) (lf 3449251) (lf 62125695688721)))) (node (node (node (lf 1543626759) (lf 11437260579116744491030) (lf 6375989279) (lf 102264245534736)) (node (lf 113811198697611) (lf 7047159881) (lf 16040911055) (lf 126456320278586)) (node (lf 1253401) (lf 5436465229) (lf 909375) (lf 1253401)) (node (lf 127005875298439) (lf 8120901719) (lf 3293515) (lf 127005875298439))) (node (node (lf 110511187435657) (lf 12550824091) (lf 1884387) (lf 119856968712216)) (node (lf 114358941237384) (lf 50033081278475) (lf 13651140116928103333938) (lf 1753174)) (node (lf 50031738740763) (lf 1080978823225868432) (lf 3293443) (lf 50031738740763)) (node (lf 1342097980676988938) (lf 1794139) (lf 3318163) (lf 1342097980676988938))) (node (node (lf 13624270987) (lf 4228341791) (lf 1071983720075411622) (lf 133051376877596)) (node (lf 46731190542357) (lf 7315496973) (lf 139104933028083) (lf 2064508)) (node (lf 8043618171440365453450) (lf 1089990970954113170) (lf 3490077) (lf 8043618171440365453450)) (node (lf 1433647) (lf 999920078253801626) (lf 3342701) (lf 1433647))) (node (node (lf 25840603750411) (lf 118211393167559) (lf 1639378441399271468) (lf 113261375242286)) (node (lf 118207768879251) (lf 61028197556239) (lf 8255135803) (lf 118207768879251)) (node (lf 122056462221454) (lf 48934106587159) (lf 3424567) (lf 122056462221454)) (node (lf 63225878470707) (lf 139103053766813) (lf 3219847) (lf 63225878470707)))) (node (node (node (lf 10134560903) (lf 100617260679318) (lf 14967038159) (lf 126453501706256)) (node (lf 113811198828687) (lf 14564270279) (lf 111225898279995991999184976) (lf 136351925076026)) (node (lf 84122774184073) (lf 62127843434513) (lf 1949918) (lf 84122774184073)) (node (lf 1035927981128999046) (lf 5973385241) (lf 3211601) (lf 1035927981128999046))) (node (node (lf 1006739467) (lf 1532077) (lf 13208364209916567371846) (lf 136349643374616)) (node (lf 1812111379) (lf 113813212455051) (lf 134156727894226) (lf 1785946)) (node (lf 120407194837147) (lf 12470512451469814947858) (lf 3514795) (lf 120407194837147)) (node (lf 95669055742090) (lf 51133398212635) (lf 3473761) (lf 95669055742090))) (node (node (lf 15944059559947) (lf 696393) (lf 136905372803303) (lf 100066161770526)) (node (lf 17044108140563) (lf 13758980237) (lf 2039929) (lf 136355683172466)) (node (lf 14832345243) (lf 6241853525) (lf 3440927) (lf 14832345243)) (node (lf 91277957943850287122169870) (lf 6241869901) (lf 3482023) (lf 91277957943850287122169870))) (node (node (lf 43433863667727) (lf 127008023109831) (lf 131957301805228) (lf 131953073193006)) (node (lf 100615985488019) (lf 100949364644900102929432590) (lf 68727329366109) (lf 100615985488019)) (node (lf 1409192) (lf 12617996332616565440534) (lf 3391803) (lf 1409192)) (node (lf 133603213631667) (lf 995415378645057692) (lf 3539325) (lf 133603213631667)))) (node (node (node (lf 11208351879) (lf 1384601) (lf 6241853521) (lf 136349106503696)) (node (lf 7600842271574514024582) (lf 15638077641) (lf 132507124990160) (lf 126457662455886)) (node (lf 32437673631771) (lf 132505178595533) (lf 8658034801) (lf 32437673631771)) (node (lf 1384615) (lf 136903762043093) (lf 3359063) (lf 1384615))) (node (node (lf 5033287691) (lf 16980074669) (lf 128108608643271) (lf 100066027552796)) (node (lf 5570453523) (lf 119860459298954) (lf 133605831098546) (lf 1884262)) (node (lf 102815008776339) (lf 133605361361107) (lf 3244301) (lf 102815008776339)) (node (lf 7315267629) (lf 104576584825608357357961242) (lf 3162467) (lf 7315267629))) (node (node (lf 95117487743115) (lf 1745101) (lf 136905372803273) (lf 119857371365406)) (node (lf 47830836387863) (lf 14832738445) (lf 1693423836756508760) (lf 47830836387863)) (node (lf 10551960982613777399830) (lf 14564368595) (lf 3178789) (lf 10551960982613777399830)) (node (lf 130853629149350) (lf 6241820701) (lf 3342709) (lf 130853629149350))) (node (node (lf 87420906365063) (lf 1035941177416278150) (lf 7584211023) (lf 119858981978166)) (node (lf 118208171532423) (lf 131405532684431) (lf 139104597410012) (lf 118208171532423)) (node (lf 56628540203047) (lf 122609976631495) (lf 3547567) (lf 56628540203047)) (node (lf 133053122240658) (lf 1826911) (lf 3441023) (lf 133053122240658))))) (node (node (node (node (lf 1204363) (lf 1396149973036711974) (lf 6376087631) (lf 85771570872336)) (node (lf 113811198713999) (lf 5973352521) (lf 16175194343) (lf 113262180548666)) (node (lf 7896026202252887867526) (lf 8781650092566125265038) (lf 1007711) (lf 7896026202252887867526)) (node (lf 100617059360903) (lf 999917878962077846) (lf 3342661) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 11585104751532957909018) (lf 1859683) (lf 102264782405656)) (node (lf 936828446616682632) (lf 8560262142083443769480) (lf 64329148424243) (lf 138552290541646)) (node (lf 50029859659795) (lf 132505178579089) (lf 3195139) (lf 50029859659795)) (node (lf 1400875) (lf 1117012018962530456) (lf 3391835) (lf 1400875))) (node (node (lf 13624254603) (lf 138550948757660) (lf 1071984270166999238) (lf 126454307012636)) (node (lf 14161240211) (lf 6241787981) (lf 13724918087124272185396) (lf 1966192)) (node (lf 120409073868947) (lf 981902380739747986) (lf 3424537) (lf 120409073868947)) (node (lf 1417357) (lf 120410684874907) (lf 3309929) (lf 1417357))) (node (node (lf 25840603766799) (lf 47834057990151) (lf 1941613) (lf 138549069316126)) (node (lf 47832447049751) (lf 44535523139599) (lf 8389615675) (lf 47832447049751)) (node (lf 87421510402190) (lf 16443449557) (lf 3326259) (lf 87421510402190)) (node (lf 1466419) (lf 121510733455517) (lf 3506553) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 12282388647) (lf 14967070935) (lf 113259361976336)) (node (lf 96217938911367) (lf 5973286921) (lf 16040911023) (lf 1523770)) (node (lf 48929945346057) (lf 5436465225) (lf 778303) (lf 48929945346057)) (node (lf 819750800968704134) (lf 5973401625) (lf 3359055) (lf 819750800968704134))) (node (node (lf 110512261177481) (lf 12550758555) (lf 1982691) (lf 126454038577176)) (node (lf 114358941221000) (lf 1486230763086635018) (lf 134706483716275) (lf 131955757547606)) (node (lf 50031738707987) (lf 1728595) (lf 3326211) (lf 50031738707987)) (node (lf 102816082665643) (lf 51133398278219) (lf 3375457) (lf 102816082665643))) (node (node (lf 11476885643) (lf 4228309039) (lf 1908841) (lf 136349911810076)) (node (lf 10182981059645553156114) (lf 14027432139) (lf 136905641320661) (lf 133057014022256)) (node (lf 51129237069845) (lf 5973385299) (lf 3522845) (lf 51129237069845)) (node (lf 25841409253391) (lf 999919527894007962) (lf 3285391) (lf 25841409253391))) (node (node (lf 43432789794827) (lf 127007486189767) (lf 139104396091597) (lf 119858445107246)) (node (lf 87421443301511) (lf 61028197523471) (lf 2072701) (lf 87421443301511)) (node (lf 999886538786652302) (lf 12617996333166656897094) (lf 3506487) (lf 999886538786652302)) (node (lf 63225610002451) (lf 139103053717661) (lf 3375485) (lf 63225610002451)))) (node (node (node (lf 11208302727) (lf 1499305) (lf 14967038111) (lf 1179664)) (node (lf 6420178585566483398790) (lf 15638012103) (lf 111225898279995991998988336) (lf 138550948364346)) (node (lf 10268893321) (lf 7583965261) (lf 8658067577) (lf 10268893321)) (node (lf 1035927981531652230) (lf 8120901705) (lf 3244369) (lf 1035927981531652230))) (node (node (lf 1812045835) (lf 1532061) (lf 13208364209916567371814) (lf 138548666662936)) (node (lf 3422724115) (lf 120410282221707) (lf 134156727894194) (lf 131956025983066)) (node (lf 120407060603027) (lf 12470512453668838203410) (lf 3547567) (lf 120407060603027)) (node (lf 102266125508746) (lf 67626206978075) (lf 3490145) (lf 102266125508746))) (node (node (lf 42333143965709) (lf 178126521466952) (lf 132506789404873) (lf 102265185058846)) (node (lf 30238247673875) (lf 14832771277) (lf 13872528070710125199448) (lf 138554706460786)) (node (lf 990878240020267148) (lf 7852499029) (lf 3473695) (lf 990878240020267148)) (node (lf 91277957943850287122137102) (lf 8389369947) (lf 3391859) (lf 91277957943850287122137102))) (node (node (lf 87420906365067) (lf 118211393151111) (lf 138554371571884) (lf 102266795671606)) (node (lf 118208171532435) (lf 131405666967755) (lf 14020102025499227619420) (lf 118208171532435)) (node (lf 1368103) (lf 122610110882003) (lf 3506491) (lf 1368103)) (node (lf 133602945163411) (lf 1135028616763703452) (lf 3359103) (lf 133602945163411)))) (node (node (node (lf 13355835527) (lf 2039977) (lf 12987084340327049003088) (lf 138548129792016)) (node (lf 1187857) (lf 14027399305) (lf 132507124957392) (lf 1687630)) (node (lf 50029859676187) (lf 114912858316945) (lf 1056889) (lf 50029859676187)) (node (lf 15637749927) (lf 119311441764505) (lf 3424599) (lf 15637749927))) (node (node (lf 2885902347) (lf 1417373) (lf 128108608413863) (lf 102265050841116)) (node (lf 10403111059) (lf 119860593516682) (lf 2007157) (lf 131956831289446)) (node (lf 120407194820755) (lf 133605361377491) (lf 3457297) (lf 120407194820755)) (node (lf 7315234829) (lf 104576584825608357357895706) (lf 3309923) (lf 7315234829))) (node (node (lf 95118293082253) (lf 14228750536) (lf 136905372803241) (lf 126454441230366)) (node (lf 30238247673863) (lf 15906480269) (lf 16712114409) (lf 30238247673863)) (node (lf 10551960982613777399822) (lf 14832804051) (lf 3326251) (lf 10551960982613777399822)) (node (lf 130853629149326) (lf 8389369933) (lf 3252619) (lf 130853629149326))) (node (node (lf 96216999387271) (lf 1035945575462789254) (lf 7584210991) (lf 1490998)) (node (lf 118209782210711) (lf 8781650092566125297862) (lf 1056891) (lf 118209782210711)) (node (lf 100617059377319) (lf 118211661586583) (lf 3178821) (lf 100617059377319)) (node (lf 133053390676114) (lf 778331) (lf 3473791) (lf 133053390676114))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f436dc40305e1 0x11f434e46dd8622 0xa6c12f46df88f6 0xc2414983048dc3) (w 0x1afc23f86708dc7 0x11ec24186748ce3 0x19c0ea46718ce2 0x170e2fc85c283ab)) (q (w 0x18ca2a8c5f90aa1 0x178a372c6d10736 0xa6c1d546e78bca 0xe8e1d1825e8dd3) (w 0x178e2f185e50b65 0x1bb626d86eb884a 0x1442377c5510b5d 0x16ba29cc5390bee))) (q (q (w 0x17e42fb46f18bf2 0x1444379c5af0bef 0x15ca37bc4250deb 0xc6430445738bf2) (w 0x17dc2f046f98cc6 0x1bee0cf84648bef 0x1b8237ec01b060d 0x1c0618386ff859e)) (q (w 0x1c0e18f832304bd 0x97a170c2e104bd 0x14dc2ad4705856a 0x160c2ef85c88e0f) (w 0x1442236c25708da 0x14dc30145c98c02 0x155a2adc55b0a22 0x1092384c5610baa)))) (q (q (q (w 0x4b40af470b8632 0x1c0638083088e1b 0x118a387c1f90011 0x58221fc297087e) (w 0x12e2388c25101b6 0x6cc0044713899a 0x17c42f985b08e2b 0x1c66078816c8e2f)) (q (w 0x5aa38dc0f102d1 0x16e42db471d812a 0x16462dc85908e3f 0x195a298c5310ad9) (w 0x17e42d2456d8492 0x1a5a390c5af0b4b 0x15d2391c68b09ca 0x1c962a985758be6))) (q (q (w 0x1442393c27505fd 0x8740ba45fd8bfa 0xfa415983cc8e53 0xe8e1cf83a28e57) (w 0x15fc292858b055d 0xcfc1c0472d84ae 0x1cc629985608e5f 0x22399c08b0011)) (q (w 0x17e42b447358286 0x1ce60f382268e6f 0x82c39dc5350add 0x17942cf473d8ab2) (w 0xdcc39fc5550b3f 0x16762fc859c8e83 0x14c42aa47438bc2 0x15842ea85fe8e8b))))) (q (q (q (q (w 0x158a2b0c1d70a22 0x6c40ef45638a6e 0xfa61f4825e8363 0x1d1e33d838d0d05) (w 0x17c23a4c59d0b5d 0x14d42ac474b8be6 0x14d42db84228ab3 0x16de0a080088a6b)) (q (w 0x95a3a6c4e309ed 0x120c229474f8afe 0x2240b5445388fe 0x1d4e07581688ea3) (w 0x4f40044755827a 0x2240b747578282 0x1d6e24885148eb3 0x223aec4790a29))) (q (q (w 0x4fc0b4475f8572 0x163e2fc858e8ec3 0x1d8e17a85f98b5e 0x13823b2c5f30b4d) (w 0x11642254767899a 0x1d040b047698306 0x1a3c27686b48ed7 0x194c126866a8edb)) (q (w 0x94c12586568cd7 0xae41e4466b8cd6 0x1a6424086aa8edf 0x1dce20286608ee3) (w 0x94c0eb870902c1 0x126c14e84628eeb 0x11ec3634777893a 0x18062dc86008ef3)))) (q (q (q (w 0x1b423bdc55b02c1 0x127a3bec5210a3e 0x174a14dc29b0542 0x11fc33945338a66) (w 0x97419645d38d8e 0x5cc111477f84b6 0x17662f285d88f03 0x127c24d82d908ed)) (q (w 0xf3c16882ba85b3 0x1e1604a87838796 0x1cca013c277004d 0x178426e47878122) (w 0x1e2e20086ac8f13 0x223c6c4030d3d 0x1cd23c7c0fd01ee 0x7040da473581fa))) (q (q (w 0x17ac29147918466 0x5c4000855d0f27 0x195c042860c82e3 0xe6c26d455d8d0e) (w 0x175e2f985d68f2b 0x148e29285230001 0x12aa292c023060d 0xd7c1fd44ab8982)) (q (w 0x1e5e0a283ca87f7 0x97a3ccc3ff0d69 0x14dc2bc479b8642 0x15e6048816c8a6f) (w 0xfa23cec5e309b9 0xfa61e483e587ca 0x223cfc0c302d1 0x7040ef47a184ee)))))) (q (q (q (q (q (w 0x1e960f682268f47 0x16623d3c321060d 0x162a2ccc57f0bd6 0x1304353458b8bd6) (w 0x1eae04780088f53 0xf3a3d6c1a70465 0x17942e247af867e 0x123413a83088b8b)) (q (w 0x1c9e24687268f63 0x1ece01080250711 0xbfa3dac36504bd 0x9dc1c447b784da) (w 0x13840d184608f73 0x124404a830888c3 0x1ef60ce81928f77 0x15fa3dfc0770155))) (q (q (w 0x15fe12b80010f26 0x5c23c9c48f0859 0x134a0b8c1e903d6 0x1e4c25b41eb89f6) (w 0x1f0e03b816a8f83 0xfde1fb825d07f1 0xe0a1fcc0510611 0xda425a47c5867e)) (q (w 0x1f260d184e08f8f 0x1f2e1c482950705 0x1f3633480670c15 0x141c0ae873f06e1) (w 0x1f3e37784208a0f 0xb441e547d182ba 0x3740ae42d1879e 0x17cc2a947d38816)))) (q (q (q (w 0x14442fb84da8fab 0x10823ebc4c10bef 0x1d942fd47d98dea 0xf5c28883bb0fb7) (w 0x15fa1ddc3ff0a36 0x112a155c2ab055a 0x13f23eec29d0526 0x14415d47df8392)) (q (w 0x5823f0c3cb0792 0x11da3f1c2090e8a 0xa64018447785b6 0x6860d080198032) (w 0x10923f2c455093d 0x5723f3c3730e92 0x169a3f4c12d049a 0x11cc12f45a78faa))) (q (q (w 0x10923eac29b0936 0xc4c0af87eb8dde 0x4740ae47ed80d2 0x1bac26e47ef849a) (w 0x1fc6228839b0dd7 0x2bc05580130061 0x105413a83888fe7 0x1fde24881de8feb)) (q (w 0x1c861de87210841 0x16823fcc13502d5 0x1d14104473b8e76 0x1ff63f5815c8ff7) (w 0x944073874102b9 0x1ffe18784248e83 0x1682400c39b0841 0x18061b985110c02))))) (q (q (q (q (w 0x1f62401c5fb0a21 0xf5c3ec480587c6 0x17c42f985fa900f 0x161c12b45f18a22) (w 0x17ce27288068b0f 0x16822b4c6f10ad1 0x94430045a18b72 0x14dc30145fb81ce)) (q (w 0x1bc6288822b0c03 0x180c2b8c57d0ae1 0xe0a403c5110412 0x832404c3810046) (w 0x9f41c0480b8ae2 0x1bbc0af480d9012 0x7d4334480f8846 0x572334c66b04a2))) (q (q (w 0x16b42ed466b81ce 0x204612b84c90b0a 0x204e2d9859f06e1 0x116c40ac19d0891) (w 0x160e2c18256902f 0x1bee22386fb0899 0x13f240cc45509c1 0x4b41df481b899a)) (q (w 0xdcc3a4841e903b 0x16162c28256903f 0x208627284090a21 0x11b2411c4d30969) (w 0x178c26b41bd837a 0x16662cc825689af 0x1d8c2124825866e 0x16a62dc85a8904f)))) (q (q (q (w 0xf3a414c3650791 0x1804288482b8292 0x20b607382088c03 0x89a329c6690ca5) (w 0x1bcc21146018c02 0xef2334c3d71042 0xe02379c5110fb6 0x98417a47db84ea)) (q (w 0x1cae208872a9043 0x1c9a3d7c40f0f5d 0x10643dd4727882a 0x7ae1b481ea8f77) (w 0x1dba388c4050e21 0x10543dc476f8822 0x1e5628f8794905f 0x1c2a3f4c4090fd1))) (q (q (w 0x944335470b8a42 0xeee27283ba8cd7 0x1f9a3f1c2510fc5 0x10343f647e78802) (w 0x17ce1ff85f28fdb 0x1ff240fc401103d 0xffc39047fd880a 0x19a620286688e43)) (q (w 0x23f8c51f0fe1 0x14bc000452d8a5a 0x149e29380008a5f 0x2294c5290001) (w 0x160412b40018a56 0x14ae301851084af 0x151a288c5ff0a21 0x175429f45478bca))))))) (q (q (q (q (q (q (w 0x15262dc85488a7f 0x15022a6c5b90a99 0x15f42a545418afa 0x153e2be854e8a97) (w 0x149a2bec5eb0b79 0x17b412b45278bda 0x14a62ef852884af 0x22c0c5df0b05)) (q (w 0x16b42c640018b9e 0x14b62d6852c8b07 0x157a2c2c5ad0b09 0x15ec2b3455f8af6) (w 0x14be2bd852e8acf 0x19aa21fc19f087d 0x146c2f9457b8816 0x16b620585fa8b1b))) (q (q (w 0x12722dcc51b0cd1 0x31c3c845bd85b6 0x1d0c1b845cf800e 0x47c2bd45d589b6) (w 0x17961af87c68bbf 0x17ae25b83610979 0x11d22f6c4870a29 0x133c40c44758392)) (q (w 0x125e29984968be7 0xd1a2fdc0c3068d 0x12c0da45ff8192 0x180e19784b8836b) (w 0x1f4a334c0050299 0xcbc1e5466b823e 0xe223a1c3710236 0x15640ae47c784f2)))) (q (q (q (w 0x1d2c27b48198b92 0x20ce2f784f69063 0x1752418c8310aa5 0x87c0ba45d581c2) (w 0x3ec07a8008906b 0x20e60708370906f 0x172a41dc01d0011 0x5b241ec46b0b0a)) (q (w 0x8c004483f80fa 0x11d623a84fc9083 0xe2227ec32f0705 0x166419a4843803e) (w 0x105c0788382866b 0xfbc1f8825e8b33 0xe04061834a87df 0x115c22343f1870e))) (q (q (w 0x126a22bc273090e 0x12d2422c49d053a 0x14ba423c4d10676 0xbd4178803d001a) (w 0x212e06180089093 0xbd4178803d0561 0xb5616a80a68563 0x6f2178c1010f8d)) (q (w 0x114424a84990596 0x13dc38b8420837b 0x213600d80088f8f 0x213e22682970891) (w 0xe1a409c8130841 0x7f4119485184f2 0x12e408d873890a7 0x9941b748558796))))) (q (q (q (q (w 0x173e06485ce90af 0xfc2234c4690929 0x13f242cc25b04e6 0x13ac29c44fd81a6) (w 0xfac1f3825e90b7 0xfae07e885087cf 0xac6158858b0e9d 0x13e229ac5350b91)) (q (w 0x162e1f184230e2e 0x6340ffc1ff0429 0x121c3f2418d81f6 0xe1c03188208e2f) (w 0x1bfa410c16f0fcb 0x117412f46ff86ba 0xe841ce825e88bb 0xd9416b86e0873b))) (q (q (w 0x28c08781608743 0x4de09b83ca821f 0x127a370c0dd0fcd 0xccc42b485d8616) (w 0x217e120817490af 0xe22430c0db02b9 0xb5c12f486381a6 0x17e02f80a490cb)) (q (w 0x17fe25a85ff096d 0x219e2468275088d 0x1bf613b86fd070d 0x12a425682010995) (w 0x132e1c788388953 0xfc241cc3e70799 0x1d32434c25b04da 0x178c210474d8982)))) (q (q (q (w 0x21ae12b85888bc7 0x822436c25b07e9 0x39c0b0486f894e 0x16142ed84c690e3) (w 0xdc41dc815c90e7 0xd0c07c83828773 0xcec26784b490eb 0xc7618e879a899f)) (q (w 0xe0a190c3210f6d 0x1440b5479b8686 0x1fa243bc3090f6f 0x8fc394487981ce) (w 0x21f622c849a90f7 0x109243fc5d30fb1 0xd1409b4881871a 0xe1c06187da826f))) (q (q (w 0x1fd2441c275082a 0xaf2442c0c7017e 0xa8437d4887859e 0x135c2124889888e) (w 0x222e11f817489af 0x8a2446c0f502d1 0xf8c3e3488f8a6e 0x224e042816c9123)) (q (w 0x212a44ac1230779 0x1d8c20f48978042 0xe6c07886248ec7 0x207244cc6830e8e) (w 0xf64390481d89da 0xd9c1ae84b49137 0x78244fc25f113b 0x23418448a180fe)))))) (q (q (q (q (q (w 0x22961ae83469147 0x11223b5c0dd0ed5 0xd742fd48a78306 0xe9c12d83a88bf7) (w 0x69415287f2874f 0x60c0ee41a5815e 0xea611a8174854b 0x1fce08f840902bd)) (q (w 0x1322137c26f04bd 0x15942ed81f309ce 0x20418041f38402 0x225c1c3456584ee) (w 0x4fc0b748a98702 0x30400448ab81ee 0xf341af8864915b 0x840f04865879e))) (q (q (w 0x6540b981b6915f 0x12f2458c1e10fee 0x13c45848b383f6 0x221c18348b18fee) (w 0xe1a45ac7bb110f 0x5aa37fc3070dfe 0x1d8239ac16d0e6a 0xa5413e476181ee)) (q (w 0x22e61c48383116f 0x22ca45dc33f0979 0xa4c43248bd867e 0x9d40ce8194917f) (w 0x230e0e2849a9183 0x124418280530fed 0x21de0458876918b 0x111c226819f031d)))) (q (q (q (w 0x20bc1ae8386918f 0x3dc0b448c984ee 0x233613a844c9197 0x22fe18488bf0609) (w 0x231a467c14302d5 0x1d843c348d184ea 0xff43b987990f16 0x3f4004478d8f1a)) (q (w 0x1d843c6873491a7 0x1dcc1fe87990f16 0x1dce3de81fe8e6b 0x81a134c86b04d1) (w 0x1bfc3fa478b83da 0x112a37fc2750f62 0xa5c1c3478d84ea 0x14f402c42a18542))) (q (q (w 0x7c45b40598a52 0x7fa294c3890706 0x97a29ec773003a 0x1c083472b8e56) (w 0xd7c1a447738006 0x1e6624485148693 0x9c624482710f4d 0x9fa3d3c29704fd)) (q (w 0x1d430447bd852a 0x19c307486b80d6 0xbd2435c86b0cb2 0xc4430748b784ca) (w 0x235e03a877a91ab 0x190246cc0e706e1 0x236e3438659023a 0x1f8a46ec3e30841))))) (q (q (q (q (w 0x15b432a47e381ce 0x237e09f87528adb 0x20ea470c2190cfd 0x238e0ef81dd0092) (w 0x19da472c21d0751 0x1eaa473c251049a 0x92434748e98112 0x19fa470c8e511c2)) (q (w 0x10642bc48eb849e 0x23ae47586728af3 0x134a2b6c8e70ad9 0x772473c4b70bd6) (w 0x178c26d48ed8916 0x23be04a81928bc7 0x23ba478c16d0af2 0x6740ee48ef803a))) (q (q (w 0x23d61af834691e7 0x1a8247bc0c50429 0x194247cc3130632 0x14a247dc3d707b2) (w 0xcfc0a648fd85e2 0x3fc20b816c91ff 0x1c2c46a84249203 0x26a46ac50f0a06)) (q (w 0x23ba481c5290312 0x127c34848ef8fea 0x163c17a830b0622 0x15741ec84210b5e) (w 0x1434281863f0d16 0x19d22aec0630a1e 0xbd41858311093e 0xf6421085af0b1e)))) (q (q (q (w 0x92c337863b0cda 0x143c28685030aba 0x10fc04f838b00c6 0x4fc09881590436) (w 0x62448182610706 0x6744778529088a 0xe2406282151202 0x3fc20b8009018e)) (q (w 0x1ae41cd862c887f 0x14a61258672888b 0x105c21f804902d9 0xa84231443f81fe) (w 0x140c18988268543 0x5a22aec50f0a1a 0x145231dc41701fe 0x10fc31d466d891e))) (q (q (w 0x1a4418c87f0887f 0x189c34a868d0c1a 0xcfc445814c8c77 0x15e40b6816911fa) (w 0x14001841703fe 0x19be07f843f042e 0x105c337801d02d9 0x19fa21fc43f01fe)) (q (w 0x10fc34782498492 0x19d624788b88cdf 0x1d5a413c1311195 0x105c0b6816b01fa) (w 0x4f446548ef8cde 0x23a447748cb882e 0x5ba477c66f1196 0x23f620b80fd011e)))))))) (q (q (q (q (q (q (q (w 0x241a087851155 0x6cc20b814511fa 0x163c15582f28f0b 0x1eae3d5816c9157) (w 0x240603b807d0011 0x5d2481c24f0ce5 0xf8c35d4905842e 0x1a8a483c8fb0c8a)) (q (w 0x140c2f147a98f52 0xe6c31849098a1e 0x8b410a88ea9217 0x3f40b68169003a) (w 0x243633788ef082e 0x5040b480ff11d5 0x243420b88cb0012 0x204a337c66f11de))) (q (q (w 0x76a477c50f0a06 0x2384318490d845e 0x19fc1288660921f 0x244e47488ea9223) (w 0x1e8c0ba819d03c1 0x245609e816b0a26 0x41a48bc2650ab9 0x59c2898417115e)) (q (w 0x434475891302d6 0x144c4714913921e 0x12fc301422f845e 0x5b4010890c9233) (w 0x23ac1178009011e 0x2454117c9130282 0x1e7c3c1490d91d6 0x22aa3cfc0070826)))) (q (q (q (w 0xcc42d7826304ce 0xc4c47784210aba 0x1ab434f80e1071e 0x143c28685030cfe) (w 0x243c35a86170162 0x1e7c04180631196 0x2434117813d012a 0x2543cf890711d6)) (q (w 0x243411b813d0472 0x4f648888eb045e 0x240ba81811141 0x220c0c1af0366) (w 0x6040ef807f00f2 0x1fe00d88ae80f3 0x11fc24c41818a26 0xa3c005802a845f))) (q (q (w 0x144c0e281dc8057 0x99e188842284c7 0xa3e0f0804b036d 0xcc60ce817311e6) (w 0x126622a84870935 0x118a2aec4ed1129 0x1e7e24e84a1090e 0x1442194c32904bd)) (q (w 0xe442ea489589ce 0x228624685148bab 0x22ae32b84e70ccd 0xc0618085130605) (w 0x1b62181c489093d 0x1192457c51b0a3e 0xe3c31a48ef853a 0x10fc35848f3871a))))) (q (q (q (q (w 0xe6c315490d8cca 0x10fc1cd8622921f 0x86c479890d121e 0x10fe124824d044a) (w 0x23de07a88f71119 0x244e479890f0d61 0x1a6248ac4f70d99 0x198248dc629071e)) (q (w 0xe3c318491d849a 0x7240ba491f8d5a 0x12c0ee4921893a 0x10fe470843e9247) (w 0x782462c08d1189 0x117c16c49239246 0x2496129867288bf 0x249e216818302e9))) (q (q (w 0x1cba2fdc3790bf5 0x10543d8472f881e 0x243e1c6890e8f63 0x1f6a015c19b0055) (w 0x102440e419b882a 0x1da624387688fb7 0xc823fcc4130ff1 0x105c3b04321882a)) (q (w 0x159620a85648ec3 0x23220f9c4a503e5 0x145c3a644a5882a 0x207620588d88e9b) (w 0x20fa152c48f0549 0x104c46f48c981de 0x233624688cc91b3 0x215a204c4090e19)))) (q (q (q (w 0x105437e4407880e 0x1c3620a88688dfb 0x21da42bc40b10e1 0x144c33a48698832) (w 0x99e29082668ceb 0x632283c5090a0d 0xe3c370418d800a 0x1bfe20a86fe8dc3)) (q (w 0x23c2438c48d11a1 0x145c3eb48778832 0x162e273858a8faf 0x22d2448c51b1121) (w 0x104445f48b58832 0x1dae205876a917f 0x22c226bc51f09ad 0x105c41048b18922))) (q (q (w 0x6f623d81bc9043 0x41608280050211 0x132a084c4890641 0x93420443218802) (w 0x132e12888568813 0x99a33ac4910ce9 0x105446242678806 0x1bfe24686fe90af)) (q (w 0x162a3ebc4e30fad 0x25445a458b8a36 0x6f628e81bc916b 0x994189806b05e9) (w 0x8e426948c58802 0x210e00d884291a3 0x76a46fc3d10795 0xc33448f18f66)))))) (q (q (q (q (q (w 0x1a9c189861e8cd3 0x181c18986409253 0x248c0e281b69257 0x1704215492d83ba) (w 0x170c42484070876 0x207c2d7858f0b3a 0x143c2868503083e 0x207e11f8904880f)) (q (w 0x21140c4821b08c5 0x7040e481dd0936 0x1b12422c1750492 0x2112424c6a704ca) (w 0x14a62948249042e 0x92c294848b0ce5 0x6240bf87768a53 0xa3c0ee48458916))) (q (q (w 0x24c610d8248925f 0x2452499c1311119 0x13c4714915920e 0x1124427846491c7) (w 0x240478660909f 0x85c427842f03ee 0x24c4294824d042a 0x123c0f089230492)) (q (w 0x2407a8660926b 0x78449189350036 0x3d6124824d091e 0x179c38f843f11a9) (w 0x10fc281845109ba 0x16bc38545e78d7a 0xc5413282f50b1e 0x1a9436186b10c3a)))) (q (q (q (w 0x10fc287850d0bce 0xc5633780631262 0x1a8435789170d7d 0x25433783150c32) (w 0x14a421f891d0106 0x3d60f0806301ea 0x1a9435889170c39 0x5ac02781da862b)) (q (w 0x20dc12445e78112 0x92447b85e70f56 0x93433080f50a26 0x1b1422886d881eb) (w 0x1b16099816a8bcf 0x59a3d5c8e902d9 0x2404481df009e 0x1baa3d5c7ab0a26))) (q (q (w 0x1bae287850308a2 0x92407a81890d79 0x18c0418314906f 0x20dc37581750f46) (w 0x21dc3378931087e 0x3d40c4817f0426 0xc5648e85130492 0x90411f8907080d)) (q (w 0x1abc35b817504ca 0x104c18a86a10d7e 0x2c443b8177087e 0x2474109866f0f56) (w 0x9240bf81870312 0x1aba18ac52901ea 0x143c28686a1116e 0x243445b86a4880f))))) (q (q (q (q (w 0x143c28684070dd6 0x21dc21f824d044a 0x24c40bf81890cde 0xc540b680630a52) (w 0x3d448e82490426 0x101e1208904849b 0x163c2d7841f120e 0x10fc2878503049a)) (q (w 0x1eac0b48131027e 0x9241098315030e 0x62435e80f5123a 0x2aa0c3c24901ea) (w 0x1864126c083038e 0xc2c35081750626 0x183c1268174862b 0xc2c18a83110632))) (q (q (w 0x84c0c4817f10ee 0x24740c3824901ea 0x130444840f58a52 0x84e2098514830f) (w 0x77a124c6e709b9 0x3d4339424d809a 0x23400440f58496 0x114436a40938126)) (q (w 0x1144365424b8d82 0x8d448243158d7a 0x143e05f8102887f 0xea2030c2df00c1) (w 0x5fe48888ed02fe 0x24440bf81af1209 0xb7e07a868e82ff 0x2494330417f82fe)))) (q (q (q (w 0x94c330417f82fe 0xe6c1f189088a53 0x19be22884d88b1f 0x12d2360c411079d) (w 0xcfc40446d5867e 0x1eae06c852e8dd7 0x156020805502a5 0x1ed241bc3110cc5)) (q (w 0x1ed61c18389052a 0x237a14ac2950755 0x17c43a64877865e 0x13da2f8c51709c6) (w 0x17bc3a6c3bd1232 0x13942e485390b52 0x22de20785149123 0x20ce27285391065))) (q (q (w 0x82246ac4150a29 0x14c3d748df83da 0x105434d404f809e 0x120c35e48e9881e) (w 0x242608e864491db 0x2422486c15f0812 0x13ac3474909825a 0x39c06d862a922f)) (q (w 0x247612088349233 0x1922492c51f0a69 0x1bda498c6b507b2 0xe6c36549358a3e) (w 0x1e2e07a878a926f 0x24e6091812d0c71 0x1a2249dc11f0c7d 0x24f6313865701ba))))))) (q (q (q (q (q (q (w 0x246431280dd0cf5 0xe6c28f841e8c4b 0x1e2e0be878a8cf7 0x1b0e341817d0d85) (w 0xf2a48cc3250605 0x103c19f82d10f6a 0x3d428c889485a3 0x180607a86008f6b)) (q (w 0x177244ac01b02d1 0x8040f884c70ace 0x131e13286bc83e3 0x16ca2b3c4850d3d) (w 0x624131493f8a8e 0x4b4033815e9283 0x11a618b84689287 0x1d4a3ffc3970ffd))) (q (q (w 0x20c0b541318262 0xb2e165846c8ea7 0x77a236c3d70845 0xf8c3214945811a) (w 0x252603a815e928f 0x225a3e1c1330f85 0xae4182494b8572 0x4a4291494d80f6)) (q (w 0x254608e8642929f 0x14d2447c88f0a55 0x190c1f189538626 0x1d2c3b2874c92ab) (w 0xa3e14782a48e9b 0x11b628c831908d9 0x1cd418c83e30a69 0x39429149578a32)))) (q (q (q (w 0x34143857e92b3 0xb2401a835b0166 0x574210842309ee 0x17bc0a9815102be) (w 0x15cc2a685590e3e 0x4741f182270aee 0x146c20284e701ea 0x2ce1ec855c806b)) (q (w 0x54607a84eb0f49 0x3d427683d90a69 0xa6c16d825e8593 0x56c10642db893a) (w 0x4944a7435b83b2 0x15ce07189588a9b 0x6ac0bd817902e1 0x3240fd41718352))) (q (q (w 0x5ee312865a82f3 0x1d320d4c36505b5 0x1ce427383d7025a 0xb6e27380f5025a) (w 0x127424f847308b9 0xc9e193832888bb 0x1d4204432988ba 0xf5c3e7894288bb)) (q (w 0x16239cc51b01ea 0x3641668039037e 0x54c11484f901aa 0x153c29b874b0fde) (w 0x3d42dd85b10e0e 0x194202cc11d09ce 0x1af20dfc64d0982 0x139435a42cd8ef2))))) (q (q (q (q (w 0x1d36130844a8c9b 0x108c1c683130d49 0x116448c47a58842 0x25662088678929f) (w 0x7660b0870903b1 0x182c33e831312b1 0x21ac20886128e13 0x984180495980ce)) (q (w 0x39c3fd857a92b7 0xec61d885068ff7 0x1b22283c3190da5 0x104c322495d89c6) (w 0x257e47d83e30c72 0x235a4b0c7cf0995 0x39c33f48d7890a 0x25641c6896092c7))) (q (q (w 0x19c30349598d72 0x25962ef84cb12c3 0x19f421086ef0fe5 0x259e3a3863d0f9a) (w 0x183c2d783e30f49 0x235c2a886410d4e 0x2492307c0e70996 0x1c2433c83e3090a)) (q (w 0x183c31e86830d0a 0xe3430e460f90d6 0x2202341c7a50842 0x2202342c64f1256) (w 0x1a141f186d91252 0x23e430b46838d06 0x1c261c686ca8d0b 0x25942a885af0842)))) (q (q (q (w 0xdac483896712b2 0x183a3d2c673115e 0x19cc3d283ad0822 0x1934366460f915e) (w 0x1e9608f87d08c9b 0x108418c838d0da1 0xf5c41947d18846 0x189407086229067)) (q (w 0x1d40b0488186d6 0x17fa495c0dd11f3 0xf643e74959899a 0xdb41de45df8bbe) (w 0x13a4364436d8b52 0x120c0be856089d3 0x1b42b9874e8ac3 0xefc3f9834f0582))) (q (q (w 0x1d941438707077a 0x200c29a852b0fb2 0x1b608f83d91032 0x1f642e4836d1031) (w 0x1e961ec87a486db 0x20642d083b306e1 0x1a7a1d9c5c90fb2 0x11fc35049658622)) (q (w 0x125c2ab4967890a 0x2176227885c892f 0x25a630f83d70c25 0x1b213ec27d0709) (w 0xf742c3406d89ca 0x13b41b6496b87c2 0x13b440c496d825a 0x1b431f496f825a)))))) (q (q (q (q (q (w 0x1b633b868b0d2e 0x18024b8c4190cc1 0x139c35d497383ce 0xec61db83b092eb) (w 0x16bc383859d0771 0xec421043b78b76 0xb041df43b1876e 0xf5440185350eca)) (q (w 0xede27486b48583 0xee636984e70d21 0xc6a274c4ed12e9 0xa041ea85810b2e) (w 0xdc41b9842106a2 0x15542a8859f0b5e 0x4b41c687e90ffa 0x165e02d80a68b03))) (q (q (w 0x1ff628981a31029 0x197240ac1ed0c01 0x1a6a4bac4110832 0x25de4ba86590826) (w 0x25e60f683330959 0x1b344bdc3d70d69 0x12d40bc84b692fb 0x25fe0f3820c82f3)) (q (w 0x1af24c0c9170d91 0x1b24347867f0f16 0x159c4c085fd0a62 0x261628f86ca9307) (w 0x19cc11082391306 0x198407388d6930f 0x1ad420784130d5a 0x19cc47289829313)))) (q (q (q (w 0x262e28d86cc9307 0x19224c1c9871306 0xccc05989878486 0x263634784170d5a) (w 0x26344c7c45d0cc1 0x1c1c40187650d1e 0x237a4c6c9810a56 0x104c356866101ce)) (q (w 0x26344c8c6b5081e 0x19fc34f85fd0a62 0x19cc4c085670d1e 0x264e08e815e931b) (w 0x16fc40380e90a59 0xef421482ad025e 0x176419989790776 0x7b440187650bfa))) (q (q (w 0x1ab420b898e825f 0x1a7c366897d025e 0x1c1c1d6868f0cfe 0x10c433985670a56) (w 0x4be4c689811306 0x14c434789910cfd 0x260433985670bfa 0xab611c812f825e)) (q (w 0xcce0ba821f0d95 0xf5c36682350be2 0x1b3427189890d9a 0x10c62b3867f0d3e) (w 0x14b630889550d65 0x19cc09782ad0861 0x2474365412f8d92 0x147c28d82ad8d9a))))) (q (q (q (q (w 0x217a097c12f0863 0xe342fb45f1843a 0x19844a186168c23 0x1d44c949558d1e) (w 0x1a3c34f86610c92 0x197403a890c92f3 0x18324c1c68b0d36 0x1b2a462c68d118a)) (q (w 0x19be35e86c70cde 0x25e220fc709083d 0x159c29589898e0e 0x263e11086ca931b) (w 0x1fac4bc4991871a 0x147c15649938d0a 0x1b1c0f28616932b 0x25e63778978932f))) (q (q (w 0x16bc20f49998846 0x1ab43b689070a72 0x263220fc4170826 0x241c4cc498d8eda) (w 0x17a24ccc567083e 0x1b2c1c684dd1312 0x107c4cc840f0d5a 0x127424d830b089e)) (q (w 0x8740ba823f0392 0x19cc2b385130442 0x139c34749998be2 0x1fce3f989829337) (w 0x262e2f8898b1331 0x26661b889890b45 0x2676290851b0da5 0x63c13d844b0859)))) (q (q (q (w 0x113c03e802d02f2 0x137405580af097e 0x144c12381c70c22 0x104c3b685390bc2) (w 0x8741c686730ace 0x107c365830b0d0a 0x4bc339856710f6 0x262c4ce82210d5a)) (q (w 0x23bc3a6441f8be2 0x2742d080ab06e6 0x14003856f031e 0x12e40f381fb0412) (w 0x19fc0738999065e 0x10b43658661071a 0x1846339851302f2 0x112c003842d1165))) (q (q (w 0x4c0c7827b013a 0x119419580ab015e 0x134c1b0825b04ba 0x4e35685130c22) (w 0x19cc365838d1325 0x91c0e38012813b 0x8744ce86ad013a 0x884097841f10f6)) (q (w 0x2632009c5f11316 0x4c20b840f10f6 0x17c44c5899d0ce6 0x1d432b401391ca) (w 0x864009409d8d0e 0x13ac40a401391c2 0x4be2748722815f 0x1b5a13dc7f30c7d))))))))) (q (q (q (q (q (q (q (q (w 0x1a4a195c4eb09ce 0xcae195869709c6 0x248220fc9510d11 0x25c2232c513064a) (w 0x1ad2274c4190c1e 0x222c27444eb92aa 0x217c23286ad0442 0x10443b6841511d6)) (q (w 0x25b435a44658026 0x222c483897100da 0x1054356885f133a 0x19cc23285d30822) (w 0x8741d4801311d6 0x25b449d836c8027 0x4e10c801280db 0x18b4313845d0c45))) (q (q (w 0x144c40b436d8c52 0xecc1c783b088cb 0x1bda1d8c38f01ba 0xc443f543b38632) (w 0x107c4a444e99256 0x18a41cd86a4883f 0x1ae409686948c1f 0x11741cd86948c23)) (q (w 0xdb6222860f06da 0xc4c30e839b0c09 0x181621084230c1e 0x43e3838541021d) (w 0x150634484150d0d 0x15442d7897d0841 0x19c30646d7875a 0x18dc1cd86d88e47)))) (q (q (q (w 0x195c04e827a8e9b 0x9ee4bc8420813b 0x1acc321894300b1 0x10544b885410c56) (w 0x241c0e6801305c6 0x9ec2dd8707075a 0x9ee1d689070842 0x150627c89890be9)) (q (w 0x119c185849d0dc9 0x25e42a0842304ce 0x244c20a860f0a26 0x4c3a681cd0026) (w 0xeb4483812f039a 0x10240e882288a83 0x19ac31f41d19272 0x1a620e8c1d10c4e))) (q (q (w 0x24ac33345f591d2 0x103c222462b8c6e 0x107c32d47eb9226 0x107e2fa8983081e) (w 0x241c20789470d65 0x104420a86a88beb 0x10842dd8707083e 0x24ac313441f8bea)) (q (w 0x18ac29c84e70cae 0x16ec38385af090a 0x18a446d87d28fe7 0x205606e87ee8fa7) (w 0x1044316868b0c8a 0x1c1c3f989770fa6 0x4c3f5841f0b76 0x24ac3104817839a))))) (q (q (q (q (w 0x4c31583e312be 0xf8c327462b839a 0xf8c273863e91c3 0x18ac2ac85c90d9a) (w 0xf8c353462b890a 0x18ae31588e98c82 0x23ae27380dd11ad 0x120e241826b06e5)) (q (w 0x1082470c8e10db1 0x108248dc91b11d2 0x205c3f5841f0c56 0x9ea20fc1cd0026) (w 0xeb42a0841b06d6 0x205c210441f883e 0x15060ba823f120e 0x74220fc88b083d))) (q (q (w 0x1b42dd86d70a6e 0x222c47d827b0842 0x25c409789130a82 0x4c20f8411082a) (w 0x1b610d83a9039a 0x108c30783110dc9 0x85c03641d18842 0x244c2b387d880db)) (q (w 0x207c48381cd0026 0x104c09784170832 0x5d411a821b00da 0x85c1d482df042e) (w 0xf5c3e787e880db 0x1b6203806c84f7 0x14a431c88eb0c7d 0xdac445891a883f)))) (q (q (q (w 0x222c20f4541821a 0x215220fc3e30a82 0x13041b886a3065e 0x136c06e84e7097e) (w 0x1fcc35286590d0e 0x14dc2ce86e70436 0x107c2dd85af0b66 0x107e1e8810d0a52)) (q (w 0x17f440c859f0e85 0xc9430b454181ba 0x174c4cd85408c57 0x107c1e88799039a) (w 0x17a20fc6610a52 0x21ac08981750052 0x24ac0b087d300c6 0xa6086852901ba))) (q (q (w 0x14a401487f30cb1 0x16ec2a58707021a 0xc1a014c41f0842 0x21fa02fc4890c56) (w 0xdcc130805f1336 0x10842d7859d039a 0x3740b0806300ce 0x10842dd87070a52)) (q (w 0xa63308029083e 0x1dac36985ed1091 0x17e353807509d2 0x1a6a014c0290d99) (w 0x25ea13dc68704f6 0x1f7c0ba441f8052 0x235c13d44e9899a 0x1b4014805f025e)))))) (q (q (q (q (q (w 0x17e06e838f0a52 0x14a446b88db1031 0x1f6420f86ba84f7 0x1ce42c043b18762) (w 0x1b3435a86cb0d1e 0x14a41d8441f88fe 0x1b41c78029025e 0xa402f82e3083e)) (q (w 0x3741c7852900da 0x922014c85f0436 0xa202fc5fd08a2 0x257436640298752) (w 0xec64cd86cc8493 0x2032014c2170051 0xeaa20fc25b06ce 0xe0c1398441113a))) (q (q (w 0x134a2a0c2110712 0xda43f0441f883e 0x1b522c0c4d304ba 0x10b4356833f083e) (w 0x18ae10d806d0bda 0x139c36bc3110ded 0x1a2434c86af1226 0x20a41d547438d66)) (q (w 0xe0c004827300a2 0x84417882d10712 0x12d425c842d03ee 0x259c3a1833f0b02) (w 0x14a4036821b0c56 0xf222c0c029021a 0x22742f2872f05f6 0x86c41142fb867e)))) (q (q (q (w 0x1454450842d05f6 0x1b42c086ad067e 0x200436542fb8052 0x160648385510b5e) (w 0x2744c1812d0e41 0x14a4483858106da 0xcbc445812f021a 0xe0204ec2fb0436)) (q (w 0x12e422084d306ce 0x1454086854111ce 0x1b401486ad0436 0x2274406436d813a) (w 0xdb4216882304b6 0xa4356821b013a 0x10b4473409d80da 0xd9e1b384ba86db))) (q (q (w 0x141a04ec2170139 0x1094210896912f6 0x141e03386168977 0x150634b812d0d75) (w 0x18722c0c2d30939 0xe6c22286e508da 0xe1a315c10d0e9a 0x1b445047219112)) (q (w 0xb5c1f9472f813a 0x844397836c8e87 0x8fc32142118436 0xf5c39c842100b2) (w 0x1acc34481751226 0x1e6202cc10d0d52 0x12ea321c09d00da 0x14a427544bb8c56))))) (q (q (q (q (w 0xbec25d85bb0e0e 0x68415183868977 0x227c1c341a18062 0xbe617c8323063e) (w 0x68403d805d0151 0xa8c1d541a18012 0x12940408387004e 0x5d417c81a104ee)) (q (w 0xdb40fb820f0a2a 0x190c450842d0976 0x434036821100b2 0x86c04e82fb0052) (w 0x184c096860c804f 0x1660b0815d00ce 0x9e21f8217004d 0x5d411f89070fb1))) (q (q (w 0x174c4c0827a813b 0x1f5c30f41a1839a 0x584033861b0c3a 0x5d411f827a8423) (w 0x1e644c080d30ace 0x84213dc02700da 0x34c29489370ab6 0x8460e685d31302)) (q (w 0x2a20d0c88b0341 0x1bdc18583010032 0x2415c807b00ba 0x26042948175013a) (w 0x68449b81cd0ba6 0x84435680f90202 0x9c014810d04f6 0x186a00cc21b01a6)))) (q (q (q (w 0x22e204ec6a30626 0x1406485ed0f32 0x17b207cc1ff042a 0x1fb4352410180da) (w 0xf343eb811b0c3a 0x10941e88929013a 0x72c05486f50c0a 0x122412c84a10576)) (q (w 0xd2c3ea83ab0dd2 0x1ecc1c3838b06ba 0x1400b8025003a 0x64c15081750006) (w 0x1ab407c810111da 0x14a403681cd1302 0xa401380190436 0x1f5c367409d821a))) (q (q (w 0xc4447440f98da6 0x23820d0c421084a 0x68621081a101f2 0x7fe35187d70d4d) (w 0x7440d0839b11c1 0x14a40ba823f0dea 0x9c4c0810d0436 0x6860e6809d0ba6)) (q (w 0x1234108c2750e41 0x1ab4217806d0342 0x9c00c821b013a 0xf8c2f340198052) (w 0x1b9c2fb84dd037e 0x108447080f90bfa 0x5d411f86f5126e 0x2744c085d30032))))))) (q (q (q (q (q (q (w 0x9c29481cd0436 0x21644a587268033 0x222437d88ef0336 0x9e427827510ce) (w 0x62014c2d30799 0x1a9200cc3a9042e 0x3e4368409d83fe 0x68604e831101f3)) (q (w 0x15fa00cc2170031 0x9d41c340418082 0x7fe29c8788837f 0xe2200cc4070031) (w 0x1f6210ac383052a 0x64330427b87a2 0x5cc22c82d88033 0x18fc08f868a852b))) (q (q (w 0x1b2c0c386488543 0x61e19586cd0d92 0x114418c81e5045d 0xb4e10c86308547) (w 0xbe63f787e90c89 0x16bc341852d0d31 0x6416942fb8a72 0xec448987d88033)) (q (w 0x1ccc18442d3920e 0x61e4898186863f 0x114630383190c95 0x129634488c50d0d) (w 0x12ee37b880508a1 0x12ec30f83b30da5 0xec40e686710767 0x174c16944bb9226)))) (q (q (q (w 0x233a169c2df039a 0x3ec41f44eb80ee 0x14b63e1800881f7 0x5b2302c93301f6) (w 0xeca303c90101fe 0xec42e9868f01ea 0x864489881f039a 0x110c1b343b38436)) (q (w 0x107a10ac389042a 0x10b436a833f0f32 0x12942fc868286cf 0xbee17d80f50d12) (w 0x221d9c1010765 0x107e024809b110a 0x107c00288ff05e1 0x3fc0b4816d0092))) (q (q (w 0x6403681cd0766 0x1e6417d42f1903e 0x23da17dc8ed0762 0x5320c9c0050326) (w 0xd9c0b4816d0092 0x207c10d82fb01fe 0x6410b82f10326 0x210a17dc1cd00da)) (q (w 0x5340048367867e 0x3fc0b4816d0092 0xbec31d80f50976 0x73440f82f10326) (w 0x86c10c801900da 0x4fc44642f1842e 0xbee07d84eb0012 0x294055829f0061))))) (q (q (q (q (w 0x181417d82d28063 0x404036801905e2 0x23da052c21b0432 0x7dc1a18875042a) (w 0x1b405280ff0c0e 0x64178821b0432 0x5ac0218030814b 0x2940c9800900ee)) (q (w 0x1b40e682f101f6 0x29610b82190032 0x1a5431f84c10b1d 0x3d431386970d26) (w 0x86c052818683ef 0x107c0b641878432 0x61a10ac0ff02d2 0x63410a8187903e))) (q (q (w 0x7340368019014a 0x64c29e816c831b 0x6340c3821581fe 0x85c00c806d039a) (w 0x64c004418d814a 0x91c0e3803100ee 0x8640e681010c0a 0x640c680fb042e)) (q (w 0x6843b140fb80da 0x259c130838b013a 0x31c44283890706 0x1d840318907042a) (w 0x3fc303816902da 0x3ec44581f7030e 0x86c10b80a5031a 0x6403681cd0432)))) (q (q (q (w 0x1b6045816e8033 0x4a030c1cb00c1 0x14a4329401387fa 0x29620786ea813b) (w 0x89a07dc2031101 0x3d4114410181ea 0x63607a822a830f 0x257a059c3ff0165)) (q (w 0x10143f7419389de 0x72e20984ea8343 0x22d20fbc0f510b5 0x94443042158922) (w 0x8a628c8468844f 0x11b2115c4030ffd 0x1474151424787fe 0xa8e27384f8853f))) (q (q (w 0x1f8a169c0f51219 0x9443fd42f18816 0xece205874085f7 0x15821fec3ff0bbd) (w 0x3d43784403849e 0x102e28f86ec880b 0x1e9220fc51b1065 0x103446b446987fe)) (q (w 0x11b607a888e881b 0x842200c4010fa1 0x247422f4211882a 0x120e242848288bf) (w 0x9a1adc25306b5 0xffc16d4027882a 0x129620b871885b7 0x8aa25dc0f511bd)))))) (q (q (q (q (q (w 0x944416422b8a3e 0xffe1ff841e89d7 0x120a206c2530819 0x146c16d441f8a16) (w 0x6621f801885b7 0x62241c1231135 0x8644894019880e 0x14f629b81008a17)) (q (w 0x15860ff87d70bcd 0x1a822c7c38d0d11 0x177e36f86bf0902 0x92e0ff85610495) (w 0x18cc33188150c95 0x179e24585148ac3 0x3e2302c0190ce6 0x11ec02f40f98496))) (q (q (w 0x191c40a865e8497 0x11ee355868d0c5e 0x158635785610d21 0x9a2303c0190ce5) (w 0x92a008c4370022 0x1a3c31880f50736 0x1af410c843f0762 0x9a134c6cb0d8e)) (q (w 0x219c4668211033e 0x4740804027891a 0x9a433686068203 0x9a608f86488423) (w 0x1aba108c6050421 0x1a52302c6d1071a 0x101c108458f8b1e 0xdb6107836c8423)))) (q (q (q (w 0x5b2303c30b12b5 0x4e441c460d8106 0x186e136872a8c27 0xf3419783d11025) (w 0x1244184461f879e 0x18ce19d84b88c57 0xbfa31dc4890611 0x120434f4643863a)) (q (w 0x31c25e46478d7a 0xc944a64653818a 0x50c03646718912 0x1346268863280db) (w 0x5d2319c04d060d 0xadc1e441b18362 0x1a4644180088d07 0x5ea341c6830fc1))) (q (q (w 0x3f441f40fb81f6 0x1a4e07b879a82f7 0x1fda2bcc0ef0af1 0xaf418446998366) (w 0xa4e14983808d43 0x1b1a068c0d10231 0x6c1c3411988fa 0x1464368401f803e)) (q (w 0x4b41de45178a2e 0x14662d383bd8e6a 0x183c3ec46a38fd2 0x254c30b460f8e6a) (w 0x159c07a860f0e6a 0x1aae0d181748c1f 0x1abe36586851249 0x1c42367c23f1069))))) (q (q (q (q (w 0x25cc44846df80d2 0xfca374c73501ea 0x26a375c25904b6 0x5a40b68133003e) (w 0x183a04dc41701e2 0x894339812f115e 0x179c11f809b106a 0x1c6c0d2409b882e)) (q (w 0xb7404d84a102aa 0x10b42f283f305ae 0xf4411f85ed08ee 0x1f6a04dc41707ee) (w 0x1c1c3b2840905ce 0x3d429588030b72 0xb5c2de41338e6a 0x1c5c2f9874282ab))) (q (q (w 0x26e04d866088ef 0xa1c1c983350779 0x1634160876501c6 0x3d4401896f0b72) (w 0x19e22dcc735025a 0xdac35285b9103e 0x89409783f70946 0x4bc1e8813307a2)) (q (w 0x146422e4133844a 0x122c4068673065e 0xf4434f81550a26 0xfcc3758225025e) (w 0x4cc23b842d0bca 0x222a04dc51b0136 0x11e41fb8647052a 0x14060827c8267)))) (q (q (q (w 0x4cc04d86b484fb 0x46434f409b8d9a 0x4ce09186e88233 0x1f921dec3bd0cc1) (w 0x19ec31884a501e2 0x105c36386cb0622 0x145c2e4871f0b22 0x19821f9c73501ea)) (q (w 0x14dc34f83f305b6 0x4bc07a852b1006 0x1cd408c8517044a 0x26e35a809b07a2) (w 0xfaa1f9c34303f5 0x1b3c1fb43eb882e 0xb6a04dc09b08bb 0x26c36642db8aea))) (q (q (w 0x9ee07a827a8137 0x1bac1fb887b0755 0x26e22e809b06ca 0x1a4c1c180ff1165) (w 0x8943b683bc81ff 0xcd405c87ee8757 0xcd639a86410cb2 0xcd417382d30cc1)) (q (w 0x10841608287069e 0x1c7c1d583bf0846 0x200c2e487650ab2 0x24e4112876d01ea) (w 0x1cf40ae42e78e6a 0x96443643358e6a 0xef641b86588757 0x1a8a22ec53d0b75)))))))) (q (q (q (q (q (q (q (w 0x147c2ad447789da 0x89407a86b91306 0x128c17345178e6a 0x8943b6875d0a2e) (w 0x7ec4ca82108a33 0x12d41a184b709de 0x26c11285ed085a 0x110407f453d8e6a)) (q (w 0x3d435740ff8702 0xb7400487bf0e6a 0x3fc1af83f505ae 0x1d743b683d107d6) (w 0x3fe28a8693044a 0x3fc21681fb096d 0x1df410882250d26 0xdac28c40ff8e6a))) (q (q (w 0xfcc3e0438187a2 0x19cc3368515101a 0x1df410880ff0702 0xeac39a853d044a) (w 0x3fc121809a81ff 0x68432440ff83d6 0x110c496849a8703 0x7ec0608385087a)) (q (w 0x5541fa85e509a2 0xb9c28b43858a26 0xe143398567132a 0x13bc25183d106d6) (w 0xe16112876d082e 0x10b4459827d0979 0xe161d58225070a 0xe141af815507e9)))) (q (q (q (w 0xe1607f809b0a26 0x1ae435b83111249 0x46417387350d36 0x1df411280f50eda) (w 0x128c1e8836b070a 0x26c12180ff082e 0x3fc203809a81ff 0x13343e4885e81ff)) (q (w 0x9ea07fc09b01fe 0x3fc3ae84ed0716 0x6a213dc9850e6a 0xfd416b827b0a26) (w 0x1f620d4c0ff06ca 0x1cd408c84ed01ea 0xf440d482e78efa 0xa6a0d4c0ff0716))) (q (q (w 0x26c1f7827b0a26 0xf4417380ff0352 0x247435a80ff0716 0x5f4305409b8136) (w 0x121c14a40ff8c2a 0x26e04d868e8353 0x1a3a13dc3f7046e 0x62c2264295846e)) (q (w 0x189a0c5c48f04f2 0x5f4340429b8e22 0x1fc431842e78d7e 0x26a1b2c7350d7a) (w 0x1bca04dc27b0472 0x1cd4211427b8e6a 0xeae3d486a4870b 0x1cd417682e5101d))))) (q (q (q (q (w 0x57c175842285cb 0x16ac2d287070b5e 0xb9639a82e5077e 0x572176c7350bc5) (w 0x1cd40b0415d8e6a 0xdbe39a836e82c3 0x10821f7c7350849 0x1cd40af43f38e6a)) (q (w 0x58e39a816282bf 0xefa1fac7350e15 0x1cd41b943bf8e6a 0xdd639a837486e7) (w 0xf021b8c73506e1 0x1cd417943c18e6a 0xbd639a82f485e7 0x1dd21fbc7350ef5))) (q (q (w 0x1cd43ec44218e6a 0x109639a88068847 0x17da221c7350a71 0x1cd429545178e6a) (w 0x14ae39a85fc8a33 0x172229cc7351005 0x1cd4288453d8e6a 0x156e39a85d48a23)) (q (w 0x2062202c7350809 0x1cd441045ab8e6a 0x162e39a858a8b73 0x7da158c7350561) (w 0x1cd437b41f78e6a 0x157639a855c8b7b 0x102a26bc73509ad 0x1cd429a440b8e6a)))) (q (q (q (w 0x89e39a82268a6b 0x1802169c73505a5 0x1cd449a45c98e6a 0x178e39a89248bab) (w 0xb222f9c7350f69 0x1cd420142c98e6a 0xb0639a82c08807 0x742236c73508d9)) (q (w 0x1cd408741d18e6a 0x2be39a80ae821f 0x6202fc73500bd 0x1cd407c40198e6a) (w 0x92e39a824a81f3 0xbe20ecc73503b1 0x1cd42b042f98e6a 0x16639a80588ac3))) (q (q (w 0x205223dc73508f5 0x1cd446e45f78e6a 0x7fe39a81fe8bfb 0x842300c7351009) (w 0x1cd43e342118e6a 0x189e39a86d68c1f 0x23e233dc73512dd 0x1cd430f46938e6a)) (q (w 0x1a8e2d083728c3f 0x3ee31280fb0ca9 0x652312c73f06e9 0x1fa449d46af803a) (w 0x19c0b046b782ba 0x105400f86908d7f 0x16e02d81568daf 0x55e1ca83990b0d)))))) (q (q (q (q (q (w 0x1ba618683d50709 0xe0a051c3190145 0x57a13ec27d082a 0x122c0ef46eb823a) (w 0x15442d783ee8ddb 0xd4405d857e8de3 0xd6405a857e8de7 0xd66238849c816b)) (q (w 0x6fa37ac5f90709 0x1c1c28c41bf882a 0x165e03d85968def 0x1bca37dc00711c5) (w 0x17e417a470b801e 0x7522fcc31107de 0x564294847f03ca 0x1c66443862a83ab))) (q (q (w 0xbea390c74906e5 0x169c1e0472b823a 0x164c383815e8783 0x1fe03f816e8b27) (w 0x1822d3c8c30dd9 0x18618280a9008e 0xbca376c1bb030d 0x19c0af45938b26)) (q (w 0x1cd639281868e5f 0xbe617c86b70d15 0xe12350c0030d41 0x14cc28846b787a2) (w 0xe4406e83708a23 0x4ce1ed81328e73 0xdd21edc51303c1 0x47c113473d8b42)))) (q (q (q (w 0xc94244849c844f 0x1d061eb83f28e7f 0x1d0e22c8487093d 0x1abe0ef86af03b9) (w 0x9ba2dbc5b702d5 0x1c0c18283070566 0x1d3618c838484df 0xefa3aec31107dd)) (q (w 0x8b401443bf87b2 0xa6266881b08ea 0xf3c3ee83451075 0xda4381422d90ca) (w 0x4fc06280970972 0xc2411683c50012 0x25e208848d05fe 0x743ee85ed0659))) (q (q (w 0xb5c18480970102 0x25e246841105fe 0x63a09fc99703ad 0x12443287dd033a) (w 0xc2417f80970006 0x15fa04bc411091a 0x1f6c05c834f007a 0x342d482c10aba)) (q (w 0x16ac29e855902be 0x14d42118287023a 0xd0419f81fc801b 0x146c1f18534807b) (w 0x8b609183be8173 0x120413286a30a79 0xcb623e862685af 0x1dda1b4c80b0a31))))) (q (q (q (q (w 0x10121dfc17308e2 0x1c9408043c583da 0xdcc39d84ba880b 0xbbe177837288e3) (w 0x19c18c849702bd 0xb5616782d4892f 0x1c0a385cf0f05 0x3d406d867a8abb)) (q (w 0x108603384208aff 0x173e07386250995 0xfee1e683fb079d 0x167c211887706e1) (w 0x1224434459f8a56 0x1a8e20987968c4f 0xc239dc3610695 0x26a018c00300ba))) (q (q (w 0x17628988b711aa 0x17fa04dc51f05d9 0xf0e2f284b50786 0x1fac2fb86ef0bf9) (w 0x199420786b10c6a 0x179610c86b90826 0x17962f2881f0c9d 0x7c22fbc6ef07e5)) (q (w 0x183c05e8353094e 0x2f61eb84e70906 0x105435282e50019 0x22bc33282191226) (w 0x1b641eb84e701ea 0x10fc34a864f0246 0x7c420b850a83e3 0x17f405e845c83e3)))) (q (q (q (w 0x139c457820303e2 0x1a5432781230db2 0x1b642f2881f087e 0x101c457843f0d2a) (w 0x7c621f868e817b 0x80e1ed818906d9 0x62434285df0bc5 0x1e8c0ee88450106)) (q (w 0x8fc48381c10392 0x4bc05e84190a26 0x3e21a9c407087e 0x80c42282cd1216) (w 0x77c0c481c50432 0x2f4457851307b6 0x101c21f83ad025e 0x196c20a83bc86db))) (q (q (w 0x178c1c685590812 0xef607a84230a7a 0x102420a890f0bed 0xef433081190432) (w 0x42432343bd80c6 0x12744a084630d5a 0xaa4185838d093e 0x16bc3ed838507e6)) (q (w 0x10242a985510eca 0x117603185130cc2 0x156420482190c45 0x1174211853d0736) (w 0x85c05e88af077a 0xd4c203843f025e 0x3d41b68063075a 0x24140f8823f120e))))))) (q (q (q (q (q (q (w 0x7c63398407075a 0x24f4132872107e5 0xd4e34686890d0e 0x10ec364842711cd) (w 0x170c240826503ee 0x11ea0fbc3f30b5e 0x16ec38381f7047e 0xec421141f787e6)) (q (w 0x144c13187770bbe 0xeac301873884c7 0x7dc25f89770c52 0x5dc107821905da) (w 0xfcc2d7859d04c6 0x10442098217071a 0x22bc05e86b5081e 0x7de07a843f080e))) (q (q (w 0x139c21182190fd5 0x3d40fb86b30ee2 0x22bc35a840f0822 0x8641a941f7880e) (w 0x104420981f70b1e 0x101c45786b5081e 0x8fc2b041f7887e 0x98434f81190bf2)) (q (w 0x1374227844b0936 0x16ec2d987070dce 0x18c10c87eb07e6 0x7dc4a0818907b6) (w 0x1ad42098411081e 0x101c05e88af0a26 0x7040ee41f7887e 0x14f20c4c1890a26)))) (q (q (q (w 0x22bc0c483b10c8e 0x1ad2107c43f080e 0x7340f8820f0822 0x199a107c5590436) (w 0x85e34b86510dd6 0x1aa431680dd02c1 0x376208841512ea 0x1882131c23f120d)) (q (w 0x9941f181930ed6 0x17d423d821711d2 0x98c209840f047e 0x62410c87eb01ba) (w 0x10fc107840703ee 0x37610d81cd03e2 0xcac42282cd01f1 0xf6c0ef8203038a))) (q (q (w 0x8643f580dd00c6 0x2f40f888af0312 0x10fc289821b080e 0x8fc31f40bd839a) (w 0x7c434b81f707c6 0x3d40e6843f080e 0x102205ec21b017a 0x2f448240dd8dee)) (q (w 0x19cc4c28018817b 0x145200cc21b017a 0x3e624880bd8832 0xe3c0c4c0e106e5) (w 0x3e607c86608327 0x106438e80bf02d9 0x3e434f41f1812a 0x8420fbc67f1206))))) (q (q (q (q (w 0x10640fb85030436 0x8420fbc69f0cc2 0x80e10d80198032 0x7dc0ac89110a06) (w 0xc24167830682b3 0x83e20281a083ef 0x922108c38d07e5 0x9c210bc9810472)) (q (w 0x122432140818102 0x92611c864c8433 0x22101c4ff0405 0x236446481cb8396) (w 0x9c6208867084c7 0xf0a167c4190e39 0x139c08042ed80ba 0xcae28d85fc8203))) (q (q (w 0x228a1a9c2530d25 0x1044036436d8922 0xeae290874c80db 0x8b21dec51b0e81) (w 0x3d4375422d89da 0x1016290875c8787 0x1a0a203c48f114d 0x5cc01844278ede)) (q (w 0x83e273820e8063 0x1620ecc25303b1 0x3d433d405984a6 0x946128833484a7) (w 0x9f219ac4910e31 0x146c30040c98192 0xb9628082e484fb 0x125a099c4e50265)))) (q (q (q (w 0x3d4006443b83ca 0x3d627184aa801b 0x92a21fc17308bd 0x304064424b8a3a) (w 0x11763be866e8193 0xb92196c5210659 0x148421d42e58a1a 0xe2413c842c8877)) (q (w 0x34c207833f1176 0x14242bd815d0d5a 0x247c195445f842e 0x15442d7836b0442) (w 0x5240a3800908be 0x4ec36686490236 0xcaa231c64d0762 0x1b3432484630e12))) (q (q (w 0x46c22f85510b5e 0x5240a380090276 0xcaa231c3b10c9a 0x1c2223dc5510b5e) (w 0x12060b0847b043e 0xbc13f448381ce 0xcf438180a90602 0x1a7c45f86c1091a)) (q (w 0x14c0ba848300ea 0x8d4001804b008a 0x8dc11987910c92 0x19341d882170a12) (w 0x80c33f846306d6 0xea2017c1cd0d9a 0x5f436386bd0352 0xec428281d903aa)))))) (q (q (q (q (q (w 0x19c0b085570e62 0x19fc073802f0c2e 0xec43d685090406 0xbe101867f08c6) (w 0x10b410b821f11cd 0x118c11981c102ea 0x1161d882030cfe 0x60c0f080630901)) (q (w 0x19240ba8045091e 0x19cc11981c1046e 0x118c07386cd005e 0x80c33f83b10a12) (w 0x10b4207866c805f 0x11610b864d1176 0x1ebc11980530f21 0x1141d8864d042e))) (q (q (w 0x117c1c5847a808b 0x51c3248009014a 0x11408d81490276 0x1ab4326867f0762) (w 0x1b3410b8203005e 0x11627f84da805f 0x85c3c2804f0f21 0xbc33081450466)) (q (w 0x20d2027c3b10c9a 0x19840a282330382 0x2a61d8864d005e 0x85c35181eb0971) (w 0x193401786610762 0x34c30f41478152 0x1e440da805302de 0x8cc0e0841309fe)))) (q (q (q (w 0x19340178661028a 0x2a4365838d0762 0x1fa027c04f0d5a 0x6cc3e08009011e) (w 0xd1419e84d3009e 0x51411980a9028e 0x193401786610826 0x8e4017c2170762)) (q (w 0x1fe2c281f2809f 0x85c26687df1069 0x2dc03f40a9805e 0x44410483570512) (w 0x2a4365855b09ba 0xfcc1f783d1058e 0x152c2b885af0bc2 0x13fc19085a30b3a))) (q (q (w 0x80c33f80e10a12 0x2dc412407f871e 0x4441048193050a 0x152c2b8859d0226) (w 0xb1c1a885e90bc2 0x12fc205809b09b6 0x142427f86cb0972 0x1db41d682170946)) (q (w 0xe3c101867f01c2 0x1fc1978713065e 0x13e027802f042e 0x13c31885f1005d) (w 0x1fe1c6809a809f 0x2352054c4110eb5 0x8e43b640b78922 0x23420d9c02f028f))))) (q (q (q (q (w 0x1ab419f84b909a2 0x13540178217009e 0x234c0a541b58366 0x13ec21383cb017e) (w 0x11041c4840f0486 0x12e421681b50a2a 0x6cc207833f1176 0x85c02786ad005e)) (q (w 0xcfc38986ca817f 0x85c02786ad005e 0xbe01780bf028e 0x66365851f0031) (w 0x18e205fc4730f3d 0x86c00c41338266 0x26619380988033 0x13da0a3c4911289))) (q (q (w 0xe5401a81e910e6 0x191433e830d0736 0xa1c28d869b0c5a 0x146c1c283f305b6) (w 0x15443a585af0d9a 0x128c16980190aa6 0x6ce3478035920e 0x19820dac6610eda)) (q (w 0x9a417241c1882e 0x1a3a0ecc5050d6a 0xb940ec812d0476 0x19220ecc6b50a0a) (w 0x7644be83d9048a 0x134412f41d98d6a 0x24b4491846f0e1e 0x126c0d4827304f2)))) (q (q (q (w 0x144c22c87690306 0x191c0ec817503d3 0x103c24286730232 0x7ae20b84150cc2) (w 0x1a7a0f9c79d0779 0x19f20f5c41503d6 0x2452101c62d01b6 0x244422185ef046e)) (q (w 0x22bc207864d082e 0x12fc26781eb1166 0x324423833b096a 0x6444e825b0bd6) (w 0x1a5c00686508193 0x110c2d7400d8d76 0x6cc0e041d183a2 0x6ce207864d082a))) (q (q (w 0x88a10dc33102e9 0x6406484cf0ffa 0xb4c418800c8447 0x1934457868f0cc2) (w 0x144c00987a300c6 0xa92006c23f120e 0x4c0068175036e 0x6445980070446)) (q (w 0x211c0f58417081e 0xcec25a84bf099e 0x24441ff400d8192 0x7ac20b86cd03ea) (w 0xcec25a84bf0d6a 0x211c2f5800d081e 0x231c0c183a8801b 0x144c411837d089a)))))))))) (q (q (q (q (q (w 0x145a064c1f5001a 0x6de31886cb0736 0xea2064c2390191 0x326064822388ca) (w 0xd4c2aa85310409 0x1902102c0db03ce 0x15bc2ac82270476 0x36c102869b12fe)) (q (w 0x11340bb840f082a 0x18c40fa867f0a26 0x9e4226818502ea 0x27400986730a26) (w 0x70420b80c90316 0x111c26f84b6813b 0x32628984bd06fa 0x67c0ba823d09a6))) (q (q (w 0x12dc1be8447089a 0x34289809d097a 0x111c0cf885e813b 0x239c1be8513089a) (w 0x7ea064c4bd0192 0x3241a181858032 0x1db40db40c9813a 0x217a0c5c77d0ada)) (q (w 0x67e28984490346 0x63c1ac80990f45 0x97c237887d02ea 0x4c0c5409988ae) (w 0x67c04c885f0306 0x103c20a8513099a 0x12d425f800d03d6 0x22cc0038005082e)))) (q (q (q (w 0x26604e80c90032 0x1e8c11f80630365 0x8840c781838a26 0x62c26f84488317) (w 0x264411846502ea 0x12d400c88b3000a 0x34289809d0192 0xb4c150815e8133)) (q (w 0xd0c0fc84bc813b 0x62e15382e08193 0x14d20c7c5130b4d 0x62c185823f120e) (w 0x267435781c50386 0x7ac02e8513031e 0x105c488840f0c9a 0x134c1bb84df02e6))) (q (q (w 0xafc11a81791166 0x1400b801d004a 0x10540c881950006 0x642078099001a) (w 0xf6c339401782e6 0x6d200ec06310d6 0x144c194801d0442 0x962bf8628803b)) (q (w 0x19cc03a867f0d36 0x6cc347806307b6 0x744ce82210382 0x105c0f5840f082a) (w 0x640bc84d3002e 0x5e11a823f001a 0x1aba00ec6f702bd 0x14d202ec013035e))))) (q (q (w 0x25f430b851b0626 0x2444326869f0d9a 0x63e00b87288317 0x18c40c8c7110cc1) (w 0x244428d853d0ab2 0x7ac207864d082e 0x18a406d820a832b 0x15c40ca81c100ea)) (w 0x7ac20a851b0a32 0x105c488840f0c9a 0x19582fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1094498969232007381),(8,487302628425351566322527176500861863526471),(9,14966702233),(11,9298253512118846021805),(12,183),(14,38690127728652164672995342),(15,999917878961627271),(18,4178552750813871784171503794708511),(19,74962330121229603585056975),(20,5132066197314535715299735541080243),(21,1188999232510689289),(23,1458299),(24,779206308150755467),(26,41875611032562659916587660054318276622),(30,986406530055585971),(32,25390246454815972804149254),(34,1693421087977537624),(39,11946385495),(42,10478165006266375741451),(44,86446239720610822038478870),(45,8117274542246028517515),(46,589328980162558982101476376729),(47,316949526759176629639661158462),(48,4827800336350776597627224865226888),(54,986402128519151755),(60,1071959527396622481),(63,66528238862423),(64,8892330556458223673479),(73,113811198722191),(75,4929197528786737898674918973161646),(76,1094501718212468951),(77,66528238862424),(78,86446239720617420114878478),(81,10035537709245308977160),(82,1094495120471548039),(84,14698537135),(87,4722884457303892221978),(89,1558295504352665629),(90,28110329535413350150782982),(91,14430101679),(92,4612235518060435849245),(94,15973605535),(95,74962293083611972693762216),(100,1094498968694907027),(104,65289816381322892860866696),(110,316949526353249154435016548366),(122,13651153631026661179442),(124,13892968478),(125,963870386419859479),(127,8486322008206566809616),(128,11585118260681968443421),(130,963870386419859607),(132,1085485721589465289),(135,8782503735888970096005641551355918),(140,16107815023),(151,138553096355963),(152,999886538988003475),(153,4929016769892599987649890312740894),(155,8966117539901095518355),(158,12550848575),(159,747788324590704287064929910798),(163,113811198918795),(168,1414193508872806426),(170,132507124867277),(171,224306345377817),(172,639039),(174,1288063580369010710),(175,1288063580369010702),(176,1288063580368977934),(177,10551816850382935736334),(184,2176963526717933445159),(188,1099011914909302966),(189,999917325447733383),(191,16174530623),(192,122607291785351),(193,623995230271589480332193538200),(194,12483715218),(195,1414197357163397146),(196,12617969311017995788313),(197,76170370343979364771823726),(198,11585104749883086422042),(199,9298253512118846021785),(200,1288116358537748494),(201,1540278906014588953),(202,41875611044944781351766289204069720111),(205,1040450275608510671),(208,1288061931101593622),(210,1049453072588349580),(212,138554640228521),(216,1071952929857061003),(222,7464233779847732961745848897241160),(223,1040450275608486038),(224,14967037982),(229,986375739367628934),(232,5030631855189759344550509995065406),(234,11142342353119804121105),(236,981879833972301855),(244,73451135912686374266200233),(245,133605629812847),(248,113811198828691),(249,4722929499350500073560),(251,8781650092016235233422),(255,38690127778218153752592446),(257,8043600154838469697559),(263,4611951758295274070038),(264,1585337445699518551),(265,15973703839),(266,8043712770123626700938),(267,1982587),(268,8892330559207405863110),(269,130854367387820),(273,1121523315976691899),(275,10551947467966604615705),(276,13577366650333441097805),(277,193522167308361),(278,1558295503815794717),(279,111225898279992691584794671),(291,1585335795895197713),(292,14631264379),(293,4501550551669362327614),(294,1071968323489841291),(296,247718872306892822),(297,4722861928860394709014),(299,216059672625224),(305,999919524471054481),(307,193521630543951),(311,589329282357264529294382735502),(312,1085487920612253835),(317,316949526353253673979106279450),(318,4612235518060972720157),(327,71939609500598239210315942),(329,8191327264458147504329),(330,1286202),(333,86445058975820438833455118),(335,13577348635934461386769),(337,14020102025498287898683),(341,27506161805062804009533446),(342,1015928),(344,6774597181632231059923805372219462),(352,38690127728668110678900762),(356,4722861928861804224541),(357,4575283473772280610860),(358,16108011631),(359,113811198828698),(360,1094495120403939478),(362,923349533773119624),(363,316949526094981240349438492694),(364,1135039613222322348),(367,1523775),(371,8855473083357954695207),(374,1099011914909606109),(375,103367253150599759224029199),(376,391843407506694158),(377,12322920481182758551566),(378,12322920481182758518798),(380,86446239720617420114878486),(381,391843407506694170),(384,936862535504150670),(385,132506722107599),(394,136354877808745),(398,132505379938511),(399,589326561720691505273985187974),(405,193522435817501),(406,549501282852397118),(408,130854367387817),(409,1409144),(410,67103426701382042822754442),(420,1089992620221554834),(425,1288072927291629590),(429,51513710396729226097180016930447417371),(434,1035911485300023376),(435,8966117539351071154311),(436,316949526353118546196928184342),(438,8191286724913870004363),(439,1540279456911474758),(440,1540279456911474710),(441,1540279456911376406),(442,1540278906820018198),(448,1288115259294605334),(450,193522637176912),(462,136903762043084),(464,14832836817),(465,119311441690777),(467,136354006220952),(468,1532072),(469,193521630543889),(472,16912957563),(473,3247018808627060531226),(475,16242131067),(476,1135039059975954544),(477,4612181464419681255486),(478,193522435842136),(479,9335169526511745941677),(480,10588980587497104424986),(481,1288061931101593614),(482,316949526537802161915496316954),(498,139103053766856),(499,121510733349021),(500,9335052420824927125704),(501,1040450275608092807),(503,193522637144144),(504,73148203422957272563351750),(505,193522637176920),(506,193521630511121),(507,38690127728652164672962574),(508,71939277553793147855814795),(509,76170517976490847184847002),(510,38688983931454148384645149),(512,106394622792082212799569937),(513,38690127697123120131727374),(514,193521630511183),(515,1044962122311000233),(516,1288079525166702606),(517,66528238829648),(518,4722915965458048081942),(527,6937391254905423866044879802122246),(528,33247231138523453709271057),(529,4722915982503498678334),(530,38690127728652166283804694),(531,999920078253867147),(536,129),(541,279807698323311313368270454801),(543,136905372844201),(545,1860057023036375102),(546,1117012564556595289),(552,1080949682140225564),(553,13282155690358707970088),(558,1693489815441162356),(560,9187577558973267247304),(564,38688983931440402878668822),(566,4722915982501283708954),(568,34759864332729216101965846),(570,1139544862251253964),(571,3394610782212584628246),(588,136905372827879),(594,118208171548814),(596,7545972485668694533214476157222994),(605,1396179110363324438),(611,126449676312647),(613,1288077325875011598),(619,544999333566283856),(628,1139547611231649960),(629,1396163716932059167),(638,999917878961135639),(643,79167991570447),(647,6715326496793754263686),(648,1661898639432073278),(651,38690127778221452690128958),(652,1945625415956414526),(657,213856219643910),(658,71939277558301695017074823),(659,216055242899462),(660,10603716655),(661,1891582220427968574),(662,8191070527389254688902),(663,224851335921670),(664,3449143),(665,3481969),(666,4722915982503498612798),(667,3547451),(668,1873567821918486590),(670,1927611017446932542),(671,3481873),(672,9298140900131283918875),(675,3449113),(676,3514649),(678,1751932692720738310),(679,3547421),(680,3383583),(684,3514655),(686,8191340770307683500179),(687,3350827),(689,3547439),(690,7933036814230610911367),(691,13825335343),(692,2892087),(694,102266796490815),(696,3547447),(697,1751930493697449994),(698,3416379),(700,113810125037703),(701,1288077325875011610),(702,3187043),(704,1085498366040318155),(705,3318091),(706,222656742391880),(707,224306009833544),(709,563009332418404381),(710,563010432668467262),(712,3514703),(713,272370990074094817166777073678),(715,7674777866107433869448),(716,972895731106177177),(718,3383639),(719,36890519112058837416529281501824008214),(720,3514711),(722,3383643),(724,3514715),(725,38690127728652164672995350),(726,316949526353235657380768178207),(731,8191196629278332665990),(732,6774859662702258768415709498835023),(734,4722915982503230177342),(738,3449191),(740,4722915982501283774490),(743,3210102802481504575502),(745,16107552879),(746,4501550550019088187454),(747,3416435),(748,3449203),(753,4501550550019356622910),(755,16175055023),(757,133605831123122),(758,16175128798),(760,2072729),(761,1909594969066029115),(765,119861331779735),(770,1117024663345430617),(771,932356183070220359),(774,999895335215218833),(776,9150566947541339070491),(777,8191340768109532520587),(781,76472638732920062094139546),(783,549711573584510973498450698262),(786,1292580927314640918),(787,1085481322938622091),(789,8191286724913870004366),(793,71939277558301698507194507),(797,8892330556458291216526),(803,15436726383),(806,16913219707),(809,133605830647955),(820,981886983818403975),(821,86441553801714655652192281),(822,15503966383),(826,8818512056613516525702),(840,8523368657784717525126),(844,932347938948104331),(848,589326562126542396194884272263),(853,1908908),(859,193528878596176),(863,10551816859179364302865),(865,9150620988537844391975),(866,999886538987913355),(871,2039965),(874,1099011914909573335),(875,8523368657784717566090),(877,12322920481182758551622),(878,1504264403250921542),(879,10551893424771076136977),(880,4722758340022389432345),(881,8781650092016033931406),(882,1117024659184681049),(883,3449209),(884,1585337443686146125),(886,11585104777371481120794),(888,157788509241424),(889,28110587807869520008265734),(890,184176788340816),(891,1292603469987692606),(892,1080950781651853342),(893,130853629026443),(894,8781623074816718921863),(895,1040449725315334286),(896,71939277598836844201033870),(897,116562259992721),(898,954876934080757899),(899,3547423),(901,230281935322067132098109628426),(902,8929206035155875651785),(903,1094477525801844870),(904,1288059732078305294),(906,842269349062525062),(907,136905372786896),(909,999917325447807129),(911,3514721),(913,6862837345655286128655),(914,2580767),(915,1040449725382910154),(916,1409177),(917,3209999211443402301469),(918,3099404326940615180298),(919,10551816859179364335633),(920,3481903),(921,932332543839166598),(922,1292600167224393754),(923,3383607),(925,1103514964244193426),(926,1932092074401251350),(927,132506990534801),(929,132506654998697),(930,2547999),(931,1117010367546597430),(932,2892119),(933,3416445),(935,213310893555784),(936,999895335215251595),(937,999895335215251601),(938,999901932285010067),(939,102815008776326),(940,8191142586083341156491),(941,14899863727),(943,986402131471908998),(947,1139547611231748312),(949,26599578080276728162492430),(950,14631256187),(953,963870386017198219),(956,16107036775),(958,16644964481),(959,131955691233424),(960,136351657074840),(961,8191340772507981660298),(963,113810124980367),(965,11437499296285878313007),(966,8781695141207319634086),(967,118208171532426),(968,842270998531358858),(969,16040878255),(970,206716307144729),(972,16175055055),(976,968387732693991562),(977,130853629173902),(979,1049465171377447046),(981,15089576277628300705802),(983,1094495120404332698),(984,1040449725315760270),(985,999917328870465671),(987,999910728377942155),(988,8191322758109539254407),(989,932356186829086879),(990,1035947225669755014),(993,999886538987937931),(994,8966117539351138853014),(996,136905573990569),(997,999917328870744214),(998,6715398548333900587023),(1006,1071983718934585510),(1007,139104597278893),(1011,4722762847470978908182),(1012,1288079525166702614),(1018,1040449725517127830),(1020,120407194837134),(1028,999917878962176135),(1030,69521425955105635693084872),(1032,37481017459623294560436276),(1037,1139547611231781084),(1038,12617969311018801094687),(1043,999917325447831699),(1045,8191340772507713495179),(1047,968389382498336903),(1050,2039980),(1054,4132561611054912176172),(1056,109411541598346),(1061,116008611299462),(1062,83022926962826),(1064,8523395679932774531207),(1065,8929066404872709161106),(1067,968388282986913931),(1070,132507123916881),(1071,2072744),(1073,999917328870719511),(1074,8191340771957957787802),(1075,1044962122311327951),(1079,93696068076206600116166678),(1080,69823804979453883109982342),(1084,10551947485560669921311),(1085,1286297),(1093,1376413),(1097,999912927401263249),(1098,999886538786594951),(1099,116009685147786),(1100,9150404803113427607606),(1102,133605831155925),(1104,15503966415),(1106,981904030141407378),(1108,8191327264457341853834),(1109,1135009371282956318),(1110,98416425255046),(1111,16913465473),(1112,569514986845448530283193286790),(1113,8966135548799832473746),(1115,15973703895),(1117,1094498968963571890),(1118,73450582456316567458594962),(1119,8781636581217151434894),(1120,7933032306231595032710),(1124,999886538719502471),(1125,118210050646163),(1126,1040455773166624934),(1132,120407194804371),(1138,1532057),(1139,1135043461848514738),(1142,15435948079),(1144,67103316034415754728292487),(1145,136349643120727),(1146,995415378779332754),(1150,968370137823658119),(1152,87420973490319),(1155,138553096110173),(1156,981870484633411611),(1160,12215107647),(1163,12483256435),(1164,132506722099345),(1166,2072825),(1167,14362542169),(1171,124806315212967),(1175,1071958977641021606),(1176,14631010397),(1180,711654509138894875),(1183,2892057),(1191,1085494517682217105),(1195,37783433377478382033543185),(1196,76473745663672971553325268),(1200,5756032695184325312527),(1201,100061396852759),(1202,13825351761),(1205,224306613780509),(1214,16913219677),(1218,2031745),(1219,2072604),(1223,1253496),(1224,10268385367),(1230,16913399937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014703,get4 s2014703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67e4ce843f115d 0x199c31b80db081a 0x5820d1c5130d4e 0x18bc2ac807501b6) (w 0x65429e865f0d3a 0x7ac20a81a30a36 0x105c488840f0c9a 0x32403c86730cfe)) (q (w 0x6400b818f02ea 0x10540c585130132 0x105c00c840f03d6 0x62e289819e80f3) (w 0x1e40bc883509a5 0x360068019002e 0x1e5431883310025 0x1b2c28f852b0dce))) (q (q (w 0x7ac0bf876d0a26 0x13340ba8417081e 0x13341df800d02f2 0x3404c851302f2) (w 0x640bc40178032 0x117200bc017097e 0x1df42b6852b0dce 0x5e425f84cd0eda)) (q (w 0x105c20780170032 0x5e006809903d6 0x3203cc4ed01b9 0x14f2006c0170472) (w 0x5e0af8559130a 0x60a04cc0190ad9 0x27206ec1750752 0x144c3d1409d8dee)))) (q (q (q (w 0x18c04e417982ea 0x105c04c81eb02f2 0x22bc20783a9025e 0x4cc32b409d8442) (w 0x22bc04e865d0cce 0x105c20780dd0442 0x5d411f83a903d6 0x1d411f8034813b)) (q (w 0x4bc34786610d3e 0x156414d8676806b 0x19ca03cc53d00f2 0x105404e8013006a) (w 0xea40ba8417081e 0x206a01ac1750482 0x94343409d8392 0x9632c869b0cf2))) (q (q (w 0x19cc3b680db0819 0x37403c862c81bb 0x1e633980750eda 0x1bc40af40dd8cfe) (w 0x147c3088016825f 0x19cc03a876d01ba 0x198400c817f0d3e 0x6a40f480130472)) (q (w 0x7ac2078415085a 0x3401a843f082e 0x249c14740178a26 0x3760b98513085a) (w 0x92099c21d0069 0x87c04c877d00f2 0x3740e0867f004b 0x105c20784150472))))) (q (q (q (q (w 0x6401a800d03d6 0x9203cc133002e 0x105420784170032 0x5c0f5867f0cc2) (w 0xd406e80190266 0xd2006c417001a 0x241c0e84025843e 0x9411b864d1222)) (q (w 0x4cc00b81eb082a 0xd40c584170032 0x360068079081e 0xf3a00bc2490ed9) (w 0x184a012c3cd0692 0x6433f40358572 0x26648e83b080f3 0x37631f84e70ca1))) (q (q (w 0x9b418e86330211 0x24e431f41098912 0x47e484868b023e 0x1a42099c4cd0f91) (w 0x1bf43938307009a 0x460088434809b 0x167439b886f06e1 0x16bc19586d282f3)) (q (w 0xf0c09785510632 0x14ea097c067023a 0x57c31e80370ae6 0x28c05081d70056) (w 0x1cc408785590032 0xfdc29e85190a7e 0x7942f985bd00ce 0x114431c865101ba)))) (q (q (q (w 0x894294809f0c96 0xe4c0dd82ca8057 0x10ec0ea83ab072e 0x26427383b90db2) (w 0x156439885af0a7a 0xf0c09785570aa2 0xde1128067023a 0x199c45589570cc5)) (q (w 0x894294802b006e 0x4cc0ba402b933a 0x27e14580b4806f 0xda050c40f06cd) (w 0x341db4037813a 0x5c4236409d881e 0xc4c2de40a38b92 0x104c44a87f8816b))) (q (q (w 0x144411740dd826a 0x19c331410f88fe 0x6c292412f8c32 0x5fe04686988267) (w 0x14520c1c3250265 0x121c109418b801a 0x6560fb825e831f 0x1fa20cfc2931019)) (q (w 0x162c32441a381b6 0x65613a8194835f 0x6ce006819b0676 0x59a018c0770061) (w 0x1de04780ef0cd2 0xb7a0b3c417104d 0xb6209ec019027a 0x7ca0dac48b046a)))))) (q (q (q (q (q (w 0x5dc46641b78736 0x6d411a86aa8377 0x23242db41b589de 0x82a0e1c7551202) (w 0x28e28c85710146 0x7240e381a50941 0x71606d8352834b 0x16f41e9830f0b0d)) (q (w 0x1c7c37481570846 0xe341b941578a7a 0x1bd417941c784ca 0xf3c1e582a907a2) (w 0x16bc35b83c883a3 0x57c2c985510552 0xaea0e8c1d10236 0x1c941e141d785aa))) (q (q (w 0x157c2e641018202 0xe402b81ad08d6 0xe60a984f90372 0x15e23e83110171) (w 0xcd20a9c3910311 0x1e320c4c62b00a6 0x1e0416c41ad891a 0x4220dcc0190916)) (q (w 0x9d4026410984b6 0x31e063800883d3 0x1d3a0f4c48d03d1 0x1b220f5c3d307aa) (w 0x148408741f39176 0x1df4200861c821f 0x7e60be820a83ef 0xfba102c4191125)))) (q (q (q (w 0x474391422f8a3e 0xfd211dc5ab07ee 0x132c383838d0b76 0x264365861700ce) (w 0x8ec4b0423d8d8e 0x1cdc2a2423b87ee 0x1b1c0ea8616848b 0x9a63d1817483ab)) (q (w 0x9ce28980a111e1 0x14017870f042d 0xbbc2654005800e 0x16ec2d787070b3a) (w 0x1d400e428581ce 0xda00ec431090a 0x13344ac82ed113a 0x262145c00d0c9a))) (q (q (w 0x6741d442238446 0x16841b982610896 0x19fc07384eb0ade 0xbc0f385130cc2) (w 0x7d400684130d5a 0x6761c5802f0132 0x2640ce845b0751 0x6743e483a8833b)) (q (w 0xbc11184af0132 0x1a7a0cec0990492 0x1740ba4223898e 0x87c289838f0c62) (w 0x26400681f50d5a 0x19ca02ec19d005e 0x132c1a9806304d2 0x1741b985a30e0e))))) (q (q (q (q (w 0x198433f80e70a26 0x1044111869f0826 0x1ab40ce842d0516 0x34017809903ea) (w 0x21c20d405d843e 0xc5436340878026 0x7b40e78368833b 0x73e218824f078a)) (q (w 0x1b220fac33f0d91 0x1c3c364424f8972 0xa3e251842e8517 0x7f2149c4b30d91) (w 0x128c1a541fd8946 0xa8621883ee8537 0x136a152c43107e5 0x10c426e42a78862))) (q (q (w 0xafe21884d88577 0x1b22165c33b0d91 0x128c1a642d3867a 0xb6e25886c885b3) (w 0x13e216fc4310929 0x10c41c242e18862 0xbb621884f685cb 0x1b22177c43107ed)) (q (w 0x10c43f343218f5e 0xca62188422864f 0x16b2198c4310849 0x128c1f8433b8862) (w 0xcfe2188442867b 0x14aa1a1c4310a31 0x10c429c43458862 0xd2e218853c8693)))) (q (q (q (w 0x16aa1a6c5eb0d91 0x10c437043518862 0xd66251870c86af 0x1b2209bc1370d91) (w 0x10c42de4367917a 0xdde251885286d3 0x1b221bec8e70d91 0x1b5436440a5814a)) (q (w 0xe462188534870b 0x1b221d4c8b30d91 0x10c416442d185a2 0xede21883fc8593) (w 0x100a1dcc43108d1 0x10c420643bf8862 0xb0621882c08787 0x17a057c431015d))) (q (q (w 0x128c013405f8862 0xf1627486c8804f 0xa8a0ffc43103fd 0x10c412942a38862) (w 0xf26218861e84a7 0x9ea1edc6530d91 0x10c4374427b8862 0xfc63b386c887df)) (q (w 0xb5a014c0290d91 0x25c36442d78862 0x8462188210812f 0x85a1f9c4310b3d) (w 0x128c39d42178946 0x96251802487eb 0x1b221fbc4310a2d 0x324364400d801a))))))) (q (q (q (q (q (q (w 0x55e21881568193 0x1b220dbc431036d 0xdc36441b38366 0xff63e286c8806f) (w 0x28a01cc4310071 0x10c405a40a38862 0x28605086c8816b 0x1b220e8c43103a1)) (q (w 0x10c411d418b8316 0x9ce13986c88477 0xe1a02ec05d0d91 0x3f40b643ff882e) (w 0x22047c417011e 0x23c20b87511196 0x1e0a047c08f0eae 0x914088440183ea))) (q (q (w 0x19fc318820b0736 0x20c13442458d96 0x20e2898013043a 0xa9a134c11b06a1) (w 0x1c1c1a142a7897e 0xf5c27283908807 0x13c427a8390881b 0xefe03383be8847)) (q (w 0x21e009808703c1 0x105c3e1817b0011 0xf6c06082d082f7 0x8ba060c36703e6) (w 0x5043a841f38e92 0x1b2c38b81188283 0xefe0f283be86cf 0x105408487050431)))) (q (q (q (w 0x1ec38183008213 0x1fa409683c0884b 0x10be39e834a8783 0x412218c5070ce5) (w 0x1e4221ac0190442 0x1afc30b41fd83fa 0x7cc1b8443b8cc2 0xcbc06986cb071a)) (q (w 0x42c099830b0d5a 0x10d400c84110186 0x10d61c686c283e7 0x16842b883710416) (w 0x118410b834b0686 0xc8c1ae836105a6 0xcbc17181590e06 0x195410b826886bb))) (q (q (w 0xc8c1ae82d310ca 0x11e420882f70e06 0x12443398489091a 0x34c05682e302b2) (w 0x42c00d80150d5a 0x9a600c81f30186 0x1af40be81e50841 0xbde363867f0c2e)) (q (w 0x11e406986730cc2 0x7cc24684910912 0xc020f9c2690032 0x8c00182bd0efe) (w 0x97400c810b0036 0x9a606181f3068e 0x18ec0c0c1810025 0x6c0118003057a))))) (q (q (q (q (w 0x64085810504d2 0x30c0f9834704ba 0x1224043818284d3 0x8c35040878042) (w 0x7cc1a3825d0036 0x60e00c80c30216 0xdc43a384350419 0xd0c0f385a10ae2)) (q (w 0x10b4326834d0696 0x123423084750ce6 0xb8c0ac84790922 0xc8e12e825b0d5a) (w 0x21c19181810305 0xd1c16c836104d2 0x4140f988a511ea 0x30c19780d30216))) (q (q (w 0x30c42640878032 0x1c0c21d8672820b 0x156408283010c56 0x225c46682cd0696) (w 0x85c06982e302b2 0xce410c81f5051e 0x42e043841506fe 0x60610b83bf0c2d)) (q (w 0xbba097c12f02c1 0xbba0c1c61500ce 0x60433f41f38f9a 0x1564330812f0306) (w 0x19cc2e988710696 0x42c001842506da 0x34c17181590432 0xce41bf84150032)))) (q (q (q (w 0x21c0fa828f042e 0x4bc0c081f28217 0x156406986730306 0x2dc10b82cd0696) (w 0x225c46682e302b2 0x64147810b0572 0x22097c08703ea 0x4bc244831d0266)) (q (w 0xae419c84150186 0x22097c0870216 0x12ec34740818102 0x414183849103fa) (w 0xb341a1867f0ae2 0x56409787030102 0x105406180d305c6 0x97c1e3821706fe))) (q (q (w 0x225c46683390566 0x64147810b0572 0x206330808703ea 0x225c36b87dd0329) (w 0x12341bf8379009a 0x6240a34105882a 0x1054438810b811a 0x42c0cb412f851e)) (q (w 0x8420a88a9025e 0x21c1bc837f0032 0x6240f140218102 0xbe2085c491011a) (w 0x564097c05900b6 0x73c347413385c6 0x4cc08d81630cfe 0x19cc476834b0ab2)))))) (q (q (q (q (q (w 0x34c17181590216 0xd7c1b18661002e 0x10541bc837f067a 0x21c01088cd0102) (w 0x1112085c019051e 0x11842a08369081a 0xc2c166835108ea 0x6c07983010c76)) (q (w 0x105406982e302b2 0x42c15e8009002e 0x30c1fa83590cc2 0xdfc19e835f04ba) (w 0x2334040841506f2 0x42e14780870042 0xb341a8811b03f9 0x2400d83350c76))) (q (q (w 0x30c06982e302b2 0x844668661002e 0xaf40858019051e 0xde41bf833d04ba) (w 0x4ce0408087082a 0x5641a8811b06ed 0x241a0a3c05305c6 0x18ec18582e508ea)) (q (w 0xcfc2d781470602 0xb8c0ac82ef00c6 0x51c02d8616828f 0xd44177811b00ce) (w 0x4cc0bf867311da 0xd7c01088cd0216 0xfd4147825d06c6 0x34c1718159067a)))) (q (q (q (w 0xde420a80190186 0x21c040801706fe 0x3fc10540218cc2 0x5fc33987cd00ce) (w 0x15c402dc2e302b2 0xb8c0ac834305de 0x97c01680a680cf 0x1ec21282b5008e)) (q (w 0xb3403340478e06 0x42e149823280cf 0x6cc029829d10ce 0x1054246804d0612) (w 0x12c0858870809b 0x12e0268003011a 0x1234025804907f1 0x1054069804700ce))) (q (q (w 0x1984040801706f2 0xdfc01082cb0212 0x640018103010e 0x11dc34740478186) (w 0x12e19783d10d6a 0x4bc02c81150b2d 0x18c18384910ce6 0xbbc2ac811b023e)) (q (w 0x7a4166834b06a2 0x105406982e302b2 0xf04347404d802e 0xcbc1b682a90d6a) (w 0x162029c415002e 0x14c33985d30806 0x11c025804d0e06 0xde406982e302b2))))) (q (q (q (q (w 0x4243308081002e 0x21c1bf80210596 0x30c00c80030206 0x15c40fc87cc808f) (w 0x19cc0c1834305de 0x6c19a867311da 0x34c17181590012 0xdfc20a80190186)) (q (w 0x4143308081002e 0x21c01082cb008e 0x159416a82bc8097 0x11c04080150036) (w 0x84165804b0e06 0x11c0618009010e 0x97415983468037 0xaf41e3816a8043))) (q (q (w 0x41c3b980210122 0x6c00c84190186 0x6c07e884a808f 0x12c04587b68097) (w 0x11e00d80470832 0x22c025c41902d5 0x3c401082bd00a2 0x1d7c061801b008e)) (q (w 0x6c061804701de 0x11e025801a8043 0x56421786070721 0x1e1c023404b85c6) (w 0x212a023c01b0186 0x13600d80470286 0xd2c2d0891f06e1 0x1660fd802e80a7)))) (q (q (q (w 0xcbc171815900a5 0x3f407786ad00b2 0x34c1848479009a 0x8400c84190186) (w 0x11c00d814502ca 0x30c02381431082 0x2f400d40478036 0x96c13f804d891a)) (q (w 0xdfc0618047068e 0x1b1448340238046 0x106417181590722 0x1c0a029c64d0116) (w 0x82c0f380ff069a 0x14c421681e50662 0xb8c0ac8479068a 0x19c18a810e80cf))) (q (q (w 0x19cc17181590616 0x1b94078860480cf 0xf4401b889900ce 0xb8c0ac839106d2) (w 0xc0418580530bf6 0x22c31d830908f2 0x8c3dd804d0832 0x6c00c80470042)) (q (w 0xde023801701a6 0x23d41a383610645 0x24407e83090c76 0xcbc06980371096) (w 0x6400d84190186 0x8c02385fb0042 0xb64029878e806f 0x122423a84790036)))))))) (q (q (q (q (q (q (q (w 0xa6c1af825d07ea 0x1360618047006e 0x13418587330601 0xb6407e80210046) (w 0x6c0618047006e 0xdc16c80fd063e 0x30c01080470046 0xb9a00dc01b0832)) (q (w 0xe7c38040218632 0x40a011c41506f6 0xde00c800310f6 0x82a023c259017d) (w 0x8fc10d404d81c2 0x27c08940538916 0x6fa033c2c70222 0xa2040c19b0036))) (q (q (w 0x1c9a014c02f00ba 0x57a043c0810742 0x1eaa046c06f0256 0x3420d409181aa) (w 0x3f403e816e813f 0x59c0bd407d828a 0x1860428060817b 0xec2042c73502b9)) (q (w 0x240a4805107d2 0x1f2c1c480c504f2 0x5c01781f505a2 0xfc2b9400d801a) (w 0xe3c150403f803a 0x2342b981ea817f 0xda41948559061e 0x572061c13d0696)))) (q (q (q (w 0x31609e82090e8a 0x9e04083a5004d 0x1d2c12784bf05d9 0x684107855303ce) (w 0x4f40b040ef81ce 0x41609e815e81ff 0x82a084c13d0411 0x4f4103410b827a)) (q (w 0x45609e820c821f 0xca208fc13d05dd 0x4f41dd412f827a 0x51e09e858c8267) (w 0xcfa0acc13d0661 0x4f41a1415d827a 0x58609e834482bf 0xd2a0b1c13d0691))) (q (q (w 0x4f41a84165827a 0x5be09e866a82d7 0x1daa0bdc13d06d1 0x4f41c8417f827a) (w 0x60e09e85d48303 0xee20cac13d0bc5 0x4f41604197827a 0x17e09e805e8337)) (q (w 0x7fa0d9c13d0495 0x4f413e41bf827a 0x78e09e832c839f 0x4fa0f2c13d04f5) (w 0x4f416b413f827a 0x2e609e80b883d3 0x5e20f9c13d07e5 0x4f41fb4179827a))))) (q (q (q (q (w 0x7ee09e872e83f3 0x28a0abc13d02ad 0x4f405a40a3827a 0x74609e81d0816b) (w 0x8ea02bc13d00ad 0x4f400e41fd827a 0x7fe09e840c803b 0x10ea103c13d0489)) (q (w 0x4f42114209827a 0x13609e804c8417 0x212046c13d0119 0x4f401f4085827a) (w 0x4f620783fc807f 0x11a01bc007006d 0x103c200404782e6 0x18c03d813e841b))) (q (q (w 0x39c312857a827f 0x1a041d5860a841f 0x3ec47983c88437 0x1e9c14c83f101a2) (w 0xfb41e7835f0f7a 0x34601286ad079a 0xd430b802b0d1d 0xc2c180826d0c36)) (q (w 0xd7c05486730302 0x1c012801b00da 0xf441e78479042e 0x22fc2448411079a) (w 0x754330402b8572 0xac1bb81a70ce6 0x1c10b815f0ac6 0x22fc24484790152)))) (q (q (q (w 0xf3c00d806d0032 0xc02015c2b90822 0x12a01ac7bd0742 0x86c0c086f901ce) (w 0x1382025c1650e3e 0x7dc1808461052e 0x75617282110616 0x1d1c1c680e70cc9)) (q (w 0x1e9c1b7837509c2 0x19920fbc6ad04c2 0x198c304865f053e 0x8f402d84ca8437) (w 0xa74270821b01ce 0x7dc18088650cfe 0x1c1c2b8859d0a66 0x7542dd85af0b6a))) (q (q (w 0xd4025804f05b6 0xc01581f50d5a 0x122423c80a90ce6 0x12341e683d1065e) (w 0x6c0368019117e 0xae15c8411079e 0x19240f684310201 0x1b3433f868f0cc2)) (q (w 0xae420883cc806b 0xfec16e80aa8097 0x12c1f383e510ca 0x12e01582b90822) (w 0x96c212826d0049 0xae400384110096 0x165c1fd404b8056 0x9fc14c82590e06)))))) (q (q (q (q (q (w 0x22fc24683210006 0x10441e782d3084a 0x13e15c802b0096 0x13c19080d104fd) (w 0x6c169806d084a 0x12c45f83cf091a 0x1c00184110056 0x4ba015c0190572)) (q (w 0x85c17e83870716 0xc2c0c0404b91da 0x12c476821705fe 0x6c1e683d1010e) (w 0x19cc01582b90642 0x185a027c4110152 0x1ec0c0813f0042 0x85c0af85630056))) (q (q (w 0xc84054867311da 0x97c0aa80190572 0x21c025804f04da 0x19cc20883cd07a2) (w 0xae4190802b0152 0x10441e783390036 0x173c33f401b8572 0x23b44b182f68043)) (q (w 0x8613080208097 0x1ec031804b0432 0xcbc00d86ad0056 0x10441e783cd06be) (w 0x2a433980190572 0x12c01080968097 0x1ab401580630152 0x6c00380250032)))) (q (q (q (w 0x10441e783cd065e 0xac04586610572 0x15640fd86168037 0x86339891702ca) (w 0x156407387cd0209 0x1640b281fd004b 0x1c01080c10d5a 0x52409c811b0032)) (q (w 0x19cc476842d0036 0xa6405340218152 0xb4c381842504fe 0x1c00180c10752) (w 0x8402180490572 0x6400d8149085a 0x1af43c5868e800f 0x245c0af857100f2))) (q (q (w 0x2a433988ed000e 0x50c330801b0292 0x50c33040078036 0x940b540218036) (w 0x9bc18e85d302ca 0x1234182811b0152 0x1c3d886ad0822 0x6400d80490572)) (q (w 0x3bc32440258042 0xf44347867f0d9a 0x9416983e9084e 0x123437181490272) (w 0x1243d886ad0822 0x6c15c80210032 0xe341d94025800e 0x9433f80990d96))))) (q (q (q (q (w 0x1ec435681490236 0x123418482610032 0x12415c8411000e 0x19fa012c0210036) (w 0x46c1f4832f041e 0x123418482610dc6 0x1ec435680210822 0x6402482b9000e)) (q (w 0x9c401a402b8036 0x19fc073816b0ba6 0x46c05489170056 0x840a181490272) (w 0x1c3d886ad004a 0x6400d80490572 0x6e10b805c800f 0x302010c1f50795))) (q (q (w 0xb1c37940258192 0x4bc01d800f0502 0x16bc388857b017e 0x3841b8855902ba) (w 0xb82015c1650b42 0x1bc18d40358dda 0x95c291859500ca 0x10e1e983d503d6)) (q (w 0x12e03a831103a1 0x13e14784070c8d 0x69c0ee8177021d 0x7b42b78577031a) (w 0x17620a869e80b7 0x191c08c8459009d 0x7040ec8174809f 0x1742428673009e)))) (q (q (q (w 0x10542078417013e 0x3542978156809f 0x156404683c301b2 0x49c297406582ca) (w 0x24408f816b00e6 0x5942ac808d02ae 0x1ee0bb81e080db 0x47c085867300c6)) (q (w 0x1b4101867d0786 0x57c2b8810d0a26 0xbcc161818080db 0x21e0b28591061a) (w 0x274207801900d9 0x1b602e804f0382 0x3c141852303d5 0x49c1da86db05e6))) (q (q (w 0x90c3224091811a 0x1d3c1ef83e10d76 0x7bc084409786aa 0x1cc0ad80970a46) (w 0x27c0e0805d00de 0x57c2b88415082e 0x25e207809d009e 0xbcc07280e30081)) (q (w 0xd5404b811f010e 0x5942ac85910122 0x17404e818102f6 0x1ae2020c1c1009e) (w 0x244020822b0442 0x70402e806d0c62 0x16bc0bd8181081e 0x5942c8855902ba))))))) (q (q (q (q (q (q (w 0x18c2020c04f013a 0x1a2a04bc06d11ca 0x105404f809702a2 0x57c29b8417081e) (w 0x10e204bc04f013a 0xebc254842900f6 0x8ac141828d0db6 0x177404b81ff03d6)) (q (w 0x1bc29785230b82 0x41407280e300c6 0x4c289804102d6 0x70402e806d0c62) (w 0x10542078417013e 0x16442ac815d0b5e 0x5842ec85c502ca 0x13c0bd818106aa))) (q (q (w 0x10600c867f013a 0x4ba037c1c90e51 0xe4c3a7407b8726 0x18c204bc5730186) (w 0x25a037c06d00de 0x25e0b28559011a 0x14bc021807b0b0d 0x47c0b58073024e)) (q (w 0xc3c18886d1012e 0x5942ac808d061a 0x13c289806f093a 0x104185809d0382) (w 0x18c4110807900ba 0x10620786b500da 0x22021c0190f01 0x34c085404f806e)))) (q (q (q (w 0x1bfc011808080bb 0x13e076804e8047 0xbd41c5826107fd 0x1be209826280db) (w 0x1cfc102811700c1 0x19cc2e98567064a 0x3ac0a6406188f2 0x1d4c30688e50df6)) (q (w 0x1a3a030c47900c2 0xf6416481810492 0x20f415140738d6a 0x1cb43668311006a) (w 0xf6400b80330be2 0x20c0e1868f0246 0x1ab2019c06f0d6a 0xaac051859901d2))) (q (q (w 0x814306869f0ce6 0xcc00480b101d6 0x2cc0cd832f069e 0x17bc2d48575045a) (w 0xa1c0ae816502c6 0x232400c867f00e6 0x48c030838b002e 0x1ad404181c30d1e)) (q (w 0x14b2019c64900de 0xcc03cc8c90262 0x18409740338106 0x1e432483d90066) (w 0x1bc04186b5002e 0x1863d187288067 0x1a7c23c81f10126 0x1b1c18c81e302f6))))) (q (q (q (q (w 0x612037c0330c2e 0x1e6017876d11b2 0x22037c22500de 0x17c44be88d9000e) (w 0x4bc189869f0af2 0x1ee019861702f6 0x6c2041c4790425 0x21ec03b80090112)) (q (w 0xdcc3564077843a 0x5b4252826101a6 0x15e4004808b0c4e 0x1dc33980130ace) (w 0x1ad41de85af0b3a 0x1e403d84790106 0x160c2e54077844a 0x15416282af08d6))) (q (q (w 0x46c151822d006a 0x121409881690c92 0xcc30b86730026 0x1ad4075822500f2) (w 0xe40c3403591b2 0x73443d86490246 0x14dc2d2874b006a 0x16ec2d785b10a9e)) (q (w 0x236435a897d077a 0xcc30b849300ee 0x1b34112807900f6 0x1ec03785d28067) (w 0xca01ac22500f2 0x1ab2019c0350be2 0x25445840359322 0x191c3398579059e)))) (q (q (q (w 0x124063403991da 0x166438d88510093 0xd402084a501e2 0x6401980390716) (w 0x7c0244033844a 0x10425285990e36 0x884365838d0d5a 0x82c15f401f8716)) (q (w 0x6741cb81bd05be 0xd5436386bd0d96 0xcc00f807a8073 0x1a3a00fc22500f2) (w 0x145200fc01f11ca 0x13f40f240338082 0x13a024c04102d6 0x13e02083831012))) (q (q (w 0x1b3202ac11d015d 0x87407a81750482 0x154324804f065e 0x6433f868f03da) (w 0x884365801f0cc2 0x15610b81630bae 0xf8c176406f846e 0x85c0ae85ef0982)) (q (w 0x1dc11c86cc80ef 0x192402a82210d96 0x11e4019405580de 0x1a7a02ac05500df) (w 0x1b1c013807783c6 0x1042f6828f042e 0x1ca2013c0550716 0x191c0bd830b008e)))))) (q (q (q (q (q (w 0x85c11080410f32 0x9c02a83a30716 0x11c0d986c6808f 0x88436580270d7a) (w 0x9e02a838b042e 0x1924060813b0041 0x4bc0e783d112fa 0x19ca023c6cd0082)) (q (w 0x11c4768647016e 0x17c421680270032 0x21c01f874e80ab 0x158c2b881e706b6) (w 0xdf400e80750786 0x11e434f817d02be 0x179c28a87990ce6 0x7c33080190cfe))) (q (q (w 0x1af421680270082 0x1b2c02a8393072e 0x30200ec5f10442 0x6400e801711ca) (w 0x20ba00ec42d004e 0x7d4003828b01e6 0xfc025869e807f 0x104017801703ea)) (q (w 0xe5c1c985848097 0x16fc36680470452 0x171421b842b0472 0x12c0ae81610ba2) (w 0x198400c867f02fa 0x10b401386cb003e 0x67435e87790d8e 0x99a02ac221003a)))) (q (q (q (w 0x10ac00883110072 0xe5c1c9874f0afa 0xdac36680470452 0x674363842d0d96) (w 0x5742f085d10b5e 0x1af43bc81610b8a 0xc440de82668023 0x2dc1cb83930d3e)) (q (w 0x174400884ef00be 0x1b2c00c815d0b5e 0x4635e87790d8e 0x67c30b802d0159) (w 0xe2c0318069101a 0x1a7c18884d703a2 0x7d41c2803f097e 0x19cc008802f002e))) (q (q (w 0x10400f866100aa 0x1b1c21680270d96 0x740ce86bd0ef2 0x107401c40118442) (w 0x178402f838b0092 0x5c096815d0ba2 0x4434780c10d6a 0x1af400e86c70ef2)) (q (w 0x7c3308019085a 0x4601382210d96 0x16bc12983ef012d 0x3b40a5401d82ba) (w 0x4f40108427009e 0xf4400e86b503ea 0xe5c040869f04ce 0x198400c867f0716))))) (q (q (q (q (w 0x8843658041003e 0x16bc3478011004e 0x102435a402d82ba 0x1c9c1d180630566) (w 0x1a7c24680810046 0xb40bd81e30616 0x1a3c008801f0cc2 0x218a011c1650ab2)) (q (w 0x46c24f816b087a 0x11c4be81f50042 0xc2c1e8874310be 0x198400c817b025e) (w 0x121c0138041003e 0x34c1c0402d8022 0x1ad40fa813d009e 0xe5c040869f003a))) (q (q (w 0x8c363802d0716 0x6433f81650ab2 0x884365801f0cc2 0x1bc3478011004e) (w 0x340768058803b 0x440138019003a 0x20ac247824c803b 0x3cc45686730e2a)) (q (w 0xbc006804b000a 0x1b1c00f86610a0a 0x44020801d0bda 0x1b32002c02703ea) (w 0x192411c869f00ae 0x3b40048037000e 0x17b4363801f01e6 0x140088041003a)))) (q (q (q (w 0x1fd41c58076803b 0x7d4002801d027a 0x9c02085ed0d8e 0x25c0b540058022) (w 0x15642c883d50122 0xc440b28397032a 0x1b1c34f811903c6 0x1435a80171142)) (q (w 0x88436580110bda 0x198400c867f0082 0x8dc3244005803e 0x39c35a81970023) (w 0x6433f80050d5a 0x25f200ec01f0cc2 0x16bc15280238486 0x7434788790aa2))) (q (q (w 0x1ab407381970c92 0x198400c867f000a 0x1ab44c886b5003e 0xbec356401d800a) (w 0x7b400f8661000a 0x9e00c867f0d1e 0x1984013811d130d 0x263a013c68f003e)) (q (w 0x13ac2b7871f0422 0x6433f868f03da 0x14356801f0cc2 0xa84140870a805b) (w 0xec0738471103a 0x1c7c2d082fb05e2 0x26440f684eb0ade 0x198400c867f0d1e))))))))) (q (q (q (q (q (q (q (w 0xf7c00286ad003e 0x9e01386cd005a 0x88436584c100fd 0x9c11c86cd0d5a) (w 0xf8c008402d800a 0x9c11c86cd005a 0xf8c43d8648804f 0xc2c3a1885e805b)) (q (w 0x1b3201bc5d311da 0xfe01680398486 0x1b2c3ef838d054d 0xf4401383c502ea) (w 0x19240d085550dce 0x1b3411c868f007e 0x1435680e7005a 0x7c33080190cfe))) (q (q (w 0xfe3ad869e805b 0xd2016c21d0059 0x144c0304035800a 0xfe132803e808f) (w 0x11c01f866d0d79 0x1c1c1b984cb00c6 0xa942d7859d0b76 0x6433f80e7005a)) (q (w 0x14356801f0cc2 0xbc0f38114807f 0x107c13581f302fa 0xfc339801306a6) (w 0x16242cd833704aa 0x46c05d85270002 0xdc41b9803b001e 0x15c42ce84cb0af6)))) (q (q (q (w 0xa942dd85af0e0e 0x19fc00286ad01ce 0xeb400f86610032 0xd4016801d004e) (w 0x9404781028003 0x1609e80a50182 0xaa408a84330db9 0xcbc1e680d3095a)) (q (w 0x85c21381430eb2 0x9841f082b0801f 0x3f409a83ff0c92 0xe0a009c3ad11fa) (w 0x2400ec34101ee 0x1a3c0f6800f0026 0x175c0b28591011e 0xf440af857102c6))) (q (q (w 0x3e18882170302 0x40c001801503ad 0xd0436e8261070e 0x46c1e683cb0552) (w 0x1b7c0b580630c2e 0x3c33080db0e22 0x6042ac859107a2 0xc44002821702ca)) (q (w 0x1e4c35e86c70d3e 0x19b42f384790922 0xe2c00c867f0a2a 0x18c448f8399072a) (w 0x179c36340058002 0x1a7c002800f83c6 0x88c18883568027 0x1a7c2f3866d0d8e))))) (q (q (q (q (w 0x5635680010c62 0x1b1c08485690809 0x19fc01785e703ce 0x384007801f8032) (w 0x4318867f0d5a 0x64003869f000a 0x9e24588b6804b 0x85c00f80d30279)) (q (w 0x1401386c703c6 0x9601280070d3e 0x85c00f80d30019 0x1b1c18881e306ca) (w 0x436583a7004e 0x94003869f000a 0x19d40a1850e803f 0xc0fa88b70642))) (q (q (w 0xc10b800e8007 0x400c839d056e 0x94003869f000a 0x1c0094003803e) (w 0x50400a8660801f 0x7c001800f0132 0xc441934003800e 0x1af4363869f04ca)) (q (w 0x145433685e70922 0x18c435680e1000a 0x3e00c867f0002 0x1244363896502f5) (w 0x1428a85e708f2 0x1ecc11881da8027 0x7d405b820d0142 0xbc10b80990516)))) (q (q (q (w 0x3e001800f0026 0x560bd885d037d 0x178410884f30089 0x4242b787370e3e) (w 0x1ab411c80e10d9a 0x6433f80010c62 0x83200fc02f03ce 0x22dc05b82730462)) (q (w 0x14145801f03ea 0xbc00786cb0006 0x672001c013042e 0x1a7c185844f0606) (w 0x17840e380bf0576 0x15bc39b85a10e3e 0x30435680e10212 0x3c36580050006))) (q (q (w 0x6433f80010c62 0x4c01781e7042e 0xe33686bd085a 0x1b1c002c1a902e9) (w 0x7c0f481e30d7a 0x104c07d891f0d5a 0x104434f80190002 0xc2078239046a)) (q (w 0x5fa007c2350666 0xa1405f82e905d6 0x7e015833a8027 0xec40f3872b130d) (w 0x1a3c009801f005e 0x247c330869f001e 0x103c20984110d5a 0x18c400c867f0006)))))) (q (q (q (q (q (w 0x5415640038002 0x1b1c00b86b5028e 0xa942b4804c801f 0x14c497893102ee) (w 0x6da009c2390482 0x4c36681b9089e 0x123c36386b509aa 0x78c07081e90d7a)) (q (w 0x18c43568003002e 0x4e00c867f0002 0x119c3478053035d 0xd9c24c81b50616) (w 0x3c00986cb055a 0x78c35e86c7091e 0xc00b82e303d2 0x431886ad01c2))) (q (q (w 0x1d62007c0190cfe 0x10643dd877300a2 0x443474013842a 0x4c33081a302de) (w 0x1c1c2ce819304c2 0x19fc1de85bb0b5e 0x1ad400086310032 0x4e356869f0006)) (q (w 0xc35a83b7130d 0x1b3407c80190cfe 0x3c34f86ad0026 0x1b341ec8986801f) (w 0x5c35a8147025e 0xc01140138006 0x18c04a8190802b 0x431880190cfe)))) (q (q (q (w 0xaf42c082cc8047 0x8c183830504ea 0x5415285bb0e0e 0x104001830b10ae) (w 0x1a7c2488013001e 0x62413b88c08027 0x10400c81e103be 0x16ec38380230922)) (q (w 0x3c00180130542 0x16c0c540138d3e 0x1984047868f0246 0x16ec38f8707044e) (w 0x4c32483d9054a 0x6433f869f0922 0x5c35a80010c62 0x179a009c00f0006))) (q (q (w 0x1b1c00780158082 0xc00b801303c6 0x7fc01c8648801f 0x1a7c08c831100e6) (w 0x247c00a86c70d6a 0x1d6c001800f0002 0x4007891f0082 0xe1c1a087a08007)) (q (w 0x3e00380410706 0x16ec009c7070411 0xab422a83bd1232 0x1ad400f85d311da) (w 0x1064208801b0cc2 0x1ab448f80e10a2a 0x18c400c867f0066 0x135400186730002))))) (q (q (q (q (w 0x4cc095872c802b 0x814197866103ca 0x185c18b805d0706 0xe2c1ca891f0732) (w 0x51c12383d703fe 0x144c17180010c62 0x1af40be84890d8e 0x16bc33f80030ce6)) (q (w 0x11e40af857102ba 0x6e00c8015091a 0x6e00d891d0d99 0xe2c48f805d001d) (w 0x73c3678648801f 0x1ad4007891d0d9a 0x40af85710036 0x123435e817d08f2))) (q (q (w 0x19fc0018673002a 0xf43dc400f8032 0x19fc06980e10d5a 0x1b3419580108037) (w 0x122415283d10052 0x6c08a856f0e3e 0x5c10b80070516 0x431885130132)) (q (w 0xc33986bd02fa 0x6400a848d0cfe 0x46007802f03ce 0x441c580a5123d) (w 0x26400b80070516 0x4007802f042e 0x26411a8834800f 0x1b1c1858716801f)))) (q (q (q (w 0x7a40f1817b0d7a 0x19fc356891f01c2 0x1a7c00086310032 0xc33980070ace) (w 0x185c03e81ca8023 0x192415680b90626 0x15640e28661046e 0x6433f855d02ca)) (q (w 0x1a7c26a80010c62 0xc33980070ace 0x5600780110082 0x10b435e878b0181) (w 0x1a3c00880190cfe 0x159c0af8571002a 0x3c0018673000e 0x8406984ba8037))) (q (q (w 0xfac00481430b72 0x99c1c583d1003a 0x63c36384050622 0x15c40e286610036) (w 0x57c2d785590b22 0x6433f815d02ca 0x159c34f80010c62 0x1040018673000e)) (q (w 0x54347800f0022 0xc4c0188616801f 0x5cc445864900e6 0x1ad400b80650cc2) (w 0x43188567001e 0xc33980070d3e 0x69430b4015906a 0xc2c18986c702ea))))))) (q (q (q (q (q (w 0xf640398267043e 0x1ad400b815d0b5e 0x1a7c0008567001e 0x6e0018673000e) (w 0xc4c05a80fd00d9 0x59c30b800900d6 0x5400d8649017a 0x59403285910cc2)) (q (w 0x3c35a80170022 0x18c4003869f0ace 0x1e00186730002 0x174c476823f0009) (w 0x19cc12186cd028e 0x1c365839b0006 0x1632480010c62 0x79c0b8802f0109))) (q (q (w 0x2606d80c504a2 0x23b40d4804302e9 0xc33981f90ba6 0x18c400386cb0736) (w 0x74c0ae400f8002 0x33c08882070a8a 0x19cc038854d0a86 0x1c365839b0006)) (q (w 0x18c400c867f01b6 0x19a008c1250002 0x42c11782a50016 0x151c29885af0226) (w 0x2e1cd85550aa2 0x3c26284c30021 0x3fc11286cd0762 0x19cc00481290016)))) (q (q (q (w 0x36c00386cb0006 0x18c400c867f0cc2 0xa5432482430002 0x17b447640098c92) (w 0x2e339815d0ba6 0x13040108137020d 0x1784152879507a2 0x8dc1d8800b0b5e)) (q (w 0x3740b482430d9a 0x1ad40048413026a 0xe6c00c8003000a 0x431880070d96) (w 0x6ac0c340058c92 0x14bc11c868f0242 0xa244b586cd0aea 0x6fc09781cf02c6))) (q (q (w 0xc339806f0306 0x1400386cb0736 0x38435680d701be 0x431880190cfe) (w 0xf6c0a283a88013 0x3416881f5085a 0x19840048217002e 0x34c07080db0d5a)) (q (w 0x431880190cfe 0xa4416388108013 0x11415d80cd0196 0x44c11782a50656) (w 0x152438f85e10222 0x79c084856f0e6e 0x2e1cd802f042e 0x114c264820102b1))))) (q (q (q (q (w 0x362c285c70bb6 0xa44150893f0225 0x4a006c00d0512 0x159c2f48213129e) (w 0xaec23c85d311da 0x5d40cc800d037e 0xc33984bf0fbe 0x1b2c004800b0736)) (q (w 0x19fc0008631000e 0x1ad41f083dd0032 0xf8c36683d107b2 0xdc205400d800a) (w 0xf8c366800d03f2 0x2c1cd80030ce6 0x1c36580050012 0x6433f80010c62))) (q (q (w 0x1ab41308152801b 0x5dc22781ad0896 0x1674373810b0576 0x16ec2d785b30ae2) (w 0xa9423c88ed0ace 0xc339800d025e 0x14004800b0736 0x431880070d96)) (q (w 0x1ab2006c0190cfe 0x15c40bc810b0376 0x23b42b385bb0b5e 0x19cc09782a50136) (w 0x24005839b0006 0x18c400386cb000a 0xa3c00c867f0002 0x53c0a84003801a)))) (q (q (w 0x15ac2a485750222 0x1a3a005c4bb0ade 0xf8c366800b0472 0x14004800d0006) (w 0x18c400386cb0736 0xc867f0002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h53 h59 h92 h94 h95 h96 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014703 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),(R u63 (R u48 Z2388 48) 63),Z3885⟩,⟨Z333,(R u34 Z1800 34),(R u63 Z2823 63),Z4046⟩,⟨Z558,Z2006,(R u63 Z3234 63),Z558⟩,⟨Z949,(R Z2217 u123 123),Z3633,Z949⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u92 Z1439 92) 96),(R u48 (R Z2458 u16 16) 48),Z3918⟩,⟨(R Z377 u16 16),(R u98 Z1839 98),(R (R Z2911 u88 88) u128 128),Z4110⟩,⟨Z626,Z2043,(R u63 (R u48 Z3272 48) 63),Z626⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2257,Z3722,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u94 Z1541 94) 96),Z2632,Z3949⟩,⟨(R u65 Z446 65),(R u34 Z1906 34),Z2966,Z4155⟩,⟨Z658,Z2103,Z3399,Z658⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2302,Z3774,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),Z1746,(R Z2696 u114 114),(R (R Z3976 u53 53) u117 117)⟩,⟨Z522,Z1955,(R (R Z3118 u123 123) u128 128),Z522⟩,⟨(R Z749 u16 16),(R u98 Z2151 98),Z3540,(R Z749 u16 16)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u48 Z2344 48),Z3858,(R (R Z1180 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1364 u28 28) u59 59),(R u63 Z2398 63),Z3897⟩,⟨Z340,(R u34 Z1811 34),(R u127 Z2840 127),Z4054⟩,⟨Z563,Z2010,(R u63 Z3240 63),Z563⟩,⟨Z961,(R Z2222 u123 123),Z3644,Z961⟩⟩,⟨⟨Z141,(R Z1471 u30 30),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3928⟩,⟨(R Z402 u88 88),Z1852,(R Z2933 u59 59),Z4114⟩,⟨Z632,Z2056,Z3321,Z632⟩,⟨Z1025,(R Z2274 u112 112),Z3739,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1566 63),(R Z2642 u123 123),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u65 Z452 65),(R u34 Z1918 34),(R Z2990 u50 50),(R (R Z4159 u53 53) u117 117)⟩,⟨Z664,(R Z2114 u97 97),Z3437,Z664⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2323 u125 125),Z3813,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z309,(R Z1768 u33 33),Z2767,Z4017⟩,⟨Z532,Z1964,(R u63 Z3136 63),Z532⟩,⟨(R (R Z773 u80 80) u95 95),(R u98 Z2160 98),Z3572,(R (R Z773 u80 80) u95 95)⟩,⟨Z1236,Z2363,Z3864,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 Z1370 92),(R u127 Z2422 127),Z3907⟩,⟨Z344,(R u34 Z1815 34),(R u127 Z2852 127),Z4061⟩,⟨(R (R Z588 u16 16) u28 28),(R u48 Z2019 48),(R u63 (R Z3247 u59 59) 63),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z965 u81 81),Z2233,Z3686,(R Z965 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1490,Z2594,(R (R Z3935 u53 53) u117 117)⟩,⟨Z406,(R (R Z1877 u33 33) u53 53),Z2948,Z4122⟩,⟨Z645,Z2065,Z3333,Z645⟩,⟨Z1052,Z2282,Z3759,Z1052⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1572 63),Z2652,Z3960⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1936 98),Z2997,Z4163⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z2122 34),Z3460,(R (R Z694 u16 16) u30 30)⟩,⟨Z1145,Z2329,Z3826,Z1145⟩⟩,⟨⟨Z317,Z1779,Z2794,Z4028⟩,⟨Z545,Z1979,Z3182,Z545⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2193 u59 59),Z3579,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1259 u17 17),Z2375,Z3874,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1426 92) 96),(R u127 Z2428 127),Z3914⟩,⟨Z348,(R u98 Z1829 98),Z2884,Z4103⟩,⟨(R Z613 u80 80),(R u48 Z2031 48),(R u63 Z3266 63),(R Z613 u80 80)⟩,⟨Z970,(R u48 Z2241 48),Z3697,Z970⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u94 Z1530 94) 96),(R Z2619 u59 59),Z3940⟩,⟨(R u1 Z421 1),Z1893,(R (R Z2961 u123 123) u125 125),Z4131⟩,⟨Z653,Z2091,Z3341,Z653⟩,⟨(R u18 Z1082 18),Z2295,Z3763,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1735 98),Z2680,Z3969⟩,⟨Z517,(R u98 Z1943 98),(R (R Z3093 u28 28) u59 59),Z4167⟩,⟨Z724,(R u34 Z2135 34),Z3465,Z724⟩,⟨Z1155,(R u48 Z2333 48),Z3837,Z1155⟩⟩,⟨⟨Z329,Z1792,Z2806,Z4038⟩,⟨Z554,Z1990,(R Z3201 u30 30),Z554⟩,⟨Z922,Z2200,Z3596,Z922⟩,⟨Z1280,(R Z2379 u112 112),Z3881,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R u63 (R u48 Z2390 48) 63),Z3886⟩,⟨Z334,(R u34 Z1801 34),(R u63 Z2824 63),Z4048⟩,⟨Z559,Z2007,(R u63 Z3236 63),Z559⟩,⟨Z950,(R Z2219 u123 123),Z3635,Z950⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R Z1444 u90 90) 92),(R u48 (R Z2459 u16 16) 48),Z3919⟩,⟨(R Z378 u16 16),(R u98 Z1840 98),Z2912,Z4111⟩,⟨Z628,Z2044,Z3317,Z628⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2258,Z3724,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u94 Z1542 94) 96),Z2636,Z3950⟩,⟨(R u65 Z447 65),(R u34 Z1910 34),Z2977,Z4156⟩,⟨Z659,Z2106,Z3412,Z659⟩,⟨(R u82 Z1108 82),Z2303,Z3784,(R u82 Z1108 82)⟩⟩,⟨⟨Z300,Z1751,(R Z2697 u114 114),Z3977⟩,⟨Z524,Z1958,(R u63 Z3125 63),Z524⟩,⟨Z750,(R u98 Z2152 98),Z3543,Z750⟩,⟨(R Z1181 u95 95),(R u48 Z2345 48),Z3860,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1366 u28 28) u59 59),(R u63 Z2401 63),Z3901⟩,⟨Z341,(R u34 Z1812 34),(R u127 Z2841 127),Z4055⟩,⟨Z564,Z2011,(R u63 Z3244 63),Z564⟩,⟨Z962,Z2223,Z3661,Z962⟩⟩,⟨⟨(R Z165 u2 2),Z1473,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3929⟩,⟨(R (R Z403 u80 80) u88 88),Z1854,(R Z2935 u59 59),Z4118⟩,⟨Z633,(R Z2058 u112 112),Z3323,Z633⟩,⟨Z1037,(R Z2275 u112 112),Z3741,Z1037⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1568 63),(R Z2645 u123 123),Z3957⟩,⟨Z471,(R u34 Z1922 34),(R Z2991 u50 50),(R (R Z4160 u53 53) u117 117)⟩,⟨Z665,(R Z2115 u97 97),Z3439,Z665⟩,⟨(R u82 Z1121 82),(R Z2325 u125 125),Z3816,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R Z1769 u33 33),(R (R Z2776 u50 50) u53 53),Z4018⟩,⟨Z539,Z1968,(R u63 Z3137 63),Z539⟩,⟨(R (R Z774 u80 80) u95 95),Z2170,Z3574,(R (R Z774 u80 80) u95 95)⟩,⟨Z1247,Z2364,Z3866,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u92 Z1375 92),(R u127 Z2424 127),Z3908⟩,⟨Z345,(R u98 Z1826 98),Z2859,Z4062⟩,⟨(R (R Z590 u16 16) u28 28),(R u48 Z2020 48),(R u127 Z3260 127),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z966 u81 81),(R u48 Z2235 48),Z3688,(R Z966 u81 81)⟩⟩,⟨⟨Z194,(R (R Z1499 u95 95) u125 125),Z2610,Z3936⟩,⟨(R u1 Z408 1),Z1880,Z2958,Z4123⟩,⟨Z646,Z2076,Z3335,Z646⟩,⟨Z1063,Z2283,Z3760,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1573 63),(R Z2670 u50 50),Z3963⟩,⟨Z512,(R u98 Z1937 98),(R (R Z3017 u90 90) u114 114),Z4164⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z2125 34),Z3462,(R (R Z695 u16 16) u30 30)⟩,⟨Z1148,(R u48 Z2330 48),Z3829,Z1148⟩⟩,⟨⟨Z318,Z1780,Z2795,(R (R Z4029 u53 53) u117 117)⟩,⟨Z547,Z1982,Z3183,Z547⟩,⟨(R u82 Z906 82),(R Z2195 u59 59),Z3589,(R u82 Z906 82)⟩,⟨(R Z1260 u17 17),(R Z2376 u112 112),Z3875,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1427 92) 96),(R Z2430 u112 112),Z3915⟩,⟨Z349,(R u98 Z1836 98),(R (R Z2907 u88 88) u128 128),Z4104⟩,⟨Z618,Z2034,(R u63 (R u48 Z3267 48) 63),Z618⟩,⟨(R u18 Z973 18),(R u48 Z2242 48),Z3703,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u94 Z1534 94),(R Z2620 u59 59),Z3943⟩,⟨(R u1 Z424 1),(R (R Z1901 u97 97) u117 117),(R Z2962 u123 123),Z4132⟩,⟨Z654,Z2093,Z3351,Z654⟩,⟨(R u18 Z1083 18),Z2297,Z3764,(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R u98 Z1736 98),Z2682,Z3970⟩,⟨Z518,(R u98 Z1948 98),(R (R Z3094 u28 28) u59 59),Z518⟩,⟨Z735,(R u34 Z2137 34),Z3467,Z735⟩,⟨(R (R Z1176 u88 88) u95 95),Z2339,Z3848,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z330,(R Z1794 u97 97),(R u63 Z2811 63),Z4039⟩,⟨Z555,Z1996,(R u94 Z3222 94),Z555⟩,⟨Z934,Z2205,Z3613,Z934⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2381 u112 112),Z3882,(R (R Z1282 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),(R u63 (R u48 Z2392 48) 63),Z3895⟩,⟨Z335,(R u34 Z1803 34),(R u63 Z2826 63),Z4049⟩,⟨Z561,Z2008,(R u63 Z3238 63),Z561⟩,⟨Z953,(R Z2220 u123 123),Z3639,Z953⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R u48 (R Z2460 u16 16) 48),Z3923⟩,⟨(R (R Z400 u80 80) u88 88),(R u98 Z1841 98),Z2919,Z4112⟩,⟨Z630,Z2047,Z3318,Z630⟩,⟨(R u82 Z1012 82),Z2259,Z3733,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u94 Z1546 94),Z2639,Z3951⟩,⟨(R u65 Z449 65),(R u34 Z1911 34),Z2978,Z4157⟩,⟨Z660,Z2109,Z3432,Z660⟩,⟨(R u82 Z1109 82),Z2309,Z3787,(R u82 Z1109 82)⟩⟩,⟨⟨Z302,Z1763,(R Z2699 u114 114),Z3979⟩,⟨Z529,Z1961,(R u63 Z3127 63),Z529⟩,⟨Z761,(R u98 Z2154 98),Z3560,Z761⟩,⟨Z1192,Z2361,Z3861,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1367 u59 59),(R u63 Z2402 63),Z3902⟩,⟨Z342,(R u34 Z1813 34),(R u127 Z2849 127),Z4059⟩,⟨Z565,(R u48 Z2013 48),(R u63 Z3245 63),Z565⟩,⟨Z963,(R u48 Z2229 48),Z3668,Z963⟩⟩,⟨⟨Z185,(R u94 Z1479 94),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3930⟩,⟨(R (R Z404 u80 80) u88 88),Z1867,(R Z2938 u59 59),(R (R Z4119 u53 53) u117 117)⟩,⟨Z634,(R Z2063 u112 112),Z3325,Z634⟩,⟨(R (R Z1046 u17 17) u53 53),Z2276,Z3756,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1569 63),(R Z2646 u123 123),Z3958⟩,⟨Z472,(R u34 Z1924 34),Z2992,(R (R Z4161 u53 53) u117 117)⟩,⟨Z669,(R Z2116 u97 97),Z3456,Z669⟩,⟨Z1129,(R Z2326 u125 125),Z3817,Z1129⟩⟩,⟨⟨Z314,Z1777,(R (R Z2778 u50 50) u53 53),Z4022⟩,⟨Z542,Z1974,(R u63 Z3140 63),Z542⟩,⟨(R (R Z775 u80 80) u95 95),Z2174,Z3575,(R (R Z775 u80 80) u95 95)⟩,⟨Z1248,Z2365,Z3868,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1393 u95 95) u123 123),(R u127 Z2425 127),Z3912⟩,⟨Z346,(R u98 Z1827 98),Z2880,Z4063⟩,⟨Z593,Z2021,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z593⟩,⟨(R Z967 u81 81),(R u48 Z2236 48),Z3690,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 (R u94 Z1528 94) 96),(R Z2615 u59 59),Z3938⟩,⟨(R u1 Z411 1),Z1882,(R (R Z2959 u123 123) u125 125),(R (R Z4128 u53 53) u117 117)⟩,⟨Z648,(R Z2088 u33 33),Z3337,Z648⟩,⟨(R (R Z1072 u81 81) u117 117),Z2285,Z3761,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z249,(R u34 Z1720 34),Z2678,Z3964⟩,⟨Z513,(R u98 Z1938 98),Z3071,Z4165⟩,⟨(R u94 Z707 94),(R u34 Z2128 34),Z3463,(R u94 Z707 94)⟩,⟨Z1153,(R u48 Z2331 48),Z3830,Z1153⟩⟩,⟨⟨Z320,Z1789,(R (R Z2802 u114 114) u117 117),Z4030⟩,⟨Z550,Z1983,Z3194,Z550⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R Z2196 u59 59),Z3591,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨Z1274,(R Z2377 u112 112),Z3879,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u92 Z1437 92) 96),(R u48 Z2446 48),Z3916⟩,⟨Z352,(R u98 Z1837 98),(R (R Z2909 u88 88) u128 128),Z4108⟩,⟨Z621,Z2040,(R u63 Z3269 63),Z621⟩,⟨(R u92 (R u82 Z998 82) 92),Z2252,Z3716,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),(R u94 Z1535 94),Z2623,Z3944⟩,⟨(R u1 Z426 1),(R (R Z1903 u97 97) u117 117),(R (R Z2964 u123 123) u125 125),(R (R Z4153 u53 53) u117 117)⟩,⟨Z656,Z2096,Z3375,Z656⟩,⟨(R u18 Z1089 18),Z2299,Z3765,(R u18 Z1089 18)⟩⟩,⟨⟨Z276,(R u98 Z1739 98),Z2690,Z3971⟩,⟨Z519,(R u98 Z1949 98),(R (R Z3096 u28 28) u59 59),Z519⟩,⟨(R Z747 u16 16),(R u98 Z2145 98),Z3488,(R Z747 u16 16)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u48 Z2342 48),Z3849,(R (R Z1177 u88 88) u95 95)⟩⟩,⟨⟨Z331,(R Z1795 u97 97),(R u63 Z2814 63),Z4040⟩,⟨Z556,Z2003,(R (R Z3224 u125 125) u128 128),Z556⟩,⟨Z935,Z2207,Z3620,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),Z2382,Z3883,(R (R Z1285 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u28 28) u59 59),(R u63 Z2396 63),Z3896⟩,⟨Z336,(R u34 Z1810 34),(R u127 Z2837 127),Z4053⟩,⟨Z562,Z2009,(R u63 Z3239 63),Z562⟩,⟨Z960,(R Z2221 u123 123),Z3641,Z960⟩⟩,⟨⟨Z139,(R Z1470 u30 30),Z2488,Z3924⟩,⟨(R Z401 u80 80),Z1850,Z2922,Z4113⟩,⟨Z631,Z2053,Z3319,Z631⟩,⟨Z1023,(R Z2272 u112 112),Z3735,Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R Z1551 u90 90) 94),(R Z2641 u123 123),Z3955⟩,⟨(R u65 Z450 65),(R u34 Z1916 34),(R Z2989 u50 50),(R (R Z4158 u53 53) u117 117)⟩,⟨Z663,(R Z2112 u97 97),Z3434,Z663⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2320,Z3799,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z308,Z1764,Z2753,Z3980⟩,⟨Z531,Z1962,(R u63 Z3128 63),Z531⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2157 98),Z3561,(R (R Z771 u80 80) u95 95)⟩,⟨Z1235,Z2362,Z3863,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 Z1369 92),(R u127 Z2420 127),Z3906⟩,⟨Z343,(R u34 Z1814 34),(R u127 Z2850 127),(R (R Z4060 u53 53) u117 117)⟩,⟨Z574,(R u48 Z2016 48),(R u63 Z3246 63),Z574⟩,⟨(R Z964 u81 81),(R u48 Z2230 48),Z3680,(R Z964 u81 81)⟩⟩,⟨⟨Z186,(R u94 Z1481 94),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3934⟩,⟨(R (R Z405 u80 80) u88 88),(R (R Z1875 u33 33) u53 53),Z2947,Z4120⟩,⟨Z637,Z2064,Z3327,Z637⟩,⟨Z1051,Z2281,Z3758,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1571 63),Z2647,Z3959⟩,⟨(R Z484 u2 2),(R u98 Z1932 98),Z2994,Z4162⟩,⟨Z678,(R u34 Z2119 34),Z3458,Z678⟩,⟨Z1141,(R Z2328 u125 125),Z3823,Z1141⟩⟩,⟨⟨Z315,Z1778,Z2793,Z4024⟩,⟨Z543,Z1977,Z3177,Z543⟩,⟨(R Z776 u95 95),(R Z2191 u59 59),Z3578,(R Z776 u95 95)⟩,⟨Z1251,Z2374,Z3873,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 (R u92 Z1425 92) 96),(R u127 Z2427 127),(R (R Z3913 u53 53) u117 117)⟩,⟨Z347,(R u98 Z1828 98),Z2883,Z4064⟩,⟨(R u92 Z599 92),(R u48 Z2025 48),(R u63 Z3265 63),(R u92 Z599 92)⟩,⟨(R Z969 u81 81),(R u48 Z2240 48),Z3691,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 (R u94 Z1529 94) 96),(R Z2616 u59 59),Z3939⟩,⟨(R u1 Z414 1),Z1887,(R (R Z2960 u123 123) u125 125),Z4129⟩,⟨Z651,(R Z2089 u33 33),Z3339,Z651⟩,⟨(R (R Z1074 u81 81) u117 117),Z2286,Z3762,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z262,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,Z3965⟩,⟨Z515,(R u98 Z1942 98),(R Z3092 u59 59),Z4166⟩,⟨(R Z719 u80 80),(R u34 Z2134 34),Z3464,(R Z719 u80 80)⟩,⟨Z1154,(R u48 Z2332 48),Z3835,Z1154⟩⟩,⟨⟨Z328,Z1790,(R (R Z2804 u114 114) u117 117),Z4034⟩,⟨Z551,Z1987,(R Z3200 u30 30),Z551⟩,⟨Z917,Z2197,Z3595,Z917⟩,⟨Z1277,(R Z2378 u112 112),Z3880,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1438 92) 96),(R u48 Z2456 48),Z3917⟩,⟨Z353,(R u98 Z1838 98),(R (R Z2910 u88 88) u128 128),(R (R Z4109 u53 53) u117 117)⟩,⟨Z622,Z2041,(R u63 (R u48 Z3270 48) 63),Z622⟩,⟨(R u82 Z1000 82),Z2253,Z3719,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1540 94) 96),Z2630,Z3945⟩,⟨(R u65 Z443 65),(R (R Z1904 u97 97) u117 117),Z2965,Z4154⟩,⟨Z657,Z2102,Z3395,Z657⟩,⟨(R u18 Z1095 18),Z2300,Z3773,(R u18 Z1095 18)⟩⟩,⟨⟨Z287,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3975⟩,⟨Z520,(R u98 Z1950 98),(R u92 Z3112 92),Z520⟩,⟨(R Z748 u16 16),(R u98 Z2148 98),Z3525,(R Z748 u16 16)⟩,⟨(R (R Z1179 u88 88) u95 95),(R u48 Z2343 48),Z3854,(R (R Z1179 u88 88) u95 95)⟩⟩,⟨⟨Z332,(R Z1796 u97 97),(R u63 Z2815 63),(R (R Z4045 u53 53) u117 117)⟩,⟨Z557,Z2005,(R u63 Z3232 63),Z557⟩,⟨Z948,Z2211,Z3632,Z948⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 (R u48 Z2385 48) 63),Z3884,(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
