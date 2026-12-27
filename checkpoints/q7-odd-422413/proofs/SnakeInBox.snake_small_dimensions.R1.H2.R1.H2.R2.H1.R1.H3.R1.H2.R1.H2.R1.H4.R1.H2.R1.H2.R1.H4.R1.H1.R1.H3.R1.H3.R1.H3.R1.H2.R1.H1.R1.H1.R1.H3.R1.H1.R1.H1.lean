import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2261100 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279021593) (lf 136905372803241) (lf 3473789)) (node (lf 5570224147) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 16643981340)) (node (lf 30239724199943) (lf 132505178579089) (lf 8658034785) (lf 827450)) (node (lf 11879702671) (lf 1843413) (lf 3408207) (lf 16643981413))) (node (node (lf 11208351879) (lf 1414164371881812018) (lf 62129722712141) (lf 9664151568)) (node (lf 118207768879239) (lf 14564335817) (lf 66528305913909) (lf 1876003)) (node (lf 7046766631) (lf 12544308436063486623764) (lf 3522833) (lf 1876163)) (node (lf 16174686377) (lf 106390194929471083827036192) (lf 3440993) (lf 136355683172466))) (node (node (lf 5033517067) (lf 12617973936) (lf 1974479) (lf 10939990040)) (node (lf 1279055281669775380) (lf 1941709) (lf 13872528070710125199416) (lf 11677491246)) (node (lf 32438747504683) (lf 118761685827734) (lf 3440943) (lf 15369617486)) (node (lf 4094107701) (lf 958565) (lf 3457387) (lf 4094107701))) (node (node (lf 13892722831) (lf 1679555) (lf 70926083956785) (lf 286748)) (node (lf 1859747) (lf 62128917192783) (lf 14020102025498824900668) (lf 113261912113206)) (node (lf 12685025453) (lf 123709622509769) (lf 3522875) (lf 15033213024)) (node (lf 11437260579666835947542) (lf 128108608413863) (lf 3178869) (lf 11437260579666835947542)))) (node (node (node (lf 1105927) (lf 12416639145) (lf 9150666052578913616040) (lf 3383707)) (node (lf 46731190542357) (lf 118211393151111) (lf 134156727894194) (lf 12215148598)) (node (lf 88858040197222780681601030) (lf 132506252353681) (lf 3195139) (lf 16107044922)) (node (lf 26941189333009) (lf 2072781) (lf 3539279) (lf 128658296356966))) (node (node (lf 13356032135) (lf 68723570860085) (lf 68727060930637) (lf 117657408552976)) (node (lf 118209782145159) (lf 14564270217) (lf 136905641320629) (lf 15436374118)) (node (lf 89464347826477860678582280) (lf 2007253) (lf 3195173) (lf 15705071722)) (node (lf 32439284441139) (lf 63229100089443) (lf 3539297) (lf 32439284441139))) (node (node (lf 13691617421) (lf 1507504) (lf 1925295) (lf 10201096216)) (node (lf 18143888220177) (lf 43435743043599) (lf 136905641238713) (lf 123156980039726)) (node (lf 58827831861259) (lf 53332287348809) (lf 3162419) (lf 133054732320846)) (node (lf 12685058227) (lf 2007269) (lf 3285391) (lf 12685058227))) (node (node (lf 927837190414786694) (lf 1876169) (lf 13577380161131920359472) (lf 475164)) (node (lf 1482915) (lf 62127843418129) (lf 139104664527037) (lf 15369420854)) (node (lf 15906349229) (lf 119311441666201) (lf 3195205) (lf 131956428636256)) (node (lf 101717107859607) (lf 66528037642343) (lf 3375481) (lf 101717107859607)))) (node (node (node (lf 4764917767) (lf 16711622837) (lf 1630362445917470794) (lf 3506559)) (node (lf 47830433718291) (lf 8486466154191170060422) (lf 2007157) (lf 1335363)) (node (lf 127005875314855) (lf 47834460741651) (lf 3350935) (lf 13825065027)) (node (lf 97318524526737) (lf 6510338135) (lf 3424597) (lf 138553901154406))) (node (node (lf 92919001325703) (lf 68723570745373) (lf 139104127639757) (lf 126453501706256)) (node (lf 48929945346057) (lf 12175202411205714526218) (lf 9150688575524852891828) (lf 16107462768)) (node (lf 12416589993) (lf 12617996333166656897094) (lf 3326245) (lf 16241942642)) (node (lf 63225878470707) (lf 133606435250403) (lf 3342691) (lf 63225878470707))) (node (node (lf 43431850270727) (lf 614467) (lf 1080992568866095278) (lf 123155503644696)) (node (lf 1335331) (lf 14027448519) (lf 136905574121656) (lf 128654538260526)) (node (lf 3288703019) (lf 66526426882073) (lf 3473719) (lf 14362124374)) (node (lf 12416622741) (lf 1612345848116297798) (lf 3457393) (lf 12416622741))) (node (node (lf 97316511015049) (lf 1026937276964864194) (lf 132507057856721) (lf 14362001436)) (node (lf 1482925) (lf 123709085573325) (lf 1056863) (lf 133053121708086)) (node (lf 34637770743847) (lf 136903762026649) (lf 3162439) (lf 15435874405)) (node (lf 101167352135830) (lf 66527500754985) (lf 3473785) (lf 101167352135830)))) (node (node (node (lf 10134560903) (lf 9150418326558640242840) (lf 15906726115) (lf 9663963152)) (node (lf 10256777027746147745798) (lf 14027399367) (lf 68727329415253) (lf 14362001443)) (node (lf 8486285992611741450374) (lf 12470512450370236071954) (lf 3547567) (lf 15033172035)) (node (lf 11879686289) (lf 12987084341976450662480) (lf 3539287) (lf 138554169589866))) (node (node (lf 900812294115631238) (lf 4228341815) (lf 9298226494919463764140) (lf 136349106503696)) (node (lf 972861642219094152) (lf 7315497035) (lf 66528306077785) (lf 16912449571)) (node (lf 15637881001) (lf 119311441649815) (lf 3326247) (lf 16913031292)) (node (lf 100067639189666) (lf 1876069) (lf 3506535) (lf 100067639189666))) (node (node (lf 9961593089371192508422) (lf 1859779) (lf 62129722695729) (lf 131951596797976)) (node (lf 811043) (lf 53331750412365) (lf 2072701) (lf 138550143057966)) (node (lf 7315267629) (lf 66526426767385) (lf 3391803) (lf 131955757547606)) (node (lf 1499191) (lf 15638257891) (lf 3359091) (lf 1499191))) (node (node (lf 936828446616682632) (lf 56630687948871) (lf 64329148424243) (lf 15435874332)) (node (lf 1368103) (lf 132506252353743) (lf 8658067577) (lf 1597498)) (node (lf 11142112670088899674126) (lf 136903761928345) (lf 3195211) (lf 16107044965)) (node (lf 31339772813337) (lf 136905372803303) (lf 3375485) (lf 31339772813337))))) (node (node (node (node (lf 1335431) (lf 11511308765289616048152) (lf 136904835670185) (lf 3506557)) (node (lf 15944596496403) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 16912449564)) (node (lf 56628540203047) (lf 132506252353737) (lf 8657969249) (lf 1876026)) (node (lf 792729753094504590) (lf 1843405) (lf 3440975) (lf 16644874360))) (node (node (lf 13355835527) (lf 1414164371881812010) (lf 62129722712109) (lf 9664225296)) (node (lf 12282159239) (lf 15638077641) (lf 112434676557187076642734132) (lf 1335397)) (node (lf 3825606697) (lf 1777877) (lf 3293463) (lf 15435874371)) (node (lf 16174686353) (lf 15101272273) (lf 3473761) (lf 138554706460786))) (node (node (lf 15944059559947) (lf 12617973936) (lf 1974447) (lf 95667712540696)) (node (lf 1279055281669775372) (lf 1679501) (lf 13872528070710125068344) (lf 13087653934)) (node (lf 58827831877675) (lf 14430027926) (lf 3457327) (lf 126457662455886)) (node (lf 3825639445) (lf 1876195) (lf 3178861) (lf 3825639445))) (node (node (lf 11745222791) (lf 1745091) (lf 13577380161132188991568) (lf 1335324)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 1711438235534524476) (lf 117659958689846)) (node (lf 11879686285) (lf 136904298930391) (lf 3350935) (lf 15369764960)) (node (lf 11437260579666835849238) (lf 15504007335) (lf 3309941) (lf 11437260579666835849238)))) (node (node (node (lf 1543626759) (lf 12416639129) (lf 1925227) (lf 3408255)) (node (lf 14228553877) (lf 127008023044231) (lf 16376553650) (lf 475171)) (node (lf 88859811120682653817520134) (lf 8265082710607389065360) (lf 3293443) (lf 16241279034)) (node (lf 62125695688745) (lf 16980386005) (lf 3162451) (lf 131956831289446))) (node (node (lf 7305658333200028598407) (lf 68723570860077) (lf 68727060930605) (lf 123154966773776)) (node (lf 963870386017198214) (lf 15638012041) (lf 139104664576181) (lf 15704342563)) (node (lf 11879653543) (lf 1745045) (lf 3227941) (lf 16107044931)) (node (lf 63225878454323) (lf 106993846205060452603936802) (lf 3162467) (lf 63225878454323))) (node (node (lf 1171471) (lf 12617973936) (lf 1892559) (lf 13087473688)) (node (lf 53328528777241) (lf 12322848423588720623686) (lf 136905641107641) (lf 11677769774)) (node (lf 95669055742114) (lf 66526963769431) (lf 3359031) (lf 136353267253326)) (node (lf 12148170901) (lf 1892455) (lf 3375473) (lf 12148170901))) (node (node (lf 26939175854093) (lf 1745101) (lf 16175177961) (lf 548892)) (node (lf 1417385) (lf 62128917192777) (lf 16980549821) (lf 126456051843126)) (node (lf 1433647) (lf 136903762043033) (lf 3227973) (lf 133055940280416)) (node (lf 100617327796375) (lf 62129454243913) (lf 3408249) (lf 100617327796375)))) (node (node (node (lf 4765048839) (lf 12416524441) (lf 1630362445917470762) (lf 3539327)) (node (lf 47832447000599) (lf 1646665) (lf 68727597867123) (lf 1597603)) (node (lf 100617059360903) (lf 63227623530515) (lf 3416479) (lf 13826023502)) (node (lf 11879702697) (lf 6510338127) (lf 3359063) (lf 131957099724906))) (node (node (lf 110511187370119) (lf 16980091061) (lf 139104127639725) (lf 128652524994576)) (node (lf 48932092846103) (lf 12175328511995280900106) (lf 9298262528114529304756) (lf 16241279011)) (node (lf 11879653513) (lf 12617996333166656897046) (lf 3162407) (lf 16643981379)) (node (lf 63225878437907) (lf 8634112179769926238370) (lf 3359079) (lf 63225878437907))) (node (node (lf 43433863553039) (lf 680003) (lf 1974385) (lf 15369175064)) (node (lf 319523) (lf 13893165199) (lf 136905573990584) (lf 131953073193006)) (node (lf 4094009387) (lf 66526963769429) (lf 3522871) (lf 15369683030)) (node (lf 16443187381) (lf 1612345848116297766) (lf 3482023) (lf 16443187381))) (node (node (lf 114908697059465) (lf 1630279) (lf 1085497268139327664) (lf 15033171996)) (node (lf 1876141) (lf 114912858316945) (lf 1056831) (lf 136351656640566)) (node (lf 25841409253391) (lf 136904298930377) (lf 3211591) (lf 15436914790)) (node (lf 101167352037526) (lf 66528037642313) (lf 3506553) (lf 101167352037526)))) (node (node (node (lf 11208302727) (lf 34638710399019) (lf 129758144512170) (lf 10939924496)) (node (lf 10268893319) (lf 14564270279) (lf 68727329415221) (lf 14362632278)) (node (lf 8486322021408760414342) (lf 1744981) (lf 3383707) (lf 15033983072)) (node (lf 16174686381) (lf 12986944728738332016672) (lf 3318163) (lf 133057014022256))) (node (node (lf 900812294652502150) (lf 4228341807) (lf 9298240007367613317292) (lf 138548129792016)) (node (lf 972878684850667668) (lf 1712333) (lf 66528306077753) (lf 16912769148)) (node (lf 15637749897) (lf 14497276102) (lf 3522857) (lf 117661569302606)) (node (lf 1089971177462849698) (lf 827491) (lf 3309929) (lf 1089971177462849698))) (node (node (lf 9731956871) (lf 696397) (lf 70926084186193) (lf 133051108442136)) (node (lf 1368227) (lf 62127843434573) (lf 70926889558125) (lf 12214288438)) (node (lf 7315365933) (lf 123709622509781) (lf 3440955) (lf 133055269191766)) (node (lf 34638441930803) (lf 128108608643239) (lf 3391859) (lf 34638441930803))) (node (node (lf 936845489248256140) (lf 47834057990151) (lf 63228563054643) (lf 15704342556)) (node (lf 30239724216359) (lf 123709085573265) (lf 8658067569) (lf 13825065018)) (node (lf 11142112670088899641358) (lf 8265118743802991411352) (lf 3244363) (lf 16108003440)) (node (lf 66524279136309) (lf 136904835915977) (lf 3391869) (lf 66524279136309))))) (node (node (node (node (lf 1597575) (lf 12416639157) (lf 8855486620552901755048) (lf 3539325)) (node (lf 46731190509587) (lf 118211393167559) (lf 134706483716275) (lf 11677319203)) (node (lf 56628003266567) (lf 123709085524113) (lf 3162371) (lf 15435874362)) (node (lf 1450033) (lf 2072801) (lf 3457359) (lf 16912449637))) (node (node (lf 11208417415) (lf 1414164371814629418) (lf 68726792478797) (lf 13087408144)) (node (lf 14429642887) (lf 14027399305) (lf 139104933028083) (lf 1876131)) (node (lf 7046832169) (lf 16443449557) (lf 3522845) (lf 15436636262)) (node (lf 8855234388183685070992) (lf 15101264080) (lf 3490145) (lf 138555109113976))) (node (node (lf 24740957921293) (lf 1540280) (lf 1925351) (lf 100065759117336)) (node (lf 1237135) (lf 1695823) (lf 13872528070709319761976) (lf 113261375242286)) (node (lf 32438747488267) (lf 1777753) (lf 3506479) (lf 128656685744206)) (node (lf 7852236853) (lf 1908965) (lf 3244397) (lf 7852236853))) (node (node (lf 13892706439) (lf 1679561) (lf 13577380161132188991536) (lf 11677319196)) (node (lf 1384611) (lf 62127843434513) (lf 1711438235534458940) (lf 123157516910646)) (node (lf 15906250925) (lf 123709622509721) (lf 3547567) (lf 126458870415456)) (node (lf 11437260579116744491030) (lf 1044962122311188646) (lf 3342709) (lf 11437260579116744491030)))) (node (node (node (lf 2617368583) (lf 16711622839) (lf 59930565173291) (lf 3441023)) (node (lf 1237015) (lf 7896134315035445444742) (lf 134156727894194) (lf 1335354)) (node (lf 100617059377319) (lf 8855378520966094717072) (lf 3318163) (lf 16643981370)) (node (lf 62125695688721) (lf 16980385997) (lf 3293523) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 68723570860061) (lf 110016824868412175078228012) (lf 9664503824)) (node (lf 1253401) (lf 58829174317131) (lf 139104933028053) (lf 15704809578)) (node (lf 12416524455) (lf 1761367) (lf 3260709) (lf 16107724912)) (node (lf 63225475784723) (lf 106994141352965631956762658) (lf 3228003) (lf 63225475784723))) (node (node (lf 25839664226315) (lf 1597507) (lf 1892527) (lf 113259898847256)) (node (lf 53328528777233) (lf 12322848423588720623630) (lf 136904835801273) (lf 15369355310)) (node (lf 128654404575394) (lf 53332287348761) (lf 3408183) (lf 138552290541646)) (node (lf 16443154611) (lf 57731273482279) (lf 3408241) (lf 16443154611))) (node (node (lf 44533509398537) (lf 1876173) (lf 16175145169) (lf 1597468)) (node (lf 1482921) (lf 62127843385361) (lf 16980484285) (lf 128655075131446)) (node (lf 26941189349391) (lf 136904298930389) (lf 3293509) (lf 136354475212896)) (node (lf 828762948696850582) (lf 62129454243881) (lf 3424633) (lf 828762948696850582)))) (node (node (node (lf 79187223900077411688054791) (lf 16711622825) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 47832446984211) (lf 7047028807) (lf 66528306159701) (lf 13825064995)) (node (lf 127005875364007) (lf 63227757748243) (lf 3449251) (lf 14362001475)) (node (lf 11879702673) (lf 6376054863) (lf 3424599) (lf 133056611369066))) (node (node (lf 110511187435657) (lf 16980091053) (lf 139104396091565) (lf 131951059927056)) (node (lf 119309428007063) (lf 1679437) (lf 9298276040562678857908) (lf 16241680498)) (node (lf 15637815465) (lf 12617996333166656798742) (lf 3211559) (lf 16644595832)) (node (lf 92484965266054652776169490) (lf 8929260084949279064226) (lf 3424615) (lf 92484965266054652776169490))) (node (node (lf 43433863536651) (lf 811075) (lf 70926084186217) (lf 126454038577176)) (node (lf 352291) (lf 114363102445710) (lf 136904768684216) (lf 133052584837166)) (node (lf 7315234859) (lf 66526963769417) (lf 3277113) (lf 126458199326806)) (node (lf 12685058197) (lf 1612345848116068390) (lf 3506545) (lf 12685058197))) (node (node (lf 114910844559497) (lf 47834058006599) (lf 1990771) (lf 827420)) (node (lf 1876149) (lf 123709085573321) (lf 778303) (lf 138550679928886)) (node (lf 11142112670088899674150) (lf 123709622395033) (lf 3293511) (lf 15704342629)) (node (lf 100617260679318) (lf 66528037642281) (lf 3187075) (lf 100617260679318)))) (node (node (node (lf 13355786375) (lf 33539064487979) (lf 1941613) (lf 95667175669776)) (node (lf 12282175639) (lf 15638012103) (lf 68727597867093) (lf 15033172003)) (node (lf 1384489) (lf 5973385299) (lf 3522823) (lf 1876035)) (node (lf 132503030833297) (lf 12987084341976450662432) (lf 3375457) (lf 136355548954736))) (node (node (lf 2885804043) (lf 4228309039) (lf 1974507) (lf 10200776728)) (node (lf 972878684850667656) (lf 15906513101) (lf 66527500640313) (lf 100067235512366)) (node (lf 8560118009301034123400) (lf 118761685827734) (lf 3359023) (lf 123159127523406)) (node (lf 133052988022946) (lf 860261) (lf 3359083) (lf 133052988022946))) (node (node (lf 96216999387271) (lf 11953940565911115726914) (lf 62129722499121) (lf 136349643374616)) (node (lf 1400995) (lf 44535523155985) (lf 70926889492541) (lf 12214362166)) (node (lf 11879686315) (lf 136903762043093) (lf 3473723) (lf 136353804124246)) (node (lf 31339772796967) (lf 15638257863) (lf 3424627) (lf 31339772796967))) (node (node (lf 936845489248256136) (lf 56630151012359) (lf 1666395641519816786) (lf 16107044892)) (node (lf 56628003282983) (lf 132506252353741) (lf 8658067553) (lf 14362001466)) (node (lf 11142112669538808283150) (lf 9150562459341049888920) (lf 3342667) (lf 16241279077)) (node (lf 66524279136297) (lf 136904835915945) (lf 3416479) (lf 66524279136297))))) (node (node (node (node (lf 13020446854) (lf 136901614297269) (lf 9150634525732254580904) (lf 3359103)) (node (lf 29139004497941) (lf 127008023060679) (lf 16376553698) (lf 11678277678)) (node (lf 56628540137479) (lf 132505178546321) (lf 3187075) (lf 15704342586)) (node (lf 26941189365777) (lf 2072789) (lf 3490127) (lf 16913309820))) (node (node (lf 13355901063) (lf 1548349) (lf 68726792478765) (lf 113259361976336)) (node (lf 14429905047) (lf 15638143177) (lf 136905641320661) (lf 15435874339)) (node (lf 7046897705) (lf 14564368533) (lf 3178789) (lf 15704342595)) (node (lf 1466419) (lf 1859683) (lf 3514795) (lf 1466419))) (node (node (lf 42333143965709) (lf 1540272) (lf 1925327) (lf 10201022488)) (node (lf 1228942) (lf 44535523106831) (lf 136905641238745) (lf 117659421818926)) (node (lf 58827831894059) (lf 53332287348821) (lf 3522863) (lf 131955220676686)) (node (lf 12416622771) (lf 1941733) (lf 3342701) (lf 12416622771))) (node (node (lf 13892968591) (lf 1745097) (lf 13577380161132188794928) (lf 12214255644)) (node (lf 1417379) (lf 62128917192781) (lf 16980549869) (lf 12214640694)) (node (lf 12684992653) (lf 136903762043081) (lf 3178821) (lf 128657893703776)) (node (lf 101717107957911) (lf 1908841) (lf 3252619) (lf 101717107957911)))) (node (node (node (lf 4764852231) (lf 12416622745) (lf 59930564976683) (lf 3473791)) (node (lf 30238247673875) (lf 8486430125394151096454) (lf 16309305522) (lf 1597475)) (node (lf 100616656707719) (lf 63227757764691) (lf 3326211) (lf 16912449594)) (node (lf 11879702701) (lf 138553499222220) (lf 3342675) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 68723570810909) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 31338296188951) (lf 58829174300683) (lf 139104933028021) (lf 16107044899)) (node (lf 15637749927) (lf 48934106587207) (lf 3309861) (lf 16241279043)) (node (lf 32439284424723) (lf 106994141370980030466244642) (lf 3309923) (lf 32439284424723))) (node (node (lf 25839664226311) (lf 581699) (lf 1695919) (lf 117657945423896)) (node (lf 53328528744465) (lf 12322848423588720590862) (lf 136905574121688) (lf 126455514972206)) (node (lf 1417261) (lf 66526426882121) (lf 3424567) (lf 123159664394326)) (node (lf 12685090997) (lf 57731273252903) (lf 3441009) (lf 12685090997))) (node (node (lf 82209907429036952849072140) (lf 1876181) (lf 16175145137) (lf 13825064988)) (node (lf 1876137) (lf 62128917192721) (lf 139104597409980) (lf 131953610063926)) (node (lf 26941189316623) (lf 123709622493337) (lf 3342661) (lf 138553498501216)) (node (lf 101167352135846) (lf 66527500755017) (lf 3449251) (lf 101167352135846)))) (node (node (node (lf 9597689991) (lf 16711622809) (lf 1630361895557480490) (lf 9663905808)) (node (lf 47832446984199) (lf 5973352521) (lf 66528306159669) (lf 13825761358)) (node (lf 127005875298439) (lf 12470386349580669698066) (lf 3482023) (lf 14362894422)) (node (lf 16174686383) (lf 1843297) (lf 3490135) (lf 136355146301546))) (node (node (lf 110512261177481) (lf 138551150149804) (lf 8855504637150434525356) (lf 133050571571216)) (node (lf 828746454143238280) (lf 5436448843) (lf 2039929) (lf 16644333688)) (node (lf 12416524425) (lf 12617996332616565440534) (lf 3227943) (lf 16912449603)) (node (lf 133602945179827) (lf 8929278099347788546210) (lf 3457383) (lf 133602945179827))) (node (node (lf 43433863536647) (lf 1630403) (lf 62129722695761) (lf 128653061865496)) (node (lf 417827) (lf 1712209) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 4094042157) (lf 66526963769369) (lf 3359035) (lf 128657222615126)) (node (lf 16443220149) (lf 1612345298024710182) (lf 3539313) (lf 16443220149))) (node (node (lf 792713258540826760) (lf 56630151028807) (lf 64329148555315) (lf 1875996)) (node (lf 1026919682631073954) (lf 114912858284177) (lf 210015311609918) (lf 548922)) (node (lf 11142049619144025096206) (lf 136904298930329) (lf 3162443) (lf 15705350250)) (node (lf 1515577) (lf 108807751488355205353373736) (lf 3219847) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 11584834534455804051498) (lf 68727060930667) (lf 100065222246416)) (node (lf 14429659287) (lf 13490512009) (lf 68727597867061) (lf 15033720928)) (node (lf 3825541159) (lf 7852433491) (lf 3326223) (lf 1597541)) (node (lf 11879653521) (lf 12987084341976450596896) (lf 3408225) (lf 138554572243056))) (node (node (lf 5033287691) (lf 12685090993) (lf 1974503) (lf 10200834072)) (node (lf 972878684850651272) (lf 14027432077) (lf 13872528070710125199448) (lf 11677417518)) (node (lf 1400875) (lf 14497276054) (lf 3408175) (lf 13825253454)) (node (lf 4094074931) (lf 893029) (lf 3391851) (lf 4094074931))) (node (node (lf 11745239183) (lf 1646787) (lf 62129454063665) (lf 138548666662936)) (node (lf 1466531) (lf 53331750412361) (lf 1711438235534524524) (lf 13087719478)) (node (lf 12684992683) (lf 119311441764505) (lf 3506491) (lf 138552827412566)) (node (lf 11437260579666835947558) (lf 15638257831) (lf 3506547) (lf 11437260579666835947558))) (node (node (lf 936845489248239752) (lf 56630687883271) (lf 1666395641519816754) (lf 16241279004)) (node (lf 56628540153895) (lf 123709085556881) (lf 8658034801) (lf 15033172026)) (node (lf 11879702695) (lf 9150593986187708924056) (lf 3359055) (lf 16242221170)) (node (lf 66524279136281) (lf 136905372803273) (lf 3441021) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9e315818d0d91 0xb2a216c3bf0859 0x9c23d4c2e10726 0x18242d947ab8542) (w 0x1ebe2f785408f5b 0xfa43b647b18b6a 0xd5c32a47b38eca 0x1da41ab86588f6b)) (q (w 0x1ed43b247b78f3a 0x17bc2f647b58f1e 0x17b42f785ce8f73 0x9c23ddc4690b9f) (w 0x182429e47bd86d2 0x17b42f785a08f7f 0x130c3e1c3a10f83 0x1f1e1f484be8f8b))) (q (q (w 0x1f2628d860709ed 0x181a3e5c6090b39 0x13dc2ce87cd8c12 0x17a23e8c3a10f9f) (w 0x18242ab47d38f5a 0x1f5e28b85b68fab 0x1f342f447d987ae 0x172a3edc4f70f9b)) (q (w 0x1f7e30387dd8c12 0xbce17982f704e1 0x172a17bc10302e9 0x184427b47bf8f7e) (w 0x1f8e04d80c68fc3 0x1f9617780cf0741 0x5e23f3c09f067d 0x17d42a447e9828e)))) (q (q (q (w 0x1fae19284868a93 0x13823f6c1d30969 0x1fbe27c849f0452 0x1fc60c583f508c9) (w 0x1fce14c82a10681 0x1fd626285cf08c9 0x1fde27c841f07d2 0xe923fcc1c70371)) (q (w 0x17f42cf47fb86ea 0x27c06347fd8bf6 0x1c5c34d80068fff 0x1af403386e09003) (w 0x1b7c34480069007 0x1aec39c8006900b 0x20262d385a4900f 0x183c405c5d30b09))) (q (q (w 0x135a406c4f7059e 0xf243c1821706ee 0x684124480f878a 0x204e18183a49023) (w 0x15142c3c5a70b0d 0x205e28a854e902b 0x1a40cc5fd0ab1 0x1a40dc69f0e36)) (q (w 0x8da346c6f90d1a 0x914124881d82c2 0x2086288856e903f 0x9c2411c53104ba) (w 0xe341c5882585ea 0xe0c4124827874a 0x183630684f6904b 0xe361c6838b04e1))))) (q (q (q (q (w 0x1ef2414c165048d 0x145c2a1435f86be 0x206c1c888008f7b 0xe4c1ca874e9057) (w 0x146c29e817a905b 0x20c60fb81e2905f 0x9c4419c6a5000d 0x20de1ca8800906b)) (q (w 0x164a2cac5ef0b29 0x174c30745938c12 0x150e27b85431073 0x27405b483b82f6) (w 0x14642a3483d8416 0x16662cc817b0a8f 0x20fe11a818f048d 0x1bca420c38904e1))) (q (q (w 0x210e37286e30696 0xcd4422c5930b39 0x21262fe85fa908f 0x3da425c38104e1) (w 0x1a6c07b484d831e 0x159c12e484f8ea6 0xf1c1e484ee90a3 0x1e1c35d80f690a7)) (q (w 0x215611a82468d77 0x144607185110a61 0x2132298c4a509a5 0xf24244484d8326) (w 0xe4437e48578786 0x37c0fa48598dfe 0x95c1a1485b81b6 0x217e40c854c90bb)))) (q (q (q (w 0x1222430c1e50442 0xe441cf4863894a 0x219e304857e90cb 0x21ae16788698b3a) (w 0x21b63a682f90f3d 0x21be27e84f90ed9 0x21c627f85030ed9 0x21ce37285010de5)) (q (w 0x1b2407b884d10a9 0x1a7e34f87630ede 0x3da2a7c7af0a9d 0x134c26a81d7026a) (w 0x66c12347af82c2 0x196243bc23510eb 0x7ba43cc65f09f6 0x1ebc43dc0db01be))) (q (q (w 0x92425b8377101e 0x22a3d7c20b048a 0x21f60ea832b8656 0x7ba148c2570521) (w 0x21ec426817f0392 0x213643e80be82ff 0x213419381d50115 0x21ee1058245107a)) (q (w 0x1a43fc3e907a9 0x1a440c6870d86 0x1a42dc85d10b6 0x1d9a441c7130d2e) (w 0x14043c748858752 0xf2424348878eca 0x36c08c48898786 0x1da4280879c8233)))))) (q (q (q (q (q (w 0xf24268487190e2 0x145c2e8488b878a 0x1b1c1a586d68ba3 0xf1c15e843a911b) (w 0x16f630485bc857b 0x88a2e7c5cf0989 0x2246116888f828e 0x224e07580f10431)) (q (w 0x17622eec5ef0bb9 0x19400345d98c12 0x225e0e78236912b 0x17a244cc5e90989) (w 0x14542ff489b8faa 0x17aa2f6c5ed09c6 0x19440d489d9092 0x22862fa8504913f))) (q (q (w 0x228e07180010a4e 0x1bfa452c3570985 0x176a453c767028e 0x18c40d48a98bfa) (w 0x22b60a3817c9157 0xe2193c3270115 0x141400048af8552 0x28c00348b18a0e)) (q (w 0x22d642485cc9167 0x79245bc025018d 0x17f429f48b990be 0x90a45ec5591177) (w 0x23060d088bf846e 0x1b5a461c0eb01da 0x1b82462c70d028e 0x892463c6e50726)))) (q (q (q (w 0x5f2464c4f50362 0x14642b048cb8206 0x158624984e28a33 0xf5a452c1ff1149) (w 0xf0c1da48cd8206 0x1f542fc43b581c2 0x19406348cf8442 0x1cf41c8873a91a3)) (q (w 0x23561f484c491a7 0x15fa46bc49108fd 0x173c234457f8fba 0x236615584d68fbb) (w 0x210246dc1b10905 0x20b44694841870e 0x232e27a88ca905b 0x21022edc8bb0bb5))) (q (q (w 0x174c2e04285850a 0x23760d8822091a7 0x153446fc5fd0b7d 0x206c1c9888291c3) (w 0x239628c821e91c7 0x16fa3dfc7bf02f1 0x225446345bf9176 0x2322344c6df0d12)) (q (w 0x22ee29f85130ab2 0x159c2c5c5f50b15 0x1940338880918f 0x15de2fa857691cf) (w 0xac612e82b10ace 0x192c32088950c99 0x23a6249874c912b 0x1f8a475c735000d))))) (q (q (q (q (w 0xaa403f48ed80ca 0x23c60c2846691df 0x1392479c4f111a9 0xa41a148f5883e) (w 0x107c23348f7804a 0x23ee2f785b491f3 0x9c247ec38304e1 0xd8413848ff8646)) (q (w 0xa241a1490186b6 0x78c2a781748513 0x240e1b982708a9f 0x133c26a81d30965) (w 0x5d41e68412920b 0x172c29f85c108ca 0x157428d85130a2e 0x107c11185570ab2))) (q (q (w 0x51c27a84f1045a 0x17061c088fc8a2f 0x782483c3510985 0x1244267485f90be) (w 0x134c09c84049213 0x4d426a490b899e 0xf361e68464921b 0x1c062802705a9)) (q (w 0x145e0c68516921f 0x1e1c3bb87030d9a 0x1dec3b9862f0cee 0x112c227844704e2) (w 0x243c17a82fb05f2 0x20d2487c3850706 0x3141c182d505ea 0xe941c188350536)))) (q (q (q (w 0x243c00186a5104a 0x243e06282d48d4b 0x1b0c28bc5170e51 0x112c22784470e4a) (w 0xe1437c866d0e72 0xbe439682fb0c4a 0x119a17cc257121e 0xe04352490f8f7e)) (q (w 0x11040d242f985f2 0x3a41c28237048e 0x1a9600380e501ce 0x111c39285170e59) (w 0xe1439c844b0882 0x1a9431286f90cda 0x19403380611102 0xb5217cc2f9018e))) (q (q (w 0x20a228bc2fb00c2 0xaf615e86a582d2 0x1a414c1030e49 0x922320c64b0c82) (w 0xb4419d4911830a 0x6c442f42d1874a 0x91a42fc4f51192 0x694489c249039e)) (q (w 0x159a48ac0ed01e2 0x159e12e80011142 0x1bec0ff814710bd 0x1d2c3a286c50e92) (w 0x91242fc6e10c9a 0x1fe40dc88a18392 0x113422483b2922f 0x6a40d788a29233))))))) (q (q (q (q (q (q (w 0x13ac0eb84b49237 0x74c09880f6923b 0x247412382451126 0x3960728006923f) (w 0x91c12281310431 0x224c0b082489243 0x9c2491c921046e 0xf2448249258606)) (q (w 0xf242674927899e 0x95c147827107ba 0xb4414c83810706 0xb461b183a50676) (w 0xe9419d82991069 0x24021eec3830702 0xf761c183dd1066 0x6c4261889b0441))) (q (q (w 0x122c11687310926 0x247c37c891703fe 0x27c1a286df0c96 0x19b439c833b014e) (w 0x95c390885d0e6a 0xe041c283dd0d26 0xb4616884f509e2 0x31c1eec0230685)) (q (w 0xb461688929814a 0xdf4495c2bb0749 0x1d02496c26504d6 0x1d0a497c753072a) (w 0x208c0714931888a 0x9240b082449047 0x634172890e9267 0x1d5c3ac841f028e)))) (q (q (q (w 0x13d42788445087e 0x69c0fa86e2921f 0x155c0bd82210206 0x11a42e5851b0a7a) (w 0x13c40c682e507d2 0x614239493589ea 0x14fc2728179083a 0x156428d85130bf2)) (q (w 0x51c15382230aae 0xc0c3ab8937874a 0x24e627a84f1087a 0x1b8c2fc8103105d) (w 0x1354248820d09c6 0xdcc1d282a3099e 0x1d640c689350eba 0x18a448787551272))) (q (q (w 0x8402d822d0d8e 0x19c43af86fd00c6 0x13d4278873b1002 0x20be062804b05a2) (w 0x38c1d783ed07a5 0x141c28685270b5e 0x6bc00085050a16 0x1d0c08181a90362)) (q (w 0x1d140fa84450dc2 0x51c0a28141034e 0x15642da82230442 0x14fc2a085130a2a) (w 0x1cfc388869509ea 0xd4444d88f28a0b 0x69c44a874b0442 0x7d443d81f7041a))))) (q (q (q (q (w 0x1d0c08186e103e6 0x5ec0a38745088a 0x13d40c6850502f2 0x2437d80c50096) (w 0x18c36280170042 0xe54441805b0c4e 0xc0c49b87448a0b 0x1b142828747087a)) (q (w 0x1d3437d8063045a 0x20bc1ca88830cde 0xe1402584f509e2 0x1c5c1ca87128a0b) (w 0x14141c0838304e2 0x141617c82d1125e 0x141e3a283950ead 0x143631483950c4d))) (q (q (w 0x144e36283950d8d 0x14563ac83950e8d 0x1b8c0d8810310c1 0x1d543ad80a3045a) (w 0x20dc338875f0dfa 0x156604684f5072a 0x217c1b983fb124d 0x21840818743088a)) (q (w 0x9c411686e10362 0x1d343a480a30136 0x220c38986fb0cde 0x1414063808d09ea) (w 0xe0416882f9125e 0x16d60b58383070a 0xa9c417c2a30749 0x111413883b707ca)))) (q (q (q (w 0x1a6c38b8025004e 0x16d41ca88370ab2 0xbe44978505018e 0xe0c1c2838105a2) (w 0x5ec08187548ab3 0x14540c68053121e 0xc14181853d0a1a 0xdcc2fc83a50a36)) (q (w 0x122c248891f09c6 0x9c411686e3122e 0x1d7c37e80a30136 0x20dc34d87170ce2) (w 0x31c27a84f1072a 0xe0416882f9125e 0x15642828383070a 0x1d1408189308a1b))) (q (q (w 0x88c0fb814703c6 0xa8c2a5855709aa 0xdcc2fc83a50a36 0x122c248891f09c6) (w 0x9c411686e1122e 0x19bc3a680a30136 0x220c34b87130df6 0x13d427885590a1a)) (q (w 0xbe449780c7011a 0xe0c1c2838105a2 0x245c247450d8a0a 0x1c4c28dc0a31232) (w 0x146a29ec8830d2e 0xe5441b869b0e2e 0x233a28dc92f0a7a 0x1b8c29ec4e50362)))))) (q (q (q (q (q (w 0x1d6c051822d083e 0x20dc338875f0dfa 0x152e27a84f1072a 0x8b420f853d0dc1) (w 0x19bc3a687490146 0x146c2a588830df6 0x110c22485150a0e 0xbe41c2850d0a26)) (q (w 0x13c41688505018e 0xf0c1d942d189ea 0x3bc01b827085f3 0x1b141c986c8806f) (w 0xa3614d828c8767 0x1752278c2ef0741 0xca424345058b4e 0x31c01088808a0f))) (q (q (w 0x133c09c84d28a1b 0x13dc3e684c28a2b 0xe7229ec4930a37 0xd8c19f454b8f9e) (w 0x10e616084388aaf 0xea2acc41f0821 0x9c22dac01d053e 0x240a34bc37506de)) (q (w 0xbf4492469b86da 0xd5c3e184c485fb 0x5c01d47c387d2 0x16923e6c07f00f6) (w 0xb8423145058a0a 0x217e1ab839c906f 0x13da44ac12b0231 0x17f4305489b8c16)))) (q (q (q (w 0x17f627b85fb8bf6 0x15bc12e460b89be 0x233e2fc84e08adf 0xf4427b88390b6d) (w 0xe622dbc6d307d2 0x165a3e5c6070f96 0x17ec27245978b4e 0x146430945fb89ee)) (q (w 0x23ce27b82251073 0x184c2a9c5650aa5 0x7fc481c4f703c2 0x9c19f490f8126) (w 0x8b4110491f8676 0x24be2828398924b 0x12403d493188c6 0x24de0fb8248926b))) (q (q (w 0x139249cc1390491 0x24ee2d285a70c06 0xcea49ec55303c9 0xcea49fc91f051e) (w 0x1f6c3e34941868a 0x7c401281188fb7 0x1f7c27b494383de 0x25161f483d08fbf)) (q (w 0x12224a3c20903dd 0x252e2548949836e 0x7ca2b5c56b04b9 0xecc27b494d841a) (w 0x8e435f494f872e 0x23dc054894c92a3 0x253c4a886bd000e 0x169c30886c30d0e))))) (q (q (q (q (w 0xb841a283990b4a 0x111c36283b3127e 0x184636986c3072e 0x1b241b18447127d) (w 0x1b22308c6c30c22 0x13ec28186d9071a 0x1e247bc6c30d9a 0x190c30e8007005a)) (q (w 0xb3c1a680cd0096 0x16742c2839910ca 0x181c30786090ba6 0x13dc1c886c30d0e) (w 0x111c362827905c2 0x254416182bb0cca 0x1b3436182710722 0x1af436786c70da6))) (q (q (w 0x16141c186c88b0b 0x184436686c304e2 0x1b622c2c6d311ee 0x4bc20245d39082) (w 0x83428681f2825f 0x161436186871166 0xcd442283988a1b 0x15b62b6825c8b0b)) (q (w 0x14bc1e8859b04ee 0x48c24380e3074e 0x11a4248849d093e 0x16e42ea87c7098a) (w 0x10ac2d285a70be6 0xfa427f89310732 0x24fc1a285a585c2 0x1b2422386c50766)))) (q (q (q (w 0x1b3c36586850d82 0x1b343618271056a 0x169e28686d70da6 0x121c24781cd0969) (w 0x9744108538896b 0x9c41c185a68a73 0x16922d3c6cd0d86 0x1b243628513111a)) (q (w 0x1b042d38383088e 0xad436786cb0d0a 0x1b4c36686c304e2 0x1b0c2e9850d0dae) (w 0x1f2c27b450d8d9a 0x169e463825c8b4b 0xe82286c43d0a19 0xc8c48545d390d6))) (q (q (w 0x20e427b4607887a 0x129c36686068c23 0x1f6c36946078a1a 0x16de2db86ce8d0f) (w 0x1432343c6870d9d 0xc8c28647cb8652 0x223417083989043 0x18242ce83810d92)) (q (w 0xfa413c83d10b66 0x1b1449f86d30d8e 0x1b3c3618447087a 0xe9c30386d70a1a) (w 0x16ce41087cb090e 0xecc289835b127d 0x14342d984470d86 0xece308822086b7)))))))) (q (q (q (q (q (q (q (w 0x140436c838b0d91 0x181c36b835b09f2 0xc8c1d2435b8a1a 0x143613c85b68717) (w 0x1af21adc44506b5 0x8342694513841a 0xed612c83b48b67 0x6f217cc0e105f1)) (q (w 0xf2425841bd81be 0x12ce1e484b28963 0x6ea1dbc0e1076d 0x3740a541bb81be) (w 0x53606e814c8297 0xa3a08dc0db0235 0x37c0dc428f84ae 0x181e1e487ec8373))) (q (q (w 0x101221bc3c7086d 0xf142044405878a 0x10ee1e3843a8813 0x1fe2203c3c5080d) (w 0x38448c460981be 0xa3612b828c8c23 0x1f1a3e5c3291239 0x94415947c789fe)) (q (w 0xfde1de83f68567 0x6d2251c3c10945 0x34c08441b581ae 0x10be1df842e8213) (w 0xc5a18cc2530631 0x34c085431784a6 0xa0e12782828217 0xeb2140c24f0501)))) (q (q (q (w 0x3641d543ad81b2 0xebe06c83ae8757 0x22923f6c20b0db5 0x140c3f247f98a02) (w 0x1fc627f87f08fcb 0x245a35bc6b711d5 0x140c278482181be 0x20e611c886089e3)) (q (w 0x24c22c2c3910b09 0x14043e148458a06 0x142e28580008f87 0x2287c50f0001) (w 0x147400a40018a12 0x142629380e2802b 0x38a28ec52901c5 0x14b407145278a56))) (q (q (w 0x38e29780e28a53 0x972094c53b0251 0x1644190425d8ad2 0x14ae30984f68643) (w 0xc8227bc60f09ed 0x159429043218bde 0x14962b285248a43 0x4a200ac5650029)) (q (w 0x17d42d541298aca 0x14be2fa85708a5b 0x15e2299c5f50a65 0x17dc000453b8bee) (w 0x14762fb851c8003 0x16b212ec5f704b9 0x179c29b45658bce 0x149e2f385268a6f))))) (q (q (q (q (w 0x14a22b4c5e70ad5 0x166c29145298b92 0x15ae2cd85748a47 0x142a2b8c59b0b19) (w 0x166c2b6450b8b36 0x147e2b1851e8adb 0x1a287c5630a1d 0x3a400340db81b6)) (q (w 0x386070800681d3 0x1a068c0d1000d 0x37c00340dd81ba 0x39e073800681bf) (w 0x1a2b1c691000d 0x1aa400345758d46 0x163635a80068af3 0x1a2c8c6b1000d))) (q (q (w 0x1ab4003459b8cc6 0x1e30d80068b57 0x3da001c00301ed 0x9541d640f78d26) (w 0xeae12a83aa875b 0xeb21d7c255075d 0xeec1d543ad8776 0xebe1dd83ae8757)) (q (w 0xbe22d6c7211065 0xf0c1db45c984b2 0x179e1e18610876f 0x3822f7c3c90f95) (w 0x1a3c06840e184b2 0x936126856281a3 0x3da2b1c71f0ae9 0x1c942bc40f78e42)))) (q (q (q (w 0x15e6398858c8aeb 0x166a2c6c72d0b21 0x1ca42d545918cda 0x1e31280068b37) (w 0x22420bfc23f02fd 0x8e428945ab8476 0x17d60f386088a27 0x17de36186cd1095)) (q (w 0x1f1a307c00301bd 0xfc44114611913a 0x132412143ef87de 0x7bc05188948c27) (w 0x1f7c233461b83e2 0x1a3e1c185f68cc7 0x1b4c2ac88d309ed 0x143c2d845598da2))) (q (q (w 0xc4404691875a 0x84c107819b0d27 0x1a8e3668245048e 0x1b44369841f0bf5) (w 0x198e20f86628bf7 0xd0a354c491090d 0x89c12346ad8516 0x91235ac1850d63)) (q (w 0x854349471f83ee 0x24da3e5c6cd0422 0x144c35f4833830a 0x218605188808a27) (w 0x130a435c1f70485 0x15b42dd45ed8bda 0x224602d80c68b77 0x24e2452c91f1101)))))) (q (q (q (q (q (w 0x31a204c409026a 0x23406348b38146 0x10a441148c78096 0x61423448eb8856) (w 0x23de0fb84bb0492 0x92412281610349 0x17a447b84c4922f 0x23de2f484bf0b96)) (q (w 0x203248cc2270489 0x1f7c231480d84f2 0x24c620f8462923b 0x9240b081330349) (w 0x24e643d820b048a 0x8cc349c6cd0d25 0x253e17c8486929b 0x1a4a2d2c2e10b49))) (q (q (w 0x254e11982490426 0x1a4a4aac5110b8d 0x48c2604957833a 0x137a4acc3f508d2) (w 0x68c123495b883e 0x257e065866492bb 0x12224b0c20f0d25 0x7dc48c49638956)) (q (w 0xfc005850e92cb 0xc624b3c2cf0596 0x25a619883350102 0x18740d189530d45) (w 0x254e4af8643019a 0x20418c89670b1d 0x25a22c7c331066a 0x68c12445a78b4e)))) (q (q (q (w 0xb2c01f82b292cf 0x2a4356496b859e 0x89c0d1824a8153 0x124c125c4e303ee) (w 0x67442a46ad8a7a 0x1ab436c866512a6 0x20241cc82e30c3a 0x226c3f0854b1092)) (q (w 0x6762d286d30dae 0x1b4c356c43f0d9d 0x92c28d48558b4a 0x169a125c89b1092) (w 0x215413c824b093a 0x1b1c36b86c10d96 0x16540ce85a50da6 0x187416c82df0c1a))) (q (q (w 0x1f84404839905c6 0x254c11a86a2833b 0x1b644af86430cca 0x1694369854b033a) (w 0x10fc21e82f8833b 0x124424986d5090e 0x2f2125c6c30496 0x210401a8369013e)) (q (w 0x1b34361851b03ee 0xb664af86430dae 0x254c21a823509dd 0xb6616c84910cca) (w 0x1b62143c2870675 0xb8c30e824b05b2 0x1f842a588090732 0x67436b85a50da6))))) (q (q (q (q (w 0x138c3fe839c833b 0x190c1a287e68497 0x1b5c0ce888d06ae 0xb661a288a4833b) (w 0xd0216fc49312b5 0xd141d245a78516 0x8b42fe84e28d47 0x1b5c24986650ffb)) (q (w 0x91a42ac6d90daa 0x215435f48f191e2 0x254e22c84c090ab 0xf440d3840d043d) (w 0xbe413c83f10912 0x15bc288843f0d9e 0x1094248849f093a 0x212427284e3084e))) (q (q (w 0x183444d851911f6 0x1b0c21e86d10a56 0x1b5c34286c10d96 0x8b434782930d8e) (w 0x67436488550cca 0x1b3a206c6bf0db2 0x16bc1d784450a1a 0x138c214849d0ada)) (q (w 0x102c44d884909ca 0x8b420686d30bf6 0x1b5c36086cb0cca 0x11d435f86c70db2) (w 0x1b2442a868f0526 0x9e419a440d833a 0x107c11388f08a1b 0x174436986d10bf6)))) (q (q (q (w 0x14b41d6485589ee 0x256e22286ce91e3 0x118a426c84d0489 0xcea4b6c2db0852) (w 0x1a3c1b0896f8532 0x25c63478361074a 0x25ce1b0896f0749 0x67436489710819)) (q (w 0x6760ce86c9070a 0xb843f0880910c9 0x259a206c43d0da6 0x32c30e8643042e) (w 0x674432c665019a 0x26c440440d881a 0x9e4167804b018e 0x202c32184450d9e))) (q (q (w 0xb842d284f7069a 0x1036364840d0da6 0xe7a4b8c0a50b4d 0xb642d247cf8f9e) (w 0x1034363843d0da6 0x15dc428440d8d92 0x10f4369457792d6 0xd410b884c92eb)) (q (w 0x32c1a2861d0c86 0x90a01ac399019a 0x24ec1cf4977841a 0x71c0de493b845a) (w 0x45c4bcc1f503e6 0x9e4363497b8146 0x3e401483d70682 0x6c435e80a303ea))))))) (q (q (q (q (q (q (w 0x10fc369497d834e 0x21524c0c2e112ff 0x215636c8981087e 0x1afc332897d1249) (w 0x152c492c3451102 0x206430688fb0db2 0x2194369497d9136 0x24941cc486585c2)) (q (w 0x2064404897d10ca 0x183444d87e111f6 0x1b6442a86cf0752 0x190a42ac6d1033a) (w 0x68c2394925842e 0xffc26784e712fb 0xb8c1a286d30c3a 0xe7c2a582d705c2))) (q (q (w 0x139e3f08809033a 0x202427388650069 0x215442086650fc2 0x67436686c3081a) (w 0x9c201ac6c90daa 0xe621aec36706ba 0xdc41384347868e 0x85c124440d86f2)) (q (w 0x2156194890489cf 0x1eae19182bb0f55 0x13424c0c21709a9 0x1b4a4c1c4af040e) (w 0x26161f383ff08c6 0x24124c3c4450769 0xe94482c2670546 0xd41c185f70d9a)))) (q (q (q (w 0x143c2be4989833a 0xd41c289889317 0x18342ee847c9313 0x263e1c286d8931b) (w 0x26244c8c3830d35 0x67436686c3006a 0x26261f383d4806b 0x17da4c9c1d70965)) (q (w 0x1872135c26704d6 0xa7419d497d92fa 0xb8420f8844932b 0x73c11a8692932f) (w 0x1b4c1fc82f89333 0xf9c2638997090e 0x265e1a286d10d86 0x21024cdc2c106b9))) (q (q (w 0x265636686c3132a 0x1b4c06782d712f9 0x16942a589970732 0xd6c32187c90b3a) (w 0x1b0c1b3836b1336 0xd14364819d0d9a 0xb84498436b806a 0xd142d286c89263)) (q (w 0xd1c2c7497d92ea 0x1b24432854a932f 0x1ab413c8997033a 0x161c2cb85a50da6) (w 0x1b1c3e487e10b3a 0x1a1436086d906d6 0xd14364803508ea 0x1b242d2897e86d7))))) (q (q (q (q (w 0x12944be894f068a 0x67401a86c306d6 0x1874098895686d7 0x1ab616b82e308e6) (w 0xd6a432c36b1149 0x9e44ad435b87fe 0x15a42bd896b07ff 0x16944b683470692)) (q (w 0x102c1ad86d305c2 0x1b240ce86c10d96 0x172c2ce80350db2 0x1b1c3f085870f92) (w 0xd21adc3e710ca 0x11bc1214957890e 0x124426484e3044e 0x1b4c1fc82f912ae))) (q (q (w 0xf9c1ad86d11262 0x1b64364819d0d86 0xd6e3e485f90b96 0x124426f84290aed) (w 0x16941a38349099e 0x67436086cb05c2 0x167436c836b0d92 0x1f842c387c90bf2)) (q (w 0x1b1c1ad83ff0816 0x137a1a3c97510ca 0xdac0ce841f1212 0xd6c3e485f90db2) (w 0x24921a3c3470da2 0x1ab41cc8349869a 0x124425484df083a 0xd1c36984cf09aa)))) (q (q (q (w 0x17e443286c706b6 0x67401a87c90b3a 0xd1e36c836b0d92 0x96c188898b0565) (w 0x163c198803f0016 0x219c2c987a9059e 0xb841cc85850b3a 0x10744cc84ee84b7)) (q (w 0x26543638349108a 0x134c28a86c905c2 0xdac25284cf07ce 0xd6e0ce8347006a) (w 0x26642c2c43509dd 0x14541ad86d30f96 0xdac1a384a509a6 0x20ba1a3c19d006a))) (q (q (w 0x6741a3868f06e6 0x6fc04a890286b7 0x3429381090a1e 0xebc1e883d707da) (w 0x11142b285370d9e 0x25ac01f857b0afa 0x1b1c1ff82cb059e 0x10ac20f86d1114a)) (q (w 0x23ec26f84e30852 0x1f8430685f90b0e 0x1a1436086cb0f92 0x133c24886d908ea) (w 0xdcc1ad84d503ee 0x67401a83470d1e 0x42616b83a4806b 0xd1c3478373006a)))))) (q (q (q (q (q (w 0x204c3694035833a 0xd1c3478373006a 0xd61a38385033a 0xd40cec4470d89) (w 0xd6e09a8404868f 0x1b1422089190bf5 0x1b642668347006a 0x13444c9824486d7)) (q (w 0x257c3218371042e 0xac21b8c3450a96 0x137c20984990082 0x1b241b583708083) (w 0xdae1bc88408563 0x190c1a2895f0a95 0x1b2436686c306d6 0x12b448542b18562))) (q (q (w 0x85c269436b84ce 0x13ba1b8c47d0922 0x112c36243798866 0xcea24cc03507ff) (w 0x22943634285850a 0x156420f80408a2b 0x17e401a86c10d96 0x1b4444d88df0f92)) (q (w 0xadc4c240418da6 0xbbc066839e8a4f 0x1994030861d0a6f 0x167401a86c505aa) (w 0xf9c1e882730f92 0x1b5430688fb0752 0xd261a4854a8acb 0x13541a4895f1249)))) (q (q (q (w 0x1b4422086d30aca 0x1b143678515088e 0xf9c4c04349806a 0x190c1b8832f07a2) (w 0xb5c1cf839912be 0x167447d85dd0692 0x1b441d487c90c1a 0x12643678515088e)) (q (w 0x1b5436480350d8a 0x141423342b18562 0xd26066861c865f 0xa021b8c7c10739) (w 0xf4c12e80130ae6 0xfa417582e7092a 0x1b2c36985b70d0e 0x23ec36780350d82))) (q (q (w 0x1b141cc84410c1a 0x1f242ce83a9006a 0xb6419686d70d9e 0x54420940138daa) (w 0x47c071842308ca 0x125c26283d30ada 0xfa417582e7092a 0x1b0436586d30d0e)) (q (w 0x17a42e583a90d0a 0x237c30688fb0f92 0xe6422086cf1136 0xd43628013111a) (w 0x1b4436b87c90b3a 0x1b241a384990daa 0x8d44a640138562 0xfc407f83d2823f))))) (q (q (q (q (w 0xac6106824482a3 0x1f242fc86a909bd 0x107c22582f905b3 0x1b0c36c83470da2) (w 0x1b4c00980350d8a 0x1b0c225894e865b 0xd1c25280350d8a 0xd1e00986d7065a)) (q (w 0xbe424384910d0d 0x1b0c1a38499088e 0x4e00980350d8a 0xa1224cc1f703bd) (w 0x223419686cd0d86 0x4c1a28347096e 0x4e36480350d8a 0x4c01a84410d89))) (q (q (w 0xa160d086928027 0x2582196c1c90371 0x69c24443478332 0x159603880388a2b) (w 0x12fa2b9c149082d 0x1414234457b8bd2 0x190a2bec2ef09e2 0x124c3434347868e)) (q (w 0x1b0c1a289910dae 0x112c36a80130d9a 0xd436284410db2 0x249c29380408b6f) (w 0xb7c2fb86d70526 0x21242e885b70706 0xea444d84f70ab2 0x1b3c009826b0daa)))) (q (q (q (w 0x111c368841f0896 0xd436284410da6 0x1b4c20f82d90db2 0x112c22086d105f2) (w 0xd436286d9088e 0x69c0f740358d86 0x4c1c280348083 0xd608f82448027)) (q (w 0x13ba16cc4af09a5 0x131c138811f0582 0x1b3436182a70802 0xca413844c78646) (w 0x100408f82bb09de 0x1b3436182a308e2 0x47c30984ee8577 0x11ae200846b08de))) (q (q (w 0x1f2c34984af09a1 0x90a238c19b0342 0x10d43e584d109d2 0x1eac267443588e2) (w 0xe941b9838c89d3 0x156625584ee8a4f 0x88a142c19b0509 0x10d423945b78a32)) (q (w 0x24c423443588e2 0x10d21cdc39b04f2 0x1b4c28086d7098e 0x1eac27e86d90a06) (w 0x11c600986cd0d86 0x1b0c27c89910dad 0x1b24009898f0d9a 0x1104369447188e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a6a2fdc503098f 0x263c36442f185e2 0x184e36b850109f2 0x1b4c36c846b0869) (w 0x140428184fd0dae 0x10d41d286c8886b 0xbf221ac4710026 0x1b24369846b8702)) (q (w 0x1b0c36c84fd09f6 0x1a1e21a80130d9a 0xe6a354c21509a9 0x1af44b786c7069a) (w 0x190c21f820d0d9e 0xb5c362898109aa 0x187433280cd0576 0x1a1c2388841060e))) (q (q (w 0x1b4c21a86c30d9a 0xe1436480130a06 0xaee00986130d0e 0xe1436c84fb098d) (w 0x4c15d85fb0d92 0xaee0b284ee8027 0x134c12283291325 0x7bc08b88808737)) (q (w 0x72435f82390d7a 0x4d40b084050d26 0x13341538249048a 0xa9c20444358026) (w 0xc942594409886a 0xcbc278443589a2 0x75c268432f85de 0x131e0de81ee88e3)))) (q (q (q (w 0x187433280cd0495 0x9240b08693033e 0x89c23884d10922 0x1b6400984f3048a) (w 0x144c20483450d92 0x27406344098026 0x24bc23445fb8d7a 0x1b1436782e107d2)) (q (w 0xd142798447088a 0x184e0098249030a 0x1b3a343c9510d79 0x119c1f482e107fe) (w 0x139430085d108ca 0x61430986d1083e 0x89c00984f30492 0x184e36b86c9048a))) (q (q (w 0x11fc18981db0369 0x16c42a483ab08fa 0x6d647585110a12 0xffa0edc6130da5) (w 0x168c2e8846705c2 0x1fdc367841f09e6 0x18405a80c688fb 0x32c362861d0c86)) (q (w 0xe7405ac2e105de 0x17cc2e8880908d2 0x4c27984c50be2 0x18722a4c1f7068a) (w 0xe7406680cb068e 0x1b3c22286d108fa 0x4c4332854907d2 0x4c2798247030a))))) (q (q (q (q (w 0x17b21a3c1f7068a 0xe62309c4f30926 0x212440484e508ba 0x13142a485eb0be6) (w 0x7dc1a2801309e6 0x152603080c688bb 0x20241ce80b50731 0x1b4420f84e50c06)) (q (w 0x11741f486cf088a 0x13cc1a382270cca 0x131205ac3450026 0x76a1a3c4e508b2) (w 0x1b4c20486d7016a 0x23aa05ac6c90db2 0x6d20edc49f093a 0x8bc11683f507e6))) (q (q (w 0x130c25f87c70462 0x124c27182df09be 0x21242ce85d909e6 0x6d62d087b90b3e) (w 0x184204c5fb0c85 0x1b1430e820103fa 0xb8417582ef11d6 0x1b2c2348465098a)) (q (w 0x48c27986850d82 0x117627983f5098a 0x13cc1fa82010989 0xbac1f984688bb3) (w 0x11740ed45f389e6 0x1b5c24f849d0be6 0x138c272849109a6 0x16842e888490f72)))) (q (q (q (w 0x1b0436585a30b3e 0x9240c284f30d0a 0x11760098245044e 0x8e403080cb0811) (w 0x1b1430e86bf0cca 0xe741cc82e105de 0x102600984f308ba 0x134c0eb890d0d25)) (q (w 0x1176122824902c2 0x31c0998071122d 0x190c04f85f3817a 0x117436b888d06ae) (w 0x1b6436982490812 0x4a05ac0b50d92 0x11f436844098a26 0x13141f486cf088a))) (q (q (w 0x4c27985a10f72 0x1a4c102868688bb 0xe64177861d0332 0x4c420486d708ba) (w 0x4c2798247030a 0x1ee41a3447d83ee 0x167c2d0845d1092 0x1ea1a3c01309e6)) (q (w 0x84c030869302ce 0xb8430e86430d8a 0xe6406680cb05ae 0x144c36b8347073a) (w 0x89c11f81cf0cca 0x7dc00984f308fa 0x82c34343478da6 0x102436b83570c86)))))) (q (q (q (q (q (w 0x1b6405a8013068e 0xd941a040b58d92 0x10261a2833e868f 0xf7222ec09f0c89) (w 0x219c167447d803e 0x210c1ab845c8b3f 0x139222ec3970de6 0xfd447545fb845a)) (q (w 0xc402460387e6 0x1ab619188fc8d0f 0xa4614d80270521 0x1a1a3e0c5931131) (w 0x84c12446878dd2 0x210e10782448f97 0x1e403d81330b69 0x13143e983d48b6b))) (q (q (w 0x4ec15587cc8fa7 0xb9430f413b80fe 0x84c34342ab8dde 0x89c1114845841e) (w 0x215642a84ce908f 0x1efa432c54702f1 0x6e23dfc8f9028e 0x22362478487039a)) (q (w 0x238a452c42709c1 0x23f641680c7014a 0x242647e806311c5 0xcfc48cc29b051d) (w 0x54c45149258686 0x2426227890882a7 0x6140b68847048d 0x22f4111416d89ea)))) (q (q (q (w 0x232a493c175108f 0x294063416d82da 0x153e27a854e9197 0x22ce40d80651165) (w 0x87a497c47d11c5 0x22ec0bc48bd917a 0x24bc47e48bb89ea 0x24c6223892f905a)) (q (w 0x22e60d888b91191 0xbe4081848f0ed6 0x13d422588210eca 0x24bc45986e50e36) (w 0x242436486ff028e 0x31c04689310ece 0x238a17cc92f113e 0xe4c1c8873b07ba))) (q (q (w 0x15e21eec0c505f2 0x1a240a3818d1176 0x216c2cd858d111a 0x1c346882b01c2) (w 0x18403284470882 0x12c06283dd11ce 0x5b21eec0c7018b 0x15342a787bd1032)) (q (w 0x21640f181470aa2 0x112c3ab87550206 0x1b1c41684f5088e 0x5b617c83911212) (w 0x1d540a38103124d 0x111c22588590eae 0x9141248227030a 0x1b1c41684f503ee))))) (q (q (q (q (w 0x5b417c83911212 0x200405186e3011a 0x5b61ee82f90722 0x22340a388b90af1) (w 0x166c2ba81030d1a 0x201407084470896 0x29c04684f51102 0xf740b688fd014a)) (q (w 0x7c2062c0c51212 0x3b4096816d837a 0x228a17cc9790232 0x188207ec10501fa) (w 0x222c3c14105831a 0x153e454848087bb 0x77a344c54702e9 0x112c3b9482b8362))) (q (q (w 0x2166029817a905b 0x246244fc4eb1325 0x22ce1a1833f0046 0xbe617c802112f1) (w 0x208a45cc8bd02f9 0xd0a45dc495092e 0x129424342d385a6 0x23260518800917b)) (q (w 0x5d410f80f90081 0x37a020c5470a32 0x238e0f981ef0146 0x1d9244ec89d09c1) (w 0x4ac45f48e78206 0x46407688bf81d6 0x23f60f881ef0146 0x145a484c41f09c1)))) (q (q (q (w 0x11445145b58b6a 0xea423f40438086 0x24661728468808b 0x20da473c8e70dc9) (w 0x239429548378a06 0x1dfc001857891cb 0x64c0c78002924f 0x64c0c7860e925f)) (q (w 0x25360af814c9263 0x253e38180030d19 0x31a4abc2390d19 0x257e04d895b80c6) (w 0x257c4abc9571009 0x254611e895092c3 0x25443f6823b0d79 0x113408d47ed8416))) (q (q (w 0x20242ef411b8306 0x82c4b087ec8bbf 0xdc61b884c28fdb 0x31c46880670231) (w 0x12c619484b092c3 0x4b6098812d0305 0x25ae17182ef0e8d 0x216a459c0a91165)) (q (w 0x634197496d814e 0x19a24b7c4f509e6 0x12224bac6470196 0xb8c2e9497d8bce) (w 0x1f0a2e9c4f509e6 0x1b4c3e1c0cf05de 0x190c30e86cf0d92 0x22cc06349858dae))))))) (q (q (q (q (q (q (w 0x22ce053896d11a2 0x1a1a4c5c06312ad 0x46a4c9c94f0472 0x2944ab4995916e) (w 0x20124abc8b3018e 0x8ec35e895700c6 0xeb24abc2391166 0x1a324cbc5110b62)) (q (w 0x25444c580c7014a 0x25464ab88b30db6 0x46a4abc14d0259 0x17c003411b825a) (w 0x854001499980c6 0x1724243499b8422 0x23a64748748933b 0x267e31d84930c6d))) (q (q (w 0xdc627a84f306e1 0x268621e843f0b91 0x1baa4d1c4a509dd 0xafc02449a58752) (w 0x16c15fc07700fa 0x26a6029861e934f 0xc405e8327016d 0xb0421b40318136)) (q (w 0xc9e0c980f68583 0x92221bc2790ba5 0xb0427749ab842a 0x1a8a4d6c1d30583) (w 0x33c19749af85ae 0x1740c149b186ae 0xbfc182827080bb 0x134c153812e85ff)))) (q (q (q (w 0x4bc26a49b389a2 0x26cc259832504ce 0x26d6170839e8967 0x101a4dbc3e908c9) (w 0x9c2203c473087e 0x107c48e4307860e 0x51c209491d89f6 0x26ee40a817a9373)) (q (w 0x21bc3b785010f49 0xea43ec84f690df 0x26f63f680ba8fb3 0x26fe38683510c8d) (w 0x270606380630d6d 0x270e37983510c89 0x9e4167806b0185 0x174437686eb11f2))) (q (q (w 0x1124226852510ce 0x138c30285f90c02 0x91c11384eb0dea 0x12443718687031e) (w 0x3244a882150422 0x1b8437784d5099e 0xbd418182a30c3e 0xb5c27a84f3060a)) (q (w 0x242a035c3a50cce 0xca4267846d089a 0x24ac1d2806b04e2 0x1b8a035c6df0dd2) (w 0x1b941a6830392a2 0x8ec35e834500d6 0x270c181406b8472 0x1ae11c864500d6))))) (q (q (q (q (w 0x22cc3a987171095 0x8340bf82488607 0x19042d683510d6e 0x1ada302c0c70146) (w 0xc32425c64106a2 0x1814033805f0886 0x18161a2892b074a 0x19c06380a31095)) (q (w 0x65c0ca820d061a 0xc0c3028247048a 0xd1449583a500d6 0x181610684d48607) (w 0x18c05181130055 0xac42588008057 0xa6415288b30c0a 0xd141d283030546))) (q (q (w 0x36c471402b80d6 0x58449780f70607 0x134c122824903ae 0x19424e2c20d1116) (w 0x1db24e3c34b06a2 0x27264e3865d069a 0x193a4e5c8b30eb9 0x22cc4e6c74f06ae)) (q (w 0x27144e5c9c91396 0xae03583450056 0x64c4e2c2090491 0xae035802b139f) (w 0x1d724e8c0a7067d 0x1cea4e4c9c9139a 0x7ba4e9c64d069a 0xa7449f49d5839a)))) (q (q (q (w 0xd3432b49d78676 0x8d412149d98ece 0x29c3f949db831e 0x181436b83510d8e) (w 0x24ac1d282710546 0x1b34361834504d6 0xd344e886c68fe7 0xac32187f30d92)) (q (w 0xae11d834500d6 0x5840ea81330d25 0x26f405e82450492 0x1fb41a286bd013a) (w 0x117446c803880d7 0x7540eb89bd017e 0x1fb41a286e50d0e 0xe4133808a88bb))) (q (q (w 0x2744de80bd03aa 0x63c0ca895f08ba 0x1ac12282490326 0x1fb411c823b068a) (w 0xa9401c406b8056 0x21340c9819508bb 0x1fb44af83a50492 0x9c415283a48fe7)) (q (w 0x1af4135892b10f6 0x1ac3f986c30d9a 0xac11c823b068a 0x99434b88128057) (w 0x9ae10b824480d7 0x1b0e3bb899b0b35 0x1fce0d0819b0d0d 0x236637782e10dc1)))))) (q (q (q (q (q (w 0x26f60cc819f0d0d 0x6924e8c9010749 0x1ab24eec2fd05fe 0x26c402436186c2) (w 0xede12c83b693bf 0x3122f3c2590bcd 0xca444f42d185a2 0x10e61e38438913f)) (q (w 0x2322097c3c5025d 0x82c42248c9814e 0x271e4e389cc908b 0x23e24e6c09d13bd) (w 0x13e42b048f989f6 0x23d627d88f48ac3 0x2d24f0c09b1121 0x140c4da40b5818a))) (q (q (w 0x12d644484b4936b 0x17b21b5c26f06d5 0x222c4d945ed89e6 0xc607680309367) (w 0x14f23edc4ff0fb5 0x140c2d2453d89f2 0x256627f89588b4b 0xcba475c3bf11d5)) (q (w 0xef4301432f8a06 0x76e1df81da8c07 0xfba07ec0d301f9 0x3144c243ef877a) (w 0x26c628089b0930b 0x10247bc4ff11ed 0x3dc30740418476 0x26d61c989b48c1f)))) (q (q (q (w 0x169216fc4ff05bd 0x13f449d43938726 0x1efe27d87be8b4b 0x113c375850d0dc1) (w 0x14c167450d889a 0x24ee1c8827905c6 0x278e11985610de9 0x8e411d898b0d79)) (q (w 0x61435884e093cb 0x129437a88f9083e 0x122424887c70de6 0x179c41086eb0dda) (w 0x110c377844d0892 0x8ec35e802b09e6 0x17e42f485cb0472 0x278e11389e28d63))) (q (q (w 0x130c27784930de9 0x278c12281f703a6 0x107411c802b09e6 0x25364a6818293c7) (w 0x254405580250892 0x31c12482470fda 0x134425786f493cf 0x1bb437988f90422)) (q (w 0x17e42f4844913c6 0x264c23386b10de2 0x11a41f3818f0326 0x110c37789e7030a) (w 0x8e411d86bd13ca 0x199a358c5cb09e6 0x26540c149e38196 0x8442388244932b))))) (q (q (q (q (w 0x254428686e293cb 0x31c046802b09ea 0x8e411d86bd1316 0xb3a286c6b10b26) (w 0x14627a805104f6 0xaaa358c3a907a5 0x1b844f38195032e 0x8e411d86bd089e)) (q (w 0x110c37742ab8a1a 0x200c02f861f05ca 0x8ec35e850d0556 0xb8c36442398472) (w 0x4ec153861d074a 0x59c0b48473080e 0x110c22086930d8a 0x244c3f68209041a))) (q (q (w 0x8e411d8249048e 0x8cc12142ab85ae 0x1a6c2d94407840a 0x1af613c83d48a1b) (w 0x1b5a401c5b1075d 0x279e0fb820d098a 0x27a610482050d25 0x8ec2218861018d)) (q (w 0x83412449eb8472 0x27be0e481f093db 0x1244046848705f1 0x1ee42ca84c3066a) (w 0x1b5c13c82cf0b06 0x7dc4a8820d0d8e 0x110436786c50492 0x12c21f84431342)))) (q (q (q (w 0x8ec27a84f313d6 0xaae15582390056 0x8e22c1c01f03e5 0x4544d949eb93da) (w 0x9060e4824093e3 0x25e44f9c0a30b19 0x16324fac2ab0472 0x123a4fbc0c700c6)) (q (w 0x27d412489f703ce 0x27d62f382ab0472 0x9e41f487c10669 0x15d43e0c4f509e6) (w 0x28c46488830d6e 0x232611c802b011a 0x98c11a8607090d 0x18c2d680df0c1e))) (q (q (w 0x23240fa8979018e 0x91c48981f70412 0x11344f582390492 0x7d64fa85e7089e) (w 0x23263c883e90f49 0x15d435b87c30c81 0x13d406389990b1a 0xc341be83a492f3)) (q (w 0x36c496825f04c6 0x25e4063805f1036 0x1fb40f4895112c2 0x44c08a824903ee) (w 0x27ac0fa8239021a 0x9e44b441158556 0x2144223858b0d8a 0x23d424e84290da2)))))))) (q (q (q (q (q (q (q (w 0xa4c2b085ed09ca 0x89c363892d0bee 0x92412387ed12a2 0x164c36086cb09ea) (w 0x13142f588490bd2 0x1b5c15586d307d2 0x13cc11d89eb022a 0x45415580b50056)) (q (w 0x2d20f4c4d90476 0x45411d84d90556 0xeb4156841083eb 0x1424288852d0ade) (w 0x17fc2de87b90bb2 0x107c47a86c50bf2 0x127422286d10896 0xa4c2f68613093e))) (q (q (w 0x190c0a7892d0bee 0x1fb44f48951044e 0x1b3c0fa8249048e 0x1b4c11c802b03d2) (w 0x1b0436586850556 0x8ec4f581150dae 0x91c11a89e883d3 0x111436841f58492)) (q (w 0x7a40fa86d88557 0x24dc11d81150472 0x8ec47c82aa822b 0x208a0f4c115030a) (w 0x30432181c30112 0x18740f980cd013a 0x47c332819f0256 0x1b043658685048a)))) (q (q (q (w 0x8e4210842303ee 0x8ec36c85a90a4a 0xfd41f981e912ca 0x6142d185d108ce) (w 0x13cc27a8399022a 0x22611d82ab0056 0x47c095886103e5 0x13ba0e1c41d09de)) (q (w 0x107411c81c3047e 0x130c0ed86d90922 0x174423385a10f72 0xac27a83990b46) (w 0x1a142798115030a 0xfcc044823b0d82 0x44401a408987ea 0x2d44c184a5098e))) (q (q (w 0x22436b851309a2 0x114c1f382390476 0x27a41224089872e 0x47e0cf8199023e) (w 0xbbc30e81c3816a 0x70a0f4c39708a6 0x7a404441c3872e 0x22611d81150472)) (q (w 0x86c28488f10825 0x212427287ef05be 0x23e42e585cd0b7a 0x4540c284f3083e) (w 0x7d611d86cb0d0a 0x1b440fa82e507fd 0x83436b83cb088a 0xfd44c7823b0472))))) (q (q (q (q (w 0x91430e820d0dae 0x4540a781610332 0x8ec04486c90472 0x86e1f1848883eb) (w 0x67c34981c903de 0x112c36282e50c3a 0x1a3c1b985ef13d2 0xb5c1d289e9048a)) (q (w 0xaac4bd88808557 0x23d430085d108ce 0x4540c286d1083e 0x1b64122822709e6) (w 0x8ec11c89e9070a 0x22436481f5088a 0x22611d897f0476 0x9140e4886103e1))) (q (q (w 0x5841c2823683eb 0x11a2155c115048a 0x61411c84f303d2 0xab6044823b022a) (w 0x8e401584f313cd 0x70c1a442df8476 0xab42ea88090742 0x13d427986d303d2)) (q (w 0x8ec08a82390056 0x45415586c9050a 0x8ec0fa823b0cca 0x24641ff41c38472) (w 0x17c430e86d30ba2 0x27a416f81990336 0x4540c284f30386 0x22611d80890472)))) (q (q (q (w 0xd412281c911f9 0x6843498089006b 0x8e408a819b13d2 0x81401a41c38476) (w 0x8344c2403581da 0x8ec11c81f70fda 0x28c0b641e98112 0x1294263812b0232)) (q (w 0xfa436b898309a2 0x168c2e8846907ce 0x7a433280cd09e2 0x2d408f861d05de) (w 0xac27a84f30d92 0x1b3c08a81850472 0x8ec0e186d30112 0x58401a8236823f))) (q (q (w 0x158201ac245070a 0x1b420b6c4930c22 0x17443fb8919033a 0xb7c1c285f10db2) (w 0x1b5c0cc83e90c3a 0xd40fb820d13d2 0x13cc0e186d3023e 0x4540c282390056)) (q (w 0xd611d80890d9e 0x226471811301b5 0x44e06380a3000d 0x113c06380a31105) (w 0x18ac172873c823f 0x44c172811e833b 0x220c17280068227 0x8e4227811300c6)))))) (q (q (q (q (q (w 0x44e08a8035032a 0x158208fc05f018d 0x8cc12241c3845a 0x1e341f487a083d3) (w 0x8ee497857483eb 0x61401584f30fb9 0x8ea015c113022a 0x1ada089c773040a)) (q (w 0x834142c7830006 0x8e4098818f040a 0x1ada155c035022a 0x912156c089000a) (w 0xab444582df82fe 0x45401a82ab0472 0xfa422681128557 0xaac11c81f70056))) (q (q (w 0x3dc0448115006a 0xd40c9818f0472 0x22840f842ad822a 0xab611c82ad040a) (w 0xd2627181db09c9 0xf8e3ad84930ebd 0x5fa044c0f70111 0xac0fb82450b5a)) (q (w 0x28c1558035022a 0xb7a015c239055a 0x8e422681130ee6 0xac1f48115006a) (w 0x27cc11c402b8556 0x27dc01a84430056 0xae01580350886 0xdc201ac4b10b09)))) (q (q (q (w 0xfa448c411386ae 0x5fe17688ea822b 0x1e0c3bf84930f0d 0x201c24989268473) (w 0xaae11c80030d6e 0xab61e1800301c1 0x1d22176c0f701b5 0x1e6a1b8c63705ca)) (q (w 0x135a1e1c79f0926 0x64c12143ff87ce 0x270c37144d7842a 0x16161f484c08a27) (w 0x30404180870085 0x13cc29b40438186 0x1744234408389ea 0x23d445a88f8810f))) (q (q (w 0x30e4c3841a8183 0xbbc1cf850511f1 0x14de07889ac8a0b 0x162e27a84f310bd) (w 0xd0c42e829b11fd 0xbbc3e245d5867e 0x176627a84f306ae 0x1352010c0210b05)) (q (w 0x302151c2a30542 0x17f42b0458385ca 0x10d430245ed89f2 0x163e13c858e8bdf) (w 0x17de12481331099 0x7822ffc21509a1 0x84415646018362 0x191a2ffc4d10bfe))))) (q (q (q (q (w 0xc32046058056 0xc2cd46118ca6 0xc06e461d8eee 0x824156848e8c87) (w 0x1d0400188828ccb 0x1d0c08186e08d0b 0x4c01586be8d1f 0x11fc2ed81748d8b)) (q (w 0xf5c16484168bb7 0x1ef43eb88d302fa 0x40c0a3821f0aba 0x15d430e86850752) (w 0x10fc21e84410d26 0x89c0d8802b0886 0x183c4318927129e 0x12dc1ee8003055a))) (q (q (w 0xb261228233046a 0x36c16481ef0d0d 0x12dc1ee860f0006 0x914119823501ee) (w 0x1b2e25284d08593 0x1b3e015823d0db5 0xb24368c1a11355 0x26e447081de8593)) (q (w 0x6c411e83a90206 0xae418f85ba8da7 0x11fc14a812507ee 0xf4c1eb84170906) (w 0xea40a386d302ea 0x154446987d70f7a 0x6c40ef854d1152 0x1b0a1fbc23d0206)))) (q (q (q (w 0x253c1fbc3f7087a 0x9342ba8863124e 0x12dc22980df0ac6 0xab4106868703ee) (w 0xb24108821501ee 0x218c1fb89268aa3 0x7dc25b84530c12 0x854156820d0d0e)) (q (w 0x1dcc38182c90422 0x154400183b90e3a 0x10fc16482150422 0xee422186928773) (w 0xb2616482150422 0xb221dcc0530e91 0x14043e742c990ee 0x1546001881a87ef))) (q (q (w 0x158e2c880cd000d 0x16ee06680cb0c29 0x1542349c02b1055 0xc2ba45518ec6) (w 0x205416646c38ee6 0x1a2429546d382f2 0x1bcc081878e8d13 0xa74153833a8daf)) (q (w 0xa64150833a853b 0xac27d84f68db3 0x5d401e81528f8b 0xac1d9403d82f6) (w 0xece0d781e482a7 0x1aa23eec20d03dd 0x1cc01c481587fa 0xf142674073854a))))))) (q (q (q (q (q (q (w 0x40c3c4482b8792 0x5ec3f486ed10bf 0x220620f89b890c3 0x12d2450c195048d) (w 0x1bea45ac25904c6 0x66412348e18056 0x23fe13c82ce91e3 0x258627d82e50cc5)) (q (w 0x14524b4c1a7091d 0x12742b645158922 0x25fe046811e92f3 0x5d40bc800d0215) (w 0xb9c0aa842c801b 0x1442216c46908ca 0x13824c2c1fd03f6 0x3225dc4650976))) (q (q (w 0x1d52299c5090a66 0x2740f9498787d2 0x266609f80c2931f 0x104a4d6c1db08c5) (w 0x177c23f49c391a6 0x107c4e187c48bbf 0x16de2db852a9387 0x24224f3c2fb0749)) (q (w 0xb8c3e749098922 0x1d64484875693d3 0x1c5c221844912fa 0x1d6427d82d10bfa) (w 0x242637e802b032e 0x24244f5c22d0ce1 0x84426949098dfa 0xbbc3e749f38952)))) (q (q (q (w 0x27de27d815293eb 0xb44338822d0362 0x24243ad81970eb2 0x123a484c6fd0dc6) (w 0x27dc3ac49f98bce 0x91c11382d10886 0x1b8c4fc875b0362 0x19c2484c9090dfa)) (q (w 0x54a4fbc64f0192 0xbfc1d249f9845a 0x63c0e3884e93f7 0xcb412382450326) (w 0x6c45741c79212 0x73c0ea80bb016e 0x22be09284c08037 0x146a484c31f0945))) (q (q (w 0x23724fec0c51392 0x3341fb48dd8056 0x3143a782ef0ce2 0x1d640ca86290056) (w 0x1bf41c2875d032e 0x16121fbc1c70ebe 0x11343aa49ff89fe 0x1314221875907d2)) (q (w 0x32c1ce85a10f72 0x1f2c32789c903fe 0x8cc11a884f0ce2 0x1d743a78501018a) (w 0x71c3af86e3048e 0x71c3af838507ee 0x8d44d5884e87ef 0x8d44274a018466))))) (q (q (q (q (w 0x28040c9884e9407 0x912500c233046a 0x63c4278a058422 0xfdc500824709ae) (w 0x54a0e3c1c70ebe 0xeb44dc43f7835e 0x4ee09d84729403 0x7f60fe80fb03bd)) (q (w 0x281e3ea85f90ac1 0x28262d783af07a5 0x51408080fb1235 0x27ac1114a0b8282) (w 0x193a506c89b1032 0x78c40081ff0136 0x912507c0c7011a 0xac50644998932))) (q (q (w 0x284621f8758941b 0x2392509c75511ea 0x283a472c02b028e 0x200c0a84a0f8096) (w 0x5460d7891b0a1e 0x31c124808d1061 0x5f40ba804b030a 0x142c1f68a089007)) (q (w 0x117c1ea48319236 0x15c13e817b059e 0x5140a081531062 0x202c3eb85531006) (w 0x1f1429583f70f7a 0xb4439d875909f6 0x1c542058447087a 0x11d401586990ea2)))) (q (q (q (w 0x1a6c409427d8206 0x20c640c822288bf 0x1532504c02b108d 0x51c01588031062) (w 0x1d5c0a38a091007 0x284213ec10304fa 0x1d5c0a38a0d09f6 0x9f613e8755088a)) (q (w 0x9f2418c69b0749 0x1d7c4f5875f05a2 0x1f542fc8a1284fb 0x1b1c13e86e28fab) (w 0x237213ec6fd038e 0x54a504c53f1032 0x10f43ac4a0d85a2 0x1d5c50684fb1423))) (q (q (w 0x1d7c0818a091006 0x9f4371875b0362 0x200e0e386fd0d8e 0x1d54504c4450ead) (w 0x1f5410f4a139006 0x1d7c0158a13028e 0x200c371875b0362 0x1bf40e386c704fa)) (q (w 0x9f637e875f13d6 0xf9c1e983a71179 0x23ec08184a509a2 0x1f5601586e30c1a) (w 0x200e23f89090905 0x14b42f2c5e50756 0x22f2484c5090a22 0x20418b49eb8762)))))) (q (q (q (w 0x22a423f8483092a 0xc5e2b8802b1136 0x2842111c02b0445 0x441ea849587d2) (w 0xebc24a83d28023 0x78c4c285b1092b 0x5140a081510022 0x1d4438a87570446)) (q (w 0x546081802b0d32 0x228a447c02b111d 0x5140a081fb0022 0x87c0fe81df03ca) (w 0xac34c87510e2a 0x6c40a840118206 0x23ec44787570022 0x18341fb88190aa6))) (w 0x46015889b0a56 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,1026919682631073927),(3,9664774160),(6,6126015639875800311292665824362536),(8,35559445335288389829283435752158847023),(9,95663820357678),(10,130868802688602808906743815),(13,57128423454842468250599568),(16,101167351849095),(21,516155),(24,101166412406919),(26,76473708765689468830515373),(27,7822338328240803946633),(30,27586958531725566733702461551460960173513735553030),(32,1072111691360620170398830813226),(33,386577385510921004679042064118685341196294),(34,13651113095330943262770),(40,100948516031621766676881415),(46,6494042137350181625991),(53,8892357587951592947865),(57,941344690694856838),(65,12987016787979959246865),(67,15680308985534809243696),(68,6789226076824715755688),(84,127008022913159),(90,1135039062526509102),(96,4612194984014522056752),(97,133056746578090),(98,1835103),(104,1097763),(109,13020487814),(110,13020520582),(111,13020586118),(112,1859718),(113,14905419600110310195234),(114,13020504198),(115,13020536966),(116,13020602502),(123,107214464712872),(126,2089335797133173826439968242941962),(130,648580472641036335),(132,15101263953),(133,10847144912192706764806),(137,36574286124851435380408345),(138,911162559004888579685101207569),(140,1035923583082487942),(141,55919534564749182701256838),(143,11745280145),(148,130870057148278909912268808),(150,833262149740863630),(151,1080992019110232231),(157,72846488431829688402452620),(165,11678351531),(166,15704883371),(169,576512433376944178),(182,37783396492999085888569404),(191,20771479616320842147974504603294384145),(206,8265069165717538734161),(218,480499473734255572127530975720889215369245),(220,12215287987),(221,133053122248883),(222,16241819827),(225,14020088512500852023325),(227,117659959418966),(237,2535600817311215543840439949131810),(244,16980050101),(250,9150675058121249792105),(269,1099011915244781735),(273,172627352576042),(284,1135043461781430389),(285,8486529193589360418918),(288,101167217926320),(293,316950433269001833483308859424),(294,1097795),(301,1427402880242771445066329675245227849688825890),(302,14499591248083033849922),(309,16711647385),(318,138552827887702),(320,12027664488512367419398),(321,12027736546106405347334),(322,1116991675178483832),(323,127008090284233),(324,118211392749703),(326,977398780709625990),(327,1035941177416278150),(328,1035947225669755031),(334,15638126793),(337,136903225057464),(341,76171477310752275358351477),(342,124806650757288),(344,16711647415),(345,1486246156249423882),(349,1139544858761240749),(350,138554573168849),(351,792728102149144712),(352,9335151511563211866284),(356,16980582641),(360,95),(361,118211392749711),(364,1139547609419415733),(367,1026921882392600751),(374,810742502202335366),(376,75264044999737504878420162),(377,8412670175645416308881),(379,91277699689437103546294314),(380,8929260060206710309007),(382,8892357587952331268290),(383,8412728724089973784721),(385,106664977424518),(387,72846193301957052991029393),(395,67294763734656883219930668884222689303),(396,1522279351851835410),(400,15532680976004433985556),(403,878300895263449260),(405,1474709),(406,12685066419),(407,279807093454717274161278091281),(419,1013428126947156118),(420,63140926257734355373421967988236812322),(429,1080992019110232241),(430,9187505488733838868674),(431,8412692696941886718105),(432,1026944424662982850),(437,9335174029561080512725),(440,8929151952371149840465),(444,1139544861915447469),(453,15101239504),(454,1139536065151434946),(457,508960090113040446),(461,1135044011537137848),(469,194620672491619),(470,194621209362531),(471,194621209395299),(473,93694038682141518159069203),(474,16242229475),(475,16242262243),(476,8929151935873978343439),(481,9298249016208954138736),(486,911162558709718156508953706535),(494,15369437304),(497,9298249001915302977622),(503,2454431560583041301546289728946210),(511,1121530462130864233),(514,1080992019110232232),(515,139100503318704),(516,14429634649),(518,9187505488733100589209),(534,61151870920151990288516444850930188331),(535,13429788193594314162220),(538,76171514204269013099806900),(539,2089328376143321538249571944243214),(540,138554371817644),(541,1135039063399170220),(558,941344690761965702),(559,75264524628598617919791298),(565,1085492869623062722),(568,1121523863249158325),(574,14429577351),(586,59490133366271178463879089614196752422),(588,11437828036518419513382),(593,13724936103172250435636),(600,136355885498548),(601,5111783787408652626005323712725159),(602,1135043461848514772),(605,63145794043468081231188187460934246448),(611,1089972277175812262),(619,136901815558313),(627,16711549081),(628,9187577554575086461122),(632,106389641527148872540094481),(635,233105055793214),(642,2596457948433337603579865098092561),(643,16309305557),(644,14315123789751604543522),(645,14942159955973048975366),(646,75264635309063060177043639),(647,15089733908562725388294),(648,15089887040847405711394),(649,9150548930945954291766),(650,133605830336563),(651,123708951281809),(652,3547451),(653,38690090862203211029659704),(654,14499591230488700059682),(655,3350799),(656,3547409),(657,3318039),(658,3547421),(659,9335174022963675136194),(660,14794739135668052885538),(661,237503102304318),(662,3187043),(663,3187015),(664,1139547611231617208),(665,3367551376800435427685103380448792050972033058),(667,9335133493863080468661),(668,10884029409635961733186),(669,3219787),(670,37783396492988639521259576),(673,166584602312766),(675,3547439),(676,13892763793),(677,4722803383716452745248),(679,1878064824006098994),(680,1008905284121591904),(681,3547447),(683,136904298913942),(684,1139544312226742453),(688,1711436585998639164),(689,79173830582305),(690,7379494858986439647366),(691,2028448957264014187361744988487686),(692,14647165200672710262850),(693,3318087),(694,14942313105852063088706),(695,15052993570294320398402),(696,3318099),(697,13355924648406880313355),(698,15436136550),(699,454634856505791655805331191643960242651202),(700,16241442930),(701,15200693644017212915800),(702,2596428235151942711924780267995153),(703,3023183),(705,37783101309046414933098513),(706,113643749955257346237980728),(707,3514703),(709,12987052816776978235417),(710,16107225200),(711,3813882065134531191873349167826144538537771042),(712,1097756),(713,3383639),(714,3449175),(715,3514711),(716,12654745684133082873870),(717,15704572010),(719,15237433987234829746190),(722,309517654397566396361548759069),(723,1040450275608019079),(725,11585118287070851620893),(726,1876102),(729,136905573990583),(730,68009752131186249732046988),(731,4722789855323505516586),(733,684626314707345437),(734,3383659),(735,2973999),(736,125359426699458),(740,15705358563),(743,13614273653677386039352),(744,3481969),(745,240186966904296145429062623246),(746,125358755643542),(748,2454458798286699685742532838498321),(749,2353044269853599608671035514503206),(750,3449203),(751,1589834447854518322),(754,67798133153083089578344858618671038514),(755,1859759),(758,4612231017210527072316),(759,76171514204269010885206196),(761,72543518999077242902093974),(762,12416606359),(763,118759605215385),(765,14020102025498287628317),(766,209465555796030),(767,1121530463204958380),(768,93695994050526330485137430),(769,2535600816102142132265419658395682),(770,10201063448),(771,1135043461982617785),(772,12416630963),(773,4722929496601989464126),(774,230906032537662),(775,1026919683100868776),(776,810742502202212376),(777,37783396492985339308638264),(781,8486331036855090684078),(782,1053941280395296874),(800,10201645080),(801,8412589094906856038568),(817,316950433158366405036788400176),(818,8965950886371300622508),(834,927840490828922958),(835,819754099772031030),(836,38689094494803559316799526),(838,1097786),(839,8486430115490425069607),(840,282281160218219458583758716934),(841,11437499272096421175334),(843,8412728726838417309849),(845,9187505493132019597506),(847,8264952085322104832046),(849,15101198425),(850,1941677),(852,136904768684201),(854,1026944424662859970),(856,13208386729564038815782),(858,499761),(859,16644096120),(861,1135006073687965820),(862,13208337187767973437478),(865,1035926881885814886),(866,11677712430),(869,1139547611231748280),(871,12214329391),(872,16712081577),(873,1906744597028558015456429025345550),(875,9150620988537844391975),(876,14430118089),(911,1540153),(979,8264925050529462878257),(980,12322934001327489499206),(981,125358889902274),(982,3383655),(983,136904298651801),(984,2941231),(985,9150621011627119288416),(986,9150621011629736509529),(987,9150666047626010296409),(988,3449209),(989,13909421554458692288560),(990,3481903),(991,2535581007247054731934273276076046),(992,2454451367623817491130021256298518),(993,299615645461932319828600889361),(994,1909594969065898043),(995,13872496542763753201752),(996,227057741840446),(997,11812544665),(998,62871522110316104501043340),(999,4722803383715915874336),(1000,38689205319405182097276960),(1001,316949223900487379383126261798),(1002,2821383229231218345352824284165696043845378095),(1003,3481959),(1004,316947410622438425180156444710),(1005,36574286196931022201487422),(1006,136901480038566),(1007,202868486029374),(1008,235304079048766),(1009,10268819591),(1010,106389641527148872540037137),(1011,14497276057),(1012,91277847263391892245962766),(1013,133605831155925),(1014,12416393279),(1015,14020088512500382261301),(1016,13577348635934796931113),(1017,1085467577835462710),(1018,316949224232551299505336025136),(1019,309521583996834513706558095408),(1020,13872496542762679066649),(1021,123709018415257),(1022,38690238436155798961217565),(1023,14429659278),(1024,14362394710),(1025,921139219441970303187357696050),(1026,12214911030),(1027,16912531580),(1028,3514721),(1029,3481935),(1030,316943783365292170086168641550),(1031,125909182128248),(1032,16174743721),(1033,132506252411081),(1034,136904701575337),(1035,3449143),(1036,3416379),(1037,15033483360),(1038,138551150149809),(1039,16912941236),(1040,1491123),(1041,2028448957264014187371642338213922),(1042,8412728724089973891266),(1043,9335079445721628926146),(1044,1035935120370294823),(1045,16711983320),(1046,15369625702),(1047,128108205899977),(1048,9187505493131415617730),(1049,466993),(1050,954875284611940486),(1051,13577312604388730871887),(1052,2213875031463086571542),(1053,38689094494803559316766734),(1054,100615582810248),(1055,16979976365),(1056,139103523373250),(1057,12617949337),(1058,101716369547318),(1059,1364624775980736554),(1060,3416445),(1061,1116976279464910935),(1062,118759605084296),(1063,963869287847886934),(1064,14315123807345938333762),(1065,16980418748),(1066,9298280542513307353304),(1067,16309330098),(1068,91276814245717717129936913),(1069,118209782136966),(1070,14430003350),(1071,8634112112688173015079),(1072,6125867125761139547940346212507662),(1073,1139547611231699122),(1074,15975159617400802197518),(1075,3383631),(1076,2892111),(1077,12617908281),(1078,9298172437973059895374),(1079,138555109933185),(1080,136355549806721),(1081,1117015865105063990),(1082,16174776493),(1083,16980517037),(1084,1135039057694302232),(1085,12282175624),(1086,1548437),(1087,13208413754460270542886),(1088,109412398870107956040917039),(1089,13825523790),(1090,8634085096041432768608),(1091,1117019166458519654),(1092,1990885),(1093,16711983288),(1094,16309305526),(1095,1414189110893436975),(1096,10067517575),(1097,1116994424628682904),(1098,1035925232752582790),(1099,138551150190764),(1100,15200693644016407478328),(1101,228707009282110),(1102,13909421561056567590972),(1103,16443654333),(1104,12617900177),(1106,114852675792886373519163437),(1107,1053965464549842987),(1108,3416435),(1109,123157047533664),(1110,91277847263391892178780174),(1111,113643749955257342412333097),(1112,14351864145614343323654),(1113,1761463),(1114,138555110088899),(1115,11208343687),(1116,153522700935622380045549748238),(1117,20106946762926914808466907235166257186),(1118,139104933011682),(1119,1135008273248100519),(1120,9298244481826961064105),(1121,138554639843497),(1122,1116988373153439787),(1123,188431),(1124,9298276032309361516649),(1125,14429569159),(1126,13208332681418425950255),(1127,15200693646216236204092),(1128,13892763783),(1129,3481963),(1130,113643749955255696299327544),(1131,1666466560019808306),(1132,8855364996965891448886),(1133,13651108582383788974135),(1134,1414193508939948087),(1135,3416427),(1136,13825065023),(1137,106664977424550),(1138,38689574254271261716135983),(1139,8486511180284925698087),(1140,9298248997517256466510),(1141,2535581007851665260734022372622370),(1142,13892788359),(1143,8006823787225169404044),(1144,12617883793),(1145,4722789855323438333994),(1146,1711436585461702716),(1147,15200662114420969373776),(1148,13577366650333239574576),(1149,3449191),(1150,9298194942231261364398),(1151,100949106390486919353589774),(1152,8412728726839155589314),(1153,38689094494807957900247062),(1154,76171514204266814009647305),(1155,113643749955257344492765209),(1156,4125806661722910743014263376384913609589063714),(1157,75264635363109006095352008),(1158,1121515066820534441),(1159,316949223531480426020239458329),(1160,1507377),(1161,1482928),(1162,131953543463056),(1163,1080965077316993168),(1164,111225898279992691517685777),(1165,16616688732438838669006218255830958086),(1166,37783101309060161110409278),(1167,14497276039),(1168,1116996073896181912),(1169,1135043457754497176),(1170,1035946125620854918),(1171,1089970077414260850),(1172,1761415),(1173,15101264077),(1174,1117016417008984216),(1175,1026919682966675591),(1176,8412589094907325849775),(1177,1507501),(1178,7674764365755724210318),(1179,1441849),(1180,1080964527561056400),(1181,100949106403997718168330257),(1182,15975159621249294188566),(1183,8486475169637231820994),(1184,14430027865),(1185,8486331036855090659496),(1186,13208413754460270772294),(1187,100617260703910),(1188,1099011914909278389),(1189,1121529913046130869),(1190,8633927503594411835534),(1191,98967590600762),(1192,1761343),(1193,930969599633468180381940777009),(1194,13466573562360965169186),(1195,8633909488645945237646),(1196,113652604392412726822567977),(1197,11745280135),(1198,16174776465),(1199,11745304711),(1200,309519165923775795572653817873),(1201,1139544311555596466),(1202,499769),(1203,16174743697),(1204,16309305395),(1205,1080977166776803345),(1206,14429905030),(1207,279807093454690238819551412241),(1208,127008090284167),(1209,15101255881),(1210,83569393745953),(1211,136901815623856),(1212,1002769215217660021804796280898),(1213,133056410607751),(1214,1099011912761753775),(1215,11745239063),(1216,136904768684185),(1217,1139547610493149365),(1218,123617129618052973334986786),(1219,8486466110754688671830),(1220,1612416766616059942),(1221,100067303350335),(1222,38689906390261073732845630),(1223,101167352037529),(1224,1121521666642092226),(1225,819754099772031039),(1226,6715407572583371309198),(1227,282281160255261575416230772770),(1228,133056746577963),(1229,1121521663957368967),(1230,134156727959782),(1231,9298248963432396005392),(1232,1974499),(1233,1139547611231781052),(1234,8486321992267675230262),(1235,792728102149095559),(1236,6715263404610951700495),(1237,16711549097),(1238,4103511361873140073949342960675779005915660322),(1239,15100223569),(1240,299615645646399760565159534609),(1241,9187577558973266985127),(1242,1585329197751590944),(1243,111225898316026438285582384),(1244,13355929156955920621615),(1245,12359597778953730048014),(1246,819754100107386934),(1247,1116976276444995642),(1248,136351187124344),(1249,37783101309056862575353898),(1250,12282364073),(1251,1008923974476701785),(1252,1117015867252736089),(1253,1117015865172361305),(1254,10268893238),(1255,12282355881),(1256,8412728725739174199490),(1257,7896134288640320413774),(1258,1103483076057931942),(1259,8597218685024632160450),(1260,8634085116382599127127),(1261,139100570378413),(1262,4624946526731039330177480918401192),(1263,100065827020854),(1264,10268844167),(1265,819708462119526425),(1266,16712007861),(1267,123709555335313),(1268,38689205319400233086746641),(1269,1139547611231772903),(1270,16711606448),(1271,851281496925184150),(1272,75264635363083714307678375),(1273,136905506881717),(1274,38689795628729637011718161),(1275,963853888912629777),(1276,4722929484504072863773),(1277,8412728726289198366865),(1278,5030592243526353851610422219096120),(1279,13872496542763753201720),(1280,896375582583995310105178890287),(1281,9335016375533220200534),(1282,16711647413),(1283,1418702610219556924),(1284,127007955173462),(1285,2028404386284037923464322595741730),(1286,70372771192882),(1287,767587506352784562592520912911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261100,get4 s2261100 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261100 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a20a8c2331405 0x223c3ab81fd8762 0x1d54015889b1032 0x14040a985010022) (w 0xeac24b847e8023 0x1d6a1fbc5af01c6 0x206400888a391ba 0x1b8c37e802b1136)) (q (w 0x140406281c70d8e 0x283a008c74f0eba 0x10cc2e44a038056 0x213c0d389a310c6) (w 0x84410a81df02a2 0x40c1e587d503ee 0xac371852b0aa6 0xac44d88191146))) (q (q (w 0xb243ac85030dc6 0x228e1fe85fe8fab 0x122a507c23502a2 0x10744d14a11894a) (w 0x12941d38a0f1372 0x234c509c487141f 0xac0d3821f0aba 0x27ac3ab8147094a)) (q (w 0x71c36386fd04fa 0x1d3c3ea87551422 0x71c363827d018a 0x54a3eac0110dfa) (w 0x1f543ad8a118362 0x140c06286e30dfa 0x9f400882c90eb2 0x5040ba40118e9e)))) (q (q (q (w 0x5f23eac02b02ae 0x1d74015821d1406 0x102c24a4a038206 0x51c479449588ea) (w 0x26142d884950eae 0x23ec3ea8a0303be 0x14ac30685470aa6 0x1a643a8875d0a02)) (q (w 0x40c3a780c50056 0x84410a884e892b 0xe9c1e983e70d96 0x23ec4ce88bd0866) (w 0x268c3ac85030c1a 0xac24a82c9094a 0x1d3c062827d0dfa 0x40c1e58011044e))) (q (q (w 0x12560e386c70dc6 0x1a4a4cec02b11e5 0x140429585530e3e 0x280e113802b0eba) (w 0xbac2e1852f0501 0xf54234842d05c2 0x23c10142818a06 0xfb4294803d0aaa)) (q (w 0x40c0bd800b0502 0x614121403d8382 0x26740a3803d011f 0x1f5434981e503ee) (w 0x151c2a988fb0b96 0x140c295860d0f92 0x280c25b82c90eb2 0x40c24a875b0362))))) (q (q (q (q (w 0xac34c87510e2a 0x71c36386e30dfa 0x1d3c062827d09b2 0x22ba01ec011044e) (w 0xfc277891b0922 0x80e4dc8417083a 0x124429187f90131 0xe9c1d684890b5e)) (q (w 0x2c0fe87570406 0x5d40c2886b03c6 0x69c0d7821d02fa 0x89c34c87510e2a) (w 0x1ee42a9889b11be 0x14ac2a387d50c1a 0x1d6c015875d0a02 0x4401e87551406))) (q (q (w 0x71c36380c50e9e 0x126413e86fd0dc6 0x154c00882270dc6 0x1d3c3ae85010a56) (w 0x26637e802b018a 0x10544dc803f0d21 0xac0ab815b0fd2 0x1fa4248895282af)) (q (w 0xae401f84ef085e 0xeb44dc8417083a 0x1424288852d0b8e 0x11143ab81571236) (w 0x6a40d7821d03ba 0xac34c87510e2a 0x4043aa822709b2 0x28220abc47501f6)))) (q (q (q (w 0x1d540ab899d028e 0x14ac2a3889b11be 0x55e015860d0f72 0x6c4015850111e5) (w 0x125c28841fd8eb6 0x2041d584810b62 0x226c45483f7062e 0x1c7c48142038056)) (q (w 0x5041fb850b0406 0x6c40fe8147028a 0x40407d81570eb6 0x140444d88a90132) (w 0x1a643a887150eba 0x1b1c37186fd0056 0x1d3c062827d038e 0x26601e8011044e))) (q (q (w 0x27ac4318a0f0ead 0x1b8c0d381b10eb6 0x1294509875682af 0x71c36386fd13d6) (w 0xf43aa809904fa 0x80e2d885e483fb 0xb84177800b00b1 0x48c093817b08d2)) (q (w 0x514101851f0a22 0x7940e0899d028e 0x1a643a887d503be 0x154c2a3889b1152) (w 0xac3e485cb0a56 0x55c479400b8a06 0x1d54015889b11be 0x704040860080b3)))))) (q (q (q (q (q (w 0x12041d585b10a1e 0x50448481c508fe 0x3ec02c8147028a 0x7f43ad800b0202) (w 0x237c454855302ae 0x1d4438a889b0a56 0x1b8c37e802b0d32 0x1d5400880c509b2)) (q (w 0x71c363803d096e 0x26416487590a06 0x1d62005c74f04fa 0xedc1f240118336) (w 0xe14005403d888a 0x51c299400b84fa 0x206180830680b3 0x270a04cc1b71285))) (q (q (w 0x73425940c58752 0xa9c1ad41239366 0x134a0a0c5310d96 0x260c2578405054e) (w 0x7160db896282af 0x31a0e3c955085d 0x151c01587e90096 0x7240e781ee83fb)) (q (w 0x87601587c88407 0xe3213ec10d098d 0x1fea140c527060a 0x6c0f64301860a) (w 0x250a00dc1c901da 0xc1e10683f9032e 0x824427815111e1 0x54218bc00b040a)))) (q (q (q (w 0xc5c1228249033e 0xd2c171874a862f 0xcda1adc39d073e 0x23321d6c24f04a6) (w 0x100c26a43b784f2 0xd2c31c43d584e2 0x18d21adc35b073a 0xfb64b5862705c2)) (q (w 0x1da20dac1b50105 0xb8c4e943f989f6 0x190a201c7cf0a96 0x40c41d442d81ee) (w 0x1256444877e8903 0x126608182790fb1 0x147e08189bb11fd 0x12fa291c111098d))) (q (q (w 0x1a294c3c1077a 0x12b4269452f8006 0x14c64628796895b 0x1e3a299c60308d1) (w 0x164c2c745559276 0x40c35e458f90ce 0x1d1420f87468b27 0x179600185908b8f)) (q (w 0x208a321c0030b19 0x1a4635787790e56 0x96e13c834b04b5 0x13421b5c36b07a9) (w 0xc3c2b343d58952 0x10b60ae842c8acf 0xd235ec1030d61 0x27a43144035846a))))) (q (q (q (q (w 0x1e4c16487968d8f 0xd2c28d46e38f32 0x1c1449d86208e3f 0x8d411982ac8ea3) (w 0x3c411982c08f73 0x140c27e879e8fab 0x1c240a387928fb3 0x20ee0c6863a8ff3)) (q (w 0x1efa421c2331085 0x1cf4315819d00a6 0x3b407881a490d7 0x22e60a388b8915f) (w 0x189a082c1050e11 0x1b12462c747031a 0x13ec40646cf8d9e 0x1d3c3b78765033a))) (q (q (w 0x26e2406c73d0ed2 0x66c12148f38752 0x190e3bd86429213 0x1d2a4a9c2790f15) (w 0x1c324aac64d06ae 0xd5c30a496b86ae 0xe7c4aa82e30c72 0x18bc2974983873a)) (q (w 0x18f406786168a5f 0x32c2f245bb8b76 0x8d447849bb8c22 0x25ae4b586469387) (w 0x27a632f834d0ebd 0x26aa4f5c9b50cb1 0xb843db4a03833e 0xe5c1ce839f12aa)))) (q (q (q (w 0x20461048810873f 0x19ba4aac34d0ca9 0x19f2504c64d0196 0x19da507c6590196) (w 0x26ee4dd86110196 0x1d72509c203098d 0x138a2aac6390aaa 0xf8e3af875d07c6)) (q (w 0x218a50ac3dd0c1d 0x3c401a4a178c1e 0xd0c0148924806b 0xc9449f402983e6) (w 0x1f42192c60704ce 0x183c332460785c2 0x8143324925840a 0x1d2417186368ccb))) (q (q (w 0x1e7c29e879a9433 0x1c3c0a387989437 0x14c4062879c943b 0x1e943d0878f0f2e) (w 0x3b429140c58e1a 0x188420f88f28a47 0x18cc31a86370c76 0x286e50d879c91e7)) (q (w 0x36a484c2351211 0x226250fc0f70006 0xf6424348998f92 0xb02510c4a50d96) (w 0x8d41bc42bb8576 0xd0c14d837e86f3 0xfa444c429b867e 0x1c243e1862086ff))))))) (q (q (q (q (q (q (w 0xde23e1c70d0e0a 0x181c32143798962 0xce414644b18d0a 0x121422583e5004e) (w 0xff40f987dd09a2 0x692088c111102a 0x14cc233416582ca 0x22bc0eb8976851b)) (q (w 0x1e744fa863887cb 0x6343ef8918890b 0x222c25984c68a67 0x20560e489428fbf) (w 0xfa4177818d08d1 0x67c04c823693eb 0x26612282491266 0x18ca511c1bd1285))) (q (q (w 0x26da512c62111ca 0x23942e58227011e 0x1aec3b9841f0f92 0x183c321861d129e) (w 0x250c0d381b7142a 0xf0c0224a2782d6 0x15f2514c79b0f26 0x107c3054a2b831a)) (q (w 0xd6c363873a945b 0x1792517c7c90b3a 0x29c01445e58cee 0xa42018a248053) (w 0x89c0d385bb0882 0x12dc50a819b12ee 0x5ac21e88fd036e 0xa45174403887e)))) (q (q (q (w 0x10fc2dd84030882 0x230607588c08807 0x14c13c834d0ba5 0x110401486fb0dfa) (w 0xac310802b0e0a 0x2304201802b0c8e 0x10fc2dd88fd036e 0x14c21b440382d6)) (q (w 0x188438286fd0df6 0x134221bc54b0056 0x72412181cd08de 0x5ac47e88c31446) (w 0x16742dd89828ba7 0x162a461c4410f92 0x1c341d484930bbe 0x1c3c38387050e16))) (q (q (w 0x174c461802b0c8e 0x5ac2dd88fd034e 0x100e21f843d0806 0x16ec1cb89c90a95) (w 0x174e20f89b08b17 0x177e32c834d0eb1 0x5ac2018111122d 0x185c177867c8223)) (q (w 0x260e4ec87569187 0xe5c08889cb0a95 0x63428241118b76 0x1c3c31087070e12) (w 0x16ec08885058056 0x1bea088c403088a 0x152a4d8c6fd0ea2 0xd344f549cb8b76))))) (q (q (q (q (w 0x16ec3e486c70b3a 0x191c1a686fc8d8f 0x272c36389d293b3 0x44422380290806) (w 0x276443487e48d8f 0x1c2437e86fb0ea2 0x1b1c01586470c42 0x111c20181110052)) (q (w 0x1b1e0b584508053 0x19c23a8c7fd1185 0x1f3a3f2c63d069a 0x276426984910ea2) (w 0x16ec2a5834513d2 0xa2445f81188ea3 0x1b1c3a880a703e6 0x5ac47e81b70806))) (q (q (w 0x174a088c0290222 0x1c1c384870d031a 0x152a08cc6470c42 0x4442c580a70812) (w 0x16ec01485050b76 0x46438740298806 0x23f445782408223 0x27d430a41198fbe)) (q (w 0x1ed43db85d106ae 0x4642a584f7090a 0x100c1cb816b088a 0x1342120c5bb0052) (w 0x6d2144c5ef07ca 0x1c04345870d12d6 0xf9c144802b0dee 0x20c2d185d108d2)))) (q (q (q (w 0x1c2c38482ef031a 0xac38786210cd2 0xf7c263408382d6 0x152c1a284d307ca) (w 0x20c2dd816b0512 0x36a0dac0290806 0x272405381f310ba 0xe5c4bd81b51396)) (q (w 0x36e20180290106 0x174446989f511e5 0x31427b87b50f6e 0x90406d81190a96) (w 0x100c01485bb0106 0x23f2014c39702d6 0x6dc10181d70436 0x9141248199046e))) (q (q (w 0x238a041c02902d6 0x224206dc303022e 0x98c18141198146 0x134405383fb06f6) (w 0x75c4f788fd09a6 0x9240cc82370392 0x17b20dac1190562 0x1a3440386b70056)) (q (w 0x91411382418af2 0xa404181b50232 0x902014c16b072e 0x1a344038591045a) (w 0x283c1c98a088107 0x20f2120c54b036b 0x72c12f85230072 0x8418182f9037a)))))) (q (q (q (q (q (w 0x6f604e80c703e2 0x914124801b1039 0x69c4fc41cb813a 0x7c434688070b22) (w 0xa404e81cb13c2 0xa263e186468053 0x172424742ef8056 0x152a1bdc43d087e)) (q (w 0x111408883e58056 0x82c1cb89c90b76 0x152a088c029041a 0x27241bd811105de) (w 0x7dc1cb80a703ce 0xa410585bb041a 0x152c015868c85df 0x16ec10683971392))) (q (q (w 0xbbc42d80290416 0x121c220832485df 0x442192c43d0b92 0x2a6177843f0152) (w 0x1bf44d8886906b5 0x11041928a2f0056 0xa6a088c0050b76 0x28c1cb891f0646)) (q (w 0x444144802b0b16 0x82c0fb82ef0152 0x2492054c029041a 0x82410688b501ce) (w 0xea088c1190b5a 0x1de03b807b054a 0xfa403dc02b1131 0x1adc346858d0513)))) (q (q (q (w 0x444054429b8aea 0xac29e40a98052 0x15e435b868d100e 0x1c34249811285df) (w 0xac323870f0e16 0x27242dd854b0227 0x7dc1cb897b12da 0x2a4014820d0416)) (q (w 0x16ec089858a864b 0x7dc105820d0152 0xbe406341138052 0xc9408980a705f3) (w 0x20a089c0a902d6 0x2a408980838232 0x1d2a014c029041a 0x18da054c63900a6))) (q (q (w 0x5c03941138772 0x886015822080e7 0x87a112c02b0449 0xac3f4421f8056) (w 0x8ee3b9823a864b 0x14da1dcc39511fd 0xb2401a4403839e 0xde60788378806b)) (q (w 0x17da035c25f00d5 0x100418344098426 0x121627f89b6860f 0x2412282c4ff13e9) (w 0xac3df453784d2 0x16b606785d88b17 0x282a00dc1cf0035 0x8f424045d381ae))))) (q (q (q (q (w 0x71e1df81c68903 0x15f22ecc02b10c1 0x35c48d457d8a06 0x16de01585b681af) (w 0x17ba24cc3950931 0x3ac4ab45ef841a 0x12ce44584b28bef 0xd6a091c88b0245)) (q (w 0xac435435b8722 0xa3627c828c8723 0x163a021c0c90085 0x13d43674395872a) (w 0x1ae134806a89eb 0x14da2c7c02b0c01 0x13ec33145378542 0x126611e84988c03))) (q (q (w 0x96a28fc23d0a3d 0x15543a5425b8a06 0x198e17182cc8aab 0x1d1c3a188e90f8d) (w 0x1e74514878a8d8f 0x1d641e189068d9f 0x19021e1c6590f3a 0x18823a8c5910196)) (q (w 0x15f23dac709065e 0x1c34310818d07d2 0x18823dbc7090e0a 0x1c24382870d0a0a) (w 0x152c2d1802b0ba2 0xac4a747bf873a 0xfd445d44b18962 0x16b40a7842107e6)))) (q (q (q (w 0x253c0c6896f0afa 0x1c0438686210c8e 0x1c2437b870b0d16 0x1efa2bec02b0e0e) (w 0x16b6124819f0a46 0x253c30e81470b6d 0x8cc11385ad0f87 0x16b60148245046a)) (q (w 0xd144e4809d0be5 0xcac41e45f38492 0x9240cf81330b76 0x14aa3f4c2450466) (w 0x187404e802b03fa 0x16b43f489bb129e 0x8cc11a81850be6 0xa41cb82450492))) (q (q (w 0x15f42a545ad82d6 0x26e423b82248afb 0x1f4422b851911be 0x22640a3852b1136) (w 0x249c30e802b0e3e 0x270c321894f050a 0xe5c4e4857d062e 0x16ec4e189ba88ef)) (q (w 0x824102820b08ee 0x11de01485ad03ee 0x12c22bec12b098d 0xde42be84b1888e) (w 0xe5c2f9824908ee 0xa4122823302d6 0x5ec07c81ec8b5b 0x54c2a3804b034e)))))))) (q (q (q (q (q (q (q (w 0xac04e852b018e 0x16b43f4894f1376 0x9241138233030a 0xa423b8379048a) (w 0x27244dd84b082a7 0x54c10482050416 0xa41cb847706f2 0x8cc0d087c282a7)) (q (w 0x9144848249044e 0x8241f2894e83db 0x7b410589c9040a 0xe5c0148153087a) (w 0x81410588771376 0x54c21e81ed0412 0x3dc06d41538052 0x8d4263812b1446))) (q (q (w 0x83415882490466 0x54e014816b02a6 0x188437d80530cc5 0x1c240c687b487cb) (w 0x96c31344778c42 0x18d431186190c62 0x24ec3a344b18c52 0x14143aa45ad8f16)) (q (w 0x10642e446638eb2 0xc4425083208833 0x974000851d010a 0x5dc08585350cd2) (w 0x108c2078053055e 0x6341f983f50842 0x1bec1f280511456 0x1c34383870908ee)))) (q (q (q (w 0x1bdc34587010c42 0x151c2d0802b0dfa 0xe842ce88670b52 0x14ec29a400187da) (w 0x9ec08581450566 0xb3c0bd81790572 0x1f42028c053059a 0xf2c22583ed0002)) (q (w 0x17ca000c1d90f7e 0x2712042c9c90416 0x25a44ce410b833e 0x7144a7861d028e) (w 0x8140f441778b92 0x16ec095898e83d3 0x16ea12ec249122e 0x412ec25d0416))) (q (q (w 0x60b58397010a 0x16ec220843f086d 0xa140f6834b0416 0x443b8811109e) (w 0x1a12000c02903d2 0x190c0bb844b0726 0xa141a5894f0056 0x145438f4177862e)) (q (w 0x7b411381f7043e 0x51c28c817712ba 0xa1430e802b0a56 0x270c085894f055a) (w 0x7a40a98001062e 0xfd402840018052 0x1414515832f0e86 0x12c433185ad031a))))) (q (q (q (q (w 0x151c43385d10aaa 0xac2d4859d0b46 0x9741f687b70742 0x111c205847503b2) (w 0x421e8085088a 0x1460b5839702a6 0x15d4068824d04b5 0x42c14286430d0a)) (q (w 0x14408c83171386 0x102c2228447087a 0x7a40a984750002 0x28840a040018052) (w 0x410682c90492 0x216a000c02902a6 0xa605380c70042 0x17b2000c8b30001))) (q (q (w 0x5fa028c02b045a 0x11a424f849d0402 0x21625f84c508ca 0x107427782270445) (w 0x1d943ed84850922 0xc94029873d0896 0x14ac2e587bd0a32 0x1db40a387c909ee)) (q (w 0x15fc1dc40a78056 0x54e029846901a3 0x1cf40ce87650f66 0x29c3b38447088a) (w 0x29e315816b0f4e 0x109c18781ab07dd 0x26e44c6847f084a 0x13dc46984930752)))) (q (q (q (w 0x197a0bbc60d0bba 0x34448c417f86a2 0x1d9c222876481a3 0x104c0b883d283db) (w 0x14c39e41718752 0x10f42228447101a 0x80631586ff0056 0x51c3fc818d0c65)) (q (w 0x16f40b887c8849b 0x107c24285cb0f5a 0x72e10581ca82e3 0x1bfc01587db1392) (w 0x1db43b5876f0926 0x148c48b425b8ed2 0x124c4fe81f704bb 0x1d943b6876b0ede))) (q (q (w 0x1bfc015816b04b6 0x82c0de425b8002 0x206a0dec16b04b6 0x10f43b3425b8232) (w 0x1c644e484bf02ee 0x1dbc249874f0d3a 0x8742f4802b0eda 0x1dac00086ff0eca)) (q (w 0x6f40e5843f0002 0x5c20bbc00104b6 0xb5c3dd417187d2 0xe2c1be41bd898a) (w 0x24b418681cb874a 0x1d640b8875684b7 0x8da159c75f0eaa 0x9141248161115e)))))) (q (q (q (q (q (w 0x17b218bc16b0623 0x414123802b044e 0x8742f44321830a 0x1ea197c7090786) (w 0x197c38788c906a2 0x1c140b8870680f7 0x195c08488f882e3 0x146c2e8834506a2)) (q (w 0x124c0b8802b0f8a 0x20ea03dc2b300f6 0xcbc062807b0642 0x574061407b82d6) (w 0x4260d28165018b 0x184c0aec9bf0df9 0x106a0b8c5ed0056 0x91c44b815f02d2))) (q (q (w 0x5dc49c807b0212 0x8240fb83b502d6 0x7d444c407b862e 0x1c2c3cd83510056) (w 0x1ec32d875b0f42 0x5ac49c831703ee 0x24e442582ee80f7 0x5ac12e81f712f6)) (q (w 0x1ee03d897b1002 0x21ec06380710491 0x1ea038c09d0416 0xd4428d407b8106) (w 0xaac142884f0056 0xa6a041c94f0c22 0x1c401c41099096 0x1ac43d80c7002e)))) (q (q (q (w 0x31a038c811013a 0x1e4212ec0a30042 0x97c07442ab887e 0x17b4398425f8396) (w 0xe0417e87390e6a 0x3d412f868d0056 0x9741138161046e 0x97e03882450492)) (q (w 0xe9423982a70395 0x1d7c1dc82aa8567 0x5c431d886d00a6 0x1adc15982d708a6) (w 0x1a3401584f71016 0x28c4bd82f882e3 0xc240b885788557 0x89c0b482b30556))) (q (q (w 0x814041819b048e 0x2044038825f03ee 0x1ee0b5817700f6 0x5c644c853d1191) (w 0x17ba0bbc6970749 0x80a12fc0ed026a 0x250c0eb84d107be 0xac40b082370392)) (q (w 0x5ac106824904be 0xc1c268407b80f6 0x97e10681c903ae 0x924000857d0aa1) (w 0x7a41228235070a 0xfa402c42ab80f6 0x1d9c24b87bd07ea 0xde44fe84f71132))))) (q (q (q (q (w 0x15444e4802b029e 0x1d843b587690dfe 0x6141c2876d0d3a 0x7dc104820b048e) (w 0x7a40ec80010556 0xe142a8405980f6 0x16417cc23505df 0x7a400082ab0412)) (q (w 0x4177405980f6 0x1640f4881110ee 0x4ac50f405980f6 0xac41248235098e) (w 0x7a402c820d1116 0x824122405980f6 0x1ecc225839080f7 0xac10088990ece))) (q (q (w 0x15444e486ff0332 0x6143b6876f0ed2 0xadc12a85388557 0x23e44408415001a) (w 0x36015841f028e 0x187422287731249 0xfa41f9849d001a 0x1ef446983bd07ea)) (q (w 0x1f1444c851b0ba2 0x18444a783510056 0x1aec142884f0c86 0x8140fb805903b2) (w 0x11c4bc42b78416 0x2124071806f09be 0x173411780c90a42 0x23e406086690bae)))) (q (q (q (w 0x112c37d82e500a6 0x1fd438283f507e6 0x191c383841f0fee 0x1a2c37b87010e1a) (w 0x188437e89bf0e12 0x173c48c40478056 0x111c38286fb07d2 0x26fc3108047088a)) (q (w 0x1bf4386870f0e12 0xba441140478056 0x127c24e83f507e6 0x1c1c48380850c02) (w 0x1a2c38489bf0c42 0x1c3438787010dee 0x17a42e586fd0c8e 0x1274006406f8f92))) (q (q (w 0x23241fa83e907e6 0x172c44c851b0a52 0x226c46f87c90bd2 0x1802006c4f70f7a) (w 0xd441d2865f05ae 0x2202042c00d068a 0x1e943c7841f079a 0x172c0a38689010a)) (q (w 0x21644d88df0f92 0x195c3c4835106fd 0x1212042c0850f2e 0x1d743aa8757083e) (w 0x1f242e580850ebe 0x1fbc1dd8996810b 0x8be20f88810fe2 0x18ec029844b0e99))))))) (q (q (q (q (q (q (w 0x1f242fc85cb045e 0xc941e5889b11be 0x1a2406984f70f7a 0x112c0544307828e) (w 0x13dc3de8325060e 0xa34174856c862f 0x12741fa83f301c6 0xd444838899093e)) (q (w 0x1aac39386570eea 0x1e5c3cc87570c66 0x172c0ec8085062e 0xa0a042c7c90bd2) (w 0xcd42b583cf052a 0x14c027812101c6 0x1a2444c849f011a 0xd4448381fd064a))) (q (q (w 0x196431a87930ff2 0x1e7c3ac86af0ef2 0x1ef403780850f3a 0x13dc29585e90b2a) (w 0xa32037c7c90c1a 0x18c4353874305ca 0xfa424f849d0e46 0x1f242e588990a36)) (q (w 0x195408a864c810b 0x21446441218c2a 0x45439d40859132 0x2141a886290eaa) (w 0x2163e485cb0242 0x1d2c08ac2e50771 0x1d7431c878f0152 0x13dc40580850153)))) (q (q (q (w 0xee416e8690810b 0x202c1f8849f093a 0x14c27b88990a36 0x18d43c5874706a2) (w 0x1e743cf87590cb2 0x111c12d8293010a 0x664023806f088a 0x61423a82b7029e)) (q (w 0x7dc102820b0556 0x16403d8247048a 0xb942c540478002 0x12340f380c68243) (w 0x12443de83250096 0xd44015851b09ee 0xab4427894f0c3a 0x6140cd8611050a))) (q (q (w 0x91c0fb82050416 0x1ec023843d048a 0x239437f404780b2 0x3b411b407b8ece) (w 0x1bea0fec04702c2 0xa0e38787070b06 0x75c101821b1285 0x5844a782ab836e)) (q (w 0x164023823f05bb 0x86c10142e982d6 0x51c30e81b703ae 0xac2958a270082) (w 0x7f40c2822705d2 0x1640238161047e 0x14c17280d083fb 0x1c1437d83e901a3))))) (q (q (q (q (w 0x1bf438687090c42 0xba61d687148437 0x2a418bc2930691 0x354174893904b6) (w 0x202c2fc85950082 0x1f143e4860d0a56 0x474222844702d6 0x1d32054c02b0216)) (q (w 0x18ec464879101a2 0x80411380a90ebe 0x4ac0f9808d0002 0x1114223810b0436) (w 0x614023823f03fa 0xcd44d783b88153 0x183427b85951016 0x1e2c3a3805304f2))) (q (q (w 0xac05487590c6a 0x8040f9808d0436 0x614000810b0256 0x11142238047047e) (w 0x26448b40a983fa 0x8fc0fe84450152 0x266023805902d6 0x44438482830c41)) (q (w 0x89c3fb87050896 0x1c24387870d03ee 0x82c37e89bf0e0e 0x16402380990492) (w 0x2a408881048153 0x2a602c80990492 0x1d9c4e383070019 0xac0ec806f0eda)))) (q (q (q (w 0x7dc23a80010222 0x2a410482b7029e 0x264124820b00b2 0x1be3fc8222801b) (w 0x226c40c8227001a 0x3602380a90056 0x127444c86030bf5 0x195c4838351093e)) (q (w 0x1d5c35587270cf6 0x1f242fc85e9111e 0x346015889b1032 0x88a06ac1110c71) (w 0x63406a80d1143a 0x206410581f7044e 0x11c124802b1136 0x2064006806f00b2))) (q (q (w 0x89c054802b1136 0xe92006c0470132 0xe9c16b84b50fd6 0x1eb42e8894508d2) (w 0x9e426285e90be2 0x26fc38286fb07d2 0x1be37e86ff0e1a 0x2a64e387b31131)) (q (w 0x1c8c35381db120d 0xfd41f483f30caa 0x1f32068c46708d2 0x261a06ac3a511de) (w 0x35416b846901a2 0x1f242e885e90152 0x6f2068c02b0f8a 0x197c46480d506a2)))))) (q (q (q (q (q (w 0x346068876f0ebe 0x11a421483eb0aed 0x174440584670636 0x1f1413c82d705fe) (w 0x1e943c7874b01aa 0x1db4399875d0f02 0x1bc015808501a2 0x415b80f302ce)) (q (w 0x924105820903ee 0x111c20580470132 0x1640068445116a 0x17a40b7859e80df) (w 0x35426287d305ae 0x4140b383e904f2 0x253c4df87050df6 0x21637e86ff0e1a))) (q (q (w 0x188c30c831704b5 0xd441bf877281a3 0x8240fb8611124a 0x17ec33c41118416) (w 0x23aa08ec3e908b2 0xd4424f86490c7e 0x13142608463069e 0xb5c17f831b023a)) (q (w 0x444079816701aa 0x82c10481f71226 0x17a43e285d10492 0x44601587c90bf2) (w 0x130416b83591359 0xc5c1f481cb098a 0x193c34c87150eaa 0x17a42fc80d10222)))) (q (q (q (w 0x1f143e480a90ba2 0x92410581f7044e 0xe52054c02b116a 0xb5c17f85e90636) (w 0x59c1a880d5098a 0x197c46487910e9a 0x1ae43af86bb0c76 0x2a439b87870ede)) (q (w 0x8240fb891308ea 0x2a645a82490416 0xb3c025811900ed 0x9e440580d505ae) (w 0x1d2c31c87c502ce 0x1d743d282850f1e 0x62c04280a90eda 0x244c000806f031a))) (q (q (w 0x924105820903ee 0x111422380470132 0xc62037c059001a 0xcc407180910ae2) (w 0xfc424f849d066a 0x183444c851b0b2a 0xac0a7835104f2 0x190c32c878b0e8e)) (q (w 0x1d6435787790e12 0x111c037879d0f3e 0x824105800d088a 0x264489824903ee) (w 0x922006c05908ea 0x34408804705ba 0x141a037c16b00b2 0xbf421f80778b92))))) (q (q (q (q (w 0x8fc4a781690566 0x1be403782050416 0x11c00086ff0e06 0x1640068811087a) (w 0x51c155861c80df 0x1640b5852b0082 0x5840c2802b044e 0x204421e80470492)) (q (w 0x27f2020c06f001a 0xac3b6807b0a2a 0x23940d38664810b 0xbf2048c2050c3a) (w 0x5a41598077116a 0x10f4113809101e6 0x1bc006881100b2 0x11c020823f0416))) (q (q (w 0x89c00085c9010a 0x164006843d008e 0x10410581f700de 0x1d5c1a886568083) (w 0x3421f8040808f 0x89c1c2807a801b 0x4ac4a381a70002 0x3410482450492)) (q (w 0x271c0cc80a68083 0x1d3c3b486ff0aa2 0x91c02cc3850eda 0x82c00081e90082) (w 0x422037c00d048a 0x1f0a03bc84f0006 0x1040378227046a 0x18aa020c00d03d2)))) (q (q (q (w 0x1ecc39e819d02a6 0xe143a7876903da 0x8240858249030a 0x1114223840b0002) (w 0x162020c00d0082 0x412282470416 0xbe4020800d03d2 0x340f480010082)) (q (w 0x21dc40882ee8083 0x400681e90082 0x10644e87c6801b 0x16637e834b0dfd) (w 0x1be44c817103e9 0x1ee3aa83510ca9 0x197a042c17f0ebd 0x24631e865b0386))) (q (q (w 0x1d7c338822d07c5 0x1f242fc809106a2 0x124c02040918056 0x1c24382841f137e) (w 0x1c1c37e870f0e16 0xd44116863c8083 0x8b437e4099937e 0x20a04cc0990ce2)) (q (w 0x63c0c981f7040a 0x8dc04e801a8107 0x246422786c68037 0x2762f485cb07d2) (w 0x29e3cd85610f3d 0x1c2438289bf02d9 0xac37e870f0e16 0x1f6c04e899e8153))))))))) (q (q (q (q (q (q (q (q (w 0x1f242fc80a70f92 0x61411380a9032a 0x1b142268083048a 0x144382409d801a) (w 0x2743c8878d0cf2 0x14600686c5089a 0x17f404889bf07c5 0x89c05480510123)) (q (w 0x1b142268083048a 0x97435b4051801a 0x34362808300a2 0xe9422e80be80a3) (w 0x63c0ca801a8107 0x34362820b048a 0x1124020401b80a2 0x1bc50d40418056))) (q (q (w 0x10611380410122 0x17e422488f50f2d 0x1e74386802b0f92 0x3436280410f4a) (w 0x82c0fb8247044e 0x1b14226801b0492 0x110c362401b801a 0x6e006801b0083)) (q (w 0x11c042809911e9 0xb7c124404786fe 0x89c47a40518e06 0x6142f582471092) (w 0x1be1f487f7098a 0x1c3403781f700a1 0x1c1c0ae87090e1e 0x1b1401587050892)))) (q (q (q (w 0x34362844d001a 0x1be0eb894880a3 0x924122818f046e 0x3436284490b92) (w 0x76c2fd40858036 0x1a9c39187050cf2 0x130c1bf83f507e6 0x17a404281f7098a)) (q (w 0x24602887c90bf2 0x1e5c340841f0bf5 0x11c03d40998e1a 0x264042809103ee) (w 0x1443e485f90892 0x11a048c00d0d8a 0x1e943c8808503ee 0x1f242fc84490122))) (q (q (w 0x11e028800d0d8a 0x53c1f784250bf5 0x1dc262849f093a 0x7dc1028209120e) (w 0x17e42f4867d010a 0x1cac35780510f92 0x1c243c5879f0ef6 0x3436284490f26)) (q (w 0x1d643ce865906a2 0x1bc1224047808e 0x9140c782370416 0x1724023820b0492) (w 0x343628449089a 0x34020401b8036 0x1e9c3b4401b8036 0x1e2c0c686308083))))) (q (q (q (q (w 0xe0c480893e808f 0x1be076827c80a3 0x148a03bc18d0241 0x22cc00d40858412) (w 0x2462a383248037 0x230204cc28704e1 0x1ba04ec0ed0412 0x22cc006406f8412)) (q (w 0x113c342400d8d8a 0x183447d894504f2 0x190c14283a90056 0x249c427861d129e) (w 0x7a4124823b0326 0x1124006801b13b6 0x64c04440a7801a 0x11242e481c50492))) (q (q (w 0x3400d89db014e 0x1b0c1a882888113 0x213c4a78643050a 0x82c104883f0c22) (w 0x6c04481f7040a 0xd2c2a84089801a 0x1c32053c84f050a 0x64c124405980b2)) (q (w 0x24c409e860e8153 0x95c4ed829d053e 0xcfc0f381eb051e 0x123c48f833b1112) (w 0x3e435840bf838a 0x346263861d124e 0x251444c82731281 0x249c06883a903ee)))) (q (q (q (w 0x183447d83e90c3a 0xa2068c94f0056 0xa6015837f03ee 0x113c0148345017d) (w 0x1b0c4a7828501a2 0x17240f4883f139e 0x6c00680890892 0x7a441f86428053)) (q (w 0x273c321408980de 0xa404481c5107e 0x6c00684490b92 0xa4221800c8053) (w 0xa4226800c8053 0xa617083b8801b 0x20aa044c3150acd 0x95c19d40bf86c6))) (q (q (w 0x1de029807681a3 0x47a084c0a51121 0xd443264111813e 0x4860b18048823b) (w 0x1b6a09ec07900fa 0x54e37686670b56 0x225a055c0ab018d 0x58e12482471126)) (q (w 0x9c20b6c6d90b81 0x22320b7c77b0e5a 0x744045417184b2 0xcf205ec0b9017a) (w 0x1e7a0bfc30d0532 0x195a0c5c4ff09f2 0x7c1a041bd83fe 0x13ec3ce401f8046)))))) (q (q (q (q (q (w 0x1ad447a41c389f2 0x150c0be41c591f2 0x24720e5c2d10206 0xb841c98a2d0972) (w 0x20ac48541d185a2 0x85448689aa83cf 0x62e0c587a483d7 0x2a20f6c1931355)) (q (w 0xc141d240a98426 0x1cf4280874a83eb 0x1544280828483fb 0x14c428087668403) (w 0x82e16886c5028e 0x62a10dc8a30b91 0x40c30f418b8386 0x2842d341c38c62))) (q (q (w 0x1cf427e874c8477 0x1d142e3841284af 0x40c377425b8e9a 0xfe43b7425d8f16) (w 0xca40f3427d8fb2 0xa0e098814083cf 0x882143c2ad142d 0xb441984289940e)) (q (w 0xa7616883a08533 0xe6214fc2d10739 0xb4419a42ab85a2 0xade16883368567) (w 0xb3216ec2d10665 0xb4416742cd85a2 0xb2e16882ca859f 0x13c216fc2d10a95)))) (q (q (q (w 0xb4429e42e985a2 0xbe6168890285df 0x1f2217ec2d1121d 0xb4428d430785a2) (w 0xc66168852a862f 0x226a190c2d10c19 0xb443f0432f85a2 0xcce16884f68663)) (q (w 0x169219ac2d11339 0xb4410e433785a2 0x4e1688012843b 0x247219ec2d10fa1) (w 0xb444c6434185a2 0xd3e16887ce8693 0x1b4a1acc2d10fb5 0xb44305437d85a2))) (q (q (w 0xe4616886c48717 0x25821cac2d10bd9 0xb443e2439985a2 0xe8616888e4873b) (w 0x1a221d6c2d10c01 0xb4424043b585a2 0xf0e168851e877b 0xe7a1e6c2d10b6d)) (q (w 0xb44508439f85a2 0x61688000879f 0x28b21bfc2d106fd 0xb4429943df85a2) (w 0xa6e168829a87c7 0x9021f2c2d11131 0xb44006424185a2 0x6e168801a801b))))) (q (q (q (q (w 0x181a125c2d10495 0xb243d142d185a2 0xfae28184fd0f36 0xea1f7c4010d51) (w 0xe9403e83730032 0xc2436884e7018e 0x6602581130346 0x40c0a3884702f9)) (q (w 0x83411386f10e16 0x1e542798249048e 0x6421f878d087a 0x6622084430daa) (w 0x100410a843507dd 0xe6a01dc2c901da 0x13421f8c21706ee 0x84412283f9913e))) (q (q (w 0x64237819b124e 0x96424340198076 0x103e2cb82b28803 0xaca210c1b71429) (w 0x13cc04981030b32 0x4c421c84728847 0x8b4382442581d6 0x27b40b844358cf2)) (q (w 0x20ac2e080f70336 0x6440989f307de 0x132c499860e87df 0x1ab4200848f0952) (w 0x2684368888906e6 0x18ba00cc01907de 0x6140d1842300a6 0x17bc23982790dd2)))) (q (q (q (w 0x1dcc3a986530e82 0xb2407a83c5078e 0x13340b4847287df 0x10060cd8933048e) (w 0x244c122846f07f1 0x1ab420080f70422 0xd8c1b983a307de 0xec21f8441068a)) (q (w 0x6423a82c907e2 0xfbe27984430026 0x20ac42a846d0749 0x6423a82c907de) (w 0x190c27d86ba87df 0xfe610a821107e3 0x100610389d509a5 0x15e2061c41d0185))) (q (q (w 0x2024155442380b6 0x10de280834b0662 0x196c22ec09b0af1 0x249a231c67f0196) (w 0x18da232c213041e 0x31c33f80cd0846 0x174c0f1446388c6 0x92421e842488db)) (q (w 0xac38544258342 0x11de1c082fe88df 0x19fc06486370e62 0x1dfc231876b0cb6) (w 0x15b416d84668903 0x8c412380e3030a 0x127447584e5044e 0x17e41fa83f3093e))))))) (q (q (q (q (q (q (w 0xc1c1f283170b96 0x34378846f03fe 0x1acc397877d0f42 0x12041d283451322) (w 0x118c3b587310efe 0x38e3a4865b0cfe 0x1e8c23183850ed5 0xa043d140e381c6)) (q (w 0x1dfc27f84fb0f42 0x8c6231876b0e62 0x7fc1bf844b0f19 0x1e8400686f108de) (w 0x16d216dc3450cb6 0x279c16d869b0586 0x8c4071806105f6 0x118c3b587310efe))) (q (q (w 0x196c33f80c90c6e 0x1094276847281c7 0x35209cc2490272 0x244c09c892702ce) (w 0x1e6c0d1830912ba 0x19fc064863701c6 0x38e231876b0cb6 0x20e05d809b0105)) (q (w 0x2e209cc7fb0b81 0x1dfc03987ab0656 0x38c07580f10e62 0x1cc43bf8139018e) (w 0x117407184630ed6 0x1174071423181c6 0x21f403a80828587 0x1d61d28409109a)))) (q (q (q (w 0xe9420480731099 0x2dc00b85648107 0x2da16dc92703aa 0xb6c07681330116) (w 0x31c041837506de 0x119412482450586 0x38c231876b0462 0x38e424832e8107)) (q (w 0xcd2118c2e10e91 0x1ebc00d42c3828e 0xb6e13288408037 0xbee28083eb0f41) (w 0xc260b0816700fd 0x176a195c4470b91 0xdbe27981030362 0x5560ad81550445))) (q (q (w 0x17220adc20701b5 0x7d41c6437587b2 0x22e04580b887d7 0x1b6a05cc43d0e51) (w 0x10962ec8705077a 0x1d3222ec5d10665 0x165c15b446389f6 0x11962a7832e856f)) (q (w 0x46600581191001 0x18a43a780cd0ce1 0x13fc00844678232 0x463ae800d109e) (w 0x464314887b13ed 0x4ce10482490266 0x1c43d7818b0035 0x54433880c90c9e))))) (q (q (q (q (w 0x119c08c86290266 0x82410280108037 0x6c12382450562 0xa8404540118016) (w 0x73c238401b84ce 0x22e10883d480e3 0x233a08cc8d30665 0x4ce20f84fb060e)) (q (w 0xa720a8c8c703c5 0x124402242a185c2 0x3c425782c0808b 0x119e2c3833087ab) (w 0x13e437a838510e5 0xac36d44718de6 0x5f412681048903 0x2354375424d82f6))) (q (q (w 0x10b2242c6f309fe 0x121e12382450262 0xcc224bc4fd069d 0x128613c840f881e) (w 0xe2a258c0631195 0xa4416a438b8926 0xa4622580c7074a 0x31c148833905a9)) (q (w 0x1cb42e04291874a 0xe140c543398ef6 0xe9419c8373099b 0x137e3b482d70673) (w 0xc6208cc119082d 0x13b421c44f18a8e 0x24f418c443982d2 0x13de01586fe89db)))) (q (q (q (w 0x1c9a282c1b10669 0x104612882550822 0xed2283c2a70809 0x643d04515828e) (w 0x146e27d84f90f36 0x249a024c04900fd 0x91c122813103a6 0x18c4023839880ff)) (q (w 0x4c63c487910f16 0x149a28ec8850ec9 0x1da228fc82705e2 0xdb425645218bbe) (w 0xfb40ce8768895b 0x148417089d2833b 0x4ac14184c687db 0x82c28086fe8a43))) (q (q (w 0xb2412b420b8a62 0x20ac4fd41fd83fa 0x148e17282ce84af 0xaca294c1950491) (w 0x14ce1a6852b8126 0x8f435f844f11c1 0x8434645358056 0x34063820d0056)) (q (w 0xf8428b453989e6 0x14e4051868c87c3 0x28e29a84810056 0x34106818f0491) (w 0x14d60eb82b08a2f 0x83408689f10d0a 0x101228bc517001a 0x73426882a7089a)))))) (q (q (q (q (q (w 0x222c0c989310802 0x343ee8713041a 0x3410685170492 0x22541244405889e) (w 0x94006820d0896 0x9240b082ec8a2f 0x108450945398216 0x9240cf81990562)) (q (w 0x14ee3ee820d096e 0x129415d453d801a 0x38e07184e28577 0x38c38783a10f31) (w 0x111c26886cb0922 0x245c1138a13026a 0x69c29e82b10492 0x3410685170fba))) (q (q (w 0x58450a40e38026 0x12dc124812b0a2f 0x7c40f982b10392 0x38e071800d041a) (w 0x42c4e181e91429 0x924095891683e7 0x42c0e485168257 0x83425b82b10492)) (q (w 0x4d436582368a2f 0x245c0958a1302c2 0x34202820d0562 0x101400689ed115e) (w 0x75c1c1850c8a7b 0x92408581610d0a 0x1c4c39e853d0562 0x1014009800101c6)))) (q (q (q (w 0x28c006820d1116 0x7a429c82b081c7 0x1d1c27d874d080b 0xf84038450d841a) (w 0xac412485390c36 0x8340f880250a52 0x83420243e18fba 0x14341f0827d080b)) (q (w 0x8343ee81f1004a 0x13fc14243e181c6 0x42c0f489c30c86 0x6644bb410b8316) (w 0x145c1f0450d846a 0x4aa085c0e30216 0x436104810b021a 0x1b2c095c1350491))) (q (q (w 0x824076810d098e 0xf862318746821b 0x824076810d103d 0x8261c28870821b) (w 0x38c08684638316 0x145e23180e2821b 0x245a29cc20d1265 0x145c106810d0216)) (q (w 0x12be25787d48a7b 0x150e10689db0d0a 0xbb600182ed098d 0x14f4224844f0a85) (w 0x4ba29ec517021a 0x27cc04587dd054e 0x113c48b412f836e 0x145c106853d07c2))))) (q (q (q (q (w 0x38e071810b021a 0x42e10282030489 0x43614284f90d75 0x38a0dbc51b0f45) (w 0x21bc00642038882 0x18ac28086388a2f 0x21dc0f482008a37 0x14f600682c91022)) (q (w 0x204443b81e90d09 0x1d2a2a1c20301c6 0x153e006854b89f2 0x92412f819b0d09) (w 0x153c10688110562 0x80c07185430e9a 0x80e1a5829e81c7 0x166a2a1c09b01c9))) (q (q (w 0x8f417b454f93c2 0xa8628182a085ef 0x24fa2aac02b1171 0x20ac42a456781a2) (w 0x15c606889d68ad7 0x92a2bbc7c10145 0xa9400d424b89fa 0xf7e27d83de8037)) (q (w 0x2222bec4fd05bd 0x3442e0408984a6 0x74628081d081a3 0xdfa1fcc3f90315) (w 0x8f40e5437f89fe 0xe2e27c838a8397 0x55a202c4050a75 0x140c1684157840e)))) (q (q (q (w 0x84c1078002840f 0xd0c14580e08007 0xb4611588a48517 0x145a29dc3850ecd) (w 0x21c400645178a7a 0x205440f45178a2e 0x14f411f84728a7b 0x10fc21c83a5054e)) (q (w 0x340c5809d0a2e 0x8140cd810c8873 0x10e40c58245048e 0x276138846b013a) (w 0x1ce41c183810f0e 0x341c2818b09f2 0x1cd404e42058a2e 0xe0c1c082050f06))) (q (q (w 0x145c00683850316 0x341c2818b0886 0xe140c5843d0a2e 0x1c3a006c517001a) (w 0x1c3204ec70d09f2 0x32102c70909fe 0x83429044398a72 0xbb428bc0ed001a)) (q (w 0xf7412481e90282 0xf2c006820d096e 0x75c4d9810a85db 0x10e417682b1103e) (w 0xbb6006820d0796 0x34106815b103d 0xbb427d87910e72 0xff4365808482b7)))))))) (q (q (q (q (q (q (w 0x7ba042c00d041a 0x12dc1ee8a15143e 0x145a0f7c00d041a 0x7a40f782ed810a) (w 0x8340ad81e98492 0x341068933001a 0x3410681e882b7 0x10e6029863483d3)) (q (w 0x27c41b689dd0671 0x3b408581d70b66 0x24cc0f4827d103e 0x56c39682b10492) (w 0x3410684b707ba 0x1a0c27d867c82b7 0x90c0b289a28673 0x8d44ed850d098e))) (q (q (w 0x3410680f101d6 0x55a0f4c1e902cb 0x131e00680ed089a 0x21a044c08905b9) (w 0x21e2078333058e 0x56c043871701b5 0x23407183e7030a 0xd8c1a281c903e2)) (q (w 0x16cc038810b1366 0x9240b081ef03ae 0x21e00682b1041a 0xe4404384f102f5) (w 0x42c07c81d713e2 0x614158816103de 0x56c006820d0492 0xac37c80da810f)))) (q (q (q (w 0x22206dc00d041a 0x9ec13a8597028a 0xad42078331076a 0x1c243cd816f0eb2) (w 0x36c04387790d5e 0xdb41ed83911296 0xa9c046834506c6 0x7c42d989b313e2)) (q (w 0x7240eb807101f2 0x56c07181ef0216 0x8341248161030a 0x207a043c00d0562) (w 0x34043820d01da 0x2264f6800c810f 0x55c0f789db1445 0x34106814105da))) (q (q (w 0x38e043808901b7 0x83408b8405122d 0x21c17680e3001a 0x5940f981a48217) (w 0x83425b810b0fba 0x42e04382ed001a 0x5064ed84c703dd 0x3410682ed0216)) (q (w 0x2140f7410b810e 0x42c4bb8407046a 0x216006808701c6 0x21e31587a710b1) (w 0xbb4006820d0281 0x3e428a40e38112 0xac22281e90ece 0x38c1c880010dfe))))) (q (q (q (q (w 0x614042815b01b6 0x108409140db8112 0x3410684b71286 0x43c40d40e381b6) (w 0x24cc071410b810a 0x4006820d0216 0x56c04280db016a 0x1c6c006820d11c6)) (q (w 0x2140ad80b50002 0x83447140e381b6 0x2d4000871b001a 0x42e06d808502b6) (w 0x38c08581171035 0x2140ad80b50002 0x216224800181b6 0x734200850709a1))) (q (q (w 0x36c10687df00de 0x343ee8001089a 0x24bc4a6897680df 0x12dc1ee8021010a) (w 0x1134037812f041a 0xc9a010c00d0002 0x841818249031e 0x34106806f025e)) (q (w 0xcda010c001089a 0x207a037c2e1083e 0x36c006820d025e 0x12ca042c001089a) (w 0x26cc06d80850a6a 0x84006844d041a 0x125c4f440018002 0x119c08a4021867a)))) (q (q (q (w 0x7bc12f82b0810b 0x34000819b0342 0x7fc18b40018112 0xe7c4048330801b) (w 0x2d613c82988113 0x1bc206dc9530e8d 0x400540e38002 0x1bac04986548217)) (q (w 0x79a05ac0b505ba 0x2784074410f8646 0xb8438440e9903e 0x26c00b80c6822f) (w 0x48e2538270802f 0x4be3a383c30f15 0x442285130909 0x6341e1414183ee))) (q (q (w 0xea44a2415780a6 0xdc024415b84f2 0x51c1e64037833e 0x1a041ac86788093) (w 0x433341658cfa 0x41c1eb416f83fe 0x5bc31e41cd84fe 0x51402a81ca82df)) (q (w 0x25604a83b283cf 0xcf20f4c9a50dd9 0x51c17b41ef8696 0x7ce18085c083e3) (w 0x83650685d30799 0xb7212fc45d08d1 0x13f437142718b2e 0xd4c1c942998a02)))))) (q (q (q (q (q (w 0xaac22b838a854f 0x199a158c3070b3a 0x19a41158001130a 0xfda16ec6610cea) (w 0x16141fa8603037e 0x10ac24984ff0982 0x10a42b7856d05ba 0xc841ca838b0bba)) (q (w 0x13fc33586610cea 0x17a416ec49307be 0x13fc1a98355060e 0x15ea176c6730d02) (w 0x19cc17683070562 0xac6340849309fe 0x19c41c1835f0131 0x16c41d58349061e))) (q (q (w 0x10ac30185110636 0x19dc1ca838b0382 0x19ac33086750cda 0x5bc24983df09fe) (w 0x13fc26184bf024e 0x17a204cc49306b2 0x114c0b28099060e 0x1a0424982b109fe)) (q (w 0x11a40fb808e8133 0xfcc14b84c1011f 0x1612093c22709fe 0x14b41d583e9011e) (w 0xe9416b89590a12 0x6fc27f86610cea 0xb7418e84650692 0x17a4113842b024e)))) (q (q (q (w 0xc1c1ca838b0b96 0x13fc1ef8099068a 0x23e15886810926 0x223204cc0a50d6d) (w 0x14c31941278516 0x29407041658e8a 0x25543b24127824e 0x6fe23589d082df)) (q (w 0x44e08984f102f1 0x1e8a0e0ca05090d 0x13ec3d0876b0a3e 0x1cc43bf84ff05f6) (w 0xac62378318852f 0x280216ec3770811 0x35c28581550b5e 0x3ec0268335035e))) (q (q (w 0xed40f881790202 0x1bc43be872f0d66 0x14642a381470002 0x11bc19988d30562) (w 0x8344b282f882ab 0x151c0bc817b0ba6 0x8340f141af8632 0x91c124822703ee)) (q (w 0x154c0d7818503e3 0x154c0f841af8632 0x20c1a741f18632 0x4ea041c46f05f6) (w 0x1f209dc16902ce 0x68c12481370846 0x4ec016857880fb 0x244c03e89270612))))) (q (q (q (q (w 0x28643cd81a312ba 0xb1404182d705c2 0x1ae03585c0805b 0x6343ca89990225) (w 0xe9431b8077057a 0x1a5c18087a3036e 0x11bc1c185c1070a 0x1cc4035879b058a)) (q (w 0x78a03bc70b0efe 0x3ec1f281290162 0x127c24e81db0c06 0x8b42fd818509c6) (w 0x1704149867f02c6 0x1e8c39786b30f36 0xcbc42483190aa6 0x11bc3858385036e))) (q (q (w 0x1e840ff877f0e62 0x1dc32d80010de2 0x1f636a802d0ed6 0x24c17e846d0225) (w 0x58c3ad81850346 0x1df43978383037e 0xe140db83190aa6 0x1dfc398846f0e16)) (q (w 0x437887a103fe 0x1dac03b807d0cb6 0x1de36a82c5005a 0x1f61c1845f0b81) (w 0x170434d85370749 0x1dc3bf87310706 0xb6016876b070a 0x1de01684470e91)))) (q (q (w 0x1c2c0c6829702a9 0x11043cd40b18f2a 0xb43a480770162 0x1f5449340b18daa) (w 0x6640cf87a300fe 0x88c0f885ab044e 0xcbc046867f1032 0x1cbc0308297018e)) (w 0x4378846f0efa 0x11043cd8795028e 0x1d2438586d500ee 0xb60588637005a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(1,1026922431410020487),(3,9664774160),(5,14362787926),(6,38690090862199910749888537),(8,14362001441),(9,11677450286),(10,130868802688602808906743815),(11,10268778631),(12,1121528813466951794),(13,941362835119874198),(15,118761685377159),(16,623986462939567753701695668256),(20,100949475365906288218857486),(21,516155),(22,16241770610),(24,101166412406919),(26,139104463233197),(27,64080743203950997588484241),(29,136905439977641),(30,1089998668676251814),(32,8855446057364291846193),(33,47189622254751099203984625318077014022),(34,13651694059682874056754),(35,8855473062466562695215),(36,576519580202524719),(40,69521647356566916585554114),(44,1117015867252219962),(46,6494042137350181625991),(53,1085492869622939801),(55,309519165923789306371334471709),(56,136904768463029),(57,114910240563337),(58,8302007714605008560281),(61,8486466127797655748697),(62,1121528813669064898),(64,8892357580805304238225),(65,133048558166096),(66,316946806011882599434980302862),(67,50182900531478451346508692682512392230),(68,614090802635468669987397812256),(69,136905507012789),(71,9150148073742861320220),(72,15975362285431414972430),(74,93694961032858202682998803),(76,136353871487096),(78,138555109154874),(81,639039),(83,74961665921321318558793817),(84,11745435801),(85,963870386017124486),(90,846820506821127387566534443087),(92,16174833770),(94,972894078013456520),(95,136904567431383),(96,4612194984014522056752),(97,133056678936685),(98,1090000867967770797),(104,1026944424595873992),(106,68009751991583457846370444),(107,2028404386284037923462673126735878),(109,8855473096552094556231),(110,13020520582),(111,13020586118),(112,1859718),(113,16241279030),(114,13020504198),(115,13020536966),(116,1135013771074543761),(123,107214464712872),(126,2089335797133173826439968242941962),(130,1080943079298834479),(132,14429593735),(133,1753174),(134,9298276004824792498305),(135,1121528264047370440),(136,118209245290641),(138,100949475365900790123339790),(139,1080917242319331386),(140,4722848421910810181674),(141,55919534564749182701256838),(142,7600743172038122463310),(143,11745280145),(144,13691658381),(145,75264672270106851274195138),(147,1094501718279512246),(149,15637872809),(150,833262149740863630),(151,39881505337821465389931389586980069390),(152,5111761502069724527670798754234415),(153,4612208498113751007292),(156,1026944424058831001),(158,936860882411045000),(160,931005871429888219675993448502),(165,11678351531),(166,15704883371),(168,11437260579666835849231),(169,11585609220666350288943),(171,279805581928444819058503049233),(173,886401642377635721902182555727),(174,1117010365533331514),(177,1135043457754464408),(178,8634004047191259602959),(182,1026944424528715970),(183,8486511163792654278743),(184,16309051574),(187,8412728721890614984857),(191,594276508784283039207630487696),(197,138555110064257),(206,1080987069696835665),(215,2596396037224834575969367095427086),(218,72543149920036594397986849),(219,1135040162104877170),(220,12215287987),(221,133053122248883),(222,8633760840166997958711),(224,136904500019371),(225,8486322008206566809616),(226,14021182889409192484944),(227,307042983687456028022492430370),(229,4722830383870988599310),(230,13208332681419566800903),(232,37783396483988587696218174),(237,2535600817311215543840439949131810),(243,38689426612764127604891659),(244,8634112154473641828406),(245,16711876777),(246,16711540905),(247,38690090776630969282052128),(249,1026944423118971025),(250,123709555286161),(254,1085490669324083278),(256,9150593965844059193473),(257,12987084355170791514144),(258,136355549028410),(259,4169401058206027333664),(260,139104865878145),(261,9150639026029722607659),(262,316942875637788182250130890791),(269,9187577555674530676905),(270,27717009467),(271,1414163272303001642),(272,172627352576050),(273,172627352576042),(274,172627285393450),(279,34714767716475112885402438281566097306805923577890),(280,8929151935878408183889),(284,1135043461781430389),(285,1040450275608043655),(288,72543149920053637432410174),(293,4612208489316382900256),(294,747788327911271342719979798542),(299,9187491977384999534737),(301,896344759624742151614636867626),(302,8855473083357954695207),(303,4722875446807511941168),(309,16711647385),(312,1932092624492707862),(318,138554573062273),(320,9335174022963675021457),(321,76473745663680668939722921),(322,1116991675178483832),(323,76473745663674068514472104),(324,4612231017208245346354),(325,127008828481686),(326,61147023406922231373257586619848196130),(327,1035941177416278150),(328,123709018464398),(332,1053913238821748833),(333,74962256289163979581489208),(334,12987084341976047943712),(335,1585337444088872992),(336,12987016787981637378080),(337,136903225057464),(339,4464621025927623204926),(341,1585337444088873040),(342,124806650757288),(345,1540279456911376406),(347,1932092074401251350),(349,76473745663680669208248497),(351,792728102149144712),(352,9335151511563211866284),(353,576519580135342127),(356,16980582641),(357,1504246261309063238),(358,1504246261309063182),(359,1504246261309030414),(360,114852675792886373519155245),(361,118211392749711),(364,1139547609419415733),(365,139103523414210),(366,136904298537113),(367,576514084523458592),(372,12987016787981636993041),(375,4612231017210124419128),(376,75264044999737504878420162),(377,8412670175645416308881),(379,11142297321521979711530),(380,4722645736836559159318),(381,133049564938337),(382,38690090731581227435180057),(383,8412728724089973784721),(387,27717009470),(392,1135039059842154640),(395,4722911482202137542712),(396,28992077886),(400,28186771518),(402,11142315338119512449038),(405,15436898511),(406,12685066419),(407,27918336062),(408,28723642430),(409,28455206974),(410,70372704010282),(412,138554572283932),(414,4722803380417380991008),(416,4612194984016132833342),(419,1013428126947156118),(423,576514083986587680),(429,871584748658430967627746304032),(430,9187505488733838868674),(432,1026944424662982850),(437,42041886280970014250817021570335572137),(439,21436154476303134535663187721095340074),(440,8929151952371149840465),(442,15705383139),(444,1139547061408850093),(445,16309428402),(446,198094285300995605387404460046),(447,4464621029226359275576),(453,563016481593196606),(454,1139536065151434946),(456,1425454),(457,508960090113040446),(458,563016481592819772),(460,37783101309046415067316241),(461,1135044011537137848),(462,233104854622267),(463,871584749913088801013112774688),(464,4722848401019082522671),(470,4612194984014522073136),(471,194621209395299),(474,4722645732437975711782),(475,108202661326189092844003375),(476,12322888959833724805134),(478,4722830383871055749134),(481,255041945181199821217651351566),(486,70372771192874),(487,576523978249035831),(490,9335174029561348718773),(494,15369437304),(496,1135039061318180942),(497,38689795660246588066226193),(498,4722911475605067776056),(501,9335079445721628819601),(502,594278926599015239825683587153),(503,136905372737665),(504,9298239976027773534337),(508,1135039059909247105),(511,1121530462130864233),(513,1139542662825058485),(516,14496899225),(518,9187505488733100589209),(520,199027308986435),(524,15906685155),(530,747786514375139141256332304398),(534,1026919682966642856),(535,13429788193594314162220),(538,126452226637885),(539,544988887064903742),(540,8855085735304879267855),(541,1135039063399170220),(561,16644964481),(565,1085492869623062722),(567,16241279039),(568,136351656714294),(571,1026944424125939857),(574,14429577351),(576,12214329398),(579,125356943507627),(586,1876082),(587,563003285104476192),(588,316947410622438421332469669935),(592,38689426653311919024750614),(593,13724936103172250435636),(598,1139547610023633080),(599,1139547611030438069),(600,14429839495),(602,1135043461848514772),(605,63145794043468081231188187460934246448),(614,136355549814913),(619,136901815558313),(623,1080934836585889873),(627,16711549081),(628,9187577554575086461122),(630,4722645736286467702806),(634,12215238719),(635,15033172031),(642,576523978181894186),(644,14315123789751604543522),(647,15089733908562725388294),(652,3547451),(653,1117015862554927120),(654,8634112177563386011744),(655,9335174022963675128002),(657,12322933991431280402446),(658,3547421),(659,9335174022963675136194),(660,12349464721),(661,12617969311017995788313),(662,3187043),(663,810742502202146832),(664,1117021362126258219),(665,12618009843414642122777),(667,1135044011537080521),(669,139103925256288),(673,106663970545815),(675,3547439),(676,13892763793),(677,1117005965943611470),(679,128653129293930),(680,1008905284121591904),(681,3547447),(682,32340979549720044529565710),(683,136904298913942),(684,1139544312226742453),(688,1711436585998639164),(689,79173830582305),(690,7379494858986439647366),(691,1035946675981107400),(692,14647165200672710262850),(693,1135044011537268952),(694,14942313105852063088706),(696,1049465171511795918),(697,13355924648406880313355),(698,15436136550),(699,299615645461891783584133873686),(702,563003285641347104),(707,3514703),(710,16107225200),(711,11437499272096421175318),(712,1097756),(713,108202698242195238399959087),(714,3449175),(715,3514711),(717,15704572010),(725,11585118287070851620893),(733,83572548182049),(735,2973999),(736,125359426699458),(739,8855491110951476633678),(740,15705358563),(745,247607957310063223079140941863),(746,125358755643542),(750,3449203),(754,98967590600732),(755,1859759),(762,12416606359),(763,1053944029375701134),(765,14020102025498287628317),(767,1121530463204958380),(770,10201063448),(772,12416630963),(776,810742502202212376),(782,1053941280395296874),(800,10201645080),(801,1080962878159519856),(834,927840490828922958),(835,819754099772031030),(838,1097786),(839,8486430115490425069607),(841,11437499272096421175334),(845,9187505493132019597506),(847,8264952085322104832046),(849,15101198425),(850,1941677),(856,13208386729564038815782),(858,499761),(859,16644096120),(861,1135006073687965820),(862,108203104088588605979025455),(865,1035926881885814886),(869,1139547611231748280),(871,7505115550093248009750285254524978),(875,9150620988537844391975),(936,83571877093409),(979,8264925050529462878257),(980,12322934001327489499206),(981,125358889902274),(984,2941231),(985,9150621011627119288416),(988,139103456174248),(990,3481903),(995,13872496542763753201752),(997,11812544665),(1002,1139544862251368629),(1003,3481959),(1004,138554572284001),(1009,10268819591),(1010,963853889651286044),(1011,14497276057),(1014,12416393279),(1017,1085467577835462710),(1020,1080992560945946667),(1023,14429659278),(1025,921139219441970303187357696050),(1026,12214911030),(1027,16912531580),(1028,3514721),(1029,3481935),(1031,125909182128248),(1035,3449143),(1036,3416379),(1037,15033483360),(1039,16912941236),(1040,1491123),(1042,8412728724089973891266),(1044,1035935120370294823),(1045,16711983320),(1046,15369625702),(1047,128108205899977),(1048,9187505493131415617730),(1049,466993),(1050,954875284611940486),(1051,13577312604388730871887),(1052,2213875031463086571542),(1055,16979976365),(1056,139103523373250),(1057,16980025497),(1058,101716369547318),(1062,118759605084296),(1063,963869287847886934),(1064,14315123807345938333762),(1065,16980418748),(1067,16309330098),(1070,14430003350),(1071,8634112112688173015079),(1073,1139547611231699122),(1074,15975159617400802197518),(1075,3383631),(1079,138555109933185),(1080,136355549806721),(1081,1117015865105063990),(1082,16174776493),(1083,16980517037),(1084,1135039057694302232),(1087,13208413754460270542886),(1088,109412398870107956040917039),(1089,13825523790),(1091,1117019166458519654),(1093,16711983288),(1094,16309305526),(1097,1116994424628682904),(1099,138551150190764),(1104,12617900177),(1105,9187577554025263235241),(1107,1053965464549842987),(1108,3416435),(1109,123157047533664),(1110,91277847263391892178780174),(1112,14351864145614343323654),(1115,11208343687),(1118,139104933011682),(1122,8855364976073895190575),(1126,13208332681418425950255),(1128,13892763783),(1129,3481963),(1131,1666466560019808306),(1132,8855364996965891448886),(1133,13651108582383788974135),(1134,1414193508939948087),(1135,3416427),(1139,8486511180284925698087),(1141,2535581007851665260734022372622370),(1142,13892788359),(1144,12617883793),(1146,1711436585461702716),(1147,15200662114420969373776),(1149,3449191),(1160,1507377),(1161,1482928),(1162,131953543463056),(1163,1080965077316993168),(1164,111225898279992691517685777),(1167,14497276039),(1168,1116996073896181912),(1169,1135043457754497176),(1172,1761415),(1173,15101264077),(1177,1507501),(1178,7674764365755724210318),(1179,1441849),(1186,13208413754460270772294),(1191,98967590600762),(1192,1761343),(1196,113652604392412726822567977),(1197,11745280135),(1198,16174776465),(1199,11745304711),(1201,1139544311555596466),(1202,499769),(1203,16174743697),(1205,1116976276981882938),(1206,14429905030),(1208,127008090284167),(1209,15101255881),(1210,83569393745953),(1214,1099011912761753775),(1215,11745239063),(1216,136904768684185),(1217,8634085150470546735193),(1220,1612416766616059942),(1221,100067303350335),(1224,1121521666642092226),(1225,819754099772031039),(1226,6715407572583371309198),(1229,1121521663957368967),(1232,1974499),(1233,1139547611231781052),(1235,792728102149095559),(1236,6715263404610951700495),(1237,16711549097),(1239,15100223569),(1242,1585329197751590944),(1244,13355929156955920621615),(1245,6641602578040524382241),(1246,819754100107386934),(1248,136351187124344),(1249,16979959953),(1252,1117015867252736089),(1254,10268893238),(1256,8412728725739174199490),(1257,7896134288640320413774),(1260,963853889651286074),(1261,139100570378413),(1262,4624946526731039330177480918401192),(1263,100065827020854),(1264,10268844167),(1265,819708462119526425),(1266,16712007861),(1269,106394327247843222935044120),(1273,136905506881717),(1279,13872496542763753201720),(1281,16711491729),(1282,16711647413),(1284,927825092632231969),(1286,70372771192882),(1294,1135035757279698987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261100 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa030c1ff03c5 0x125a03bc2fb036e 0xd44295407f85c2 0x113c118879a8163) (w 0x20e041802d0886 0x4ca089c44d0059 0x110c01641298922 0x7142278370826f)) (q (w 0x17e447a82271142 0x1e8c03b83070b96 0x11bc398877f071a 0x1e54041876b005a) (w 0xdfa03bc1370f36 0x1dac23781ff0d46 0x44e089878d0106 0x4de04183a50ed5))) (q (q (w 0x110c3cd81130f41 0x9940bb865b005a 0x1cc4041876b00ee 0x1a6c09b41138efe) (w 0x1dac03b82650226 0x1de3bf87310106 0x1e6c03b82d70389 0x1e5401687a30886)) (q (w 0x11bc18385f90b96 0x1de041876b070a 0x20c3b58385036d 0x1124016407780ee) (w 0x120a016c0e300ee 0x22c42b481ad0626 0x10bc0e385c30b8a 0x3c0ac812508b2)))) (q (q (q (w 0x5f41da8295007e 0x1f5c18c85470d62 0xae419788a90666 0xd82007c3a90232) (w 0xe5201fc6530c96 0x124c0994077845a 0x192c329816c8107 0xb201fc03f074a)) (q (w 0x123c01640e3917a 0x197416486588227 0x1902092c5010a06 0x4ce32885bb0212) (w 0x49627e81250cbd 0x4de37785030dc9 0x6a092c1250ca1 0x55c39e413b8136))) (q (q (w 0x1d94372862b0ed2 0x1bba0aac19d0d92 0x229a0acc6590126 0x82c16487f90a06) (w 0x140c14c41698722 0x1ddc394807c835b 0x6de3c981ad0ece 0x13e450e81ad0a75)) (q (w 0x6fe0b581b70a62 0x6fc27d83850f31 0x28720dfc1ad0ece 0x5ac0b486ff09fa) (w 0x1cd20b4c1bf028e 0x4320e3c73909f2 0x4ba0f8c0f501de 0xb14377863500a6))))) (q (q (q (q (w 0x82e2a5874c825f 0x8c631d84fb0c69 0x437a84fb0ddd 0x13ec03e8708852b) (w 0x1be43818a1d013a 0x6fe0df8147070a 0xa5e2a884fd0d75 0x1cb20b4c1bf02d1)) (q (w 0x1e120dfc73909f6 0x1bca14cc77909f6 0xac600086ef09fe 0xae63b284fd0f21) (w 0x1af20d6c1ad0ecd 0x1bd215ec2f70f62 0xbb600086e509fa 0xbee37a84f90de5))) (q (q (w 0x1822180c4fb0cbd 0x352181c2450002 0x35612b82ff06ee 0x1e2a12bc0010659) (w 0xc0a184c79109f6 0x417d425784ae 0x1bfc280870c85f7 0x1bfc27e870e8607)) (q (w 0x172445182ac861f 0x8d40dd84a5117a 0x724000887104fa 0x95c247803a8377) (w 0xee1e585c910de 0x205c17b88330d25 0x87c2ae855b0f7a 0x5f2189c1030362)))) (q (q (q (w 0x156c3de881702a2 0x7dc11184f30aba 0x89c18781030492 0x12320a8c16905da) (w 0x5440b0829703ae 0x95c0b48313005a 0xf2c2e4822705da 0xae20a8c03b061e)) (q (w 0x5460a882b9887e 0xbb60a88a0510dd 0x54401d8875052d 0x44a01dc2b905da) (w 0x95c0b482fb0626 0x1f20a8c3cb0b92 0xc4c14bc6e90dbe 0x5a400081510032))) (q (q (w 0x1f20a8c2270076 0x54404e86f90e06 0x13e43c7409d8076 0x1c9403e41518f22) (w 0xbb621f82b98ee6 0x542187c03b013a 0x91c04e830f087e 0xbb6176803a813b)) (q (w 0xec1768103052d 0x414b42ed8002 0x253c26d836e852f 0x104c1f389e50d76) (w 0x237c00c83a9057a 0xae427981750a7e 0x10fc1768297036e 0x6140cd81a108a6)))))) (q (q (q (q (q (w 0x660b4809d0076 0x6de3cc84f90f2d 0x2c1db83a90225 0x82c235838313a2) (w 0xbdc2a088fb0882 0x95c00085c902a2 0x71c0b4803b030a 0x2740cd81f105f6)) (q (w 0x6621f8019036e 0x8cc100403b870a 0x11040fe409d846a 0x684123403b8076) (w 0x172412b848e82a3 0xc4c43941a1887e 0x68401641b78002 0x10fc44381b70343))) (q (q (w 0x5a40a88303044e 0x104a0a8c0190592 0x40c1d4817d0b7e 0x221c08981b789e6) (w 0x6b412b81690b92 0x64164800110e6 0x82e0d8822483fb 0x146a0fec43f03f9)) (q (w 0xa5e02982470346 0x13bc248836f0605 0x6b421f88870752 0x5a40c2800110e6) (w 0x66c1008559005a 0xec14b81fd083a 0x641648151013a 0x8040e982428337)))) (q (q (q (w 0xb2404e803509de 0xdec016403588ea 0x7f420e819b006a 0x95c0a8809d052e) (w 0xe1401d80190592 0x140c37f40198032 0xb410580358e12 0x443881370576)) (q (w 0x5e429f88190032 0x91c0b484f3030a 0x27615d802c8077 0x91201dc3850075) (w 0x1e4a0a8c01907f2 0x78a0cdc79909f6 0x24c11280d701f6 0x74e279865f0e1e))) (q (q (w 0x13740fec2230e11 0xabc20981d309f6 0x93c13d848f074e 0x5b4167837d0016) (w 0xca42b5882507c2 0x132c26483a505ae 0x6fc14a80010792 0x9f40c5826b0532)) (q (w 0x14fc46f88190336 0x53c2c38541102e 0x95c0a8824503ee 0x13cc0c281790a8a) (w 0x74e00c803b02d2 0x78c0f080fb01ad 0x13cc0ac81e184f6 0xd8c19d42018002))))) (q (q (q (q (w 0x9cc100800b0417 0x438484df059e 0x9f4105818a8403 0x2c04981e08417) (w 0x197c38782730416 0x94410084fb0a46 0xa540c5800109e6 0x8c43ec827d0532)) (q (w 0x116c26f41e18032 0x782100c2cd082a 0x1f640b48201055e 0x1c22100c0190336) (w 0x1ac434981b708aa 0xc242448103005a 0x8041f0844b0b92 0x66412281f703a6))) (q (q (w 0x23ec2c38151029e 0x15042a288df102e 0x13cc0c281790a7e 0x9ac14a825702d2) (w 0x6401d819b0316 0x5a40fe403b848e 0x206400c803b044e 0x6de06b821e82a3)) (q (w 0x54427d82230e1d 0xec11381691032 0xabc49b81e082a3 0x137c16680190336) (w 0x5e40c2818d030e 0x54429f854d0b02 0x1f640b484f30462 0x40c184844b07c2)))) (q (q (q (w 0x17020a8c019052a 0x222c1f8807107f6 0xec11f8161033e 0x6413e81bf0316) (w 0x59c1c080d480e3 0x26ac1fc80f301ab 0xc240a880710492 0xa540c5803b0206)) (q (w 0x1c600c827d037e 0x5461d3847b0225 0xdcc0df888b0b81 0x640c5827d074a) (w 0x564049830082cf 0x59a0c3c2950002 0x2c0c381e303ee 0x62c00083a506c6))) (q (q (w 0x205c00c827d052a 0x5a4279817d0a82 0x6fc3d5416780e2 0x24ac091839a8337) (w 0x66c091c88b09a6 0x78c0fb888b0546 0x6fc14a818b09e6 0x155c005419b84fa)) (q (w 0x59c0cd808d030e 0x1c40be8541102e 0x62c0b4800109e6 0x48a038c01904fa) (w 0x85c1bb84d5105e 0x62c0df827d00e2 0xdd436540718032 0x140c2a8412390c6))))))) (q (q (q (q (q (q (w 0x24440bc41678c86 0x6c410f855d0f7a 0x59c10a8123005a 0x42798137006a) (w 0x89c00c825702d2 0xec0388233046a 0x85427584d0806b 0x5f601d80710247)) (q (w 0x5e41398461059d 0x3e43de880b007a 0x6c410f85550aba 0x18743428863005a) (w 0x253c32187b90d0e 0x4279844b02fa 0x89c00c825702d2 0xec0388233046a))) (q (q (w 0x6c40818554807b 0x253c343861d0d86 0x218c016812301f3 0x95c000803d0b92) (w 0x1c41198235044e 0x854095403d8076 0x1724431802d01f2 0x8d411382570002)) (q (w 0xf401d80710466 0xfec07b838c81f3 0xf41e280f907fa 0x1c41198235006a) (w 0x6403882090076 0xee00c8462806b 0xf601d82150489 0x14c1f082f10521)))) (q (q (q (w 0x2ac00284eb0462 0x7ac268837706c6 0x640008135033e 0x85407780350096) (w 0x85401e82490076 0x2644269403d8076 0xfc4445824503ae 0x149a038c1bf07f2)) (q (w 0x222c256891705fe 0x156c40b858f03ee 0x218c01681b1044a 0x253c34380f7055a) (w 0x31c0468071095e 0x5a40b58001007a 0xd4025801904ae 0x43c412403d8076))) (q (q (w 0x2ae225829105ea 0x8c4478819901a9 0x6fc05583e100a6 0xd40258019070a) (w 0xf407980eb0076 0x6640cf8166807b 0x2ac4d581668157 0x59a06ac27d1386)) (q (w 0x9f44d58247046a 0x237c22a841281ef 0xb429f851d057a 0x17243b2886305ee) (w 0x18ac029873d0896 0x5a40b585030f4e 0x4dc0d6803504ae 0x9f425780d50002))))) (q (q (q (q (w 0x3e600c803b007a 0xf413e84af01ed 0x1c2207bc0190076 0xb54274849106de) (w 0xf9c47d83d704e6 0x6140ba82bd0a82 0x218c01683a901ee 0x112c2e4825d0f16)) (q (w 0x1cb431a80530e8e 0x12bc06a80f90ef6 0xf40d6813704fa 0x13cc01a804b0076) (w 0x6412b81690002 0x1d94281878a8033 0x1cf42818746806b 0x129410d82868077))) (q (q (w 0x140c38d403d90c6 0x215c01e40d58e5a 0x12ac3ea40f7805a 0x3bc07983f081f3) (w 0x13ec387410f81ea 0xe140df41238e12 0xe92095c019087a 0x43a09bc36302da)) (q (w 0x8b40214169870a 0x163409185250012 0x1cac3cf85890312 0x55c1dc83c30d5e) (w 0xb5c41283e100a6 0xdcc0fa88310462 0x17041c183810672 0xa6418481370016)))) (q (q (q (w 0x11140b48385052a 0xfbc09580190002 0x4ac329807c8013 0x55c32640438012) (w 0x147c32a82d70c2a 0x21e422285270502 0xfc00580430cb2 0x4ac00486530c8a)) (q (w 0x24ca004c0190002 0x10e000810d0432 0x1334086c43d0031 0x7c2004c0090247) (w 0x1d4273412b81e6 0x48c10b837704d6 0x8440b340098012 0x48e3eb859280eb))) (q (q (w 0x59a03ac21500e9 0x4d616c84d5026a 0x10cc218807506ba 0x35413e8019078e) (w 0x9f209bc009021a 0xdaa09ac075026a 0xb6c0b4c88b06ba 0x8cc03a81671116)) (q (w 0x43406a827d046a 0x5d600c84450012 0x21041b380c50269 0x214c12381371346) (w 0x43413e80d502ea 0x1d1a062c0190012 0x6740aa8503025e 0x5ac0c28199025f)))))) (q (q (q (q (q (w 0x314005810d0012 0x6422382470002 0x434004827d046a 0x4ba09ac019088a) (w 0x8cc0c280ab088e 0x640b582450492 0x9f406280010016 0x24086813500ea)) (q (w 0x21c2055c019088a 0x6400480ab087a 0x4c22188708013 0x661c284f30012) (w 0x4a055c2c907a9 0x3162798009107e 0x135c06283d502cd 0xb2427980090026))) (q (q (w 0x4c22483850032 0x4a062c4f30012 0x43627980090892 0x59a092c7cb0249) (w 0x4c0cb8193070a 0x8cc11a84f30012 0x7e4251412f818a 0x2342b6858f0bc6)) (q (w 0x9cc01d834304ee 0xad41f383d1089e 0x12dc26c816909a2 0x205c2ae87d701aa) (w 0x120c18f83c104a6 0x177423f8491024a 0xd41d481b10ab6 0xb446e81ad089a)))) (q (q (q (w 0x4340dd80ef007a 0x13cc0048013044e 0x64164816700ea 0x3141198235070a) (w 0xabc01d4075825e 0x22c40a48417089e 0x34c0fc88030bc2 0xc5404988390b1e)) (q (w 0x49403a800b039a 0x205c2ee848304a6 0x15742ad87d711a6 0x89c26c800111ba) (w 0xea40d8812f096e 0x24009844d006a 0xf401681ad09e6 0x6ec11a816701de))) (q (q (w 0x8cc00c83850592 0x11c200cc10d018a 0xac201ac0010592 0x1a1c0c980351356) (w 0x2400980010032 0x314119823509e6 0x8d40f6894e8033 0x13cc00480130466)) (q (w 0x81201ac0c50032 0x4c00c80350886 0x58a00cc4f30012 0x65c3e580358002) (w 0x62c27980090026 0x244c021403b8032 0x4c00c818b032e 0x1ac01d84f30012))))) (q (q (q (q (w 0x21bc0c581c70256 0x75c269803b8032 0x1c413e403d848a 0x4c0cb8193031e) (w 0xec00c84f30012 0x26ac00089948087 0xec27980090026 0x1c403180e680e3)) (q (w 0x4c0df824907f2 0x10c00c84f30012 0x13cc00480130886 0x64c01e842c8087) (w 0x4c0af83f90492 0x43c02184f30012 0x6408781c10032 0x4a01ec0430076))) (q (q (w 0x18e27980090886 0x57c1fc403d807a 0x6403182470492 0x6fc4c840438086) (w 0xec01e827d021e 0x240098043032e 0x26a2004c01909e6 0x6600086e1137a)) (q (w 0x139a01dc2e502ad 0x2412f403d832a 0x444981408087 0x6c40b984ec80c7) (w 0x1c6004823d0a0a 0x1d60e180530d1d 0xb0a062c4390e8d 0x51c1da80fb01ae)))) (q (q (q (w 0x188c319862101ab 0x14c02a80570c5a 0x8f40cc814f030a 0x15600480f10032) (w 0x1c4411e80d50df5 0x13402787450e7e 0x61402a80090c4e 0x3c400c8199029e)) (q (w 0x78c2a98318809b 0x31c122808d03ee 0x584025844500ea 0x3c400c804d047a) (w 0x6600480010332 0x12c063808d00e1 0x1bea027c621009b 0xd141ff4055809a))) (q (q (w 0x24170839304be 0x1394061870681ab 0x17e4387870911ea 0x5ac00084f5060e) (w 0x277441840c38012 0x35437283830702 0x1c437086df0dde 0x31c0a5808d0186)) (q (w 0xb400c804b030a 0x75c11380f501da 0x68c10882450466 0x1c60b5800109ea) (w 0x187a061c98909a9 0x1b82027c001009e 0x4027805300aa 0xb2027c02d00e2)))))))) (q (q (q (q (q (q (q (w 0x12ac01640558952 0x356244802c80e3 0xb2078c48b0059 0x2414e410d8762) (w 0x496004829e821f 0x1312095c4a50059 0x24270412f8012 0x4de00482aa826b)) (q (w 0xb7a0a0c00908d1 0x12d4016414b8012 0x59e00482f882af 0xc1a0b4c00905f9) (w 0x2418b41758012 0x61e004831882fb 0xcba0c4c0090641 0x24198418b8012))) (q (q (w 0x66e00483328333 0x14da0d6c0090669 0x2410e41bb88ea 0x706004833c837f) (w 0xb20e1c0091231 0x241a741c792fa 0x74e23a8238839b 0xb20f0c9a30059)) (q (w 0x223401641f192c6 0x7f60048a0c83f3 0xed2100c0090741 0x241de42058012) (w 0x82e00483cc8413 0x126210dc00906b5 0x241cf421d8012 0x88e00483ce843f)))) (q (q (q (w 0xde2112c00907c5 0x2414d423188ea 0x8fe23a86ce8473 0x17ea121c00907c9) (w 0x24120425f8012 0x72e00481ca8483 0xb20b8c1710059 0x24212426b8506)) (q (w 0x9ee4f9802c84ef 0x128213ec0090a09 0x22c01642818012 0x46600481188117) (w 0x82101c0090405 0x2404240218012 0xa0e42b802c810b 0x222143c00905a1))) (q (q (w 0x2416140898012 0x36004800c8523 0x1220f3c00903cd 0x2410640498012) (w 0x6be00481ae841b 0x7ba093c1270059 0x2400741ef8012 0x2600484ba801f)) (q (w 0x13a016c0f90059 0x25b4402404f88ea 0xa561f486b081f3 0x1c1c38286bd0db5) (w 0x1bfc10386fa852f 0x6c414842998e12 0x3c4248817c8537 0xa7e1c286e4853b))))) (q (q (q (q (w 0x2012151c0cb0af9 0x334322861f13c2 0x52c158c0cb0557 0xa7c2408667068a) (w 0x1b7c3748990856b 0xa8c155857c8573 0x199c1a282b90dca 0xaae24082b50dea)) (q (w 0x17e412282270ac1 0x1bcc177817503ee 0x120415a86f50556 0x278c14f42ab868a) (w 0x8cc4de42b58c8a 0x270c4228249048a 0x187c066829e8573 0xa7e33382b50572))) (q (q (w 0x1b9215ac3a701a9 0x7ca158c6670562 0xae615886df0dd2 0x20c215dc3830561) (w 0xac436f86e908ee 0xc1401b42bd8576 0x224c10c85c10702 0x1ba41248913057a)) (q (w 0xaec15c82b10dbe 0x16e02d88048573 0xc1409082a900f2 0x1b7c37485c103ea) (w 0x1e615c82bb0562 0xa9401c80730fc5 0xddc10b83a5109a 0x2734063403985ba)))) (q (q (q (w 0x1e430f80c90c8a 0x1ba409c41218cce 0x187c06486450dbe 0x4e633382b100f2) (w 0x83c2e089df0035 0xac42048073109a 0x1b7c09c87ab0242 0x187c06486450dd2)) (q (w 0x3c200dc66700f2 0xb5c09b4073834e 0x3c6029820880f3 0x59a090c02b0e09) (w 0x8cc122813783ee 0xa96000829f0273 0xdc17980810369 0xac0d882a51376))) (q (q (w 0x443f280930cd2 0x19b433b8001053e 0x20613382650196 0x2040dac1090b21) (w 0x19b442080cb1386 0x922040c0cb0cee 0x154209bc19f026e 0xac0d881370272)) (q (w 0xa7c00880930dfe 0xe1404089c30002 0x4e6084881a826f 0x2061c28081026e) (w 0xdc40489c900f1 0x26ec2af819f1356 0xa7c113823311ba 0x152412040378002)))))) (q (q (q (q (q (w 0x59c108808d1392 0x25740cf81f70c22 0x18143288247048a 0x6c41c38389006e) (w 0x192c32881330c8e 0x414f89c30102 0x3243394037870a 0x1e62dd862b0ca2)) (q (w 0x91201bc385006e 0x7f411882270006 0x2f414d840d0ece 0x257c04d80330d92) (w 0xe1c42083891036 0x1bfc0d887630e36 0xe000829f006e 0xce29780cd0bc9))) (q (q (w 0x8cc01980310ac5 0xc01b8245046a 0x19a406686208063 0x19ec06686328103) (w 0xe4404081b10522 0x83c019883f0462 0xc0188213042e 0xe1401b8001053e)) (q (w 0xc611985508007 0x92c110849100e5 0x1bd400d86db045a 0x16a428c88410cce) (w 0x1ba41b086e50542 0x6c1a286e10dbe 0x175405280f880e7 0x1ba4377807304ca)))) (q (q (q (w 0x1cc4d081f880e7 0x1cc225832a80e7 0x247c402407383f2 0x17740c4407380e6) (w 0x1bfc4ec8298817b 0x4de4af868c81f3 0x7f612281d7103d 0x3cc07780f51325)) (q (w 0x88611382228427 0x8c61e383c909de 0x1252125c1a70505 0x438186e90462) (w 0x99610b888a8463 0xea4440844f0025 0xe744698495105a 0x1dec11887030d76))) (q (q (w 0x3d400080f31326 0x7443c1426781de 0x413387411326 0x3cc07782310d76) (w 0xa820e8c77b01ea 0x99441583451376 0x2024133874103a2 0x3cc4c9877b0332)) (q (w 0x74600080ef01ea 0x264c3bd89bb040d 0x407780f501e6 0x99e415834504ca) (w 0x1ddc13384470e81 0x111c3bb426783a2 0x264c1c9428383a2 0x407780f501e6))))) (q (q (q (q (w 0xa7e3bd82830e82 0x7ec25e88eb106d 0xa9c374871d0d42 0x3d407989930d76) (w 0x172c2f4895901de 0x8c40e98703037e 0x1d041708001092a 0xa7c1aa877b0506)) (q (w 0x1dca0fdc2670f06 0x17a40fd89ff088a 0x99c3c181d3037e 0x1c0c24a81d10eee) (w 0x29a0e8c2310ef6 0x9a417783450ace 0x10fc11886bb072e 0x3d407780f303a2))) (q (q (w 0x92c0ef41d3896e 0x40c0c3855303a6 0x3bc079843f0d86 0x4c00086e901ea) (w 0x8220e9c1d10886 0xc2c0298473030a 0xf1413682690c5e 0xe5c00086e9078e)) (q (w 0x3cc077843f0d86 0xb1422186cd01ea 0x7dc0e941df83a2 0x8f413289670f06) (w 0x74416284430d9a 0x77e0ef80010dd2 0x20ac1a282a30ced 0x3cc11886bb0432)))) (q (q (q (w 0x1b3411e80f501de 0x437481d10886 0x74a0fdc1df0ca6 0x194c0fd83dd03fe) (w 0x110c366823d03be 0x74400086e9058a 0x1d0422081d083a7 0x25942c741d183a6)) (q (w 0x19c063808d0446 0x154c38184950dd2 0x19e0008213030e 0x51c02681cb0d85) (w 0x1ddc03380130896 0x3d422384950e06 0x84c37480f301de 0x24c42740678002))) (q (q (w 0x7dc10c81e3017e 0x1ba407980ef01ea 0x40e887630426 0xb1c10441cb8ca6) (w 0x24441f4887f0086 0x62447d810307ba 0x19c3a080130dd2 0x1d4a0e9c0010426)) (q (w 0x21fc2c98273068e 0x78c407808d07d2 0x23ec0e981f70396 0x1d040c381890aa6) (w 0x4c374810300ce 0x40e887630426 0x11fc0d8870283a7 0x6242ee83a90926))))))) (q (q (q (q (q (q (w 0x1ddc00082130dd2 0x1aec0e9877b087a 0x3bc0e88763070a 0x74e24a80f501e6) (w 0x74c1ee880f0395 0x1ba408181870aa6 0x7443b182130026 0x1ad410041cb8002)) (q (w 0x125402681b1064a 0x61c2a386e90e06 0x84c00980010426 0x72c3b984450eee) (w 0x72e226804d8002 0x1340798195057d 0x219c1a288f683a7 0xc341728523074a))) (q (q (w 0x8c00e81d30c5e 0x9b41348273051e 0x2fc3c183e908a6 0x72c36181d10ec6) (w 0x3bc07980670e82 0x5d447b401d81ea 0xc3417283a5068a 0x84c13682690c5e)) (q (w 0x1d8c05f87830002 0x114c033874103a2 0xd1c05088348047 0x7401185290432) (w 0x9bc136826907d2 0x1e0c02680010e42 0x1b0c0e88763017e 0x3d407780f30396)))) (q (q (q (w 0x8e221804c803b 0x76011801d0ef5 0x7600e804b0ffd 0x89c38182230929) (w 0x1ba407a801d1242 0x7443b180bf0002 0xd144bf82b2803b 0x1dec08a852f074a)) (q (w 0x6242ca804d0046 0x1b0c1dc82d704f2 0x3d4079884f0396 0x66c405874101de) (w 0x40e887630426 0xa02050c067003a 0x31c1d2808d068a 0x84c1368269061a))) (q (q (w 0x1d0400081d10ec6 0x1b0c00e884f00ce 0x3d407780f30396 0x76050804b0046) (w 0x437482230e05 0x744508227092a 0xf9c0a0401d809a 0x13615b81988047)) (q (w 0x8140c3807510c9 0x1d600e899a80cf 0x1702028c01d00a1 0x741f540a1803a) (w 0x34600e80d0817f 0x121a077c01d13a1 0x7403540f3803a 0x1f600e807c80d7))))) (q (q (q (q (w 0x20c207ac01d03e5 0x740b64115803a 0x5de00e817682db 0x239a00ec01d06c1) (w 0xac0098001087e 0x18604980608397 0x25740e8c2270091 0x110439e80530c56)) (q (w 0x4c3b381cb115a 0x110c01581870a8e 0x4a434f40138dfe 0x17dc113858f038e) (w 0x924123808d0bea 0x5ac38d80c71226 0x62440b80010dca 0x4a63b386ff0056))) (q (q (w 0x163c41081f10edd 0x31c39e808d0732 0x4372844f0bce 0x18ac2a886ff0056) (w 0x64c0ca818f102e 0x1da40948189030a 0x1d9c37f80130056 0x64c01841299156)) (q (w 0x7dc4ed8249048a 0x89c00440318252 0x7dc1248245030a 0xeb4227819c8013) (w 0x13dc1248185032a 0xc43b780130ed2 0xc63b3812903ee 0x9441c881470231)))) (q (q (q (w 0x4a637b802b04aa 0x2f4129825511b5 0x71e3eb819a817b 0x110c360810307ae) (w 0x10fc3918255049e 0x72c01586f68397 0x95412788cc8397 0x1cdc1c2871883a7)) (q (w 0x1f5c2c3839d0f52 0x43439181d30b72 0x764128824f03f2 0x1bdc0e5872b0d82) (w 0x8f405e81290e4e 0x1c4205ec6f70d82 0x4a439380bd088e 0x1042086c44f017b))) (q (q (w 0xf4416584570892 0x66c47d880b11a6 0x954128824f0312 0xac0868711017a) (w 0x1bdc0e5872b0e46 0x43422680bc821b 0x2f400086dc817b 0x1760c8805c817b)) (q (w 0x58a086c2a90279 0x4a60cb800100fa 0x4f6000844309e9 0x8cc0b1c1931325) (w 0x276c00082450492 0x422484f48323 0x13d40c781628327 0x20fc4c941638002)))))) (q (q (q (q (q (w 0x58c00084f51356 0x276c3f68218831f 0x482075c00101d6 0x7fc0498577089a) (w 0x264c3e5864702ba 0x58c0c7870d01d6 0x4f438484f50016 0x401589510db6)) (q (w 0x3ac0c9840281d7 0x427a8191027a 0x3ac060870e81d7 0xac38480a305ca) (w 0x112438340a3827a 0x6140ca86210146 0x13d41228249044e 0x13d2051c0010056))) (q (q (w 0x5742bb8705089a 0x1c340ff813d0e12 0x254400586470126 0x30601580010db6) (w 0x262c34688b70305 0x58c4c9824702be 0x13d40608211042a 0x4dc05180010056)) (q (w 0xae000802b09ea 0x1d52051c3e9025d 0x71c1e940c182de 0xac0c340eb8056) (w 0x43e1a6810e8243 0x5e2097c02b02f5 0xac0f141378056 0x58e01581e4827b)))) (q (q (q (w 0x59a0a5c02b0295 0xac0b441678056 0x5be015817482d3 0xe4a0bac02b02f9) (w 0xac0c441798056 0x5f6015818a82f7 0x143a0c1c02b0331 0x2f44284187817a)) (q (w 0x62e05e88b08313 0x76a0c7c0bd11d5 0xac0e04191817a 0x3f605e80fc8327) (w 0x7320cbc02b0681 0xac1cc41998056 0x35e05e80d68337 0x8120e0c0bd0ba5))) (q (q (w 0xac1bf41c78056 0x73601582248397 0x90a0e9c0bd0519 0xac2be41d98056) (w 0x77e015824083b7 0x10da0f1c02b040d 0xac12641e58056 0x7ce015838a83e3)) (q (w 0x4620fdc02b0501 0xac09841198056 0x21e01580868263 0x212010c02b0041) (w 0xac04440858056 0x36015800c8113 0x83204ac02b0129 0xac0474205817a))))) (q (q (q (q (w 0x2f401581ae811f 0x1fe015807e835f 0x3e05e802b001d 0x6da021c02b0085) (w 0xac0f740bd817a 0x20e0158082836f 0x3e2033c02b00cd 0xac03b40f98056)) (q (w 0x7be01582a280ef 0xa62026c02b0099 0xac14e42078056 0xae0158060841b) (w 0x26f2030c0010fe5 0x8cc05542118002 0x84e00089228157 0x9c2112c22d0415))) (q (q (w 0x340b3818308f2 0x15ca118c1ff0126 0x33c32a4233855e 0x7fc32640cf8c62) (w 0x62c284423d8e96 0xe1411288068317 0x8b42c842258b22 0x4fc11242418416)) (q (w 0x1c407942258d1a 0x4402827d01aa 0x82c0d68227034e 0x4fc3468225071e) (w 0x374130826301c2 0x196406d80b080e3 0x32c0da85ba81bb 0x1a4c057816281e7)))) (q (q (q (w 0x14a41c840af8362 0x88c4b28166827f 0x40c05741678362 0x3cc09940af8aa6) (w 0xfc32840f3872e 0x32409c862a807f 0x4ce079803f0ce6 0x11142ba80af0241)) (q (w 0x3840fc829b0b36 0xfc000801b0d1a 0x72a057c10901e6 0xe0c07741ad83fe) (w 0x19b2077c13302da 0x3bc064c6250192 0x2be05780f3007e 0x14a40ca805f0235))) (q (q (w 0x3be00280710002 0xe44079803f0192 0xe940b6803f815e 0x4cc01f801d0266) (w 0xd8c0fa80d0803b 0x19f201fc195006a 0x482047c683011e 0x2463b386ff0122)) (q (w 0x2be04f82d30ffd 0x72034c47d00d1 0x179c0fc40af815e 0x1ffc00080af00d2) (w 0x15d2001c003003a 0x91c22281850412 0x88c14882270b36 0x1a340dc81130362))))))))) (q (q (q (q (q (q (q (q (w 0x47c084839101c2 0x400d88430006 0x743ff804b013e 0x38406f81128007) (w 0x2be23e87fe80d3 0x2bc04f885d00d1 0x5c2b240c9803a 0x75405d80b706d2)) (q (w 0x27c3ff8913048a 0x5e00e820f01da 0x1a340d8822d0511 0x85c35b88070b22) (w 0xc0648017103e 0x2bc00e80010036 0x12440ba4003803a 0x32c2a78656802f))) (q (q (w 0x7633d80cd0c66 0xb8c3a288ed0b35 0x153c319801d0326 0x7ac0eb861c815f) (w 0x9140b0824509a6 0xd2c3cb821709ce 0x2bc1a287e70eae 0xf601e8390815f)) (q (w 0x1d14170801d0331 0x2de221844f0f26 0xcec0fb82730185 0x52a05dc08d027a) (w 0x280c30e40c3868a 0x2ec19f40c99386 0x32205dc3451306 0x2ec17486330156)))) (q (q (q (w 0x4842a9817b11f6 0x1e2405b83910206 0x741cb86ed015e 0x5bc2ce84410f26) (w 0x19ea064c0010896 0x2ec064879903de 0x4840bd855311f6 0x40c0578657072e)) (q (w 0x2dc1c8844b0f12 0x49205dc0010dda 0x6c434981630166 0x17243c481f90206) (w 0x195c00086ed003a 0x5bc2ce8707015e 0x2dc1c881210aa6 0x10fc4da87928167))) (q (q (w 0x740b7859d0166 0x52a059c0bb0e8a 0x2cc3cb8357003a 0x54200ec0af0cae) (w 0x40c1db8163034e 0x8d404e8246815f 0x1c244da86fa813b 0x1d0c0f1878a8167)) (q (w 0x2ee1758192816f 0x1bba02cc059040d 0x1b6c33386ed00de 0x80c3a5406f8dc2) (w 0x61c2d840c9936a 0x3243ce40d1875e 0x11341c840c98406 0x124415a841281bf))))) (q (q (q (q (w 0x3b60a18287084e 0x3ce0a184270825 0x1bea08fc4430721 0x7d40504117822e) (w 0x4ce0188390824b 0x1d2a0a1c1bd0f2d 0x8c4323411d823a 0x4941b980a082a3)) (q (w 0x7600e876682c3 0x6620b1c0a90d85 0x364068416d85ce 0x2ee1aa80ba81a3) (w 0x3660d582290401 0x1d2c11e811d0145 0x1882051c7470e86 0x188208ec345024a))) (q (q (w 0x61e38286fb0076 0x4361c1810d0141 0x1c320d5c1a30069 0x1c143848647035a) (w 0x4244ec814a835b 0x42637f868d0136 0x1724084829b03f1 0x113c1c8801d0002)) (q (w 0x426223844b0a92 0x276417484410e11 0x1a3447688d1014a 0x1bfc0c188090c42) (w 0x113c1c8801d0536 0x95c08941b5888e 0x111c22581bd8b92 0x2332084c109036a)))) (q (q (q (w 0x884122400f801e 0x91a0dac69303ee 0x51c0e3818503a2 0x42c16b810e838f) (w 0x9c052864505aa 0x201447688d100ca 0x60c40480010dca 0x26d438440278212)) (q (w 0x60c40480b280cb 0x664088819c8167 0x2644e040898112 0x16344af86588133) (w 0x1a3c4da825c8213 0x2cc0da84490722 0x60c09088090aa6 0x6d2059c0270002))) (q (q (w 0x43e2ba868d0206 0x31c0a58345003d 0x1fc3c8401f814a 0x296224839080ff) (w 0x154c00081b511ce 0x10f405986ff0242 0x72e4b582068167 0x7460c188090191)) (q (w 0x1a320eac95b0d19 0x111405941d78136 0x7ae1a586b68167 0x86c0d189e10069) (w 0x40c0ea839083df 0x1c340e58295013e 0xe420eac7050e12 0x23ec0ea829b0112)))))) (q (q (q (q (q (w 0x9c059801d02f6 0x91c0c080c68113 0x88c0b38227011a 0x2cc044805908a2) (w 0xa6c1c84089804e 0x326064810a82cf 0x30c0c0c571099d 0x6c41d4847f0922)) (q (w 0x5ec2ee86fb0e86 0x60c40480648187 0xea446b818080cb 0x78c1a284b10aea) (w 0x12c42c6817b0bba 0x1940d8829b0722 0x2cc00e80890186 0x8841604089804e))) (q (q (w 0x5240c540c3907e 0x1d3412d80f30936 0x120c24883150186 0x3fc083839108fe) (w 0x6c414d81b50752 0x1bec3a1873f0d2a 0x5ec2ee81210aa6 0x3fe085817d11be)) (q (w 0x41e0c188091369 0x41c06d85330211 0x3fc032829b0722 0x165c00e80890216) (w 0x19605980270306 0x51c440800f1371 0x1d9428e839111ce 0x1bfc34e87690062)))) (q (q (q (w 0x23ec00e80010ec2 0x1940be88df02f6 0x8ec346400f8166 0x81c0e58059068a) (w 0x19614d80de80b3 0x2cc00e800f00b2 0x25c43464059804e 0x26040c280228113)) (q (w 0xd1404480f909ce 0x172c3848207022e 0x19400e402382de 0x2cc01380590046) (w 0xc40b3400f801e 0x2cc00e800f0dfe 0x8e258868c801f 0x874085801f0d19))) (q (q (w 0x110c1c886fb0e0a 0x4c22183910536 0x2cc013843f003a 0x5b40c4400f801e) (w 0x14b405d814b06a6 0xe4408183d3075e 0x1d1c3a583e90892 0x3c01387430e7e)) (q (w 0x4e0bd88fb0816 0x20244da89290b19 0x74408580598306 0x10a009c013004e) (w 0x4e4224819d0082 0x257c40d40438ed2 0x164c05883910ca2 0x1d94021810b04f2))))) (q (q (q (q (w 0x1da43b687b30e7a 0x5ec2cb88fb0026 0x58a009c0270306 0x9ac4d540439086) (w 0x38c20c81e10f72 0x7e400f80e080cb 0x220c4f08310803f 0x274c0a54089842e)) (q (w 0x1124000801f0112 0xf9c045881e8167 0x1e2a045c2170b26 0x27aa03fc08b00fe) (w 0x20242cb82790a66 0x30405b408b8306 0x164085807f0116 0x11241c8817b11f6))) (q (q (w 0x3c00980650166 0x2bc0264013804e 0x79c04a80d1012e 0x102c0818279076e) (w 0x5ec47d81210aa6 0x21c09c810a809b 0x1d9439e88e7009a 0xe4400986ff0ed2)) (q (w 0x409084490a8e 0x10f4222800f004e 0xa2c04f821e8027 0x163202cc1f90b92) (w 0x1fe0ce82e113c2 0x60c40480590191 0x27407b40598002 0xb4013825700b2)))) (q (q (q (w 0x17fa02cc00f0026 0x4ac03283d9013a 0x14c048408781c6 0x1061c880410c56) (w 0x206c017c02f134d 0x1044e18551033e 0xb402c80310e7a 0x1660098027001e)) (q (w 0x171c3a6825f0cdd 0x322045c6fb0e9a 0x40c18809003e 0x22a00fc00f004e) (w 0x1722045c16f0bf2 0x24600081f9024e 0x207c0c9834504f5 0x1e7a03fc21700fe))) (q (q (w 0x8417083ed03b6 0x7c048808b00fe 0x4c02c800f004e 0x19cc28c85aa803f) (w 0xe44010c6ff0242 0x16400f80310ede 0x71a00fc013003a 0x1a3c0e340318206)) (q (w 0x8da02cc0010df6 0x68c12481cf01ce 0x9c0f7821b12ba 0x68400f407f8216) (w 0x1b82007c00f0026 0x4e37286ef020e 0x7e000800f004e 0x40094091887a))))))) (q (q (q (q (q (q (w 0x2760cc86e48027 0x187c0d1805b1269 0x21dc00082d705c6 0x1b843728389013a) (w 0x9c00780130002 0x3f40d982908027 0x3cc11981c701b2 0x110c37581e90722)) (q (w 0x237c00086e7087e 0x4c37a801f02fa 0x24400e86e10db6 0x4e0008027001e) (w 0x1bcc0db80730215 0x437288d9010e 0x7c03786f4803f 0x42a00fc0010dca))) (q (q (w 0x60c40480730406 0x1b9400f82c90de6 0x139c322405b8002 0x52c02a834d00c2) (w 0x95c03f85c901aa 0x1b94039810b087e 0x2024009805b003e 0x9c00780910306)) (q (w 0x20a40e340138002 0x7e22783910896 0x4ba013c41f04bd 0x19e4029818d0206) (w 0x156337867d0c2e 0x6d202dc147023d 0x4842a9829b10be 0x1be400f872880c3)))) (q (q (q (w 0x1c341f48296803f 0x403087090e0a 0x7c2030c17b11f6 0x4842a381c702ca) (w 0x1ce0ae81ac80df 0x1fe3cb80b10cad 0x142048c385001d 0x4743e3405192e6)) (q (w 0xe441f48493039a 0x1c3c382870d0df6 0x142011c7090046 0xfa42c9409d888e) (w 0x1c24382870d0df6 0x245409d830c815f 0x195407a8177021e 0x6d408186d702d2))) (q (q (w 0x11241c880af0362 0x404e810b0706 0x5ec47d81210aa6 0x43c052409d888e) (w 0x4842a9809d000a 0x42c05780a4813b 0x1852059c17b11f6 0x3741f481c30162)) (q (w 0x51403340b784f2 0x3ac13f88c501a2 0x23ec1f4887f0b26 0x154c081809502f6) (w 0x25c00a40bb8242 0xee410480d100da 0x31431a81e7076e 0x40c04a874701b6))))) (q (q (q (q (w 0xec31c40158aa6 0x48400a80bb0e96 0x5ec47d81830b0e 0x7ec04b80d0802b) (w 0xd1401dc1e7076e 0x5407a81250146 0x11241c88103012a 0x154c085840b0002)) (q (w 0x23ec0b785e90242 0x27402880b302f6 0x814097406d888e 0x11e318804700a6) (w 0x2ee3b881210a8e 0x127409b82c703a5 0xac00681a90382 0x1ec0c281690162))) (q (q (w 0x2ec07a80350caa 0x1e4421a84490722 0x1a9c3b8878f0e86 0x172c059806d0f16) (w 0x5bc2cb85470aa6 0x14408581830242 0xae0078091088e 0xac12c826302ad)) (q (w 0xae0078091013a 0xe9201fc111007d 0x27c1b2892b02fe 0x27e4d781d8813b) (w 0x172c1f481ff0282 0x1a9421d40bb82de 0x113c03083908183 0x1e4c05d8656818b)))) (q (q (q (w 0x2ee08181c70f2e 0x42e480c503f1 0x15d40ad86b6818b 0x257c08488830b36) (w 0x5ec47d80610722 0xb940cb40c9815a 0x1adc06dc3e901b3 0x1c40388830b36)) (q (w 0x376056895f0212 0xe44057810300dd 0x2be0bd88fb01ba 0x65c4af84b90471) (w 0x4d417283910012 0x10d43188131083e 0x1e3c3a187890f22 0x27408580af0f16))) (q (q (w 0x5bc2fc85cb01ea 0x3642cd409d818a 0xfa400388071106 0x8fc01f80990962) (w 0x8c03081b10722 0x5bc2f485c903f2 0x4062817b0bba 0x1e940cd86388047)) (q (w 0xe4201fc0b70f3a 0xfc05d8061832a 0x9e403f8035030a 0x8c08580730146) (w 0x17a42e581830b2e 0x8e04e80c502de 0x1e440fc84350105 0x8c3c5878f0f12)))))) (q (q (q (q (q (w 0x27a011c0010b92 0xfa420f81970012 0x1cd439287390e52 0x172c2fc80230e5a) (w 0x244007802b02de 0x188408280f08057 0x40c0da803f8df6 0x154c224839100ff)) (q (w 0x20e0b084470242 0x24c0c3804d0c99 0x40c0fb813d02b2 0x24540858391103e) (w 0x404180510892 0xe422381210aa6 0x14c0d7408382c2 0x112408583910126))) (q (q (w 0x1d0c32a863100a2 0xe404187050ee2 0x106a01cc44702c2 0x1413080710182) (w 0x71201cc03904b2 0x6ec08a407185ca 0xe40de80a10706 0x1c4c03886248107)) (q (w 0xe4422780ef00e3 0x1c9439c87290062 0x17e404186f90e5a 0xac01c816f0b96) (w 0x10f4015c00f0122 0x7fc02d86468127 0x31c046813d0286 0x9dc298804b02e6)))) (q (q (q (w 0xd40d5818500ce 0x151c03581290722 0x422081210aa6 0xac007809300b7) (w 0xc405c40678122 0x1be439284430722 0x19e015806700d7 0xac033806b00f9)) (q (w 0x544386402b801e 0xe42033c10b02ba 0x5ac0d2405f80be 0x236227839080d7) (w 0xe42048c16b1229 0x17dc1c8409392be 0x27608d83908133 0xe4204fc12d0721))) (q (q (w 0x22841c840b7907e 0x2a605483908173 0xe4205dc16b02a9 0x3bc1c8405d80ba) (w 0x1060b580408183 0xe42044c16b0111 0x30c1c840c58212 0x10e02183908187)) (q (w 0x4206cc1ed0721 0x8d401940118006 0xce42182470f96 0xfc2a981b50029) (w 0x5608180010242 0xfe31380cd0cdd 0x19e206ec9e10ae9 0x19e2070c6550196))))) (q (q (q (q (w 0x5e2071c631019a 0x206c441858d03d6 0xea073c01113c2 0x23ec0518095036a) (w 0x5ec03985e90aa6 0x2724081816f0242 0x4400180a501ce 0xee223840b001e)) (q (w 0x4401d80150149 0x56223840b001e 0x1e2c3a1834b02f1 0x4400a87650f1e) (w 0x6ba00ac447001e 0xeec068809700ae 0x5ec47d81e7076e 0x4842a98103012a))) (q (q (w 0x5621e80148077 0x4437f803b0e79 0x13c4894057801e 0x1c2437d894f0052) (w 0x4842a98065036a 0x40c16481830b0e 0x1cf40da804c809f 0x154c081804f0dfe)) (q (w 0x4400a84470242 0x374070404d801e 0x294026804f8eca 0x5400789c31406) (w 0x1961648064809b 0x1ce090855300fd 0x1cc31880cd00a9 0x13405280bb00ca)))) (q (q (q (w 0x111c09085470002 0x5400780110592 0x31c0eb8646809b 0xa413c804b0a66) (w 0xa637f87090df6 0x15c01d80891411 0x4842a98029036a 0x60c2c3817b0b2a)) (q (w 0x10f4081800f0022 0x13402784470816 0x560078015014a 0x2ec039803b007d) (w 0x165420580010052 0x2940c1858702f6 0x540078011088e 0x38c3b2403b887a))) (q (q (w 0x5600780150076 0xde00880c9006d 0x862014c0290e09 0x274063809f0136) (w 0x4030805f027e 0x23dc1f480428077 0x2a40628285014e 0xec03c819d015a)) (q (w 0x5340b78037005a 0x23400180b7023e 0x86201bc00f002a 0x4fc489809901ce) (w 0x4046806100be 0x2bc2dd403b823e 0x24c2ba403f8022 0x47c01d803f019e)))))))) (q (q (q (q (q (q (w 0x540468133006e 0x24c2b14037801e 0x114361403b8b76 0x21c05b80c30362) (w 0x177406c811f0156 0x9402e403f82f6 0x31c44b875102be 0xf402f80b9027e)) (q (w 0x161c014803f0076 0x5ec0c1811f0b2a 0x4cc00e8011006e 0x9600a800f011a) (w 0xa610e829b0e09 0x19a447680cb0c8d 0x44a01bc6ff0d1a 0x172412b80370536))) (q (q (w 0x3c00a801d004a 0x16401481f8806f 0x942e48001006e 0x3c0088015003a) (w 0x52012c0df002b 0x69c1004029888a 0x1a3201bc22b01da 0x19c01dc08113c2)) (q (w 0x74001829b0dfe 0xf600780250052 0xee37f803b12e9 0xa4406a81dd002d) (w 0xc14280a7055a 0x67c01780e4802f 0x1aa00bc9c3002e 0x12c00c80c70a86)))) (q (q (q (w 0x1cf2017c185064a 0x1e401780330082 0x151c01d81c7002e 0x9400e81b90242) (w 0x40b8844b001e 0xa400a843f005a 0x641924017807a 0x1c3408b81e48033)) (q (w 0x112c00780110dfe 0x77a016c015087e 0xc03489e11392 0x112c21f800102e2) (w 0xce007803d002a 0x8cc0a783bf0179 0xe9c15682271372 0xbc08982470f96))) (q (q (w 0x22c01985bb0122 0x237c09085190a8e 0x40b8843f02fa 0xf400a844b04ae) (w 0x71c07d8101028e 0xa400e8017005a 0x8ba019c025001e 0x1db43b78769006e)) (q (w 0xb40e380d30066 0x5401e83cb087e 0x237c0b785f90b96 0xa400e801702fa) (w 0x112c00a4017804a 0x21c14d803a805b 0x5c00a843f003a 0xce00780250052))))) (q (q (q (q (w 0x1c3c38481170389 0x85c07440378dfe 0x91447880748077 0xec3a88049044e) (w 0x16ec01784e68077 0xee09085470076 0x5c401d80210edd 0xb401980370536)) (q (w 0x5421f801d0002 0x5c0b785f90b96 0x3e00780250052 0x3c00d86df0025) (w 0x4e1c2800f8002 0x3c22080830045 0x7c22380130896 0x11c0524015888e))) (q (q (w 0x1dc4090854701ba 0xfd40c7825e802f 0x6a40ec831f04ea 0x5a40ff800d0162) (w 0x5c03d8655016a 0x1d0c3c58679086a 0x2cc353878f0f22 0x3c00a800100da)) (q (w 0x4c01580110006 0x60c2cb816f0bf2 0xe2001c445087a 0x1114007807d070a) (w 0x48c05240038006 0xfa40098739073a 0x5438986f90e5a 0x4400187250e6a)))) (q (q (q (w 0xe222843d0056 0x3c009843d0071 0x8a001c4450006 0x4c007800300b6) (w 0x1c06d872c801b 0x1ce401880c1023e 0x1c4c39487350e4a 0x4c00680050df2)) (q (w 0x66a003c003002a 0x363848621020a 0x3409283450419 0x5437d80df04ae) (w 0x172c2fc800903e6 0x1c1c384841f02de 0x1c009870f0e1a 0x23a004c00f0006))) (q (q (w 0xa6c3cb879900ee 0xc003801301be 0x814037400d8012 0x8b43ba80150023) (w 0xc33d80130f32 0xa4c1fa8190802f 0x2840ec817504be 0x49407a83450286)) (q (w 0x1e4c3cc867b002e 0x5bc2fc86ab0f2e 0x37c00180090026 0x35a00bc00f000e) (w 0x8040a783bf055e 0x8dc4dc811904b6 0x44c12383a7044e 0x151c07a8091005e)))))) (q (q (q (q (w 0x4c0be88df0242 0x4040a3801504ae 0xc00b81c701f6 0x3c00380df0012) (w 0xe8c086400d801a 0x24409b81250096 0x3401a8213030a 0x151c06f8017028e)) (q (w 0x3c00380130242 0x10fc00340098012 0x7cc0ab40098012 0x98c12c872d083e) (w 0x1ca421f87390e6a 0xc00380130012 0x172c2fc81c4800f 0xb94001870702de))) (q (q (w 0x5437d87090c42 0x1c3c007800702c2 0x4406f40098026 0x1dd43cc867b045a) (w 0x4c0418003002a 0x3c00381610012 0x61400c806a801b 0x4841138547048e)) (q (w 0x51c40f82150416 0x58400680df0122 0x1c0098083002a 0x3c03e8009001e) (w 0x1c43964007800e 0x3040a382408013 0x1400987390012 0x172c39480150df2)))) (q (q (q (w 0xc003816f0bf2 0x1c94018811e800b 0x1be43948005087e 0x187a001c003000e) (w 0x1bd405280bf031a 0x172c16b80770282 0x1b7c15581bf074a 0xad2002c0010cce)) (q (w 0x9140fe89450392 0xd403182790422 0x1b7c02880f50016 0x17a437a839d0fae) (w 0x2940e6861f02de 0x4c00786db000a 0x1bbc1f484470dc2 0x400186eb0de6))) (w 0x5887a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,55),(2,16644923622),(5,14362787926),(7,224),(9,253),(19,14020088508102268641309),(40,1035951623783432386),(62,136905372737730),(66,4169428079254035374094),(82,1925166),(143,1974318),(144,432),(169,11585609220666350288943),(176,136904298741905),(183,413),(652,3547451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261100 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1bbc00980270de9 0x17e437686670db6 0x4002800782de 0x54c08f40098006) (w 0x146400480130dea 0x400180050242 0x2c0298084800b 0x1b7c0b080510c3e)) (q (w 0x111c00086e10dd6 0x400186ef014a 0x1b7c03e8005001e 0x140008003001e) (w 0x1f40008003000e 0x400186df000a 0x1c2228005801e 0x1421f80010006))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h59 h61 h79 h80 h95 h96 h101 h105 h109 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2261100 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1414,Z2691,Z3877⟩,⟨(R u1 Z421 1),Z1768,(R (R Z2935 u59 59) u61 61),(R Z3959 u78 78)⟩,⟨Z934,Z2053,(R u63 Z3270 63),(R Z4057 u93 93)⟩,⟨(R u119 Z1165 119),(R u110 (R u109 Z2356 109) 110),Z3682,Z4149⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1470 u13 13) u61 61),Z2756,(R Z3902 u93 93)⟩,⟨Z547,(R u98 Z1836 98),Z2981,Z4002⟩,⟨(R u18 Z974 18),(R Z2140 u46 46),Z3399,Z4090⟩,⟨(R u96 Z1226 96),Z2460,Z3760,Z4165⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u127 (R u119 Z2840 119) 127),Z3921⟩,⟨(R (R Z694 u13 13) u46 46),(R u110 (R u98 Z1948 98) 110),(R Z3093 u59 59),Z4020⟩,⟨Z1025,(R (R Z2221 u111 111) u123 123),Z3539,Z4107⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z3806,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1731 98),Z2879,(R Z3941 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,(R Z3199 u61 61),Z4038⟩,⟨(R u82 Z1113 82),Z2254,Z3596,Z4133⟩,⟨(R Z1364 u59 59),Z2630,Z3842,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1425 96),Z2699,Z3881⟩,⟨Z472,Z1790,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z938,Z2057,Z3319,(R Z4061 u93 93)⟩,⟨Z1188,(R u110 (R u109 Z2363 109) 110),Z3688,Z4153⟩⟩,⟨⟨(R u65 Z130 65),Z1507,Z2767,Z3907⟩,⟨Z558,(R u98 Z1840 98),Z2995,Z4006⟩,⟨Z995,(R u110 (R u98 Z2160 98) 110),Z3489,Z4094⟩,⟨Z1236,Z2499,Z3764,Z1236⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u127 (R u119 Z2847 119) 127),Z3926⟩,⟨Z788,Z1971,Z3112,Z4025⟩,⟨Z1043,Z2228,Z3553,Z4111⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z3823,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z349 u69 69),(R u98 Z1737 98),(R Z2884 u55 55),(R (R Z3945 u78 78) u93 93)⟩,⟨(R u82 Z903 82),Z2027,Z3221,Z4043⟩,⟨(R u82 Z1120 82),Z2258,Z3633,Z4137⟩,⟨Z1375,Z2652,Z3858,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1433 96),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z516,Z1796,Z2965,Z3991⟩,⟨Z952,Z2068,Z3328,Z4079⟩,⟨Z1211,(R u63 Z2388 63),Z3710,Z4157⟩⟩,⟨⟨Z175,Z1520,Z2787,Z3912⟩,⟨Z574,(R Z1874 u45 45),Z3015,Z4010⟩,⟨(R u82 Z1007 82),(R Z2191 u59 59),Z3496,Z4098⟩,⟨Z1248,Z2525,Z3774,Z1248⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1666 1) 34),(R u119 Z2855 119),Z3931⟩,⟨Z830,(R u119 Z1990 119),(R (R Z3119 u123 123) u128 128),Z4029⟩,⟨(R u18 Z1077 18),Z2233,Z3577,Z4116⟩,⟨(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z3829,(R u82 Z1328 82)⟩⟩,⟨⟨Z385,(R u98 (R Z1745 u66 66) 98),Z2897,(R Z3950 u78 78)⟩,⟨(R u82 Z910 82),Z2039,(R u63 Z3235 63),Z4047⟩,⟨Z1140,Z2265,Z3642,Z4141⟩,⟨(R (R Z1390 u95 95) u123 123),Z2656,Z3862,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1444,(R u119 Z2727 119),Z3898⟩,⟨(R Z534 u15 15),(R u98 Z1826 98),Z2971,Z3995⟩,⟨Z966,(R Z2089 u45 45),Z3339,Z4085⟩,⟨(R u96 Z1222 96),(R Z2456 u46 46),Z3724,Z4161⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1566 63),Z2804,Z3916⟩,⟨(R Z613 u80 80),(R u34 Z1911 34),Z3085,Z4015⟩,⟨(R u82 Z1011 82),Z2205,Z3506,Z4102⟩,⟨(R (R Z1282 u73 73) u93 93),Z2541,Z3791,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨(R Z322 u15 15),(R u98 (R u65 Z1695 65) 98),Z2872,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z3177,Z4033⟩,⟨(R u18 Z1089 18),Z2243,Z3591,Z4120⟩,⟨Z1341,(R u119 Z2621 119),Z3833,Z1341⟩⟩,⟨⟨(R Z401 u80 80),Z1763,Z2922,(R Z3955 u78 78)⟩,⟨Z917,Z2045,(R u63 Z3265 63),(R Z4052 u93 93)⟩,⟨(R Z1153 u55 55),Z2269,Z3663,Z4145⟩,⟨Z1397,Z2678,Z3873,Z1397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1420 u32 32),Z2693,Z3878⟩,⟨Z460,Z1769,(R (R Z2938 u59 59) u61 61),(R Z3960 u78 78)⟩,⟨Z935,Z2054,(R u63 Z3272 63),(R Z4058 u93 93)⟩,⟨(R Z1176 u95 95),(R u110 (R u109 Z2357 109) 110),Z3683,Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1471 u13 13) u61 61),Z2757,Z3904⟩,⟨(R u79 Z555 79),(R u98 Z1837 98),Z2991,Z4003⟩,⟨(R u18 Z981 18),(R u110 (R u98 Z2154 98) 110),Z3428,Z4091⟩,⟨(R u96 Z1228 96),(R u110 Z2472 110),Z3761,Z4166⟩⟩,⟨⟨Z249,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 (R u119 Z2841 119) 127),Z3922⟩,⟨(R (R Z695 u13 13) u46 46),(R u110 (R u98 Z1949 98) 110),(R Z3094 u59 59),Z4021⟩,⟨Z1032,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3540,Z4108⟩,⟨(R u18 Z1302 18),(R u98 (R u82 Z2577 82) 98),Z3810,(R u18 Z1302 18)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1732 98),(R Z2880 u55 55),(R Z3942 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,(R (R Z3200 u46 46) u61 61),Z4039⟩,⟨(R u82 Z1114 82),Z2255,Z3613,Z4134⟩,⟨(R Z1366 u59 59),(R u119 Z2633 119),Z3848,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1426 96),Z2700,Z3882⟩,⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1792,(R (R (R Z2961 u105 105) u123 123) u125 125),(R Z3985 u93 93)⟩,⟨Z941,Z2059,Z3325,(R Z4062 u93 93)⟩,⟨Z1189,(R u110 Z2367 110),Z3697,Z4154⟩⟩,⟨⟨Z139,Z1509,Z2768,Z3909⟩,⟨(R Z562 u73 73),(R u98 Z1841 98),Z2998,Z4007⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z2161 98) 110),Z3491,Z4095⟩,⟨Z1242,Z2511,Z3765,Z1242⟩⟩,⟨⟨Z300,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u127 (R u119 Z2849 119) 127),Z3927⟩,⟨Z790,(R Z1979 u55 55),Z3113,Z4026⟩,⟨(R (R Z1070 u69 69) u93 93),Z2229,Z3572,Z4112⟩,⟨(R u82 Z1322 82),Z2594,Z3826,(R u82 Z1322 82)⟩⟩,⟨⟨Z356,(R u98 Z1739 98),(R u119 Z2886 119),(R Z3947 u78 78)⟩,⟨(R u82 Z906 82),Z2028,(R u110 Z3222 110),Z4044⟩,⟨Z1129,Z2259,Z3635,Z4138⟩,⟨Z1381,Z2653,Z3859,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1437 96),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨Z522,Z1799,Z2966,Z3992⟩,⟨Z960,Z2074,Z3331,Z4080⟩,⟨(R u96 Z1213 96),(R u63 Z2390 63),Z3716,Z4158⟩⟩,⟨⟨Z176,(R u96 Z1539 96),Z2788,Z3913⟩,⟨Z575,(R Z1877 u45 45),Z3016,Z4011⟩,⟨(R u82 Z1008 82),(R Z2193 u59 59),Z3498,Z4099⟩,⟨Z1254,Z2537,Z3784,Z1254⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),Z2859,Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R u119 Z2003 119),(R (R Z3120 u123 123) u128 128),Z4030⟩,⟨(R u18 Z1081 18),Z2235,Z3579,Z4117⟩,⟨(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3830,(R u82 Z1329 82)⟩⟩,⟨⟨Z386,Z1746,(R Z2911 u128 128),(R Z3952 u78 78)⟩,⟨(R u82 Z912 82),Z2041,(R u63 Z3236 63),Z4048⟩,⟨Z1141,Z2266,Z3644,Z4142⟩,⟨(R (R Z1392 u95 95) u123 123),Z2664,Z3863,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1449,(R (R Z2751 u101 101) u125 125),Z3899⟩,⟨(R u79 Z543 79),(R u98 Z1827 98),Z2972,Z3996⟩,⟨Z967,Z2117,Z3341,Z4086⟩,⟨(R u96 Z1223 96),(R Z2457 u46 46),Z3756,Z4162⟩⟩,⟨⟨(R Z191 u66 66),(R u63 Z1568 63),Z2805,Z3917⟩,⟨(R Z614 u80 80),(R u110 (R u98 Z1942 98) 110),Z3086,Z4016⟩,⟨(R u82 Z1012 82),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3515,Z4103⟩,⟨(R Z1285 u73 73),(R u34 (R u18 Z2551 18) 34),Z3799,(R Z1285 u73 73)⟩⟩,⟨⟨(R u79 Z331 79),(R u34 Z1723 34),Z2873,Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,Z3188,(R Z4034 u93 93)⟩,⟨(R u18 Z1094 18),Z2250,Z3593,Z4121⟩,⟨Z1342,Z2624,Z3835,Z1342⟩⟩,⟨⟨(R Z403 u80 80),Z1764,Z2932,(R Z3956 u78 78)⟩,⟨Z922,Z2046,(R u63 Z3266 63),(R Z4053 u93 93)⟩,⟨(R Z1154 u55 55),Z2271,Z3665,Z4146⟩,⟨Z1398,Z2681,Z3874,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z1421 96),Z2696,Z3879⟩,⟨Z466,Z1777,Z2947,Z3981⟩,⟨Z936,Z2055,Z3317,(R Z4059 u93 93)⟩,⟨Z1182,(R u110 (R u109 Z2358 109) 110),Z3684,Z4151⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1473 u13 13) u61 61),Z2761,Z3905⟩,⟨(R u79 Z556 79),(R u98 Z1838 98),Z2992,Z4004⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3458,Z4092⟩,⟨Z1231,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3762,Z4167⟩⟩,⟨⟨Z261,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u127 (R u119 Z2843 119) 127),Z3923⟩,⟨(R u79 (R u77 Z761 77) 79),Z1958,(R Z3096 u59 59),Z4022⟩,⟨Z1037,Z2223,Z3542,Z4109⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2583 82) 98),Z3813,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1735 98),(R Z2881 u55 55),(R Z3943 u78 78)⟩,⟨(R u82 Z901 82),Z2021,(R (R Z3201 u46 46) u61 61),Z4041⟩,⟨(R u82 Z1115 82),Z2256,Z3620,Z4135⟩,⟨(R Z1367 u59 59),(R Z2644 u123 123),Z3849,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1427 96),Z2707,Z3883⟩,⟨Z512,Z1794,(R (R Z2962 u105 105) u123 123),(R Z3986 u93 93)⟩,⟨Z948,Z2060,Z3326,(R Z4063 u93 93)⟩,⟨Z1192,(R u110 Z2369 110),Z3704,Z4155⟩⟩,⟨⟨Z172,Z1510,Z2778,Z3910⟩,⟨Z565,Z1855,Z3003,Z4008⟩,⟨(R u82 Z998 82),Z2170,Z3493,Z4096⟩,⟨Z1245,Z2512,Z3769,Z1245⟩⟩,⟨⟨Z303,Z1659,(R u127 (R u119 Z2850 119) 127),Z3928⟩,⟨Z792,(R Z1982 u55 55),Z3117,Z4027⟩,⟨(R (R Z1074 u69 69) u93 93),Z2230,Z3574,Z4113⟩,⟨(R u82 Z1323 82),Z2598,Z3827,(R u82 Z1323 82)⟩⟩,⟨⟨Z372,(R u98 Z1740 98),(R u119 Z2891 119),(R Z3948 u78 78)⟩,⟨(R u82 Z907 82),Z2030,(R u110 Z3223 110),Z4045⟩,⟨Z1132,Z2261,Z3639,Z4139⟩,⟨(R Z1388 u95 95),Z2654,Z3860,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨Z113,(R u96 Z1438 96),(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨Z528,(R u34 Z1802 34),Z2968,Z3993⟩,⟨Z961,Z2080,Z3333,Z4081⟩,⟨(R u96 Z1216 96),(R u63 Z2399 63),Z3719,Z4159⟩⟩,⟨⟨Z185,(R u96 Z1541 96),Z2794,Z3914⟩,⟨Z601,Z1905,Z3017,Z4012⟩,⟨(R u82 Z1009 82),(R Z2195 u59 59),Z3500,Z4100⟩,⟨Z1256,Z2538,Z3787,Z1256⟩⟩,⟨⟨Z316,(R u34 (R u1 Z1669 1) 34),Z2870,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u101 101) u111 111),(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨(R u18 Z1083 18),Z2240,Z3585,Z4118⟩,⟨(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3831,(R u82 Z1331 82)⟩⟩,⟨⟨Z398,Z1751,Z2912,(R Z3953 u78 78)⟩,⟨(R u82 Z914 82),Z2042,(R u63 Z3246 63),Z4049⟩,⟨(R Z1151 u55 55),Z2267,Z3649,Z4143⟩,⟨(R (R Z1393 u95 95) u123 123),Z2665,Z3866,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1452,Z2753,Z3900⟩,⟨(R u79 Z544 79),(R u98 Z1828 98),Z2977,Z3999⟩,⟨Z970,(R u34 Z2119 34),Z3349,Z4088⟩,⟨Z1224,(R Z2458 u46 46),Z3758,Z4163⟩⟩,⟨⟨(R u1 Z206 1),(R u63 Z1571 63),(R u127 (R u119 Z2834 119) 127),(R Z3918 u78 78)⟩,⟨(R Z616 u80 80),(R u98 Z1943 98),Z3091,Z4017⟩,⟨Z1021,(R (R Z2218 u105 105) u111 111),Z3536,Z4105⟩,⟨(R (R Z1286 u73 73) u93 93),(R u34 (R u18 Z2557 18) 34),Z3801,(R (R Z1286 u73 73) u93 93)⟩⟩,⟨⟨Z332,(R u34 (R Z1729 u2 2) 34),Z2875,Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),Z2015,Z3192,Z4036⟩,⟨(R u82 Z1103 82),Z2252,Z3594,Z4122⟩,⟨Z1343,(R u119 Z2626 119),Z3837,Z1343⟩⟩,⟨⟨(R Z404 u80 80),Z1765,(R (R Z2933 u59 59) u61 61),(R Z3957 u78 78)⟩,⟨Z924,Z2051,(R u63 Z3267 63),(R Z4054 u93 93)⟩,⟨(R Z1155 u55 55),Z2273,Z3670,Z4147⟩,⟨Z1403,Z2682,Z3875,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1424,Z2697,Z3880⟩,⟨Z471,Z1780,(R (R (R Z2959 u105 105) u123 123) u125 125),Z3982⟩,⟨Z937,Z2056,Z3318,(R Z4060 u93 93)⟩,⟨Z1185,(R u110 (R u109 Z2361 109) 110),Z3686,Z4152⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2762,Z3906⟩,⟨(R u79 Z557 79),(R u98 Z1839 98),Z2994,Z4005⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3488,Z4093⟩,⟨Z1235,Z2488,Z3763,Z1235⟩⟩,⟨⟨Z262,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u127 (R u119 Z2846 119) 127),(R Z3924 u93 93)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1965,Z3111,Z4023⟩,⟨Z1038,Z2224,Z3543,Z4110⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z3817,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1736 98),(R Z2883 u55 55),(R Z3944 u78 78)⟩,⟨(R u82 Z902 82),Z2025,(R u110 Z3220 110),Z4042⟩,⟨(R u82 Z1119 82),Z2257,Z3632,Z4136⟩,⟨Z1370,Z2647,Z3854,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1432 96),Z2710,Z3884⟩,⟨Z515,Z1795,(R (R (R Z2964 u105 105) u123 123) u125 125),Z3990⟩,⟨Z951,Z2067,Z3327,(R Z4064 u93 93)⟩,⟨(R u96 Z1210 96),(R u110 (R Z2381 u78 78) 110),Z3706,Z4156⟩⟩,⟨⟨Z173,Z1519,Z2779,Z3911⟩,⟨Z571,Z1868,Z3004,Z4009⟩,⟨(R u82 Z1000 82),Z2172,Z3495,Z4097⟩,⟨Z1247,Z2513,Z3773,Z1247⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2852 119) 127),Z3929⟩,⟨Z795,(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),Z4028⟩,⟨Z1076,Z2231,Z3575,Z4115⟩,⟨(R u82 Z1325 82),Z2604,Z3828,(R u82 Z1325 82)⟩⟩,⟨⟨Z377,(R u98 Z1742 98),(R u119 Z2892 119),(R Z3949 u78 78)⟩,⟨(R u82 Z909 82),Z2031,(R (R Z3225 u125 125) u128 128),Z4046⟩,⟨Z1135,Z2262,Z3641,Z4140⟩,⟨(R (R Z1389 u95 95) u123 123),Z2655,Z3861,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1439 96),(R (R Z2726 u55 55) u61 61),(R Z3896 u78 78)⟩,⟨Z532,(R u34 Z1810 34),Z2969,Z3994⟩,⟨Z963,(R Z2086 u45 45),Z3335,Z4082⟩,⟨(R u96 Z1217 96),Z2435,Z3722,Z4160⟩⟩,⟨⟨Z186,(R (R Z1551 u78 78) u93 93),Z2802,Z3915⟩,⟨(R Z612 u80 80),(R u34 Z1906 34),Z3071,Z4014⟩,⟨(R u82 Z1010 82),(R Z2196 u59 59),Z3501,Z4101⟩,⟨Z1265,Z2539,Z3789,Z1265⟩⟩,⟨⟨Z319,(R u98 (R u65 Z1689 65) 98),Z2871,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z3123 u128 128),Z4032⟩,⟨(R u18 Z1087 18),Z2242,Z3589,Z4119⟩,⟨(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3832,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z400 u80 80),Z1752,Z2921,(R Z3954 u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2044,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4051 u93 93)⟩,⟨(R Z1152 u55 55),Z2268,Z3661,Z4144⟩,⟨Z1394,Z2673,Z3868,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1469 u61 61),Z2755,Z3901⟩,⟨(R u79 Z545 79),(R u98 Z1829 98),Z2978,Z4000⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3390,Z4089⟩,⟨(R u96 Z1225 96),(R Z2459 u46 46),Z3759,Z4164⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1643 96),(R u127 (R u119 Z2837 119) 127),Z3920⟩,⟨(R Z617 u80 80),(R u98 Z1944 98),(R Z3092 u59 59),(R Z4018 u93 93)⟩,⟨Z1023,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3538,Z4106⟩,⟨(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z3803,(R u18 Z1293 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1730 98),Z2878,Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,(R (R Z3198 u46 46) u61 61),Z4037⟩,⟨(R u82 Z1107 82),Z2253,Z3595,Z4123⟩,⟨(R Z1363 u59 59),(R u119 Z2627 119),Z3840,(R Z1363 u59 59)⟩⟩,⟨⟨(R Z405 u80 80),Z1766,(R (R Z2934 u59 59) u61 61),(R Z3958 u78 78)⟩,⟨Z926,Z2052,(R u63 Z3269 63),(R Z4056 u93 93)⟩,⟨(R u119 Z1162 119),Z2275,Z3680,Z4148⟩,⟨Z1404,Z2690,Z3876,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
