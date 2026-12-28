import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2014705 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 18144022470681) (lf 131405532717199) (lf 62129454063665)) (node (node (lf 918828892453707914) (lf 131956025983066) (lf 918828892453707914) (lf 918828892453707914)) (lf 1941677) (lf 14295916693) (lf 68727732084845)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 120410684874907) (lf 3195173)) (node (lf 17044376608779) (lf 4899528713) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 10805813393) (lf 7583965257) (lf 13651140117478999998514)) (node (node (lf 87420906365067) (lf 136355683172466) (lf 87420906365067) (lf 87420906365067)) (lf 16174686381) (lf 119311441748119) (lf 909407)) (node (lf 47830836371475) (lf 1532085) (lf 6241755165) (lf 3277113)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 1728595) (lf 13724918087124272185396)) (node (lf 97316510998665) (lf 102816619602099) (lf 5973401625) (lf 3260675)) (node (lf 118209782145171) (lf 516127) (lf 778331) (lf 3162439)) (node (lf 8043618172539877081226) (lf 6241755211) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 1089990970954121427) (lf 13872528070710125199416)) (node (lf 3422773267) (lf 12148170901) (lf 977398781112287384) (lf 3326229)) (node (lf 84628054252200188107210772) (lf 12027736546106405347334) (lf 1004422578034032798) (lf 3424599)) (node (lf 17044242358287) (lf 15906480269) (lf 131957301805228) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 2214846481) (lf 8781587041621250719886) (lf 111225898279995991730552880)) (node (node (lf 17043571204103) (lf 1884262) (lf 17043571204103) (lf 17043571204103)) (lf 7449436199) (lf 16443482325) (lf 14020102025499227619420)) (node (lf 117108525703317) (lf 66524279021593) (lf 999920078253801626) (lf 3457327)) (node (lf 32437539397643) (lf 5973286921) (lf 13208364209366475784230) (lf 3342691))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 160532187676712) (lf 132505178595533) (lf 133605898215603)) (node (lf 113810124972175) (lf 132503030800529) (lf 122609976631495) (lf 1958111)) (node (lf 47832446984199) (lf 16980074669) (lf 121510733455517) (lf 3391803)) (node (lf 120409073885339) (lf 1486230763086635018) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 900812294652559497) (lf 136351656640566) (lf 900812294652559497) (lf 900812294652559497)) (lf 126456052383911) (lf 50033618214931) (lf 136905641320661)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 8120901705) (lf 3350935)) (node (lf 118209782145159) (lf 696393) (lf 6376087639) (lf 3195211)) (node (lf 10478164982626875768844) (lf 5436448781) (lf 1080992019110232232) (lf 3359103))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 3959775243) (lf 1089990970954113170) (lf 136905574121688)) (node (lf 10403094675) (lf 1499191) (lf 67626206978131) (lf 3522841)) (node (lf 119307280507029) (lf 127008023060679) (lf 5973352481) (lf 3359067)) (node (lf 86441664369572064459407374) (lf 44535523139599) (lf 7584211023) (lf 1179664)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 88521357631641) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 5301739535) (lf 138553901154406) (lf 5301739535) (lf 5301739535)) (lf 11142328850567661928462) (lf 48934106587159) (lf 16980549853)) (node (lf 17044108140563) (lf 67623924883483) (lf 6241869909) (lf 3326259)) (node (lf 32437673615371) (lf 15638012103) (lf 131407277777095) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 1294366) (lf 22541666230281) (lf 22541666230281)) (lf 12081004712) (lf 132505178595473) (lf 1099011914909499570)) (node (lf 927820697673220230) (lf 32439284441139) (lf 999917878962176150) (lf 1056893)) (node (lf 87421443301511) (lf 2072749) (lf 139103053717661) (lf 3350935)) (node (lf 120407194820747) (lf 120410282221707) (lf 13282160193960348811304) (lf 3252619))) (node (node (node (lf 2885787659) (lf 119859250413626) (lf 2885787659) (lf 2885787659)) (lf 3825541159) (lf 12470512453668838203410) (lf 139104933028053)) (node (lf 7674638256168252833928) (lf 1089971177462849682) (lf 136903762043093) (lf 3547567)) (node (lf 7896026202252887867526) (lf 1745101) (lf 6376054815) (lf 3457359)) (node (lf 14832345243) (lf 14832738507) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 126458199326806) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 5704933397) (lf 136905574121688)) (node (lf 14161207443) (lf 11437260579116744491030) (lf 67626072694811) (lf 3522845)) (node (lf 119307817394325) (lf 127008023044231) (lf 12987084340326780502048) (lf 3539291)) (node (lf 122606352326807) (lf 100949364644900102929465358) (lf 909391) (lf 138548129792016)))) (node (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 10805829785) (lf 5436465169) (lf 67627817787475)) (node (node (lf 2080497671) (lf 2064508) (lf 2080497671) (lf 2080497671)) (lf 7583703081) (lf 12617996333166656798742) (lf 1056831)) (node (lf 47830836387863) (lf 11585104751532957843482) (lf 68725718605853) (lf 3506487)) (node (lf 87421711769747) (lf 14027399305) (lf 131407143526567) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 102266795671606) (lf 92919001325703) (lf 92919001325703)) (lf 6912663591) (lf 941365585509941392) (lf 66528306159669)) (node (lf 1187857) (lf 63225878470707) (lf 5973401685) (lf 3162371)) (node (lf 118207768879239) (lf 516155) (lf 1135028616763703452) (lf 3227973)) (node (lf 6862900449933387776138) (lf 119860459298954) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 11342766217) (lf 133605361377491) (lf 1135043461982617780)) (node (lf 3422724115) (lf 7852171315) (lf 136903762043033) (lf 3244301)) (node (lf 48929945346069) (lf 56630687948871) (lf 14967070879) (lf 3162451)) (node (lf 14832345237) (lf 15906513101) (lf 1639378441399271468) (lf 85771570872336))) (node (node (node (lf 112709673787531) (lf 136353804124246) (lf 112709673787531) (lf 112709673787531)) (lf 1450157) (lf 7852433429) (lf 8255332443)) (node (lf 7748434236364146507923) (lf 12282380438) (lf 122610379350227) (lf 3473695)) (node (lf 972865490711134344) (lf 1646665) (lf 23757471843) (lf 3408225)) (node (lf 999887088878043278) (lf 131405666967751) (lf 131957436235982) (lf 102264782405656))))) (node (node (node (node (node (lf 141838208024582) (lf 1245208) (lf 141838208024582) (lf 141838208024582)) (lf 2214846493) (lf 131405532684431) (lf 111225898279995991999184976)) (node (node (lf 918828892453732493) (lf 133055537627226) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288686631) (lf 14832836821) (lf 68727732019293)) (node (lf 10182981059645553156114) (lf 31339772715033) (lf 999920078253867210) (lf 3309861)) (node (lf 32437673631771) (lf 5973352521) (lf 13208364209916567371846) (lf 3539297))) (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (lf 10805780625) (lf 5436416017) (lf 13651140116928103333938)) (node (node (lf 113809185431691) (lf 138554706460786) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 122610110881991) (lf 909375)) (node (lf 47832446984211) (lf 1532077) (lf 8389369885) (lf 3309881)) (node (lf 120407060603027) (lf 1663051) (lf 1071984270166769830) (lf 3506545))) (node (node (node (lf 900803498022609030) (lf 1490998) (lf 900803498022609030) (lf 900803498022609030)) (lf 127004935774343) (lf 50033618231379) (lf 13724936101522781667380)) (node (lf 114910844559501) (lf 133602945179827) (lf 66526426882073) (lf 3285391)) (node (lf 100615985488007) (lf 1450145) (lf 778327) (lf 3211591)) (node (lf 51129237069845) (lf 7315497035) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 10403045515) (lf 126457662455886) (lf 10403045515) (lf 10403045515)) (lf 1044931881915957384) (lf 981902380739747986) (lf 13872528070710125068344)) (node (lf 5570256915) (lf 16443154611) (lf 1117012018828214424) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 6241853521) (lf 3490135)) (node (lf 86441664369572614550798358) (lf 8707854109071898132620) (lf 138554371571884) (lf 117657408552976)))) (node (node (node (node (lf 9799024774) (lf 138548666662936) (lf 9799024774) (lf 9799024774)) (lf 2214830105) (lf 8781650092566125297806) (lf 132507192074449)) (node (node (lf 43431850270727) (lf 131956831289446) (lf 43431850270727) (lf 43431850270727)) (lf 7449403407) (lf 14832803989) (lf 14020102025499227553884)) (node (lf 954862087250813074) (lf 11511025036863824265240) (lf 990912328639266970) (lf 3506479)) (node (lf 50031738724379) (lf 7047028745) (lf 131407277777123) (lf 3359079))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 114912858316945) (lf 134156727894226)) (node (lf 113810124955787) (lf 16174686353) (lf 122609976631447) (lf 1949918)) (node (lf 87421443301523) (lf 1482909) (lf 139103053766861) (lf 3440955)) (node (lf 102815008776339) (lf 1486237360156401674) (lf 66527500755017) (lf 3506547))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 126455112851590) (lf 63227757748243) (lf 136905641320629)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 5973286937) (lf 3449251)) (node (lf 6715326495144419672198) (lf 178126521466952) (lf 6376087631) (lf 3293515)) (node (lf 10805813403) (lf 7315628109) (lf 1117020816129196200) (lf 3383707))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 12483657899) (lf 5973385299) (lf 16712106216)) (node (lf 12013707411) (lf 11437260579666835947558) (lf 51133398278171) (lf 3391773)) (node (lf 88520954929289) (lf 127007083520135) (lf 12987084340327049003088) (lf 3391835)) (node (lf 88521357615255) (lf 44535523106831) (lf 925807) (lf 131951059927056)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 88521357631633) (lf 5436465229) (lf 1085498367650955440)) (node (node (lf 2080497675) (lf 1966192) (lf 2080497675) (lf 2080497675)) (lf 11142328850567259275278) (lf 48934106488855) (lf 139104597410012)) (node (lf 30238247673875) (lf 11584834533905444192282) (lf 6241869901) (lf 3359031)) (node (lf 50029859659787) (lf 13490512009) (lf 131407277777063) (lf 3211625))) (node (node (node (lf 9740205152083120300038) (lf 131951999451166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1368103) (lf 132505178579089) (lf 133605831098546)) (node (lf 927828394321764490) (lf 63225610018867) (lf 999917878962077846) (lf 8658034801)) (node (lf 100615985504407) (lf 2072733) (lf 139103053652125) (lf 3547567)) (node (lf 120409073901723) (lf 120410416439435) (lf 13282196222757367775272) (lf 3375481))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 2751782921) (lf 120410953392339) (lf 139104933028021)) (node (lf 1204243) (lf 1089973376486105234) (lf 119311441764505) (lf 3383707)) (node (lf 7896026205551489900678) (lf 14228750536) (lf 6375989279) (lf 3490127)) (node (lf 10805813389) (lf 15906480331) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 9887797121270329483274) (lf 1753174) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234829) (lf 6241853525) (lf 8389615731)) (node (lf 12013756563) (lf 100617327796375) (lf 104576584825608357357961290) (lf 3359007)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 12987084339227268874272) (lf 3244381)) (node (lf 87421577519247) (lf 100949364644900102929432590) (lf 16175194343) (lf 85772107743256)))) (node (node (node (node (lf 9597689991) (lf 1277980) (lf 9597689991) (lf 9597689991)) (lf 10805829777) (lf 62127843434513) (lf 67627817787443)) (node (node (lf 43432789794823) (lf 133057014022256) (lf 43432789794823) (lf 43432789794823)) (lf 7583703057) (lf 12617996332616565440534) (lf 1007727)) (node (lf 30238247673863) (lf 94905178124557991190806554) (lf 8389369941) (lf 3522871)) (node (lf 87421711769739) (lf 15638143177) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 1080978823360118928) (lf 68727329415253)) (node (lf 82209907429036952849072140) (lf 63225610002451) (lf 48934106603545) (lf 3187075)) (node (lf 118209782161559) (lf 4228341791) (lf 1135028616763637916) (lf 3260741)) (node (lf 8043618172539944263826) (lf 119860593516682) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 15637749927) (lf 120410953375891) (lf 2039929)) (node (lf 1812127763) (lf 3825639445) (lf 136903762026649) (lf 3457297)) (node (lf 48929945346057) (lf 47834057990151) (lf 14967038159) (lf 3277139)) (node (lf 8117288054694580748428) (lf 14027432077) (lf 139104396091597) (lf 86871082516496))) (node (node (node (lf 112710479093899) (lf 138552827412566) (lf 112710479093899) (lf 112710479093899)) (lf 11879686285) (lf 14564368595) (lf 8255332411)) (node (lf 15944596496403) (lf 12282282134) (lf 121510733439179) (lf 3490079)) (node (lf 972865490711117960) (lf 5436416071) (lf 1884387) (lf 3440993)) (node (lf 999887088878010510) (lf 131405666967695) (lf 1974385) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 18144022437905) (lf 8781650092566125297862) (lf 111225898279995991999184944)) (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 7449485355) (lf 16443449557) (lf 68727329366109)) (node (lf 86321931657363) (lf 66524279136297) (lf 8191345281055680184474) (lf 3326245)) (node (lf 50029859676187) (lf 7047094345) (lf 13208364209916567371814) (lf 3162467))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 725166411895472272) (lf 7583965201) (lf 134706483716275)) (node (node (lf 87420906365063) (lf 138555109113976) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 122610110881943) (lf 778303)) (node (lf 30238650327047) (lf 1532061) (lf 105181121517887267174711324) (lf 3326265)) (node (lf 102814874558603) (lf 50033081294923) (lf 1071983720075411622) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 63227757764691) (lf 13724936103172250435636)) (node (lf 114910844559497) (lf 133603213615283) (lf 8120901717) (lf 3293443)) (node (lf 118208171532423) (lf 1441952) (lf 778319) (lf 3342663)) (node (lf 10478164982626875818004) (lf 6241787981) (lf 132506789159081) (lf 3506557))) (node (node (node (lf 11476787339) (lf 1687630) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 1089988771796639890) (lf 13872528070709319761976)) (node (lf 5570453523) (lf 1482901) (lf 1794139) (lf 3424537)) (node (lf 88520954929301) (lf 127007486189767) (lf 6241853473) (lf 3539287)) (node (lf 86441664369572614550798350) (lf 1695823) (lf 1957999) (lf 119856431841296)))) (node (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 2214830097) (lf 8781650092566125265038) (lf 1085498367919587536)) (node (node (lf 2080514063) (lf 133056342933606) (lf 2080514063) (lf 2080514063)) (lf 11142328850567661961254) (lf 16443416725) (lf 14020102025498824900700)) (node (lf 954862087519248530) (lf 11511308765289616048152) (lf 999919527894007962) (lf 3522863)) (node (lf 32437673615379) (lf 14027399367) (lf 128108608643271) (lf 3424615))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 132505178595529) (lf 134156727894194)) (node (lf 113810124955783) (lf 1080961228892078224) (lf 118211661586583) (lf 8658067577)) (node (lf 100615582834835) (lf 2072757) (lf 121510733389981) (lf 3506491)) (node (lf 120407194820755) (lf 120410416455883) (lf 66528037642313) (lf 3309941))) (node (node (node (lf 1006739467) (lf 113262180548666) (lf 1006739467) (lf 1006739467)) (lf 126456052375686) (lf 63228026183699) (lf 139104664576213)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 8120901657) (lf 3482023)) (node (lf 7895918115861830975622) (lf 1679561) (lf 6376087583) (lf 3342667)) (node (lf 121506840682651) (lf 7315496973) (lf 1117024664621220008) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11544125578) (lf 6241820755) (lf 16712106200)) (node (lf 10403111059) (lf 11437260579666835947542) (lf 51133398212635) (lf 3440925)) (node (lf 119307817394327) (lf 127008023109831) (lf 12987084340327049003040) (lf 3440987)) (node (lf 88521357615247) (lf 61028197523471) (lf 7449927759) (lf 133050571571216)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 10805829789) (lf 5436465225) (lf 1085497268139327664)) (node (node (lf 43432789794827) (lf 1982578) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 12617996333166656897094) (lf 1056891)) (node (lf 17044108140551) (lf 11585104751532957909034) (lf 8389369947) (lf 3408183)) (node (lf 50031738740763) (lf 14564335817) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 9740205152083657170950) (lf 136350046027806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3691323431) (lf 132505178546321) (lf 2007157)) (node (lf 927828394321764486) (lf 63225878454323) (lf 999917328870719638) (lf 1056889)) (node (lf 118208171548823) (lf 1135009372759752860) (lf 1135028616763703500) (lf 3178821)) (node (lf 120409073868947) (lf 119860593524939) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 5033287691) (lf 1523770) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 133605092925651) (lf 1117027414004367540)) (node (lf 1543675923) (lf 1482805) (lf 136903762043081) (lf 3178761)) (node (lf 7896026205551422750854) (lf 1630279) (lf 14967070935) (lf 3539279)) (node (lf 14832378013) (lf 13758980237) (lf 68726792233005) (lf 3539327))) (node (node (node (lf 86321394720907) (lf 131955757547606) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 7852499029) (lf 8389615707)) (node (lf 14161240211) (lf 100617260679318) (lf 104576584825608357357961242) (lf 3408159)) (node (lf 972865490711134356) (lf 1035941177416278150) (lf 1859683) (lf 3318163)) (node (lf 720663361889681550) (lf 100949364644899552838074382) (lf 16175194319) (lf 86871619387416)))) (node (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 88521223381137) (lf 7583965261) (lf 64329148424243)) (node (node (lf 5301723143) (lf 136355548954736) (lf 5301723143) (lf 5301723143)) (lf 62125695639569) (lf 122610110882003) (lf 1007711)) (node (lf 47832447000599) (lf 12550824091) (lf 6241820701) (lf 3178809)) (node (lf 102815008792731) (lf 14564270217) (lf 1071984270166999238) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912192706764806) (lf 1080978823360086160) (lf 68727597867093)) (node (lf 82209907429036952849072136) (lf 11289920813158069854226) (lf 5973401673) (lf 3195139)) (node (lf 100615985488019) (lf 516151) (lf 1135028616360984732) (lf 3293509)) (node (lf 8043618172539944263818) (lf 1679437) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 10403029131) (lf 138550948364346) (lf 10403029131) (lf 10403029131)) (lf 11879653513) (lf 133605092909203) (lf 66528306077753)) (node (lf 3422740499) (lf 7852204085) (lf 136903761928345) (lf 3522833)) (node (lf 48932092846103) (lf 56630151012359) (lf 14967038111) (lf 3342675)) (node (lf 1302559) (lf 15906611405) (lf 132507057627309) (lf 100065222246416))) (node (node (node (lf 112711552868493) (lf 126458467762266) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 14832804051) (lf 8255135803)) (node (lf 29139004497941) (lf 100617260679318) (lf 121510733439131) (lf 3522847)) (node (lf 1269787) (lf 5973286983) (lf 1982691) (lf 3473761)) (node (lf 999886538786652302) (lf 131405532717255) (lf 62129722695761) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 2214846489) (lf 8191291231262545068174) (lf 111225898279995991998988336)) (node (node (lf 17043571204107) (lf 138553095848026) (lf 17043571204107) (lf 17043571204107)) (lf 2886000655) (lf 14564368533) (lf 114852675792889672658419804)) (node (lf 99516339658901) (lf 66524279136281) (lf 999920078253867162) (lf 3211559)) (node (lf 50029725442067) (lf 5436416009) (lf 13208364209916567142438) (lf 3309923))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (lf 434221) (lf 101553901283135817486237712) (lf 134706483585203)) (node (lf 113809185431687) (lf 16174686377) (lf 119311441649815) (lf 14093889000143992897598)) (node (lf 47832447049751) (lf 2072763) (lf 139103053766869) (lf 3359035)) (node (lf 120407060603019) (lf 50033081278475) (lf 1908841) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 100066833784966) (lf 63228026216531) (lf 139104933028083)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 5973385241) (lf 3326211)) (node (lf 118209782210711) (lf 630857) (lf 778271) (lf 3162443)) (node (lf 10478164982626875817996) (lf 7315529805) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 13624270987) (lf 131955220676686) (lf 13624270987) (lf 13624270987)) (lf 3959791659) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 10134659219) (lf 2007221) (lf 51133398278219) (lf 3490073)) (node (lf 84122774184073) (lf 113812943986823) (lf 6241787937) (lf 3211609)) (node (lf 86441664369572614550765582) (lf 44535523139655) (lf 7584211047) (lf 126453501706256)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 2214797329) (lf 8781650092016033906830) (lf 1085498367919587504)) (node (node (lf 43432789811215) (lf 136354877866086) (lf 43432789811215) (lf 43432789811215)) (lf 11142328850567661961230) (lf 1761367) (lf 16980549869)) (node (lf 1237015) (lf 1531963) (lf 1810525) (lf 3309875)) (node (lf 50029859659795) (lf 14564270279) (lf 128108608643239) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 114912858284177) (lf 134156727763122)) (node (lf 711647915559436422) (lf 1466419) (lf 999917878962176198) (lf 8658067569)) (node (lf 118207768879251) (lf 1417373) (lf 139103053766813) (lf 3522875)) (node (lf 102815008776331) (lf 113813212455051) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 1812045835) (lf 117660227125306) (lf 1812045835) (lf 1812045835)) (lf 1384489) (lf 12470512451469814947858) (lf 139104664576181)) (node (lf 7674638256168252850312) (lf 837769598330101906) (lf 103972048106303450790821912) (lf 3514795)) (node (lf 7896026205551489900690) (lf 1745097) (lf 6376054863) (lf 3359055)) (node (lf 10537361557) (lf 14027432139) (lf 1941613) (lf 3441023))) (node (node (node (lf 15944059559947) (lf 119861129461846) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 7852433491) (lf 16712007896)) (node (lf 12013723795) (lf 11437260579666835849238) (lf 67626206978075) (lf 3490077)) (node (lf 119307280507017) (lf 118211393151111) (lf 12987084340327048937504) (lf 3490139)) (node (lf 88521357582479) (lf 100949364644900102929465414) (lf 909415) (lf 136349106503696)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 88521357598865) (lf 7583965263) (lf 1990771)) (node (node (lf 5301723147) (lf 2031736) (lf 5301723147) (lf 5301723147)) (lf 7583703085) (lf 12617996333166656897046) (lf 1056879)) (node (lf 30238650343447) (lf 11585104751532957909018) (lf 6241869853) (lf 3424567)) (node (lf 50031738707987) (lf 15638077641) (lf 131407143526599) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 138549069316126) (lf 84122371432583) (lf 84122371432583)) (lf 3691307015) (lf 1080978823360118984) (lf 68727597867123)) (node (lf 927828394254614662) (lf 32439284424723) (lf 1777753) (lf 1056881)) (node (lf 100615582834823) (lf 4228341815) (lf 995415378645057692) (lf 3195205)) (node (lf 120409073868939) (lf 113263389532298) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 133605361361107) (lf 1135041812513849524)) (node (lf 1812111379) (lf 3825639475) (lf 119311441666201) (lf 3211529)) (node (lf 1253401) (lf 47834058006599) (lf 14967070927) (lf 3244369)) (node (lf 10537312397) (lf 14832771277) (lf 1639371844329504812) (lf 83572547584016))) (node (node (node (lf 95117487743115) (lf 133055269191766) (lf 95117487743115) (lf 95117487743115)) (lf 1417387) (lf 6241820693) (lf 8389615675)) (node (lf 14161436819) (lf 12282380454) (lf 104576584825608357357895706) (lf 3440927)) (node (lf 972861642219094152) (lf 1035945575462789254) (lf 23757373539) (lf 3375457)) (node (lf 999887088878043286) (lf 131405666967755) (lf 16040911055) (lf 100065759117336)))) (node (node (node (node (lf 11208302727) (lf 133051376877596) (lf 11208302727) (lf 11208302727)) (lf 10805813401) (lf 5436448785) (lf 13651140117479000129586)) (node (node (lf 5301854223) (lf 138554572243056) (lf 5301854223) (lf 5301854223)) (lf 11879686289) (lf 119311441748167) (lf 1007679)) (node (lf 30238650327059) (lf 102816283967642) (lf 8389369933) (lf 3211577)) (node (lf 120407194837147) (lf 15638012041) (lf 1071984270166999206) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 1080978823225868432) (lf 68727597867061)) (node (lf 97316511015049) (lf 11289920815357093109778) (lf 8120901719) (lf 3227907)) (node (lf 118208171532435) (lf 4228309023) (lf 1826911) (lf 3342661)) (node (lf 8043618171440365453450) (lf 5436448843) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 15637815465) (lf 133605361344659) (lf 13872528070710125199448)) (node (lf 5570224147) (lf 1482931) (lf 1117012018962530504) (lf 3178773)) (node (lf 84628054144109948558278664) (lf 12027664488512367419398) (lf 14966972575) (lf 3359063)) (node (lf 18144022421519) (lf 14832738445) (lf 138554573168812) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 1785946) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417357) (lf 16443416787) (lf 2072701)) (node (lf 46731190542357) (lf 31339772813337) (lf 122610245066955) (lf 3178789)) (node (lf 17044376608787) (lf 7047028807) (lf 1892455) (lf 3490145)) (node (lf 1318945) (lf 113813078204559) (lf 62129722695729) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4a453c54507dd 0x104420548a9872a 0x103c1c6840a9157 0x17bc2f5888a915b) (w 0x22c6046828e915f 0x1bca3c5c7cb0f15 0x133440046f38f96 0x227426688049167)) (q (w 0x22ce459888e916b 0x138a45bc7b70f69 0x135c1a948b9872a 0x22f63db877a9177) (w 0x198c2b887b58f6a 0x23062d4865e917f 0x79c461c6f30eed 0x1b4c3e486a6918b))) (q (q (w 0x231e3e587768da7 0x1ddc464c7cb0f91 0x15c4466c6a71197 0x1c9e3e58726919f) (w 0x234644584250fcd 0x234e41984250fb5 0x1eca3c7c6cd0f1d 0x96c2e648c99192)) (q (w 0x235e011840c91ab 0x103446cc3cf1151 0x10ac217835291b7 0x237e1d7835291bb) (w 0x1e5a470c6d10df9 0xd2c2ec87390f62 0x1e5e11c828c8bb3 0x238e44085171039)))) (q (q (q (w 0x1f52472c7d30d4d 0x239e37e86a70da2 0x23a638487a10df1 0xbe2475c3550819) (w 0x83c2b848ed821e 0x6540f248ef884a 0x236e46d840e91e3 0x7f2479c2cd0015)) (q (w 0xe5425948f5828e 0xda412548f7871a 0x166c25948f9805a 0x45c0f348fb8d56) (w 0x19ba47ec33f040e 0x191c31748ff89b2 0x1b0c39d834a9203 0x1f043e187788d87))) (q (q (w 0x240e09a81fa8e77 0x1dfa482c333106d 0x1e843a849078f02 0x242615383448ea3) (w 0x1c2c3a9c7810ea5 0x243619682309217 0x243e1a28279054e 0x15ba365c6cb0e2d)) (q (w 0xcdc41347179186 0x68c0d3800a866f 0x6840d2800a9223 0x1da63e587688343) (w 0x19d442e49138eee 0x1b3c396491590a2 0x1ca63e18728922f 0x245c3b749198dea))))) (q (q (q (q (w 0x6844888850922f 0x24463b487be8343 0xd1448dc2790669 0xd2c364873e923b) (w 0xdb4202491f8e0a 0x1f3e3e786a69243 0x248e29583ad0a11 0xea245dc4d31175)) (q (w 0xd2c39a86bb0e8e 0x249622c84ae8e8f 0x2a493c6cd0e11 0x240dd49298156) (w 0x6c400541bb837a 0x1c4a495c1ad037b 0xabc18b47138f96 0xbbc3678718925b))) (q (q (w 0x1edc3b0492f8df6 0x1264499c6f71263 0x1d7e3e5875e926b 0x1b2c37b49378f66) (w 0x24ee07681549273 0x1a9c38487a10fa1 0x5ca49ec2910e13 0x1b44386493f8266)) (q (w 0x250629583528e1b 0x250e41e84bf1091 0x1f024a2c75f0eed 0x1b3c37d49478f86) (w 0x252626c866c8df7 0x8c24a5c25f0461 0x1ef4380494d84b6 0x15ba380c2290e3e)))) (q (q (q (w 0x7e2367c6cf0efe 0x253e0d7871f8156 0x1a224a8c1af0015 0x1cd41a549538ce6) (w 0x17ac2f785b092ab 0x8a4364870492af 0x1c161d985088d93 0x6ac4acc12b03ed)) (q (w 0x2576323866c92b7 0x19b4337864b1299 0x257e1908230929b 0xc3249fc219127d) (w 0x6ac00547018e02 0x6cc0fe4961835e 0x25962f286aa92c7 0x18b24b3c3b30015))) (q (q (w 0x6b40fb49698c8e 0x25b62a1856e92d7 0x1ddc3a7c7cb0e9d 0x1daa4b8c3f312df) (w 0x16d444f49738f86 0x191c33449759122 0x25e62ed861092ef 0xb9424581d90219)) (q (w 0x101403380ae83b3 0xb7c17b497b881a 0x25fe49a81e692fb 0x260642a867d10fd) (w 0x260e1a08339104d 0x21f24c2c3b30a05 0x161a4c3c88d088e 0xfcc42f49898b52)))))) (q (q (q (q (q (w 0x17b4438498b8932 0x151c418498d90be 0x2646170810c931f 0x79a4c9c52d03b5) (w 0x26561a0829111d2 0x184430783970b95 0x26662f38892932f 0x214c41781831031)) (q (w 0x1f4e3c087d29337 0x22724cec8e703cd 0xbe24cfc6b70d6a 0x184a096c12d058e) (w 0x1e7a4d0c3950736 0x17ac44946cd8d9a 0xd3c1a8843e8f3f 0x1ea63db87a89347))) (q (q (w 0x1f2c3d2472b8e56 0x183c1ec85e28f4b 0x8440fb47cb8c26 0x14341e883b6934b) (w 0xdbc01749a78a0e 0x20fc11c887c805f 0x26ae1eb853c9353 0x19924d6c0ad1251)) (q (w 0x150c43949af8f66 0x26ce2a288649363 0x26d60a2813f0015 0x9b20dec1450379) (w 0x26e618f89b784ee 0x1bfc4ddc7bb0d71 0x198a4dec2290006 0x1f0c3d349bf899a)))) (q (q (q (w 0x2706243810c8f4f 0x270e0b981790642 0xa4e2c39d0089 0xdda35cc6bb0d72) (w 0xac20646bb871a 0x272631b8620938f 0x1aee20786bb0815 0x1224e5c47d0a79)) (q (w 0x2736124802f0732 0x273e115822d0669 0xd4a4e8c54110fd 0x1b4439749d3885a) (w 0x1cbe2e7868a8da3 0x26fa4eac3070cc5 0x8e42c449bf860e 0x275e05681fa8b13))) (q (q (w 0x15ce2b987b50cc9 0x140c293c5271281 0x27661b7800a9283 0x276e34982e70ca9) (w 0x11924eec2b9062d 0x10b420649df88fe 0x278e2db860c93c3 0x1cd43acc7bb0eb1)) (q (w 0x10942d4857293cb 0x279e132831e8ae7 0x1e324f4c4590a19 0xdb4207478d8f6e) (w 0x17dc49049eb8bee 0xa401684b49243 0x27be241835293db 0x27c6012802d080d))))) (q (q (q (q (w 0xd4a4f9c3630809 0x97c2e549f5875a 0x12d24fbc60d0c22 0x169c33749f986de) (w 0x27f612f866e93f7 0x33415280470191 0x26ec39a49ff8142 0xb3a39ac34b0006)) (q (w 0xadc4de49bb85be 0xb9c32c42b78562 0x2840fc4a018d22 0x12142f086929407) (w 0xb2418f4a0586a6 0x247e48f8228940f 0x2052504c2790689 0xdca505c86f0316))) (q (q (w 0xd4429d4a0d871e 0x10942b845398a72 0x283e034840e8a77 0x12c23d1c7810f45) (w 0x12243154a1188b2 0x285622b85071427 0x285e25a838f0961 0x32a50cc08d0fb9)) (q (w 0x125a50dc3d707be 0x287634e81e31266 0x78c50fc8c30ad9 0x140c0be850f1443) (w 0x14341e885069447 0x154408c81e2944b 0x28a61648632944f 0x198a515c7c30de9)))) (q (q (q (w 0x18dc464c6a71192 0x2336466856c945b 0x13cc517c9730f99 0x150435885150d4e) (w 0xc418481629463 0xe941d387348063 0xe5c1c685a28613 0x28d614086929467)) (q (w 0x141c2818069076d 0xb8c3138654946f 0x28e61ee85e28cab 0x11a51dc2a70c1d) (w 0x15c251ec0210726 0x78a51fc499128a 0x1daa520c1950676 0x13dc520876b9456))) (q (q (w 0x110c39a4a2b832a 0x9f451c4a438892 0x15c251cc6130c1a 0x291e0f28a459186) (w 0x78a524c08f0832 0x11a525c33b0306 0x293606880cd0036 0x293e2ad836d0969)) (q (w 0x294633a851509ed 0x25ee206802512f5 0x294e03480630815 0x244e27a89130ad9) (w 0xea436387310e99 0x1e8c3bf474d8006 0x1e8e0cf81f88eff 0x15b252ac93905d9))))))) (q (q (q (q (q (q (w 0x78a3b0c761117a 0x105c30148bd948a 0x296628b88cc94af 0xcfc093893503c5) (w 0x9042dc859e926b 0x2976266856c94b7 0x1d8a52fc2a50689 0x12643e9c6a70fa6)) (q (w 0x298e3e686a694c3 0xbea532c5231199 0x14544664a67847e 0x1f043e187cc94d3) (w 0x1f3634387c18d4e 0x29a239fc73f0695 0x10442b74a698cea 0x1f24463856a94d7))) (q (q (w 0x1d8e3c087628f93 0x231e093833f14c1 0xc6c530c6d10fa9 0x1ccc38d4a6d8d4e) (w 0x1a9c17687d50e37 0x29c603381f894df 0x29ce257802b0961 0x12ba53ac71b05e1)) (q (w 0x79253bca7306ea 0xa41254a799186 0x15aa53dc2f705f2 0x49c0f14a7d896e) (w 0x1cf43ba87ac94ff 0xd12540c34b0c86 0x24c424b4a838556 0x3c417c4a858ef6)))) (q (q (q (w 0x2a262de866e950f 0x2a2e2de82410b3d 0x2a3632582c30c59 0xdca39cc7390695) (w 0x2a3e2ce859f005a 0x23562ce88d50b49 0x1a4a548c5b50cd1 0x96c2e44a938c8e)) (q (w 0x192c161862e952b 0x2a660ca84f6952f 0x1a9a39ec73d0695 0x196254dc6750a9a) (w 0x2a76315863305c6 0x176252cc67d14b1 0x1f243534a9f84e2 0x43c37e81e68f93))) (q (q (w 0x27941a546fd8e66 0x15c2550c45113cb 0x1e043b7497192e2 0x2a8e0db850c8edf) (w 0xbb2530ca610d4d 0x298418b4aa5824e 0x2a6c465856e94c3 0x28bc27a48cb8a2a)) (q (w 0xdb42574a2f8d4e 0x7dc03181fa9537 0x23c0f24aa78d52 0x2aae1aa83f29553) (w 0x2ab617c802905ed 0x248a4c8c0eb1321 0x15544f449238aae 0x24862ad892093d3))))) (q (q (q (q (w 0x2302500c4891401 0x151c47e48c18d66 0x26162ab898491fb 0x26fa557c55b13f1) (w 0x153452049bf8d6a 0x299e09b8a669483 0x23ba528c54114a1 0x1adc29d48ef8d6e)) (q (w 0x29fe19f8a7e8a77 0x28aa518c6751461 0x150c51f4a2b8cfa 0x29262a98a48947f) (w 0x22f2534c54114d1 0x150448948bd8a8e 0x232e2a388ca9227 0xa2b9c6b70ae5))) (q (q (w 0x1b1c00146c58d8a 0x1af635e80028d8f 0xa35fc6bf0005 0x1bfc11440038d82) (w 0x8a638182288d83 0x1a9a1a5c7370695 0x1f4435346ff8faa 0x1bae3e186ea8d4f)) (q (w 0x1b6a372c7b70dc9 0x1e0437346db8f42 0x1bbe3c086ee8dcf 0x1ba236ec7330db9) (w 0x1ccc37846e98e66 0x1c0e3dd87848de3 0x1d22399c7bb0e81 0x1ef435e47378f7a)))) (q (q (q (w 0xd2e3de834a8d7b 0x1ce235fc7b10d7d 0x1e6c00147398f62 0x1d063ba874a8007) (w 0x1cf2362c7750d89 0x1cc4370473d8eea 0x1c4639887108dc3 0x1b1a392c7310e49)) (q (w 0x11fc32a46c78e62 0x1cc62a88a7e8cab 0x29223a4c54d1455 0x1ac4534474b8412) (w 0x1e062a888c68eeb 0x184a3c2c6b11195 0x178c13e822b0b96 0x1e860c583168f37))) (q (q (w 0x26e23d8c3dd0c21 0x1c3a3dbc00901ea 0x24dc24b47bb8d8a 0x61439847bd8cc6) (w 0x1f4623e8a128f87 0x1f56316847f0c65 0xee2463c5f30d55 0x9f42f148cb80ce)) (q (w 0x178213ec60d0c26 0x48436349378502 0x284e3248a908243 0x181a515c97314c5) (w 0x3c42314a498d9a 0x29fe07b846294d3 0x18ba558c06504d9 0x2ad61578ab38882)))))) (q (q (q (q (q (w 0xbe255bc185144d 0x28e255cc2cb027a 0x11042834a398b6a 0x281a55dc49702fa) (w 0x28744734a07936e 0x12d255ec119144e 0x1bec0f14abf86e2 0xd741f94ac191ca)) (q (w 0x13d2045c5ed0116 0x1efc344435d9222 0x1ef608e87bc9223 0x2b0e34585cf0c21) (w 0x1a243d0861d09e9 0x2b1e09e800a958b 0x47424b4ac98286 0x2b36012800a9597))) (q (q (w 0x1ef2567c2af11d9 0x1cf43ca47bd860e 0x175c39e879895a3 0x2b5605281fa95a7) (w 0x23ae24c808511d5 0x8c256bc02b0015 0xa9413c8ad98656 0x174c2e8891e95b7)) (q (w 0xd1414a8608923f 0x9e4156465d8cba 0x19743324add868a 0x1ecc32f879d0f66) (w 0x24de49b86928cbb 0x2b1256fc4410961 0x13d2562c5190316 0x2a1a570c1850a32)))) (q (q (q (w 0x9c25a4a8781ee 0x2b9613c823095c7 0x1f22227c9e5089d 0x12c24f2c5e9082e) (w 0xd4a573c55d026a 0x2392298c5310a66 0x3c423345338cf2 0x1672574c4b3095e)) (q (w 0x16de1b485f30b6e 0x5f4575c44109e9 0x2bbe155861095db 0x183a578c3690b39) (w 0x184a579c611072e 0xb743214af58556 0x11543154af78cca 0x2bdc32f4af98c9a))) (q (q (w 0x2bee12082fa95ef 0x276e349847f13b5 0x2a57ec2570461 0xa941184aff81e2) (w 0x1492581c32d1603 0x322292c7390ee6 0x52455f477387aa 0x18241e58a9e957f)) (q (w 0x15b254fc5a90c06 0x2c16344873b8e76 0x2a583c99102ed 0xe8c1f84b098046) (w 0x16941c8859e9617 0xc7c194826c961b 0x2a16542856c8653 0xb42587c3710965))))) (q (q (q (q (w 0x2c4e18f8b1185be 0x2a58ac71703c5 0x3d42324b17825e 0x3cc17c4b198a12) (w 0x2c761ac84949637 0x180a3dbc0f70f6d 0xda457445d18ba2 0x43c56f4b1f869e)) (q (w 0x2c8616482f695bf 0x5e40bd80e70219 0x2c8e291856e81cf 0x14a6296852906a5) (w 0x2392296c145161d 0x2b442d946cf8d9e 0x167401682468b67 0x91417d4ad18b3e))) (q (q (w 0x17cc51c4b258286 0x2c9e25b866c9473 0x2aae25980851555 0x11ec46c4b2983fa) (w 0x17062e083529657 0x134626a84d106a5 0x2c3a578c5bb15e1 0xe3c5474b2d8292)) (q (w 0x136c1a94a8f8b3a 0x2b6c1a24b2f89ba 0x120c1eb88a895b7 0x2cc632b866c9153) (w 0x79a58ccb190a05 0x141a0adc0bd02b6 0x169c2c34b338346 0x2cde1738656966b)))) (q (q (q (w 0x195a59cc03d02f1 0x2bd259dc5c9045a 0x10443094b3d8be6 0x2d060158a0c967f) (w 0x2c725a1c4a30b39 0x19e42f687d3088e 0x2c7620886108fa7 0x18525a2c64b0cd9)) (q (w 0x8c25a3c5dd0546 0x45c0f14b498662 0xf741e985029697 0x2d3e2958a92969b) (w 0x142a5a8c10f0969 0x2d342684b53876e 0x15c25a6c4590aaa 0xf5c1a94b55920e))) (q (q (w 0x192c162862e96af 0x13445a68b4e96b3 0xd4c2ed8a92969b 0x18ac53f862c969f) (w 0x2d6e1648a7a94ff 0x19aa5aec25f0b91 0xdb42ce4b5f8c6a 0xeb458c4b618bee)) (q (w 0x1d141a383609633 0x16406d86c70e9a 0x125427984f5002e 0x235c2594017892e) (w 0x16d412540db86de 0x130456543478b86 0x1094106856e8e8b 0x235e31a86708e9b)))))))) (q (q (q (q (q (q (q (w 0x1422565c77f0c0d 0x111c00b4b638a52 0x18dc4a940178cf2 0x1ed63da856c96cb) (w 0x2c0a5b3c34b0e85 0x2432581c345053e 0xd3c29b4b698662 0x2db61118b0296d7)) (q (w 0x79a30ec61d05d9 0x1eb43204b6f824e 0x13c40f14b718e7a 0xf444f744f1892e) (w 0x2dce079850687a3 0x2dd6472876f09ed 0x2dde22a86490c55 0x274a5bcc3d30c19))) (q (q (w 0x10b44f949d38852 0x2dee153823093e7 0x10325bec45d0961 0x232e1b689211196) (w 0x2dfe207806903f1 0x1e6a5c0c1271481 0x2de413e479b87a6 0x1e6e3cd89f696f3)) (q (w 0x5a5c1c5b91475 0x15b43bb875f0ed2 0x2e163cf88cc802f 0x15c25c3c73d0f59) (w 0x15c25c4c6030efe 0x2fc0224b8b897e 0x2cce22f8b32971b 0x2a6a5c7c47b08cd)))) (q (q (q (w 0xdb42ad84b301e2 0x16741cd88d49723 0x1eae3b187aa9727 0x18225cac6350c41) (w 0x109429d877f8efe 0x2e661978230972f 0x7da5cdc447092d 0x4640f34b9d827a)) (q (w 0x2e86329866c973f 0xc625d1c2a116f5 0x25ec2d24ba58da2 0x2ea60dc8506974f) (w 0x19ac5d5c4850cad 0x1094565853a975b 0x148c1068b049597 0x2ec605481fa975f))) (q (q (w 0x1de44a3869916c9 0x97405f8adc9767 0x13d25dac17903f6 0xa457f4bb78316) (w 0x211e31788469773 0x116c25a83ff0a19 0x2eee1c7852687ff 0x1dd25dec1350fed)) (q (w 0x13345de4bbf899a 0x103a5dec8491286 0x2f06557836f0a02 0x211e31a8637108d) (w 0x2f0e0c681910d8d 0x25e254cc67d1531 0x145c48949798866 0x121423d862a978b))))) (q (q (q (q (w 0x197a5e4c353178f 0x11ec2314bcb8c6e 0x142407a8502979b 0x25fe08c897e979f) (w 0xfc2534c47b14d1 0x2e1c57b4bd192de 0x2e1e1978ad895ef 0x344130839f1499)) (q (w 0x2f4e10d8344873f 0x15b25eac32312bd 0x9fc03f4bd78eee 0x15340f2407f83b6) (w 0xd941a94bd9830a 0xafc33b864286cb 0x1c3e16c870f0f5a 0x101a5edc20d1019))) (q (q (w 0x14125eec36f014e 0x101420788a900c6 0x2cec3364bdf8766 0x2ee42594b3b8cde) (w 0xf3c21c4be1895e 0x4fc0d681fc97c7 0x2e3e5c784b297cb 0x2d5a5f3c0ef0015)) (q (w 0x2d5e286850908fa 0x18cc31582e3059d 0x103459584b297d3 0x7ec0de81f89657) (w 0x25ae09f896a837b 0x12c45f5c38f06e9 0x11643194bed896a 0x18ac171863297df)))) (q (q (q (w 0xb3c3194bf188b2 0x15ca5f9c45917e2 0x2ac5bf4573899a 0x169412d824696ff) (w 0x11ec2594bf58b3a 0x7da5fbc36f155e 0xdb42d24bf9827e 0x102c1c68b5697f7)) (q (w 0x6c40fc438d881e 0x2ffe1b68bf497fb 0x27444d8896b1359 0x30064d9853f131e) (w 0x6f2601c1450015 0x27444d8896b1802 0xbe20dec98f0a7e 0xbec125822d05a6))) (q (q (w 0x263c49589d092d7 0xc5c39586209363 0x215444a872b8572 0xbe434e86a51086) (w 0x1a4c173863505a6 0x1221ecc35307b2 0x92401782190436 0x8ac4e6402f845a)) (q (w 0xbc19a82190436 0xb4c171866a805f 0x138c17d82f9152a 0x23dc0de898f0432) (w 0x17dc2fa802f0a7e 0x140420388f707b2 0x67c5e0845909fa 0x2abc22089d10366)))))) (q (q (q (q (q (w 0x1c5fb836f0966 0x263c0f5853f1362 0x1882017c1bd02fa 0xc1c2b940498572) (w 0xd7e5b3835e8493 0xf6631a84b70cd1 0x12b422989ab080d 0xecc28482150a1a)) (q (w 0x51409f81bd0016 0x263c017853f03fa 0x23d4421457393a2 0x1a7629f898f005e) (w 0x225a47bc7a70c41 0x1fa412489ab8cde 0x263c10d843f072e 0x143c2fd81bd03fe))) (q (q (w 0x263c09a89231006 0x143425084ad080e 0x14fc01783b30a12 0xa32124c69d0ae6) (w 0x9244e845738e1a 0x263c09f81450016 0x1a7615c82ea8493 0xbc29f824903f9)) (q (w 0x259c4f54249931e 0x7f45f281451112 0x92429f898f005e 0x2cac527402f93a2) (w 0x168a124c36d13d6 0x17d444949b186da 0xbe29f802f0d56 0x273642182391111)))) (q (q (q (w 0x1ce35f86d900e5 0x2cda017c02f1365 0x9c5f546bf8d22 0xd4a36cc4b50962) (w 0xffc0054b2b9246 0x7bc0f6853f13a2 0x26cc05680ab037a 0x12c2017c98f005e)) (q (w 0xbc43941bd89c6 0x8640a8402f8a86 0x119423e850887ff 0x240a8498f9546) (w 0x2b240fe49b3800a 0xbdc0a18be693a3 0x11f42324aa385f6 0x2f062fa86aa9593))) (q (q (w 0x27862fa836713c1 0x92a5f2c22b0669 0xbe417b8143139e 0x3006098800a97d7) (w 0xdda602c25f15b9 0xe3c1bb4c078722 0x1bc03889bc9813 0x61c07d81c4937b)) (q (w 0x24404f87da830f 0x20a404687e09817 0x106c3044c0b9816 0x1adc20b8b888837) (w 0xd0419e88249713 0x303e04f899c981b 0x1adc20b8bd10ae1 0x3046093849697a3))))) (q (q (q (q (w 0x213441481831025 0x2e262f48b889827 0x215c41981831039 0x305e291856c982b) (w 0x209252bc6b714ad 0x6b44ac4337866e 0x306e22389129833 0x20e260ec3230461)) (q (w 0x210a60fc33f0676 0x157c4eb4c21867a 0xcde60f833693af 0xdca3dac7b50cc5) (w 0x85c56a4c1f961a 0x308e4b78570842f 0x219a612c47d08c5 0x208a613c419084a))) (q (q (w 0x2152614c5150a2e 0x6ac42a4c2b835e 0x1b62615cc2b0016 0x1a645e24c2d957e) (w 0x13343f94bc58d3e 0x13343ff4c2f9042 0x10644b84c31910a 0x25c635286a30d32)) (q (w 0x2fe2619c5171021 0x6ac5fc4c358332 0xb45c74bf98aba 0x29400549ed93da) (w 0x2e3c6164c378142 0x6cc00580ad004e 0x9c0fe4c2d835e 0x2f9c05881fc9873)))) (q (q (q (w 0x15740a28c389877 0xd4423381bc9873 0x148c44341bd869a 0x225261ecc29102e) (w 0x18dc3f64c3f8c6e 0x17cc2bd4c418fe2 0x3116168831e9887 0x2a123b0c7611735)) (q (w 0x2f52623c6a50d32 0x27040b94c49854a 0x2706098803902f2 0x290e1d383a51485) (w 0x5ca625c33f1061 0xb7c1184c4d84ba 0x18d45594c4f84ae 0x12c4539814a9567))) (q (q (w 0x19b41cd8a9498a3 0x2a543374c538cd6 0x314c32b8485069e 0x31562f58608952b) (w 0xd61c4800f0069 0xe2621d834d0879 0x15ba21dc3510871 0x17cc4f1443d882e)) (q (w 0x16d42f9860e93c7 0x2ede33e8bb698af 0x184430a85f30b95 0x316621882248b97) (w 0x2f3221ac43506a5 0x14544164c5b89a2 0x242e485829098bb 0x1ef262fc6770d4d))))))) (q (q (q (q (q (q (w 0x17dc35547bd8986 0x209c33b883698c3 0x101c354840898c7 0x10262fa8612880f) (w 0x2292632c1ff0689 0x1722633c6b10d6a 0x2dd2634c5f50bee 0x17325bac3390316)) (q (w 0x13044044c6b872e 0x13343fe4c6d897e 0x31c607b82d298df 0x21e2639c2e30c4e) (w 0x2262637cc6d18de 0x130442f4c758d12 0xe4453b4c778ff6 0x13044014c79895e))) (q (q (w 0x3bc1694c7b90e6 0x20aa63ec2fb05ee 0x258447a4c7f897e 0x320e2e187ca9903) (w 0x19ba5a5c2011695 0x28fa642c4af0722 0x19bc6374c8786b2 0x158c2794c89896e)) (q (w 0x143c2838c3c9917 0x16ce1ab85b2991b 0x5e401683930089 0xc941674c8f8966) (w 0x1eca648c0eb1322 0x324e46085e70da6 0x1b1a64ac29f1601 0x291a64bc73f0126)))) (q (q (q (w 0x138264cc09f082e 0x29a264dc34d06a2 0x122435f4a698942 0x24962aa89248d7f) (w 0x27aa47ac55d11e9 0x88c52f49eb8ab6 0xd61298034993b 0x2a6a129c5f31705)) (q (w 0x10cc5a34a9b8ab6 0x2a662a68a98968f 0x27ca3d1c5590f45 0x17a452b49f38ab6) (w 0x2e0e2ad8bdc94af 0x2fda30dc61b0e1d 0x1ab45b2470f8ab6 0x2f762a88c1096cb))) (q (q (w 0x85a2a4c5491735 0x156460c42178262 0x2fee2fb8bfa97ef 0x2b82608c2e11921) (w 0x19d43d04ae18a9a 0x2aa62a98aa88f43 0x36a2a6c54d11e1 0x80455b40db8ab6)) (q (w 0x23c62a88b6e8403 0x2e2255bc55f16fd 0x1adc21e4b6f8a8a 0x106e2f4841a887b) (w 0x28725bfc4d51909 0x156c4654a1d8d3e 0x152e2a587d29197 0x9223e9c5e917a1))))) (q (q (q (q (w 0x17dc5ff42498ab6 0x270611689c09713 0x16ca5e8c22b1905 0x1acc64945b386b2) (w 0x27fe00289fe97ff 0x2792516c6ad1459 0x1adc56549e58d6e 0x2ebe3588bae9597)) (q (w 0x25fa1c6c5570719 0x19f45ba497f8aa2 0x2af62a88abc96eb 0x1972562c6791589) (w 0x1574594465d8d66 0x2a7e2f38a9e9653 0x2d200bc541002d 0x54a059c0b3000a))) (q (q (w 0x27ca05ac14f000e 0x19d4570414f8bea 0x1d162a1874482a7 0x23c219dc33b0a99) (w 0x151421e454d867e 0x232e2fb88ca887b 0x9223e9c5450fa5 0x1c4e042498bee)) (q (w 0x27062ae8c8091e3 0x28b24f9c21b13fd 0x15144f249ff8ce6 0x28b62ab8bde93cb) (w 0xfca54fc6b3153d 0x150c1ac84190122 0xc9c190865895c3 0x3066101882297bf)))) (q (q (q (w 0x32063ea86590c59 0x6e2571c02315c5 0x1972642c005000e 0x111c5e2465d8b52) (w 0x110e2218308978b 0x8c2648c50f0a0d 0x10643f84c9385ce 0x10644094c9f90da)) (q (w 0xd642c34ca18fb2 0x329616f82f89947 0x92a653c0f305a5 0x2242654c2d3000e) (w 0xbea655c86d06b2 0x6645ce4cad8046 0xbe41718ca6995f 0x2c342e64ca783fa))) (q (q (w 0x1a6464345cd8b3e 0x22442d488a4961b 0x4f458d8b9c990f 0x32c60cd81f89637) (w 0x1f92659cb1b0015 0xd644324cb58a2e 0x32e62ac86aa996f 0x18b265dc5570819)) (q (w 0x50c0054cbd8b32 0x19ac17182f8997f 0x330e4c2800a9983 0x331644685a91141) (w 0x331e44485a9112d 0x20a60fcc1f0b49 0x20e036850507be 0x332643b863710f5)))))) (q (q (q (q (q (w 0x21521f0c3e10101 0xd044184ccb8672 0x333e09d82f8999b 0x334664082410af5) (w 0x2c82669c2c91642 0x8c266acb5b04ae 0x122459d4cd78582 0x33662ab850c9677)) (q (w 0x71407d80fd1379 0x116431540fb838e 0x336e22c8a72937b 0x33760c0817f0d8d) (w 0x1be02c806f038d 0x1d3635286990e99 0xbd2624cc490689 0xa9466b4cdf847e))) (q (q (w 0xa417c4ce1853e 0x27ba671c2c91642 0x339625884b5071e 0x1522673c38f09c5) (w 0x946564ce98986 0xe5c1ca866e995b 0x1eae3d5862099d7 0x33b616482c10cad)) (q (w 0x1a7c28c835d16c9 0x1f6a1aec4470d4a 0x173c4fb45198536 0x27de2208c908d4b) (w 0xbe417d824119ad 0x19cc3e08b649923 0x2acc3444cef8d5a 0x1dbc3df8ab389ea)))) (q (q (q (w 0x33c633a88e50da6 0x19ba679c5a90b09 0x33d62e18bad975a 0x244267bc5550d55) (w 0x33ee33a8cf98da6 0x2eb267ec55b0d55 0xae41764cff8b7a 0xcec33e88e69a03)) (q (w 0x156c4304d03811e 0xf3c30a4d058aaa 0x34262f788889a0f 0xcec685c183102d) (w 0x16d45684d0d83ca 0x343e2d38b5e95a3 0x4fc1318ca70499 0x1c27082250086))) (q (q (w 0x344e0c1881a9a23 0x343437a8729062e 0x3e415788551a2b 0x20c40dd8c0b08c2) (w 0x13640b68171199a 0x10cc0588d110432 0xbc5e783531302 0x274c46c86a919d6)) (q (w 0x194451d82530c2a 0x19bc348868f0c8e 0xc9c00380090cd6 0x170c1a281ff0666) (w 0x19aa07ccb69054e 0x2b8443941718c8e 0x1d44230c7e91112 0x219442a8d0d0df2))))) (q (q (q (q (w 0x94c4188ccd03fe 0xc9c60584d90bca 0x1a3c51d866f005e 0xd1419982250cd6) (w 0x23665b485c3054e 0x23644ef86a91281 0x33ac5f1866f09b2 0x19ac3478a3b0c2a)) (q (w 0xd14112817101f2 0xccc5b482a70b86 0x1a3c597867091b3 0x17d420484290c1e) (w 0xd14199822511b2 0x23665b485c3054e 0x17d4307868f0cd5 0x34465b482a70b86))) (q (q (w 0x1403681ef17d9 0x51461c84b49a2f 0x2d5c2338d170016 0x6fc0028bec9873) (w 0xcf441c4d1788ce 0x19ec3954d198672 0x346444a88551086 0x329c68b85030882)) (q (w 0x30e40be81eb03da 0x9ac21c84e107b6 0x1aa46758be30cde 0x194451d82530c2a) (w 0x19ac31a86910d1e 0xc9c46c82191a22 0xa9c1a283330662 0x2da42e1817101f2)))) (q (q (q (w 0x33ac219835281f3 0xa9c34786510c2a 0x3e43358b690b86 0x342a07ccb690b86) (w 0xae442a4253832a 0x1946048886887b7 0x1ff2395c67b10a9 0x1b3a46cc127022e)) (q (w 0x145c40d4be38d6a 0x82c3eb4c3990fe 0x233a653c81b041a 0x133444b4d0b8d6a) (w 0x1a7268bc8031a23 0x654406469d8672 0x6144084d198316 0x209c08c884e9a37))) (q (q (w 0x46441e4d1d8ff2 0x15aa3fbc8d90fee 0x1bfa46cc4cd0d6a 0x8e444745738ae6) (w 0x17cc2cf4d1f9092 0x348e21884089a43 0x11645128ce50a0d 0xe6c4924ce58aaa)) (q (w 0xecc63c43918722 0x18bc2c680ef0016 0x12243e88cdb124a 0x27a41c8835307a2) (w 0x15542838a2519ca 0x27c462439188b2 0x1abc62f43d1887a 0x49c1774c5f8672))))))))) (q (q (q (q (q (q (q (q (w 0x298619c8a6098f3 0x2652692c02303ed 0x122693c5f1013e 0x1c443d74049888e) (w 0xaf616c82bd0c82 0x15b4320c635164d 0xd6444447118d12 0x27364e68290964f)) (q (w 0x18ba694c5f110c9 0x17b41f94d2b8592 0x1b943bd4d2d86b2 0x65404681e49a5f) (w 0x34ce28d873c9a63 0x1cfa2e8c41d0ba1 0x34ca69ac51f0a36 0x28541a94d338a3e))) (q (q (w 0xc1418086c8942b 0x25660cc89588603 0x161269bc45706a5 0x335c17b4d398472) (w 0xf2e1e585d89a77 0x34d22ecc5150add 0x148c40a4d3d8d8e 0x350604f81e49a7f)) (q (w 0x2ee2501c19b1405 0xecc2054d438766 0x64435c4d458146 0x35262da866a9a8f) (w 0x20526a5c10f1339 0x2e9437f4d4d8306 0x353e2ab86aa974b 0x3546095819903e9)))) (q (q (q (w 0x354e31987d508c5 0x205429184190d9d 0x251c4b98ab29aab 0x355e17383349567) (w 0x176635784250bb1 0xbc21285230d9d 0x49435c4d598d5e 0x441c18734824b)) (q (w 0xf24026847901aa 0x78c2b6856f0d12 0x1efc0e381c503ca 0x1c9c37786fb120e) (w 0x60c29183170e5a 0x1ac42a386770672 0x65428a8b14809b 0x35635885470672))) (q (q (w 0x5d40b9801f1389 0x25cc57543c985ca 0x1bbe28b8bb688f3 0x2772322c46f0c89) (w 0x1842396c3390cf6 0x8641a249c594d6 0x29ae2de817093bb 0xce433e85170d9d)) (q (w 0x356e0ca831695d7 0xbaa6aec2ab1a45 0xbc2175c305046a 0x351a0f0c29303c2) (w 0x47c0924305831a 0x8dc11a82b6823f 0x15aa092c26704d2 0x145434442b78992))))) (q (q (q (q (w 0x187c32286229a8f 0x1b2438187af0aee 0x18e430f46458d82 0x8a63c382290aee) (w 0x20aa30fc0f7059d 0x24442f46398fee 0x357e19682ce8f5f 0x19dc28a81951565)) (q (w 0xa1614283149ac3 0xce40ca892d1ac1 0x1d9c26743158cee 0x17742e044cf8696) (w 0x10d22e0c6110c26 0x2a5221ac5c10866 0x2332171cc5305c6 0xe6c5ae45c18a1e))) (q (q (w 0x217a2eec95d02e2 0x27c19d47678be2 0x358e08782fa96bb 0xbd26b2c1e70466) (w 0xf2616f822d0792 0xce428a8a1f1a61 0x9cc0394d678d62 0x44408a83cd00a2)) (q (w 0x292c0e383190d16 0x238437886d1128e 0x19dc19c87830ef2 0x18dc41140518306) (w 0x19d443f4073903e 0x9ce3398882838f 0x153215fc7bb057d 0x155c43547bb811e)))) (q (q (q (w 0x111c3104d69910a 0x35b646285709ad7 0x15bc44e84111585 0x221428a86750bb2) (w 0x35be3e38783097e 0x15bc25f841910d5 0x16e46914d718ada 0x35ce2ab883a9a47)) (q (w 0x29c30883e10195 0x27c6b443e18862 0xa4a6b4c54d0f86 0x9946bac1e711d2) (w 0xbe418f8233021e 0x19d45594d7785ee 0x20fc20c8d729af3 0x251c3884d738fba))) (q (q (w 0x1c4637987770dea 0x1f92070c0e1057d 0xafe0468c0b0aae 0x21926bdc5c30c25) (w 0x1fa443f808f0aae 0x2f5e25b8bd69afb 0x1cc26bfc355080d 0x287252ac12714aa)) (q (w 0x109444f44e989d2 0x360e33a86889b03 0x19d41394d858a2a 0x361e339889484e7) (w 0x2a122c4c3590b11 0x2d643368441096e 0x156440b4d898c96 0x362e6148523101a)))))) (q (q (q (q (q (w 0x315e140827918ad 0x15326c6cc3d0d9d 0x105451f4d8f943e 0x2e521abc357097a) (w 0x12dc3b6866d0f52 0x614223891309ea 0x125c3208620972b 0x23943e787630f52)) (q (w 0x303e2f88c0e8c83 0x23415f81850fb1 0x1c44421854d03c6 0x364e09388429b23) (w 0x18d43444d919b22 0x54a6cbc66d1b2b 0x364444c4d9992e6 0x2f5c3374d91987a))) (q (q (w 0x148c2a685b50de6 0x204c41d886310ce 0x2f5e2f885ef0bd6 0x49c4078d731645) (w 0x2f5c369899d0eee 0x21b40938c0e9647 0x155c15f8b231096 0x87c0ff8d9109ca)) (q (w 0x167a5ebc2190446 0x22444ba8d490c4a 0x8cc4518239113e 0x1b2c27a82f1088e) (w 0x1f0c37a86f712e6 0xabc61e8887030a 0x168a6c8c1271046 0x8cc1aa8cab12ea)))) (q (q (q (w 0x1d4417883f31a5a 0x153437b86f90d96 0x155c4368c9f011e 0x212c3f881271b22) (w 0x2f5c34b86b10d6e 0xabc111821f03fe 0x363a6c8c2191062 0x363e44282bf097e)) (q (w 0x366e25f8a1f0f85 0x22826cec89d103a 0x8c40a982c5088e 0x1ddc2b684bf1042) (w 0x367e37a86f312e6 0x15346d0c08d0fb1 0xa9c6cf4da38f86 0x15b44708d6f0542))) (q (q (w 0x1fbc45286f30eee 0x15b42f584bf1b3a 0x1bcc37d877711ca 0x30f46338d8f1b46) (w 0x15b44618bd89adf 0x250c4078a19107e 0x319c2478d6f1b3b 0x23842a64d6f987a)) (q (w 0x15b46bec7831afa 0x7fc6b74d9f897e 0x364410c8223043e 0x1ddc2918d709adf) (w 0x1bcc409886d0fc2 0x3696093854d181e 0x20ec29185f117c5 0x203c424884b1ae6))))) (q (q (q (q (w 0x1fba6d2cc0b1b4a 0x369e6b8856d097e 0x2e2a6bec1ff1af9 0x2e2a6d4c8211942) (w 0x36a429188a5193e 0x35f44214b8b9b4e 0x35f627285571716 0x88c10f81ff1ade)) (q (w 0x8644188d9118ce 0x36463e1881a9adf 0x2332613cc270fd1 0xa9c6414da7896e) (w 0x228c5ac82311907 0x61427a8441088e 0x208c1918c3d110e 0x265414a87ca9b57))) (q (q (w 0x25d41aa85a30466 0x327c57083f31122 0x1d446d5855710da 0x153437a86f912e6) (w 0x227c3f88323011a 0x1ac435b884b024e 0x87c0ff8bd70d2e 0x2f5e10c88310446)) (q (w 0x15b46d5c4bf112d 0x363c6d186f30eee 0x319c2478c3d1b3a 0x13942ab8da49b5b) (w 0x11426d2cc671b5a 0x1d745b286890c7a 0x125c044817f19ba 0x1d7c4a3854d0e62)))) (q (q (q (w 0x1e0c3bb877911c2 0x205c3f284bf0ada 0x22826d6c127110a 0x6140a984471566) (w 0x1ddc2b684bf1042 0x36be37a86f312e6 0x36460ff8dad1b22 0x251c22088470d11)) (q (w 0x15b40c287791226 0x250c4078849107e 0x319c0ff848f1b22 0x366c4434847987a) (w 0x364645288231096 0x319c0ff8c3d108e 0x20c463381ff1afa 0x88c10f8d6f17ae))) (q (q (w 0x71c44c48478432 0x35be291881a97af 0x227c6bdc2a71af5 0x362420884250462) (w 0x19e40c288a3162a 0x212c3f88887024e 0x1a5461e81c71046 0x87c11188470646)) (q (w 0x170c6494d8983fe 0x309c25b866f0cda 0x1bcc3bb856f0ada 0xc8c15f88430a9a) (w 0xa743644d9b8d2a 0x295c30482d504e2 0x2a242d389750462 0x15c444884b70cde))))))) (q (q (q (q (q (q (w 0x1b343a887771a5a 0x153439f86f90de6 0x1484093808f06ae 0x1fc44368c9f0a3a) (w 0x366c6b788231096 0xc8c6c484e50aae 0x864111821f03fe 0x20c4423869b0d2a)) (q (w 0x367c41f42718432 0x30f46c88675110a 0x21b214ec69503fe 0xd5e42587f10f76) (w 0x1a540ff8d7d0539 0x87c42382711062 0x86460682190446 0xc8c2e18cd684e3))) (q (q (w 0x226a3ddc66f053b 0x1fb2423c81d172a 0x211a6bec7d9172a 0x15b42ec84b70f76) (w 0x211e16482af0d62 0x251c6c4c6b11b2d 0x335a423c8470ef2 0x19ac12d8d978646)) (q (w 0x211c0b68bab05f6 0xb24160887f1afa 0x88c10f81ff055e 0x96c64948478d62) (w 0xc8c0b6866f0cda 0x18826bec2f905ee 0x227c3d4829d16be 0x2e5427a86b70eda)))) (q (q (q (w 0x208c4438447030a 0xabc16488471146 0x87c0ff8c3d1afa 0x12dc3dd429d84e2) (w 0x1db62b7856d184e 0x5b43ddc25b05f5 0x1a2431a866d0cd6 0x1de44a3832319ae)) (q (w 0x155c11181ff0eda 0x1db610f8d6f0d62 0x26743a9849307e5 0x2262249c8e5119e) (w 0x9c414e8d7d0eda 0x221c33c88a2853b 0x3244446427384e6 0x79c6968323021e))) (q (q (w 0x1e0c3bb88e10e9e 0x23c291856f0edb 0x21a440f87ed0832 0x9cc2ab86950ce6) (w 0x87c0ff88990592 0x35f414e82710446 0x21c090429d84e2 0x23840f281e30022)) (q (w 0x61422381530ee2 0x208445088850e7e 0x107c21184bf0972 0x28ea043c56f0ada) (w 0x324412d88af0e5e 0x43c17d832319ae 0x1b4c4a3808d03ce 0x1e0c3bb877911c2))))) (q (q (q (q (w 0x306a043c2c9010e 0x1f943f684bf030a 0x21c090c7ef0fb2 0x21e1648c67187a) (w 0x17c4397c5ef10c5 0x43c1918c910ee3 0x1f82423c08d03ce 0x238436988470be2)) (q (w 0x155c5c587830eee 0x1db2043cc67010e 0x1fb45c58419011e 0x9cc339855710d2) (w 0x22641648c67010e 0x6146d781e2810f 0x1db625f8821110a 0x482423ccd30461))) (q (q (w 0x79c1908847011a 0x1db42b6878311c2 0x71c17c810f0646 0x4860438c67187a) (w 0x1e0c4708c0b03cd 0x71e17c810f1716 0x12fc3b6c1851441 0x48441188a5110e)) (q (w 0x43c0e38557187a 0xa74633808705f2 0x864111821f03fe 0x48610c883104e2) (w 0x15b421284bf1139 0x2ecc3a641c78ade 0x333409042718a46 0x155c44241218432)))) (q (q (q (w 0xa762b68d71097e 0x21f2510c48919d9 0x10644304b5f95c2 0x2e562b685710a2a) (w 0x1b3c466841918ed 0x120c1cd84e09837 0x22ba676c66d0cd6 0x1d826b8c5c30b7a)) (q (w 0x145467d4d7d8a2a 0x21943e9889299f7 0x1fdc08e87f48fa7 0x17bc00b4d9f891e) (w 0x218443485150eea 0x36be04f81e69b5b 0x36b44364db18232 0x36ce13988cd0be2))) (q (q (w 0x14926dac4250d9d 0x191c53f452588da 0x29fc2de857a9b6f 0x155c2ad864702e2) (w 0x145c50f4db989b6 0x124427a4dbb8f86 0x19e444a44918ede 0x17bc11c893c9b7b)) (q (w 0x24c08f8954927b 0x13dc5ec846b077e 0x25cc1c188e109ea 0x298c36786ff119a) (w 0x36fe0c285171582 0x11ac1df8099192d 0x13d427b8bd9089a 0x23344b9838311c2)))))) (q (q (q (q (q (w 0x145c53186cf0dfe 0x206c226c679030a 0x12445604c97912a 0x1db2248c8cd11ca) (w 0x13ac24b476d8a2e 0x23944668ac10ec6 0x17c42f5886689d7 0x20d46b488209b83)) (q (w 0x292437c4d699092 0x15ec69b862a9493 0x35da69bc5c50b72 0x18644464d77813e) (w 0x197c24c849706b2 0x36fc4094619897e 0x370e68288291076 0x1dfe20b877f0879))) (q (q (w 0x371644f85151101 0x371e3f885150fc9 0x20da37ec6fd0f05 0x6144404c5d98ba) (w 0x19d46df4dc9903a 0x21a433c8dc29b97 0x113444d4dc39a0a 0x373640e88331102)) (q (w 0x373e290851d0e7d 0x37460ca867d0921 0x374e0ca867d1581 0x286404681270fbe) (w 0x21746e588109bab 0x36fa6e5c83910a2 0x20e442888111302 0x8e44858d2c9baf)))) (q (q (q (w 0x37662af88309217 0x37426edc74f15c1 0x77404682bf1b8e 0xabc4768a4a9bbb) (w 0xabc53048ed8e22 0x12dc2d38b969bbf 0x221a6f0c95d02e2 0x90463e4de38cee)) (q (w 0x379e12b860e9bcb 0x20fa6f4c5b50cdd 0x36726f5c86f024e 0x31526f6c80f0a2e) (w 0x12dc2b1866f0b4e 0x13a627784e89bdf 0x1ddc470875f09e1 0x13a42b644ef8f06))) (q (q (w 0xefc27b44e989de 0x144c53186cf12e6 0x13c628b881e89df 0x29ea6f8cdbd10fd) (w 0x12fc3ba4df399ae 0x5cc24389909beb 0x9041314df782f2 0x370443182a90b72)) (q (w 0x7c6fb4df98bde 0x4de09b8aad05f6 0x19cc30884110925 0x37de354881f103a) (w 0x7026fdc4b702f1 0x215a6fec005000e 0x19ba6ffc89f0cee 0x96c63e4e018b86))))) (q (q (q (q (w 0x3742701c66f12ba 0x19f46f14e058a2e 0x1ce43ab84269bc7 0x15b4236837b0a26) (w 0x24c43bb84970932 0x290445e86f70de6 0x216a213c195097e 0x1ce642e88511bea)) (q (w 0x1d5e36784ed07e1 0x25e26fac2c3199d 0xaa469149798d52 0x381e03a80c89a47) (w 0x1bec5308acf03d1 0xae45304acf91ca 0x155c2af882c9c13 0x20a42ac88609c17))) (q (q (w 0x12f42b54e0d9c16 0x294422483e90886 0x13c2528c51509ea 0x2b8444744f1888e) (w 0xade20a82b69c1f 0x2202651c2391945 0x2f2a708c89f0cea 0x2f2e434886b097e)) (q (w 0x1822709c10902f5 0x27943ce84b713f6 0x19aa4fdc4170da6 0x111c3114e158b7a) (w 0x145443f46238572 0x222270cc8991c2f 0x139c24a4e1b9946 0x144428985b307de)))) (q (q (q (w 0x105c4fd86091bde 0x23943b187530cb6 0x210a273c6d30f3a 0x187c31645b39c36) (w 0x192c6a4461f8c56 0x136c2c78a7e9c37 0x12270ec66d0cd6 0xf6633e854b07b2)) (q (w 0x48c1848c8b07dd 0x126c25e84b90252 0x1d8c3a984470a96 0x1b12091c8e50ede) (w 0x110c3c383f5012e 0x112409485790b56 0x125424c85891946 0x1a9c3a987630f1e))) (q (q (w 0x1f32184c54b11ca 0x1d1c33683c30c6a 0x12dc25e84b900b2 0x111c2a48a3109ea) (w 0x1454472876f0ec6 0x16c407282ea87df 0x2bdc3ad879308a2 0x19aa175c6c30696)) (q (w 0x189433544438c96 0x238c27388128893 0x19bc53e84e50a2e 0x93c152825f184e) (w 0xcc419682950462 0x158410c8333068a 0x1ddc07c84e5091e 0x1fb2273cd290da6)))))))) (q (q (q (q (q (q (q (w 0x1d5c14d8c330e5a 0x309c62a843d1086 0x88c6e18dcd1816 0x13941a281ff043e) (w 0x1ca4369879d0eee 0x34a4353875114c6 0x97c5a445498aba 0x3e426c8ba10a92)) (q (w 0x139c43988ff0b4e 0x2082273cdbd064e 0x1bbc47188190cba 0x139469488550ad6) (w 0x15ac2788c270eee 0xa946138897097e 0xcc41968231054e 0x8641998345064e))) (q (q (w 0x1ddc272856110e6 0x36f453189730da6 0x2732273c4e71a52 0x13c614a82a51816) (w 0x1cb441245499a52 0x370c42a8d1916ba 0x34a41a281ff043e 0x15245b4454b8aba)) (q (w 0x298c39488950a96 0x36f437f88e10e1a 0x139c193855d1a52 0x15262ac887e89cf) (w 0xd122c4c2031021 0x34a437f870d09e2 0x20a4696882e89e3 0x7942498c128b57)))) (q (q (q (w 0x88c6058c270b56 0x1bfc47081ff043e 0x2da2249c6a70ea2 0x152424984f189e2) (w 0x34a407c84e710e6 0x1d5e2aa887e8cbb 0x197627383270cba 0xc9c3c7c72b1129)) (q (w 0x1f6a32ec65d14fb 0x35cc2a688290832 0x238444b84bf119e 0x2e866058d290dfe) (w 0x15544288d0d1059 0x88c6058ba110e6 0x152427881ff043e 0xc9c69486ff11c2))) (q (q (w 0x139e273865d14fa 0x225c35b80f91125 0x225a273c4e70d6a 0x169c1ec44f18d6a) (w 0x34a442a88650b66 0x1ea43c6855d10e6 0x21921eccd290f9e 0x24f441885b3813e)) (q (w 0xf642b0854b052a 0x2384531872909ca 0xf66694878f0dfe 0x1554178812710e5) (w 0x2154418887f0572 0xf642a4c5490a97 0x1e3c3e786cb0472 0xf6644a88431a52))))) (q (q (q (q (w 0x226431b8cfb0a91 0x1e3c3e786cb112e 0x22544218d290472 0x48a1ecc88907b2) (w 0x80c64b412386b2 0x48c439855d1062 0x80c60741239036 0x15644398831024e)) (q (w 0x206c091887f0aaa 0x2cda091cd2910ca 0x1526337866b09b6 0x48e44481231085) (w 0x48a32ec6731131 0x197427383d9064a 0x2262091c89509ce 0x139c09183d98d62))) (q (q (w 0x139e199881a8247 0x157443984470dde 0x654530465d90aa 0x215415c865d1062) (w 0x1e3c4218a6312e6 0x303c10184e68cbb 0x15644398831024e 0x219432e887f0aaa)) (q (w 0x19763c78d291086 0x29f6101818303c9 0x1e1c32081290d89 0x15dc1d38197112e) (w 0x188c51884f50c6e 0x1f3c3d484470092 0x12615c8a6312e6 0x157441881950e59)))) (q (q (q (w 0x226470c804910e6 0x139442a884310ca 0x15fc6948a630e52 0x12632e878f0246) (w 0xac0108dfb0931 0x169460f81ff06aa 0x152c0938233181e 0x15542ac88731062)) (q (w 0x1aa4421886510fe 0x34a43e789310d96 0x65e10f8ada8043 0x1e3c091857d0041) (w 0x31fc68540218092 0x1f6c41a85550832 0x82024c829105a 0x33fc44b43a7864e))) (q (q (w 0xc841918cef0462 0x152e44c85151132 0x80c2bbc3251035 0x21cc4188127181e) (w 0x152c43f85550ab2 0x210c43288990ce6 0x355443d454b9a52 0xe9c2a546238fc6)) (q (w 0x8644a81230042 0x224c091c0f9112d 0x1ad435883a79132 0x84320c6b70a97) (w 0x187c11685c88043 0x2574323817109ba 0x12fc184465d81f2 0x222444b887f06b2)))))) (q (q (q (q (q (w 0x2604694884310ca 0x19742ae855910e6 0x1fa2184c0210af6 0x1b1642a88311a62) (w 0x238448781ff0446 0x34a427289810dfe 0x206c04f8a7c966f 0x29f642a88651062)) (q (w 0x205c04f82031a19 0x2e864288861105a 0x342c6b9854d0091 0x15544398d69097e) (w 0x302c37f88e11742 0x222457087e88093 0x214c57087de983f 0x1d4460f886498ff))) (q (q (w 0x322e4398a7d0df2 0x88c02489810aaa 0x2cdc199890f03fe 0x1262bd865d1a52) (w 0x29f259bc2031b7d 0x1bfc4708ca38666 0x22f2696c3091a52 0x105c25f82030306)) (q (w 0x225c418881b024e 0x219442a88431126 0x26042aa88730666 0x197418480491a5a) (w 0x197427880210af6 0x243a024c0210af6 0x36ac2b543098432 0x28341a780e68cbb)))) (q (q (q (w 0x97c12b85a306e6 0xcb45b488f104ba 0x8642ae86a9068a 0x29f2696c0490666) (w 0x36f637f8d5591c2 0x1c5c5ec4dbf9a52 0x34b46514dc38a2e 0x328e69486ff11c2)) (q (w 0x225a696c2090fd1 0x12dc25f8dcd92ba 0x80c10487d89bf7 0x38865228a7c9c3f) (w 0x388e4188c271c3e 0x1564199890f1606 0xbaa712cdfb1302 0x49c5ee849906f6))) (q (q (w 0x36a46b983c50a3a 0x24c43bb85710ada 0x1bcc44b88b70d96 0x29f42fd80f90dee) (w 0x38940ff82231c46 0x15644398dfb1062 0x260419984e50aaa 0x19fc01086171946)) (q (w 0xe9a024c0490afe 0x12435b82eb8d6a 0x24448540498cfe 0x219444487e910e6) (w 0x1fa2485cd291086 0x20aa651c8930536 0x23843a781e50b56 0x20ca2d5c7830eee))))) (q (q (q (q (w 0xc9c02445198a32 0x192c16f862c8093 0x386c1184d739746 0xa9c1508d730af6) (w 0xb9c3164d73868a 0x1fa26fdc2df1b53 0x15ac6508e1b841a 0x30f45c58897097e)) (q (w 0x1b4c3bb82310656 0x15742ac88731302 0x12740ba4e259a52 0x230c53e4e278956) (w 0x387c715cb8b1c53 0x18bc71388731062 0xcac16f82e705ca 0xa9c1558e250462))) (q (q (w 0x35cc024834504f2 0x38a42b74d738042 0x1b4c3bb865c9c4b 0x15644398981187a) (w 0x26046df465d8aba 0x37ec2da857a9c4f 0x1aa41a183350f96 0x38be33b88549c5b)) (q (w 0xd5a716c21f1c59 0x34a46454b239646 0x15544c08d8c9917 0x3892645cd291916) (w 0x322a712c555187a 0x315c14086110822 0x843548e2d0542 0x88c10f81ff0092)))) (q (q (q (w 0x21ca62bcd730432 0x322e4c085551c56 0x36fa715cbd91741 0x86462b8c8b9916) (w 0x35cc0ff821f0446 0x315e02483d90092 0x15642ae82cf1aa5 0x240588d509aa7)) (q (w 0xa946a98d51800e 0xcac1a282790462 0x5cc0e781f49aa7 0x168c1b980270056) (w 0x16f412e825709ba 0x354c2bd82311512 0xd1413c86a90aba 0x8243ef4d538656))) (q (q (w 0xa94613890a9ae7 0xcac13c82950462 0x36fe64a83449217 0x1fa41048d93147d) (w 0x168c1aa8c271062 0x2a242de8257096e 0x21cc4858dbf15ba 0xcac62b83450d52)) (q (w 0x23fa485c0211aa6 0xcac485894b9296 0x7d2485c34504f2 0x29a407a8173017e) (w 0xf8a05fc55908c6 0x1d92060c0c50182 0x43c062c4971aaa 0x13fc27c80c102e6))))))) (q (q (q (q (q (q (w 0x110459780bf0ac2 0x18bc43984b709b6 0xb9456e89490cda 0xcd4116864b05be) (w 0x9e42ef80211216 0x2fe0248c57068a 0x30635b86b1113d 0x7d62318bcd1c25)) (q (w 0x1964246848502f5 0xb3c0fa862f09f3 0x2e1c152825d1aa2 0x7d62ac832b13ba) (w 0x137a485c5a30af5 0x5cc0ba803f08f6 0x18bc2208497021e 0xcd416f82e705ca))) (q (q (w 0x309c25f8345053e 0x24c40fa865d112e 0x34a42ac89810f9e 0x30405f88730042) (w 0x5ca0fac04918ae 0x2a26fc17b1682 0xf8c036835306d6 0x75c608862f09fe)) (q (w 0x42408281cf03b2 0x187c2bd85a309be 0x2cc27c832b0d52 0x97412f82570712) (w 0x9ac2ef8b99054a 0xd141958561065e 0xdae60c8836820b 0x137e44b84bf1c45)))) (q (q (q (w 0x210c25f81270189 0x18bc22088971062 0xa7c19a82df05ce 0x7d408284df068a) (w 0x30405f802110e6 0x273205fc04918ae 0x21941f983550b46 0x1bfc353870d0ea2)) (q (w 0x15544c08d290d52 0x302c12b825f052a 0xa94613855d054a 0x3161a280c1170e) (w 0x169c2c085a31111 0xfcc1aa889318aa 0x1d4414888650466 0x1bfc353879d0e1a))) (q (q (w 0x41669486a90da6 0x15742aa80c51c4d 0x12462b80c1017e 0xa6c34187f0817f) (w 0x1ddc62a86030ade 0x29f437c86f30d9a 0x309c0608d291126 0x23845918518818b)) (q (w 0x169c06286ff020a 0x34a471184b70cde 0x13946058c270182 0x20da062c8730ac2) (w 0x312082c85d0676 0x322c61380c11c4a 0x7fc10f82230432 0x12462b80c1017e))))) (q (q (q (q (w 0x31621c827c817f 0xc840facb7b0689 0x2f4460e427d8646 0x1a9434544df8d52) (w 0x1b3c3df8411193e 0x30f45eb86a90da6 0x16e42e288730aaa 0x319c35487cb0462)) (q (w 0x87c0ff84df0646 0x2e8c35481210446 0x124694827d0642 0x242c31544df817e) (w 0x12341a7848106e6 0x15ac25b817b01ce 0x97412f8257184e 0x30f411888f1054a))) (q (q (w 0x157419086a9064a 0x304369877713ba 0x39e2ac8bd71a52 0x39a1b9cdab10e5) (w 0x35bc1ab40e78646 0x139443988cf1b36 0x15c43c188e10ac2 0x19bc25b83251c3e)) (q (w 0x8c4152825f184e 0x34a41a283210182 0x252c07388310646 0xd5e1a283210646) (w 0x1e0c470854d1085 0x20c470f88731716 0xc9411882a51816 0xd1407383210182)))) (q (q (q (w 0x12405f84df06ae 0x387c2b743578042 0x1b4c1528777184e 0x30f441880c10462) (w 0xd5c2aa8bd7064a 0x34a41a280e70642 0x8402480bf09be 0x3632010c0bf0646)) (q (w 0x39e439855517ae 0x87c1118121184e 0x137c060802103fe 0x34a43548049017e) (w 0x12609982fa8043 0x206c25f81830e95 0x225c41887e910e6 0x267c05fc85510ca))) (q (q (w 0x31f409d813302e2 0x297c12f825705f6 0xd14196890f16d2 0x1d5c05f43578666) (w 0x206c35a84191b86 0x219444b88310fd2 0x4ec5838cce89bf 0x16e40b5826289f3)) (q (w 0x137a0b5c24115f6 0x302c0ff833301f2 0x841ab82230432 0x1ddc6f7843c89ff) (w 0x1be4379874b0d9a 0x137c35b829b0306 0x20c43f4881b14fa 0x302c42a88651126)))))) (q (q (q (q (q (w 0x7fc111821909fe 0xd5e010833306ae 0x1c4227fc2231505 0x29f426f86770a46) (w 0x302c42a88991036 0x25f42c78dfa89bf 0x197635487cb0462 0x87c0ff835709bd)) (q (w 0x152c27f83450432 0x2f6c3ed46838bf6 0x265441846a59c3e 0x43c0998c0b0d4a) (w 0xd0c4be83c90466 0x8c419582951a52 0x1a0c15382a109fe 0x80c69346838042))) (q (q (w 0x1d2e43288311036 0x1d5e426809f104d 0x329408781330e95 0x65c19a897d0466) (w 0x88c1a28279052a 0x26723a5c3570042 0x20c433b890b8412 0x302c3f488551132)) (q (w 0x95c17d810f0266 0x34a410f834515ba 0x95c17d494b8182 0x864099834515ba) (w 0x2c1c35284de960f 0x1a0c060874b1296 0x2dea1abc02106ae 0x9f226fc3450646)))) (q (q (q (w 0x4ec43946838432 0xc84118825b05f6 0xd1419181210f96 0xa9c4af474b8d52) (w 0x84193874b0542 0x2d54385474b86ae 0x257e19383569297 0x2c1c1a28ce105f1)) (q (w 0x3122583c2190266 0x148c1e84b238446 0x21ec40a885f1683 0x2d56087813b10ea) (w 0x2f6e433829b0fc1 0x1aa41a2812101cd 0x1a9461380c11a52 0x2d52073c3251646))) (q (q (w 0xbec17b8549010e 0xab412f82571642 0x1a9435483231062 0x2c1c07383251646) (w 0x841ab874b12be 0x4ec5aa882a8043 0xbec13c8c4e81cf 0x864099834505f2)) (q (w 0x1a0c66642ad9306 0x2c1c6664357855a 0x8461082ad06ae 0xab633d8e088043) (w 0x2294442818b14a1 0x15ac25b84bf0cda 0xd5e6f1876f120e 0xfa420b8b751101))))) (q (q (q (q (w 0x276060809d06ae 0x292a1abcde31229 0x1b4418a45498406 0x1a0e33b86ff14c6) (w 0x204220dc29b0835 0x2456686874b9c56 0x257e413867d1059 0x294633d86771145)) (q (w 0x294442e867310b1 0x2c8e3548c82960f 0x2d562dc8b3f1b85 0x21f2627c6750fc9) (w 0x2443f14c578cea 0x313e62787f09917 0x5cc0bc84871821 0x79c0be810f063e))) (q (q (w 0x148c21e448783ca 0xa3c25b894a9823 0x121c087826502f2 0x121e1a2829503ce) (w 0x13e24a5cd4d109d 0x88c1a24ce1869e 0x12dc1ec88cc9a4f 0xb9c0ff89810cda)) (q (w 0x36946ec4d4d866a 0x34246a64d518abe 0xcd41738d511a92 0x26042ad88731842) (w 0x155c10f8c3d03fe 0x1b1443f4d4d8042 0x25b43c188e11aa7 0x184420888990d62)))) (q (q (q (w 0x87c61e8d4d0502 0x157c354834503fe 0x155c2ad88731842 0x25b65b48d270042) (w 0x35243368d091b4d 0xcd435882e71aa2 0x2e1c61e86a51132 0x30845b4898110e6)) (q (w 0x842ad85570abe 0x25b64b682ab04f2 0x20744198b371101 0x80c40d4d4d908a) (w 0x21fa6b7cdd91aa3 0x35bc6ec8dcb1ba2 0x2da40608b87187a 0x1e7c2ab855b10e6))) (q (q (w 0x25b60108c2112da 0x37746e88deb1339 0x1a942ab855b1b96 0x36d43ed4d6f8abe) (w 0x366e35b88929b1b 0x363a6d2c2031b75 0x155c41f87e50412 0x10942b54d8f8abe)) (q (w 0x317441a87db097e 0x8246984da79066 0x1f7c10487389b6b 0x205c6f585488e73) (w 0x369440d4dbb90a2 0x369625f887f1086 0x363a4b6cbd512d9 0x30f46ec8d910cea)))))))))) (q (q (q (q (w 0x363e2af86a50aae 0x370a572cae50689 0x21d46c8c425011a 0x1f8c40a882b10de) (w 0x1aa40ff82230242 0x19d459b4dbf8182 0x36326e1c86f166f 0x1a94705880d0a2e)) (q (w 0x375419d4dcb8abe 0x375c47286fb1b76 0x155c2ad8d4d1b96 0x327419986a51842) (w 0x37826eac0f90abe 0x1f944418ddd8536 0x375c33e867b1102 0x30842ab8dd512be))) (q (q (w 0x157c64e83330d4a 0x24b44804dd581f2 0x1bbc22084471136 0x2e0437a872912e6) (w 0x20cc4408dc9103a 0x1a5435b8857108a 0x30842ab80f91baa 0x25b464e83330d4a)) (q (w 0x842ad88730abe 0x382c28b880c925b 0x368c6f64dd58abe 0x12fc4668dd51b76) (w 0x155c47286fb1ad2 0x156c439855f0d4a 0x30842ab898109e2 0x844b68333193a)))) (q (q (q (w 0x368c3f2492d925a 0x372c21286fb0fba 0x1a942ab88cf11ca 0x12fc6b44da38abe) (w 0x35344728da30df6 0x35362af86a50aae 0x20c2496c3271259 0x19fc2ab83a71b4a)) (q (w 0x17ac34b855f0666 0x156c4398021125a 0x1ac459b492d8042 0x205443d883d10de) (w 0x87c19a81211062 0x8b435482a7068a 0x33ec482483d8456 0x2202482c55f1c16))) (q (q (w 0x2cde060889f19f6 0x233a6b4ccfb0fe1 0xd5c1048da3884a 0x36946b487e49b4b) (w 0x18d425b8905166e 0xd1412f866b0cde 0x32742ab821f064a 0x19d46c649058182)) (w 0x157c7058833106e 0xd8d8182 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(11,2596433186307452462687031917133856),(16,122609372176478),(23,95),(24,693282995252667918627511648273),(26,1188999232510689289),(36,100616455315609),(38,4611951758295341195293),(40,480499972275831630055566572161109843976208),(55,85837127731335800146763787),(57,9298248970029465772060),(63,544755278406032920444406988938),(65,302207133701984164160302314837997052346507),(67,188591443184453288684398545583016876340736622814560287),(69,100949106390483070995275783),(78,39189322876985320729399289712006713014217630523407),(89,113260302041231),(90,963870386419859607),(95,5030567482308971018499910290899006),(96,16913399937),(98,623994626362158567419620688016),(106,37782289530698984778358806),(109,8781623074816718921863),(112,34456525915544701768908806),(115,2810220600318435580413683491466361384051654688),(124,16980582641),(125,5760432120494741828757294485217286),(130,708177871660773671217211375630),(143,1751930493697449994),(144,623993719114188847510786392151),(145,16980516984),(146,265742618007527463),(150,102816619372691),(155,824246703209259143),(167,1085485721589465289),(169,12765709898993713274909),(173,3189376806225323373304488776745499767196491790),(181,72846303851798961763655833),(184,139104933011688),(195,85837127803393394184757267),(203,10537345169),(208,707150362641645626),(221,981886983952629915),(222,5030636811788055126606656084033682),(227,7140022271285145504595350892314641),(236,14832279698),(240,51513710396731341901845294067480780827),(250,132503232151712),(256,86441553801714655652192281),(267,999886538719502471),(276,8195009592381048160960178007932968),(292,1040449725315334286),(297,981870484633411611),(312,37783396492999083203731473),(313,138554707230843),(318,16174768288),(322,94905178345236022803447857),(334,58491062404277950637942186816229867537),(342,38689869474252726804602906),(347,106390195037557475152355401),(350,36272091640008663909163026),(351,8227959504786461810703),(369,76171514204273412018692263),(373,8658059376),(384,1842038771873669164),(386,1751932692720738310),(388,139104395452569),(394,8458542304514384256671869020102687),(404,1139513522008572042),(411,102266796490815),(413,10551947470165694996494),(419,1121528814004134022),(421,216059672625224),(427,138553096355963),(430,309521584070549423609587408922),(431,25995004526041467670028294),(434,1040448076048335047),(437,1134993977985957921),(441,16644751449),(452,131955422773392),(454,8781636581217151434894),(456,1094502817254269082),(463,70427603630808318149271692),(467,8322482288),(484,6752323570481449058448),(485,4575283473772280610860),(488,279802862029813613932935634966),(492,2064513),(493,102262299353139),(496,40047821099066635115381167250486657159),(503,2776617022560588274484904154732059740936323094),(511,64684246689392452439261318),(515,936862535504150670),(516,1085495067505451184),(525,13577380161131920351249),(531,11693362446193855103775145041263012472922512211984),(538,75264524673627465488638097),(541,959381633421082768),(542,1585329197416046624),(545,136905507012789),(548,1121529913449144499),(550,2596433188725377888878287762219037),(551,34457559077345613054541842),(560,12323460986809684443215),(572,126038301770315034654367770),(579,214027691087610700251618733525671731159734416654458894),(584,174244844821754030198030530593754022404122),(585,21925089426084952954331023772679924558785845846078),(615,36271058496239748084465688),(616,136903762043084),(623,132503701979296),(627,2072604),(628,21270142901700136816989587198624129046),(629,174244844821754029895688395225654471417878),(631,2596450519885927884210384700440602),(632,2031745),(636,65289927314005407328051336),(639,16174489745),(652,1080950781651591198),(658,37480131907820815689252892),(659,139103053766856),(660,121510733349021),(662,8523395679932774604935),(664,139103053611165),(665,129359785583222627934887998),(668,138553297944732),(669,12987016786332369551377),(676,10551960980964509982742),(677,1056880),(678,10551929453568162258958),(697,316949526353262665233160552486),(699,1531932),(708,837755296490463263),(725,480516921738189660975312200530376983265294),(729,13824679951),(731,1085494518957662409),(736,547208187491866751266097446944),(741,74962293209714411527602344),(742,74962256325246109491724454),(744,111225898334040836929290317),(748,106390084321064235808587793),(750,9335174031211019157681),(780,4193005643815517138079106961849522166455459862),(781,14905523218638552064018),(782,767558189680284468151704805398),(783,9003105606937009897652),(785,2810185202643809740896536866445619652375068704),(796,7896026205551489368087),(800,129),(802,61479310125936853532365404653599686696),(808,1089984367171870735),(810,136355885244595),(814,5111768931825617673595103917473960),(833,4928942484120403540411330962350111),(846,11437499272096421175334),(850,86871888756769),(851,15643415502335595233342),(860,213856219643910),(861,589328980125787104889837568134),(862,216055242899462),(863,16443654365),(864,213308745809960),(865,220457719136328),(866,708157923351669294820636475424),(867,224851335921670),(868,224853617901608),(869,3449143),(870,3481969),(871,316949526353262681727982616608),(872,3547451),(873,15237587132713985097790),(876,69521425950599287017750671),(877,3481873),(878,3547409),(880,3350805),(882,3449113),(883,3514649),(884,3547417),(885,3416349),(887,12765570287405265018909),(888,3547421),(889,3383583),(893,3514655),(894,106693274921073736933433358),(895,15938563407514948059198),(896,4427475311459307946008),(897,3187043),(898,8191345281055478464651),(900,11179303436497883742270),(902,3547439),(903,968391031765778567),(904,710652842905008788357807570976),(905,3383607),(907,10589007610744807227424),(909,3547447),(911,8191286701821508403339),(914,3350841),(915,3383611),(916,3416379),(917,12483256435),(918,1414193508872806426),(919,126457662529614),(920,10551929453568162258970),(921,3187015),(922,3099395317538511470598),(923,3219787),(924,41875712444604633102930678450070437919),(925,14056995496602202996768),(926,222656742391880),(927,224306009833544),(928,3318091),(930,1540278906819895321),(931,3099404326940615180298),(932,27808651491856696322809878),(933,3189303323845227978463814703030560516408074254),(934,12987016785231180177425),(935,3383631),(936,3481935),(937,3514703),(939,927843788423381007),(940,3187027),(943,3383639),(944,2596433183889600823457773567344662),(945,3514711),(947,117661569507414),(948,3383643),(949,2842911),(950,2596381189501108768187486969241622),(951,3514715),(952,15436726383),(953,62871706699349633019265160),(954,4612181464420083810336),(959,316946806270213584808546009120),(960,316949526353235657380768178207),(962,37782990556524928527761439),(965,3383655),(966,3449191),(967,16241868923),(971,91277958128505568962674730),(973,623996742093050392255105949896),(975,1966191),(976,94905288935628472513347613),(977,986376289995956366),(978,3383667),(979,3416435),(980,3449203),(981,12655015937498684211250),(983,963883575726448655),(984,8892402621749313249456),(986,316949224343168706955740381216),(987,14161502355),(989,128105386942614),(990,316949224343168704206558650393),(992,14056995511996573794366),(993,86441553801710807428620317),(996,316949526353262681728519635006),(997,9298244511517264707756),(998,2596457951153752797660602337820734),(999,15495841549745918820414),(1000,133605831188693),(1001,8855364945287301038094),(1002,133605831123122),(1019,963870386016215063),(1054,2810221964273222778203754391467673139653886014),(1059,76171477315259724014715052),(1107,12322920481182758551622),(1108,14832836817),(1109,8781650092016033448017),(1110,8781650092016033931406),(1111,16108011631),(1112,91277957943850286786535441),(1113,1117019161626460249),(1114,1117024659184681049),(1115,3449209),(1116,1117012018828288152),(1117,119311441690777),(1118,316939249376847164780711198742),(1119,316949224343168704756180254752),(1120,13872496542763753201752),(1121,2892063),(1122,106691171848117653227094030),(1123,16175128798),(1124,2596450523211285630467598665105464),(1125,8523377664984039940300),(1126,316949526353262681728519487520),(1127,316949526353262679528959361056),(1128,1080990364070625361),(1129,1080950781651853342),(1130,74962256325246109491986630),(1131,136904768684149),(1132,12987052815129657344025),(1133,71939277598836844201033870),(1134,116562259992721),(1135,954876934080757899),(1136,3547423),(1137,1080983767806247005),(1138,15790989454925271646270),(1139,10589007626139178090558),(1140,2482463),(1141,56829324582999071886902887310164148239),(1142,2776691885179832243921345277281648273980121117),(1143,12987016786332369494033),(1144,6235720160275852370055),(1145,1094477525801844870),(1146,968374535870169230),(1147,15385134060407697850418),(1148,968384434159288487),(1149,8523395679932774670486),(1150,1288059732078305294),(1151,136904768675993),(1152,1139547611231568050),(1153,8191322730618527359118),(1154,343046002946005265379694788339154039849022),(1155,3514721),(1156,16174620832),(1157,2596450519885927753580704054779918),(1158,16979951784),(1159,16980517024),(1160,15200693646216638922844),(1161,316949525689166382076667363354),(1162,389319253399075680964821130741033474449422),(1163,2842939),(1164,2580767),(1165,1135009372759793820),(1166,1135009372759654556),(1167,37783101318056363772248104),(1168,1040449725382910154),(1169,1139531116141191322),(1170,1094495120471548102),(1171,3481903),(1172,932332543839166598),(1173,120407194820742),(1174,1139533313486299230),(1175,10588710352276196474902),(1176,3449175),(1177,2810143),(1178,232759326963731764560974307354),(1179,1139544862251253964),(1180,2547999),(1181,7896026205551691227270),(1182,316949526095008248201696641038),(1183,824246153252077704),(1184,9335052420824927125704),(1185,1117010367546597430),(1186,2892119),(1187,3416445),(1188,136905573982361),(1189,7896044218846057586715),(1190,1121529912374952103),(1191,8191286716664982528139),(1192,842260551895761030),(1193,14020102025498824958044),(1194,213310893555784),(1195,1621356895795740712),(1196,8191075032089131950227),(1197,8191196629828960985235),(1198,139104933011672),(1199,981886983952359454),(1200,102815008776326),(1201,8191340759860443791502),(1202,1818735),(1203,986402131471908998),(1204,1139547611231699122),(1205,73148498426729117535846534),(1206,1004402783737290846),(1207,2892111),(1208,26599282932372098632523790),(1209,3416411),(1210,9298280537558256320614),(1211,1139547611231748312),(1212,9335137991416534663313),(1213,589326561757607511420078112912),(1214,12282405030),(1215,217903743633626957657296543758),(1216,14631256187),(1217,12483543103),(1218,990912328639307915),(1219,8929260079443331440723),(1220,108203325476542386792874022),(1221,465561777557613557982161667958307903684622),(1222,1035945575864721494),(1223,4908892835657731691631724427624587),(1224,116560246309013),(1225,66196252509633430609363084),(1226,272375220170603189719636557838),(1227,74962293218737005958398120),(1228,16107036775),(1229,8486340030308973068315),(1230,2596450519885927753581254414614542),(1231,16644964481),(1232,1085498366644265136),(1233,131955691233424),(1234,8191070527389791625366),(1235,8191340772507981660298),(1236,1035947773277192231),(1237,15571026040),(1238,113810124980367),(1239,15200693644016407478328),(1240,8781695141207319634086),(1241,963870386017198219),(1242,118208171532426),(1243,1400970),(1244,102816283836554),(1245,102266796662930),(1246,1099011914909573335),(1247,1693419988129865753),(1248,7932942225441410891910),(1249,56523185727733165550878856),(1250,7140004939524117465499070104305696),(1251,71939277558301695017074823),(1252,111830250549877308759097394),(1253,1135028616293875868),(1254,91282385702894018566160398),(1255,138550948733084),(1256,8191178614880360054922),(1257,132505379938511),(1258,113643749955257344559865881),(1259,932333094467453063),(1260,968387732693991562),(1261,9335169527061367455955),(1262,11812462745),(1263,1103514963975757970),(1264,8892330556458223648903),(1265,1085497268072218825),(1266,4501514511326464565310),(1267,102816283836459),(1268,1094495120404332698),(1269,1040449725315760270),(1270,599230082440861446846909923463),(1271,121510599164104),(1272,8191291231262544814215),(1273,62871522033746114272919691),(1274,986404880519880904),(1275,999919524135018579),(1276,8191322758109539254407),(1277,41374817819326299756689245512873263152),(1278,136903694622889),(1279,309521584070634995852476137528),(1280,16645005533),(1281,8191075032089131884683),(1282,76473413518691904609910956),(1283,1094477526070411402),(1284,1417376),(1285,8043744272225300602907),(1286,977398780709625990),(1287,71939277553793147855814795),(1288,8966117539351138853014),(1289,9187573055923462799573),(1290,73450582469829566572069018),(1291,999917328870744214),(1292,819734300642762767),(1293,8154384215269987958920),(1294,304559849242337851056201089046),(1295,10589007610744807292960),(1296,9298262516566905512115),(1297,2475680839286654230698539218650441097167495190),(1298,999919527894032538),(1299,86441406115155582617075737),(1300,1094498968359362743),(1301,12802616914984324284478),(1302,71939166918371302432096395),(1303,2596450519885927888721682251628570),(1304,4612181464419681255486),(1305,1071983718934585510),(1306,139104597278893),(1307,8191345281055680217292),(1308,9298280541963484373200),(1309,1085498367919587497),(1310,109412682498185),(1311,38688873246482259215908886),(1312,10551947470165694996502),(1313,27506272503543844001349638),(1314,10589007610744538791968),(1315,2596381188594119255571335735361550),(1316,86745150432799751211188272),(1317,86441664356061815668711446),(1318,515043509127709532471063355532),(1319,1040449725517127830),(1320,138554706452539),(1321,8781650092566124912779),(1322,215420307252143256309569151002),(1323,1657386792527921231),(1324,2596420804489171062641782744678429),(1325,8892402627248079167657),(1326,106390195037557475151970329),(1327,11342708881),(1328,38690127728669758738284570),(1329,15348267597156242407486),(1330,2596457951153531364663126521020445),(1331,100616656593031),(1332,119861331779735),(1333,1139547611231740073),(1334,2596450519885927753596099096821786),(1335,2596450519885927753594450164989974),(1336,8191268687422998921355),(1337,999917878962176135),(1338,15975159621249294188566),(1339,69521425955105635693084872),(1340,106691171848117653227126798),(1341,126456119574696),(1342,86445796998760756906016830),(1343,9003105606939157643476),(1344,37481017459623294560436276),(1345,16174547089),(1346,316941063208415568323806494742),(1347,14161469587),(1348,136904701575337),(1349,9187550532427431993513),(1350,1121529913046130869),(1351,71939646596776410427867342),(1352,1121530463808970968),(1353,1139547611231781084),(1354,76171514204273412018700455),(1355,1121529911972389045),(1356,12765561280205473407007),(1357,1040450275608510671),(1358,9298276039463033012434),(1359,7464233779847732961745848897241160),(1360,34457706651298202730954770),(1361,100616455315594),(1362,93694961032856553415655455),(1363,1076448282543308939),(1364,86441110967250403264249873),(1365,55499772053807330633323923470079885391),(1366,12282380423),(1367,968389382498336903),(1368,11544125583),(1369,69290938346567771455082517462002655258),(1370,134156726722611),(1371,8781582533071002132619),(1372,133602944999571),(1373,6937133796325314169927653866561558),(1374,21269879215518799726556362588452765721),(1375,8523395679382683443335),(1376,2596450519885927753581254414647318),(1377,7707912408425331219701467486044252),(1378,517286693199637728055689100903967705489437),(1379,824246153117778054),(1380,1089992620221554834),(1381,279807698323455451097475579921),(1382,91819019985034),(1383,30408686854099836520428182601734504462),(1384,75264524673637914204618920),(1385,4132561611054912176172),(1386,8191075032088662122631),(1387,109411541598346),(1388,11544101021),(1389,10738704529),(1390,131952670933136),(1391,999917878961135639),(1392,12322920493827679182865),(1393,999917328870269063),(1394,12080971936),(1395,972895731106177177),(1396,73148203422957272563351750),(1397,316945898985494510084391436317),(1398,104579868620789547803574363),(1399,1085498367919390865),(1400,9187550532427432255689),(1401,1085498367919333552),(1402,1085498367650955409),(1403,62476312257366017395436919340032163912),(1404,1139544311555875029),(1405,127005875314838),(1406,98967926177959),(1407,116008611299462),(1408,98967926177937),(1409,16979853457),(1410,316950433490448330761012183072),(1411,138554706968699),(1412,83022926962826),(1413,100952795811363103592538126),(1414,255042247670913658701652164630),(1415,8523395679932774531207),(1416,133053122240658),(1417,8929066404872709161106),(1418,2596381189803045075185964910067734),(1419,968358042658750598),(1420,599230082514666463382942113997),(1421,999899733328912531),(1422,1085498367919128657),(1423,73148535482366097423524041),(1424,133603213631654),(1425,9298280541962947100841),(1426,127005875232903),(1427,126449676312647),(1428,55499650356856903830861492215396040783),(1429,9335038906177552973978),(1430,8523395679932774801543),(1431,136903761952921),(1432,9298280542512233480372),(1433,8966117539901095518355),(1434,13208918155969268596774),(1435,623994323392311431573814362174),(1436,7969754636150751019153),(1437,5111783788315420822729688700616904),(1438,1085495069048963217),(1439,1085498367650693201),(1440,2535581003318008924683736491204630),(1441,71939646596776410830545111),(1442,136905506881717),(1443,1085495067303846033),(1444,16980017320),(1445,708130114515642441191771029529),(1446,9335174031209609765079),(1447,76473745663681218024734920),(1448,999917328870719511),(1449,66499000698578074529382538),(1450,22016522515425503828495418012929185764298241318926),(1451,8191340771957957787802),(1452,1121529911972421813),(1453,1094501165839081640),(1454,10551947481162623221791),(1455,827013467520537726390398214161),(1456,1044962122311327951),(1457,8191340768109532520602),(1458,1711436585998639196),(1459,179775788908616),(1460,2072744),(1461,995415378108162204),(1462,16979796113),(1463,4169450606598625550368),(1464,36272091640008665385730100),(1465,8191345281055679996051),(1466,316945898985499019732339613725),(1467,1121529913046393045),(1468,9298244511517264969931),(1469,132503232192684),(1470,8966117537701803770003),(1471,1121518367436062921),(1472,86441553801713007995387935),(1473,7933036814230610911367),(1474,594249908984639143018714611744),(1475,1376413),(1476,8523413693780991590534),(1477,58491143595836943550005854830896799776),(1478,7379494858986439647366),(1479,599230082440861471039386992786),(1480,1040450275608486035),(1481,74962256325246109492125894),(1482,7139947984606919054667196987080721),(1483,2596428236965589695763755963777041),(1484,12080971933),(1485,103367400751576146292432918),(1486,8191178615430451511443),(1487,708130115438011170624530227214),(1488,5801308950768048777652101677006910),(1489,16174710961),(1490,316949526353262665233898749978),(1491,4827785482279747506044259848667280),(1492,4503239691824393495605553306681482),(1493,1135041812513890484),(1494,1135044011537268916),(1495,37783433390980386567462929),(1496,8191286701821508370577),(1497,13023964332520536506431),(1498,594278322209761808818948481174),(1499,104575551798932480008347677),(1500,116009685147786),(1501,1139532216458223815),(1502,9150404803113427607606),(1503,37783396470468990371889177),(1504,16175055055),(1505,1842004685268148230),(1506,284753715345052500817749450778),(1507,133605831155925),(1508,1094498968829264072),(1509,7626800102380126349793428614340686),(1510,981904030141407378),(1511,999920078253801619),(1512,9298280541963953766569),(1513,11812462737),(1514,1532072),(1515,16913219707),(1516,86441553689108172293513230),(1517,1080977169930895409),(1518,12617969311018801094687),(1519,136355885252795),(1520,8191327264457341853834),(1521,302093943650383214771899449376),(1522,1135009372759728284),(1523,98416425255046),(1524,8966135548799832473746),(1525,76170812975765692351766684),(1526,69521425950599287017750662),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1530,8781690634857772138630),(1531,986376289995923603),(1532,968376734960574611),(1533,1040455773166624934),(1534,8191340745017036750987),(1535,302093943871829718097587798078),(1536,716156463526068362),(1537,968361341193699466),(1538,1080992015553134736),(1539,1049465171377447046),(1540,1035947225669755014),(1541,113260302041103),(1542,12215107647),(1543,316949525762899300878970511382),(1544,12987070839972654481437),(1545,7600896314770914394139),(1546,8855274911783164182555),(1547,106390195055571873393016861),(1548,1134992876326101023),(1549,291315936788457995589783104115104777764881),(1550,12550832296),(1551,12323460948324495581263),(1552,1491007),(1553,12359895041820655747104),(1554,995415378779332754),(1555,131955220938833),(1556,138548934844507),(1557,87421577379898),(1558,40213650099796456753179270524473327759),(1559,1116978479696125980),(1560,1117012564556595289),(1561,837755298839748666),(1562,8191322730618527391891),(1563,87420973490319),(1564,14631010397),(1565,549707643727069530858540056710),(1566,138553096110173),(1567,133049296560245),(1568,9298248963432396005392),(1569,16175194339),(1570,73146911988722732079726738),(1571,27808540869951695685419030),(1572,12550668433),(1573,10603716663),(1574,6530908598401405993108),(1575,1135026962529476624),(1576,549710667370013839713662861458),(1577,1121530463741853863),(1578,13577380161131920359472),(1579,1035947769452257382),(1580,72845492303137862524829848),(1581,9187460452737296728210),(1582,1135026963468754974),(1583,15643401986588910796859),(1584,15503966415),(1585,1135009371282956318),(1586,1441825),(1587,16913465473),(1588,1076488417939357864),(1589,1117024664621293736),(1590,136349643120727),(1591,136353804386393),(1592,1089987120784113843),(1593,134704335896755),(1594,14020660473502289002588),(1595,963883580156223566),(1596,93694961032856553415557151),(1597,14362542169),(1598,1089973376687440038),(1599,827013466340099239055433785402),(1600,9298276039463032750258),(1601,9298280541963953733801),(1602,837756402579759239),(1603,9298276032309361516649),(1604,127557711364185),(1605,963849490866495503),(1606,9298158927726081425501),(1607,4503229787093603780879239726940304),(1608,1040434330542112918),(1609,16443080872),(1610,12081045649),(1611,4908729400065646215993749942829087),(1612,2596428232129296053926591423832090),(1613,119311374590104),(1614,11342651537),(1615,1135020365459718225),(1616,927827294809628700),(1617,16107307057),(1618,12282405014),(1619,85772108693537),(1620,73148498426727470214742183),(1621,9298194954321929101383),(1622,12282093703),(1623,8191178615430451536019),(1624,8191075032089131860107),(1625,8191178615430451380358),(1626,981863889845329936),(1627,113256610586695),(1628,15973703839),(1629,8781636581767243153550),(1630,9003105614086855344295),(1631,824246153117843594),(1632,1121523862846480534),(1633,8117553796213210497158),(1634,9150675058121249792105),(1635,136354877808745),(1636,9298249001915302977622),(1637,1523775),(1638,1294399),(1639,118209782366361),(1640,623996742166589643080634540199),(1641,76171477315259724014715049),(1642,1094501165839081649),(1643,842273747646120104),(1644,986403781008244890),(1645,8966117539351138852999),(1646,1841989291971141638),(1647,824256599686299783),(1648,65289927264465811426975880),(1649,133603213631623),(1650,1094495120403939478),(1651,1117012018828206232),(1652,103367622207080622914215958),(1653,16711819465),(1654,1121530462466654360),(1655,37783396492997436017180734),(1656,40378910957826702684415994767346221082),(1657,108203325476542386793103398),(1658,9298280542513910939817),(1659,15973703895),(1660,316950433490448339557239455806),(1661,38690238436164597201985598),(1662,15973671119),(1663,9298280542513239851177),(1664,93695994050526330485137430),(1665,21269879230375289013120090917633777681),(1666,122609975640142),(1667,8892393620597171118256),(1668,1884271),(1669,302093943650383212572876193824),(1670,5801308935653081399160779732934670),(1671,16711065705),(1672,16643727385),(1673,85765866643483),(1674,36224627243122908827270614032769605646),(1675,16644243545),(1676,711654509138894875),(1677,6862891406993494630427),(1678,7896044219949998620695),(1679,1117019163639873575),(1680,1085495069049110694),(1681,1085494517682217105),(1682,8191075032088930541703),(1683,11812413585),(1684,1687663),(1685,1099011913835569335),(1686,9663946783),(1687,2892057),(1688,708130115585585138057680773137),(1689,222659493994568),(1690,224308761436232),(1691,73753441199607820498600105),(1692,13208364209916567371831),(1693,842273747176325286),(1694,4612104892776360001542),(1695,963856090553622614),(1696,86441664446150300957663258),(1697,8080624277619236724887),(1698,71939277607841844432085131),(1699,14020102025499227619419),(1700,136905574195431),(1701,3062960799677755496681267030908942),(1702,22655951771619087666586971983750118358191853723710),(1703,15973703887),(1704,10469253151),(1705,708167595791306957864544223264),(1706,130873820869598379076468798),(1707,1135041808755425436),(1708,309521886228302905618987196433),(1709,94905178255164030256037919),(1710,132506722099345),(1711,1139512972521398418),(1712,8458366497383761163935109255487519),(1713,12282282007),(1714,708157014295752017003959017486),(1715,309513422935809783130474405905),(1716,5111523785541441504094754643099664),(1717,111830139842387968592109618),(1718,2596381188594119255571335735328782),(1719,1544922392514011512420308464844246929536151313469143498783),(1720,136904835407983),(1721,837748699420696607),(1722,2231297807868969299809202593775630),(1723,31074416523183078473171691484297297951),(1724,8458366497383761163935109322858522),(1725,1121528814340014249),(1726,2596457949037320871016369555243030),(1727,936862535503691847),(1728,1135039055814860817),(1729,14020102025498824769627),(1730,1711438235534524507),(1731,16241369211),(1732,14020647011082119888988),(1733,9298163401636813971486),(1734,343044507219669410963243583688889101189150),(1735,343045836447665207365609099489484491964503),(1736,2596428232129406657813347274301457),(1737,100061396852759),(1738,14020628948305098784860),(1739,102816619585704),(1740,15385147557460469604381),(1741,1966209),(1742,22655706451167584255719437451220736622473410510879),(1743,6715326495140123959319),(1744,702640708787601423),(1745,2596450520793212558248561483186193),(1746,343040851092036243214099100434415843794961),(1747,479159448337180440223186153570502005415966),(1748,133605830860978),(1749,16643727447),(1750,40213568947857287643379308494877868064),(1751,86441664446150300957663254),(1752,708130115438087748310937100313),(1753,343044839425253828457581303482096112091168),(1754,86441664500193498298048529),(1755,76473745663672971553325268),(1756,626472924476795471615732555929),(1758,4178636939805184104252075915591742),(1759,2810220603143755094451411400095858171849719870),(1760,16107815023),(1761,296761783400403534165826408485153530961949),(1762,1135039062123348061),(1763,1135026962529230864),(1764,8855419025868774957083),(1766,139104530137208),(1767,224306613780509),(1768,21269879230375591687409443985720344607),(1769,2596420804489170945546541353656342),(1770,1004416526826840094),(1772,14966972446),(1773,15237506057473788338193),(1774,5132066197310403153674383688728593),(1775,54104153343737159200759834),(1778,8929264565456209346729),(1779,8892402629997260775591),(1780,136905372786904),(1784,16242131067),(1785,1035930730914742440),(1786,1094492919233421465),(1787,99564878253127111142642163323365736366392027583298762201092030478),(1788,62266431979672440939601998),(1789,16309305525),(1790,981886983952621703),(1791,1135039059975954544),(1792,136905372663977),(1793,76473745542053789032677545),(1794,21269879230375289308267996096986603549),(1795,62870046285209169762017416),(1797,122609438769182),(1798,122601586933790),(1799,827018908129492896982103613457),(1800,1135039062123438192),(1802,136905574113449),(1803,14630756445),(1804,16913219677),(1805,9663946781),(1806,616567893005273940477315702937),(1807,85771570913311),(1808,34231393810884068181906893015393746976),(1812,106695304477305795582345278),(1815,12483272827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014705,get4 s2014705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35be2ab83571add 0x23421288e1090d 0x23342b68c4f0f06 0x19bc31a84b7166e) (w 0xd1412e825f0cd6 0x3043548d6f0242 0x241461e86a51b1a 0x156c2ab855f107a)) (q (w 0x19d46ac4487993a 0x21ec43788750fc6 0x24143528487102a 0x155c2af883d193a) (w 0x8245c044878ab6 0x241642288810fd6 0x1fbc6b486831881 0x369259bcdb50fe2))) (q (q (w 0x2cdc44287e5097e 0x241c6d38739120a 0x21cc1ab88e50df6 0x353239cc0c1064a) (w 0x21ea482c0c11b1e 0x367448288151b86 0x1ce461e86a51bb2 0x156c41e80c1090e)) (q (w 0x3084010855f0aae 0x121e496896d193a 0x1f8c438808d16a9 0x484418881510de) (w 0xd140ff821f066a 0x8ac11686a9054e 0x1a5c2f7879f193a 0x157c2ab855b090e)))) (q (q (q (w 0x24b44b68c210042 0x87c0908334890f 0x257a090c6a9068a 0x12fc4668697864e) (w 0x155c66688351baa 0xccc27f86a501f2 0x346c24847398abe 0x20f643f84919ba2)) (q (w 0x1f8c66686b71b21 0x2054415886f10ea 0x145c69887d8920b 0x239424886fb1866) (w 0x2b3a4afc981125b 0x205c15f81831302 0x1a9439c895f10a2 0x157c2ab8ccd0666))) (q (q (w 0x2b3a39ccd09064e 0x21c4046867d0bde 0x21bc3f1884f1296 0x5ac27887391056) (w 0xa9c07c8327068a 0x157c2ab855b199a 0x327424383330042 0x1a5c367416b96d2)) (q (w 0x20cc3ed8dd5084a 0x157c19986a50aae 0x1f7c6ee88568d2f 0x24b433c867d10b2) (w 0x257e4618d0c8e73 0x1f9415f896d8a76 0x12dc39c88511102 0x3334352822d1c06))))) (q (q (q (q (w 0x2b3e0b682fa8e73 0x327419983270e71 0x20446c888568e73 0x24b6496867d0fbe) (w 0x1f9415f84bf12d9 0x24b44288881110a 0x157c66686a50aae 0x155c34b8739064e)) (q (w 0x157c6668333193a 0x5ac2438b690f3e 0x36e44ae46978042 0x25cc27a84471136) (w 0x37240468bd90dea 0x20cc44087eb103a 0x1a5435b899f11c6 0x1a942ab8ccd0d2e))) (q (q (w 0x157c1998b69193a 0x5ac482816b0042 0x156c5b48c9d0d4a 0xccc010855f0aae) (w 0x1a5e6ec802082d7 0x1f8c42787111a61 0x36544ba473990f6 0x15b425b866f0cda)) (q (w 0x1bd437989470eee 0x1fa4046881b17b2 0x156c39c84910bde 0x13fc35285fb199a) (w 0x1ce62ab83570abe 0x221c15f87111a19 0x155c1ab873910a2 0x157c27f86a5199a)))) (q (q (q (w 0x359a39ccb8717aa 0x208c4088821097e 0x229418a885a920b 0x15b422384bf1142) (w 0x1ca44b9877709ea 0x6145ec86f50de6 0xd5c3f4808d120a 0x25b66648688925b)) (q (w 0xabc37a8d61128e 0x213c43c804d1a62 0x24b440a887b0fc6 0x257c14e4b3786ae) (w 0x214443787e5057e 0xa763528ccd166e 0x19d44afc2c91565 0x79437a894712da))) (q (q (w 0x21ec40a81850cea 0x2ace437808d10f2 0x13fc39c8bd50539 0x157c5c38c3d0d2e) (w 0x842ab816b0ab6 0x43c1f7881e8e73 0xb9c652824b1c3a 0xa7c2f5823112fa)) (q (w 0x4dc40b8815103a 0xdac10186a5068a 0x2e1c34b83e503fe 0x1ce42ad855f199a) (w 0x842ab8357090e 0x43c2a4413782d6 0x23b6476804c87df 0x2cde44f881d10ae)))))) (q (q (q (q (q (w 0x214440b88ed110d 0x23b44274b5586ae 0x2d54248881510f6 0xd5c09b8b370bd6) (w 0x33345c38c3d0d2e 0x5ac2ad84870abe 0x2f5439c80210aae 0x33ec3418072826f)) (q (w 0x205c410881d0bd6 0x33341b582031022 0x8c40878ca486d7 0x215c44e829f084e) (w 0x2e411185eb068a 0xd5c5c3892d0922 0x1e7c25f88cc91db 0x21cc1ab88ed110a))) (q (q (w 0x30f434b83e506d6 0x121c2af8ccd170e 0x842ab816b0ab6 0x1dd209bc1370e72) (w 0x2f5409b436b8bd6 0x382c67d8836826f 0x1a0c3ef46978abe 0x2344ce47398fe2)) (q (w 0x242a39cc7390412 0x333439c87e5057e 0x8246b3473986ae 0x22bc39c869691db) (w 0x19ac31a86251516 0x157c66685570d52 0x1f7c2f586828d2f 0x2172341c7eb0fe2)))) (q (q (q (w 0x1ddc0e385151ab6 0x79c37a86f30e52 0x1a0e3418209011a 0x109425f82091a15) (w 0x2204442879f0fca 0x352341c3570d06 0x213c3f184250412 0x1a0c43d886f10ea)) (q (w 0x43c15786971062 0x95c17d82f718fa 0xc941a282a704be 0x33342ab855b043e) (w 0x35664e822d0abe 0x19ac5d58b210669 0x8b412f82570cde 0x2c8c6df46838456))) (q (q (w 0x33343418345066a 0xa72341c22b045a 0x48412b82f7010e 0x8ac1168ccd0d52) (w 0x376464e86a5187a 0x156c2ab855f0d06 0x1f8c559829c810f 0x1a946ec8683010e)) (q (w 0x4dc64e80d5187a 0x5ac24385570ab6 0x86010855f199a 0x21e1a2832f16f5) (w 0x860b583d90041 0x35633c867d10b1 0x4863ff8dd30ff1 0x354428867b1105))))) (q (q (q (q (w 0x1fe45ae87f481ab 0x1fe209bc7fb0ffe 0x2a220b5c7ff0cfa 0x13a214ec6a91686) (w 0x130408c84eb0982 0x2064702887c87b3 0x5c463e448790a6 0x2082274c2410b7a)) (q (w 0x2da2275c8850eda 0x2604560467995f6 0xf6440b88510306 0x145c24846838242) (w 0x4643f987ff02d6 0x2964427416b8d06 0x5ac341c81510de 0x464439469798de))) (q (q (w 0xc9c34b47399006 0x181614186048d2f 0x15d42e785850626 0x18ac34985a7055e) (w 0x191c0b8890119da 0x1104394878d0d9a 0x1bd437b86f901aa 0x60c2a48ac1157a)) (q (w 0xf6440b88511102 0x156c2ab80210242 0x1fcc70287fe8243 0x121c0908d1d0232) (w 0x156c2ab8ccd0042 0x380c27484b70d06 0x3e4193832d16d2 0x155c2ad83330d2e)))) (q (q (q (w 0x4866ec8021199a 0x121e10382030fe5 0x121c3fa820b1019 0x841998121090f) (w 0x155c3b6887e8243 0x1ce42ad802118de 0x20c42ad8ccd1036 0x3e43cf46838042)) (q (w 0x8424381210d06 0x105c52241218666 0x219434bcdb10d07 0x242e4498739999a) (w 0x27c20b8183148d 0x1fcc40287fb0ff2 0x3334637890b125b 0x252c64c490b8042))) (q (q (w 0x3334485885f10ea 0x31f2485c02118de 0x184c347825b1a6e 0xcb419386a90c22) (w 0x252c6a04a45854e 0x29142088e20948f 0xa9c1a2822512f2 0x31bc2b08ccd1216)) (q (w 0xcb411883270042 0x173c302490b8662 0x15d41898a930b0a 0x18ac157850f0b4e) (w 0x24042b681710c8e 0x1e34366877710d2 0x1bcc33d84410e52 0x2af437a86f70df2))))))) (q (q (q (q (q (q (w 0x304c4318a4b1582 0x46442688671026 0xc4e0108ccd125a 0x1a5c4bf83591115) (w 0x33344968313013e 0x16ac2b843138042 0x21d44a5809f082e 0x13a425b831310be)) (q (w 0xc9c1968b691c06 0xc4e666890b01f2 0x224a2d5c73910cd 0x21aa2d5c5ab0d2e) (w 0x3882302c7fb099a 0x1ce66668893082e 0x3412485cccd1229 0xc9c426881314b2))) (q (q (w 0x15ec255862a922b 0x96c2dc82fb18fa 0xa9c30886130d1e 0x15c4208841711c6) (w 0x242c37987770ada 0x33343548915013e 0x15545b4832d064e 0x1a3e0108d170626)) (q (w 0x1ce44268c1314c1 0xabc12d817101aa 0x12dc25282f905f6 0xc9c1968b691c06) (w 0xc4c2aa868f01f2 0x842438d291062 0x22140ca885a8627 0x1ce6266885a8d1f)))) (q (q (q (w 0x30c4302813716ba 0x23846b28290826f 0x13343eb49158e1a 0x15bc30284190fde) (w 0xccc18949798ada 0x238436e815a8627 0x486090831282b7 0x21ba189c0910fd1)) (q (w 0x1b7640a884f15d6 0x19f4522cb5f0fc9 0x19e436986dd18fe 0xc5a36ec74f064e) (w 0x213c4378a0b0cfa 0x2a2e33e86d294b3 0x26046854ab38eee 0x309c42a8ab3110a))) (q (q (w 0x157c69483270ab2 0x2af610d8a5e9567 0xbec36e825b167d 0x2acc153834503e2) (w 0x2af419985590d52 0x15742af8d2916d2 0x145c60d46dd8eee 0x204c42687e10cfa)) (q (w 0x157c2ae81dd1c1a 0x106465a8ca09567 0x2acc36e89790ae2 0x2af419383330ab2) (w 0x842af8d2916d2 0x145c04580fa8dbb 0x213c50587e310e2 0x31fa045c7fd102a))))) (q (q (q (q (w 0x1d3c010808b1516 0x22c522886e8117 0x2bac426408b8e9e 0x1bc40458e0d1026) (w 0x309c2b887830eee 0x156436e80f909d2 0xc9c199824f045a 0x157c6948b69157a)) (q (w 0x31ba045c1dd0aba 0xc9c04584b71c06 0x842ae8b69045a 0x3ee19388548117) (w 0x329a045c08b0672 0x22c5b48333157a 0x1f8a045c1210042 0x156c42641219a62))) (q (q (w 0x2343ef44e9909e 0x2292505c1e70dbb 0x1d2a522c80b099a 0x15b23a5c8270eae) (w 0x34c40284a8b9c52 0x13a43fe887b102a 0x841f2855b1bb2 0x1e0c47084e5187a)) (q (w 0x30f42b68a8b1567 0x35543e34a8b89ca 0x1ce43fc4afb8d16 0x104457788b48e73) (w 0x25e42b7843d0b9e 0x18143548e2915f6 0x29140108c6f0ab6 0x139461e83570042)))) (q (q (q (w 0x2bee682885e95df 0x2cfe4058db1106d 0x2d0e63785551861 0x2e842aa8a471055) (w 0x34fc43d4a4795f6 0x21ba5aecc3d0aaa 0x238452385570ab6 0x291e5ae856d0f06)) (q (w 0x19dc4138db10ff1 0x1ddc2f88b3f0da6 0x289a5afc78311c2 0x15225bdc7fb1826) (w 0x1ffc42888170232 0x2d7c7068b7b0aae 0x2d0c523878311c2 0x36c43f94b818042))) (q (q (w 0x8459f85231b16 0x313e29188209757 0x226429186771021 0x17c45d586fb11ca) (w 0x204c291886c98ff 0x1b1263fcc7f1933 0x327a362c78311c2 0x15b428a887b0ab6)) (q (w 0x1f5a664c6c50ae2 0x34160ca8d31144e 0x282a68bc08d03cd 0x282e2478d051a3a) (w 0x2bdc018879312ad 0x108c08c834b19d2 0x14546e3880b114a 0x15c42b683c50a22)))))) (q (q (q (q (q (w 0x1b94498877711ca 0x1bdc37986fb116e 0x123c2b08dd91416 0x13941ab80211992) (w 0x1b1428a89788063 0xc46378a450ab6 0x48441540318042 0x282c418412189d2)) (q (w 0x145464f41218242 0x20b21a5c5710ada 0x17c448a882b0aaa 0x2e7c3fd44e995f6) (w 0x302c2748b5f1c1a 0x1f8a274c78311c2 0x2bec20c87e50aaa 0x19dc08c8c0e8d8b))) (q (q (w 0x600084508f27 0x2d7e2f783610931 0x2e7e44f85231039 0x15b44968c990d2e) (w 0x20cc6c5843c925b 0x2d52664c8371052 0x155c7058b55987a 0x124426087f499d3)) (q (w 0x371c29d8dc49a0b 0x15c42b68c270aae 0x370448a88309a63 0x145452249159816) (w 0x130443d4d3792f2 0x313c4524d3f9016 0x34de69b834a989f 0x2bea299c53310d1)))) (q (q (q (w 0x78c04f87fb0232 0x3b45a94afb83ca 0x33b41a8847b0012 0x12942708561029a) (w 0x2ab4336866b0b76 0xb7c17382f914f6 0x31dc64c856c96a7 0x15c458e892c9a83)) (q (w 0x24b601086a9148e 0x2c763f98c111009 0x130443a8b5d0879 0x37da58ecd3f163a) (w 0xd4c5ae85230c92 0x2bcc20884330ade 0x34fc58e85fb0c22 0x15546a085f1013e))) (q (q (w 0x19b45aa80210d52 0xd14112892d096e 0x362c4e244338042 0x1aa421988371992) (w 0xa0413c832f1c52 0x26406e86c68867 0x1342a4873f0126 0x204c38884c70676)) (q (w 0x107443687fb109a 0x18446648b37087a 0x15b42b784110706 0xd5c61480210d52) (w 0xa042198e2909ca 0x2d4c118832f04f2 0x148c40840dd8042 0x18bc4728a5110ba))))) (q (q (q (q (w 0x17c45d580f10df6 0x15b42478c99029a 0x10ce0108b43148e 0x10cc6148aef0ad9) (w 0xb9c17c8aad1c52 0x15b2219c32b05be 0x2e045a18a4718fe 0x123c545492d8042)) (q (w 0x24b42728aef0ac2 0x3742198231065e 0x352425b8b8481bb 0x155c61e83570cda) (w 0x241421388108867 0x2e042f58ab30eda 0x31bc275856d119a 0x29ec08784331bb2))) (q (q (w 0xb7c1738c3d05f2 0x156c1f280210656 0x10ce06e855706ae 0x252c52081590389) (w 0x34143fe884f102a 0x20aa0acc0210f3e 0x1bc40ac87f50982 0x184431a86890f8e)) (q (w 0x34fc208866d0e22 0x1aa42b6856f096e 0x316430841598042 0x213c0288814920b) (w 0x1e7c24887fd10f6 0x11bc15e40518042 0x2b145db87a1030e 0x1fd4413880d0d12)))) (q (q (q (w 0x251c4828051106e 0x1de437886d10ed2 0x2e40ac87830eee 0x30f46748345044a) (w 0x8c419782790502 0x8435482e90cb6 0x3742ab83570ab6 0x2e042b640518866)) (q (w 0x566118832f187a 0x12441a289050f3d 0x30f454582790502 0x31bc0ac8b87066a) (w 0xd5c21980511bb2 0x1aa406e85570ab6 0x121a028cbd50042 0x1460108051170e))) (q (q (w 0xd1206ec6a91af5 0x61e15281598442 0x15c469884111af5 0x26843e942bd8d52) (w 0x155428584e10746 0x31cc0ea887f0d52 0x19bc3358345090a 0xbec17c825b04ae)) (q (w 0x2bec0f3817d021e 0x61c60583250042 0x320c28c89148867 0xaf43c188e10866) (w 0x1440c3822b0d52 0x142c5858c768867 0x106c44044918aaa 0x1d4424888610fca)))))))) (q (q (q (q (q (q (q (w 0x106e61380210d9a 0x20b426085551055 0x106c37c81e70fea 0x7540e5810f18e6) (w 0x170c1a282fb05ee 0x169c12f825b1ae2 0x10cc25b866d0cde 0x61c60583250042)) (q (w 0x12943dd441b80a2 0x412219c66d0cd6 0x1de447089471a8e 0x41627283570f06) (w 0x371c42e8d0310d9 0x309c2b7851518ba 0x12dc3378d710b86 0x10cc31a81050696))) (q (q (w 0x302c20d84e50ac2 0x4161928051030e 0x125c220879b0a15 0x43c0f386f71262) (w 0x88417d8c0b0d8a 0x96c2dc85c50396 0x1aa41538613068a 0x143c2b8841100a2)) (q (w 0x840828b430ada 0x2d0c02881871a62 0x23921a5c021020a 0xc441494285850a) (w 0x8cc15782850d36 0x43c68e82fb05f2 0x238436881e703ca 0x1e0c48384e90e1a)))) (q (q (q (w 0x302c19280210696 0xa162aa8051030e 0xc462f884191a15 0x1f6c41488350cee) (w 0xc941428837104e 0x4145a18051030e 0xc443f242858042 0xa141ab8861110a)) (q (w 0x41419280211686 0x4140188051030e 0x4160288187064a 0x130408c88c51a61) (w 0xafc3ff886f1906 0x8ac01086a91c16 0x1c42142c55b0aae 0x1ddc15e8d3f0a2a))) (q (q (w 0x8414281210de6 0x155c1ab855b07ca 0x484018887e8243 0xc940c381050aae) (w 0x2c845d6403180a2 0x416116825704be 0x105c20880dd173d 0x3766a0856d0ae2)) (q (w 0x4865ae8bab1931 0xa1643d8b3f10d9 0x1a3414685ff0b09 0x218c31a82650aea) (w 0x904629831f0c66 0x2c8416484410466 0x219c4348119092e 0xbea146c7fb10be))))) (q (q (q (q (w 0xb240878cff05c6 0xa3404f8d7703ce 0x48414288e50ce6 0x2bec0be8c830f3e) (w 0x23843af878b128e 0x1ddc3bc89070e1a 0x8435480dd0f06 0x8b401883351062)) (q (w 0x3762aa80510456 0x2c7404f86fd05f5 0x322463b825b0b86 0x20c4010855501ba) (w 0xb8a06ec0510062 0xbec17c8c910592 0x320c44083d1021e 0x1aa406e8861187a))) (q (q (w 0x8b401883351062 0x226206ec0510456 0x204a146cc290e22 0x79c0f1809f030a) (w 0x2c840878273051a 0x12dc337825b05f6 0x8b419a88310ada 0x13940188c290456)) (q (w 0x2c8a146c05101ba 0x27c5ec42bd8456 0xc46411886d057f 0x1de447089471b06) (w 0x10cc31a828d0f06 0x3742728c290ac2 0x37602880311062 0xd24238803302bd)))) (q (q (q (w 0x125c3ae86d708a2 0x26433986c70d7a 0x79c472818102fe 0x2384374875f144e) (w 0x15b43c18777120e 0x1ffc43781190982 0x843cf8817110e 0x33ea019cc3d049e)) (q (w 0x34fc3368d710c6a 0x208a0afc4b71912 0x806405887b0402 0x2384100867511c9) (w 0x15b43cf8783120e 0x156c61e803302be 0x2e415e80dd0aae 0x840828345044a))) (q (q (w 0x8b401883351062 0x1862019c0510456 0x16e417d8b21021e 0x1aa457a85a704b6) (w 0x22dc49888e5173e 0x10445c586f70df6 0x105c5ae8c4f0242 0x35042b685710be2)) (q (w 0x8ac1168031066a 0x13945a1855500a2 0x37e206ec0210066 0x28ec13088cd0be2) (w 0x201a0afc68b0b9e 0x35dc16488771b62 0x57c34d867310ca 0x1aa41538345044a)))))) (q (q (q (q (q (w 0x1de44a380331686 0x5f42aa82850242 0x3743c188e115f6 0x8b401883351062) (w 0x8427280510456 0x218c2ba8cf282bf 0xb2411982411902 0x21ac43388691642)) (q (w 0x1a5c4034201845a 0x35dc164889b10ee 0x370446686730402 0x484142817d02be) (w 0x1ddc470878b15f6 0x15545a180dd0f06 0xcd4418802109ca 0x144115822d0062))) (q (q (w 0x19d456140dd8066 0x15bc5a18a450822 0x1bcc4a387770ada 0x35da090c6a90dea) (w 0x17c40be88830592 0x21844438afb16ca 0x1db4039415f910a 0xbec590810f09d6)) (q (w 0x1a2c2e78a3b04b6 0x15b43bc89470d12 0x57c1888675187a 0x1aa42b68779128e) (w 0x8ac11683351062 0x30f402882a70242 0x84019803101ba 0x181415f8c2e8403)))) (q (q (q (w 0xa9c09082011686 0xcc02888310042 0x48601880dd187a 0x15bc30284171169) (w 0x6144af42018ada 0xa1633a88130a66 0x208417c82c900e5 0x27c0f38bd9021e)) (q (w 0xc4433a8689050a 0x241c470894702be 0x370410087830ef2 0x8406e8c3d0242) (w 0x8b401883351062 0x1ce01980510456 0x3bc0a6800507c1 0x96c13082fb05ee))) (q (q (w 0xa9c1a282251aba 0x315c64340dd8456 0x34ac31a865f1182 0x5340878a8709d6) (w 0xb24671824105f2 0x233470882731642 0x1dec45b80dd0f3e 0x156c61e8c6f0ada)) (q (w 0x20c401980730aae 0x843548031066a 0xc6028822b045a 0xce104820f0fe9) (w 0xcc3ed82070fad 0x1ce24381870067 0xc601080510062 0x14610a8909170d))))) (q (q (q (q (w 0x322446740dd8062 0xc94613825f06ae 0x37045c38abd068a 0x1564010821501ba) (w 0x376018855f0aba 0xd14308821b0871 0xb7c1a8833504f2 0x35241cd8beb09c2)) (q (w 0x18d42e7866d0cd6 0x2264090c6890d16 0x1aa42b68779128e 0x30f42af855d0042) (w 0xc42ac835701ba 0x17c43e0812082bf 0xd5c0af8c771a7e 0x157c2ae80210d52))) (q (q (w 0xc42ac80dd187a 0x36cc3b3412197aa 0xb0c118415f919a 0xd3c1a880c4850b) (w 0x163c32e84630556 0x37ec1738beb0c5e 0x1aa411782df12fa 0x2ae42af855d0ab2)) (q (w 0x104469488ce818b 0x9e41408af30b96 0xd5c0af80c5066a 0x484637855f0d52) (w 0x37461e855d0042 0x57a062c0310ab2 0x2f54062412184e6 0x218404887e4818b)))) (q (q (q (w 0x22643d0881a82bf 0x2f3454b428d90aa 0xafe2ae8559168a 0x1f940af829b0521) (w 0xabc1468dc11102 0xbec17c8233051b 0x9e41a281f10436 0x156455c82bf0462)) (q (w 0x1dfc43242bf8abe 0x169c1a282951126 0xb9c652866b03e2 0x37042ac80dd187a) (w 0xbe21a5c0310abe 0xd140f8821b051a 0x8c463e82790466 0x1c3436882bf0696))) (q (q (w 0x37461e856d0f06 0xc42ac855f018a 0x1de44a38688851b 0x19b458e8635057f) (w 0xa3425b8c771a7e 0x30f42ae802106ae 0x157c062855901ba 0xc8c648428d8062)) (q (w 0x2f54146434b83e2 0x37041ab88cc851b 0x30f4146855d18de 0xc42af855901ba) (w 0x3165ea8021018a 0xbec17c82c91529 0x4141a281f10696 0x4820f8c22d057a))))))) (q (q (q (q (q (q (w 0xcd40f88c6f108e 0x30f4062822d0456 0x15742ac802101ba 0x2192062c0310abe) (w 0xaac6e0889313f6 0xd146538c3d052a 0x7fc2af8021170e 0xc42ac8357018a)) (q (w 0x205c04e886e81bb 0x30f42ae885110c2 0x2762af8dc10ab2 0x4863fd820b1025) (w 0xfa442b8b751039 0x15ac04e812113ca 0x239449387770522 0x370411986a70da6))) (q (q (w 0xcd4155897d05ce 0x9e456c8ca7187a 0x7fc2af8345052a 0x31bc2ac8357018a) (w 0xc42ae802101ba 0x1ffc28a880a813b 0x1f2206ecdc7041e 0x82c40e428d8822)) (q (w 0x2f5404e42bd900a 0x32241ab87c8813b 0x97c1928dc1184e 0xd1465380dd054e) (w 0x3140ff809d157a 0xc42ac855d0abe 0x2f5466580318042 0x221c5d98882813b)))) (q (q (q (w 0x383c43c40c5910a 0x168c42940dd8fde 0x95c12f835506b2 0x83c048834512e2) (w 0xcd43ef84c1042a 0xce43fc884d109e 0xf86115822d199a 0x1a8c1a5846110c9)) (q (w 0x30f42b687770e9e 0x329c0f88c6f0ab2 0x15742af83e1064a 0x333404e8abd0d52) (w 0x21e21a5c0210062 0x219220dc87b12da 0xd542d18987161a 0x43c20d8c47147e))) (q (q (w 0x97c61382fb1642 0xd2c1a282a704ae 0x329c2b68779128e 0x7c41928c6f187a) (w 0x157c04e8abd07c2 0x1a7c66685590aba 0xc601086a90062 0x13842e78ceb13c5)) (q (w 0x19bc31a84850d0e 0x290204ec5b51a92 0xc20f8c515143e 0x2a3411840318116) (w 0x16d459e408b9886 0xa7c1508c268697 0x2640c68d3c87c3 0x3502219c4210126))))) (q (q (q (q (w 0x10e60ab848f170e 0x33343ed87930fbd 0x20343c9881088c3 0x1e4c42b4471999a) (w 0x8845418ccd1066 0x106420b846108e2 0x10e62b885230872 0x33344148b8716f5)) (q (w 0x36c4418446182ae 0x1e0c4708ccd08c2 0x2aea21cc43908c3 0x11c63e78ac11262) (w 0x17ac23844858232 0x204440e81190cee 0x33345e08b87101a 0x10e629184390a1e))) (q (q (w 0x1f3c4ce893111d5 0x25fc1aa8ba68923 0x129666687e9011a 0xd82274c2211505) (w 0x10c43f4450b96ce 0x14ce10388308a33 0x11842b644398872 0x88450444618872)) (q (w 0x17d428c840c8ac3 0x17167178b848a33 0x1d7c24c83550a32 0x214046856d0eee) (w 0x2384666811903ce 0x118421c856d0f06 0x17f432f44399062 0x11863e788b70f9a)))) (q (q (q (w 0x32aa21cc5330871 0x1a5c4bf889f118e 0x1466103886d013e 0x124646784110921) (w 0x218221cc4391131 0x385a0f8c84d03e2 0x309c6b645338872 0x24322fecccd1816)) (q (w 0x226a2ffc647146a 0x130410388690d2e 0x191c67685fe8c33 0x25741cd8c688cbb) (w 0x1382343c6ab02e2 0x5c44ae8bc70b8e 0x281a351c57b0d1b 0xbe40a6800901da))) (q (q (w 0x7c2362c2c919c6 0x10e428c8357181e 0x13041038ccd0062 0x304c56046d78232) (w 0x215a37ecccd181e 0x19ec34bc84d0d2e 0xccc32e86190dfa 0x333436b80f91b82)) (q (w 0x1304247820702ae 0x1cec04e467b8232 0x12443cf8e191132 0x2765eb848f0bee) (w 0xf644668533110d 0x2f5c04e8d090e23 0x333401886870872 0x464260820702ae)))))) (q (q (q (q (q (w 0x333404e46878cf6 0x19ec08c820702ae 0x27601884c10872 0x21f444685330ec1) (w 0x10e408c82071122 0x1c42299c0310982 0xd5c04e85330bde 0x81c66680310872)) (q (w 0x121204ec6870982 0x1e3c242c8cd0a1e 0x14ce26082070f3e 0x125a3aec79f0921) (w 0xf1421081830a4a 0x233c42888811262 0xf6456088cd0f9e 0x14cc06a875d0bca))) (q (q (w 0x1a1c04e867f01f2 0x81c66680310cf6 0x109a04ec1190982 0x21fc44b885511da) (w 0x1c42292c5eb1132 0x10e41ab8207199a 0xf9429280310982 0x333401884390dae)) (q (w 0x27408c84c1040e 0x333446385aa813b 0x10e601884c1040e 0x121626082070909) (w 0x2722d5c35912fd 0x11d457b409d96d2 0x10841e288b70cf7 0x23343e785a917fe)))) (q (q (q (w 0x282c3f246879a16 0x2341aa840d0862 0x1d7c0f38499010a 0x33343c1877711c2) (w 0x34a43c784848daf 0x1e3c68484848e23 0xc42998031118e 0x129405c84268a67)) (q (w 0x342443f889710aa 0x12442b884110afa 0xc42fd85f50dae 0x464260820702ae) (w 0x333429980d507ca 0x2765ea809c884f 0x13040188dad0a31 0x4641038273181e))) (q (q (w 0x37043398484894b 0x1cbc24246198c32 0x1b5e08c8207181e 0x21a4446809f0b55) (w 0x186446386d70ce6 0x130410380310a32 0x18666c388988b57 0x1d82397c79f090a)) (q (w 0x1d7643f88951c32 0x227c4408d7d1135 0x231c71786d68ecf 0x1b5e01884c10a32) (w 0x370424286770d2d 0x81c01885190dae 0x38bc44c46978982 0x2f043cf84850daf))))) (q (q (q (q (w 0x1a5e66680310d2e 0x130401881f10a31 0x4641038357181e 0x214421988808a33) (w 0x23344ce88cf110e 0x81c3cf83d91582 0x1a5c1ab81190982 0x14942484433999a)) (q (w 0x10cc15385f517a2 0x1a5c1ab8c0f0a32 0x13041038ccd0062 0x532219c09d0232) (w 0xbe4319823f08be 0x2c9c4bf449185ee 0x33342f98865013e 0x146421c85f88a33))) (q (q (w 0xc435584c1040e 0x15b428786928873 0x1d7c49187770bc2 0x195450e849702fa) (w 0x26145d445198882 0x146431586910a4b 0x1244165868d0666 0x10e42fb85f50af6)) (q (w 0x81c0ab8ccd090a 0x8ac08c84c1091e 0xc435585e5013a 0xccc0b5409d8866) (w 0xc435585e5013a 0x10cc1038157199a 0x218469483d8813b 0xc438880d5181e)))) (q (q (q (w 0x109a0b5c119040e 0x10cc04e816b01f2 0xccc40b416b999a 0xf6456088510306) (w 0x14cc06a816b0f3e 0x81c6668433013a 0x55c362409d8232 0x12920b5c09d091e)) (q (w 0x2f0439744278b56 0xc40b584270eba 0x4642608207199a 0x205204ec09d064e) (w 0x21ec427804d065e 0x199c5a341198462 0x2dfc5bb8a7706a6 0x28041a88a3682d7))) (q (q (w 0xcbc112816b0cb2 0x26f422c82311412 0x29ec15782c30232 0x2fb2213c8c70af6) (w 0x10ce17d84b5005a 0x143c0f188c30401 0x18ca21cc50302fa 0x1122242c2f70b32)) (q (w 0x164449244918b16 0x166c25a44a58cde 0x129c2d0451985f6 0x129433382f30a67) (w 0x11642428491137a 0x10e621c850c894b 0x17f411084830a79 0x165c50a459b896e))))))))) (q (q (q (q (q (q (q (q (w 0x28dc2cd892506d2 0x282421c83b100d2 0x1214161823117ce 0x2afc28c810f094a) (w 0x1aac2fc887308b2 0x304a2cdcccd0062 0x16ae0f381e3013e 0x81c04e84270b35)) (q (w 0x233a213c03102ae 0x31bc33b859b882e 0x21ec427885f10ea 0x141c22c88728cab) (w 0xd1419a81cb03aa 0x1a36115822d054e 0x304a349c09d10e5 0x78c04f8c0b030e))) (q (q (w 0x8043c188e103ce 0x2f9c03485070a1e 0x121408784a50872 0x1aac2fc8abf0a32) (w 0x1a4c0188ccd08b2 0x55c01884270d1a 0x32a213c09d040e 0x1740318047053e)) (q (w 0x6e464282251152 0x11644f48503039a 0x2ddc634866f13ea 0x8c450482cb16fe) (w 0x1aac5f8845917de 0x24941fe8502839b 0x1a3622c8bc70fa2 0x15ec34681cd1539)))) (q (q (q (w 0x73622c86ab18c2 0x11644f481d10a05 0x2a745bf89cf13ea 0x1aac630857b0d1a) (w 0x26145f3468d88b2 0x21cc34681cc8d27 0x2740ab8031084e 0x19ac26a85c8839b)) (q (w 0x29045d044278cda 0x1a363c188e10e96 0x1a5e14f827f0195 0x1a5c388c32f0449) (w 0x12cc45c82311412 0x32b417d802d003e 0x1a34100401f8292 0xeea346cccd187a))) (q (q (w 0xbec1f1824b000a 0x128462d860b0a72 0x19ac197827f0502 0x22c53d8c730cda) (w 0xeee22e86ab118e 0xbdc53485930cdd 0x164c17d460b85f2 0x31cc336866b0942)) (q (w 0x1aac1dd85f90c16 0xcbc0b582248777 0x310c045862b1412 0x22e3558157118e) (w 0x5ae3378591095d 0x18ac0b586670a65 0x146424282f30922 0x1aac1dd808b0bf2))))) (q (q (q (q (w 0x20446cc88508117 0x242c68a86f510ba 0x1d22248c357199a 0x1d5c03688610746) (w 0x6ec2488085013e 0xcbc13f8277187a 0x2c17d810f0462 0xabc161801f0496)) (q (w 0x115422e844114f6 0x221c6188b948377 0x12464bc8d371b8e 0x1bcc3bb8a5d112d) (w 0x6544894533987a 0x14cc09b874b1742 0x81c0ab8ccd187a 0x36a4640413786ae))) (q (q (w 0x2e622c8c2f70b32 0x110409b85910586 0x73404e88730116 0x55c0dd80310d56) (w 0x81c04e88730116 0x1a3209bc031039a 0x43c1618231065e 0x22c0ab8519090a)) (q (w 0x734103809d10e6 0xc435585f3026e 0xd3c5e38a768377 0x4dc0dd857b153a) (w 0x2740e688730116 0x2314248408b8062 0x7c209bcccd1816 0x18c20ddc86d0c0a)))) (q (q (q (w 0x2b720f8c66b0b1e 0x199c2ce458f8e22 0x61c2fe4591895e 0x182e54489cf096e) (w 0x182c09b81870d19 0xbec0878031118e 0x61c09b460b8482 0x310c319468d939e)) (q (w 0x253425b84a10bfa 0xc4355822b05ee 0x29a43364711821e 0x170c131472f98e6) (w 0x12bc25b85fd054e 0x1cbc5bf83750086 0x43c0a4871105e6 0x31cc33547118062))) (q (q (w 0xbec219825b0e93 0x273c0c3871105f2 0x3202305c60b0062 0x5644e747118af6) (w 0x43c3464159854a 0xf4c683468d8c16 0xfc45ed43b5876a 0x1b41d183b5184e)) (q (w 0x1d3c148829304ca 0x12443c187770e1a 0x74c0e58c0b0166 0x1aac1a281590bca) (w 0x95c0058ccd139e 0xb2c119825b047e 0xc434682f905f6 0x55c439808b0c16)))))) (q (q (q (q (q (w 0x22e0e6809d040e 0x15b46e38e171b01 0x2343f443b58ae2 0x1e0c47081e70c17) (w 0x654443468d876a 0x78c344874b90ba 0x1e0c3bc88e1128e 0x1a342b08c3d0ada)) (q (w 0x2dfc634866f096e 0xb0c118872f0c6a 0x31843558a7b084e 0xc408783571782) (w 0x34443464757999a 0x1524617475d840e 0x30f429988cd0e72 0xb0c3ae82310ac2))) (q (q (w 0x2f0463088af14f6 0xd5c1038157199a 0x14ce0458031039a 0x232c49083d30c21) (w 0x14ca308c4310556 0x22c43982070eae 0x14ce087809d039a 0x30c445a85d90fdd)) (q (w 0x1d5e0ab8a45099a 0x31cc5e08427003d 0x31841258aaf0e1e 0x7e17c82c305f6) (w 0x7a213cb930965 0x55c01888730a66 0xed200fc08b013a 0x33346a945338eae)))) (q (q (q (w 0x81c299878311c2 0x2f24259470f839a 0x10be1fc842f0856 0x25342bd84a10c65) (w 0x1d5e11582f70482 0x1d7615385f517a1 0x100c0e981cb00d9 0x1aac1a2800b07fa)) (q (w 0x12dc33784af04be 0x1d5c397875d0d1a 0x43c115803104d6 0x2f021fec1410292) (w 0x6543ef468d8062 0x79c0f1808d0fca 0x14cc3c188e10e5f 0x43c43983fd0d1a))) (q (q (w 0x73404e8207199a 0x7c0ac89cf0116 0x1f8c64488ec87fb 0x14ce437887b109e) (w 0x1aac25a840300d9 0x314c2688c73075e 0x1d5e115875d129a 0x1c3c3aec5f50f95)) (q (w 0x74c0e585330eae 0x8fc12b800b068a 0xbec165824104b6 0x56413583fd05f2) (w 0x2740ab8031139e 0x7c115808b039a 0x8b466882f6803f 0x73616482f88117))))) (q (q (q (q (w 0x28a4362845914d1 0x334c17c857b0cde 0x2f5417b824104b6 0x55c00f82c90642) (w 0x2eb4173866a803f 0x224c5a0881a83a7 0xff65c3889910ca 0x14ce51283b11445)) (q (w 0x2282362c2df05a5 0x13346188c2f158a 0x1ddc2b68739148a 0x1bcc3948973128e) (w 0x27c61e81e70dea 0x333409b81bb09d2 0x16aa09bc20702ae 0xc446341bb999a))) (q (q (w 0x1c3e3c786fc8b57 0x43c1038ccd07f9 0xc453d85ab18c2 0x14160d3850487fb) (w 0x3bc179897d05a5 0x2eb21fec01f07fa 0x1c36247579982 0x1aaa1a3c3470d8b)) (q (w 0xd1c171877f8b26 0xc417c82fb0eae 0x23845c3890a85c7 0x55c60584910f06) (w 0x3cc4d34347840e 0xb4c08c800908b6 0xb8c0188347194a 0xbe41578207013a)))) (q (q (q (w 0x183a1a3c01f07fa 0x92c25a85190b2a 0xcd400380f70502 0x13a416f82d30232) (w 0xabc34683470556 0xff401882f905f6 0x466103809d003e 0x216c452804d1041)) (q (w 0x21d41b5886e8923 0x1a5a1b5c87b18de 0x138c1a88231086e 0x12d42588a3d11f2) (w 0xb4c00480f7016e 0x27fc44d40b785f2 0x105c64c4437913e 0x2da307c56d0ae2))) (q (q (w 0xc417d8245194a 0xb8c08c879f0caa 0x81c04e801f07fa 0xd1e1a38ccd02ae) (w 0x17dc213c36d084d 0x21cc2be8031068e 0x7c1fe82e30232 0x1b141254119813a)) (q (w 0xff408c82f905f6 0x350c4904119803e 0x23546358a9b163e 0x17341b68b611726) (w 0xa4c02b81e485c7 0x239437f86fb0e1a 0xb44b543478126 0x37921feca8705f6))))))) (q (q (q (q (q (q (w 0xf4c28445cd845a 0x104430a85e30cab 0x4dc37987770ae2 0x4de1038ccd03ce) (w 0x263442f8419119d 0x25ac54384330fc6 0xc46058137021e 0x2c1c04e8207199a)) (q (w 0x72c0ac85cd0456 0x273c153834503aa 0x31f412d8bad047e 0x1d7400f8119045a) (w 0x8ac1168c7d04b6 0x4de08c82a7003e 0x241c3f4853b1125 0x33340ac81cb91ca))) (q (q (w 0x4dc4578b07040e 0x4de08c801f0b9a 0x133463e825b1355 0x4641168137096e) (w 0xc8c6f94119803e 0x21ac3398c0e826f 0x2a0acc8a51142 0x105c6b641d5836e)) (q (w 0x1a3643a885f013e 0x1aac19085931759 0x1b166cb82f70d2f 0x4623abc47f0cd9) (w 0x10dc44e475d97aa 0x1e2e2fc86aa886f 0x17241a7839b1661 0x1e4e53d82c1175a)))) (q (q (q (w 0x23443f58c411181 0x8b467a479b8fde 0x18541d885e28f77 0x8fc12d82c70016) (w 0x5f417d82f90a12 0x27c60781e5021e 0x143c64c8c3d0df6 0x233c46688e50822)) (q (w 0xa9c192822b0062 0x18645e087c19a52 0x23323e4cccd0062 0x33341928c0f1932) (w 0x43c3cf861918c2 0x1f4611580311922 0x14241ea83b30101 0x10442878c3d0196))) (q (q (w 0x267446788cd010a 0x89435585f90c32 0xbdc192831d021e 0x2a541a2826105f6) (w 0x33340188105175a 0x1f44457822b045a 0xc43c547fd8f92 0x1d743e487d10f17)) (q (w 0x20ae00f82070232 0x2c040801d0195 0x142454383b3075a 0xa941928c3d0a0e) (w 0x5f4042808d0f36 0x8ac0878ac1133a 0x233428788cf0822 0xc430c86d30f66))))) (q (q (q (q (w 0x1c1461e4847915e 0xb1c0058325063a 0x211c17d82f9047e 0x20ac30c88cd0a1e) (w 0xc43e888af0ffa 0x4643ae87c9199a 0x1c160ab8207003e 0x1cd23e4c57d17f5)) (q (w 0xfd41f983bf00b2 0x4540f284b306aa 0x56404f810f0222 0x131c25b82070c0a) (w 0x17bc0ab8c6f0996 0x142202cc4cd111e 0x30c40d087511616 0x143c28a8c4f0df2))) (q (q (w 0x291418783d103ce 0x31820acc417013e 0xdb425941a18062 0x17d42e78904877f) (w 0x1efc62780590d16 0x1b4c19286fb0ea6 0x22cc1a285ef11ca 0x231c3dd82a7148a)) (q (w 0x55c66680310c32 0x1c142668119003e 0x1f2443540598eba 0x43c0a485eb02b2) (w 0x2a246488c6f113a 0x56611584b70482 0x9cc36987bf18e9 0xc7423f8c8d0a0e)))) (q (q (q (w 0x195c17b83250d7e 0xc43368a950c6a 0x225c457822d096e 0x13343ae805902b2) (w 0xc400f81190e0a 0x7e1038157199a 0x11640058533146d 0x260443981490282)) (q (w 0x1ddc2b6850f0dfa 0x333408781bb0de6 0x4666668dbc80b3 0x21cc0acc4590865) (w 0xccc02c81191302 0x1aac2fa85f30bca 0x26ba02cc3270062 0xcb416943f58da6))) (q (q (w 0x1bf2302c0ef0a67 0xa9c12d84090666 0x18146848a7b05ee 0x1816208878f021e) (w 0xccc283843314b1 0x92c153825b0812 0xb4c0038a8701e6 0xbe417d82af065a)) (q (w 0x143c36884110c0a 0x342446686ff119e 0xc4666878f0b56 0x81c04e801f00b2) (w 0x3e4688801f064e 0x12945344059803e 0x162c32e82fb0c56 0x5c44ae85bd0b26)))))) (q (q (q (q (q (w 0x1a45f344098c8e 0x116424284390a0e 0x204a21cc149021e 0x238c20b88610eda) (w 0x15b42b8850f0872 0xccc0dd86f30eee 0x3184666810f0d1a 0x6ee01886ab0812)) (q (w 0xb0c21cc2411691 0x55c0dd82f905f6 0x7c02c809d040e 0x191c50086928377) (w 0x121622c8bef137a 0x191c4ae8a690c55 0x20643b6887c894b 0x2ffc2d4867a8c0b))) (q (q (w 0x238c3d9841d0842 0x181446686d3119e 0x2604252833309d6 0x15ec4398149090a) (w 0x185c33f8ccd0f16 0x43c01886ab0bca 0x7c02c809d040e 0x1642fc44858376)) (q (w 0x6ec252c0310d56 0x12c467384b48cf7 0x116457c86470d1b 0x1a4e2bd8873137a) (w 0x27c235fc64718a5 0x138c45c834d0772 0x1c16002836f17c2 0x1841a98363080d)))) (q (q (q (w 0x10bc05180cb00f2 0x1e4199822480f3 0x92c12c8257068a 0x2be435f87050016) (w 0x19ec2bd869310e6 0x55c17c82fb0596 0xc43558059013a 0x1e624281bb003e)) (q (w 0x37320ddc8fb05f5 0x7c03c84cd096e 0x3704199870e80f3 0x16400f8207021e) (w 0x1d22112c1a100f2 0x21cc35585190b26 0xbec17c809d0062 0x3dc299442f844a))) (q (q (w 0x8c405b858e890b 0xbec12285cd065a 0x89403c8157085e 0x164018801f10e6) (w 0x2de0188c61013a 0x92c53d800705a5 0x19b43298c7d04b6 0x2dc25242258cde)) (q (w 0x101c1d784d0885f 0x2674208800b010a 0x5240a084a7119e 0x1e3c11288af021e) (w 0x45404c899c894b 0x1884236873f0d8e 0x1e9c4718421112a 0x298c46788cd068e))))) (q (q (q (q (w 0x34c07989230666 0x18d432983bd05a6 0xabc1198c5309a2 0x21cc25282f905f6) (w 0x22bc10382250f1e 0x5f44b3850881a7 0x43c0a481411582 0x2a1c5b941418f1e)) (q (w 0x5040a4c2f90a66 0x2f0c66e88108283 0x10845ff84750e7e 0x26427588e30c0a) (w 0xf14560899d0666 0xd1e45788cf119a 0x2812252cc3310a1 0x92c1b183510456))) (q (q (w 0x2abc25884b50d1a 0x43c17c82fb090a 0x23342878141068e 0x22bc018878f10e6) (w 0x34e103815701a6 0x12dc2668225112d 0x1e405b842f01a6 0x16400f809d199a)) (q (w 0x7e418801f064e 0xa9c02cc5b90f95 0x11842b540798456 0x29ea04ec8e5120e) (w 0x1eec09b40b7850a 0xa1600f880281a7 0x60c0468a790a75 0x10be42a881b0fd2)))) (q (q (q (w 0x1e0c17c88e107dd 0x148c026856d055e 0x215444c8b871036 0x11863bf866a87df) (w 0x2832242c64b12fa 0x31842d0802b094e 0xbec17b866b0c4a 0x13ae1208a890b7a)) (q (w 0xcd228ccb871c3d 0xd1413c8b87090a 0x17f2242c4eb03fe 0xd1415382a518c2) (w 0x43c4018335043e 0x8b4115824105f6 0xfbe018801f07de 0x206c5c382a50fd1))) (q (q (w 0x7fc1018209068a 0x13fc3f443ef87de 0x215c026881c8b1f 0x37d411845fd913e) (w 0x1343ec460590e6 0x35241738bac8ca7 0xad4114467b8b6a 0x34cc391830b044e)) (q (w 0x1e9c32f85ad0b5e 0x1b4c531809d0f66 0x20242f5863713fe 0x1fe44058805100e) (w 0x4ec647409d960e 0xd1413c8d56844f 0xb840bb42298446 0x2642170c2d3008a)))))))) (q (q (q (q (w 0x333c25881750902 0x318437e430b8276 0x30f441e45ad8062 0x358a349c79f0dae) (w 0x1b5c35585ad0b26 0x2a245c3866f0f3e 0x12142d583ef096e 0x302c6a544858062)) (q (w 0x268c022897b02ee 0x9142c98595091a 0x14641738c7d0cae 0x19b43cf86d70062) (w 0x2a24401866f0b76 0x7c2d583ef096e 0x2e1c1148485199a 0x7c544866d1006))) (q (q (w 0x13e2114c3ef096e 0x89c1b4821f008a 0xbec25984550482 0x21cc09d8b2d0962) (w 0x12dc44b84bf1006 0x225c25f8604808b 0x4ec1b942278ac2 0x88c25b82271672)) (q (w 0xc2e1858372844f 0x1141428223044e 0xfbc25b801f0062 0x3dc17040458452) (w 0x2cb425984b106d2 0x12fc439813b199e 0x173425b88971006 0xc2c2e68b86844f)))) (q (q (q (w 0x11411388030446 0xc41f784b70452 0x2a5463e401f803e 0x109414d8c54808b) (w 0x3dc4b542278b52 0x12cc25882fb005a 0x92a016c13b199e 0x12d417d822986de)) (q (w 0x13e2170c13b0866 0x12c417d845504b2 0x32a463e430b8276 0x89c449436f94f6) (w 0x82468b43738fd2 0x43c47286fb0fd2 0x1b5c1a2825705f6 0x65c5c3821f1a12))) (q (q (w 0x65e142801f199a 0x214c448804d1031 0xb84639866c87df 0x304a170ca7b09b2) (w 0x23457081e51782 0x1bec35280310fd2 0x121666688e50ea6 0x31cc1a6853d0a49)) (w 0x19bc33685c90c92 0x48d8596 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12470512453668838203399),(1,220453289410566),(11,2596433186307452462687031917133856),(15,623991602128927444405769191455),(16,14966530142),(22,599232500440079158685258408089),(23,95),(24,122607828467806),(25,86871620321313),(26,1188999232510689289),(34,623997044361407791257596911796),(36,100616455315609),(38,4611951758295341195293),(40,16174538909),(44,76171219038348882730123433),(55,85837127731335800146763787),(57,92919336992801),(60,1135039613222314153),(63,544755278406032920444406988938),(65,302207133701984164160302314837997052346507),(67,132503232053405),(69,9298276039460147052713),(78,23021416409799550551224125393624241465843775881240),(89,113260302041231),(90,963870386419859607),(91,1094501165570556072),(95,5030567482308971018499910290899006),(96,16913399937),(98,874061839212789247239491633215),(105,76171514204273961774571703),(106,133055538217083),(109,8781623074816718921863),(110,827018908129916254040988958799),(112,34456525915544701768908806),(115,2810220600318435580413683491466361384051654688),(124,16980582641),(125,2072634),(130,9298280512273448837289),(140,510087517066062512726083485790),(143,1751930493697449994),(144,927827295346475041),(145,16980516984),(146,265742618007527463),(150,102816619372691),(155,126456388051112),(160,1551066593535939970915021283511492326691344101919416385567),(164,626470808081834385218095997078),(167,1085485721589465289),(169,12765709898993713274909),(172,601708380518663430035280945302),(173,589384679741348435351477003970130569469966),(175,981897978128842767),(181,75264450855131473501675730),(184,139104933011688),(195,11342684305),(203,623978001602663724844856360991),(208,1040445325658030174),(221,8523395679932774801558),(222,5030636811788055126606656084033682),(227,7140022271285145504595350892314641),(229,4868134870297842819936271940960288),(230,133603213631638),(233,138555177189608),(234,986391133134405766),(236,14832279698),(240,51513710396731341901845294067480780827),(248,75264635376620353525006503),(250,132503232151712),(256,7140022271288023457899419649409056),(267,999886538719502471),(274,76473745659171570814763191),(275,13577380165530571038737),(276,8486470661639087915175),(292,1040449725315334286),(297,981870484633411611),(312,37783396492999083203731473),(313,138554707230843),(318,16174768288),(322,824245603428991070),(326,517497626549017624668787114046),(334,75264192600716641060970665),(342,38689869474252726804602906),(347,106390195037557475152355401),(350,1080949682677350433),(351,13023977845518911832156),(368,616563660990069962991098724505),(369,337600322000811083619728704477560063721623),(373,8658059376),(384,1842038771873669164),(386,1751932692720738310),(388,139104395452569),(389,601705962445645239899238138009),(392,5801393130689613225708248637898783),(393,9664323599),(394,8458542304514384256671869020102687),(404,1139513522008572042),(411,102266796490815),(413,10551947470165694996494),(419,189339732045076989234142446251078547245026009308979222),(421,1121528813870252177),(427,138553096355963),(430,309521584070549423609587408922),(431,25995004526041467670028294),(434,1040448076048335047),(437,5111781310923299416598834049433632),(439,8929260061856581976232),(441,13577884581334227034215),(452,131955422773392),(454,8781636581217151434894),(456,1094502817254269082),(463,70427603630808318149271692),(467,8322482288),(474,7140032174808780426770590852644896),(477,343046003006850021636814576468979541794984),(479,8523395679932774998166),(484,6752323570481449058448),(485,4575283473772280610860),(488,279802862029813613932935634966),(492,2596420804489171058138181305360409),(493,102262299353139),(496,113261577347153),(503,623991299897350912766975934495),(506,2596450523211064242517116386263096),(510,73148498539327906729353366),(511,64684246689392452439261318),(515,936862535504150670),(516,76473745663680119251067032),(525,7707939646129764596837886091558998),(531,5030631864864080928438935612940438),(535,3772914467096966631174013559504927),(537,69521425950599287018021014),(538,75264524673627465488638097),(539,41875712504042074306602112271711191096),(540,1139537711600140455),(541,959381633421082768),(542,1585329197416046624),(545,136905507012789),(548,1121529913449144499),(550,2596433188725377888878287762219037),(551,34457559077345613054541842),(560,1121530463137808551),(568,20280788598046739904022695497981390370740700962838),(572,126038301770315034654367770),(578,22015942630713136556851336549370936440333445816351),(579,86871888822305),(582,1544941851312788530860029586263886340887569811077409783964),(584,623996740063539188493866762271),(585,21925089426084952954331023772679924558785845846078),(594,981886983817895994),(615,36271058496239748084465688),(616,136903762043084),(623,132503701979296),(627,2072604),(628,16174522513),(629,9187573050425300410537),(631,2596450519885927884210384700440602),(632,2031745),(639,16174489745),(642,67103500542408132071235723),(645,30830707804499984368852998),(659,139103053766856),(660,121510733349021),(662,8523395679932774604935),(664,139103053611165),(665,1139543759115411602),(668,138553297944732),(669,12987016786332369551377),(676,10551960980964509982742),(677,1056880),(678,10551929453568162258958),(688,11611119761),(697,316949526353262665233160552486),(699,1531932),(708,837755296490463263),(711,16174489616),(712,5050926653868125452665631855493318),(717,2596450520793212558248562624282656),(725,1085494516071268446),(729,13824679951),(731,1085494518957662409),(736,547208187491866751266097446944),(738,4868238857261253400285112175149088),(741,74962293209714411527602344),(742,1089998115900416169),(744,111225898334040836929290317),(748,106390084321064235808587793),(750,9335174031211019157681),(766,623994322211899954837470838815),(767,1139547611231649960),(773,9663930383),(775,7140032164530623491715262508105760),(776,72846562322411868642730129),(780,16913416315),(781,14905523218638552064018),(782,767558189680284468151704805398),(783,9003105606937009897652),(785,2810185202643809740896536866445619652375068704),(796,7896026205551489368087),(800,129),(802,61479310125936853532365404653599686696),(808,1089984367171870735),(809,386280818198496530714157375504),(810,8744756611016581292186),(814,9335174031209273819288),(828,139103724560534),(829,1135044011537342695),(833,86745150432790953775980576),(835,1427416493033134056102657887377571191955374112),(838,74961592138866218084008086),(839,9150566947541339070491),(841,343044507118205373090776787225399370448927),(843,76171514204268463679561895),(846,11437499272096421175334),(849,76473745663675170307776664),(850,86871888756769),(851,15643415502335595233342),(860,213856219643910),(861,589328980125787104889837568134),(862,216055242899462),(863,9335174031211019157671),(864,213308745809960),(865,220457719136328),(866,623997044361367254462971175080),(867,224851335921670),(868,224853617901608),(869,3449143),(870,3481969),(871,316949526353262681727982616608),(872,3547451),(873,15237587132713985097790),(875,16912957563),(876,69521425950599287017750671),(877,3481873),(878,837748699420680207),(880,3350805),(882,3449113),(883,3514649),(884,3547417),(885,3416349),(887,12765570287405265018909),(888,3547421),(889,3383583),(893,3514655),(895,15938563407514948059198),(896,4427475311459307946008),(897,3187043),(898,5030587292977447197806890323214471),(900,11179303436497883742270),(902,3547439),(904,9298276039463301185714),(905,3383607),(907,10589007610744807227424),(909,3547447),(911,8191286701821508403339),(914,3350841),(915,3383611),(916,3416379),(917,12483256435),(918,1414193508872806426),(919,5801308944721869864794706841690134),(920,10551929453568162258970),(921,3187015),(922,3099395317538511470598),(923,3219787),(924,1116994972370542650),(925,14056995496602202996768),(926,222656742391880),(927,224306009833544),(928,3318091),(930,1540278906819895321),(931,3099404326940615180298),(933,9298140900131283918875),(934,12987016785231180177425),(935,3383631),(937,3514703),(939,136903694917843),(940,3187027),(943,3383639),(944,2596433183889600823457773567344662),(945,3514711),(947,343044839871496550299524993729386017718294),(948,3383643),(949,2842911),(950,2596381189501108768187486969241622),(951,3514715),(952,15436726383),(953,62871706699349633019265160),(954,4612181464420083810336),(960,316949526353235657380768178207),(962,37782990556524928527761439),(965,8855473096556859621470),(966,3449191),(967,16241868923),(969,623997044361407791257664020648),(971,91277958128505568962674730),(973,62478827583202574600534130421159043088),(975,1966191),(976,94905288935628472513347613),(977,986376289995956366),(978,3383667),(979,3416435),(980,3449203),(981,12655015937498684211250),(983,963883575726448655),(984,8892402621749313249456),(986,316949224343168706955740381216),(987,14161502355),(990,316949224343168704206558650393),(992,23021338308181888661150777363344917425082723467295),(993,86441553801710807428620317),(998,2596457951153752797660602337820734),(999,15495841549745918820414),(1001,8855364945287301038094),(1002,133605831123122),(1019,963870386016215063),(1107,12322920481182758551622),(1108,14832836817),(1109,8781650092016033448017),(1110,8781650092016033931406),(1111,16108011631),(1112,91277957943850286786535441),(1113,1117019161626460249),(1114,1117024659184681049),(1115,3449209),(1117,119311441690777),(1118,316939249376847164780711198742),(1119,316949224343168704756180254752),(1123,16175128798),(1124,2596450523211285630467598665105464),(1126,316949526353262681728519487520),(1127,316949526353262679528959361056),(1129,1080950781651853342),(1131,136904768684149),(1132,12987052815129657344025),(1133,71939277598836844201033870),(1134,116562259992721),(1135,954876934080757899),(1136,3547423),(1137,1080983767806247005),(1138,15790989454925271646270),(1139,10589007626139178090558),(1140,2482463),(1142,37782400260718967667286033),(1143,12987016786332369494033),(1144,6235720160275852370055),(1145,1094477525801844870),(1146,968374535870169230),(1147,15385134060407697850418),(1149,8523395679932774670486),(1150,1288059732078305294),(1151,136904768675993),(1152,1139547611231568050),(1153,8191322730618527359118),(1155,3514721),(1156,16174620832),(1159,16980517024),(1160,15200693646216638922844),(1161,316949525689166382076667363354),(1163,2842939),(1164,2580767),(1165,1135009372759793820),(1166,1135009372759654556),(1167,37783101318056363772248104),(1168,1040449725382910154),(1169,1139531116141191322),(1171,3481903),(1172,932332543839166598),(1173,120407194820742),(1175,10588710352276196474902),(1176,3449175),(1177,2810143),(1178,232759326963731764560974307354),(1179,1139544862251253964),(1180,2547999),(1181,7896026205551691227270),(1182,316949526095008248201696641038),(1183,824246153252077704),(1184,9335052420824927125704),(1185,1117010367546597430),(1186,2892119),(1187,3416445),(1188,136905573982361),(1190,1121529912374952103),(1191,8191286716664982528139),(1192,842260551895761030),(1193,14020102025498824958044),(1194,213310893555784),(1195,1621356895795740712),(1196,8191075032089131950227),(1197,8191196629828960985235),(1198,139104933011672),(1200,102815008776326),(1201,8191340759860443791502),(1202,1818735),(1203,986402131471908998),(1204,1139547611231699122),(1205,73148498426729117535846534),(1207,2892111),(1209,3416411),(1210,9298280537558256320614),(1211,1139547611231748312),(1212,7140022261010161706786314013868064),(1214,12282405030),(1216,14631256187),(1217,12483543103),(1218,990912328639307915),(1219,8929260079443331440723),(1220,108203325476542386792874022),(1221,465561777557613557982161667958307903684622),(1223,4908892835657731691631724427624587),(1225,66196252509633430609363084),(1226,272375220170603189719636557838),(1227,74962293218737005958398120),(1228,16107036775),(1229,8486340030308973068315),(1230,2596450519885927753581254414614542),(1231,16644964481),(1233,131955691233424),(1234,8191070527389791625366),(1235,8191340772507981660298),(1236,1035947773277192231),(1238,113810124980367),(1240,8781695141207319634086),(1241,963870386017198219),(1242,118208171532426),(1243,1400970),(1244,102816283836554),(1245,102266796662930),(1247,1693419988129865753),(1248,7932942225441410891910),(1249,56523185727733165550878856),(1251,71939277558301695017074823),(1252,111830250549877308759097394),(1253,1135028616293875868),(1254,91282385702894018566160398),(1255,138550948733084),(1256,8191178614880360054922),(1257,132505379938511),(1258,113643749955257344559865881),(1259,932333094467453063),(1260,968387732693991562),(1261,9335169527061367455955),(1262,11812462745),(1263,1103514963975757970),(1264,8892330556458223648903),(1266,4501514511326464565310),(1267,102816283836459),(1268,1094495120404332698),(1269,1040449725315760270),(1270,599230082440861446846909923463),(1271,121510599164104),(1273,62871522033746114272919691),(1275,999919524135018579),(1276,8191322758109539254407),(1278,136903694622889),(1279,309521584070634995852476137528),(1280,16645005533),(1281,8191075032089131884683),(1284,1417376),(1287,71939277553793147855814795),(1288,8966117539351138853014),(1289,9187573055923462799573),(1291,999917328870744214),(1292,819734300642762767),(1293,8154384215269987958920),(1294,304559849242337851056201089046),(1296,9298262516566905512115),(1298,999919527894032538),(1301,12802616914984324284478),(1302,71939166918371302432096395),(1303,2596450519885927888721682251628570),(1304,4612181464419681255486),(1305,1071983718934585510),(1306,139104597278893),(1307,8191345281055680217292),(1308,9298280541963484373200),(1312,10551947470165694996502),(1313,27506272503543844001349638),(1314,1135043455740772441),(1316,86745150432799751211188272),(1317,86441664356061815668711446),(1318,515043509127709532471063355532),(1319,1040449725517127830),(1321,8781650092566124912779),(1322,215420307252143256309569151002),(1323,1657386792527921231),(1325,8892402627248079167657),(1327,11342708881),(1328,38690127728669758738284570),(1329,15348267597156242407486),(1330,2596457951153531364663126521020445),(1331,100616656593031),(1332,119861331779735),(1333,1139547611231740073),(1334,2596450519885927753596099096821786),(1335,2596450519885927753594450164989974),(1336,8191268687422998921355),(1337,999917878962176135),(1338,15975159621249294188566),(1341,126456119574696),(1342,86445796998760756906016830),(1343,9003105606939157643476),(1344,37481017459623294560436276),(1345,16174547089),(1346,316941063208415568323806494742),(1347,14161469587),(1348,136904701575337),(1351,71939646596776410427867342),(1352,1121530463808970968),(1353,1139547611231781084),(1354,76171514204273412018700455),(1356,12765561280205473407007),(1357,1040450275608510671),(1358,9298276039463033012434),(1359,7464233779847732961745848897241160),(1360,34457706651298202730954770),(1361,100616455315594),(1362,93694961032856553415655455),(1363,1076448282543308939),(1364,86441110967250403264249873),(1365,55499772053807330633323923470079885391),(1367,968389382498336903),(1368,11544125583),(1370,134156726722611),(1371,8781582533071002132619),(1372,133602944999571),(1374,11342700689),(1376,2596450519885927753581254414647318),(1379,824246153117778054),(1380,1089992620221554834),(1381,279807698323455451097475579921),(1382,91819019985034),(1383,977381735594729625),(1384,75264524673637914204618920),(1385,4132561611054912176172),(1386,8191075032088662122631),(1387,109411541598346),(1388,11544101021),(1389,10738704529),(1390,131952670933136),(1391,999917878961135639),(1392,12322920493827679182865),(1393,999917328870269063),(1394,12080971936),(1395,972895731106177177),(1396,73148203422957272563351750),(1397,316945898985494510084391436317),(1398,104579868620789547803574363),(1400,9187550532427432255689),(1404,1139544311555875029),(1406,98967926177959),(1407,116008611299462),(1408,98967926177937),(1409,16979853457),(1410,316950433490448330761012183072),(1411,138554706968699),(1412,83022926962826),(1415,8523395679932774531207),(1416,133053122240658),(1417,8929066404872709161106),(1418,2596381189803045075185964910067734),(1419,968358042658750598),(1420,599230082514666463382942113997),(1421,999899733328912531),(1424,133603213631654),(1426,127005875232903),(1427,126449676312647),(1428,55499650356856903830861492215396040783),(1429,9335038906177552973978),(1431,136903761952921),(1433,8966117539901095518355),(1434,13208918155969268596774),(1437,5111783788315420822729688700616904),(1442,136905506881717),(1444,16980017320),(1445,708130114515642441191771029529),(1446,9335174031209609765079),(1447,76473745663681218024734920),(1448,999917328870719511),(1451,8191340771957957787802),(1452,1121529911972421813),(1453,1094501165839081640),(1455,56831109160187045736330136470362963974),(1456,1044962122311327951),(1457,8191340768109532520602),(1458,1711436585998639196),(1460,2072744),(1461,995415378108162204),(1462,16979796113),(1463,4169450606598625550368),(1464,36272091640008665385730100),(1465,8191345281055679996051),(1466,316945898985499019732339613725),(1467,1121529913046393045),(1468,9298244511517264969931),(1470,8966117537701803770003),(1473,7933036814230610911367),(1475,1376413),(1476,8523413693780991590534),(1477,58491143595836943550005854830896799776),(1478,7379494858986439647366),(1479,599230082440861471039386992786),(1480,1040450275608486035),(1483,2596428236965589695763755963777041),(1485,103367400751576146292432918),(1486,8191178615430451511443),(1487,1135039057962598493),(1488,5801308950768048777652101677006910),(1489,16174710961),(1490,316949526353262665233898749978),(1495,37783433390980386567462929),(1496,8191286701821508370577),(1498,594278322209761808818948481174),(1499,104575551798932480008347677),(1500,116009685147786),(1501,1139532216458223815),(1502,9150404803113427607606),(1503,37783396470468990371889177),(1504,16175055055),(1505,1842004685268148230),(1506,284753715345052500817749450778),(1507,133605831155925),(1509,7626800102380126349793428614340686),(1510,981904030141407378),(1511,999920078253801619),(1512,9298280541963953766569),(1513,11812462737),(1514,1532072),(1515,16913219707),(1518,12617969311018801094687),(1519,136355885252795),(1521,302093943650383214771899449376),(1522,1135009372759728284),(1524,8966135548799832473746),(1525,76170812975765692351766684),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1530,8781690634857772138630),(1531,986376289995923603),(1532,968376734960574611),(1533,1040455773166624934),(1534,8191340745017036750987),(1535,302093943871829718097587798078),(1536,716156463526068362),(1537,968361341193699466),(1538,1080992015553134736),(1539,1049465171377447046),(1540,1035947225669755014),(1541,113260302041103),(1542,12215107647),(1543,316949525762899300878970511382),(1546,8855274911783164182555),(1547,106390195055571873393016861),(1548,1134992876326101023),(1549,291315936788457995589783104115104777764881),(1550,12550832296),(1551,12323460948324495581263),(1552,1491007),(1553,12359895041820655747104),(1554,995415378779332754),(1555,131955220938833),(1557,87421577379898),(1558,40213650099796456753179270524473327759),(1559,1116978479696125980),(1560,1117012564556595289),(1562,8191322730618527391891),(1563,87420973490319),(1564,14631010397),(1565,549707643727069530858540056710),(1566,138553096110173),(1567,133049296560245),(1569,16175194339),(1570,73146911988722732079726738),(1571,27808540869951695685419030),(1572,12550668433),(1573,10603716663),(1574,6530908598401405993108),(1576,549710667370013839713662861458),(1577,1121530463741853863),(1578,13577380161131920359472),(1582,1135026963468754974),(1583,15643401986588910796859),(1584,15503966415),(1585,1135009371282956318),(1586,1441825),(1587,16913465473),(1590,136349643120727),(1591,136353804386393),(1592,1089987120784113843),(1593,134704335896755),(1596,93694961032856553415557151),(1597,14362542169),(1598,1089973376687440038),(1600,9298276039463032750258),(1601,9298280541963953733801),(1603,9298276032309361516649),(1604,127557711364185),(1605,963849490866495503),(1606,9298158927726081425501),(1608,1040434330542112918),(1609,16443080872),(1610,12081045649),(1611,4908729400065646215993749942829087),(1612,1135020366264770638),(1613,119311374590104),(1614,11342651537),(1615,1135020365459718225),(1616,927827294809628700),(1617,16107307057),(1618,12282405014),(1619,85772108693537),(1621,9298194954321929101383),(1622,12282093703),(1623,8191178615430451536019),(1624,8191075032089131860107),(1625,8191178615430451380358),(1626,981863889845329936),(1627,113256610586695),(1628,15973703839),(1629,8781636581767243153550),(1630,9003105614086855344295),(1631,824246153117843594),(1633,8117553796213210497158),(1634,9150675058121249792105),(1635,136354877808745),(1637,1523775),(1638,1294399),(1639,118209782366361),(1642,1094501165839081649),(1643,842273747646120104),(1644,986403781008244890),(1645,8966117539351138852999),(1646,1841989291971141638),(1647,824256599686299783),(1648,65289927264465811426975880),(1649,133603213631623),(1650,1094495120403939478),(1653,16711819465),(1654,1121530462466654360),(1655,37783396492997436017180734),(1656,40378910957826702684415994767346221082),(1659,15973703895),(1660,316950433490448339557239455806),(1661,38690238436164597201985598),(1662,15973671119),(1663,9298280542513239851177),(1664,93695994050526330485137430),(1668,1884271),(1669,302093943650383212572876193824),(1670,5801308935653081399160779732934670),(1671,16711065705),(1673,85765866643483),(1676,711654509138894875),(1677,6862891406993494630427),(1679,1117019163639873575),(1680,1085495069049110694),(1681,1085494517682217105),(1682,8191075032088930541703),(1683,11812413585),(1684,1687663),(1686,9663946783),(1687,2892057),(1690,224308761436232),(1692,13208364209916567371831),(1693,842273747176325286),(1695,1135024764043100249),(1698,71939277607841844432085131),(1703,15973703887),(1704,10469253151),(1708,309521886228302905618987196433),(1710,132506722099345),(1711,1139512972521398418),(1717,111830139842387968592109618),(1721,837748699420696607),(1722,2231297807868969299809202593775630),(1724,8458366497383761163935109322858522),(1727,936862535503691847),(1730,1711438235534524507),(1732,14020647011082119888988),(1737,100061396852759),(1741,1966209),(1743,6715326495140123959319),(1744,702640708787601423),(1745,2596450520793212558248561483186193),(1748,133605830860978),(1749,16643727447),(1751,86441664446150300957663254),(1752,708130115438087748310937100313),(1755,76473745663672971553325268),(1760,16107815023),(1767,224306613780509),(1769,2596420804489170945546541353656342),(1773,15237506057473788338193),(1775,54104153343737159200759834),(1779,8892402629997260775591),(1780,136905372786904),(1784,16242131067),(1786,1094492919233421465),(1790,981886983952621703),(1791,1135039059975954544),(1792,136905372663977),(1795,62870046285209169762017416),(1802,136905574113449),(1804,16913219677),(1805,9663946781),(1807,85771570913311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014705 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c24684b7085d 0x121456e85fd0d26 0x333401882e110e6 0xfbc1428d090dae) (w 0x65c3528a7b055e 0x17d408c42e1803e 0x8c41508281132e 0x65c53d82e10586)) (q (w 0x121600f8d090dae 0x89c3f886530fbd 0x1b4c3ce84850bfa 0x1b5c66682e10922) (w 0x29ec15783ef1a12 0x273c00f81970d4a 0x9e405b42e1832e 0xb844e78223068a))) (q (q (w 0x2de00f8197050a 0xdba170c3731111 0x273c53d837385be 0x20c40cb80b7003e) (w 0xd1205bc333003f 0x25742ee86bf159e 0x56609d8158832f 0x136453f85270bfd)) (q (w 0x16f42dd858b09b6 0x5c44ae8647032e 0xa140918897032f 0xfbe00f80310d56) (w 0x23944c08159017d 0x196c68981e50df6 0x12fc61140bf8d4a 0x2fc42a4159983e)))) (q (q (q (w 0x13fc2f985f51816 0x179414280b7199a 0x2fe1f780310d56 0x4ec6fa843905f5) (w 0x219425f86828873 0x3334439889314fa 0xa1405b8c610872 0x2fc1f7801f0062)) (q (w 0x233428784708873 0x1a1c60a4347868e 0x1bfc36883171336 0x2db42174471999a) (w 0x2dc66684bf1126 0x2fc1f7801f050a 0xa6c5cb448590e6 0x12c45dd8cc2891b))) (q (q (w 0x260422c8aaf096a 0xc2c11484b28923 0x11c2114c13b05f6 0x215430b867f0922) (w 0xabc1658229096e 0x17e4242813b199e 0x179414280b70872 0xfbc00f80310d56)) (q (w 0x2c0c70f40bf817e 0x7c05f822983fe 0x290440b40bf816e 0x325c43f42cb9496) (w 0x2dc63081188617 0x1e7c05f80310f1e 0x10e600f812307df 0xd14504832d15f9))))) (q (q (q (q (w 0x22bc3c7811888e3 0x2dc05f81230872 0x2cbc1124485803e 0x15240be88211246) (w 0x124647286fb1582 0x225c21784b70449 0xbec23882231126 0xc2c3c78491021e)) (q (w 0x2c62217c123115e 0x136426e8b2f0a4e 0x10bc42d822509b6 0x22bc01884850616) (w 0x10e466680b70246 0x48e00f8285017e 0x4621f7c5ab07dd 0x34243c780311782))) (q (q (w 0x46605b80bf07de 0xd1c287810f0291 0x196c01884bf119a 0x50425b85c08293) (w 0x17e40a48873005a 0xc418586ab0232 0x1e3c14280b7003e 0x48c1f78ccd1a12)) (q (w 0x2dc00f8229017e 0x9045ea401f9062 0x19ec44b402d9642 0x2e7c46640b7805a) (w 0x2fe36987770c1e 0x2a2401886c5003d 0x186466680bf096e 0x46600f83250f3e)))) (q (q (q (w 0x226c40e844d1101 0xc463081188247 0x7c01680b7112e 0x5b4337808a816f) (w 0x335417c825b068a 0x2dc1648b2116b6 0x1fc208cc01f050a 0x10943df87ed12a6)) (q (w 0x9cc09186cf0da6 0x277c5108c8d0a0e 0x5b409d866d0c6a 0xbdc17d831d0446) (w 0x8b40828a95068a 0x34c0968793115e 0x7c1928ccd0062 0x2dc1428119112e))) (q (q (w 0xb240458b5a816f 0xc8c08282308117 0x2082082c3450642 0x7fc1018105064a) (w 0x320205bc01f016e 0x2c8435583210b32 0x23ec43941058592 0x12dc25f80e705f6)) (q (w 0x231c630879f017e 0x41430c8325199a 0x7c05b865b050a 0x196c04540bf8062) (w 0x22e00f80bf016e 0x39e05f8137003d 0x12cc12c8ce106e9 0x12fc087887305f6)))))) (q (q (q (q (q (w 0x302c3e0899d096e 0x333427f86191782 0x2fc045801f064a 0xc435585e5016e) (w 0xb8414280e714ce 0x333430c86d30f3a 0x22c01886ab0bca 0x39c64e80b7017e)) (q (w 0x188c42f408b850a 0x2de36987771716 0x233c3cd8425173d 0x2fe36987b3119a) (w 0x21c431b84bf175d 0x224444688190fce 0x21b46ed877681cf 0x22a08cc7f11716))) (q (q (w 0x22c0ff8c491a5a 0x20c400f8327003e 0x1b5c63788cc803f 0x11641dd408b987a) (w 0x4b60a384330247 0x306c3a98ae11931 0x239444487e910e6 0x329c6848bc1025a)) (q (w 0x16ac01886d700a2 0x6fc4e8412d803e 0x11641258005195a 0x2ae40a3843305f6) (w 0x34240968bc1016e 0x1b5c2d58051194e 0x2f94665801f0062 0x16ac0288beb0586)))) (q (q (q (w 0x24a420740b7803e 0xd14153836e825b 0x328209dc2150656 0x233c0a0cc9f0a46) (w 0x273c1b94149919a 0x4ee00f813b17d6 0x25e45228523185d 0x1b4c3bb8ca70292)) (q (w 0x16ac05b813a82db 0x1e7c36b88ce816f 0x4ee0188c61184e 0x1fa409d820f1005) (w 0x13ac17d814718de 0x85405b8add0482 0x4ee6658031003e 0xa6c3048d0f175d))) (q (q (w 0x226444987e91036 0x1b34114c79f0dae 0x96661385710efa 0xa1640284c110e9) (w 0x7ac64682bf0add 0x164c17b82fb18e6 0x7c0188d3f1912 0x48c0b542bf8c6a)) (q (w 0x96425b866d057e 0x1b5c3558c61184e 0x13ac56e813b194e 0x8a2091c0b70062) (w 0x5ae44987e9084a 0x8a63ec84251039 0x5ae3be86cd02d5 0x52636b879f0291))))) (q (q (q (q (w 0x12dc63781470375 0x48c0d081490377 0x329c01880b7003e 0x1c7a091cccb0276) (w 0x17e4551813b8336 0x2b7412b82150d56 0x7c0188215068a 0x8a20a4c0b70246)) (q (w 0x227a0d0c8cf14ca 0x9660d087f11b46 0x33e215fc6d7115e 0x2052170c8af0ac6) (w 0x148c185c7f30982 0x19b431a82e10d9e 0x22bc15f84b71a7e 0x92a170c6d7194e))) (q (q (w 0x314c6398aaf17ca 0x1e2c170814705f6 0x5245f582c3016e 0xafa125c01f0246) (w 0x68215fcca718de 0x245c3d041a1915e 0x110422c8c310dde 0x68425b8c2f0962)) (q (w 0xafc0a3889910aa 0x329c05b80310496 0x48c0a48beb055e 0x48e66586d7003e) (w 0xd1456e825718f9 0x2dc00f82150656 0x5c44041498246 0x1b4c2f885eb1136)))) (q (q (q (w 0x5e2b6877706d6 0x11602282df17d5 0x1b3426682270fad 0x216a0d0c8b3116a) (w 0x169c0e9833904e2 0x1d343be86cd18aa 0x215c29184250536 0x21743ef881110b2)) (q (w 0x123440e424b8672 0x5ac2b642718fb2 0x123444f416b8a46 0x9c40b582bf8fe2) (w 0x13043f1416b8f3e 0x241c2b784250fae 0xc2c29186890f8a 0x11fc2c88d3f050a))) (q (q (w 0x31f432b85930b2a 0x12dc336863505ce 0xc40e985a702d6 0x5242be8ca7160e) (w 0x8a20b5c123016e 0x1e7c2e288cf0a46 0x1a2461f889684e3 0x329c583827085c3)) (q (w 0x227c2128d0a84e3 0x2c1c13887f1114a 0x5ac0dd879f194e 0x524125801f0062) (w 0x1a9a0b5c0b70246 0x11405f88970342 0x329c125879f02d6 0x2dc0918b070292))))))) (q (q (q (q (q (q (w 0x32b40054045803e 0x7dc0fd819b016f 0x227c64382be817f 0x32fc05f4123915e) (w 0x2fe10d8a031572 0x7c423d85bb09c1 0x5261618b450cd6 0x27920b5ccbd1971)) (q (w 0xa3452941a1987a 0x2a42fb81f9037e 0x22c15e81a10242 0x30f4637879f0dae) (w 0x51c0a4816b1996 0x25f41738beb05f2 0xa7c15583350586 0x2fc55c821b068a))) (q (q (w 0x22e018801f008a 0x2a8a054c0a117f9 0x2b5205fc00b048a 0x280c00541218286) (w 0x11410d8caf0242 0x2faa0a4c031003e 0xb7c4be82e708c2 0x86c1a2829f066a)) (q (w 0x207c677882082d7 0xaf410585eb1046 0x31bc583809d002e 0xd744284017987a) (w 0x216442d884f1022 0x5f400b833910ba 0x2c05080a903f2 0x32945f581470afe)))) (q (q (q (w 0xa7c155833505be 0x2c6c09082e9068a 0x22c0a4816b0436 0x5e018801f008a) (w 0x7dc0fd8063016d 0x11610c8caf0266 0x246a045cb1b016d 0x86402283450792)) (q (w 0x18c65940458266 0x11410b81f703f6 0xc400b82190266 0x11645714017803e) (w 0x3341cc8046808b 0x34a40b6409d818e 0x178c30a41499782 0x2534270834d19d6))) (q (q (w 0xc8c17b8cd50b86 0x1f540a38133026e 0xc8462181cd1902 0x5ae16486ab118e) (w 0x1fb2069c8c701a5 0x1ebc3f1416d8ca2 0x57e0af816d0ec2 0x322a0b6c0ab03f9)) (q (w 0x1d3c3af83f1092e 0x11042b883a30eee 0x323464c81410a12 0xd6407341a18a1e) (w 0x98c2d38bcb01ba 0xd0c66b82f30086 0x1ac29e831f069e 0x11042868507144a))))) (q (q (q (q (w 0x50c62384991956 0x22dc3bb875f0e9e 0x5c0d0856d0ef6 0xc410a810f03d6) (w 0x7c10c8c6f03fe 0x15b43bc89470836 0x524694800b0342 0x16ac10a81ff1782)) (q (w 0xc8c10c80d318de 0x7ac09e8143021e 0x7c00b816b0c32 0x32dc4c340438062) (w 0x1d7c4398c470932 0x820d0c56d0eee 0x155466d40218a7e 0x7c60a382f88377))) (q (q (w 0x367a122c5f314b5 0xce418b424b85d2 0x9c619c831884c7 0x1bba146c3390635) (w 0x16f414e42bf8a82 0xb0e2a38548853b 0x2a2109c2131405 0xcfc5a540a98ab2)) (q (w 0xc5e1168cfe85e7 0x176218cc6af0ba1 0x1ad415b431b8a82 0x89e3598226856f) (w 0x343219ac6770d15 0x150447643478672 0xdae19f8a5486bb 0x24d21b9c54f1b61)))) (q (q (q (w 0xcf449e43758aa2 0xf2619c8a6c8777 0x2c521f7c6b5117d 0xce44e6442f8a8e) (w 0x113635b8b968873 0x1321e8c54507a1 0x1ac467d404d8406 0x11c62a0876c88c3)) (q (w 0x2e92242c553181d 0x150c0e344918672 0x3762f880dc838f 0x109a249c5f50c21) (w 0xce461544278ab6 0x13e607c8c8289d7 0x2d7a0adc20502b5 0xd040f042058be2))) (q (q (w 0xb8e2ad82e283c3 0x240a18ac5410629 0x149610c85198aba 0x31e229fc2150f45) (w 0xce46804543867e 0xade2a282b68a8f 0x36122a2c33f1549 0x17cc56845498d62)) (q (w 0xdce1a083728a9f 0xf4221ccd090871 0xa8c21a43d18682 0x10d62a084608547) (w 0x1212230c20308e1 0x1a8410244718682 0xc563588314840b 0x2f040a48c3d0341)))))) (q (q (q (q (q (w 0x7fc2d586190086 0x34c637821b042a 0x864018801702d6 0x21aa021c10f003e) (w 0x5042b640dd81ba 0x19c4c741418ae2 0xc7c16380b70343 0x5ac0d981fd1562)) (q (w 0xc8c021801f0062 0x307c43440b7802e 0x39c08c86890c6e 0x106c3bb874f01ba) (w 0x9cc2b68779128e 0xb1c4d68d09187a 0x16ac0fe8ab1063e 0x2dc19180430436))) (q (q (w 0x34c63781ff042a 0x864018801702d6 0x8fc11840b7803e 0xc8418e800b05ea) (w 0xc8c05b81af0356 0x10e021801f002e 0x185205bc34f0875 0x142429e83dd07ae)) (q (w 0x2dc30a40dd88a6 0x3740de84670bc6 0x13ac4e0800b00ce 0x10cc11f82a704b6) (w 0xb1c19182fb026e 0x16ac5e0814903e2 0x86410d821501a6 0x7c0b58619028e)))) (q (q (q (w 0x9f400b80310086 0x30b40fd4043802e 0x17e205bcbf903ee 0x33ac005806b080e) (w 0x314c32484e1071e 0x2c84671894d005a 0x1aac1648323063e 0x34c082871081a7)) (q (w 0x2ae40f781eb0642 0x34e164821905f2 0x37618b86971a75 0x39e4b3898f0015) (w 0x21d2082c48d0fd1 0x1f92082c1050ece 0x1d343f687e31ad6 0x1f143d286d3120e))) (q (q (w 0x19b431a86890f7e 0x12dc69f82850616 0x18640738c3d020a 0x50c09e82af0bf2) (w 0x96c17d82f7021e 0x169c19180dd0f26 0x7fc35581d30bca 0x34c10c821b042a)) (q (w 0xc400f80170086 0x219418983f081bb 0x309c005898f0746 0xc400b804301a6) (w 0x31bc0a087770e9e 0x85410d821901ba 0x7c09e814303fe 0x16842d381048233))))) (q (q (q (q (w 0x30f40af898b06aa 0x15f42f2810f0232 0x1ddc3af874f184e 0x31840a082310482) (w 0x7fc10d821918de 0x37435583230642 0x854018801701a6 0xc8c6488043003e)) (q (w 0x18641704105802e 0xed43bc8947026f 0x4620a0c123187a 0x4140a088af01ce) (w 0x34c06e821918de 0x7fc10a821b0062 0x4f40a180170086 0xb1c49440d3803e))) (q (q (w 0x1aac17c8cad0bf2 0x10c06981fd01bb 0x41400f8031002e 0x7ac18e82f881a7) (w 0x34e069801f002e 0x228a073c4250fd1 0x251c09b841b1736 0x1ddc3bc80c50ebe)) (q (w 0x4cc6378259076a 0x18643cf81f7021e 0x89c4504105987a 0x261c22387ed1136) (w 0x186412c80c510e6 0xed43be86cd187a 0x244c05f879f18de 0x31bc12c83b5018a)))) (q (q (q (w 0x1864021879f003e 0x4dc09140c5987a 0x1de44a380bf0086 0x7c61e8043076a) (w 0x5e400d800a817f 0x4cc0fd80bf096e 0x5f40d781ab018a 0x5c00f8031020a)) (q (w 0x2a05fc0d30086 0x7dc5ce80230342 0x270a062c1b303f2 0x7ec0d7800b0036) (w 0x329c099895b03ee 0xc419280c5017e 0x2fe0698017003e 0x2fc0e98c050689))) (q (q (w 0x2b1a05fc0d30086 0x4840fc81f70142 0xc405f812112c2 0x2fe0698017003e) (w 0x2fc0168cd50689 0x372016c0d3002e 0xbec19182310482 0x23d40a382f90582)) (q (w 0x6cc4f689c0817f 0xb1c05f814703da 0xc40a382fb05f2 0xb40218017003e) (w 0x2b8c0138b8e8087 0xc402180b6817f 0x7c0168147002e 0x5c0168147039a)))))))) (q (q (q (q (q (q (q (w 0x109465a4017803e 0x233446788e30452 0x10e1938016805b 0x1132016c0d50059) (w 0x216c3ef829b0b52 0x173405bc85710a6 0x31601682310672 0x214c42d82270fbd)) (q (w 0x1df419c86cd10ae 0x276a069c56d119a 0x233c61389230bc2 0x143c28380b70672) (w 0x34e3cf878f01a6 0x31406985cd0461 0x30e446640d38f3e 0x34243c78c6f1996))) (q (q (w 0x21ca06ac57d048a 0x8fc4b5810f092e 0x15f41228c7d150e 0x143c49885070882) (w 0x215419c88cd0f9e 0x15f41228d0901aa 0xcb419880d30f1e 0x85410d821918de)) (q (w 0x5c02181ff003e 0xcc419682310062 0x337c00540dd802e 0x4160d881ad05a6) (w 0x1e7c116822b018a 0x2c9449588508233 0x216440880b7178a 0x4860be8339109e)))) (q (q (q (w 0x309c2998c6114f5 0x48401688cf035a 0xc43c7879f0232 0x8540ff8043002e) (w 0x7ac10c8c6f0436 0x352090c01f01ba 0x8540ff822d020a 0x7c06e81eb0432)) (q (w 0x5a06ac0430242 0x31206ac0d516d2 0xccc3cf80431602 0x354198832d068a) (w 0x3a40df40c5802e 0x7dc0fd817500c6 0x31425b8c6f0266 0xccc06a80430062))) (q (q (w 0x462062c017003e 0x34c0d881ad197e 0xccc0218031054a 0xcc41968345003e) (w 0x8c400b80c501aa 0x31600b8331065a 0x12dc63781331769 0x3a429940d3868a)) (q (w 0x24fc09981f705ea 0xa9412b825d194e 0x31411883450666 0xc4196833101a6) (w 0x10c06a8017003e 0x376109800a818b 0x5c06a890f0189 0x141c5438966818b))))) (q (q (q (q (w 0xce4016892b0a12 0x1a4435585f910aa 0x314c112823f096e 0xccc11685cd18fa) (w 0xb607c879f0436 0xce44678c61184d 0x1e7c3c7821b10aa 0x10c016836f01f2)) (q (w 0x5c062801f0062 0xcb400f821918f6 0x2bf463e402d802e 0x3161a2832d0662) (w 0x10c06281ff0059 0x16a4246402d802e 0x225c3f488931112 0x86c0ff80438bca))) (q (q (w 0x86463780310d56 0x332c46740c5803e 0x219404887d281ab 0x110404183a30fd2) (w 0x260443984970016 0x15c43bb875f01aa 0x43c0f781eb0286 0x90463082fb184e)) (q (w 0x1794115826b018a 0xc9c10d821503fe 0x31bc00b80310d56 0xb400f8ab90432) (w 0x2dc19c81ca8107 0x5c0418b68818b 0x219420c81588107 0x2f0444b88730fd2)))) (q (q (q (w 0x86c0ff85e5118e 0x20c00f80310d56 0x1024351865c8107 0x1aac00f82190106) (w 0x20e0188017005a 0x10e01880430d55 0x9a41d587370e0d 0xa3c1e1835b047a)) (q (w 0x2441f883f30522 0x123414d85af1596 0x21543f4889310ca 0x260444b887309ca) (w 0x1c343a78ccb119e 0x309c2b887830eee 0xba4021857f18c2 0x5c19386ab0bca))) (q (q (w 0x95c02440438062 0xccc1a28add194e 0x5c04180d30086 0x7d2021c031003e) (w 0x20c19680430662 0x297c1184043802e 0x20c19680430662 0x10242ee4043802e)) (q (w 0x10c07c8345032e 0xc401686ab0106 0x7fc062402d802e 0xc9c3c7821b0f3e) (w 0x30ea021c01f002e 0x2407980f7149e 0x2c940f8804985a6 0x86c19681470086)))))) (q (q (q (q (q (w 0x7c00b802d064e 0x23ec17e40438062 0x12c41fe8b250092 0x51c02184b70966) (w 0xb4193821b065a 0x10e018801f002e 0x2ac0fe817d14c1 0xabc17d87050016)) (q (w 0x116422e898105f2 0x2dc2fc8af90d1a 0x86c0ff81470af6 0x7c193879f0432) (w 0xb401880430d56 0x7c0a38679002e 0xafa024c017005a 0x11644c08c311456))) (q (q (w 0x1ce425883390882 0x10c02484b7185e 0x5c018879f064e 0x86410a802d028e) (w 0x31c42194043803e 0xc9c5e0832d05f2 0x29840c5881a8093 0x260442a887f1a12)) (q (w 0x1a3422c82f9055e 0x8542bd804915f2 0x51c02183270432 0xc400b802d003e) (w 0x10e0188043118e 0x30ec25a84030d55 0x2407980f711ea 0xbe419382d3000e)))) (q (q (q (w 0x12610d832d028e 0x12435584090d7d 0x86402180f905f6 0xb40a380170062) (w 0x18c0454017803e 0x5c0a381f703f6 0x5e018801f005a 0x321a016c2af04c5)) (q (w 0xfd466283f513fe 0x641af4031886e 0x2ad45db40198b0a 0x10e393876904c6) (w 0x1260fb8aa7037d 0x2fec213825b05c5 0x140a041c5f716c2 0x60c131408b88b2))) (q (q (w 0x3162cb84b4816f 0x34e44e84bf10e9 0x152206ac4111afd 0x2d8a07bc5150e76) (w 0xd8c5954105834e 0x11042878a848233 0x18ba090c50d0a12 0xfc064412388aa)) (q (w 0x4de28b88188267 0x2c1209ec5f5081d 0x274c20241418c6e 0x3cc07a86328287) (w 0x17d42188d448293 0x2fe00380be82b3 0x48a0afc1b102d9 0x19c20641238c9a))))) (q (q (q (q (w 0x240db898e82d7 0x65e1d8850282db 0x28da0d0cb910015 0xecc0b64197832e) (w 0x6ae125863882db 0x2b520decb3b0cd9 0x4fc5be41cb828a 0x74e4d981fc839b)) (q (w 0x2020f5c13113ad 0x95c5e8408184f6 0x7b62a785b51a42 0x227a0f7c3b9081d) (w 0x12ca0f8c6b30d5a 0x2272013c0270046 0x13d20fac6ad0d5e 0x1dac112c02f032a))) (q (q (w 0xa541a2423d9482 0xce46ef8cf0847f 0xb46bc4241805e 0x14d2016c6f50e52) (w 0x14e2122c34d069e 0x1c24149405180a2 0x2aa2125c02f0472 0x96601784190e2e)) (q (w 0x20c2139c3d70f61 0x143c120405180a2 0x9060ca830f06ae 0x34a443f86b100a2) (w 0x89441840519132 0x149409a8aaa84fb 0x225c20b88d91006 0x241c3a9855d1126)))) (q (q (q (w 0xbc19c81f511ca 0x37c04f81e8850b 0x89426283a5089e 0x279415b81951532) (w 0xa1444988971062 0x23844b9890710ca 0x123c37f8a6311ca 0xc3c1ab83390c2e)) (q (w 0x7d60178dc103ea 0x7d2142c2590fd1 0x7d643f80510a1e 0x1b4a147c55d0a59) (w 0x18d4488802f0672 0x157435585e50cda 0x7d418783570a1e 0x654016833a8527))) (q (q (w 0x7fc11088311816 0x1ca418a402d805e 0x2b92160c6f5056f 0x143c016866d0c96) (w 0xc3c29c8a8906ae 0x81c08b83d0805b 0x20c40ca8284858f 0xa1619c81ff0442)) (q (w 0xb6149802d03e9 0x19ba169c9fd0689 0x219414282d30b92 0xa4c0168539048a) (w 0x1ac40fa80510a1e 0x2b8a016c89910fe 0xbc0058a6308f2 0x1f9420c856a80a3))))))) (q (q (q (q (q (q (w 0x2c47280a5120e 0x6644b2805110c2 0x4d40fb817d0336 0x146017821f0a4a) (w 0x138c02882411061 0x14e435882450906 0xc3c1ab802d096e 0x3420ccc50f0672)) (q (w 0x1f9415585cb007a 0x279446688810412 0x1440cc8861105a 0xce428784e3043e) (w 0x91429c84b706ae 0x14d41ef83dd07ae 0x259401686b10906 0x2932028c02f061e))) (q (q (w 0x15ac6138c95030e 0x21c01788e5120e 0xce428782150656 0x259435883df07ae) (w 0x13a401988cc810f 0xbc4b283390a1e 0x210c16388308333 0x66400f88931006)) (q (w 0xd5c287808710ca 0x14d41228539096e 0x136418786b10906 0x7e0168051005e) (w 0x4d436c8aed03ed 0x138a028c02f0a4a 0x120c00f82450042 0x199c3154087805a)))) (q (q (q (w 0x66651c860d0af6 0x1de436883151061 0x224c20b856b0f06 0x664432887f005e) (w 0x22a4241853507ba 0x143c25b86a9093a 0xb400f855d010e 0x2fa200fc8990d62)) (q (w 0xb60e684b1028e 0x21e0178c311199 0x51e187898104f9 0x20a422780df1495) (w 0x20c20ccc02f1026 0x11ac0cc83e9068e 0x15bc2b684ef0706 0x1bec483814709ee))) (q (q (w 0xce453188e512e6 0xbc68c830f1302 0xbc49781e28333 0x9061a68b6a83eb) (w 0x8f2112c67d0449 0x1ad4473423d8cfa 0xc3c19c88851742 0x185c0cc4245805e)) (q (w 0xc3c4c08965048a 0xb3c175801684fb 0x18b42fd867f065a 0x231c2bd862b08ba) (w 0xa16017801f061e 0xb625785970059 0x267c6138ca70d9d 0x4d44f9802f0672))))) (q (q (q (q (w 0x18b42cb800b0966 0xf5c1ef832d059e 0xa3c016847d0a6e 0xc3c4b289810a1e) (w 0x1aac0e6899f002e 0x357c316402d805e 0xc3c0e6802d0af6 0xb6017899f002e)) (q (w 0x12c4317812f059d 0x2da401e817a839b 0x73422e847d021a 0x9f40ff86a5090e) (w 0x5c187850f091e 0xcb44cf802d005e 0xb6120801f050a 0x28040168333003d))) (q (q (w 0xf62438198805b 0x8469482eb048a 0x19fc30b850f091e 0xc3c4c085fb0aba) (w 0x8c20ccc02d003e 0x80c5f141cd993a 0x205c440882d082e 0x9160178861110a)) (q (w 0x370412280210079 0x267c18783391302 0x185c287848f0332 0x7c199802d0aba) (w 0x18aa016c01f12ba 0x1440a384410d22 0x298c466897303fe 0x19f425b83390a1e)))) (q (q (q (w 0x231c2bd896509c6 0x7c01684830482 0x138c01084f1005e 0xf601684830482) (w 0x7dc22e80c50291 0x12609a86ab0092 0x80c40989e51039 0x7fc02480c59062)) (q (w 0x19f41878339119a 0x1264cf802f1b82 0x25cc0ff80510189 0xce40248a63119a) (w 0xbc4cf8dc10cfa 0x904271803d0042 0xb424184b70a1e 0xf643f801f0666))) (q (q (w 0x1ddc40d818b0085 0x10e017830f1302 0x15b42b584170579 0x10c6cd802f10ca) (w 0x136425b850f01f2 0xb401e801f0c8e 0x3e44f288808087 0xce4287804310c2)) (q (w 0x7c01e802d096e 0x7c298830f1302 0x7e016803d09aa 0xb63f382390fb9) (w 0xf62f9822b00b1 0xc9400fc01f10a9 0xc9442a40438a72 0x14647e87f88093)))))) (q (q (q (q (q (w 0x16644582391089 0x7e0218327003d 0x15ba021c02f145d 0x169c5b740c5805e) (w 0x66601787b4828f 0x79a0f1c02f03c5 0xbc24a41e7805e 0x91601785708483)) (q (w 0x79213ec02f0ad9 0xbc0f441e5805e 0xa1601788ee83d3 0x13d2149c02f09ed) (w 0xbc27942ab805e 0xb1e017856a857b 0x126a170c02f0931 0xbc24b42e3805e))) (q (q (w 0xbae01783f085d3 0x267217ac02f07e5 0xbc4ca42f7805e 0xbf601788cc85f7) (w 0x292a189c02f0a75 0xbc5374315805e 0xd6e01786d2862f 0x1bfa1afc02f1191)) (q (w 0xbc3e7436f805e 0xe960178a62871f 0x1a9a1d5c02f11c9 0xbc3de43b5805e) (w 0xf2601783c887a3 0x2ca21eec02f1581 0xbc46743e9805e 0xfce0178b7487e3)))) (q (q (q (w 0xfba1fec02f176d 0xbc36743ef805e 0x106e0178bfe8813 0x1f32179c02f05e5) (w 0xbc1a34427805e 0x10ce017844c868f 0x342a21bc02f14c1 0xbc5f1443b805e)) (q (w 0x11360178c5e888f 0x15ca227c02f15d5 0xbc1dd4479805e 0x120e01784ee8777) (w 0x802242c02f0921 0xbc0ad4201805e 0xf6601783d882b7 0x1a1a156c02f0559))) (q (q (w 0xbc00b448d805e 0xc60178030802f 0xb2a248c02f1ae9 0xbc39742cb805e) (w 0x125e0178c16892b 0x29921fac02f07e9 0xbc0a04499805e 0x3de01780f68283)) (q (w 0x166a24dc02f1609 0xbc6e944d5805e 0x13ae0178dae89c7 0xb82017c02f0241) (w 0x6ac41241218ec6 0xc8c16741ab8fee 0x382277c2df0462 0x24cc171409b8136))))) (q (q (q (q (w 0x78c5208d1a89e7 0x13de04781e689eb 0x2fa296c08d03cd 0x9c0d040bf8046) (w 0x1d40ed45318ab6 0x131c265873e80eb 0x104c28980c48a67 0x2f621280bc8a6b)) (q (w 0x91229bc18303c9 0x105c29cc6f30eee 0x38c39a453b89d6 0x35c39a454188da) (w 0x25bc06240d788ee 0xefe2ad83be88ef 0x15260ed88a902f5 0x7a42a8c8e106dd))) (q (q (w 0x15ae0518e068aa7 0x7da2b6c0150a81 0x33341ec456f8432 0x22c21ecc6b70bd6) (w 0x77466685eb0536 0x1d5447081e48ae3 0x162e49982e88ae7 0xbc22c8c26f04e1)) (q (w 0x1ac62245938572 0x15cc17545958012 0x166604681e48ae7 0x10e442983bb1071) (w 0x166e48c82708873 0xb2e16584f510a1 0x3120f7c00503dd 0x1b341da44f58a1e)))) (q (q (q (w 0x16863b182e2876b 0x18ba2d5c8f70749 0xbca16fc2e705be 0x145413e42f3830a) (w 0x16e42f986128b5b 0x9b455881d28b5f 0x17062fb8d4e83a7 0x7e2270c02109c1)) (q (w 0x2cbc4ae45c392a2 0x10341d683648b8b 0x3121b2c8dd0816 0x105c12245c9884a) (w 0x173628b82928b97 0x19522e8c2ff01c1 0x191c5498937063a 0x17662f78796863b))) (q (q (w 0x17761628c431b51 0x1434519845f1599 0x122446e445f96ae 0x6b407980af0c5e) (w 0x103c22f84fd0016 0x2be2ab85f7080a 0x9451988c7087d 0xf5c20780af014e)) (q (w 0x962fb8557080a 0x1c2c37d854d1061 0x6b66518290815f 0x2bc0ff81790065) (w 0x28cc3cf8233035a 0x21cc0aa842d0732 0x22a460689e916ae 0x2ac05180631086))))))))) (q (q (q (q (q (q (q (q (w 0x101401280050012 0x155c2fb840f010a 0x11ac02a8734804b 0x120c1fe8a9901be) (w 0x1bec0f280110ede 0xe0c0c183dd0756 0x1cfa008c40905fa 0xb4202ac4b9097a)) (q (w 0x1022057c45b08b2 0x173206fc6b10a46 0x4841d543998316 0x1352090c5ed06b2) (w 0x108c4aa43598bd2 0x29d41b743d7883e 0xf2615c83c887fb 0x108e3eb83070fdd))) (q (q (w 0xb82216c919016d 0x29240f243ed87da 0x1dca21fc08d084a 0x1edc4d3445f879e) (w 0x138a26ac009036a 0xe8227ec339022e 0xe744f745bf8b7e 0xbea1cec17302ea)) (q (w 0x88c06842fb811a 0x49c279854c81a3 0x14244e5850c8b9b 0x178e3d582e88bc3) (w 0x17b641782071001 0x24c417e89f705d1 0x1b1c02a45fd871e 0x18262fa8ab68c0b)))) (q (q (q (w 0x119a306cd9b002d 0x15540a6460f88fe 0x1dc04e414d8042 0x33f400f4077800a) (w 0xeaa00fc6a919ee 0x227a04ec6d70ee2 0x1a24062886d082e 0x184e2a8833a8c23)) (q (w 0x5a219c5a90865 0xca2a5c5fb0a96 0x20da2d4c1ff1506 0x312c2a946238d62) (w 0x474170455383ba 0x5a328c4c10c73 0x1032329cc210d32 0xc521e7c40f079e))) (q (q (w 0x152c306442d885a 0x5e34a80168a97 0x1862306c4bf04f9 0x278230cc78f064e) (w 0x17d40a140a7814e 0x14242ac814c8287 0x19561938bd6829b 0x193632684570c5d)) (q (w 0x85c32bc0a90015 0x200c4c0865d97ee 0x20c410687e90416 0x200a33cc1ff0406) (w 0x1a0e103867b8042 0x26042ac86879062 0x206c19986d68d1b 0x386a33cc68d0cf2))))) (q (q (q (q (w 0xd1440d8231054a 0x7fc1908323064a 0x354441846798cf2 0x5662ab81588d27) (w 0x2da045c5550115 0x1ac424b40b78cee 0x1e62f98078892f 0x57a275c34109d5)) (q (w 0x8444ac415f8aae 0x176619e85d88423 0x16b22e4c6b70b91 0x19f41cc45ad8d62) (w 0x14de19c85368733 0x26222e5c6b70b95 0x1ac407b46978bce 0x65e4c2819681ef))) (q (q (w 0x1da0b6c55702d9 0x19dc21640778456 0x12461a08490885b 0x126a24ac3410929) (w 0xce4271449b8d62 0x966104825889c7 0x7d2125c5ef0495 0x1ad40cc41f5867e)) (q (w 0xcfe03485948333 0x1262188c3410621 0x1ab40a044998d62 0x14ee35b853a8283) (w 0x10fa0eec1dd07b1 0x7c401843d98536 0x4619c80108063 0x13e20f8c6731391)))) (q (q (q (w 0xcf412543398456 0x50633981408497 0x7b21acc6b706b1 0xd0429d41ed8be6) (w 0x77610381dc8683 0xc21ecc6b707b1 0xdc42bd40318cb6 0x155422c8bef096a)) (q (w 0x1cc40f18873021e 0x10fe33c86190d3e 0xd8227cc4d90375 0xbc42c085b10682) (w 0x1d6c399845101ca 0x1cf436189550f2a 0xdfc13e852108da 0x1c9425d830c81cb))) (q (q (w 0x15e43c387890e7a 0x150c178858505ae 0xd4c44483bd0472 0x171c324824f0b7a) (w 0x19bc33682310b4e 0xb8c25b837d168a 0x185c34d869f17ba 0x1bdc498878d0d96)) (q (w 0x196c093817d087e 0x12dc2e5437f8c32 0x1e454488651126 0x2d642bd82310b82) (w 0xc8c1bf84410c66 0x10fc37987770cf2 0x1b5c0db81b50016 0xdfe30c8bd702fa)))))) (q (q (q (q (q (w 0x206c1bf8dab092d 0x10fc37987771132 0x2c0d4817d0cf2 0x1b5c5eb81b7036a) (w 0x1bcc3bb849686ff 0x12dc5448daa8977 0x124411c88890976 0xdda29dc12703ce)) (q (w 0x237406584070082 0xe3466c85f708ae 0xa9429d809f10ca 0x19402f806b0462) (w 0xc8c1908265000a 0xc9418f89b91036 0x19e430c869b0d3e 0xdfc2478bd70dae))) (q (q (w 0x10644c80171086 0x224c444807917a9 0x1a6c24885710472 0x79c37c89270dae) (w 0x49c02087e9011a 0x19e434f80171086 0x210c1bf86d713ce 0x1ac4dc4041802e)) (q (w 0x17e30c89e9063e 0x12ea1bfc6d717ae 0x2c0dd843f096e 0x6dc0d481b51036) (w 0x1b5c33c837f02fa 0x1044398bd71086 0x10644c8619002e 0x17a0dac69513a9)))) (q (q (q (w 0x2f5c02088310366 0x8640fc405f8dae 0x9dc2ac8ab106ff 0x10441881b3063e) (w 0x74a21fc6d717ae 0x5c02f843f0ab2 0x20c40d9831f04ee 0x10636b8bd70082)) (q (w 0x10202fca010c5d 0x67c4d241d3864e 0x1cf430d42778ab2 0x17fc70a857a887f) (w 0x10430c89690c8e 0xe1406c843e8923 0x19940b082ed08ea 0x124444b830707a2))) (q (q (w 0x9f4122850f078a 0x1ba438d87770f66 0x1a543a287650ebe 0x210c08e86790d3e) (w 0x2a821e8c4c1002e 0xbb4328838101b2 0x1c6c3af816302c2 0x11b43dc87b30dd2)) (q (w 0xfbc0cc8663078a 0x225c31783070c6a 0x186430b869f0d2a 0x4744c084e50cf2) (w 0x110426080171086 0xf44220890101b3 0xe060e980410c32 0x1864248852b0b89))))) (q (q (q (q (w 0xba21e8c9810082 0x18bc1ce8441021e 0x8645fb869103b2 0x1044c0852b0c32) (w 0x143c13e87770ebe 0x200c1e88897097e 0x1a5433c81d30702 0x6c4538814c887f)) (q (w 0x23c412e800b02e6 0xd141968b69021a 0x1864326843f0666 0x8645fb80410ab2) (w 0x74c4c083811006 0x1fa42198892887f 0x2da414a82a5054e 0x33b2219c69b068a))) (q (q (w 0x1864323849107a2 0xd0443243d18082 0x222444985c10683 0xd142198b69054e) (w 0x20c409384bf1302 0x5c42183d1112e 0x10fc24780410cf2 0x182a219c041064e)) (q (w 0x2f7406c88030446 0x1ddc470875f0a9a 0x225c25f827d0f06 0x19e434a850f07a2) (w 0x10fc4188433091e 0x36600b81d31086 0x5f443285570a0d 0x260434f873109ee)))) (q (q (q (w 0x407243d1824e 0xf5c3ac866304aa 0xb8413e82450a3a 0x24c43bb865f17ba) (w 0x1bdc37988b70d96 0x87c3f4881b07a2 0x185c34f86950446 0x49c4c084e50c32)) (q (w 0x1ae41eb4001897e 0x9f412280890a3a 0x1d7c47087770a9a 0xba40c0817f0eca) (w 0x2260938695143a 0x110431786350001 0x87c3f4881b0112 0x12fc1c088030446))) (q (q (w 0x210c21986790c32 0x225c21f8831002e 0x60e980d90922 0x260200bc8e109d5) (w 0x3660208089864e 0x1164317812317bd 0x10430c800110e6 0x6e2072c0d90cb6)) (q (w 0x65c28380ed1806 0x12d42aa83330d22 0x15ec07286ab0b2e 0x155422c8bef0c5e) (w 0x4439804101b2 0x240444b40d98c32 0x4439804108b2 0x10406c80890c32))))))) (q (q (q (q (q (q (w 0x34fc06f830a8083 0x2dc4344408987e2 0x1334263804d0562 0x1ffc40b883f0826) (w 0xadc1c186b110c2 0x226435880c504fa 0x1bd437989470eee 0x30f430b83470a96)) (q (w 0x3662438855009b 0x20c2072c8311302 0x1dac0f240ed8aba 0x156c69441238556) (w 0x20dc5df883483a7 0x20fa12ac7f5105a 0x212a158c7ff022e 0xc2e452880b137e))) (q (q (w 0x1ffc44289bf107d 0xc2c63386890a2a 0xd6c3d987bf0042 0x319c0e9855d181a) (w 0x1154315863516ee 0x152c57c855517ae 0x8041ad87768617 0x156c06c80ec8403)) (q (w 0x3662ae855517ae 0x20b43ff8207010d 0xe061928486868f 0x1aa454e84a917e9) (w 0xd7a1e8c2c90616 0x1334421835f860e 0xf421ebc803112e 0xa7460e43d1864e)))) (q (q (q (w 0xb2427743d187a2 0xdc42d28243059a 0x3072121c3d10d52 0x12a42ce85a504b6) (w 0x90e35482430c66 0x7921e8cdfd17e9 0x10ce01981ad11d2 0x121a091ce190245)) (q (w 0x21fa21fc1ff03b6 0x10cc03e843f0246 0x16d44188865013e 0x1f619b896906ae) (w 0x21fc091c19510a9 0x84085883100fa 0xf44119844103a6 0x2bc41a984ab05f2))) (q (q (w 0x167412d82310616 0x18cc22e84a90b4a 0x15542ae801f0486 0x2d2200fc6a90ab6) (w 0x1aa42d2859d04b6 0x18cc00f8c810952 0x1f62a582ce803f 0x42e121801f08ba)) (q (w 0x267c19b898107ad 0x16e4130817704b7 0x167c32386350462 0x1aa42d284a30662) (w 0x3ac0e9855d0aaa 0x90c2a58be901de 0x7e085862b003e 0x176c12385b91bcd))))) (q (q (q (q (w 0x96a075c5b706a6 0x191c00f80eb0042 0xc2c0e985550d52 0x1c2ae862b0c6a) (w 0x90c085854b17d2 0x20c42d980d8803f 0x84197855d0ab6 0x7c54e829d0462)) (q (w 0x7e18582430216 0x3ae22e82cd0c65 0x1bcc4a387770c21 0x84072410b8dea) (w 0x39635482a31816 0x21840bbc4fd0ff5 0x121c42a809f1086 0x30401080ed01b2))) (q (q (w 0x74c2aa855b01ca 0x152c30f86590aba 0x366191832f0616 0x39604f855103c9) (w 0x21843f082090f09 0x106420442439052 0x38643f486b10412 0x2f5c41888651132)) (q (w 0x15540e9855b181a 0x3640e6855d0a96 0x200c47e8830839b 0x303435883ab0df6) (w 0x74c2aa8bd70aba 0xbbc16b80e0848f 0x45c1ee80e185e2 0x24c04c87fb040e)))) (q (q (q (w 0x1c6c12380ed013e 0x156c30b86b106de 0x30342aa8bd703a6 0x319a049c2390aba) (w 0x11c4123c0c10672 0x20dc4058207022e 0x79a12dc6a910da 0x17b437d809f022e)) (q (w 0xeac41788631002 0x156c12d86b10126 0x30342aa8bd703a6 0x8c418788430aba) (w 0x7c2a580d9039a 0x73635482468127 0x91e118825718c9 0x319412f88ff00e5))) (q (q (w 0x10f443240738aba 0x303404e89071c32 0x156c11880731126 0x1ce060855d0aaa) (w 0x10e204ec0210065 0xa54154870d1816 0x1aa40e68bd106de 0x19640398231181a)) (q (w 0x152c06c80930c3e 0x15742aa855b17ae 0x7e00f830b03a6 0xe3c45b89bf0cf5) (w 0x260442188970d6a 0x15742aa81d3199a 0x152c00f861f0c8e 0x18d42a5861e80e7)))))) (q (q (q (q (q (w 0x145c008407380e6 0x24e33e86128023 0x79437d84f10755 0x1cc193801e81b3) (w 0x1fa40918258803f 0x1cc2b0804c80e7 0x226470c809f0d62 0x260c42a883110ca)) (q (w 0x20e2026c87f06ae 0xeac04986fb00a2 0x156c010804c80a3 0x3074118855d0aaa) (w 0x1ce2b0809c809b 0x15740398c1d1239 0x136118804d03fe 0x132039c55d090d))) (q (q (w 0x2a4a026c2310662 0x5dc42640938502 0x27641488611076 0x48e4c0811708e1) (w 0x260409180510ffd 0x48e4218051813e 0x3620bbc53903c9 0x260409186b50d1e)) (q (w 0xccc24340d9813e 0x152c666886501b2 0xf401083271062 0x74c2aa855b0af6) (w 0x13419c82a70aba 0x27201ec6a9003e 0x1464c1899f00a2 0x1cc076884314d6)))) (q (q (q (w 0x156c2bd83270666 0x7c0e9855d0aaa 0x8401e854b009a 0x18d407b887e80e7) (w 0x16f4544866b096e 0x15742a5889900a2 0x210c418855b0aaa 0x152c010803d03a6)) (q (w 0x157400f804d0af6 0x81c401405180e6 0x157401080511062 0x42c188888680a3) (w 0x91c1928c3d0936 0x12dc25186350b46 0x1aa42de8a890cd6 0x2f5c2bd81cd0456))) (q (q (w 0x13401e807300a2 0x7e2ad8555003e 0x2f5c6068c3d0401 0x156c00f8381064a) (w 0x152c010803d03a6 0x155402681cd0aba 0x1574418805100e6 0xf615b87f8803f)) (q (w 0x26a026c32d003d 0xf7418b82f70326 0x34e2028c11709fa 0x169c4ba862b0aea) (w 0x2d14221884b093a 0x1ac400f81d3009a 0x2da445240738d6e 0x23843c880728137))))) (q (q (q (q (w 0x21742d481171482 0x134060884b1016 0x7c116855d0136 0x2292039c6b50d62) (w 0x221a04ec64b0c9e 0x13645ac862300e6 0x26c0268b45093a 0x155435886b5013a)) (q (w 0x13600f822d0aba 0x1ce5a2849d05bd 0x2f5c028409d803e 0xb5430b8207060e) (w 0x202a028c887106e 0x212c43680510042 0x333404e809b065a 0x74c2ae85550ab6))) (q (q (w 0x146026801f045a 0xcac16582c110b5 0x202410381170642 0x303441a88851092) (w 0xd5c61e83468137 0x13343ba83210656 0x276606867f040e 0x19d41d283210079)) (q (w 0x26c606809d0ffe 0x13344f28832807b 0x9543fa86750b52 0xf4414882d18ba) (w 0x1cc606867f0136 0x15740e9804d00a2 0x8400f855b0aaa 0x19544c0401f8a96)))) (q (q (q (w 0x1424564850c807b 0x14619586a4809b 0x161a039c3b30209 0x214300840706aa) (w 0x104412585d90472 0x1d8c63782e88137 0x366597866e813b 0x210a07bc5271301)) (q (w 0x110417441058a96 0x5c41cd895c8217 0x3de36b861901ee 0x7fc098801b03f5) (w 0x204433b88228037 0x191c70a86a28247 0xcb4118801f039b 0x186436b80f70126))) (q (q (w 0x5c40a388928403 0x80426e84db169e 0x1a344c0855710ca 0x173c323866d096e) (w 0x3dc30c86d71526 0xf4c5e7807c828f 0x19b40a38a93165e 0x3dc4c08041065a)) (q (w 0x1f630c86d70c8e 0x8c43368b4d0399 0x3dc4c08093065a 0x1f430c86d70c8e) (w 0x91420a8d3480fb 0x5ac0a7409384fa 0x3de2fa836313a6 0x21440c28d191021)))))))) (q (q (q (q (q (q (q (w 0xa9c2d7414784a6 0x103403381a0829f 0x160a06dc0db1242 0x152c40740198032) (w 0x25c125416b860e 0x1874174409784d2 0x1020b8c75f0e26 0x227a0c2c619058a)) (q (w 0x1bcc2128777092e 0x2340c1853702ee 0x13c08f86d482ef 0xa4401a81e5101e) (w 0x1bec2a580bd0176 0xdbc36d892702b6 0xfc404682f70756 0x208c091829b089a))) (q (q (w 0x2e440e8229101a 0xf2a01ac30f199a 0x172426484c504de 0x37fc45283d90ae2) (w 0x1ddc1d5807d0cee 0x1be437986fb124e 0x2340c1853702ee 0x3564419404f861e)) (q (w 0xd4027883718c6 0x2e4352830f199a 0x134c25840358182 0x109a027c01f08aa) (w 0xe1c06b40b98d62 0x1162aa80448177 0x2f62aa801f1be1 0x30621b81250909)))) (q (q (q (w 0x35e20c820f07e1 0x67c2ac8d250f45 0x56e1da8c548247 0x23441941778bd6) (w 0x8c4e341a18fd6 0xd9c01d83a0839b 0x8a621881cc8403 0x2e2202fc9bb00bd)) (q (w 0x4d42b74247828a 0x94e2f98cb88497 0x9561b683cf06a5 0x95212bc2151961) (w 0x96600f8a9b08aa 0x1de050821b00ed 0x96e10a855d1869 0x2252130c23317f5))) (q (q (w 0x12fc24b426f8c62 0x30dc10b85c2853b 0x30414842a392b6 0x30611f836f0e1a) (w 0xa0413f839f0c29 0x9fe08b84ea847f 0xfc428884150e7d 0x241c29a853305fa)) (q (w 0x11dc17542818756 0x143428383a30a1e 0x1ddc27a85028553 0x7942b986f30746) (w 0x14da154c2a902fa 0x37a05bc0b71232 0x18e215bc5e9082e 0x17dc4d842c18986))))) (q (q (q (q (w 0x3de1a780f6858b 0x2a167c36d01b5 0x17dc16740f581ea 0x14442898954859f) (w 0xb5e5f7889485ab 0x1fba0bbc6b702ed 0x20020e3c99f038e 0xb7e40487d7044e)) (q (w 0xbe62af821b1761 0x1aaa185c6b50489 0x60c36e43118042 0xc4a19bc3dd05ee) (w 0x153447084bf0f06 0x1f444b87e9011a 0xcdc6d043399126 0x1c4c371433785ee))) (q (q (w 0x224c2b887e8868f 0x98e15a826286cf 0x18620ecc1d902e9 0x24003804111e6) (w 0x1d7c1f6854c856b 0x49c3c1877711c2 0x19042f880e4870f 0x36dc5e3895c81cb)) (q (w 0x13821cdc01f17ae 0x19b43548a8f0b76 0x155c00f862b08ae 0x13bc020439f8736) (w 0x10416682c91512 0x199c54742cd80fa 0xe6c2ab839f059a 0x1124166c01f0d52)))) (q (q (q (w 0x81c1a0439f8082 0x224c09380211006 0xe7c2da88311086 0x1f41648873096e) (w 0x155c2ac8041003e 0x10416686250cda 0x19ea166c07d0caa 0x2c9c43243418982)) (q (w 0xb8400b8764873f 0x7c1a08872802f 0x20c44218127002e 0x155c1cf88650ab2) (w 0x21cc166857b0736 0x7c020807d0592 0xe6c2ac88310d06 0x8c200bc2cd0af6))) (q (q (w 0x17a40ad42c9957a 0x331c449415b8c82 0x155c2948504859b 0xa1c1fe43418766) (w 0x190419e83c90572 0xcf659a866e850f 0x22521cdc4591129 0x18bc44a439f8c5a)) (q (w 0xed647988948743 0x22521e4c6170af9 0x185c16843d18c52 0xf4e30b846685a3) (w 0x9f2122c6410489 0x1904332427d8c82 0xf66320866087af 0x22521f6c4551129)))))) (q (q (q (q (q (w 0x185c23243fd88ae 0x10c630b8468884f 0x181a219c6271129 0x190430144378c82) (w 0x110e320868a887f 0xb1a062c6410189 0x190434442c78c82 0x113632089528893)) (q (w 0x225217bc64105ed 0x190417e445593d2 0xc5e320831685fb 0x1e0222bc6411179) (w 0x185c57444598c82 0x1196509889488bb 0xdba1adc64106b5 0x19041c7436f8c82))) (q (q (w 0xe9632083a4871f 0x22521d5c6410755 0x19041ee44678faa 0x11a65a6889487bb) (w 0x2252236cb331129 0x2fc444a447597e6 0xfc632083f088ef 0xfca242c6171625)) (q (w 0x320444a43f38c82 0x6ee0dd88948923 0x10ba204c6410811 0x2fa444a442f8c82) (w 0xe461c888948937 0x225224ecce51129 0x190422744a392ba 0x11e63208478889f)))) (q (q (q (w 0xeea230c64108c1 0x190423843bb8c82 0x120e320848288e3 0x1232156c6410559) (w 0x185c018448d8c82 0x20e30b80828063 0xcd21fac64107e9 0x190427143358c82)) (q (w 0xbe320802e8953 0x5b205fc617017d 0x52444a416d8c2e 0x21e32080868293) (w 0x2c42045c08b1129 0x190402144ab8c2e 0x6f630b81bc8087 0x10e2261c6410a69))) (q (q (w 0x25dc44a44398c82 0x13765a2889489b7 0x225219fc617067d 0x1904090431d863a) (w 0x9601288948243 0x42270c5dd1129 0x190430640118c82 0x13be32085fc89c7)) (q (w 0x222278c6410aa5 0x185c6f840898c82 0x13de30b861889eb 0x16aa27cc4f91129) (w 0x185c30744fd8c82 0x13630b804c8a07 0xd7a04dc6410135 0x7c44a435f8c82))))) (q (q (q (q (w 0x24e3208092803f 0x25a075c0eb1129 0x17c44a40978c82 0xa06320828080bf) (w 0x225212cc2591129 0x13c44a45119422 0x30632080c0809f 0x225206bc64101ad)) (q (w 0x19041544045808a 0xcde32083368553 0x6b200bc0171129 0x1574259452b9816) (w 0x14d61cd89a68a67 0x14de6e085b50ee1 0xbbc266834702c1 0xd1e44b88431006))) (q (q (w 0x126229cc2bf1041 0x1ddc122453b8416 0xd44245839c8aa3 0xcac5d189dc873b) (w 0x154e470836e8917 0x15ce28a86750811 0x15d634086850811 0x22121ddc08d0775)) (q (w 0x175422145398a72 0x160620e82c68afb 0x13c201bc03702f5 0x2a2c1c5eb050e) (w 0x84e2ae82130396 0x165616389070755 0x205a2cbce1b1035 0xa64148459d8406)))) (q (q (q (w 0x77c08f86c1046a 0x162c0f342358bd6 0x524077849c8523 0xc2a077c47505ae) (w 0xe40b94299928a 0xb5e2ac89628073 0x26b21ddc29b0775 0x237c0a1447581e2)) (q (w 0x101a07bc55b01ee 0xd4a2c5c0a311ba 0xf3c1e48a3307fa 0x17dc2d28557039a) (w 0x1a40ed459f8046 0x16841d545a580c2 0x1d610e80748b43 0x12ac18f83371061))) (q (q (w 0x5ec0ff821f136e 0x74002810f0ca6 0x2d4597840f0a02 0xf3c213848109ee) (w 0x55401585570046 0x876684854b01e2 0x26e4136822f05a1 0x88c0bd422f890a)) (q (w 0x742138481043a 0x8c1e780b5165e 0x3c40aa802b0aae 0x14b43f4421d8a96) (w 0xe5c06c426d9062 0x2d410e83fd06a6 0x8c01581cd079e 0x152c2ab80f102aa))))))) (q (q (q (w 0x12fc14c82e881b3 0x1104087821d912e 0x5540e6841110e6 0x3642a5855701e2) (w 0xb4669688308533 0x7fc0bd42998532 0x237423d8481043a 0x110408780d90532)) (q (w 0x104400e80b510e6 0x152c0788155039a 0x1fc35240d98aae 0xa42cf80d88533) (w 0x152c07881550056 0x14241d6807e81b3 0xe540bd407f8aae 0x1fc27d8529080e))) (w 0xff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11946385495),(1,220453289410566),(8,36876296191802409761366045),(11,136904163942514),(12,59485184133954048623355368225202864200),(13,8191070525189627371553),(15,14967038066),(16,1826969),(18,571995099381985655736910659698),(19,999917878961627271),(22,1035927979517337616),(23,549711573584510951508150583318),(24,41875550215019021170774882656469893176),(25,86871620321313),(26,76171181784531529005228049),(27,7969714099905478402183),(28,6235720156976914792583),(30,1785979),(32,1458299),(33,36876296196323604930478106),(34,986406525491798130),(36,1286202),(38,67103463626397585247453299),(39,968391028141899890),(40,99516406693921),(42,224306345467980),(44,1080990366620844071),(47,74961555222845776997793906),(55,85837127731335800146763787),(57,8191340770858311590027),(58,66496713050082214595928203),(59,6494033124102673408139),(60,138554640228521),(62,16711630971),(63,20006656671371880122661388887502735111501573603464),(64,918831641232777354),(65,74962256293718162583183475),(67,5030577369506425337295210692460576),(68,5111697105610750414260942714421280),(69,990912328974811250),(73,15054128499941211496480),(75,4501469468181418926091),(77,487334531986583712861928585806395407261738),(78,129666444702583427904978966),(83,8892330556458223673479),(84,986376289995858059),(87,8080642294215360282803),(89,113260302041231),(90,963870386419859607),(91,37781108803955435071840270),(92,37783433390989184003178558),(93,230281330858954635311359008774),(94,14967038075),(95,8191336271652905345139),(96,396177688867382885989830836238),(98,193520221159456),(104,7674638252319962136712),(105,1117024663345430617),(106,932356183070220359),(107,36876296178302608008749073),(108,71939166904861053305471127),(109,589329282357251020144835682502),(110,8191070527389254688902),(111,37783433363951090477039645),(112,51509897184882402690535419521808809990),(114,4501361372442701062170),(115,9664602193),(117,1017931725836279922),(118,14967037982),(119,8338914727845095194738),(122,116008879734918),(123,8892299034010014236811),(124,16980582641),(125,2072634),(130,54),(133,1540347076943732758),(140,76472638732920062094139546),(143,1751930493697449994),(144,36876037923889975262691350),(145,986376289995956359),(146,265742618007527463),(150,589326561720691505273985187974),(153,62871558931738411075223692),(155,1035913683048046683),(157,8191286701821508427915),(158,8892330556458291216526),(160,4612231017210393067552),(161,8892330559207405863110),(163,8043618172539943247899),(164,124255217016946),(166,66499000662520686651261062),(167,132506654998697),(169,12765709898993713274909),(172,1085487920612253835),(173,36876406930825195200954416),(175,986402128519151755),(181,702628066148712473),(182,8080637788417044865139),(184,8376924879037196996799359030321174),(187,4501514517922997321776),(194,12550840443),(195,11342684305),(203,999920078253867147),(204,4464634533977927385120),(208,1080950781652107279),(213,963870386419859479),(214,91282754466638706917031950),(218,113643565487816607464349721),(221,986407080079450226),(222,623997044287575774020696080499),(227,871584749912809560241613758496),(229,8191322730618527293575),(230,8781650092566124880007),(233,14967038063),(234,986391133134405766),(236,8154433746070332948626),(238,508956791510655001),(240,6288294726163235607563170987892763),(241,10551816850933027127318),(242,10551816850933027127310),(243,10551816850933027094542),(244,10551816850382935736334),(245,932333094467477639),(246,9298280541963484414134),(247,589326562126542396194884272263),(248,13651153631026661179442),(250,16926990787607296603275286),(256,70125667467950870095929479),(258,846849518421072249273056411654),(264,999886538988003475),(265,7932820615057198170257),(267,999886538719502471),(270,9149976918812864544790),(274,12765561280206010277919),(275,1657391190909968401),(276,72846562281873420386967687),(279,6899902023371748098163),(282,50180648906686976360943037997042032650),(286,27808651527885493341773846),(287,72845455270044723861192849),(288,1540279456911474758),(289,4422075372650132829175271901478974),(290,193519952724000),(291,69823804979453883109859479),(292,1040449725315334286),(293,999917325447807129),(297,132506655088799),(298,589329282357246514895873704078),(299,999886538987913355),(300,589329282135885583262109778034),(301,118208171581587),(304,1040455773166624807),(305,11585104780670016069658),(310,10552249258071986274326),(311,1099002567986659442),(312,1414197357163397146),(313,1085498366912733360),(315,986375740105891990),(318,193520221224992),(319,10551893424771143295001),(320,1010195948353062117724576284697),(322,1585329197147168785),(323,302092130261496146496590102543),(326,11585104749883086422042),(327,1040450275608092807),(328,217903744076348815426325757966),(329,12765696388745191309338),(332,4462635240702258577768729472483361),(334,12987070844371237863453),(337,8191196629828960985233),(340,36890519250702680100637478381846519822),(341,12765696388745191374874),(342,517974434247008282),(344,8043600154838469697559),(346,12550561915),(347,37783433377461339603337245),(350,12765696388745191374922),(351,1558295504352665629),(352,12618117929805699014681),(353,1288061931101593622),(354,1044962121573064870),(355,193520221225040),(356,98967590527121),(357,708167595791297905581151739926),(358,136355549855849),(359,8523395679932775006415),(360,10604380193),(361,136903694557344),(362,213311497658440),(363,986391133402873998),(367,111230326025517930854096920),(368,1540279456911376406),(369,1540278906820018198),(372,1540279456911474710),(373,12322920481182758551566),(377,10551947467966604615705),(378,12322920481182758518798),(379,36876296061183177093464078),(380,113810125013137),(381,33247231097987758528053265),(382,4501501000527582314528),(384,1842038771873669164),(386,1751932692720738310),(388,139104395452569),(389,1585333595194130464),(392,1949849),(393,1585329197147226129),(394,10551803340134145040406),(395,36876296061196372843839510),(396,13577366650333441097805),(397,12987070839973459787793),(398,5132066196407177258794358958088306),(404,1139513522008572042),(410,1711436585126035515),(411,3772914467097298744610638704926742),(412,594267439220810896023167959071),(413,10551947470165694996494),(414,108208048306896018057248806),(415,7490220367124035100787),(416,8080619774019407945867),(419,5030488237821382937402502224723988),(421,1121528813870252177),(427,138553096355963),(428,4501514509126837190688),(429,227057339318334),(430,4612095894375949918225),(431,302093943871816199050220724249),(434,589329282357264529294382735502),(435,1360219038525243423),(437,26296202859679909463449626),(439,237502699782206),(441,10551929466762301792281),(442,26599578080272879938953242),(447,999886538786676878),(448,102814941642785),(451,874019218673991593613242662943),(452,131955422773392),(454,8781636581217151434894),(455,230905630015550),(456,1049459124130234482),(460,1558295503815794717),(461,120410953375858),(462,995412626375909526),(463,134155586650226),(464,134154512908402),(466,228706606759998),(467,8322482288),(469,235303676526654),(474,842271545871089778),(477,4501514517371563532305),(479,1040450275608486038),(484,1859699),(485,4575283473772280610860),(488,124808731189362),(489,981901281160478835),(491,1693419987324829752),(492,1693419988130267192),(493,102262299353139),(494,36876296061183177093496854),(496,113261577347153),(500,6774859662702258768415709498835023),(502,118211795902578),(503,4464634531778367258656),(504,4501500998328022188064),(505,4058698077414565044253),(506,36876702105765167061516344),(510,120410819158130),(511,64684246689392452439261318),(515,936862535504150670),(516,4501501000527045443616),(525,36876702132791713634910270),(529,9150269686871960772624),(531,963886882650996851),(534,37781108803955435071840278),(535,27808245609429035710103574),(536,981902380672106611),(537,134704335839346),(538,563013732478443582),(539,13577312605488510795824),(540,91282385720948003520774158),(541,36876702105756370431623200),(542,1585329197416046624),(543,13577312605488510992464),(545,1711436586065690716),(547,36876702105758569454878752),(548,1711436586065756252),(550,1711436585663094876),(551,4058693567766616866845),(554,986406529451376754),(555,26599319789814406535397398),(556,36876296178307006592376863),(558,67103426741923787801411699),(559,7564079388915934544008),(560,3357703772269288071190),(562,9187564043225643262066),(563,124259109585010),(564,9335174018015335997554),(566,8191345281052122964082),(568,549482587396235286),(570,950373331500195983),(571,1017933926738862194),(572,4501500984032223379494),(577,36876296191812307379290138),(578,6899902032168378056819),(579,86871888822305),(581,132501822742681),(582,20605508688253789596181387704193761312),(584,9298276030114096889970),(585,8892371094903123992721),(586,86446239720610821031845910),(587,1585335794216992797),(588,37783433363955488523550749),(589,8338874179505261527154),(590,986406526230118514),(593,139104932790386),(594,981886983817895994),(596,4058693556219932827670),(605,1292601818437910557),(609,1585317101915709472),(615,36271058496239748084465688),(616,136903762043084),(618,999919527625449619),(621,1139547610493419634),(622,136903694655602),(623,132503701979296),(624,1085498914386649202),(625,1585333595462623264),(627,2072604),(628,16174522513),(629,1288072926284996630),(631,36890519112057023584978922045796778006),(632,36876296029657429610512398),(633,1292580927314640918),(634,14630740083),(635,1007731),(636,9187464955233519591538),(638,36876517660845726235082802),(639,16174489745),(641,1103501769634365555),(642,67103500542408132071235723),(645,30830707804499984368852998),(648,8191340775807120490610),(652,968361891486441614),(658,118208171548814),(659,139103053766856),(660,121510733349021),(661,747788326878316770071232888870),(664,8523368657784717566090),(665,972895730300870806),(666,67103463630903383898013810),(667,136904835711087),(668,104581233963596472277155899),(669,37783433363955488523526169),(671,120407194837134),(672,28110587807869520008265734),(673,11437373169657520111647),(674,11437373169657520209951),(675,11437499272096421175318),(676,517507299247044817684809220232),(677,183),(678,10551929453568162258958),(679,9187564043226314096808),(680,226505301557280),(681,157788106768446),(688,11611119761),(693,62871780292669494613074056),(694,230281935322067132098109628426),(695,999886538786676886),(696,1360149212691685393),(697,4612181464419546939424),(698,37783248896526297508331552),(699,1531932),(702,14020088513049064480813),(704,1585329197416120397),(705,302092130372176610939182989334),(708,837755296490463263),(709,7822351843439678726283),(711,16174489616),(712,11585104777371481120794),(713,93695994050526330417889302),(714,4501501000527582462014),(715,10470162465),(716,10551816850933027127313),(717,1292600167224393754),(718,981870486713802783),(720,36876296173800658185994262),(722,8117481711128026448011),(726,1585335794418778144),(735,69823436013043914066174088),(740,1585329197415661585),(741,1585329197147611168),(742,26297162157928485549760526),(744,2312338313090069833496874815930374),(752,76170517976490847184847002),(753,302092432677549112876117409814),(770,3283912300070531317766),(772,8892262997513259442315),(773,9663930383),(802,61479310125936853532365404653599686696),(809,63),(810,14631264379),(811,8080394567646136377478),(814,8191340745017036841105),(828,1007649),(829,1826840),(835,14966571041),(841,10604478497),(843,13208413754460270542886),(846,11437499272096421175334),(850,86871888756769),(860,213856219643910),(861,589328980125787104889837568134),(862,216055242899462),(865,220457719136328),(867,224851335921670),(868,224853617901608),(869,3449143),(870,3481969),(872,3547451),(875,16912957563),(880,3350805),(882,3449113),(883,3514649),(885,3416349),(888,3547421),(889,3383583),(893,3514655),(896,4427475311459307946008),(897,3187043),(902,3547439),(905,3383607),(909,3547447),(914,3350841),(916,3416379),(917,12483256435),(918,1414193508872806426),(920,10551929453568162258970),(926,222656742391880),(928,3318091),(930,1540278906819895321),(931,3099404326940615180298),(933,9298140900131283918875),(937,3514703),(939,136903694917843),(943,3383639),(945,3514711),(948,3383643),(951,3514715),(952,15436726383),(954,4612181464420083810336),(966,3449191),(975,1966191),(977,986376289995956366),(979,3416435),(980,3449203),(993,86441553801710807428620317),(1107,12322920481182758551622),(1108,14832836817),(1109,8781650092016033448017),(1110,8781650092016033931406),(1111,16108011631),(1113,1117019161626460249),(1114,1117024659184681049),(1115,3449209),(1117,119311441690777),(1123,16175128798),(1129,1080950781651853342),(1131,136904768684149),(1133,71939277598836844201033870),(1134,116562259992721),(1136,3547423),(1144,6235720160275852370055),(1150,1288059732078305294),(1155,3514721),(1156,16174620832),(1166,1135009372759654556),(1167,37783101318056363772248104),(1168,1040449725382910154),(1172,932332543839166598),(1176,3449175),(1179,1139544862251253964),(1180,2547999),(1181,7896026205551691227270),(1184,9335052420824927125704),(1185,1117010367546597430),(1187,3416445),(1188,136905573982361),(1191,8191286716664982528139),(1194,213310893555784),(1195,1621356895795740712),(1197,8191196629828960985235),(1200,102815008776326),(1202,1818735),(1203,986402131471908998),(1216,14631256187),(1217,12483543103),(1225,66196252509633430609363084),(1228,16107036775),(1233,131955691233424),(1235,8191340772507981660298),(1236,1035947773277192231),(1238,113810124980367),(1241,963870386017198219),(1242,118208171532426),(1245,102266796662930),(1247,1693419988129865753),(1257,132505379938511),(1260,968387732693991562),(1262,11812462745),(1266,4501514511326464565310),(1269,1040449725315760270),(1276,8191322758109539254407),(1284,1417376),(1287,71939277553793147855814795),(1291,999917328870744214),(1292,819734300642762767),(1293,8154384215269987958920),(1298,999919527894032538),(1302,71939166918371302432096395),(1304,4612181464419681255486),(1305,1071983718934585510),(1306,139104597278893),(1313,27506272503543844001349638),(1319,1040449725517127830),(1323,1657386792527921231),(1327,11342708881),(1332,119861331779735),(1337,999917878962176135),(1344,37481017459623294560436276),(1348,136904701575337),(1352,1121530463808970968),(1357,1040450275608510671),(1359,7464233779847732961745848897241160),(1367,968389382498336903),(1385,4132561611054912176172),(1387,109411541598346),(1388,11544101021),(1389,10738704529),(1390,131952670933136),(1391,999917878961135639),(1395,972895731106177177),(1407,116008611299462),(1409,16979853457),(1412,83022926962826),(1415,8523395679932774531207),(1419,968358042658750598),(1448,999917328870719511),(1451,8191340771957957787802),(1456,1044962122311327951),(1458,1711436585998639196),(1460,2072744),(1465,8191345281055679996051),(1468,9298244511517264969931),(1473,7933036814230610911367),(1475,1376413),(1476,8523413693780991590534),(1478,7379494858986439647366),(1500,116009685147786),(1502,9150404803113427607606),(1504,16175055055),(1505,1842004685268148230),(1510,981904030141407378),(1513,11812462737),(1515,16913219707),(1518,12617969311018801094687),(1531,986376289995923603),(1532,968376734960574611),(1533,1040455773166624934),(1534,8191340745017036750987),(1536,716156463526068362),(1539,1049465171377447046),(1540,1035947225669755014),(1541,113260302041103),(1548,1134992876326101023),(1554,995415378779332754),(1555,131955220938833),(1559,1116978479696125980),(1560,1117012564556595289),(1566,138553096110173),(1574,6530908598401405993108),(1576,549710667370013839713662861458),(1584,15503966415),(1590,136349643120727),(1591,136353804386393),(1597,14362542169),(1609,16443080872),(1613,119311374590104),(1614,11342651537),(1619,85772108693537),(1628,15973703839),(1629,8781636581767243153550),(1635,136354877808745),(1644,986403781008244890),(1646,1841989291971141638),(1668,1884271),(1679,1117019163639873575),(1681,1085494517682217105),(1683,11812413585),(1684,1687663),(1686,9663946783),(1687,2892057),(1690,224308761436232),(1703,15973703887),(1710,132506722099345),(1711,1139512972521398418),(1721,837748699420696607),(1732,14020647011082119888988),(1737,100061396852759),(1760,16107815023),(1767,224306613780509),(1780,136905372786904),(1792,136905372663977),(1804,16913219677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2014705 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec19982d30921 0x5a4213832515ba 0x5ea1cac0f10212 0xeac3b182e9096e) (w 0x1fc0d489bb0082 0x194c3528051072a 0x2d44398441021e 0x17d42f2801d000a)) (q (w 0x554011802b0af6 0x152c06c85f701e2 0x12fc68f405183fe 0x11ec240817a80ff) (w 0x120401b439591ba 0xc944dd43cf88f6 0xba43b183ab0082 0x43c01b8427896e))) (q (q (w 0x2d40ff88730882 0x802255c0f102aa 0x5a4100c23104be 0xf3c1a984ab020e) (w 0x33c1d6808104f6 0x1441ca84070192 0x7400280b503fe 0x3c40aa80230056)) (q (w 0x152c06c86530bca 0xd4c083820080a3 0x33c1d6808104f6 0x5a446e84070192) (w 0x7401580050902 0x109c04041078046 0x3240678037075a 0x194c0838395080e)))) (q (q (q (w 0x2d44398441021e 0x8c015801d000a 0x3642f280f102aa 0x152c05a82230a96) (w 0x8e414d82fa806f 0x224c42187e91112 0x179408788310103 0x152c06c85f70bea)) (q (w 0x101a01bc03700a2 0xac00283b91346 0xd442a581550046 0x146078803708c6) (w 0x4f2067c1ff0531 0xac00283b90042 0x55405a80510046 0xdc23183510a96))) (q (q (w 0x84114405181e2 0xac0f740d98bea 0xdc23183510046 0x41e2a580f102aa) (w 0xba44a1807f05e1 0xdbc15787630e36 0x15ec5eb84670756 0x17942fb866d126e)) (q (w 0x1fe1a888730ca6 0x36403f8021020d 0x118c218847f00a2 0x2d401b8bcd184a) (w 0x3c4220810f02aa 0x87c0ed40378a96 0x2d60788b0880a3 0x2c09c803304d9))))) (q (q (q (q (w 0x1bec05a840711ba 0x2ee45fd88af0756 0x13dc078810f0ca6 0x114c0a1839b0792) (w 0x2d601b855b095a 0x13dc06cc3bb0fd1 0x68410481e6820f 0x23417b41a18fd6)) (q (w 0xbda0f7c7e70412 0x41c42142019432 0x1bec41881a103de 0x162c3cf8b890756) (w 0x194c0a180b5000a 0x12b42ad854b021e 0xe6c1e484f708a6 0xcc10040b5806e))) (q (q (w 0x7bc0d08139020e 0x1bec078810f0016 0x194c27b88af0756 0x2d41d98bb917f6) (w 0xdc1cd854b0792 0x274c0e6800a820f 0x156c07881070bea 0xdc05a83b308a6)) (q (w 0x29e053800a820f 0x200433683071a3d 0xbc431082390c6a 0x4e442a82b90a8e) (w 0x1c6c3d4822f0016 0x22bc1b7838f1086 0x43c3298107014e 0x12842ad80f10882)))) (q (q (q (w 0xeb41a9850109ee 0xecc5dc8bfb08a6 0xe6c2a583c9016a 0x952053c831006e) (w 0x36c5dc85311466 0x156c2fb84ad0942 0xa45c4824c816b 0xa601b83c90a96)) (q (w 0x41e24a80750595 0x16c203813d1345 0x16e0ed80750b4a 0x7a415582870949) (w 0x210c02d81470b3a 0x806329810703fe 0x7a4421828710a9 0x1bec3b7820102fa))) (q (q (w 0x140a58d090756 0xf4220810f0ca6 0x11f424080f11062 0x156c25084ad08ba) (w 0xdc0148bfb014e 0xd120f4c54b0792 0x2e0c24381db0186 0x7fc067800b0272)) (q (w 0xd441dc847d0902 0x156c25084ad08ba 0x3c40f481c1006e 0x15cc61840c3814e) (w 0x24dc336874b07e2 0x4f420888af07ba 0x194c0118139080e 0x2c01e855b021e)))))) (q (q (q (q (q (w 0x20c40f483b90186 0x11f41a880f10a06 0x156c25084ad08ba 0xdc0148bfb014e) (w 0x5f411740c38792 0x8c09e88af07ba 0x3c408786530016 0xa45fd8831007a)) (q (w 0xee4061854b0792 0x1284256845d06a2 0x33e05380370ab6 0x33c00581390701) (w 0x33e061803701e2 0x206a02dc1a500b5 0x16c2ce8c1902a6 0xeac3b781ff064e))) (q (q (w 0x5f4242405b8ca6 0x706035865307ba 0x104406289371879 0x1ddc0e08407027a) (w 0x194c17b808506b6 0x70403a87e88383 0xf7417b817d011a 0x140a58d0900b6)) (q (w 0xa45fd80c3019e 0xf241a8848108fa 0x43c329845d0a06 0x156c2a580f10882) (w 0x29c01e84ad0942 0x382014c831006e 0x28640468099005a 0x16e187804b0ca6)))) (q (q (q (w 0xdbc1ee82f70e36 0x88c06440758ca6 0x1841a9803f0187 0x2374051858b075e) (w 0x1d64578074807f 0x2d84064c3d1063d 0x103c12c806b072e 0x33e2ad85f701b6)) (q (w 0x1403280c91711 0x18c50740c9819e 0xfc03a85f70192 0xf4250855b021e) (w 0xfb407b8831014e 0x52c01b84ad0052 0xfe078854b000a 0x143c43f823d10a9))) (q (q (w 0x59c2b540758882 0x51c083849502ca 0xeac1ee86fb02fa 0x43c32982cf115e) (w 0x1252064c03d0ab6 0x23743cf80cf8aa6 0x194c01f80750192 0x29c01e84a1021e)) (q (w 0xa41f680f71062 0x140a58037095a 0x34b201fc0f10a96 0xa41f6883111ba) (w 0x68203ac03f006e 0xeac37d81ef01b2 0xd4a064c653115e 0x162c1d780610266))))) (q (q (q (q (w 0x1d416780c90146 0xf4250855b021e 0xfb407b8831014e 0x52c01b84ad0052) (w 0x210c0ff80f1000a 0xca01fc54b007e 0x33a019c00b0272 0xf408786531a12)) (q (w 0xa41f680b5014e 0xdc418803f0066 0x1744177406181e2 0x23411c87d705e2) (w 0xbdc38d80531432 0x1d60f7836f07ba 0x2362fa89d30399 0x3409c8d0900e9))) (q (q (w 0xcc030830f0016 0x152c078810f0ca6 0x2d441880a7007a 0xdc01483ed007e) (w 0x117c1a180ca8067 0x8c5c183b907aa 0x237401f80a7003a 0xdc01483ed0066)) (q (w 0x7601f80f10016 0x1542014c55f129d 0xba420880338ebe 0x21cc0a88c6f039a) (w 0x157c0788441021e 0x118a01bc54b003a 0x22201fc351075a 0xdc07c8a911a12)))) (q (q (q (w 0x194c2fa840d0822 0x152c0a880ad0056 0x13dc00e855f01e2 0xeac336809c806f) (w 0xff427b80370f3e 0x43c329847b08fe 0x1d1201bc8730882 0x200c07384c10066)) (q (w 0x23443988931086 0x14fc0fc821b006e 0xfc05683b90a02 0x3c422081511366) (w 0xce00e854b0abe 0x740a280f112cd 0x740a28afe806f 0x1d629c885a80c3))) (q (q (w 0x1d44df82df1009 0x30f415e887e8113 0xc7c31a80890946 0xeac3b7857b073e) (w 0xd6c3ce838f116e 0x4dc15e4089915e 0xabc17889a90472 0x1b2c1d5876f0112)) (q (w 0x1722044c8af071e 0x1f7441f880f0a2e 0xeac4838089108a 0x8546308653115e) (w 0x1a403581f90436 0x43c5e080610156 0xf41d1854b0882 0x157c25084ad08ba))))))) (q (q (q (q (q (q (w 0x18600e8033006e 0x1ae00e854b048d 0x30ba043c2bd010d 0x21c1f88c310a2e) (w 0x17d420684110cda 0x22632983ab0ede 0x24dc3368c3d010d 0x34241d5876f0112)) (q (w 0x1a40fc821500d6 0xfb41dc83c90156 0x1841a8847f08fa 0x11043298037007a) (w 0x128400e83a30abe 0xdfa019c033095a 0xee403480ab0abe 0x740198135007e))) (q (q (w 0xcc098896701e2 0x3002019c01d01e2 0xba01bc01d01e2 0x51443988030982) (w 0x157c087803715fe 0xffa01bc033003a 0x742af81f901e2 0xde01b80050a96)) (q (w 0x101c27b84110811 0x143c01b84ad0736 0x179400e855f0a12 0xde019838d0ca6) (w 0x194c2d080d50811 0x3c44d6803680c3 0x8c4944037803a 0x6c457f4023881e)))) (q (q (q (w 0xba2035c01d006e 0x21e1d5876318f6 0x2260208d5f0dad 0x2242208653010d) (w 0x1ac0a2813110e6 0x3c4087840f0bca 0x7cc019854b0abe 0x2b5c01b801d0366)) (q (w 0x7407880370362 0x87405588aa806f 0x157c3cf84650016 0x43c32985a10bee) (w 0x29a4019801d0882 0xddc218887306aa 0x3c401b8463069e 0xdc01e802b095a))) (q (q (w 0x3c42fb802280d7 0x74019806b0abe 0x102412b8c3c8047 0x2f5c055855f0ca6) (w 0xd1410c8422810f 0x119c46e408d97a6 0xc5c17782af005a 0x15ec14a829b011a)) (q (w 0x194c2f2838f0d96 0xb46638176805b 0x34a016c6530822 0x2ef401688b5026a) (w 0x29a432983f10946 0x17942038411010e 0x157c055813d081e 0xdc019806b0046))))) (q (q (q (q (w 0xf4087801d0a96 0x11fc03f4023806e 0x4f4016cc2508c6 0x2bfc0568145081e) (w 0x3c4220810f0046 0xcc2a5801d0abe 0x8e035803714d2 0x7421880871369)) (q (w 0x140c2fa89370bca 0x8c1e9847d06a2 0x101a03fc0f1006e 0x1ac03f84111252) (w 0x8c21881450066 0x4b400e80f1006e 0x1ac0118431028a 0x157c0788033006e))) (q (q (w 0x14040fc4023803a 0x742af86aa8067 0x7fc2af8bfc806f 0x1ae00e80ab0046) (w 0x1a41dc89b5007d 0x157c078840103f2 0xdc01181ff003a 0xddc1a7846280ff)) (q (w 0xae07884ad0056 0x1fc0158475080d 0xae01b85f7003a 0x21ca03fc4750039) (w 0xd5425680890b42 0x1fc0fc84070366 0x3c4220810f0ca6 0x8c0ff801d0abe)))) (q (q (q (w 0x152c01b802b0bca 0x1fc200803280ff 0x7fc00e855f0056 0x2a015c0370046) (w 0x2372019c0f100d6 0x31bc653806b8eae 0x110443982e9096e 0x1d8c0198131028a)) (q (w 0x1e8c0d980890756 0x152c078810f0ca6 0xac1fd81f90bca 0x157c01b802303fe) (w 0x11f449b4033803a 0x1d4266816b0062 0x6fc2c5847f07da 0x194c1d5876f0882))) (q (q (w 0x200c1058961007a 0x514653842b00d6 0x17dc2f280f1026a 0x7e41fc83f70bea) (w 0x8c0ff802b07f6 0x29a400e855f006e 0x10c401640318066 0x26d2016c5f50882)) (q (w 0x29a401680310336 0xac1fd81f90066 0x152c01181ff006e 0x43c078801d0abe) (w 0x8e2128058803b 0x156c25384d311b5 0xd8c26b84ae8057 0x12ba016c55b0682)))))) (q (q (q (q (q (w 0x35ca018c01d0ab6 0x210c11c82f10572 0xeac37d81ef092a 0xce27a838f0d96) (w 0x209441382390b25 0xe3c3658033105e 0x6542c1403389ea 0x210443e888b10a6)) (q (w 0x216a01bc4f5105e 0xae433788570d2e 0x8e42c382f10b4e 0x1e3436580371086) (w 0xde2a584f5071e 0x26ec01b857b04dd 0x42432c83250a96 0xa9c12e88af02f6))) (q (q (w 0xcbc118834505a6 0xc41aa832b0666 0xb4329821f021e 0x55400e8a9b0296) (w 0x17a018c54b000a 0xc9449088af0066 0x87c2a580510a92 0x1ec1d7802d0ca6)) (q (w 0xcc2bd849a806f 0x69401589eb0bca 0x3dc2c5803700c6 0x5bc45d84d3075e) (w 0xc4253816909b2 0x43c00e8653005a 0x152c002814b02aa 0x31c1528ad8805b)))) (q (q (q (w 0xc6031807b0ac2 0xf8c199832f0bbd 0x1a4018838903a2 0xc645d807b043e) (w 0x1652019c907058d 0x12dc61389831b82 0xccc1ab80510a1e 0x1ec10f83251326)) (q (w 0xa9406840379176 0xcac1978231006e 0x22ec03d80310a92 0x87c0aa816902de) (w 0xb42a580050296 0xde12e83448063 0x87c01b405182f6 0x2e1c2a580050296))) (q (q (w 0x140a5821f02f6 0x1b201bc0310a96 0xa0c2b8405f84d6 0x10e441887e900b2) (w 0xdbc3868c0b0a56 0xc942a589831b82 0x1641b485be80b3 0x17a02cc389170e)) (q (w 0xbac121405f8762 0xe8c1d587531132 0x3704059826b00da 0x17c61389831816) (w 0x2cc020805906a6 0x75c192832f0666 0xb401881670212 0xdc002814b02aa))))) (q (q (q (q (w 0x3274192854b1376 0x152c002814b170e 0x2e1c0e78050805b 0x52c018802d043e) (w 0x2422016c54b000a 0x52c0168b87043e 0x58a016c54b000a 0xc61e281610176)) (q (w 0x290c1f3812905c1 0x159c20a80430526 0xde1d5876f0ec6 0xefa028c49f1811) (w 0xc7202cca9b003a 0x4ea02fc041002e 0x22a4490406b8abe 0x64c0f2407580b2))) (q (q (w 0x2940fe407b812a 0x84a03fc1b3028a 0x78a043c25b042a 0x250436b408d8b36) (w 0xdc400581b700d2 0x127450b84b501e6 0x7c01e80410736 0x39402b811e803f)) (q (w 0x1a62518e1880af 0xb5204ac4c10489 0x1bec20a807b023e 0x194c1d583f105fa) (w 0xbb449c81e2813b 0x136404140a58ca6 0x80c419408380b2 0x18d422440a7903a)))) (q (q (q (w 0x1bd415789470742 0x2b60938315085a 0x792059c65303cd 0x194c17640b58ca6) (w 0x31e32982ee8177 0xbda064c65305e1 0x194c17e40cb8ca6 0x3463298a30819f)) (q (w 0xc5a069c6530ee9 0x194c22b40d58ca6 0x36e329835a81b3 0xdba070c65313c9) (w 0x194c1c740e78ca6 0x3ce32983a481e3 0xf7207cc6530755 0x194c1f841078ca6))) (q (q (w 0x4a632984088213 0x106a096c653085d 0x194c05c41338ca6 0x4de329843a8173) (w 0x11e209dc653088d 0x194c21a413d8ca6 0x52e3298460828f 0x12320aac6530905)) (q (w 0x194c1fa41658ca6 0x5a6329849882cf 0x10a0b5c65306b1 0x194c0d640438ca6) (w 0x486329812082df 0x13ba06fc65301bd 0x194c27e417b8ca6 0x5c632981708337)))))))) (q (q (q (q (q (q (q (w 0x16620d0c65306bd 0x194c14041a58ca6 0x5de3298176835b 0x35a060c6530181) (w 0x194c15440d78ca6 0x73632982b68383 0x56a0e8c653066d 0x194c072415b8ca6)) (q (w 0x75e329853a81cb 0x15ca0edc6530b41 0x194c1a341e38ca6 0x79e329826c83cb) (w 0x15d20f4c6530469 0x194c14841ef8ca6 0xde329803683e7 0x23203dc65300f5))) (q (q (w 0x194c02b408d8ca6 0x4633e801080af 0xb20fec5550a21 0x152c4dd402d8012) (w 0x72e2ae81ca8403 0x14d2109c54b0909 0x80c008421d8aaa 0x26e2f3809a8023)) (q (w 0x16407b847b1459 0x5ba07bc5f506da 0x1cc20b7c0850146 0x1f72101c12709e6) (w 0xba114c8450b92 0x5e4117c1ab18da 0x3024603839309b6 0x215211ac04d10e6)))) (q (q (q (w 0x46403987e9006a 0x4a4208840706c6 0x13400e815f08fa 0x14342f284f70012) (w 0x17d42ab85090a1e 0x20c201ac3b3071a 0xd4242826506ce 0x2427b80e70e1a)) (q (w 0x152c1c685f50bca 0x155c286801d02be 0x22a420340358766 0x49c03041199812) (w 0x241c114812911a6 0x19b40e3406181f2 0x49c41a41c789c6 0xb8c3348943097e))) (q (q (w 0x21cc1aa8c070482 0x20bc11388348453 0x1532113c8330fb6 0x49c19c873100b6) (w 0x210c1cb8669044e 0x1b34114840716ae 0x1df4470871b0ebe 0x10cc0e387830eee)) (q (w 0x21cc08c80610002 0x179400280350736 0x142428784410bea 0x57c2a5838d0bee) (w 0xecc2ab850d003a 0x143400e815f05a2 0x2da01ac3b30aae 0x20c440d82b90c16))))) (q (q (q (q (w 0x16e44c884310aa 0x18601a821b0151 0x1422054c3b319b1 0x11a05bc3b30aae) (w 0x9d40668a1b0446 0xf7c036826b0456 0x14a42938b570bc2 0xecc0028557016e)) (q (w 0x88c0ec4047806a 0x26c459406d8012 0x224c06788430252 0x24242826500da) (w 0x1e34073870d0a1e 0x121a04dc4f701e2 0x1440de809b00da 0x2d5c4f58527080e))) (q (q (w 0x11c0b6850900e6 0x155c03080a9003a 0x1e7c2a583b3000a 0x132023c03502b2) (w 0x11c1a7858b06c6 0xd41d980090aae 0x23742b585e0808f 0x141bb8393069a)) (q (w 0x162c1c685f708aa 0x11c2ab850d07fa 0x14f2028c3b3006a 0xd3428480510442) (w 0x17dc22a800506ee 0x14341fe858b071a 0xecc01a80470aae 0x8d4111822e80a3)))) (q (q (q (w 0x18622a837710e6 0x1840ff8179090d 0xe4c028852f09b6 0x57c2c58377180e) (w 0x17dc00e83fd0232 0x11541c6850d0a12 0x142ab8035008e 0xd62a583b30012)) (q (w 0xd405580a305a1 0x12cc25b80ce808f 0x14668484f70806 0x13dc20284110251) (w 0x143c03a80511a12 0xecc22a801d0a12 0x1862ab8035008e 0x4a40b780230fd1))) (q (q (w 0x1c3402380350146 0x115468484f701ce 0x9ca011c54b0766 0x39c3868439052a) (w 0x8c1098d0909ee 0x144030836306a6 0x155c284850f00ea 0x194042854b0012)) (q (w 0xecc22a8047006a 0x155c2868453003a 0x173442140238766 0x34246c9808080a3) (w 0x1461aa805080c3 0x28c04280610286 0x8c4398047006a 0x1434284847d0882)))))) (q (q (q (q (q (w 0x1862a583b30aae 0x21403080510049 0x152c4398047006a 0x11040118009009a) (w 0xecc2ab850d0a12 0x8e01a80ab1062 0x9640680df106d 0x9401ac1a50fd1)) (q (w 0x1cac4a080f90df6 0x10444e980ef08a6 0x1a94456840b0d76 0x142ab81590bea) (w 0x69c0be854b0766 0x8c0d881b700c6 0xd2012cd090af6 0xd639580f90df6))) (q (q (w 0x1bec0938a190169 0x22407c81d1008f 0x2401a80ef10e6 0x6dc0d3817d0a96) (w 0xd6684857b0046 0xddc1c980c30355 0x22446e858b020e 0x14077849b07fa)) (q (w 0x18c0be83b30012 0xd468481b100ba 0x152c01181b70af6 0x4141568854806b) (w 0x6dc684817d006a 0x162c35240358046 0x119c22081db06aa 0x80409380010936)))) (q (q (q (w 0xecc00480ef10e6 0x210c2bd8d09034e 0x6dc0d88831006a 0x2152000c54b0046) (w 0x7a2004c72b0b06 0x10e442a829704c6 0x1c34368800903be 0x29c000872b01ce)) (q (w 0x9441880351086 0x5f42a5804b1a12 0x8c0d881b7034e 0x13c414385888003) (w 0x69c0ac86a48013 0x22012c0230362 0x17ac0db817d0e56 0x69c0d88025014e))) (q (q (w 0x27ac4398843024e 0x8c03183b30002 0xe740cb40098a96 0x1a94243836507fa) (w 0x24ec2fb81a70aae 0x6c42a5806313d6 0x8c1d981ff000a 0x2441840058002)) (q (w 0x1601181b1000a 0x2601181b11061 0x1e7c07c8047020d 0x102c0be836513a6) (w 0x27ac43985570bee 0x8c03183b30002 0x9600480050a96 0x210c44c80ad1035))))) (q (q (q (q (w 0x25040cb850f10aa 0x6dc0d3802507fa 0x21cc2ab85f7115a 0x142a5806313d6) (w 0x401183b30012 0x225c25f8374804b 0x5f4012884300fa 0x152c4f58873036e)) (q (w 0x42fb840f06aa 0x8c03183b30aae 0x210a012c009000a 0x5f44a084410406) (w 0x17dc2078355115a 0x21cc00480050aae 0x18c1d9800113d6 0x16a01ac0230a96))) (q (q (w 0x49c083879f02b2 0x5f439580351086 0x140d881b7034e 0x27ac43980250012) (w 0x8c03183b30002 0x13dc00b40018a96 0x261cd8506800b 0x1502011c0eb01dd)) (q (w 0x14c00a837b078a 0x23f43988095019e 0x1bec06d8777040e 0x3e43b1811d05d2) (w 0xd62c88442804b 0x82c40d84e90f3d 0x2a023c20f0fd2 0x157c02388030422)))) (q (q (q (w 0x200a026c1ff00d6 0x11c0ff804d03d6 0x200c2458dc0809b 0x165c1688047009a) (w 0x27c20b81c0808f 0x1462ad8864809b 0x45408886c70359 0x3e437d807b08e2)) (q (w 0x16c158847080b7 0xf04094405d82ae 0x3e43a9841305d6 0x15542a5805c80c3) (w 0x1440e980ed017a 0xdf435c82d480a3 0x13b445382eb002a 0x19ea02ec07b031e))) (q (q (w 0x13144aa405180a2 0x1bec03d811f013a 0x1a1c028406581f2 0x7fc56d40518aba) (w 0x1fa4105881b00d7 0x2a036c803041e 0x1ac3494073805a 0x924015805880eb)) (q (w 0x1ce09780728057 0x8c203ac07505a1 0x277201cc1390072 0x1ee0748231189a) (w 0x146403181eb0015 0x23c2040c0510496 0x20405882310666 0x1464031813500f6))))))) (q (q (q (q (q (q (w 0xcb419880510496 0x2060ff806d00ea 0xcc403dc07b0015 0x4d419680810396) (w 0x92c0ff851900c6 0x206036805100ea 0x6fa03dc06300f5 0x114003832f0646)) (q (w 0x14428c824b00c6 0xe40e7810c812b 0x1441258007012a 0x1462003c135009e) (w 0x84448e403980f6 0x18c003800b17f2 0x20412581ff0a32 0x1e028806d00ea))) (q (q (w 0x5cc26b801b1719 0x1441a282e502ea 0x1d409a81ff0a32 0x1c00dc06d045a) (w 0xd1413c8038800f 0x6c028824b026a 0xe6036807503fe 0x92c0d9819f1239)) (q (w 0x6c01c80bf00a2 0x1d428c8081000e 0x1e0ff805100da 0xbd425b83550a65) (w 0xe601082108037 0x1412027c20f0cf5 0x2c08780670216 0x386429f812304ee)))) (q (q (q (w 0x224c21282c70a1e 0xcac19782311212 0x3e4483876310e6 0xccc0038679008e) (w 0x20c410788030072 0x1fa402781ff0412 0x235c224403980d6 0x225c1a28b8704be)) (q (w 0xe425b84bf0aca 0x21cc0ff83331132 0x1c02380f3128e 0x197201cc06b0cf2) (w 0x10843a340478ab2 0x241c23782c70b02 0x3e402183f3028e 0x19e444980e10f3e))) (q (q (w 0x12c023887f0a2e 0x82c4018b031132 0x7fc349820d0fd2 0x215427f80391036) (w 0x2840fc817d035e 0x8343f4869303fe 0xe440d820b1006 0x3e401b8032809f)) (q (w 0x7dc432817d1a52 0x13c005812b05f2 0x210c33c8873042e 0x21fc28b80070a96) (w 0x1fa41058803008e 0x206c0ff8693041a 0xb9c33840338072 0x224c0bb82310b4e))))) (q (q (q (q (w 0x297c27f8295053e 0x15a425f88971a4e 0x200c0108033096e 0x206c106820b0fd2) (w 0x1c43986790072 0x13fc3cf400783fe 0x4a432a88548067 0x21fc28b8007089e)) (q (w 0xd45698334806f 0x2c0c3a38899082e 0x62c28b803d0096 0x21fc01082a310aa) (w 0x30201cc219008e 0x2c09581fb010a 0xafc0aa846b0072 0x1efc3b787290732))) (q (q (w 0xe0c06d80f901e6 0x152c4218007006e 0x62c019803d042e 0x21fc01082a310aa) (w 0xe640d8219008e 0x12e10b821101b9 0x33a01cc0210072 0x206c28b80390066)) (q (w 0x8443f803d0096 0xce10c8007008e 0x1044c08bf70401 0x400540398432) (w 0xc2470c8bf7008f 0x1094432889303d6 0x1c08480cf0832 0x12e01987e90432)))) (q (q (q (w 0x86469481eb008d 0x43c1708872808f 0x18240fd852506aa 0x34a40f5800b0156) (w 0x16b43bb875f0042 0x864003804710fe 0x11e18780390096 0xea42eb87410f31)) (q (w 0xe6401a806f0786 0x7dc40d817d066a 0x1c01085f10422 0xc3c01c80330fd2) (w 0x8645fb887f0256 0x1bc43688769128e 0x16b43c187770ef2 0x11c5fb887f1c32))) (q (q (w 0x12c10c80070bf6 0xd644c830f0072 0xc3c01c879f0095 0x11c1848034808f) (w 0x12fc6f48896806b 0x34a4684805910e6 0xb4c6494047896e 0x18c07a404f8cda)) (q (w 0x2b9c1258b0f00c7 0x8640288519026a 0xd1413c804e80d7 0x21cc25f8897009f) (w 0x342425b821900d6 0x8640274035806a 0x92c0138062809f 0x21cc028851915ce)))))) (q (q (q (q (q (w 0x8640278897097e 0xc041ec4027896e 0x10fc0f78d350ba6 0x225c16684c9153e) (w 0x11cc4498889000e 0xd4013804a809f 0x34a201ac30f0072 0xdc40d403983d6)) (q (w 0xe40fb819d0366 0x1064098803510aa 0x1fa410c81eb10ca 0x2f5a01cc0210066) (w 0x34a43bb80db005e 0x19c4398327048a 0x7e41258419021e 0xa40d788650ade))) (q (q (w 0xe4010895b0016 0x1c01a8855004e 0x9e01987e90432 0x702014c0510d55) (w 0x88c1cd87e9011e 0x105c0f18a0910fe 0x8c443285371126 0x1c54480591bd2)) (q (w 0x19bc02880271062 0x1364251889909ba 0x3bc01181d48067 0x206a011c4f90722) (w 0x11ac0a982250092 0xe0c1e3876f099e 0x34c0f180f90172 0x9c4188157000e)))) (q (q (q (w 0x21fc01e80691a12 0x2264019857b0046 0x196c247854b0946 0x252431a84d90cde) (w 0x41c56f80428047 0x164684403380a2 0xd626c866f0a6e 0x18d444c85230899)) (q (w 0xc9c27b80db0f7e 0xd44a483251036 0xb440d40398046 0x43c09783150016) (w 0x66c22084b114e6 0x1bec01c88550572 0x8c27b803501f2 0x1c26c89490c6a))) (q (q (w 0x9c418854b1086 0x29cc039402380a2 0x226201ac0510962 0x11040f880398666) (w 0x13dc07987a7006a 0x152c42188550572 0x18e0c182ac8097 0x2154031804b1035)) (q (w 0x9c418854b1086 0xc94025c023112e 0x18dc291844880d3 0x1ae27b80db0f7e) (w 0x225c03583271131 0x1a440d804b0046 0x34a2034cd090097 0x12e025806900b2))))) (q (q (q (q (w 0x20c034c16b10c9 0xf2427b80071126 0x12c25b8051118e 0x42420c858e80d7) (w 0x2f0400388650ee2 0x12dc27b806d80a2 0x206a037c06b0096 0xc9c42a833300c6)) (q (w 0x266409986371132 0x1ac444806f1126 0x9c418854b1086 0x12dc27b8023112e) (w 0x6a4004404b8096 0x143c70c881b01de 0x14400380cf02d2 0x4427340639132))) (q (q (w 0x152c42a80ef10fe 0xc9c02580271062 0x46444857b0bde 0x784030805712a9) (w 0x11c4386871b055e 0x39c24880e5013e 0x179427088650472 0x210c00386ab1782)) (q (w 0x14401388310a96 0x1324444857b0096 0x8c44b806d098a 0x11c01940578022) (w 0x3bc43f8e19032a 0x12dc008805710aa 0x20c42a5800700da 0x462bd804b004e)))) (q (q (q (w 0x10643f4822309bd 0x2f04432809f0382 0xf41cd847701de 0x152c00380110d36) (w 0x12c02880271062 0x4e455740118af6 0x15e1cd8001076a 0xe6c02b804d10c9)) (q (w 0x1440038041007a 0x1324262873c809b 0x1e1c44c80630632 0x1e342c28579064e) (w 0x13406d80f10f3a 0x20c42a588430472 0x15ec0258897004e 0xb3444489991126))) (q (q (w 0x10f202bc0230022 0x15e400c8417009e 0x132426289550e06 0x1c44c80630632) (w 0x15ec44b848f1086 0x1e743bb82cd1126 0x3c43c680db0f66 0x13a00cc8891332)) (q (w 0x59425b80330ac6 0x643ce87b30cfe 0x21fc01e819501b6 0x266402b885501de) (w 0x15ec44480111126 0x20c42a58843000e 0x12c0118897004e 0x12a426180648023))))))))) (q (q (q (q (q (q (q (w 0x6e200cc0db0eee 0x240cb8035025e 0x6443f839b03fa 0x164432843d0a1e) (w 0x210c00384b70992 0x14401388310a96 0x440258023112e 0xce06d877710aa)) (q (w 0x2141d6833b10fd 0x16401589211176 0x5ac20888650bee 0x20c400380330212) (w 0x1bec42a8011004e 0x16345a8403381f2 0x22c0be8b79020e 0x18c70c839b0012))) (q (q (w 0x1044287814f16d2 0x152c0038109019e 0x12c02880271062 0x206a027c0110be6) (w 0x7f401a810f062a 0x219400c887f0736 0x13c25b84c900b2 0x3e437d80331126)) (q (w 0x20c42a58843000e 0x12c0118897004e 0x2c5a00cc8550022 0xac52780f7008a) (w 0x1e7c1cd85e51a52 0x2da41ae88988057 0x22ec3f48429029e 0x20c402c8493096e)))) (q (q (q (w 0x34a4008887f004e 0x12c00c802b0f3e 0x22200cc8550022 0x152c00c801f025e) (w 0x13200cc0110096 0x224c01388310d36 0x440288019118e 0x73444c402b8096)) (q (w 0x440d832710ca 0x4e4097800b005a 0x231c4498027000e 0xac00880510032) (w 0x293c25b80688033 0xe6c015801903fa 0x1444638893000e 0x41a00cc0110096))) (q (q (w 0x1d4c289805d00ca 0x3e4264813b0df6 0x21946e0816b082e 0xf46308893000e) (w 0x44463801910fe 0x210c0288023112e 0x4601388310a96 0x49c43f814b0aed)) (q (w 0x152c421801110e6 0xc4200cc0271062 0x251c22440238bee 0x18d440d87c30dea) (w 0x12fc44b866d064a 0x6444c8e19096e 0x444398007064e 0x9c418854b1086))))) (q (q (q (q (w 0x3424254401990fe 0x1c011801910aa 0x210c0088873024e 0x21fc01388310a96) (w 0x6423888648033 0x444398127000e 0x9c418854b1086 0xa240644019807a)) (q (w 0x1bdc39486cb051a 0x1c39881070dea 0x20c40088873024e 0x215415c84f7004e) (w 0x139a011c54b1086 0x9c41880230306 0x15f4361402390aa 0xae18687010e42))) (q (q (w 0xac016c2dd0891 0x94425c84bd0057 0x151c06484e304fa 0x1bcc4a386cb0eee) (w 0xce15c86f50dee 0x111431d84b90bc5 0x11614580c8806b 0x9f406787830e36)) (q (w 0x21cc0938007097a 0x20c42a588430022 0x11406d404b804e 0x1363e387bf0e36) (w 0x39c3cf854f1a11 0x93c12880c90e36 0x12c1e488970056 0x55c019854d009a)))) (q (q (q (w 0xae40118899006a 0x21cc09384f710aa 0x210c01388310022 0x1345b280070a96) (w 0x22640ab80330a9a 0x13dc42a82b90046 0x20c40088873024e 0x1c2a58843004e)) (q (w 0x1e7c0f68d088057 0x1c6448384e3112e 0x1c015854501aa 0x215415c80230792) (w 0x152c421812709ee 0x4443980271062 0x15404c8bc28057 0x9c418801110e6))) (q (q (w 0x9141bd856c8067 0x1c0198730806b 0x9c418854b1086 0x3e2019c01110e6) (w 0x1bec3658045808a 0x215415c80330dee 0x152c421812709ee 0x4443980271062)) (q (w 0x8c44c802b0a3e 0x104465d88648097 0x9142f2835507d6 0x24c43bb80f905c2) (w 0x1c37b86f30df6 0x1c64022404d810a 0x2f7401a82e0808b 0x6440228763120e)))))) (q (q (q (q (q (w 0x1c025804d0e62 0x640088873024e 0xae4013883109ee 0x147c2a5884310aa) (w 0xd601188990056 0x154170837b0489 0x210a022c51f1a6a 0x1cb2025c54b046e)) (q (w 0x324022804b1786 0x1ca436589310eee 0x153437a86f70de6 0x8c44c802b006a) (w 0x49c00388550572 0x152c421801110e6 0xc94011c0271062 0xc3416d81c48057))) (q (q (w 0x49c1b580c904a2 0x1bdc36586f50dd6 0x4040e240358e62 0x1c9401a82bb0566) (w 0x1bd437581570dc2 0x1162a588430e62 0x107420f858f1125 0x12c02280548097)) (q (w 0xa74291812d0972 0x1ddc015881b092e 0x49c00387310de6 0x20c42a5884310e6) (w 0x8c1938899004e 0x1b2c376402b8022 0x1c411d81c90a86 0xc3436488890fd2)))) (q (q (q (w 0x8c41278a89193a 0xacc19181010642 0x1b840ab854b1086 0x225c192881b0e4a) (w 0x153400980c8808b 0x4e09386f30e26 0x324128802d0619 0x1b2c016c1270a8a)) (q (w 0x1efc04c854d0dee 0x5fc66e80450026 0x12e425f83251036 0x152c4218007096e) (w 0x21cc013883102ae 0x8c193889909ee 0x4e392802b0022 0x14c22580150d8d))) (q (q (w 0x1d7c2a68bdd05c2 0x9f43c1877711c2 0x210c0038013024e 0x21cc01388310a96) (w 0x502009c02b0022 0x22644398007097e 0x1160088023064e 0xe1c2f28d4f10c9)) (q (w 0x210c003827d019e 0x6427b88730a96 0x13e01388310022 0x4040e483cd0885) (w 0x1b7c38e802d0566 0x251c2a680990d72 0x1de447086f10e36 0x15402580c50f06))))) (q (q (q (q (w 0x6040bf804f0972 0x4c02283251036 0x55c2a58843000e 0x13dc43980271062) (w 0x4401183271132 0x148c2bb40138056 0xc9c44c80130057 0x13439840138046)) (q (w 0x34d425b8bc303e6 0x3401d837902f2 0xecc01f800b06a6 0x219422083fd003a) (w 0x11c423685070a12 0x21cc09380070042 0x210c291881b0a1e 0x4401388310a96))) (q (q (w 0xc9436b8855043e 0x6400985231036 0xdec28540238cfe 0x17bc02380d906ea) (w 0x2c006879f08e2 0x5f40d381a3020e 0x206c19286d70046 0x19fc291851f0a36)) (q (w 0x444398127000e 0x9c418854b1086 0x53c5b4400d8032 0x8e3cf8d090822) (w 0x49c003810701b2 0x152c421801110e6 0x3444c80271062 0xe60068038805b)))) (q (q (q (w 0x11040208b730111 0x143c00c82e9005a 0xb0c37b89310306 0xc9c42a80391036) (w 0x21cc093800d1132 0x20c42a588430022 0x225a016c021004e 0xb425b84bf0946)) (q (w 0x44439800d1132 0x11c3cf400d8026 0x1bec1e38032805b 0x3e406581290172) (w 0x49c00388550dae 0x9c418854b1086 0x19b431a8899001a 0x4443984bf112e))) (q (q (w 0x12c3024033896e 0x4a4029809902fe 0x49c00380cb020e 0x9c418854b1086) (w 0xe60088873001a 0xd4025872500a9 0x10cc283817d025a 0x206c01c8041055e)) (q (w 0x840168033064a 0x210c0938157000e 0x6401388310a96 0x4c33684a3001a) (w 0x4443984bf112e 0x84283403b896e 0x1cc4174817d0882 0x1e0c3bb88e10ebe))))))) (q (q (q (q (q (q (w 0x49c003803b04fa 0x152c421801110e6 0x3400c80271062 0x10415780c88077) (w 0x8141b0817b0472 0x11441a4802109d6 0x1af400187430eb6 0x14c00a817d01c6)) (q (w 0x153439882e905c2 0x1ddc470871b0ebe 0x49c003827d0f06 0x152c421801110e6) (w 0x4c27280271062 0xd2001c00d0032 0x10cc3928a2502fa 0xef40208055055e))) (q (q (w 0xc9440d853d0072 0x1c010802d0066 0x20c40ab854b1086 0x128c0068019004e) (w 0x12fc44b866d0912 0x12dc009801110e6 0x12c2001c03b0006 0x1162006c45b027e)) (q (w 0xd5419e4011804a 0x4e028801d095e 0x12c4259845b13b1 0x79a00ac00100a2) (w 0x35743c1801991c2 0x34241d385b50b5a 0x21fc00881dd0f3e 0x157c2ab80051062)))) (q (q (q (w 0x21cc63d811d0d56 0x152c42180070052 0x1632d80031006 0x10c06881930e8d) (w 0x12c417c84411062 0x132c3f4841d0026 0x78c25b84c718f6 0x1c069831b0a2a)) (q (w 0x1aa41f280031006 0x222411c85f51126 0x1e3406d87771086 0x142fb85e501e2) (w 0xbcc273401d8a96 0x152c07c86fb1086 0x9619882c88043 0x10dc42a82670795))) (q (q (w 0xc9c26384cb027a 0x109414285c90536 0x8441880250fd2 0x1c00e8899065a) (w 0x17d444980031006 0x1ddc42188890472 0x17dc2f280db0f3a 0x5200ec54b000a)) (q (w 0x4e25b8c7b0026 0xabc19483db01dd 0x44064817d10e6 0x944188117020e) (w 0x42bd8803065a 0x21fc00983130fd2 0x1c6c078878d003a 0xc444823901ce))))) (q (q (q (q (w 0x17d444980071086 0x17dc2f280db0eee 0x2e1a008c54b000a 0x22640eb881b030e) (w 0x4c18987e90022 0x1ddc3c6801d10fe 0x200c00380db01e2 0x17d444985e50006)) (q (w 0x142fb88890472 0x27e2008c54b1086 0x43c08e8873015e 0x125c2bb40139086) (w 0x9f4287805f1132 0x1c6448385f5000e 0x41da80130192 0x1f40c2803d09ee))) (q (q (w 0x8e400188030d52 0x142fb88431112 0x4402082af0a96 0x12dc0dd8c7a800b) (w 0xf400083b5000a 0x4402084f700fa 0xe4433740018006 0x31ec0578c510366)) (q (w 0x5c020854b096e 0x1f427b82b5030a 0xe44268866e800b 0x13dc00b81b7144a) (w 0x6142a58041015e 0x12ec44c401180fa 0x20c440d846904fe 0xed40d981a90376)))) (q (q (q (w 0x210c0038011043a 0x443288030a96 0x1403e84f70082 0x12ec1b940118006) (w 0x6a4009c8311036 0xc40180070366 0x10cc64d866c802b 0x4a00ec9a7076e)) (q (w 0x19c4d982d7064a 0x226400a802f003a 0x444398327023a 0x13dc00b807d000a) (w 0x152c42180070082 0x443280031006 0x224c208834a800b 0x5ac08488890fd2))) (q (q (w 0x31ec08e812101ae 0x152c421800710e6 0x34a443280031006 0xac1d340118002) (w 0x196c003816b019e 0x140008d2910ca 0x24196833e8027 0xfa42878899029a)) (q (w 0x2c20b843d039a 0x1aac2f9828f1126 0x6cc3a980db0eee 0x9fc41883251036) (w 0x4c25b80f90df6 0x152c4218d2909aa 0x200c003800110ca 0x1400880510006)))))) (q (q (q (q (q (w 0x1fc10d86568027 0xe9c06f84190fd2 0x206c00985f90bf6 0x1bec13f8831064a) (w 0x1c35584d501f2 0xc401854b1086 0x469488650cb6 0x4e002801100a2)) (q (w 0x1b1c0b58093074d 0x32408d811302ba 0x8e404b82b90d3a 0x1c2bd888901de) (w 0xc401854b1086 0x215400888650cb6 0x1c6c06d87770026 0x140008d2901ce))) (q (q (w 0x247c14b8644802b 0x19bc2d38a5702b6 0xae42a3830305fe 0x6c41f48009021e) (w 0x143c006828f0016 0x10f425b84c70996 0x94c44985cb082e 0x9fc41880150afe)) (q (w 0x1bec3a987a70e36 0x3cc07387770f3a 0x210c00380db01f2 0x196c00188030a96) (w 0x1440008d2910ca 0x4c42a80050022 0xf8403b87e8800b 0x2e1c40d80370832)))) (q (q (q (w 0xf402d88310456 0x200c694800510fe 0x1c00088650006 0x12dc7008892801b) (w 0x219400380cf087a 0x469480db0eee 0x139a009c005007a 0x8c40098e190a2e)) (q (w 0x36002887f001a 0x10f425b8d89074d 0xcac40d8517019e 0x36c3df87770cb6) (w 0x34a4002887f007a 0x56003800110ca 0x1fa4150821b047d 0x104420c88930462))) (q (q (w 0x145c01b843d0026 0x16c41880db0eee 0x34a4002887f007a 0x443280031006) (w 0x6a009c015000e 0x24420c80d7028a 0x21c12d87e90016 0x5400680131036)) (q (w 0x3e402d87531062 0x1443f803d0022 0x1c00088651a52 0x8c2000c0031006) (w 0x1e7c684832f00f2 0x1c199889901a6 0x200c0008897099a 0x232002c81b0006))))) (q (q (q (q (w 0x7d415781250082 0x2e08b8307014a 0x2384118856103cd 0x1e7c68487b900f2) (w 0x133400381a1137e 0x20c408b8001112e 0xc401854b1086 0x1b8c14580da801b)) (q (w 0x1b7c081816103ca 0xc1c0038099060a 0x45c0008897099a 0xc401854b1086) (w 0x3c0184011831a 0x58c063830b04fa 0x1bcc37286cb0eee 0x3e26683070dee))) (q (q (w 0x3431f863d0021 0xc3c40d88990dae 0x2c0c8800f0166 0x20c408b8001112e) (w 0xc401854b1086 0x12440d8333000e 0x259406d400b9036 0x242368150801b)) (q (w 0x9f44df850f0c6e 0x1b5c00687770f66 0x7dc1998899064a 0x156410a819f0246) (w 0x1c002887f0016 0x225c266854b1086 0x206c00188030002 0x2592002c81b0656)))) (q (q (q (w 0x9a4138400980a2 0x1b1c19388550312 0xe146e788990e52 0x59c067816901e6) (w 0xc1c0038009026e 0x140008897099a 0x47443981130236 0xc401854b1086)) (q (w 0x5240d9849a8013 0x7c24e839b0af6 0x20c400484f7007a 0x43c08e811710e6) (w 0xc401854b1086 0xe2c1e28a808013 0x6d41eb80ff01fa 0x58c185827d092e))) (q (q (w 0x1b9c48387b302c2 0xabc05d87190e26 0x1334183804109ee 0x190c16c80d48017) (w 0x1cf43ca87ad12ae 0x9146978162801b 0x3600683850716 0x1ee465c8d230031)) (q (w 0x17943cf8d091a52 0x93c006816707ae 0xc1c31a8a350462 0x225c004800b099a) (w 0x210c00188030002 0x148428e80070a96 0x143c196851710fe 0x3600285231132)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,249),(1,153),(2,28),(3,33),(4,23),(5,37178933312931258471489558),(6,7852671069),(17,16979451985),(99,1396146674501730326),(103,549499633853464608),(125,2072634),(184,1022573837773095336522956595222),(204,4464634533977927385120),(208,36876702132790063360565273),(304,1040455773166624807),(318,193520221224992),(352,12618117929805699014681),(354,1044962121573064870),(484,1859699),(491,1693419987324829752),(503,4464634531778367258656),(675,11437499272096421175318),(677,183),(883,3514649),(909,3547447),(916,3416379),(918,1414193508872806426),(943,3383639),(1115,3449209),(1668,1884271),(1684,1687663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2014705 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x340d0802307dd 0x133418385231132 0x225c00280090016 0x210c00188030002) (w 0xb02006c0070a96 0xb142d1887306aa 0x31c1eb82330b4e 0x1dec38d875f116e)) (q (w 0x342469487830eee 0x34067827d0bca 0x2400584cd060e 0x200c0008897000a) (w 0x1c2a588430006 0x31c1308872801b 0x1e0c3bb871b02e2 0x9f40cc8d091a52))) (q (q (w 0x2c2668307019e 0x444b80050012 0x152c42180031006 0x2e00683c9000e) (w 0x1ca40b081c30e59 0x151c38c87150dce 0x2c291889901f6 0x13340028009001a)) (q (w 0x200c0008897060e 0x1c2a588430006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h53 h59 h87 h92 h94 h95 h96 h112 h117 h123 h125 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014705 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3934,(R u1 Z9 1),(R u1 Z9 1)⟩,Z778,Z2000,Z2878⟩,⟨⟨(R Z298 u66 66),Z4129,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2152 98),Z3182⟩,⟨(R Z483 u2 2),Z1398,Z2320,Z3489⟩,⟨Z620,(R u34 Z1803 34),Z2604,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z817 96),(R u48 Z2028 48),(R Z2935 u59 59)⟩,⟨⟨Z328,Z4165,Z328,Z328⟩,(R u96 Z1223 96),Z2200,(R u63 Z3244 63)⟩,⟨Z525,(R u96 (R u94 Z1527 94) 96),(R u48 Z2344 48),Z3585⟩,⟨Z650,Z1850,(R Z2644 u123 123),Z3830⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z952,Z2064,(R Z2989 u50 50)⟩,⟨Z391,Z1262,(R u48 Z2230 48),Z3323⟩,⟨Z554,(R u63 (R u23 Z1573 23) 63),(R u63 (R u48 Z2385 48) 63),Z3642⟩,⟨Z670,(R u34 Z1910 34),Z2690,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),(R Z2111 u97 97),(R Z3093 u59 59)⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R Z2271 u112 112),Z3420⟩,⟨Z588,(R Z1769 u33 33),(R Z2430 u112 112),Z3719⟩,⟨Z735,(R u98 Z1950 98),(R (R Z2802 u114 114) u117 117),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z786 48),Z2007,Z2884⟩,⟨⟨Z305,(R (R Z4153 u53 53) u117 117),Z305,Z305⟩,(R u23 Z1142 23),(R u98 Z2160 98),(R Z3200 u30 30)⟩,⟨Z498,Z1414,(R Z2326 u125 125),Z3540⟩,⟨Z626,(R u34 Z1814 34),(R Z2620 u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2040,Z2958⟩,⟨Z335,Z1227,Z2207,(R u127 Z3260 127)⟩,⟨Z532,(R u94 Z1535 94),Z2362,Z3591⟩,⟨Z654,(R (R Z1875 u33 33) u53 53),Z2652,Z3837⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4048,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z965 u81 81) u87 87),Z2077,Z2994⟩,⟨Z401,Z1274,(R u48 Z2240 48),Z3328⟩,⟨Z558,(R u34 Z1720 34),(R u63 Z2394 63),Z3663⟩,⟨(R Z697 u30 30),(R u34 Z1918 34),(R Z2696 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1037 23),(R Z2116 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1341,Z2282,Z3439⟩,⟨Z595,Z1780,(R u48 Z2453 48),Z3733⟩,⟨Z750,Z1962,(R u63 Z2814 63),(R (R Z3913 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,Z804,Z2011,(R Z2909 u128 128)⟩,⟨⟨(R u23 Z310 23),Z4157,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1154 23),Z2174,(R u94 Z3222 94)⟩,⟨Z513,Z1467,(R u48 Z2330 48),Z3561⟩,⟨Z632,(R u98 Z1828 98),Z2626,Z3792⟩⟩,⟨⟨⟨Z158,(R (R Z3976 u53 53) u117 117),Z158,Z158⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2047,(R Z2962 u123 123)⟩,⟨(R Z349 u87 87),Z1236,(R Z2219 u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z543,(R u96 (R u94 Z1541 94) 96),Z2374,Z3613⟩,⟨Z659,Z1887,(R Z2670 u50 50),Z3854⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4055,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z972 18),(R Z2089 u33 33),Z3003⟩,⟨Z405,(R Z1285 u81 81),Z2252,Z3339⟩,⟨Z562,(R u98 Z1739 98),(R u63 Z2401 63),Z3684⟩,⟨(R u94 Z707 94),(R u98 Z1936 98),Z2767,Z3884⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,(R u18 Z1089 18),(R u34 Z2126 34),(R (R Z3123 u92 92) u128 128)⟩,⟨(R u65 Z447 65),(R Z1367 u59 59),Z2295,Z3458⟩,⟨Z604,Z1792,(R u48 Z2460 48),Z3741⟩,⟨Z757,Z1982,(R u63 (R u23 Z2826 23) 63),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z809 96),(R u48 Z2020 48),Z2918⟩,⟨⟨(R u23 Z317 23),(R (R Z4161 u53 53) u117 117),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1189 23),(R Z2195 u59 59),(R u63 Z3236 63)⟩,⟨Z519,(R Z1471 u30 30),Z2339,Z3578⟩,⟨Z645,(R u98 Z1838 98),Z2633,Z3816⟩⟩,⟨⟨⟨Z175,Z4034,Z175,Z175⟩,(R u23 Z935 23),(R Z2059 u112 112),Z2969⟩,⟨Z353,Z1248,(R u48 Z2224 48),Z3317⟩,⟨Z547,(R u63 (R u23 Z1568 23) 63),(R Z2378 u112 112),Z3635⟩,⟨Z665,(R (R Z1903 u97 97) u117 117),Z2680,Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z999 82),Z2102,(R Z3017 u114 114)⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),Z2259,Z3375⟩,⟨Z569,Z1763,(R u127 Z2424 127),Z3697⟩,⟨(R u94 Z716 94),(R u98 Z1943 98),(R (R Z2778 u50 50) u53 53),Z3896⟩⟩,⟨⟨⟨Z277,Z4122,Z277,Z277⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2137 34),(R u63 Z3136 63)⟩,⟨Z455,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2303,Z3464⟩,⟨(R Z616 u92 92),Z1799,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3759⟩,⟨(R Z774 u95 95),Z1990,(R (R Z2855 u87 87) u117 117),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3935 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u48 Z781 48),Z2003,Z2880⟩,⟨⟨(R Z299 u66 66),Z4130,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u23 Z1130 23),(R u98 Z2154 98),Z3185⟩,⟨(R Z484 u2 2),Z1402,(R Z2323 u125 125),Z3495⟩,⟨Z621,(R u34 Z1810 34),(R Z2615 u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3960,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z820 96),(R u48 Z2029 48),(R Z2938 u59 59)⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,Z1224,Z2201,(R u63 Z3245 63)⟩,⟨Z528,(R u96 (R u94 Z1528 94) 96),(R u48 Z2345 48),Z3586⟩,⟨Z651,Z1852,(R Z2645 u123 123),Z3831⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4045 u53 53) u117 117),(R Z189 u66 66),(R Z189 u66 66)⟩,Z953,Z2065,(R Z2990 u50 50)⟩,⟨Z395,Z1265,Z2233,Z3324⟩,⟨Z555,(R u96 (R u94 Z1646 94) 96),(R u63 (R u48 Z2388 48) 63),Z3644⟩,⟨Z678,(R u34 Z1911 34),Z2691,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4108,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1021 u92 92),(R Z2112 u97 97),(R Z3094 u59 59)⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R Z2275 u112 112),Z3432⟩,⟨Z590,Z1777,(R u48 Z2446 48),Z3722⟩,⟨Z747,Z1955,(R (R Z2804 u114 114) u117 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3939,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u48 Z790 48),Z2008,Z2891⟩,⟨⟨Z307,Z4154,Z307,Z307⟩,(R u23 Z1148 23),(R u98 Z2161 98),(R Z3201 u30 30)⟩,⟨(R Z509 u66 66),(R Z1415 u32 32),(R Z2327 u125 125),Z3542⟩,⟨Z628,(R u34 Z1815 34),Z2621,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),Z2041,(R (R Z2959 u123 123) u125 125)⟩,⟨Z341,(R u96 Z1228 96),Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z539,(R u96 (R u94 Z1538 94) 96),Z2363,Z3593⟩,⟨Z656,(R (R Z1877 u33 33) u53 53),Z2655,Z3840⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,(R (R Z966 u81 81) u87 87),Z2080,Z2995⟩,⟨Z402,Z1277,(R u48 Z2241 48),Z3333⟩,⟨Z559,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2396 63),Z3668⟩,⟨(R u94 Z700 94),(R u34 Z1922 34),(R Z2697 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1071 u81 81) u87 87) u117 117),(R u34 Z2119 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R Z1363 u59 59),Z2283,Z3452⟩,⟨Z596,Z1782,(R u48 Z2456 48),Z3735⟩,⟨Z751,Z1965,(R u63 (R u23 Z2815 23) 63),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,Z805,(R u48 Z2013 48),(R Z2910 u128 128)⟩,⟨⟨(R u23 Z314 23),(R (R Z4158 u53 53) u117 117),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1155 23),Z2179,(R (R Z3224 u125 125) u128 128)⟩,⟨Z515,(R Z1468 u30 30),(R u48 Z2331 48),Z3572⟩,⟨Z633,(R u98 Z1829 98),Z2627,Z3794⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3977,(R Z164 u2 2),(R Z164 u2 2)⟩,Z917,Z2053,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z350 u87 87),Z1239,(R Z2221 u123 123),(R u63 Z3269 63)⟩,⟨Z544,(R u96 (R u94 Z1542 94) 96),Z2375,Z3620⟩,⟨Z660,Z1893,(R Z2671 u50 50),Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z973 18),Z2091,Z3004⟩,⟨Z406,(R Z1286 u81 81),Z2253,Z3341⟩,⟨Z563,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2402 63),Z3686⟩,⟨(R u94 Z711 94),(R u98 Z1937 98),Z2768,Z3885⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4119 u53 53) u117 117),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1095 18),(R u34 Z2128 34),(R u63 Z3125 63)⟩,⟨(R u65 Z449 65),Z1381,Z2297,Z3460⟩,⟨(R Z612 u92 92),(R Z1794 u97 97),(R u48 Z2461 48),Z3745⟩,⟨Z761,Z1983,(R u127 Z2837 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3956 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z811 96),Z2021,Z2919⟩,⟨⟨Z318,Z4162,Z318,Z318⟩,(R u23 Z1192 23),(R Z2196 u59 59),(R u63 Z3238 63)⟩,⟨Z520,Z1473,(R u48 Z2341 48),Z3579⟩,⟨Z646,(R u98 Z1839 98),Z2639,Z3823⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,Z937,(R Z2061 u112 112),Z2971⟩,⟨Z377,Z1251,Z2227,Z3318⟩,⟨Z548,(R u63 Z1569 63),(R Z2379 u112 112),Z3637⟩,⟨Z667,(R (R Z1904 u97 97) u117 117),Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1000 82),Z2103,Z3071⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),Z2265,Z3395⟩,⟨Z574,Z1764,(R u127 Z2425 127),Z3703⟩,⟨Z719,(R u98 Z1944 98),Z2793,Z3897⟩⟩,⟨⟨⟨Z282,Z4123,Z282,Z282⟩,(R u82 Z1114 82),(R u98 Z2145 98),(R u63 Z3137 63)⟩,⟨Z460,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2307,Z3465⟩,⟨(R Z617 u92 92),(R u34 Z1800 34),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3760⟩,⟨(R Z775 u95 95),Z1994,Z2859,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z782,Z2005,Z2881⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,(R u23 Z1133 23),(R u98 Z2157 98),Z3194⟩,⟨Z486,Z1403,Z2324,Z3496⟩,⟨Z622,(R u34 Z1811 34),(R Z2616 u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z825 u112 112),(R u48 Z2031 48),Z2947⟩,⟨⟨Z331,Z4167,Z331,Z331⟩,(R u96 Z1225 96),Z2203,(R u63 Z3246 63)⟩,⟨Z529,(R u96 (R u94 Z1529 94) 96),Z2354,Z3587⟩,⟨Z652,Z1854,(R Z2646 u123 123),Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,Z2067,(R Z2991 u50 50)⟩,⟨Z398,Z1268,(R u48 Z2235 48),Z3325⟩,⟨Z556,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u63 (R u48 Z2390 48) 63),Z3651⟩,⟨(R Z694 u30 30),(R u34 Z1916 34),Z2692,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4109 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,(R Z2114 u97 97),(R Z3096 u59 59)⟩,⟨(R u1 Z426 1),(R u94 (R u82 Z1331 82) 94),Z2276,Z3434⟩,⟨Z592,Z1778,(R u48 Z2448 48),Z3724⟩,⟨Z748,Z1958,Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u48 Z792 48),Z2009,(R Z2906 u128 128)⟩,⟨⟨(R u23 Z308 23),Z4155,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1151 23),(R u98 Z2163 98),(R Z3203 u30 30)⟩,⟨(R Z510 u66 66),(R Z1420 u32 32),(R Z2328 u125 125),Z3543⟩,⟨Z630,(R u98 Z1826 98),Z2623,Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),Z2043,(R (R Z2960 u123 123) u125 125)⟩,⟨Z344,(R Z1231 u87 87),Z2211,(R u63 Z3265 63)⟩,⟨Z541,(R u96 (R u94 Z1539 94) 96),Z2364,Z3595⟩,⟨Z657,Z1880,Z2664,Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4053,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z969 u81 81) u87 87),Z2083,Z2997⟩,⟨Z403,Z1280,(R u48 Z2242 48),Z3335⟩,⟨Z560,(R u98 Z1735 98),(R u63 Z2398 63),Z3670⟩,⟨Z701,(R u34 Z1924 34),(R Z2699 u114 114),Z3882⟩⟩,⟨⟨⟨Z244,Z4113,Z244,Z244⟩,(R (R (R Z1072 u81 81) u87 87) u117 117),(R u34 Z2122 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R Z1364 u59 59),Z2285,Z3454⟩,⟨Z598,Z1789,(R u48 Z2458 48),Z3737⟩,⟨Z752,Z1977,(R u63 Z2823 63),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z806 96),(R u48 Z2016 48),(R Z2911 u128 128)⟩,⟨⟨Z315,(R (R Z4159 u53 53) u117 117),Z315,Z315⟩,Z1182,(R Z2191 u59 59),(R u63 Z3232 63)⟩,⟨Z517,(R Z1469 u30 30),(R u48 Z2332 48),Z3574⟩,⟨Z634,(R u98 Z1836 98),Z2630,Z3799⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3979,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u23 Z922 23),Z2056,Z2965⟩,⟨(R Z351 u87 87),Z1242,(R Z2222 u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z545,(R u94 Z1551 94),(R Z2376 u112 112),Z3632⟩,⟨Z663,(R (R Z1899 u97 97) u117 117),Z2678,Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4060 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),Z2093,(R Z3015 u114 114)⟩,⟨(R u1 Z408 1),Z1288,Z2257,Z3351⟩,⟨Z564,Z1746,(R u127 Z2420 127),Z3688⟩,⟨(R u94 Z713 94),(R u98 Z1938 98),Z2773,Z3886⟩⟩,⟨⟨⟨Z275,Z4120,Z275,Z275⟩,(R u82 Z1103 82),(R u34 Z2134 34),(R u63 Z3127 63)⟩,⟨(R u65 Z450 65),(R (R Z1388 u92 92) u95 95),Z2299,Z3462⟩,⟨(R Z614 u92 92),(R Z1795 u97 97),Z2488,Z3756⟩,⟨(R Z771 u95 95),Z1984,(R u127 Z2840 127),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,Z814,(R u48 Z2025 48),Z2922⟩,⟨⟨(R u23 Z319 23),Z4163,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1201,Z2197,(R u63 Z3239 63)⟩,⟨Z522,(R u94 Z1479 94),(R u48 Z2342 48),Z3581⟩,⟨Z647,(R u98 Z1840 98),(R Z2641 u123 123),Z3826⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R Z941 u17 17),(R Z2062 u112 112),Z2977⟩,⟨Z378,(R Z1259 u17 17),(R u48 Z2228 48),Z3319⟩,⟨Z550,(R u63 (R u23 Z1571 23) 63),(R Z2381 u112 112),Z3639⟩,⟨Z668,Z1905,Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4064,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1008 82),Z2106,Z3086⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2269,Z3399⟩,⟨Z575,Z1765,(R u127 Z2427 127),Z3706⟩,⟨Z724,(R u98 Z1948 98),Z2795,Z3901⟩⟩,⟨⟨⟨Z289,Z4127,Z289,Z289⟩,(R u82 Z1115 82),(R u98 Z2148 98),(R u63 Z3140 63)⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),Z2309,Z3467⟩,⟨Z618,(R u34 Z1801 34),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3761⟩,⟨(R Z776 u95 95),Z1996,Z2871,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z784 48),Z2006,Z2883⟩,⟨⟨Z302,Z4132,Z302,Z302⟩,(R u23 Z1141 23),(R u98 Z2158 98),Z3198⟩,⟨Z497,Z1404,(R Z2325 u125 125),Z3500⟩,⟨Z625,(R u34 Z1812 34),(R Z2619 u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z894 18),Z2034,Z2948⟩,⟨Z333,(R u96 Z1226 96),Z2205,(R u63 (R Z3247 u59 59) 63)⟩,⟨Z531,(R u96 (R u94 Z1530 94) 96),Z2361,Z3589⟩,⟨Z653,Z1867,Z2647,Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z964 u81 81) u87 87),Z2076,Z2992⟩,⟨Z400,Z1273,(R u48 Z2236 48),Z3327⟩,⟨Z557,(R u34 Z1719 34),(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R Z695 u30 30),(R u34 Z1917 34),Z2693,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4110,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u23 Z1025 23),(R Z2115 u97 97),Z3111⟩,⟨(R u65 Z434 65),(R u94 (R u82 Z1332 82) 94),Z2281,Z3437⟩,⟨Z593,Z1779,(R u48 Z2450 48),Z3726⟩,⟨Z749,Z1959,(R u63 Z2811 63),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u48 Z795 48),Z2010,(R Z2907 u128 128)⟩,⟨⟨Z309,Z4156,Z309,Z309⟩,(R u23 Z1153 23),Z2170,(R u94 Z3221 94)⟩,⟨Z512,Z1447,Z2329,Z3560⟩,⟨Z631,(R u98 Z1827 98),Z2624,Z3789⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,(R u82 Z910 82),Z2044,(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z347 u87 87),Z1235,(R Z2217 u123 123),(R u63 Z3266 63)⟩,⟨Z542,(R u96 (R u94 Z1540 94) 96),Z2365,Z3596⟩,⟨Z658,Z1882,Z2665,Z3849⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4054,(R u1 Z199 1),(R u1 Z199 1)⟩,Z970,(R Z2088 u33 33),Z2998⟩,⟨Z404,(R Z1282 u81 81),Z2247,Z3337⟩,⟨Z561,(R u98 Z1736 98),(R u63 Z2399 63),Z3680⟩,⟨(R u94 Z703 94),(R u98 Z1932 98),Z2753,Z3883⟩⟩,⟨⟨⟨Z249,Z4114,Z249,Z249⟩,(R u18 Z1083 18),(R u34 Z2125 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R Z1366 u59 59),Z2286,Z3456⟩,⟨Z600,Z1790,(R u48 Z2459 48),Z3739⟩,⟨Z755,Z1979,(R u63 (R u23 Z2824 23) 63),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z808,(R u48 Z2019 48),Z2912⟩,⟨⟨(R u23 Z316 23),(R (R Z4160 u53 53) u117 117),(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1186 23),(R Z2193 u59 59),(R u63 Z3234 63)⟩,⟨Z518,(R Z1470 u30 30),(R u48 Z2333 48),Z3575⟩,⟨Z637,(R u98 Z1837 98),Z2632,Z3813⟩⟩,⟨⟨⟨Z172,Z3980,Z172,Z172⟩,(R u23 Z934 23),(R Z2058 u112 112),Z2966⟩,⟨(R Z352 u87 87),Z1247,Z2223,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z546,(R u63 Z1566 63),(R Z2377 u112 112),Z3633⟩,⟨Z664,(R (R Z1901 u97 97) u117 117),Z2679,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),Z2096,(R Z3016 u114 114)⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2258,Z3352⟩,⟨Z565,Z1751,(R u127 Z2422 127),Z3691⟩,⟨(R u94 Z714 94),(R u98 Z1942 98),(R (R Z2776 u50 50) u53 53),Z3895⟩⟩,⟨⟨⟨Z276,Z4121,Z276,Z276⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2135 34),(R u63 Z3128 63)⟩,⟨(R u65 Z452 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2300,Z3463⟩,⟨(R Z615 u92 92),(R Z1796 u97 97),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3758⟩,⟨(R Z773 u95 95),Z1987,(R u127 Z2849 127),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z815 96),(R u48 Z2026 48),(R Z2934 u59 59)⟩,⟨⟨(R u23 Z320 23),Z4164,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u96 Z1222 96),Z2198,(R u63 Z3240 63)⟩,⟨Z524,(R (R Z1499 u95 95) u125 125),(R u48 Z2343 48),Z3582⟩,⟨Z648,(R u98 Z1841 98),(R Z2642 u123 123),Z3829⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,Z951,(R Z2063 u112 112),Z2978⟩,⟨Z385,(R Z1260 u17 17),(R u48 Z2229 48),Z3321⟩,⟨Z551,(R u63 Z1572 63),Z2382,Z3641⟩,⟨Z669,(R u34 Z1906 34),Z2683,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1009 82),Z2109,(R Z3092 u59 59)⟩,⟨(R u1 Z421 1),(R u94 (R u82 Z1319 82) 94),(R Z2270 u112 112),Z3412⟩,⟨Z587,(R Z1768 u33 33),(R u127 Z2428 127),Z3716⟩,⟨Z729,(R u98 Z1949 98),(R (R Z2801 u114 114) u117 117),Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4128 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2151 98),Z3177⟩,⟨Z472,Z1397,Z2313,Z3488⟩,⟨Z619,(R u34 Z1802 34),Z2594,Z3762⟩,⟨Z777,Z1997,Z2872,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
