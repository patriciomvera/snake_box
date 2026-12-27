import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 155655) (lf 9002857885867424759956) (lf 114852675792889672121417788) (lf 155655)) (node (lf 10470203538) (lf 103916399665309) (lf 3473729) (lf 10470203538)) (node (lf 3825541159) (lf 16242073746) (lf 105564793733166) (lf 3825541159)) (node (lf 35737416622125) (lf 7449960527) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 2885902347) (lf 101167352135846) (lf 2048222) (lf 2885902347)) (node (lf 3959644179) (lf 35738221944865) (lf 3514795) (lf 3959644179)) (node (lf 32438747488267) (lf 16980353181) (lf 113262583201856) (lf 32438747488267)) (node (lf 132504104607919) (lf 64329148424243) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1171471) (lf 12953526453) (lf 3359007) (lf 1171471)) (node (lf 157231907782670) (lf 1630343) (lf 3424627) (lf 157231907782670)) (node (lf 1417261) (lf 16175145129) (lf 138554572243056) (lf 1417261)) (node (lf 63225878470707) (lf 16980549875) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 82209907429036952849072140) (lf 1126003273486450842) (lf 3506479) (lf 82209907429036952849072140)) (node (lf 12081004712) (lf 12322920481182758551566) (lf 3473791) (lf 12081004712)) (node (lf 61026184060943) (lf 1941613) (lf 61026184060943) (lf 61026184060943)) (node (lf 1089973376486105234) (lf 1007731) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 1204363) (lf 65424767508519) (lf 1139548161054703804) (lf 1204363)) (node (lf 188423) (lf 106115557138589) (lf 3195205) (lf 188423)) (node (lf 12416524455) (lf 1728663) (lf 105565330604086) (lf 12416524455)) (node (lf 35737416605713) (lf 111225898279995991998988336) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 11476787339) (lf 100617260679318) (lf 3162371) (lf 11476787339)) (node (lf 102814874558603) (lf 11806492703664302850080) (lf 3359083) (lf 102814874558603)) (node (lf 102816082665643) (lf 23757406307) (lf 138551351017536) (lf 102816082665643)) (node (lf 132503030833297) (lf 138005152948403) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 3154239499) (lf 11585104750433446281258) (lf 3490079) (lf 3154239499)) (node (lf 4362346525) (lf 15772278987) (lf 3252619) (lf 4362346525)) (node (lf 11879686315) (lf 59930564976683) (lf 11879686315) (lf 11879686315)) (node (lf 100617462112403) (lf 138554908754100) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 1812127763) (lf 35738222026805) (lf 3359031) (lf 1812127763)) (node (lf 1324083581899038726) (lf 999913480378728590) (lf 100065222246416) (lf 1324083581899038726)) (node (lf 11142328842871013457934) (lf 1639378441399517228) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 4094074931) (lf 1007675) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 10134610055) (lf 65424633159703) (lf 1056891) (lf 10134610055)) (node (lf 12282159251) (lf 139101174472861) (lf 3490127) (lf 12282159251)) (node (lf 15637815465) (lf 14966907031) (lf 131953610063926) (lf 15637815465)) (node (lf 62126769446929) (lf 132506990739664) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 13624500363) (lf 4362543159) (lf 3350935) (lf 13624500363)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 3244397) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 15637995687) (lf 138552290541646) (lf 129205167038635)) (node (lf 132504104607889) (lf 1126034063570518226) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 96216999387275) (lf 103916399648939) (lf 3227941) (lf 96216999387275)) (node (lf 106113677893777) (lf 1941707) (lf 3375485) (lf 106113677893777)) (node (lf 15906250925) (lf 109412288176132714901618730) (lf 15906250925) (lf 15906250925)) (node (lf 133602810945683) (lf 2007225) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 12013707411) (lf 68723570860061) (lf 3359035) (lf 12013707411)) (node (lf 100616656707719) (lf 62127843434569) (lf 131951059927056) (lf 100616656707719)) (node (lf 97318524510351) (lf 16980484331) (lf 97318524510351) (lf 97318524510351)) (node (lf 12416622771) (lf 16846315755) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 13355901063) (lf 11437512780695877238806) (lf 1007727) (lf 13355901063)) (node (lf 3959660571) (lf 9298010295745849426076) (lf 3473755) (lf 3959660571)) (node (lf 1400875) (lf 1810525) (lf 1523770) (lf 1400875)) (node (lf 106114751783081) (lf 1990771) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 10537246859) (lf 12416639157) (lf 3547567) (lf 10537246859)) (node (lf 1812127759) (lf 21743960136) (lf 3457393) (lf 1812127759)) (node (lf 129205167022219) (lf 15168225446) (lf 2064508) (lf 129205167022219)) (node (lf 1466419) (lf 1126033512673722546) (lf 1466419) (lf 1466419))) (node (node (lf 113811198697607) (lf 138001260109995) (lf 3211559) (lf 113811198697607)) (node (lf 160532187676712) (lf 1941725) (lf 3359103) (lf 160532187676712)) (node (lf 1433647) (lf 1062978719843958954) (lf 1433647) (lf 1433647)) (node (lf 133603213598867) (lf 8389615731) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 12013756563) (lf 106115557187765) (lf 3522875) (lf 12013756563)) (node (lf 11745419399) (lf 132505178595473) (lf 113260167282716) (lf 11745419399)) (node (lf 96768768688270) (lf 16175177901) (lf 96768768688270) (lf 96768768688270)) (node (lf 12685090997) (lf 68726792364093) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 141838208024582) (lf 1499191) (lf 139104664527037) (lf 141838208024582)) (node (lf 12080816274) (lf 139100906021045) (lf 3506497) (lf 12080816274)) (node (lf 7046766631) (lf 7852499029) (lf 1425454) (lf 7046766631)) (node (lf 35737416622097) (lf 7449960495) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 9597722763) (lf 101167352135830) (lf 8658067569) (lf 9597722763)) (node (lf 3959644171) (lf 11806492703664571351088) (lf 3342691) (lf 3959644171)) (node (lf 58827831894059) (lf 16913244316) (lf 1572928) (lf 58827831894059)) (node (lf 132503030849681) (lf 65428660052019) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 3154255887) (lf 12953526441) (lf 3408159) (lf 3154255887)) (node (lf 1318945) (lf 7047094345) (lf 3473779) (lf 1318945)) (node (lf 4094009387) (lf 1908905) (lf 4094009387) (lf 4094009387)) (node (lf 63225610002451) (lf 16443662517) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 97317584773263) (lf 1126003273486385306) (lf 3522863) (lf 97317584773263)) (node (lf 1368103) (lf 12322920481182758518798) (lf 3506559) (lf 1368103)) (node (lf 61026049810471) (lf 68727060930667) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089973376620322962) (lf 8255332411) (lf 1089973376620322962) (lf 1089973376620322962)))) (node (node (node (lf 9799024774) (lf 65424767508503) (lf 1139548161054572732) (lf 9799024774)) (node (lf 450583) (lf 139101174472885) (lf 3342661) (lf 450583)) (node (lf 15637749927) (lf 1827015) (lf 113261912113206) (lf 15637749927)) (node (lf 62126769446957) (lf 111225898279995991730552880) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 13624270987) (lf 1515577) (lf 3187075) (lf 13624270987)) (node (lf 85772310036618) (lf 106115557171361) (lf 3391851) (lf 85772310036618)) (node (lf 96218878664843) (lf 16309379299) (lf 1687630) (lf 96218878664843)) (node (lf 106114751733905) (lf 134706483716307) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 5301723147) (lf 11585104750433446281242) (lf 3522847) (lf 5301723147)) (node (lf 270353) (lf 129206509461643) (lf 3449251) (lf 270353)) (node (lf 12684992683) (lf 109412288176133265261609034) (lf 12684992683) (lf 12684992683)) (node (lf 133602945179827) (lf 7986896951) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 3422740499) (lf 35738222026797) (lf 3408183) (lf 3422740499)) (node (lf 1324087979945549830) (lf 999913480378695822) (lf 105562780467216) (lf 1324087979945549830)) (node (lf 11142328842871013425166) (lf 139104396091627) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 7852171315) (lf 16980599027) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 11437512781245968695334) (lf 1056887) (lf 11208351879)) (node (lf 12282159239) (lf 139100905906333) (lf 3539279) (lf 12282159239)) (node (lf 12416524425) (lf 122059885166742) (lf 138550679928886) (lf 12416524425)) (node (lf 106114751783085) (lf 132506990739632) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 7453250302387237781643) (lf 4362543157) (lf 3449251) (lf 7453250302387237781643)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 3342701) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 15571108038) (lf 1917034) (lf 102816082649227)) (node (lf 8855301943827497320616) (lf 1126034063570518194) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 113809185431691) (lf 103916399648923) (lf 3309861) (lf 113809185431691)) (node (lf 10805805200) (lf 1810641) (lf 3391869) (lf 10805805200)) (node (lf 15906349229) (lf 138004481728683) (lf 15906349229) (lf 15906349229)) (node (lf 102816619585683) (lf 1908921) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10403111059) (lf 68723839311925) (lf 3391803) (lf 10403111059)) (node (lf 12282306727) (lf 62127843434513) (lf 100066027552796) (lf 12282306727)) (node (lf 97318524477583) (lf 139104127639725) (lf 97318524477583) (lf 97318524477583)) (node (lf 12685058227) (lf 16846315707) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 13356032135) (lf 101717107957927) (lf 974959) (lf 13356032135)) (node (lf 237595) (lf 9298023808193998979228) (lf 3490139) (lf 237595)) (node (lf 32438747504683) (lf 8389369941) (lf 128655343566906) (lf 32438747504683)) (node (lf 97318524493969) (lf 65428794531939) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11610988683) (lf 106115288719529) (lf 3383707) (lf 11610988683)) (node (lf 157232310468630) (lf 1630279) (lf 3482023) (lf 157232310468630)) (node (lf 837765199746654346) (lf 1908841) (lf 131957099724906) (lf 837765199746654346)) (node (lf 32439284441139) (lf 2007157) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 783705509597364358) (lf 138001260044443) (lf 3359023) (lf 783705509597364358)) (node (lf 1417385) (lf 1810573) (lf 3383707) (lf 1417385)) (node (lf 26941189349391) (lf 1126029664986939562) (lf 26941189349391) (lf 26941189349391)) (node (lf 837769598330101906) (lf 8389615723) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 14161240211) (lf 106115557187757) (lf 3350935) (lf 14161240211)) (node (lf 12282290311) (lf 16174948497) (lf 1277980) (lf 12282290311)) (node (lf 96768768655502) (lf 7584211051) (lf 96768768655502) (lf 96768768655502)) (node (lf 12416622741) (lf 114852675792889672658419804) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 31339772796967) (lf 139104127525053) (lf 1138823)) (node (lf 1237015) (lf 103916399599773) (lf 3522881) (lf 1237015)) (node (lf 7046897705) (lf 1827027) (lf 128654538260526) (lf 7046897705)) (node (lf 62126769446959) (lf 7449731119) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476770955) (lf 828762948696850582) (lf 8658067521) (lf 11476770955)) (node (lf 483355) (lf 11806492703664571351072) (lf 3211625) (lf 483355)) (node (lf 58827026554891) (lf 1827023) (lf 128655746220096) (lf 58827026554891)) (node (lf 106114751766673) (lf 111830139851395719213367346) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5301739535) (lf 864792845495992488) (lf 3440927) (lf 5301739535)) (node (lf 270365) (lf 1663051) (lf 3539315) (lf 270365)) (node (lf 7315234859) (lf 16175145129) (lf 7315234859) (lf 7315234859)) (node (lf 11289920813158069854226) (lf 139104664576181) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 114910844690577) (lf 1126002723126591642) (lf 3162419) (lf 114910844690577)) (node (lf 30239724216359) (lf 12322920480632667160590) (lf 3539327) (lf 30239724216359)) (node (lf 61026049810447) (lf 68727060930605) (lf 61026049810447) (lf 61026049810447)) (node (lf 1482805) (lf 1007723) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1543626759) (lf 65424633258023) (lf 1139548160517701820) (lf 1543626759)) (node (lf 3691175955) (lf 106115557073053) (lf 3359055) (lf 3691175955)) (node (lf 12416589993) (lf 1826967) (lf 1490998) (lf 12416589993)) (node (lf 35737416572945) (lf 132507057856689) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 11476885643) (lf 35737953558581) (lf 3227907) (lf 11476885643)) (node (lf 1286173) (lf 106115288670369) (lf 3457387) (lf 1286173)) (node (lf 129204361732267) (lf 16242262243) (lf 128656685744206) (lf 129204361732267)) (node (lf 132504104607913) (lf 134706483716275) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 5301723143) (lf 11585104750433446215706) (lf 3178789) (lf 5301723143)) (node (lf 532513) (lf 1712331) (lf 3187075) (lf 532513)) (node (lf 15906218155) (lf 109412288176133265261609002) (lf 15906218155) (lf 15906218155)) (node (lf 102816485367955) (lf 2007273) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10134659219) (lf 35738222026781) (lf 3424567) (lf 10134659219)) (node (lf 100617059377319) (lf 999912930287337614) (lf 113259361976336) (lf 100617059377319)) (node (lf 11142328842320922066958) (lf 16175177963) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 4094107701) (lf 16980599019) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 13355835527) (lf 11437512781245968695318) (lf 1056879) (lf 13355835527)) (node (lf 100065692762246) (lf 7084401006900703232156) (lf 3359067) (lf 100065692762246)) (node (lf 15637881001) (lf 1558312547454173210) (lf 105565599039546) (lf 15637881001)) (node (lf 97318524526737) (lf 132506990543024) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1206988891270258698) (lf 4362543145) (lf 3482023) (lf 1206988891270258698)) (node (lf 8117414155484147122316) (lf 106115221553312) (lf 3375473) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 15571108006) (lf 1966192) (lf 129205167055019)) (node (lf 8855234388183685070992) (lf 1126034063570387122) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 96216999387271) (lf 138001394393267) (lf 3326245) (lf 96216999387271)) (node (lf 12886220956) (lf 1941713) (lf 3416479) (lf 12886220956)) (node (lf 15906218125) (lf 1126029664987136202) (lf 15906218125) (lf 15906218125)) (node (lf 133603213631667) (lf 16376463544) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 12013723795) (lf 68723839311917) (lf 3473723) (lf 12013723795)) (node (lf 100617059360903) (lf 16174948559) (lf 102265050841116) (lf 100617059360903)) (node (lf 96218744414351) (lf 16980517101) (lf 96218744414351) (lf 96218744414351)) (node (lf 12148170901) (lf 16846250171) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 5033271307) (lf 101717107957911) (lf 1720445434587955310) (lf 5033271307)) (node (lf 32437539397651) (lf 1581121) (lf 3539291) (lf 32437539397651)) (node (lf 58827026571307) (lf 8389369885) (lf 131953878499386) (lf 58827026571307)) (node (lf 132503030849705) (lf 65428794531923) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 95118293082253) (lf 12953526455) (lf 3244301) (lf 95118293082253)) (node (lf 157232310468622) (lf 1695943) (lf 3539313) (lf 157232310468622)) (node (lf 1053937981860438154) (lf 197919140020264) (lf 133056611369066) (lf 1053937981860438154)) (node (lf 63225610018867) (lf 68727329415253) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 927820697673220230) (lf 846779546229620890) (lf 3408175) (lf 927820697673220230)) (node (lf 1482921) (lf 1941645) (lf 3408255) (lf 1482921)) (node (lf 61026184060971) (lf 9224435015574619766954) (lf 61026184060971) (lf 61026184060971)) (node (lf 1089973376620331187) (lf 1024123) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 14161436819) (lf 106115557187741) (lf 3375425) (lf 14161436819)) (node (lf 819750800968704134) (lf 1728595) (lf 131951865233436) (lf 819750800968704134)) (node (lf 96218677297294) (lf 7584211023) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443187381) (lf 114852675792889672658419772) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 65424767508531) (lf 1139548161054703836) (lf 1204359)) (node (lf 188435) (lf 139100906021037) (lf 3547567) (lf 188435)) (node (lf 11879653543) (lf 1728711) (lf 131953073193006) (lf 11879653543)) (node (lf 62125695688721) (lf 111225898279995991999184944) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 10403045515) (lf 101167352037526) (lf 8657969217) (lf 10403045515)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 3342697) (lf 102814874558611)) (node (lf 58827831861259) (lf 1859683) (lf 131954281152576) (lf 58827831861259)) (node (lf 132504104607917) (lf 138005152948451) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 43433863553039) (lf 1531963) (lf 3473695) (lf 43433863553039)) (node (lf 2214830097) (lf 7181295691) (lf 3342709) (lf 2214830097)) (node (lf 4094042157) (lf 1925227) (lf 4094042157) (lf 4094042157)) (node (lf 102816619602099) (lf 16980549813) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 3326259) (lf 7674638256168252833928)) (node (lf 30239724199943) (lf 999913480378728646) (lf 95667175669776) (lf 30239724199943)) (node (lf 11142328842871013457958) (lf 1639371844329750572) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 3825639475) (lf 8255266875) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 2617434119) (lf 65424633258007) (lf 1139544861982818492) (lf 2617434119)) (node (lf 3691175943) (lf 139101174472877) (lf 3457359) (lf 3691175943)) (node (lf 11879653513) (lf 1630359) (lf 128655075131446) (lf 11879653513)) (node (lf 62126769446953) (lf 132506789224625) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 13624369291) (lf 35737953558569) (lf 3293443) (lf 13624369291)) (node (lf 121506840682651) (lf 106115490054320) (lf 3539307) (lf 121506840682651)) (node (lf 102815948431499) (lf 15638225063) (lf 131955220676686) (lf 102815948431499)) (node (lf 132503030800529) (lf 133605898215603) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5301985295) (lf 11585104749883086422042) (lf 3195173) (lf 5301985295)) (node (lf 4362346513) (lf 1810635) (lf 3219847) (lf 4362346513)) (node (lf 12685025453) (lf 109412288176133265261412394) (lf 12685025453) (lf 12685025453)) (node (lf 133603213615283) (lf 16443580601) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403094675) (lf 68723839311931) (lf 3522871) (lf 10403094675)) (node (lf 11745435815) (lf 1712209) (lf 1179664) (lf 11745435815)) (node (lf 97318524510375) (lf 132507057873069) (lf 97318524510375) (lf 97318524510375)) (node (lf 7852204085) (lf 16980598971) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 11208417415) (lf 11437512781245968597014) (lf 1007735) (lf 11208417415)) (node (lf 1269787) (lf 9298023808194401697964) (lf 3391835) (lf 1269787)) (node (lf 8560118009301034123400) (lf 1558312547454107674) (lf 113262180548666) (lf 8560118009301034123400)) (node (lf 132503030849709) (lf 132506722107568) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 86321394720907) (lf 106115288719541) (lf 3514795) (lf 86321394720907)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 3408241) (lf 8117414157133615890572)) (node (lf 129204361715851) (lf 15570878630) (lf 1982578) (lf 129204361715851)) (node (lf 8855301943827363070096) (lf 1099011914909499570) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 113811198697611) (lf 102816351084699) (lf 3162407) (lf 113811198697611)) (node (lf 12886220944) (lf 1712269) (lf 3539325) (lf 12886220944)) (node (lf 8707709976289488486540) (lf 1126029664987136170) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 133602945163411) (lf 2056315) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 14161207443) (lf 68723839311901) (lf 3506491) (lf 14161207443)) (node (lf 12282355879) (lf 14027448465) (lf 105563585773596) (lf 12282355879)) (node (lf 96768768688294) (lf 139104396091565) (lf 96768768688294) (lf 96768768688294)) (node (lf 16443154611) (lf 1135045111048913082) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 2885804043) (lf 100617327796375) (lf 2056415) (lf 2885804043)) (node (lf 3959660571) (lf 35738222010417) (lf 3318163) (lf 3959660571)) (node (lf 58827831877675) (lf 68725718556701) (lf 138550948364346) (lf 58827831877675)) (node (lf 106114751783057) (lf 64329148555315) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11611119757) (lf 12416639145) (lf 3490065) (lf 11611119757)) (node (lf 157232310435854) (lf 13893165191) (lf 3391859) (lf 157232310435854)) (node (lf 1053944578930204810) (lf 1974505) (lf 138554169589866) (lf 1053944578930204810)) (node (lf 32439284424723) (lf 1675403390463148084) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1187857) (lf 1126003273486450858) (lf 3457327) (lf 1187857)) (node (lf 1482925) (lf 1695823) (lf 3441023) (lf 1482925)) (node (lf 26941189316623) (lf 1126029114627145898) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089971177462849682) (lf 8389615675) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 99516339626131) (lf 139101174472891) (lf 3408193) (lf 99516339626131)) (node (lf 3288670247) (lf 16309182611) (lf 138548935098396) (lf 3288670247)) (node (lf 1450033) (lf 7584210991) (lf 1450033) (lf 1450033)) (node (lf 16443220149) (lf 114852675792889672658288700) (lf 16443220149) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150e27781870a05 0x15160c381910a01 0x1514273818509d5 0x110626d844089cf) (w 0x151e05d854588fa 0xa9a2a4c4db08f9 0xa402d454b8a8a 0x121621c84848a9b)) (q (w 0x112415484370905 0x153e05285188907 0x116a2a8c32b0665 0x136420e455389b6) (w 0x136c238443b8876 0x116e2a4845a88e3 0x12d22aac2cd05d5 0x156626c855789b6))) (q (q (w 0x10fa2adc4390895 0x4d40be443f8942 0x157e2a984b48abb 0x10722b0c1850551) (w 0x10e427244e389c6 0x111a225c44b083a 0x2f22b1c45f0976 0x15541764565814a)) (q (w 0x159e09181688aab 0x2a2b4c0cf09dd 0x1334232456b83b2 0x119606c81c5089a) (w 0x2f22b6c26f0545 0x7c40ed456f8ac6 0x52c0a684088ae3 0x15d6238847c8ae7)))) (q (q (q (w 0xe4a2bbc36b0721 0x3dc19a4579867e 0x15f61e083b48af7 0x1242247c4bb091d) (w 0x15fe23084918942 0x1252219c43308d9 0xf7428f446d89b6 0x160621b8476892b)) (q (w 0x110c239c4d508e5 0x16062c0849a8b07 0x13422c2c4250a71 0x53c14c458788da) (w 0xb9a2c4c2b1056a 0x137c20e458b857a 0x163607b817689bf 0x5ac22fc43508bd))) (q (q (w 0x136c234458f8902 0x10cc222446988fa 0xe2c21c84bc8b23 0x165621c84628b27) (w 0xa3c2cbc1930565 0x166e07b82288b33 0x1122269c4d509a5 0x64c070459d886e)) (q (w 0x5ac21b84608b3f 0xf641ff44378892 0x36421884548893 0x1156013817c8863) (w 0x97c03c821b0016 0x167a2d0c12904c6 0x52412f459f8332 0x97a2d1c27b055e))))) (q (q (q (q (w 0x5da2d2c261005a 0x11cc23545a7826a 0x16a6195835688d7 0x5ea2d5c58f054d) (w 0x136c24645ad81ee 0x16c626a84968b5f 0x111a2d9c2bd05d5 0xac02d45b5891e)) (q (w 0x146a2dbc2eb05ce 0xcda2dcc3e507d2 0x3dc0be45bb81ee 0x9bc13684fe8b7b) (w 0xa9c2a484d884db 0x120c05f44d9883a 0x4cc22a82628907 0x26c27d4455883e))) (q (q (w 0x5ac2b180be89ff 0x7dc1d481e08b7f 0x170e22580be8b83 0x171613c81c704bd) (w 0x141a2e3c4350971 0x14122e4c53b0706 0x14162e4837f06f6 0x1726017835b0659)) (q (w 0x172e27d831d0a71 0x17360a5815306b5 0x93226dc4db0951 0x14622e7c2710246) (w 0x163c15445d184c2 0x130626584c08ba7 0x1342254c5490951 0x7e413044cb89b6)))) (q (q (q (w 0x15d412544db83e2 0x13342144549854a 0x175606c8003089a 0x12fa08ec11d024a) (w 0x48c0b6412589aa 0x5a422d82a6897f 0x10ac214800288b7 0x10ae0a4813e8853)) (q (w 0x11e22ebc5750499 0x11c426844398872 0x12362ab848c88f3 0x10d424045578716) (w 0xdac20344358972 0x12b625d84ac8903 0x101a23ac35108ea 0x5e225cc40d03fe))) (q (q (w 0x92a25dc14b029e 0x48c1a745d98382 0x12ae26a84aa8bb7 0x5a22eec4390491) (w 0x60c278455f8abe 0x13c60ac81850a0e 0xc4a283c3630801 0xd8c1c445df857a)) (q (w 0x178e15e82ec8bc3 0xa522f2c27109ed 0xafc18945e7829e 0x17a6256834e857f) (w 0xaca231c59308c5 0x17522c9c2b503f2 0x8a20ddc1bb037e 0x75413245eb83aa)))))) (q (q (q (q (q (w 0x17be13d82628bdb 0x17c615a814f0561 0x5e2017c02f05d9 0x7541dc45f3833e) (w 0x135422143b987e6 0x92c2c180bc89ab 0x2fa2fac26f019e 0xe4a2fbc2150b22)) (q (w 0xd8c1a545f9835a 0xe5a2fdc3db06f6 0x29405d45fd867e 0x125e26a84968bff) (w 0x135605283170bfe 0xf94163809b062d 0x180e16c83908c03 0xd62302c3790725))) (q (q (w 0x97a1acc2cd05aa 0x2ea303c1f703fe 0xfcc21046098132 0x101e1f584068c17) (w 0xca2efc3250bbd 0x137420e4037806e 0x122e24582b889bb 0x1392306c4d107f9)) (q (w 0x121c237460f8872 0x107410a84e508df 0x1846138824a890f 0x89a2acc5590839) (w 0x1dc1114613821a 0x1856079833480ef 0x72c1d946178686 0xfc421046198786)))) (q (q (q (w 0x187611e82268c37 0x88a30fc3c1080d 0x294127462187a2 0x189605283168c47) (w 0x107224dc4a10935 0xaba250c24b0c1e 0xcfc1c8460f84ce 0x18a602280bc8c4f)) (q (w 0x18ae11180170441 0x16a22c5c3250b15 0xc9415f45a987e2 0x173e1ef85ce857f) (w 0x17d226ac3e909a9 0x32c2ff45f587be 0x10be21780028c5b 0x362001c42d0005))) (q (q (w 0x113c06c442d889a 0x113e22880d8889b 0xae206cc45301b1 0x139420e42b98912) (w 0x1076270841c88a3 0x1132229c4cd08ad 0x133c15c444d899e 0xe26480028573)) (q (w 0x10ba227c4c9089d 0x11ec233442f893e 0x119e212856c88af 0x184223dc02d0b91) (w 0x156c3164489813e 0x8742b8449f897a 0x1326016813c843b 0xe22266c43b08f9))))) (q (q (q (q (w 0x16d405e44cf8ab2 0x139613a843089c3 0x27c2008587062d 0xaca2acc271063a) (w 0xc74300456d851a 0x133626682a88ae3 0xbcc270c4e105c1 0xcfc30145c9808a)) (q (w 0x183e115860e8c23 0x2ea267c363099d 0xaca316c4e30b3a 0x18c60bf862f84ce) (w 0x382319c4850549 0xc5231ac2410486 0xe861ff84890742 0x6d21ffc0130015))) (q (q (w 0x18de15a82b1029e 0x18e60d3827b0565 0xe7424484790891 0xe7618e83e10746) (w 0xe821d1c36f0725 0xe2a1d0c31d013e 0x103221ac2a9086a 0x1bc041444983fe)) (q (w 0xd52037c0b70166 0xc842064479859e 0xb0407d83388c77 0x18fe19583548c7b) (w 0x89a320c3c50765 0x10c4253464381e6 0x191e167863e8c8b 0x99413181f303bd)))) (q (q (q (w 0x192e0dc82148c93 0x1362326c0a904c5 0x524264464f84de 0x754110465184c2) (w 0x195611e82ae8ca7 0xcd4199801b01f9 0x89c0f881e08037 0xdb41c846578452)) (q (w 0x196e13782a48cb3 0xf5232ec26f054d 0x19861e3865f8472 0x97c131807903bd) (w 0x19960e982288cc7 0x199e14081c704c1 0x89a334c3f50841 0x29418a466b865e))) (q (q (w 0x19be1f684208cdb 0xeca335c3d30cd5 0xbbc1ca46218c42 0x19ce1b084088ce3) (w 0x98233ac08b0175 0x73c1da467783aa 0x9ec15746798786 0xe8613883a08cf7)) (q (w 0xcca33ec0410ac9 0x294060467f857a 0x1a0e04280be8d03 0x1a160c5818f0861) (w 0xe1a343c0970179 0xf54157833b02fe 0x1a2e06882b08d13 0x1082346c23d0561))))))) (q (q (q (q (q (q (w 0xb441c8468f87d6 0xbd419f858b0d23 0x1a5616482e68d27 0xcda2fcc3410bf1) (w 0x1cc2ef4697820e 0x15ac130407b80f6 0x16062c0824c8ad7 0x17da26ac08b09a9)) (q (w 0x10e412645f78116 0x1a6e19f83328d33 0xf5234ec3c907a9 0xc94210469f83fe) (w 0x1a8e07c817a8d43 0x992352c11902d1 0xcac1af46a7826a 0x1aae13884008d53))) (q (q (w 0x141a2f0c37b0bc1 0x175c32e450787b6 0x18922ebc26f07be 0x7cc132462587d2) (w 0xcfc32c46ad84c6 0x15602a817a8cb3 0xbb2357c13504c5 0x7cc20542ed80ae)) (q (w 0x5ec215817c8d63 0x1ace07783348857 0x1ad61af82d106ad 0x15b2327c3df0c9d) (w 0x764130456d834a 0x1ade14482b083b3 0x97a35cc0ef02ed 0x2f235dc26300f2)))) (q (q (q (w 0x38c0b546bd8136 0x1b060fb81de8d7f 0x157a231c46302d5 0xa6a2afc5e10246) (w 0x2a14dc14f03e6 0x50c2ea46c380ea 0x1b1607b82268287 0xccc19c810b01f9)) (q (w 0x1b1e091853281fb 0x1462364c2310a19 0xaf419c46c78d8e 0x3f615e80fc8d97) (w 0x1022366c3010625 0x84a367c40b05b2 0xaf42aa46d18382 0x1b560d3867a8da7))) (q (q (w 0x5aa36bc2bd066d 0x5419c46d9808e 0xcfc19a46db8026 0xd7412881da8dbb) (w 0x101c20482cf03e6 0xecc1d8807d06e2 0x10c276435d8782 0xbcc1c543b3809e)) (q (w 0x101e02785c28717 0x13e2276c27709f5 0x186a27cc5170132 0x120a36fc3b1060a) (w 0x15a429146e18116 0x9bc2ee84508ad3 0x13c29045dd87be 0x5dc01383fe8dc7))))) (q (q (q (q (w 0xfcc0ef43ff82f2 0xffa372c26304ba 0x4a435dc2630d76 0xe4c16a83968dcf) (w 0x9940a582608dd3 0x1bb619583348dd7 0x5da377c1f904bd 0x98a378c10d0212)) (q (w 0x1bba379c1290976 0xdac1c946ef83e2 0x1bde16382e08deb 0x19fa37cc0f50451) (w 0xfcc0ec46fb87a6 0x1b361f986cc83b3 0x102237ec3f50279 0x1d437246ff8782))) (q (q (w 0x90c15a470184ba 0x1c1612082b08e07 0x1b6c351470784f2 0xfcc19683348d47) (w 0x5c0bd470987ea 0x1c36361870b8022 0x7fc303802d04c1 0x5da387c41f03ee)) (q (w 0x4fa388c14d02a2 0x1bc409fc17b0052 0x426086810901b6 0x1202389c27f055d) (w 0x1032224c36b0892 0x53c2bc448185a6 0x1c5e12187128e2b 0xf1c20781f907a9)))) (q (q (q (w 0x1c6e16383168e33 0xcd238ec1230699 0x15cc2d4471f8686 0x1c8e11e867a8e43) (w 0x103a2c2c5850a45 0xad2392c3210526 0x7dc11047278476 0x64c14782ae8e53)) (q (w 0x1cb601481768e57 0x89c110807503c1 0x1cb6396817a8e5f 0x1ba236fc3f10dbd) (w 0x31433a4731868a 0x1bfe1f586fe8ceb 0x1b0a399c0ef01c1 0x1cd613082630266))) (q (q (w 0x40c19e82b90949 0x12960d380e08573 0x13c2854737835a 0x159e1c185668e73) (w 0x178a31fc3f10c7d 0xfbc21045e3864a 0x1976212865c8e77 0xd722f0c4230bc1)) (q (w 0x108c283435d87d6 0x11261f684488a0f 0x122237cc0930df1 0x107c366473d87ba) (w 0xe2e1be838a8d9b 0x156238ec3e70e39 0xc94369455987be 0xe76209839c8e7f)))))) (q (q (q (q (q (w 0x157a323c3f10c8d 0xf841d0455f8706 0x1c761c1871c8743 0x17222ebc4250bad) (w 0x9c41ce45c986fa 0x193e212864e873b 0x157a2eec4250bb9 0x8dc157455f8846)) (q (w 0x1d0e0f982228e83 0xf523a2c011044d 0x1d260ff8747867e 0x2a3a5c0f70441) (w 0x72c0eb80e10256 0x1d361a9832c8257 0xd5c1aa80310275 0x4ee322833c8063))) (q (q (w 0x191627782f30a55 0x88a3a7c1c90441 0x1b123a8c3d503ee 0xb1c1a84753846e) (w 0x19061f5864086a3 0x2aa16ec2dd0721 0x4b40bb40ab80e6 0x1d5e1a283968eab)) (q (w 0x9ec3acc27901c1 0x1d760d387228eb7 0x1cc12e86fd04c1 0x132413046fd8012) (w 0x132613c80df0b8a 0x97a3afc3f304bd 0x71c0704761829a 0x1d960c9867a8ec7)))) (q (q (q (w 0x90c3b3c199055d 0xba619282e88ed3 0x1d8a3b5c0f30ec5 0x1db61328263050a) (w 0x1dbe0d281ab0ec5 0x88a3b8c1d50ebd 0x1d8c11147738122 0x1022078c01701e2)) (q (w 0xc3c19c477587de 0xcda3bcc32d0eef 0x4c3a2477b8582 0x99401384ba8027) (w 0x1df607a817c8e8b 0x1cb23a2c74504bd 0x74c3b9477f829e 0x97403982228f03))) (q (q (w 0x1dac113478383a6 0xd1434e476b8446 0x90c1a1869c8f0b 0x1e2612183d48f0f) (w 0x3823c5c1c10429 0x3823c6c6ef0de2 0xf543c4878f8482 0x1e4611f80e08f13)) (q (w 0x1e4e1f7828304c1 0x6a3cac3ef04bd 0xf1c39b4797867e 0x3823ccc2af0e8e) (w 0x1e643cdc28b051e 0xf5420185f88f3b 0x100e3ce8799068a 0x14aa3ccc3c107a9))))) (q (q (q (q (w 0xf9c126479d858e 0x9041bb80e08f3f 0x1e523d0c4030486 0x9fc3ba479584fe) (w 0x100e31a84028eeb 0x1e8420181a70af1 0x1e8604d84f48807 0x15923d1c0cb09dd)) (q (w 0xac23d2c1690ac6 0x15fc17047a78516 0x10c3d2457f82d2 0x1eae17c83968f53) (w 0xa9a3d6c0990ce9 0x33415247af830a 0x40c19e47b18462 0x1ece11e8220867b))) (q (q (w 0x14da3dac3c70b09 0xf8c3dbc539078a 0xf0c29b47b987be 0x7dc18682228f77) (w 0x13c29547bd83fa 0x16fa3e0c3250f7f 0x14aa3e1c385009e 0x13c34047c5864a)) (q (w 0xe9419387968f8f 0xf0c29a85370382 0xeec06e84130846 0x110c09287bd0a1a) (w 0xf1c29c83df0f8e 0xf2c3dd41258a06 0xf841ee87b68f8f 0x25c05285d08f6f)))) (q (q (q (w 0x1f0405e45d1883e 0x1f123e4c4e30b3a 0x17443e487cb870a 0x14343e3850303ee) (w 0x7f415880c30f7a 0x117c35245d183fe 0x2fc28c84470c0e 0x140c20f804f024a)) (q (w 0xabc0bf82b10186 0x174420a81ff03fa 0x143404587c50f6e 0x7043dd41258f7a) (w 0x174619f86e883fb 0x5a40bf81850a6a 0x11442ca85230a06 0x14343e381250f6a))) (q (q (w 0x7f410c46a58f7a 0x1eea0fec50d0f8e 0x128c0df8329074a 0x46c06c8431085e) (w 0xeec0f281210246 0x39c07284df0982 0x1ee4228846f03fa 0x6fe28687c70f6a)) (q (w 0x14e429b81c10bb9 0x6fc3e383c70786 0x148c3de850d0a06 0x12421741bf824a) (w 0x57c151827501b2 0x85c0e180e501ce 0x11442378485090e 0xd941c3404987b2)))))))) (q (q (q (q (q (q (q (w 0x128c29a833b0862 0xc9c1948797066a 0x59c0718205074a 0x143428181e501ba) (w 0x10742e384510b2a 0x57e1ec84df0982 0x10c41fe84b306cd 0x57c0c08185053e)) (q (w 0x1a942688049045e 0x14e429b83d90876 0x4f41a383c70786 0x146438786070232) (w 0x79406f841f037e 0x14343e385030776 0x4943da85230f7a 0x1243e585028093))) (q (q (w 0x1754072816a8093 0x48408d84a10542 0x14640e08565014a 0x16742ca811904be) (w 0x13c27184510d4a 0x23c192852b070a 0x7dc0f2841f011a 0x148c3e3850303fe)) (q (w 0x1243db81250f6a 0xf0c29b87bd0a1a 0xefc22b84c68093 0x149a090c1eb038a) (w 0x14b2092c4f109ce 0x6ca0afc3850706 0xd8c38e4181821a 0x97c10d81768367)))) (q (q (q (w 0xfa42c08316837f 0x29402180bc838b 0xe0c09187a883cb 0x7f613984e483d7) (w 0x7bc1df8685098d 0x8161cc872e83df 0x3a2139c1cd04c1 0x4cc3a240e9801e)) (q (w 0xf6c1bd84ce853f 0xa8e083801a8543 0x1c7a051c0a30851 0xd1e195832981de) (w 0xc5a1b2c69908a1 0x17ca18bc4010692 0x4fc35c43498232 0xd9e0478428827f))) (q (q (w 0x18021bbc3770c75 0x114c21643bf892e 0x10a61f185d887b3 0x10c61f583c10815) (w 0x81e15282070495 0xe52229c55b0c51 0xfc4354445785b2 0x28605080a28947)) (q (w 0x2341b340a3885a 0xd76195835c811b 0xd6a1b3c56302d1 0xe52259c14902a2) (w 0x48c12444c186f2 0x884396870c898f 0x137e07b84cf8d8a 0x1902272c1150c29))))) (q (q (q (q (w 0x882273c32b0396 0x1592278c1f303f2 0xb1c2ed4581809e 0x1cba2ecc38507d2) (w 0xc21e45db81da 0x10f6099864c8007 0x1eaa2eec2bb066d 0x158c0b645f38682)) (q (w 0x5ec2814601817e 0x18ee116842c8c2b 0x5f2320c1530e29 0xe14203464d80b2) (w 0xe041bd852e880f 0x1a960d687308d33 0x107c33d81490bdd 0x169620f85a48bdf))) (q (q (w 0x14d2354c343066d 0x6bc1cb470d8846 0x6540bc4397868a 0x38c2ee470f8252) (w 0x1c5602780be8bbb 0x14f61f083e50a79 0x1c7620f82870ec1 0x107c12f85a50279)) (q (w 0xe141bf852e8b4b 0x13f413b85408e3f 0x13f604d84fc8e8b 0x1af21dfc3bf0d79) (w 0xfa431647618ab6 0x57415347a9814a 0x1104239847d049a 0x15e20aec4190886)))) (q (q (q (w 0x5942eb47ab85aa 0x2940ae856502c2 0x56c2b2415d84de 0x138c32783650b3a) (w 0xfa4052826f02ba 0x38c115822682b7 0x1af20aec16b0552 0x4bc13141618b3a)) (q (w 0xd9620f866682cb 0x199e15285610e89 0x59620f828502c9 0xe8a3a2c1f701c1) (w 0x82c3e147b58352 0x11f410342098412 0x81e221844108e6 0x56a0d7c1af0be5))) (q (q (w 0x704250415b884a 0xf9429f45f38796 0x52c01843dd87ba 0x55a018c41f06ae) (w 0xf0c3a347b785aa 0x1ef61e183d48f73 0x189a3e3c1230c45 0x161c1fd47c986ea)) (q (w 0x1f2e0a480e087f7 0x26405e47cd8222 0x1d863b0849c8f9f 0x1f46163809b0b91) (w 0xaba3e9c28b01c1 0x14ea3eac1a70c82 0x157a3ebc51d0246 0x14ac2778645008e)))))) (q (q (q (q (q (w 0x1d863b085708fb3 0x1f6e06e80df0369 0x13e23eec04f0a2d 0xf8c2f944f9809e) (w 0x12561f484948be7 0x1f7e2b286bd09e9 0x3cc1a187990e5d 0x1c6e1f2871a8fc3)) (q (w 0x18fe251814d0c7d 0x41c08886530d39 0x6ac06887028fc7 0x8ec06e87e28fcb) (w 0x1f9e278872e8fc7 0xb14163863f0a49 0x20e04180b08c7f 0xade06881a5056d))) (q (q (w 0x2ea345c2910d15 0xada27cc0bf09f2 0x87c3bb42b7851a 0x1fa619883128eef) (w 0x3823f5c0a50a3d 0x34415887ed8512 0x3442b642b7856e 0x1fbe049800a8adb)) (q (w 0xc3c34d47f18122 0x8f43a8869c8fe7 0x13260e384c88feb 0x1fde11d80dd0f09) (w 0x1f723c3c0dd0f0d 0x1fe605f80bb014a 0x19523fdc1510369 0xcd23fec7db03fe)))) (q (q (q (w 0x5a23ffc0f30222 0x19a426448018ade 0x4960ac81249007 0x1b420b2c0a902c9) (w 0xfcc33c46d18796 0x1d4611c87508cf3 0x1e2a37ec0750df9 0x109c2b0478b8796)) (q (w 0x131e1f384c68ac3 0x1aaa3fbc4030fed 0x7e43a146ab87be 0x1f1e1f287c68e87) (w 0x1ad2063c0c70fa1 0xe142bf47d187ea 0x201611e869c8aff 0xec218bc3db062d))) (q (q (w 0xa82403c32b07e2 0xa4c1bb42a18846 0xdde0a680e08527 0x202614587db0e81) (w 0x1c9a09ec1490279 0x8dc3d347278356 0x202e1b185328f4f 0x53c13c87e301c1)) (q (w 0x37408888048fc7 0x203e11e8748901b 0x18ba2afc2f30abd 0xa342cb462f833e) (w 0x31606284fa8b2f 0xaba2edc0dd0bb5 0x204e14688118326 0x14ca2afc1870abd))))) (q (q (q (q (w 0x137a3ecc5190fb2 0x1fc240ac23b0332 0x8dc35b48178e5a 0x116400080ea8d6f) (w 0x7a407f844d08ca 0x1f1c3cf816d028e 0x11cc22f81230ace 0x2941c18443088e)) (q (w 0x3ae14587408003 0x97a0a3c59d03c9 0x3820f2c22102de 0x1d8c0f241e98252) (w 0x137c0e3859e8707 0x116a226c0f70442 0x994130811904ce 0x11661f985ec84cb))) (q (q (w 0x116e0ce80ed02ed 0x1ac203bc07d00ed 0x164215446583ee 0x4340f440f581ea) (w 0xafa2cfc17b02fa 0x89215fc0070602 0x1b2c1d7833707a6 0x15840c2858e844b)) (q (w 0x163e0c28386875f 0x157a2f6c66f0659 0x41c398455f808e 0x1e5c19f83350d63) (w 0x206631a82b08e83 0x11ae3c5846b0851 0x14fe29f871b0a61 0x206e34c837d0a75)))) (q (q (q (w 0x19b62ff84970cd9 0x135240ec1b108ad 0x135628685330f3a 0x1c1240fc1230f49) (w 0xb4c40e47058512 0x18942c38506903b 0x14d4299879d04de 0xd2428148218a46)) (q (w 0x15942c0834f0082 0x17242ad84ad09de 0x1894052849d0932 0x14d4299879d06c6) (w 0x18c428343499036 0xd8c25a84d10712 0x19143178502869f 0x13441a785d90a0e))) (q (q (w 0x189424c846d095a 0x14cc3ce842306c6 0x19721a7c81b0a6a 0x115c24e817f090a) (w 0x148c3ce82d30c4a 0xfc418c85390a66 0x208429c44d187d6 0xfac18c84d10b93)) (q (w 0x48c28144d187e2 0x29422b81c50346 0x1e742b482d304de 0xc6429c85330a46) (w 0xfac18c84d10b92 0x9c40e2445787e2 0x12720e2c2c7013e 0x189405284ef08a6))))))) (q (q (q (q (q (q (w 0x14ac299879d103a 0x114e22b83f10632 0x114c29c83490a55 0xfc41f583d70632) (w 0x20743d1445388ae 0x14e41a7852a89a3 0x115c22980c309a2 0xd3e1f883eb0632)) (q (w 0x1842229c0470afd 0xd3c28c445785a6 0x48c0e2434f87e6 0x1ec40458546838b) (w 0x151e0d6870289a3 0x172629083810a49 0x191a24bc4970e35 0x11042c045d985b2))) (q (q (w 0x164c070462f88fa 0x191e38280e08c63 0x14b634c881b0a59 0x1c6a10ec0750439) (w 0x1c6a1fdc36307f6 0x14d22c3c5070b0e 0xd3c21046999016 0x3840f882b08e0b)) (q (w 0x15b43f28267076a 0x30c3d185870776 0x14d41a480a507f6 0xb1c2fd43498a66) (w 0x91c24a83488f63 0x1844410852b0646 0x1c1418c830505a6 0xb4c308870d069e)))) (q (q (q (w 0x13ea1a4c5390bb2 0x14ca064c5230192 0x10d2405c52b0702 0x148c29a84270c8a) (w 0x19b61f4866c886b 0x6e41da83050841 0x1c6c24e84390496 0x14ac29984fb013e)) (q (w 0x99c12385b90782 0xd3c1a483c10d9e 0xd0c3c4449d8632 0xd0c3cc478981c2) (w 0xc8424e481b8486 0x7a21a4c5d90692 0x10f42b5449d839e 0x98c24e82608ad7))) (q (q (w 0x15607c8054893b 0x17aa24bc4970179 0x2a049c0fb0126 0x19dc01680a7814e) (w 0xc24310402d8ee2 0x126425687b08613 0x10f4053856a8933 0x1ec42658506887b)) (q (w 0x12b629c85330a6a 0x15a429186c90869 0x4a40ab819502fe 0x1dec19d834301c2) (w 0x10d6296843d01f2 0x10d221ec0ef0d51 0x38414281290ee2 0xb6416d8679087a))))) (q (q (q (q (w 0x146421083050616 0xb0407c8338886b 0x115c1a484348583 0x158221ac34f0646) (w 0x14d436487b10952 0x12a629c85330a46 0x2c05480830186 0x2a405344cb864e)) (q (w 0x2a634c8538814f 0x73c01284cb0a55 0x76413082630016 0x12a2012c02d014e) (w 0x24c2958523019a 0xc9c28c8503004a 0x115c1a78323086a 0x12b429540258692))) (q (q (w 0x115c193802504ce 0x191422940258632 0x14cc29a84ef058e 0x9860b280e0805b) (w 0x1b240c2804f0dc1 0x114e291850d0a6a 0x114a254c08b0e29 0x16142818523019a)) (q (w 0xc241dc44538a56 0x9428c845303aa 0x115c1a4834f086a 0x2bc2cb8818804b) (w 0xc2613e8769093a 0x46429a85430059 0x9f405780d104c6 0x1e8c04b8496805b)))) (q (q (q (w 0x18d40a4856d04c6 0x13c01682b30562 0x14ac13e83190a66 0x9428c83090a06) (w 0x115c1918349069e 0xb6099800a804b 0x92184c70d0a71 0xd2428c40258bb2)) (q (w 0xd2602784968647 0x13ba1dcc55b095d 0x13ec2998535018e 0x44c2958067086b) (w 0x3541a187990302 0x384313830b087a 0xa0c14382d305b6 0xf041a786cf080a))) (q (q (w 0x176401283230e0a 0x19c16c877480cf 0xc8401283c10646 0x2440054025804a) (w 0x35611486f900cf 0x8a411581b90a91 0x88a089c0f70d8a 0x107c07087630dde)) (q (w 0x3b437882268303 0x443be41818302 0xc8e3bf845485b7 0x138a0b0c16109c5) (w 0x167c281434f8936 0x11560bc850288a7 0x187a1b7c36f0af1 0x9ec0ed445786ea)))))) (q (q (q (q (q (w 0x127615781f301c2 0x1302256c1cb01c1 0xefc27a44c1834e 0x1e821dfc5170a36) (w 0x198a265c0bb0bfe 0x1c4c1f7827f0482 0x158412081e88ac3 0x2fa0f4c7130e2e)) (q (w 0xbdc2c5456b808a 0x167e094815685ef 0x81e20b8413040d 0x105e107820b0a91) (w 0x15fa2a4c2bb05c5 0x1c222bfc2c70246 0xb8a2ecc33f0d62 0x196a2eec16b0bba))) (q (q (w 0x140a2f5c5650a8a 0x8ac0bf862189be 0x5fc0c386208cef 0x1ebc33b82a4830f) (w 0x104c2e94621854e 0xbe42fe45d38836 0xa1401e859e8cef 0x167e11e84de807b)) (q (w 0xc3c2dd46a98342 0x1c1608685da8d63 0x10c1b3c367017d 0x8e439487468e1b) (w 0x3c08081428e2f 0x5ac0b480690042 0x156c2ca80bf017a 0x5442fe400f83da)))) (q (q (q (w 0x19741b440218c4e 0x41409d40698246 0x416020873e8203 0xa9a09dc3ef0819) (w 0x3e24282a9001e 0x50e242859502b9 0xd6a0aec44b0181 0xdc41ad416985aa)) (q (w 0x89a1b4c3ed0592 0x15c0054729847e 0x15c2326c64d0ee3 0xfd435344998932) (w 0x1a9e24682e08ae3 0x12e23bac0f70671 0xcda3bdc41f05a6 0xe4c3bec1070616))) (q (q (w 0x189c29a4345868a 0x16121c9c523084e 0x14d23bdc3930ef6 0xb821a2c427068a) (w 0x111c299848f0f3a 0x120416686bd0b9a 0x15a4022829309f6 0xbec17a84ef0a56)) (q (w 0x109c29a841f082a 0xe4c1a280e105de 0xa4e291877b0b0a 0xd16020804f08a5) (w 0x14d414983750b09 0x140a149c523084e 0x7ac299439382d6 0x109c29141eb89de))))) (q (q (q (q (w 0x1af634984538a6a 0x14aa3bdc6ef0cc5 0x1f242c246bd8d7a 0x11c277477f88a6) (w 0x15fc29947998d7a 0x1af635e858507da 0x1e862c282930e75 0x1e8428c86bd0841)) (q (w 0x1dfc0bf82ef0526 0x1af63bf84530f56 0x114c35e82fb0f31 0x65c07046bd8efe) (w 0x15e419487190f33 0x17b42298585067e 0x1af4281845705aa 0xa4c229877f05a6))) (q (q (w 0xaec17242938b0a 0x1ce039800a85cb 0x18a2229c57b0a05 0x148a2c2c2e10b6a) (w 0x13fc26845b5819a 0x1af614985230a1a 0xd52240c36b0901 0x65c373477f859a)) (q (w 0x134606684d08f43 0x133e11f80ed099d 0x1d9a375c41f0dd5 0xe0c15747678476) (w 0x9e43b2841f0ece 0x19d604d86748707 0x1072319c63308a1 0x7e434f441d8bd2)))) (q (q (q (w 0x120c10885d28bd3 0x826209804f0412 0x4a413d81930d75 0x120e12087bc8423) (w 0x1e821dcc3b90f61 0x10ec306469f8c82 0xf6e1ed83630846 0x1042a4c549066d)) (q (w 0x3bc35c817d0222 0x77e03e81de8c1b 0x1aea3b3c3c70d9d 0xf243a346bb82ea) (w 0xf94163841c8f5f 0xa04070441d8702 0x47c2ea47bd850a 0x2f43cf801f001a))) (q (q (w 0x11cc271859d0c5a 0x1142c2401f89ba 0x175608687ca8b0b 0x5823cfc2b30562) (w 0x17c4149416187c2 0x20663ed82ae8be3 0x187240ec23d0525 0x1440db461d81ee)) (q (w 0xad2410c72d02fa 0x1f8e11e868d0fc6 0x1ae2411c5830911 0x8dc1c14825833a) (w 0x4a413d81be8707 0x6fe20f87650326 0x122404c85830181 0x1e2c234865a904f))))))))) (q (q (q (q (q (q (q (q (w 0x9ac05180bc88d3 0x156c047822d045e 0x11442e184cd09b2 0x10b2047c29d0526) (w 0x2e4046824b04d2 0x121c050863a811b 0x10e40dd808d0c5a 0x23614e829308a2)) (q (w 0x8bc026c04b009a 0xa9c154808f04d6 0xa74149843b08fa 0x2863538388811f) (w 0x1b82051c08b0f51 0x41c2ae40b98462 0x1ae20ddc13502f2 0x34a117c1350336))) (q (q (w 0x3342fb442d833e 0x10c2df44878462 0xf861f085368c77 0x5da353c30f066d) (w 0x116e0e3845b0f32 0x1fec06980af0275 0x100c2f787130c6e 0x2be389876f050e)) (q (w 0x163a0b4c2cd02d1 0xa4c29185350152 0x125e24b853a8b1f 0x1dda0abc12f02ad) (w 0x19a229dc1d5065a 0x148a29dc53b061a 0x191429a44ed89da 0x1b8609c87d08bdf)))) (q (q (q (w 0x3823bbc23f0f09 0x71c3bb87858c82 0xa4013826303aa 0x11ec19a4029883e) (w 0x53c0a8838f04c6 0x55a1c7c12f083e 0xde401d803304a6 0x4bc014838f059a)) (q (w 0x1ddc3d7821b01c2 0x38401081c703aa 0xa60ea81c70eee 0x4cc0c080f70645) (w 0x1e4411340338a76 0x1daa01dc53b038e 0xee29d803b0436 0x14b40a184bd0b1d))) (q (q (w 0x4be3df81850526 0x14bc27e804f092d 0x148c28185cb025e 0x1a7429d80c90676) (w 0x34a097c1c703aa 0x4bc3f1867b0ede 0x86c34e832f0dc2 0x59419281c703aa)) (q (w 0x4be01480330076 0x55e06486670a45 0x14ac1a284ff0179 0x140c0ab847d0882) (w 0x8ac11e881d0192 0xec0b2812f044e 0x71c19280290066 0xcbc34e40298a76))))) (q (q (q (q (w 0x89c07d800a8067 0x74c11e853b0052 0x36c11e80ae8053 0xa601d8029037e) (w 0x2be1c180ed01c1 0x132409c86fd0015 0x107c07085c504f2 0x18ac07980af815e)) (q (w 0x1ecc20f85a30446 0x92014c23d0052 0x167a012c41f0d42 0xb1c270412f8326) (w 0x112c2b241398a66 0x596186875282af 0x594097881501c1 0x5961868642825f))) (q (q (w 0x1f120c0c23d01c2 0x69415a41bf8b02 0x16740df80c30f46 0xfa4052824b08ee) (w 0x4bc2818519047a 0xfe434441c78052 0x1cbc29c8309075a 0xc64071840d0f66)) (q (w 0x171c22f862502d6 0x110c22382c50b62 0x7ac0df84b306ae 0x5fc061837f083e) (w 0xac4021814902a2 0x140c28c8535047a 0x6942778029025e 0x6fe0c082670caa)))) (q (q (q (w 0x13bc2a187a30c75 0x16a401941eb86fe 0x11cc2e785330062 0x26430485390886) (w 0x30c147814b02a6 0x15b415a82af09f6 0x146428181eb034a 0x38c09785350052)) (q (w 0x6e411180850442 0x8f40c081bf038e 0xc60c0823d0faa 0xce0b5814708c1) (w 0x14e429581c509f5 0x51e2e585190a66 0xc4186833f0ea1 0x6061b884088297))) (q (q (w 0x107c184828b0ecd 0x2f20dfc14b0062 0x2aa000c0a50002 0xb8a055c59b053e) (w 0xb0c08041c585e6 0x71e11c87b88203 0x1d6c0948635055d 0x126c18a41eb82f2)) (q (w 0x1a3413f87e284a7 0x1b4c0088770853f 0x14ac07b87b300ea 0xdfc2df42c38c3a) (w 0x30c18ac5350a86 0x21411e80f30c6e 0x140c197c04101c6 0x1954031868c86af)))))) (q (q (q (q (q (w 0xd5c029806686f3 0x1b0a033c0170e7e 0x1ecc39f801100a6 0x1f9c0a784ac8023) (w 0x8f4393868d056a 0xf0436743578f66 0x48c386438387d6 0x1464277838f8a66)) (q (w 0xfe632a817f0186 0xfe2225c8230c11 0x1f6c397861b0a0a 0x44042823d0caa) (w 0xe3a1fcc50300ce 0x146427785350a86 0xfe43f3861b0a0a 0x44042823d0186))) (q (q (w 0x10821c7c50300ce 0x1f9c08883d50752 0xe3c34682b50c6e 0x8f403387b30022) (w 0xe3e0a780e080cf 0xea615a81070c6d 0x128423b839d04a5 0x14dc138809f0e7a)) (q (w 0x19bc30d85390b96 0x94e21083d709f6 0x11742398099049d 0x94c299812302ce) (w 0x59e27d842107ae 0xad439381f3071d 0x382129c23d0d1a 0xe76083838f834a)))) (q (q (q (w 0x11dc2ce81050179 0x14e41ef848907f3 0x88c0dc80e1051e 0x3cc28c84fb0132) (w 0x30c113839d055e 0x19c111825301a2 0x5fc0b3439d847a 0x3441ce81f30caa)) (q (w 0x6e411380e304a6 0x146411e80670446 0x59e281853506fe 0x150c06180430065) (w 0xdfc0b383a909de 0x89c07185190a6a 0x14ac281823d00ce 0x1b404040338586))) (q (q (w 0x19e1e3828b0402 0x382036c1ab071d 0x1b4157828f01e6 0x88c184868b00ce) (w 0x19e019823d0f66 0xbac1988011044d 0xde4032823d0a56 0xc240f9866101d6)) (q (w 0x46019806704a6 0x20614781a50ca9 0xc24040801101c1 0xfe412540118066) (w 0x14ac28c84fb0132 0x440d582af04ce 0x6e412980c301a2 0xcc208823d00ce))))) (q (q (q (q (w 0x8ec06e87e08023 0x59e019830900cf 0x103c16782d305cd 0x20243978331079a) (w 0x1fec33f868f047a 0xcb4070828f0caa 0x14ac404866f0d1e 0x1de2008c1670022)) (q (w 0xa2c36280f70706 0x19bc11e872b01c2 0xcc18481670022 0xce2e087468023) (w 0x8f43d9822700ea 0x1d1a0b3c0110842 0x16da100c23d03ee 0x88c00b82f5061e))) (q (q (w 0x5e11e81b10402 0x8f400b87490ca9 0x12943c28654802f 0x1a940088167002e) (w 0x44354852b0022 0x1adc06888188023 0x4200bc2370512 0xa440140118f8a)) (q (w 0xa4210416787de 0x4411bc3ef0403 0x88408588048477 0x9ec12a827901c2) (w 0x16ca085c3f3047a 0x18e0da806300ca 0x974198802f0015 0x524402832f0f06)))) (q (q (q (w 0x3ec03180df034a 0xa7c11e82210446 0x1fa2017c655101a 0x74c3fa82270602) (w 0xfcc085802f0a76 0x8f4281852b0402 0x113400880290476 0x1132017c011047a)) (q (w 0x14ec1134063847a 0x42e11e87b300cb 0x6d600880290c15 0x2bc334832d0fe5) (w 0x3c411181b50fee 0x8f4085875d0076 0xc4a008c02f0022 0xbe15e82ff0122))) (q (q (w 0xd0c07986a70ed5 0x882057c23f01b6 0x6143eb406580ca 0x6d60df829281e3) (w 0x196a0dfc3f50d5d 0xdf40e24201884a 0x8861f28350838b 0xd5a05cc0cd0171)) (q (w 0xf7c225423b853e 0x95621285ea84a7 0x11a2050c37d0141 0xf941fd42c3884a) (w 0xbae1bf846285cf 0x177a197c4270c41 0x5140344225844a 0xa7414982a680d3))))))) (q (q (q (q (q (q (w 0x51605f844108fa 0x8821a8c13502f1 0xf7c41342218702 0xde61bd83da86af) (w 0xb9a1c0c37f075d 0xfb424042e78846 0x89615e8224871f 0x10c0c1854b0179)) (q (w 0xea60278502873b 0x102c143828301c1 0xebe21b80c08507 0x1e9c1edc06701c1) (w 0xfe602f80d287cb 0x6ac0cf816701c1 0xc2427787130102 0xf6a1fcc23d07f2))) (q (q (w 0x195407583fb851e 0x10b4281440b8612 0x146433785330ace 0x111c22f840b02fe) (w 0x6d418485190f9e 0xfe605683f90186 0x14e2205c0f70a05 0xfe414f85f107ca)) (q (w 0xea21fcc423047a 0x109e11e80110e56 0x19bc21a819f0751 0x3840758011036a) (w 0x108c29c842700ce 0x3840f281668753 0xfbc21381070ec6 0x19429c871304fe)))) (q (q (q (w 0x8f421183f90752 0x1cac1ed40ad815a 0x2b429a4167847a 0x5fc0c98392815b) (w 0xf9418441e5882a 0xea611e829f0be2 0xd21f2c0f71011 0x184170801d0006)) (q (w 0x224043843f0922 0x794281831508c2 0x41c07081411026 0x1914157804502fe) (w 0x1a2c1f2829109de 0x4416f830909f6 0x38c0568415047a 0xe29a83a90186))) (q (q (w 0x1cbc15787fb0dfd 0x36c147872b0102 0xf6c085823d01be 0x5c27d401d8216) (w 0xc18480ad003a 0x1ecc0e58778803b 0x59c01ac23d044e 0x6d4184801d0cde)) (q (w 0x10aa001c0030216 0x7616d833906a6 0x18639187590ca9 0x1954075871307f5) (w 0x13bc2a186d8810f 0x21e11e8086815b 0x4bc337803501c1 0x19c11e872b01ee))))) (q (q (q (q (w 0x1a241f68672806b 0x111c09185c70a66 0x30c2c0804f0f4a 0x8f41e387a70516) (w 0x441c2808702fe 0xd428185190a6a 0x109c2bf40eb8006 0x19bc04085330c8a)) (q (w 0x1464075803101c2 0x19c01a85030a6a 0x21c0bf801105be 0x34411d4035846e) (w 0x186c299855f09de 0x13ec00b80310e5e 0x1464042804f06ae 0x1ecc08582270372))) (q (q (w 0x14e429a823d0022 0x1fa200bc0350a06 0x75c0e487f50062 0x8f403b8035043e) (w 0x5c07d800b0ee6 0x6400e4031847a 0x42c21086c30026 0x8f407b874b0d8a)) (q (w 0x161200cc031025e 0x7616f879d014a 0x1464277849f0715 0xf5419d80318a6a) (w 0x10840bf819f0b82 0x21400b812f09be 0x443d9810b044e 0x640048003047a)))) (q (q (q (w 0x1ff42a883c8802f 0xcec17183d50576 0x11c23082eb0922 0x13bc32287d9015a) (w 0x38c11e82df0a86 0x14e429a8011070a 0xd400b80f70a06 0x10dc3e740198006)) (q (w 0x19e1c280c3009e 0xe140278099075d 0x19c3468743010a 0x8f407982b709f6) (w 0x3dc28185190032 0x1624008801701c6 0x1464071801100ce 0x3cc00c82b709f6))) (q (q (w 0x5c07b8503047a 0xe8429b4067806a 0x6e4111830d0c36 0x11cc2d884d30e7a) (w 0x30c02787cf0886 0x44033817f056a 0xadc27d85190a72 0x140c11e80f30032)) (q (w 0xc01a801701ee 0xc7c1cf812080cf 0x6cc28383fd013a 0x12ac26985cf098e) (w 0x1de13883df08e6 0x1dc22e804f02d9 0x19c34c85330246 0x146400c82b709f6)))))) (q (q (q (q (q (w 0x3cc071823d0406 0x14e429a8011070a 0xc00b80f70a06 0x13c3b04003806a) (w 0xa7c06185390022 0x140c01486690a66 0xc00b803501ee 0x12d432285e08033)) (q (w 0x5ac27d8553056e 0x14cc0bf804f0032 0xc014866900c2 0x140c1c285350a72) (w 0x5c07180f301ee 0x8f400882df006a 0x1f0c0bf86e88007 0x1940718011067e))) (q (q (w 0x88c042829f0186 0x8f4001875d0076 0xa00bc0630a06 0x160400840198ba2) (w 0x167400b85190186 0x13bc023816b08c2 0x5fc0718011070a 0x384407868d0362)) (q (w 0x6400181a7035a 0x52c01984208023 0x1ecc11e822700ea 0x4600180170022) (w 0x4428181a109bd 0xa62001c23d0006 0x7427740118c82 0x148c00184d4802f)))) (q (q (q (w 0x6606283bf0b96 0xd1c070812d0d69 0x761e1841f0656 0xb0400581370d69) (w 0x107c403832b05fe 0x202c1c28503003a 0xc141da401d864a 0xce1e284650053)) (q (w 0x76192801d0a55 0x1dfc1ca87cd0721 0x14fa01ac6b506da 0xc9400c403b8fd6) (w 0xf341d84019853a 0xc2c20f8333060a 0x1acc08886b880c3 0x1e8c2b685b480c7))) (q (q (w 0x22c33a871509f6 0x1d6387850280cf 0x1de143871d0275 0x62040c0a50a2d) (w 0x12ec14680410b96 0x30c38185b48033 0x2760838612810f 0x14ac29980170a31)) (q (w 0x1c004805c802f 0x14cc054841c815b 0x55a075c3090a56 0x156c33e410b87d2) (w 0x4be09c852a8243 0x14d427786450b09 0x14ac29982c70a56 0x3840ca85690273))))) (q (q (q (q (w 0x1b9c10887a10656 0x184070801d064a 0x4ee20f8263012e 0x19a0a0c32b00c1) (w 0x143429985350772 0xc940a5c52b0a72 0x9140d3860482af 0x5040ab8747067e)) (q (w 0x384193813b0a06 0x1841d6828303aa 0x52a09dc41f004a 0x5343e585030af2) (w 0xc9409d81310252 0xa0c0ea80e1064e 0x107c0128061075a 0x52e06486bc8277))) (q (q (w 0x9ec142826703aa 0xa209dc0e10276 0x97a0abc41f07a2 0x59e20f827b0f3e) (w 0xbbc3d880210a69 0x13c221812f0956 0x14cc295850300ce 0xa142e5858680cf)) (q (w 0x1a7c12f853504ce 0x7420f80670252 0x1843758097064e 0x1dc29c83250a56) (w 0x19e299850d004a 0x19c06181670b69 0x19e0a0813b01c2 0x140c29583490a65)))) (q (q (q (w 0x29c2e580c90156 0x107c03380030126 0x1dc3758097064a 0x50401280e10276) (w 0x640ab881080cf 0x18419580e100ce 0x110c25582208033 0x146429985810246)) (q (w 0x24e19380778a56 0x6428180ab8656 0x660338061064a 0x326062856d0f45) (w 0x38200cc0e10032 0x135428c40c98192 0x19c03083250656 0x3262e580c90006))) (q (q (w 0x324146803f0169 0x640ed807900e2 0xc03380e1004a 0x6414784308033) (w 0x187a00cc0e1004a 0x4e203cc43102a6 0x15a4064c519014a 0x32209dc197032a)) (q (w 0x1a12064c0170ce2 0x122c32e8201045a 0x161c257831b090a 0x2a429a834b05e2) (w 0x14cc16382ef072a 0x9320a0c53904de 0x1040bc811908ea 0x9bc0528141025e)))))))) (q (q (q (q (q (q (q (w 0x14642998523058e 0x16e429585390a1a 0x134c200803a8283 0x146413684430b62) (w 0xa4c2e585230fbe 0x1914170403b8b72 0x384195813a82af 0xec1ff808282cf)) (q (w 0x5540bc8041015a 0x3241b0815306ee 0x1e8c07081670656 0x1e8c049403b81ae) (w 0xc9401d85030656 0x640338061003a 0x148c36482548077 0x19c00c85390a32))) (q (q (w 0x24e13784d08107 0x142c04085170a42 0x5340a040c98526 0x74041804102f2) (w 0xcac0338019064e 0xc9401d80e1032a 0x16d4055403b80c2 0x184192803b0a06)) (q (w 0x1e400c85b500ce 0x1e201dc0e1004a 0x16b42814079804a 0x3dc09d88168107) (w 0x29413785030226 0x14e428c852300ee 0x16d403c84950656 0xa4c193801d064a)))) (q (q (q (w 0x38403380190076 0x2e4289401980c2 0x61405c850c803b 0x1ca201dc5230a6a) (w 0x19e186801901e6 0x6403cc30b0879 0x140c149803a8157 0x140c3e080670156)) (q (w 0xeb42d2403b8156 0xd043be873080cf 0x6201dc0190076 0x4fa055c03b0d4a) (w 0x2e60cc80db0e66 0x3ce01d881b0031 0xc9c19280770a05 0xec03080190172))) (q (q (w 0x1e8c3f280c480ef 0x1de00c803b00ee 0xd0c121806707a9 0x126427d827d0ed2) (w 0x14ac29985350a72 0x3cc03b80db064e 0x18400c803b0156 0x15ac2774019864a)) (q (w 0xcac00c403b8f46 0x107c019401980c2 0xa2012c019004a 0xa600c83c3083e) (w 0xce14980930a45 0x22c19d833f0061 0xcfc18440318a1a 0x94c27d80d10062))))) (q (q (q (q (w 0x1274158817f0186 0xf54052808b0066 0x7cc0e885190a1a 0x6e40e781cb03e2) (w 0xf0c01285390052 0x6406e83250a56 0x13d413b851e8033 0x6743cc402584da)) (q (w 0xc6326817c8053 0x1861aa837706bd 0x19e077819d022d 0xd7203bc2d30c05) (w 0x24e1f085b90006 0xa52055c4e706b9 0x16e405583210126 0xf042dc872107c2))) (q (q (w 0x1b3c20283e107ae 0x12541f083d70782 0x2ae0ce87568127 0xf8205cc3c30dbd) (w 0xdc42dc40db8032 0x24c1f084950c3e 0x3ce09b88208127 0xba08bc3cd076d)) (q (w 0x31c287402f8032 0x31e28884f309d2 0x4ee28e837b0a35 0x13d209fc34f0e35) (w 0x11520a0c09b014a 0x10a20a6c041009e 0x110c239878b0c1e 0xe220aac4450866)))) (q (q (q (w 0x33c1ce4167830a 0x13c00e40cf8826 0x7614985310a52 0x3820bcc4670a31) (w 0x11e20a9c1f902a6 0xbb20d9c3ed06d6 0xe3c2bb41b58596 0x8a408a8762839f)) (q (w 0x89415f41d1844e 0x3ee07d80050fe2 0x75610085450bfd 0x182a002c00501e9) (w 0x3d604983e10032 0x6340f3806b003d 0x193c31984a10c5a 0x10ba00fc26f07ce))) (q (q (w 0x1ac0f380d90112 0x11439f850a80d7 0x49c03585f50082 0x142a044c189031a) (w 0x36631480bd020a 0x22412684770b3a 0x1aa044c26f07ce 0x47c238824b046a)) (q (w 0xa9c2eb847d024e 0x1ae13783e70112 0x22623e844101b1 0x9bc044806b0549) (w 0x1744288406b884a 0x11f432e817f0322 0x1ae03580bb0882 0x1ac10384170175)))))) (q (q (q (q (q (w 0x9bc21283e7003e 0x82440f8524803f 0x16d400e80c9009e 0x140c12382030836) (w 0x742418736803b 0x115c349817f0656 0x14dc2e8833f00ee 0xa8c19a401d8796)) (q (w 0x174419f801d00d7 0xc1c1db401d8406 0x29400f40898666 0x14e429984ef0a46) (w 0x1d1c0f880890656 0x1dc07084570786 0x6740cb81a10f46 0xcfc2e8801d0346))) (q (q (w 0xf2c29b82030836 0x7e1378206803b 0xcca03bc08b0bfd 0x1a3c29c4089822e) (w 0xa3407040c98032 0x5cc2a440d98512 0x12341c541178082 0x18e408a80e0823f)) (q (w 0x4fa093c2b50b26 0x4fe299852b1016 0x1d020b9c08b0e19 0x5bc0b44189865a) (w 0x6361b685d10c4e 0x1f3a0c8c3f50cc5 0xa4a0edc73d0b06 0x44434b41e58806)))) (q (q (q (w 0x7e60a7878c83cf 0x382101c641052d 0x20940cb874b0dde 0x81e07b817708b6) (w 0x5dc3a581f904bd 0xcec2ab41f981ee 0x54179833705c2 0x6542d082c509d6)) (q (w 0x4343b1814f0966 0x5fc2ae80410526 0xc4290837d02ee 0x81c29380f703a6) (w 0x194001813507ea 0x4d41fa81f901ee 0x1ce01380728063 0xe342dd83110841))) (q (q (w 0xc1ad84b3036e 0x1bc407b81770b36 0x16f401580510e96 0x7ec06b80b083f3) (w 0xc3a580f709e2 0x45a011c02300a2 0xdf4179838b0676 0x8c07081970a4e)) (q (w 0x171c24783a109ee 0x111c23985b109a6 0x14a405280c10886 0x128c29b81f907da) (w 0x144015852109d6 0x1454149800b00ae 0x1d2c37880850062 0x3dc0bb817f0082))))) (q (q (q (q (w 0xc2cd85bd00e6 0x352011c59b0122 0x1be407b8023026e 0x1a8c08a812a8047) (w 0xae07b84df02ee 0x1f2c07081510b51 0xcac0e5802b0222 0xae01180f70dda)) (q (w 0x4c361871701e5 0x3840e481f10cae 0xc4015802301ee 0x177c02e40138006) (w 0x874003800900fa 0x37c0ca872f03c2 0x8c07b85bd0026 0x4e018802b0e0a))) (q (q (w 0x1f2c0e487ef0cad 0x3dc3828013026e 0x4e01580230062 0x5dc0f8812d0f21) (w 0x3dc011801309be 0x137a009c0030a02 0xcb42bd817107a6 0x8e00185010026)) (q (w 0x4c196830f0ee9 0x195c015c0030a02 0x3dc011842b0012 0x8e00185010026) (w 0x74439a87ff0e15 0x96412882570ec6 0x15ec07b80230252 0xc2808013065a)))) (q (q (q (w 0x1f2c39680d48047 0x1d2c27280f70472 0x1404009832d0046 0x47c0e240238006) (w 0xc436585208063 0xa40ca852709d6 0x1b142cd81f101c2 0x18c020817f0056)) (q (w 0xaec01185bd02ee 0xcb42bd87750676 0x4c28080f70526 0xbc00540238006) (w 0xc280805900ae 0x72c014402b8046 0x1eaa014c74b09be 0x8fc0708021032e))) (q (q (w 0x8c2808029038e 0xf4c2dd40298006 0x3dc396800b002a 0x1bda00ac0030a02) (w 0xcec1c584b50b5e 0x13ac29382f30526 0x17841c185288063 0xaec0e285af096a)) (q (w 0x6dc0a780310b76 0x1724292817f021a 0xbcc28080230026 0xac29080290a4e) (w 0x2b400a800309d6 0x156c34040158056 0x4c2e4860d0926 0xa4293852105e6))))))) (q (q (q (q (q (q (w 0x137c0b886c5010a 0x8c00a86530a2a 0x1404275802b01ee 0x53c1c140318006) (w 0xd8c31f80a080bb 0x1494149805d0a52 0x72c01880e10a4e 0x543a584df030e)) (q (w 0x1484014852705e6 0x8c00985010056 0x1ac200ac00309d6 0x5240db809d0222) (w 0x3dc00a817b0b7a 0x382014c0030a02 0x524014819d038e 0x3dc00a85bd02f6))) (q (q (w 0x5600180230a02 0x6da014c0450a41 0xae00180e1038e 0x4442dd82bd0051) (w 0x3dc020817b0006 0x16f40bd81490056 0x3dc27580150082 0x5601180030a02)) (q (w 0x3840e582390e95 0xc28081950336 0x352014c0150046 0x1cb402a800b03ae) (w 0x3dc01180150052 0x1d2a00ac0030a02 0x6434740238372 0x1dec3ed87128053)))) (q (q (q (w 0x9fc1f780030322 0x70c0de811c8057 0x85c10a80e501ce 0x1c1c07040318826) (w 0x17614986390a8e 0x9fc3b383830cc5 0x174039c30907de 0x46414980030d8e)) (q (w 0xa4c001807280bb 0x6e43af853680e7 0xfcc29b407d8062 0x1b1c08c80728143) (w 0x97c13e80d28183 0xc40dc853707e6 0x14cc08c84130bee 0x10cc02f82930d8e))) (q (q (w 0x30c02180bf088a 0x1c24303403180ba 0x384071833f0e8e 0xabc0bf81ad0b7e) (w 0x8ac36a80d304fa 0x30c08c84150062 0xa4c36380c100ba 0x19e2018c04300be)) (q (w 0x1d04070832d0756 0x1b5400186a50e8e 0x30436381590526 0xaac03e821480bf) (w 0x104c219805f0456 0x46436382930a66 0x7640c4405f80ba 0xc15582410dca))))) (q (q (q (q (w 0x304149811902b2 0x1d64157407d80ba 0x1b5427781b1035e 0x2ec295809700fa) (w 0xa4c02f84450e2a 0x30436380310186 0xc286403180ba 0xc202fc29300bb)) (q (w 0xa4a018c05f0116 0x7c4070407d8eb6 0x1d1c14981a7035a 0xa4c0d681a70e8a) (w 0x4f2072c3090183 0x1d9c33186c10012 0xa4c00183ef0d9e 0x3f43ee40e78706))) (q (q (w 0x132c2218473049e 0x30c0a0808b1002 0x1f6c00382b101a2 0x39c0ee81e30482) (w 0x10442868383065a 0x5641498003082a 0x3040bf81b90062 0xf442b9400781ca)) (q (w 0x7741f7856101c2 0x7c400182430706 0x3060038293055e 0x10c295867709dd) (w 0xc2420985f7009e 0xabc061822b00be 0x1c0dc82930566 0x91c00840078182)))) (q (q (q (w 0xa4c352807c8023 0x1a94070407d800e 0x1f428c8011051a 0x1c0f9829303ca) (w 0x1f61e087888023 0xc2413f828f03ba 0x440f982930006 0x120c1964007800e)) (q (w 0x46001833f0e82 0xa4c00887370ba1 0x1a3c29b401182b2 0x39632887948183) (w 0xa4a073c04309dd 0xfbc072406d80da 0x39c045836681cb 0xf3c03682b10186))) (q (q (w 0xc41498415078e 0x3942a740e782fe 0x3ce1498159000e 0x1fec03682410d15) (w 0xa4c0738321081e 0x13ea073c01102b2 0x1ac1a180e70cea 0xc0ac8383065a)) (q (w 0x93c23b859d0526 0x104428c81c101e6 0x3941c185370062 0x1ae1498159000e) (w 0x15cc19683cf0035 0xc1f787950052 0x1da00dc2930486 0xa4c04580a502aa)))))) (q (q (q (q (q (w 0x30c014853701cb 0x904070801b0a32 0x1ac15982af0486 0x17c00381590526) (w 0x6e2ce87ac800f 0x14dc0e0824908ee 0x104428c84fb00fa 0xa2c14782670062)) (q (w 0xa4c003829104fe 0x1e008830900be 0x2e2008c0cb02e5 0x69c1b740318656) (w 0xa4c0d383a280d7 0x32e31a82928173 0x10540b481190021 0x1772008c05f000e))) (q (q (w 0x13142618595091e 0x10441ac8327074a 0xbbc00384150826 0x39c3a6879681cf) (w 0x441fa85190382 0xe4417a852b008e 0xeec02f81590006 0xf0c29b800706da)) (q (w 0xabc0d884ef02fe 0xa4c07080cb03fe 0x17341574011867e 0xf241e782cd07e2) (w 0x37c0d380b90982 0x42023c2930806 0x1c1b680470bf2 0x32c3a340118526)))) (q (q (q (w 0x1c149806b0022 0xc241b880068023 0x19bc18440478022 0x146202fc011000e) (w 0xac2d882c50c4a 0x2fc08c844306b6 0x1b41d987a306ce 0x102420683c70632)) (q (w 0xc241f68159082a 0x44286808b000e 0xae0bf82930006 0xa2c070830b03cd) (w 0xa4c023802b051e 0xc9400c80110612 0x55428c402b80be 0x9fc0a080c509f2))) (q (q (w 0x143404583090522 0x11e14980030022 0x39428c81310ac1 0xabc15980cb0186) (w 0xc9429b802b008e 0x1434003805f0032 0x4418482930006 0xb442c58138800f)) (q (w 0x34c190840f05aa 0xac40cf87a3082a 0x146405280cb078e 0x1da4070876707de) (w 0x100c00385030326 0x7a428c40118526 0x1c281839901ca 0xae14980030a1a))))) (q (q (q (w 0xbf4219864b0af9 0x146403b866d088a 0x10c42b9831900e6 0xac29b83eb0782) (w 0x104c070850d0116 0x8ac20187690006 0xacc06182af0482 0xa4c00385030022)) (q (w 0x140c3b480e08023 0x602015c293000e 0x441f6802b078e 0xd6c167840c8057) (w 0xfb4015812d06e6 0x4600385030022 0x13ec001801b0a19 0x4413f85190522))) (q (w 0xd7429b401b8526 0x27c00d84770852 0xc286851909f6 0x4413f829104ce) (w 0xcb4194401b8526 0x1c28180e100fa 0xa4c008828b051e 0x118036))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333727990773306359822),(1,1581239),(2,8634008573885799587975),(3,1056815),(7,1072094763705943442779546058766),(8,2072705),(9,129204897710126),(10,12281446446),(11,70729761343762877966319648),(12,1990879),(14,132499137585207),(15,710615365872289090911743508506),(16,16174940333),(17,101167352111155),(18,1135009371148263485),(20,2072819),(22,842269349062525062),(23,133604555808915),(24,16309379253),(25,864759851891744794),(26,1126032413766205620),(27,61057026490673648194666635),(29,157239827095574),(30,71333523232276441975726225),(36,134705141162158),(38,166077403401616468254364508559066987233295),(42,96768768483463),(46,1581110),(48,9224430507025579278504),(49,124256559382697),(50,102816686727334),(51,8892375579808369025160),(52,7383589410299977604659731608461344),(55,8117414168128933568652),(58,842268247806033966),(59,157234122645536),(60,14966710441),(61,13892804755),(64,113262180548635),(65,100617126264878),(67,11812544545),(68,1094498968359452850),(70,1360506088665758139348813127639375150625931270),(71,2474746158743150059198804327268384),(73,1523835),(78,100617193595030),(80,16845856882),(81,4722897968102774333472),(83,102814874558598),(84,138554573144173),(85,132505111224489),(86,113259563843727),(87,12550856873),(96,16980361330),(98,1277985),(99,72544183072845150305247286),(100,1990780),(103,4390617856507155529745),(106,824256600089084042),(108,106115557032093),(109,1826939),(116,1324083581899038743),(117,9298240005716868775978),(120,72544183090809514660061227),(122,123),(125,13893034119),(126,1017927327454445702),(128,472922494920458284),(130,1695759),(132,1053944579802652841),(133,4722897968102774145038),(137,30409640196681291548138848826433994778),(144,238053864464416),(146,1080969473349263407),(147,8892380088356604084384),(151,70729761001454116679139342),(156,72544183180924942010286106),(157,1080992565912526906),(159,70729761082542005487894554),(161,71948177324236741347024346671300739086),(162,2398346971950310670350),(163,9298212968724599898159),(165,105565331357756),(166,96768432398351),(169,130304812982440),(170,710635919714376543991970873366),(171,827006211235515437499797815310),(173,4612217478921505333280),(174,38690127764707349635448846),(175,128656685785135),(176,38689980177243961479634958),(178,122607896027305),(179,911162558709727166455712587823),(188,11806753945428643217456),(198,1126032413765787815),(200,73148682903179255057121450),(217,1139543212648317149),(218,8670969627573507973259),(221,1058448728514699406),(223,1058449279075868826),(227,133606837510325),(231,1139543212648366268),(234,4611978784842518364182),(237,4611951758295341178894),(239,1089987120515678387),(245,7121285482350973878414),(247,35365286590329650881699889),(254,1842040971433844776),(256,11806479192865622130720),(257,9298244486225611669684),(258,6863017558368784269427),(264,1126006022265495725),(279,1058448728514699409),(298,4611978784842518364174),(304,8228090128972100378763),(306,340313441235990169543685770633798828163086),(313,9224218816401206624403),(329,1572993),(333,9298023808193931911324),(336,4612217505313005895728),(348,57729998192679),(352,15168036999),(353,309519768837001462063827255318),(366,132506722107533),(370,12323321318042268942350),(371,37783212016547850265157658),(372,114363102478478),(379,13893189777),(388,16913399937),(395,7708172342585058639872488351555610),(401,8228090126223656927371),(404,15168037033),(407,11806740428032691372064),(414,197919140020263),(418,6899915548465623064591),(424,1058448728581857422),(434,8228090130622240235674),(436,139103993192618),(439,132506923172013),(444,4612217506962676211772),(448,34154552733070276633559054),(457,11142617107332092706830),(459,132505111175313),(473,113259361722383),(492,162181455118376),(494,16913350779),(496,1982587),(515,38690127764690308614586390),(517,12282290222),(526,4722897967006484127786),(537,3449143),(540,3547451),(541,1860057023036440686),(542,13288988841),(544,3383583),(548,1139543212648267957),(551,218256548134952),(552,1945625415956480110),(553,127558516924462),(556,1094477526070542490),(559,3481903),(565,34758831188952601950634006),(566,3383643),(567,3547447),(569,3416379),(577,133606233612469),(579,531460493849018382),(584,3514703),(588,4612194984015730171933),(596,1288072927828631584),(597,3416427),(604,1139548160517701813),(607,91277958146518317667762190),(614,316949526648482629656355668000),(615,100617126535337),(617,3416445),(620,316949526648482629656624103456),(621,1126002723596443802),(622,1873567821918552174),(623,101167352119471),(625,1927611017446998126),(630,105563586273341),(639,1277979),(642,131957100232815),(643,14020088508102268911676),(662,131957100494959),(670,16242262139),(674,2629919),(678,783720353071489158),(679,1523739),(682,122059683840142),(684,4722929492201660964893),(685,3547423),(689,2482463),(690,157234122457102),(694,106114483200145),(695,166578159304718),(696,1058448728716075162),(697,1139548161054187691),(698,2629947),(700,16175169712),(701,127558516924591),(704,1288072928097067040),(709,13960339658),(710,100617126535338),(712,2547999),(715,869290946961080477),(716,1139516820342284448),(718,3514655),(723,1058448728581857446),(725,2596420795723314992150918394544142),(728,3416411),(730,1572897),(732,15704998011),(734,100617059385486),(735,33247231138523453776379918),(737,38690127764707350038102030),(739,3481969),(741,16912711773),(744,1974448),(745,294649376460740778028737757198),(746,101716906614955),(747,37781330205425513064038426),(748,138004884054185),(749,8929061902373466005673),(751,14094557334),(753,13893189774),(754,7084252354570109820987),(755,7084401006900703273116),(756,15570804917),(758,139104463118558),(759,131955220938833),(761,38689869474234035106930714),(765,13356005721448725102666),(766,16174940336),(767,157234122457110),(768,33247194222517308220424206),(769,132506722214096),(776,16175046864),(778,96768164479022),(779,15168102569),(780,1126033512673501365),(781,16309379294),(785,1414197357163462698),(787,16175169744),(790,38690127764707350038134806),(791,1445698915055034400),(792,869291496649851040),(793,316949526648482629656624168992),(794,12953526444),(798,15168102535),(800,16174784685),(803,869289297358094493),(804,75566792792319196128297106),(807,37783285789990254262222880),(812,16175161552),(815,134155989344437),(816,139103791669429),(818,842273746773524627),(820,15772401851),(821,128108339847318),(823,16980467934),(831,15571108047),(833,157240296472590),(835,157240564908046),(836,7464530907220593582497019481407596),(840,132506722107595),(841,1974479),(842,1058467972183089350),(844,131957099831405),(845,16175087814),(846,1135040162575089844),(853,114852675792881974466011165),(854,1126002723327918234),(861,75564800543955937297490063),(863,11142585582134701187086),(865,98416425255046),(866,101167352111254),(869,15168299174),(870,1130512370671730834),(872,11437499272096421175334),(875,15570952358),(877,15167774855),(878,16175087782),(881,927847080649941007),(882,56826413423925238221193362),(883,9224218816400871252141),(884,16175136944),(889,9224214306203972616334),(890,1139543212648366256),(893,15168299193),(896,56826413423925238221193367),(898,8929061901823307538601),(900,138004280074406),(904,130303873360038),(905,1139516821147680944),(906,1288072927291637782),(907,132503433552038),(908,1139540463667871925),(911,131955220668463),(914,1139544861982433437),(917,1139516820946280621),(924,927841582420713487),(925,16980361403),(927,1695886),(931,16376537272),(935,828762948898177171),(936,127555631227030),(938,1058442681200779430),(941,106115557187752),(944,4612167947020373565454),(945,842273747646120104),(946,869297544769167533),(950,75564763632450092364177562),(960,102816686727315),(963,138554707026089),(967,106115288629416),(969,1139513522210095258),(971,1085491767225467048),(973,139101174472872),(974,13825302603),(977,1179681),(980,4722897968102774145046),(982,157234122645533),(986,1085496718383227025),(987,7711585796309172699276),(989,16443154546),(990,103916399558813),(991,13824811023),(994,1826894),(995,1414189110826254383),(996,16980517072),(997,98967926169768),(1001,1139516821281800360),(1006,927843781712404495),(1007,1288131758478589966),(1013,138550948364315),(1014,869298643475431581),(1016,12282159242),(1020,10552465453942837608470),(1024,33247231138525652799668238),(1029,15705161839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x174200dc1270dd1 0x11e281802b8342 0x441848293000e 0x294137824a800f) (w 0x17e0cb87548023 0x14da01bc051006d 0xcac29b405187e2 0x1b61cc832c80d7)) (q (w 0xaa2039c3a70a6d 0xe64180407d800e 0x2fe1f585368173 0xe22065c2ff0a6d) (w 0x1c20040d3800e 0x39e003838681cb 0xfda079c00707f9 0x1c15241158732))) (q (q (w 0x47600385c2822f 0x114208fc0070875 0x1c26e4127800e 0x4f600384e28257) (w 0x15620a0c0070c59 0x186c29b4151800e 0x5c61cc878682d3 0x13620b9c007062d)) (q (w 0x186429b4181800e 0x6260038406830f 0x17ca0cdc0070b55 0x1c355419d800e) (w 0x6b61cc85da834f 0x1ea20d7c00704c9 0x1c08941b1800e 0x6e61cc85ec8227)))) (q (q (q (w 0x14da007c007001d 0xe6438241bd88b2 0x71600384cc8387 0x28a0a1c0070285) (w 0x1c0b040a3800e 0x726241853682c3 0x1a220e5c0070839 0x1c0ae41d1800e)) (q (w 0x71e0e3853682bb 0x19220ebc3990d39 0xe641f041d98732 0x7861cc853c83bb) (w 0x42a0f1c0070c65 0x6429b410b800e 0xbe01785368033 0x14da044c0890a6d))) (q (q (w 0x1c09f40c98192 0x6461cc8190827f 0x77a003c00702cd 0xa429b41678732) (w 0xc601885368053 0x93200dc1a10035 0x27c18e827102e6 0x1fc05a409f87be)) (q (w 0x1b740b785d080ff 0x39626980e482df 0x5ce287837b0a21 0x34e069810101cd) (w 0x1434080c3cb0145 0xfb429681df8a32 0x79e1f780bf03cb 0x79c061879b0561))))) (q (q (q (q (w 0x2fc2da81e483cf 0xc3c11381e707de 0xce4365834307a6 0xfb405f806d066a) (w 0x11fc26980f2817f 0x854074821281e7 0x7961be851c81d3 0x197a0f3c37d0a21)) (q (w 0x14a2024c0e10092 0x4aa0f4c0250bca 0x4ae1bd850709a6 0x14520f9c27d0565) (w 0x140a012c1e9004a 0x14401a41e982fa 0xac40cc87d283f3 0x1fb20ffc72b056a))) (q (q (w 0x165c15a82b10332 0x81c084878e840f 0x146404f84fb0b2e 0xf2c00c84210142) (w 0x10e4236811f09a6 0x14cc25e84b5096e 0xf7429c80030a1a 0x16c4269809e8413)) (q (w 0x14643d6844308e6 0x165c15984fb04f6 0x90412180e10326 0x67204fc0030a1a) (w 0x9e40e485190132 0x13ec07380e10676 0x5fc0cc819304ce 0x27c15a82b1040e)))) (q (q (q (w 0x143429c80a90412 0x14cc29a837b0006 0x7fc2cc86348133 0x54c2bc40998132) (w 0xacc15a801b0212 0x47200dc0990342 0x7ac02080998116 0xc28682af0486)) (q (w 0x27e29a837b0186 0x1b404f83290eb5 0xac1ee801b0a66 0x28400c8420813f) (w 0x38204fc09f0213 0xcec0c981990392 0x14d41bd817f01ce 0x54c036867e82a7))) (q (q (w 0x39c15085ef0676 0x12d404f817f033e 0x14cc29a837b023e 0xac05483dd0a72) (w 0x47e1e58108813f 0x14ac277804502ad 0x67c31a871282a7 0x4f43ce849102a6)) (q (w 0x1cec10881e1064a 0x47c04f83ef0052 0x14d41bd80030a1a 0x6204fc5330056) (w 0x30c001850d0202 0x1464299853506f6 0x146406181b0823f 0x22c299853506f6)))))) (q (q (q (q (q (w 0x178a0a9c0030a1a 0x69c16284d70242 0x48627d85cb02a2 0x18d42c5803f0f6d) (w 0x74408c82c5055a 0xc9c039834d0bf6 0x32c18986c30112 0x15c02c800b01b2)) (q (w 0xaf421e842106f6 0x111c25585c70e7e 0x1a6409080770886 0x54c1e580c90182) (w 0x30c001850d0a66 0x47c28c85b90a6a 0x1ce00d802b013e 0x54409c80d109f5))) (q (q (w 0x32434c879d014a 0x14cc29a837b0186 0x146403981530796 0x6c001850d013e) (w 0x65401e401b8056 0x60418181ee807b 0xdec1bc812b03c6 0x226169858a80e7)) (q (w 0x1b2c36b87f10cd5 0x32600c8168813f 0x1b2065c28104e5 0x502050c0a107ea) (w 0x151403e40d18116 0x32c070411f817a 0x48613186f3005a 0xd601a81b30891)))) (q (q (q (w 0x2ea095c74f0409 0x64205dc2150b22 0x2b209cc2850262 0xb0a056c1bb045e) (w 0x336118808b019a 0x4e20a0c0030a45 0xfb401a413981be 0x4be405812e806b)) (q (w 0x140a05cc0b90bbd 0xc3c3a840cf819e 0x54e07b871682a3 0x43c08880670a05) (w 0x8fc0b24067821a 0x2ee04580ba821b 0x43e2a0837d0a61 0x107c0a4814f04c5))) (q (q (w 0xccc0c6806c8223 0x6420f830b066e 0xe1429a8503067e 0x53e192852b06fa) (w 0x3520abc041023d 0x3dc09481330ec6 0xa1c2f340d58b1a 0x15cc39284090b1a)) (q (w 0x3dc3888003083e 0x81419187f082cb 0x63606f8019044e 0x3820c8c30d044d) (w 0x841868751013a 0xbec04ec5fd067e 0x5941e7818c8333 0x59606f80f70af6))))) (q (q (q (q (w 0x14520c6c30d0d89 0xf2c068419d814a 0x8e40c641a1814a 0x14340e1819501c2) (w 0x36c0a785190342 0x1b40b241958032 0x9540708539025a 0x5ec11582390082)) (q (w 0x3dc0c6858d099e 0x68428680030a46 0x4b600c80db029e 0x47c0b2c22b0319) (w 0x5fc0ca84ef008a 0xc29180a5025a 0x1f1428c81a10a1a 0x4b600c80db029e))) (q (q (w 0x47c071822b0321 0x1434001852302d6 0x117c3df814f0342 0x4b42818581088e) (w 0x1f1428c80a501b6 0x4ba0c8c3250032 0xbbc08680490f6a 0x14d4277809d067e)) (q (w 0x1efc0c881850306 0xc291812d0a06 0x146405281a10a1a 0x53c06d83250032) (w 0xdbc177812e8093 0x140c0c28535013a 0x12408680d501c2 0x27619280030a46)))) (q (q (q (w 0x35429a81850a05 0x12404e80dd0ba2 0x13ba04ec0030a46 0x6140c185350332) (w 0x38206ac0030a46 0x140c26787bd0dce 0x13fc1b2841f01aa 0x276024809d012e)) (q (w 0x35607081290ed9 0x4c4005806d0c79 0x434070876d04c2 0x6420f81af03a6) (w 0xd940018523029e 0x436024809709fe 0x43428184cf01a9 0x107c04b84ff06ca))) (q (q (w 0xe4a06ac09d0092 0x117c03284df01c6 0x2f408f84470456 0x1240a7809d01aa) (w 0x20a04ec0030a46 0x1f1404e8041009e 0x12e42e880ea8107 0x72c1b0813f0632)) (q (w 0x14341e581190a66 0x25c06584fe813b 0x3bc00580e1013a 0x13bc094813300aa) (w 0x1140a6817b06a2 0x482022c41f0082 0x3bc07c87bd0d76 0xb1c1724055883e))))))) (q (q (q (q (q (q (w 0x169c03685330672 0x2f427d809700aa 0x1244281804502c2 0x14341e5813d0b3a) (w 0xf2c09e859d0952 0xc9400c80830a1a 0x1243e2814f01b6 0xf2c0458188808b)) (q (w 0x117c35f806480ab 0x2f408f84470456 0x1542868141021a 0xc9400c85030f7e) (w 0x1243e2814f01b6 0x1f202ac04502fe 0x5fc220847d02ca 0xc2918055008a))) (q (q (w 0xd14343811080fb 0x63403c823901c2 0x11402487c501ee 0x712024c07d00aa) (w 0xec0cf85230462 0xf2c09e859d0116 0x5fc02a80490a1a 0x640a787c5008a)) (q (w 0x136c28c403b81b6 0x5741588097014a 0x3841c287bf0512 0x14ac0cf81ab0a06) (w 0x8ac052846a808b 0x7cc15a82670a32 0xf2c04580450566 0x1e8c001856d0a1a)))) (q (q (q (w 0x30c20f85b5018a 0xec06d83250032 0x30c2b686308033 0x694323403b810e) (w 0x314061803b0356 0x17540be403b8f46 0xec2da404582f6 0x61400781268077)) (q (w 0x65c281404986fe 0x1e6094850280ab 0x14e203ec43d0a05 0x1ca041c54f0bae) (w 0xf64074407384de 0x5b4078816a810f 0x30e0428112813b 0x754008822b0045))) (q (q (w 0x30c2ff844308e6 0x140c011c0a504de 0x15c2aa40a582b6 0xbc00c80050016) (w 0x14c0054005857a 0x62c0c7804c805f 0x1361be808f023a 0x2a029c1e70a15)) (q (w 0x45a061c0f70256 0x62c04640c581e6 0x12e047804b031e 0xd600c81b90069) (w 0x153c011826f019d 0x143429c84ef0a32 0xd604983cb006a 0x5fc0c08267039d))))) (q (q (q (q (w 0x193c28c408d8dea 0x2342e8817f0a72 0xd619f8093006a 0xd601a82fb0cb1) (w 0x1bc0b585630fbd 0x65c28180d70766 0x41c38c80e10c82 0xdd416982d702fe)) (q (w 0x38c19f85d10f92 0x454210408d8dba 0xd4036808d011f 0x19843cb408d8032) (w 0x17f41cb80e10346 0x23c17d833f0042 0x6401a806d011a 0xc403581f8806b))) (q (q (w 0x172c01280e48063 0x7ec0bc80b708fe 0x1eec2f483d50456 0x51c281408d8126) (w 0x80c070806f0156 0x184401080d7011a 0xd842fe817f05ba 0xcfc01480310c4e)) (q (w 0x5a037c0290a72 0xd4018806f05de 0x1f7400e8738802f 0x71405a8097023e) (w 0x7ec30182dd028e 0x17a41ea80c10456 0x38428181c70f76 0x17f41cb817f0346)))) (q (q (q (w 0xc419f80930042 0xbec00c8017006a 0x643374017802e 0x862a780d0803b) (w 0x108201ac50d0796 0x1a2037c0f7017e 0x12a034c44f0962 0xf2c026810b001a)) (q (w 0x64037400d8a1a 0x8cc03480d28097 0x171c23e811b046a 0x111c2208801023e) (w 0x153c29a8565030a 0x12c28187bf0a32 0xd60498035002e 0x1464295800d0a69))) (q (q (w 0xcbc3178502801b 0x14e429a826f0046 0x8e04985190a56 0x5c0498035001a) (w 0xd600c8420801b 0x5c00680290045 0x17fc00f81b08047 0x8042ba8010803f)) (q (w 0x14cc039820b041e 0x14d4286801f0192 0x8c28c854f0a72 0x24c00b800d0052) (w 0x5e0bf85d08023 0x188a00fc23f0359 0x110c3008473041a 0x8e38a804f0246)))))) (q (q (q (q (q (w 0x8c025c01b0a05 0x14ac06480930a66 0x143428c80a30116 0x143428c81010006) (w 0x24c01040238006 0x13600181de8043 0x12fa034c0930131 0x6c28187c7041a)) (q (w 0x111c239845f0a66 0x10403485650886 0x32402e82bd0aaa 0x146400c8023009a) (w 0x14ac1be85348037 0x1360f285168047 0x10cc12781630431 0x1fe4221844508e6))) (q (q (w 0x20428b841b0832 0xdfc29a4069870a 0x2fa039c50300df 0x1114219821901c6) (w 0x4540e0808b00ee 0x108420d813b02e6 0x1de00c80030036 0x64c06c807f01c1)) (q (w 0x76c045815509f6 0x1ec2a785390aca 0xb4c02080590016 0x1cfc0da869505ae) (w 0x5c402e81c1057a 0x6c03980770cde 0x6c01185190032 0x1a202cc6930047)))) (q (q (q (w 0x145c28581c10116 0x1640238003070a 0x14d2011c01b0046 0x6c0b4853306f6) (w 0x1a4c023c0190046 0x176018815e80b3 0x11c02c802b0a06 0x6e01d801b0046)) (q (w 0x1552011c06d0d95 0x6439d402b8032 0x16600c8694808f 0x140a00cc0190cd1) (w 0x4dc281406981da 0x1de09a850280e7 0x16a03fc0f90a05 0x5642a6405b82b2))) (q (q (w 0x22e0bb85028103 0x140a046c1750a05 0x564282405780ae 0x28e0ac80fc811f) (w 0x140a055c7650a05 0xca428140b78b7a 0x3061608502817f 0x140a065c1bf0a05)) (q (w 0x18c28140cf8ae2 0xde01b850280c7 0x140a02fc05f0a05 0x5bc281402d805a) (w 0xf601e850281a3 0x140a056c0ad0a05 0x11428140d582a6 0x7e00f8502808b))))) (q (q (q (q (w 0x140a061c0c30a05 0x8c405d4005800a 0x9a407f80868177 0x78c0e286d104d6) (w 0xf8c0e0812708de 0x3660c280e6810f 0x2ea06dc01b0a45 0x14640e083cb0fd6)) (q (w 0x36c066801d01b6 0x14aa05dc03b0a32 0x2ec06440cd870a 0x39600d80108177) (w 0xf2c39f8041090d 0x39e09d81c10a5a 0x36c1e58231010d 0xdec29240878a32))) (q (q (w 0x2ec04380e70a4e 0x82043c03b0036 0x2ec1e58087011e 0xd8c13a80d28043) (w 0xa401d8020810f 0x6c2a780328043 0x8601085390a32 0x8400d86930021)) (q (w 0x82019c03b01b6 0xcc05d880b0d26 0x30a019c50d0043 0x185403987cb0472) (w 0x1ce205801f016e 0x1cc02b840b013d 0x102c011803301f6 0x32400240238066)))) (q (q (q (w 0x202002c0330046 0x1cfc164836905ee 0x8e01980fb000a 0x51413380b30049) (w 0x2401380b9010a 0x22416b805b01ae 0x104164805905ee 0x6c0c2873f057a)) (q (w 0x8c01980fb000a 0x182011c53501b6 0x1ac30b81870592 0xec019802300a2) (w 0x2f42b184be8047 0x1b2c020819d01c6 0x1454002806d0e7e 0x2012c01b0a4a))) (q (q (w 0x14542928025020a 0x8c04780210036 0x7b40434025800a 0x16742a780bc804f) (w 0x38c020809d08c2 0x23c03686cb0e7e 0xa40118025000a 0x14cc09180828053)) (q (w 0x14640148005030a 0xec29a8023004a 0x1a4417440058d26 0x142402980108047) (w 0x9600280210036 0x1407240138026 0x132019c0130053 0xcc20d810f014a)))))))) (q (q (q (q (q (q (w 0x7401280930026 0x4406d4013800a 0x4c38f80118036 0x14b40084013800a) (w 0x1492008c0050026 0x6c28a86e30002 0x42000c0050042 0x17c07040118076)) (q (w 0x354205801f00da 0xcfc010850d08a6 0x6c00640138022 0x1400980cd000a) (w 0x354070400d81b6 0x8402a80670a1a 0x4e00885d10022 0xa400880310001))) (q (q (w 0x14006801300ba 0x11c000c03b0022 0x360e68000800b 0x2008c2790001) (w 0xfd400040138502 0x7603b80008037 0x200fc25b0001 0x1e4000402184ba)) (q (w 0xa61428000804b 0x2018c6cd0001 0x199400040338e02 0x1363848000808f) (w 0x2028c0ab0001 0x1e4c00040538eda 0x16603a800080af 0x200cc0190001)))) (q (q (q (w 0x29c000405b8f02 0x17e0de800080bb 0x2030c0cb0001 0x17640004067819e) (w 0x1ce3de800080d7 0x203ac1090001 0x1940004077815e 0x1e60ec800080cb)) (q (w 0x2040c6ad0001 0xf4000402d805a 0x20e0508000807b 0x2043c1390001) (w 0x1b940004089815a 0x8fc03480648003 0x46400e80ea80d3 0x38411c8064811f))) (q (q (w 0x24e0348025011a 0xaf4365808d0055 0x23a015c01d00da 0x15c015850d0796) (w 0x2fc070802d001a 0x96012801d00da 0x26c015c39b05cd 0x13cc2858499063a)) (q (w 0x302016c50f0a26 0x76012801d00da 0x7600e801f0069 0x177a00fc0950171) (w 0xa4010803302ce 0x7415e807d01c2 0x59c36185de804b 0x2600f800900ce))))) (q (q (q (q (w 0x14429c84ed0295 0x38403680050df6 0x94004806d00c6 0x440a54009803a) (w 0x3401082670026 0x2600e801f0012 0x21c03c808901c1 0x1cc00040118036)) (q (w 0xf402580d68003 0xfc05880b505b2 0xa401080710052 0x1b4031800101c2) (w 0x6004801d0022 0x142e584ff027d 0x2400c80010023 0x10402c402583ba))) (q (q (w 0x13cc28580c70ec2 0xf2c070850f0a26 0x640368063004a 0x2400e80050002) (w 0xdc02581b68003 0x2d419882cf0116 0x6c04a80390062 0x7dc0f883d50016)) (q (w 0x4c010800d03ea 0x404080df01ba 0x774008400b803a 0x1442006c0810036) (w 0x2c00683cb005a 0x2400080810036 0x7a000c01d000a 0x4fa004c00100f6)))) (q (q (q (w 0x77404b800b8b96 0xc740158498801b 0x143c28984f30a16 0x6400683cb0a22) (w 0x404b800900ba 0x20c01a4001800a 0x2603f81e90db6 0x74004803b0001)) (q (w 0x1542e8400180ea 0x2601a806b01c2 0x360fb81f10e8d 0x25c02e86930015) (w 0x14341e5800d0042 0x34403f80090bd2 0xd403681e1009a 0x403a833f0032))) (q (q (w 0x14c14d4001800a 0xc00d806700c2 0x1b41e984528013 0x14034808b0012) (w 0x8e4022809300be 0x26000840b00ca 0x5400185b502ad 0x24c045817f0456)) (q (w 0x8e40228009012e 0x6000840b00ca 0x28a004c2f909dd 0x2e000873f0db6) (w 0xf2c000815f0131 0x43df801903c2 0x64036800a801b 0x174a005c50d001a)))))) (q (q (q (q (w 0x11c02d80e30456 0x9c1c0400d8122 0x312008c1850336 0xef4253822b03fa) (w 0xae419e810300ca 0x364178801101c6 0x14e400784bd000e 0x5040c280a90a66)) (q (w 0x14ac02781e10e3e 0x1400c80010016 0x1a0c0a140078a6a 0x25c2b7400f8ab6) (w 0x5241d9802102d6 0x86c2e8817f0352 0x54407081d70c82 0x1b7403b869b01c6))) (q (q (w 0x57c0368005067e 0x4003800b0032 0x1e0a0800a800b 0x407a80490a69) (w 0x5c0074011820a 0x10c0048022801f 0x4419f800f0082 0x1407a81270002)) (q (w 0x16fa003c0070016 0x3407180b9010a 0xba004c0010d96 0x241e9812500b6) (w 0xc000873f0cfe 0x414036814101f6 0x2c0028019000e 0x2001c0050d26)))) (q (w 0x14349800300de 0x750076 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h45 h48 h79 h95 h97 h107 h108 h109 h115 h119 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1337,Z3201,(R u1 Z9 1)⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),Z1532,Z3617,(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u18 Z972 18),(R (R (R Z2115 u97 97) u106 106) u109 109),Z4019,(R u18 Z972 18)⟩,⟨Z1184,(R u63 Z2820 63),Z1184,Z1184⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u1 Z211 1)⟩,⟨(R u15 Z630 15),Z1620,Z3763,(R u15 Z630 15)⟩,⟨Z1037,(R u102 Z2375 102),Z4067,Z1037⟩,⟨Z1217,Z2922,Z1217,Z1217⟩⟩,⟨⟨Z300,(R u124 Z1433 124),Z3460,Z300⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u115 (R u107 Z1792 107) 115),Z3837,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1076,(R u115 Z2680 115),Z4164,Z1076⟩,⟨Z1248,(R u124 Z2992 124),Z1248,Z1248⟩⟩,⟨⟨Z377,(R Z1496 u95 95),Z3542,Z377⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u47 47),Z3884,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1139,Z2753,Z1139,Z1139⟩,⟨(R Z1286 u81 81),(R u63 (R u45 Z3136 45) 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1350,(R Z3225 u128 128),(R u65 Z28 65)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1538,Z3633,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u82 Z998 82),(R u108 (R u107 Z2200 107) 108),Z4035,(R u82 Z998 82)⟩,⟨Z1196,Z2883,Z1196,Z1196⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),Z3317,(R u65 Z232 65)⟩,⟨Z652,(R Z1631 u31 31),Z3801,Z652⟩,⟨Z1051,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z4078,Z1051⟩,⟨Z1224,Z2945,Z1224,Z1224⟩⟩,⟨⟨(R u15 Z314 15),(R Z1469 u31 31),Z3465,(R u15 Z314 15)⟩,⟨(R u15 Z780 15),(R u102 Z1881 102),Z3854,(R u15 Z780 15)⟩,⟨(R u82 Z1103 82),Z2710,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1264,(R (R Z3016 u106 106) u114 114),Z1264,Z1264⟩⟩,⟨⟨(R u1 Z417 1),Z1501,Z3572,(R u1 Z417 1)⟩,⟨(R (R Z940 u17 17) u51 51),(R Z2008 u119 119),Z3901,(R (R Z940 u17 17) u51 51)⟩,⟨(R Z1153 u31 31),(R (R Z2778 u38 38) u50 50),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u18 Z1293 18),(R u63 (R u45 Z3140 45) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1361,(R u63 Z3232 63),(R u65 Z125 65)⟩,⟨(R u107 Z554 107),Z1542,Z3686,(R u107 Z554 107)⟩,⟨(R u82 Z1009 82),(R u107 Z2214 107),Z4046,(R u82 Z1009 82)⟩,⟨Z1202,(R (R Z2906 u119 119) u128 128),Z1202,Z1202⟩⟩,⟨⟨(R u65 Z239 65),(R u12 Z1400 12),Z3328,(R u65 Z239 65)⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z3813,Z718⟩,⟨Z1058,(R u115 Z2630 115),Z4113,Z1058⟩,⟨Z1228,(R Z2959 u123 123),Z1228,Z1228⟩⟩,⟨⟨Z329,Z1478,Z3491,Z329⟩,⟨Z817,(R u102 (R u98 Z1937 98) 102),Z3873,Z817⟩,⟨(R u82 Z1115 82),Z2726,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1271,(R u124 (R u108 Z3113 108) 124),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z440 65),Z1510,Z3589,(R u65 Z440 65)⟩,⟨Z951,Z2017,Z3914,Z951⟩,⟨Z1158,(R u102 Z2787 102),Z1158,Z1158⟩,⟨(R u82 Z1316 82),(R u127 Z3161 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1367 u31 31),(R u63 Z3238 63),(R u65 Z129 65)⟩,⟨(R u15 Z621 15),Z1551,Z3738,(R u15 Z621 15)⟩,⟨Z1023,Z2329,(R (R Z4056 u48 48) u112 112),Z1023⟩,⟨Z1213,Z2912,Z1213,Z1213⟩⟩,⟨⟨(R u102 Z282 102),(R u124 Z1424 124),Z3339,(R u102 Z282 102)⟩,⟨(R u15 Z735 15),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),Z3829,(R u15 Z735 15)⟩,⟨Z1069,(R (R (R u115 Z2646 115) u119 119) u123 123),(R (R Z4140 u48 48) u112 112),Z1069⟩,⟨Z1235,(R Z2964 u123 123),Z1235,Z1235⟩⟩,⟨⟨Z345,Z1491,Z3500,Z345⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u102 (R u98 Z1948 98) 102),Z3880,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R Z2749 u119 119),Z1129,Z1129⟩,⟨Z1280,(R u63 Z3125 63),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z449 65),Z1527,Z3596,(R u65 Z449 65)⟩,⟨(R u115 Z962 115),Z2047,Z3949,(R u115 Z962 115)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u102 Z2795 102),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u82 Z1325 82),Z3197,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1341,Z3221,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1533,Z3618,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u18 Z974 18),(R u34 Z2134 34),(R (R Z4025 u48 48) u112 112),(R u18 Z974 18)⟩,⟨Z1190,(R u63 Z2821 63),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R u63 Z3266 63),(R u65 Z221 65)⟩,⟨(R u15 Z632 15),(R Z1628 u31 31),Z3774,(R u15 Z632 15)⟩,⟨Z1038,(R (R (R Z2378 u106 106) u109 109) u112 112),(R (R Z4070 u48 48) u112 112),Z1038⟩,⟨Z1218,Z2928,Z1218,Z1218⟩⟩,⟨⟨(R u15 Z308 15),(R u124 Z1438 124),Z3462,(R u15 Z308 15)⟩,⟨Z777,(R u34 Z1811 34),Z3839,Z777⟩,⟨(R u18 Z1081 18),(R u124 (R u115 Z2682 115) 124),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1251,(R u124 Z2995 124),Z1251,Z1251⟩⟩,⟨⟨Z387,(R Z1497 u95 95),Z3543,Z387⟩,⟨Z917,(R Z1983 u47 47),Z3885,Z917⟩,⟨Z1142,Z2755,Z1142,Z1142⟩,⟨(R Z1287 u81 81),(R u63 Z3137 63),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1351,(R Z3226 u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1539,Z3641,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u82 Z1000 82),(R u108 (R u107 Z2201 107) 108),Z4038,(R u82 Z1000 82)⟩,⟨Z1197,Z2884,Z1197,Z1197⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z3318,(R u65 Z233 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z1644,Z3803,(R (R Z666 u79 79) u109 109)⟩,⟨Z1052,(R u115 Z2525 115),(R (R Z4105 u48 48) u112 112),Z1052⟩,⟨Z1225,Z2946,Z1225,Z1225⟩⟩,⟨⟨(R u15 Z315 15),(R Z1470 u31 31),Z3467,(R u15 Z315 15)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1894,Z3861,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u82 Z1107 82),Z2721,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1265,(R u63 Z3031 63),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z420 1),Z1502,Z3574,(R u1 Z420 1)⟩,⟨(R (R Z941 u17 17) u51 51),(R Z2009 u119 119),Z3903,(R (R Z941 u17 17) u51 51)⟩,⟨(R Z1154 u31 31),Z2781,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u18 Z1297 18),(R u127 Z3151 127),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1363 u31 31),(R u63 Z3233 63),(R u65 Z126 65)⟩,⟨(R u107 Z558 107),Z1546,Z3688,(R u107 Z558 107)⟩,⟨(R u82 Z1010 82),(R (R u107 Z2222 107) u123 123),Z4049,(R u82 Z1010 82)⟩,⟨Z1210,(R (R Z2907 u119 119) u128 128),Z1210,Z1210⟩⟩,⟨⟨Z244,(R u12 Z1406 12),Z3333,Z244⟩,⟨Z721,(R (R Z1656 u95 95) u128 128),Z3817,Z721⟩,⟨Z1063,(R (R (R u115 Z2641 115) u119 119) u123 123),(R (R Z4136 u48 48) u112 112),Z1063⟩,⟨Z1230,(R Z2960 u123 123),Z1230,Z1230⟩⟩,⟨⟨Z330,Z1479,Z3495,Z330⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u102 (R u98 Z1942 98) 102),Z3874,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R u82 Z1120 82),Z2744,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1273,(R u124 (R u108 Z3117 108) 124),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z443 65),Z1513,Z3591,(R u65 Z443 65)⟩,⟨(R u115 Z952 115),Z2021,Z3944,(R u115 Z952 115)⟩,⟨Z1161,Z2788,Z1161,Z1161⟩,⟨(R u82 Z1319 82),(R u127 Z3163 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1369,(R u63 Z3241 63),(R u65 Z130 65)⟩,⟨(R u45 (R u15 Z622 15) 45),Z1552,Z3739,(R u45 (R u15 Z622 15) 45)⟩,⟨Z1025,(R u45 Z2335 45),Z4060,Z1025⟩,⟨Z1214,Z2914,Z1214,Z1214⟩⟩,⟨⟨(R u102 Z283 102),Z1425,Z3341,(R u102 Z283 102)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1746,Z3830,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),Z2647,Z4158,(R Z1070 u81 81)⟩,⟨Z1236,Z2965,Z1236,Z1236⟩⟩,⟨⟨(R Z347 u79 79),Z1493,Z3536,(R Z347 u79 79)⟩,⟨(R u82 Z906 82),(R u102 (R u98 Z1949 98) 102),Z3881,(R u82 Z906 82)⟩,⟨Z1132,(R Z2750 u119 119),Z1132,Z1132⟩,⟨(R Z1282 u81 81),(R u63 Z3126 63),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z450 65),Z1528,Z3613,(R u65 Z450 65)⟩,⟨(R u115 Z963 115),(R u102 Z2053 102),(R (R Z3952 u48 48) u112 112),(R u115 Z963 115)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2808 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u82 Z1328 82),Z3198,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1343,Z3223,(R u65 Z24 65)⟩,⟨Z512,Z1534,Z3619,Z512⟩,⟨(R u18 Z985 18),(R u108 (R u107 Z2197 107) 108),Z4029,(R u18 Z985 18)⟩,⟨Z1191,(R u63 Z2826 63),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z226 65),(R Z1391 u123 123),(R u63 Z3268 63),(R u65 Z226 65)⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1629 u31 31),Z3794,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1039,(R u127 (R u107 Z2425 107) 127),Z4074,Z1039⟩,⟨Z1222,Z2934,Z1222,Z1222⟩⟩,⟨⟨(R u15 Z309 15),(R Z1441 u76 76),Z3463,(R u15 Z309 15)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1852,Z3841,(R u15 (R u12 Z778 12) 15)⟩,⟨(R u18 Z1083 18),(R u124 Z2691 124),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1259 u17 17),Z2998,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z399,(R Z1499 u95 95),Z3553,Z399⟩,⟨Z922,(R Z1984 u47 47),Z3886,Z922⟩,⟨Z1145,Z2768,Z1145,Z1145⟩,⟨Z1288,(R u63 (R u45 Z3138 45) 63),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1356,(R Z3227 u128 128),(R u1 Z99 1)⟩,⟨(R u15 Z524 15),Z1540,Z3680,(R u15 Z524 15)⟩,⟨(R u82 Z1007 82),(R u108 (R u107 Z2203 107) 108),(R (R Z4041 u48 48) u112 112),(R u82 Z1007 82)⟩,⟨Z1199,Z2898,Z1199,Z1199⟩⟩,⟨⟨(R u65 Z237 65),Z1395,Z3321,(R u65 Z237 65)⟩,⟨Z671,Z1649,Z3806,Z671⟩,⟨Z1053,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4109,Z1053⟩,⟨Z1226,Z2947,Z1226,Z1226⟩⟩,⟨⟨(R u15 Z318 15),(R Z1471 u31 31),Z3488,(R u15 Z318 15)⟩,⟨(R u15 (R u12 Z783 12) 15),(R u102 (R u98 Z1932 98) 102),Z3866,(R u15 (R u12 Z783 12) 15)⟩,⟨(R u82 Z1109 82),Z2722,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1267,(R u124 (R u108 Z3111 108) 124),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z434 65),Z1503,Z3575,(R u65 Z434 65)⟩,⟨Z948,(R Z2010 u119 119),Z3906,Z948⟩,⟨(R Z1155 u31 31),(R u102 Z2782 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u18 Z1299 18),(R u127 Z3152 127),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1364 u31 31),(R u63 Z3234 63),(R u65 Z127 65)⟩,⟨(R (R Z559 u76 76) u79 79),Z1547,Z3733,(R (R Z559 u76 76) u79 79)⟩,⟨(R u82 Z1011 82),(R (R u45 Z2299 45) u47 47),Z4050,(R u82 Z1011 82)⟩,⟨Z1211,(R (R Z2909 u119 119) u128 128),Z1211,Z1211⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R u12 Z1411 12),Z3335,(R (R Z272 u2 2) u38 38)⟩,⟨Z722,(R (R Z1657 u95 95) u128 128),Z3826,Z722⟩,⟨Z1064,(R (R (R u115 Z2642 115) u119 119) u123 123),(R (R Z4137 u48 48) u112 112),Z1064⟩,⟨Z1231,(R Z2961 u123 123),Z1231,Z1231⟩⟩,⟨⟨Z332,Z1480,Z3496,Z332⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u102 (R u98 Z1943 98) 102),Z3875,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R u82 Z1121 82),(R Z2747 u119 119),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1274,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z446 65),Z1515,Z3594,(R u65 Z446 65)⟩,⟨Z960,(R u102 Z2040 102),Z3945,Z960⟩,⟨Z1167,(R u102 Z2793 102),Z1167,Z1167⟩,⟨(R u82 Z1322 82),(R u127 Z3165 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1370,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u1 Z201 1)⟩,⟨Z624,Z1606,Z3741,Z624⟩,⟨Z1027,(R u45 Z2339 45),Z4061,Z1027⟩,⟨Z1215,Z2915,Z1215,Z1215⟩⟩,⟨⟨Z287,(R u124 Z1427 124),Z3375,Z287⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u115 (R u107 Z1789 107) 115),Z3832,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R Z1072 u81 81),(R (R (R Z2671 u50 50) u51 51) u60 60),Z4159,(R Z1072 u81 81)⟩,⟨Z1239,Z2971,Z1239,Z1239⟩⟩,⟨⟨(R Z348 u79 79),(R Z1494 u95 95),Z3538,(R Z348 u79 79)⟩,⟨(R u82 Z907 82),(R u102 (R u98 Z1950 98) 102),Z3882,(R u82 Z907 82)⟩,⟨Z1133,Z2751,Z1133,Z1133⟩,⟨(R Z1283 u81 81),(R u63 (R u45 Z3127 45) 63),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z452 65),Z1529,Z3614,(R u65 Z452 65)⟩,⟨(R Z964 u81 81),Z2064,Z3957,(R Z964 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2814 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u82 Z1329 82),Z3199,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1345,(R Z3224 u128 128),(R u65 Z25 65)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1535,Z3620,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u82 Z997 82),(R u108 (R u107 Z2198 107) 108),Z4030,(R u82 Z997 82)⟩,⟨Z1192,Z2881,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R u63 Z3273 63),(R u65 Z231 65)⟩,⟨Z650,(R Z1630 u31 31),Z3800,Z650⟩,⟨Z1043,Z2488,Z4075,Z1043⟩,⟨Z1223,Z2943,Z1223,Z1223⟩⟩,⟨⟨Z310,Z1447,Z3464,Z310⟩,⟨(R u15 Z779 15),(R u45 Z1866 45),Z3849,(R u15 Z779 15)⟩,⟨(R u18 Z1087 18),Z2700,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1262,(R u124 Z3004 124),Z1262,Z1262⟩⟩,⟨⟨Z405,Z1500,Z3561,Z405⟩,⟨Z934,(R Z2005 u119 119),Z3900,Z934⟩,⟨(R Z1151 u31 31),(R (R Z2776 u38 38) u50 50),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u18 Z1290 18),(R u63 Z3139 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1357,(R Z3229 u128 128),(R u1 Z102 1)⟩,⟨(R u15 Z529 15),Z1541,Z3684,(R u15 Z529 15)⟩,⟨(R u82 Z1008 82),(R u108 (R u107 Z2205 107) 108),Z4045,(R u82 Z1008 82)⟩,⟨Z1200,Z2904,Z1200,Z1200⟩⟩,⟨⟨(R u65 Z238 65),Z1399,Z3325,(R u65 Z238 65)⟩,⟨Z701,(R (R Z1654 u95 95) u128 128),Z3809,Z701⟩,⟨Z1057,(R u115 Z2624 115),Z4110,Z1057⟩,⟨Z1227,Z2958,Z1227,Z1227⟩⟩,⟨⟨(R u15 Z320 15),(R Z1473 u31 31),Z3489,(R u15 Z320 15)⟩,⟨(R u15 Z785 15),(R u102 (R u98 Z1936 98) 102),Z3868,(R u15 Z785 15)⟩,⟨(R u82 Z1113 82),Z2724,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1268,(R u124 Z3112 124),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z437 65),Z1504,Z3579,(R u65 Z437 65)⟩,⟨(R u115 Z950 115),Z2011,(R (R Z3909 u48 48) u112 112),(R u115 Z950 115)⟩,⟨Z1156,Z2783,Z1156,Z1156⟩,⟨(R u18 Z1303 18),(R u127 Z3154 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1366 u31 31),(R u63 Z3237 63),(R u65 Z128 65)⟩,⟨Z618,Z1548,Z3735,Z618⟩,⟨Z1021,(R (R u45 Z2300 45) u47 47),Z4053,Z1021⟩,⟨Z1212,(R (R Z2910 u119 119) u128 128),Z1212,Z1212⟩⟩,⟨⟨Z275,Z1421,Z3337,Z275⟩,⟨Z723,(R Z1658 u128 128),Z3827,Z723⟩,⟨Z1065,(R (R (R u115 Z2645 115) u119 119) u123 123),(R (R Z4138 u48 48) u112 112),Z1065⟩,⟨Z1234,(R Z2962 u123 123),Z1234,Z1234⟩⟩,⟨⟨Z342,Z1490,Z3498,Z342⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u102 (R u98 Z1944 98) 102),Z3879,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨Z1126,(R Z2748 u119 119),Z1126,Z1126⟩,⟨Z1277,Z3124,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z447 65),Z1516,Z3595,(R u65 Z447 65)⟩,⟨(R u115 Z961 115),(R u102 Z2041 102),Z3946,(R u115 Z961 115)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2794,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u82 Z1323 82),(R Z3175 u109 109),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1381,(R u127 Z3255 127),(R u1 Z206 1)⟩,⟨(R u45 Z628 45),Z1617,Z3756,(R u45 Z628 45)⟩,⟨Z1032,Z2348,Z4064,Z1032⟩,⟨Z1216,Z2921,Z1216,Z1216⟩⟩,⟨⟨(R u102 Z293 102),(R u124 Z1429 124),Z3397,(R u102 Z293 102)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u107 Z1790 107),Z3835,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R u124 (R u115 Z2678 115) 124),Z4161,(R Z1074 u81 81)⟩,⟨Z1247,(R (R Z2989 u50 50) u60 60),Z1247,Z1247⟩⟩,⟨⟨Z353,(R Z1495 u95 95),Z3540,Z353⟩,⟨(R u82 Z910 82),Z1958,Z3883,(R u82 Z910 82)⟩,⟨Z1135,(R Z2752 u119 119),Z1135,Z1135⟩,⟨(R Z1285 u81 81),(R u63 Z3128 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z491,Z1530,Z3615,Z491⟩,⟨(R u18 Z971 18),(R u107 Z2106 107),Z3960,(R u18 Z971 18)⟩,⟨Z1182,(R u63 Z2815 63),Z1182,Z1182⟩,⟨(R u82 Z1332 82),Z3200,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
