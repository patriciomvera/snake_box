import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277113) (lf 155655) (lf 155655)) (node (lf 87421510402190) (lf 126458199326806) (lf 87421510402190) (lf 87421510402190)) (lf 12550824091) (lf 121510733373595)) (node (node (lf 918828892453707914) (lf 3391851) (lf 918828892453707914) (lf 918828892453707914)) (lf 8486322024707295297670) (lf 1026937276964864194) (lf 127558852821158)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (lf 96768768688294) (lf 7315529805) (lf 132507057660081)) (node (node (lf 972878685320413320) (lf 12214640694) (lf 972878685320413320) (lf 972878685320413320)) (lf 16443154611) (lf 8043744303020015894674) (lf 1139544861982818492))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 12953329823) (lf 15704342629) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 1135028616763703500)) (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (lf 8560118009301034123400) (lf 118211393151111) (lf 136904835915977)) (node (node (lf 14295474325) (lf 128653464518686) (lf 14295474325) (lf 14295474325)) (lf 62126769446953) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 14564368533) (lf 3350935))) (node (node (node (lf 13490004103) (lf 3539279) (lf 13490004103) (lf 13490004103)) (node (lf 434217) (lf 16242262122) (lf 434217) (lf 434217)) (lf 11806492703664571285536) (lf 6241787937)) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8633913991695749628042) (lf 13490512009) (lf 15906726115)) (node (node (lf 12282224791) (lf 13825761358) (lf 12282224791) (lf 12282224791)) (lf 132504104607913) (lf 5436465169) (lf 13872528070710125199448)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 118211661586583) (lf 3490077))) (node (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (lf 30239724199943) (lf 1630403) (lf 860261)) (node (node (lf 97316510998665) (lf 136349106503696) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 99740291179273090748661770) (lf 132507057627309)) (node (node (lf 12416458903) (lf 2064547) (lf 12416458903) (lf 12416458903)) (lf 6863008549520194945170) (lf 1080978823360086160) (lf 2072795)) (node (node (lf 18144022454287) (lf 16643981379) (lf 18144022454287) (lf 18144022454287)) (lf 136902151184553) (lf 136903762043081) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 2214846493) (lf 136353804124246) (lf 2214846493) (lf 2214846493)) (lf 35738222026797) (lf 1810525)) (node (node (lf 25840603766799) (lf 3309933) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 56630687899719) (lf 66528037642343)) (node (node (lf 14161191059) (lf 95668115193886) (lf 14161191059) (lf 14161191059)) (lf 96218677297294) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 32437539397651) (lf 131953610063926) (lf 32437539397651) (lf 32437539397651)) (lf 16443220149) (lf 6241820755) (lf 1056889))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 106113677893777) (lf 1982565) (lf 106113677893777) (lf 106113677893777)) (lf 139100905971869) (lf 778331)) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (lf 58827831877675) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 30238650327059) (lf 16912728094) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526737) (lf 114912858300559) (lf 136905641320629)) (node (node (lf 102814874558603) (lf 16912957498) (lf 102814874558603) (lf 102814874558603)) (lf 828762948696850582) (lf 9003002018649834406036) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 3342675) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1417379) (lf 136355548954736) (lf 1417379) (lf 1417379)) (lf 106115557105825) (lf 12987084340327049003040)) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (lf 3020251149) (lf 15638143177) (lf 15772442795)) (node (node (lf 14429905047) (lf 1876131) (lf 14429905047) (lf 14429905047)) (lf 8855234388183685070992) (lf 5436416017) (lf 136905641238745)) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (lf 12416639157) (lf 118761685827734) (lf 3440927))) (node (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 88859811120682653817520134) (lf 696393) (lf 1908965)) (node (node (lf 6493974569610265067656) (lf 100066027552796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 113813212455051) (lf 9298226494919463764140)) (node (node (lf 14564139159) (lf 119858445107246) (lf 14564139159) (lf 14564139159)) (lf 8929061901273685835922) (lf 50033618214931) (lf 1990843)) (node (node (lf 10551960966121102983182) (lf 117661569302606) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 33539064487979) (lf 16711885001) (lf 3440943)))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 1597579) (lf 1597579)) (node (lf 35736342732817) (lf 126458467762266) (lf 35736342732817) (lf 35736342732817)) (lf 11658617006051033448476) (lf 6241820701)) (node (node (lf 43432789794827) (lf 3457393) (lf 43432789794827) (lf 43432789794827)) (lf 12416524455) (lf 98530627489893313900199942) (lf 66528037642313)) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 15906513101) (lf 16443662547)) (node (node (lf 50029859659795) (lf 105565599039546) (lf 50029859659795) (lf 50029859659795)) (lf 31339772796967) (lf 5973385237) (lf 1056833))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 2064485) (lf 352291) (lf 352291)) (lf 9298010295745849426076) (lf 6376087639)) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (lf 96218878664843) (lf 5973286983) (lf 9150634525732254580904)) (node (node (lf 47830836371463) (lf 12482723875) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849705) (lf 936862535504150670) (lf 136905641074869)) (node (node (lf 120407194820755) (lf 117660629778496) (lf 120407194820755) (lf 120407194820755)) (lf 101167352037526) (lf 47834326425623) (lf 3162383))) (node (node (node (lf 5033287691) (lf 3490135) (lf 5033287691) (lf 5033287691)) (node (lf 1876137) (lf 16913465464) (lf 1876137) (lf 1876137)) (lf 106115490054304) (lf 1859683)) (node (node (lf 82209907429036952849072140) (lf 117657408552976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315267629) (lf 1663051) (lf 62129722712141)) (node (node (lf 100615985488007) (lf 15704809578) (lf 100615985488007) (lf 100615985488007)) (lf 32439284424723) (lf 114912858316945) (lf 136905574121688)) (node (node (lf 121508719730837) (lf 1876163) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184567) (lf 5973401673) (lf 3178789))) (node (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (lf 127005875314855) (lf 1679555) (lf 1612345848116297798)) (node (node (lf 7674638256168252850312) (lf 113260167282716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 25841409253391) (lf 120410416439435) (lf 62129722499121)) (node (node (lf 14564139157) (lf 136351119769646) (lf 14564139157) (lf 14564139157)) (lf 7852171315) (lf 133605092925651) (lf 1135040162709586106)) (node (node (lf 88521357615247) (lf 126457662455886) (lf 88521357615247) (lf 88521357615247)) (lf 11584825526706189451290) (lf 51133398278171) (lf 3178801)))) (node (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 10805829789) (lf 136354072559706) (lf 10805829789) (lf 10805829789)) (lf 106115557187741) (lf 121510733389981)) (node (node (lf 43433863536647) (lf 3178869) (lf 43433863536647) (lf 43433863536647)) (lf 11879653513) (lf 113812943986823) (lf 108807751488355205353373736)) (node (node (lf 1243039680132456466) (lf 119857371365406) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 62125695688721) (lf 1695823) (lf 16309313747)) (node (node (lf 50031738707987) (lf 119859250413626) (lf 50031738707987) (lf 50031738707987)) (lf 1396146674501828646) (lf 16443416787) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400995) (lf 16242229350) (lf 1400995) (lf 1400995)) (lf 35738221944865) (lf 6376054815)) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (lf 129205167055019) (lf 5973286921) (lf 59930564976683)) (node (node (lf 10671546515) (lf 1597475) (lf 10671546515) (lf 10671546515)) (lf 106114751766673) (lf 1712209) (lf 9298262528114529304756)) (node (node (lf 8043618172539944263826) (lf 126456722931776) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953558569) (lf 12617996332616565440534) (lf 3277077))) (node (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (lf 1026919682631073954) (lf 581699) (lf 8634112179769926238370)) (node (node (lf 88520417992841) (lf 126453501706256) (lf 88520417992841) (lf 88520417992841)) (lf 15906218155) (lf 58829979639883) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 1982627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133602945179827) (lf 132505178579089) (lf 136904768684216)) (node (node (lf 8117414157133615939724) (lf 16107044931) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953526453) (lf 8120901705) (lf 3309861))) (node (node (node (lf 112710479126669) (lf 3211625) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298439) (lf 1876169) (lf 128108608643239)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 5436448843) (lf 13577380161132188794928)) (node (node (lf 972865490509791368) (lf 13087719478) (lf 972865490509791368) (lf 972865490509791368)) (lf 7852236853) (lf 133605361377491) (lf 16980484317)) (node (node (lf 720663361889681550) (lf 136353267253326) (lf 720663361889681550) (lf 720663361889681550)) (lf 1414162721943142426) (lf 12765570287955624935450) (lf 3309875))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309881) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1318945) (lf 128657222615126) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 14698569931)) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (lf 3288670247) (lf 1630279) (lf 127558852591782)) (node (node (lf 10134659219) (lf 16912711708) (lf 10134659219) (lf 10134659219)) (lf 792729753094504590) (lf 5436448781) (lf 132506789224625)) (node (node (lf 1269787) (lf 15369420854) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 8929206032956583854226) (lf 1056863))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 106113677910161) (lf 15705350250) (lf 106113677910161) (lf 106113677910161)) (lf 106115557073053) (lf 995415378645057692)) (node (node (lf 96216999387275) (lf 3375481) (lf 96216999387275) (lf 96216999387275)) (lf 1400875) (lf 127007486173319) (lf 136904835915945)) (node (node (lf 14295670933) (lf 131951999451166) (lf 14295670933) (lf 14295670933)) (lf 62126769446929) (lf 12322848423588720623630) (lf 1675403389523623988)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957911) (lf 16443482325) (lf 3416479))) (node (node (node (lf 11342585993) (lf 3178833) (lf 11342585993) (lf 11342585993)) (node (lf 827433) (lf 136355146301546) (lf 827433) (lf 827433)) (lf 11806492703664302850080) (lf 5973352481)) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 14564335817) (lf 15906726059)) (node (node (lf 14429708439) (lf 14362632278) (lf 14429708439) (lf 14429708439)) (lf 132503030800529) (lf 62127843434513) (lf 13872528070710125199416)) (node (node (lf 85837127663781805736280084) (lf 16913006656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11511308765289750364200) (lf 118761685926086) (lf 3522845))) (node (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (lf 56628540203047) (lf 1663171) (lf 893029)) (node (node (lf 114910844559501) (lf 16912613392) (lf 114910844559501) (lf 114910844559501)) (lf 15906349229) (lf 99740291233316286277107722) (lf 9298240007368016167116)) (node (node (lf 14563942551) (lf 105564793733166) (lf 14563942551) (lf 14563942551)) (lf 8929061901273753084066) (lf 1080978823225868432) (lf 2072763)) (node (node (lf 18144022421519) (lf 16644595832) (lf 18144022421519) (lf 18144022421519)) (lf 16711688377) (lf 14564384969) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 35736342749201) (lf 16913186902) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026781) (lf 6241869909)) (node (node (lf 43432789811215) (lf 3342701) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 56630687948871) (lf 62129454243881)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 15906480331) (lf 132506990543024)) (node (node (lf 32437539397643) (lf 16241836086) (lf 32437539397643) (lf 32437539397643)) (lf 16443154581) (lf 7852433491) (lf 8658034753))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 12953329809) (lf 1982693) (lf 12953329809) (lf 12953329809)) (lf 139100905906333) (lf 778327)) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (lf 32438747488267) (lf 8486466154191170060422) (lf 132506789159081)) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849709) (lf 114912858267791) (lf 134706483601589)) (node (node (lf 120407060603019) (lf 12885450816) (lf 120407060603019) (lf 120407060603019)) (lf 101167352135846) (lf 1761367) (lf 3547567))) (node (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 1482915) (lf 16913399920) (lf 1482915) (lf 1482915)) (lf 106115288670369) (lf 12987084340327048937504)) (node (node (lf 44532435656719) (lf 105562780467216) (lf 44532435656719) (lf 44532435656719)) (lf 7315234859) (lf 14564270217) (lf 15772246187)) (node (node (lf 100615985488019) (lf 15435874339) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827363070096) (lf 7583965201) (lf 136905641238713)) (node (node (lf 103914386186381) (lf 14630469699) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297269) (lf 118211594469526) (lf 3473695))) (node (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (lf 100617059377319) (lf 696397) (lf 1941733)) (node (node (lf 7674566190327676371080) (lf 102265050841116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189349415) (lf 120410282221707) (lf 1974385)) (node (node (lf 14563942549) (lf 15369355310) (lf 14563942549) (lf 14563942549)) (lf 1482805) (lf 12470386349580669698066) (lf 1925339)) (node (node (lf 10551960966121102950414) (lf 119860592590926) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 33539064487963) (lf 1117012018962530504) (lf 3457327)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 2214830097) (lf 128657491050586) (lf 2214830097) (lf 2214830097)) (lf 11658630518499183001628) (lf 6241755165)) (node (node (lf 43433863536651) (lf 3482023) (lf 43433863536651) (lf 43433863536651)) (lf 11342766217) (lf 98531217785703672605851654) (lf 66528037642281)) (node (node (lf 14161240211) (lf 13087522846) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 15906611405) (lf 16443662515)) (node (node (lf 32437673615371) (lf 13087752250) (lf 32437673615371) (lf 32437673615371)) (lf 31339772796951) (lf 7852499029) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3293515) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 2064613) (lf 417827) (lf 417827)) (lf 1581121) (lf 6376087631)) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (lf 129204361732267) (lf 5973352521) (lf 9150666052578913616040)) (node (node (lf 47832447049751) (lf 12483584058) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783057) (lf 114363102478478) (lf 139104664330421)) (node (node (lf 102815008776331) (lf 119859653066816) (lf 102815008776331) (lf 102815008776331)) (lf 100617260679318) (lf 12617996333166656897094) (lf 3211535))) (node (node (node (lf 2885902347) (lf 3178841) (lf 2885902347) (lf 2885902347)) (lf 1482925) (lf 106115489988768) (lf 13060754226330580041762)) (node (node (lf 82209907429036952849072136) (lf 119856431841296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315365933) (lf 50033081294923) (lf 62129722712109)) (node (node (lf 118208171532423) (lf 16107044899) (lf 118208171532423) (lf 118208171532423)) (lf 11289650596080848748562) (lf 132505178595529) (lf 136905574121656)) (node (node (lf 6936696433977169445004) (lf 15435874371) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12416639145) (lf 8120901719) (lf 3195173))) (node (node (node (lf 112710479093899) (lf 3359079) (lf 112710479093899) (lf 112710479093899)) (lf 100617059360903) (lf 1745091) (lf 1612345848116297766)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417126) (lf 129206509461643) (lf 62129454063665)) (node (node (lf 14564139169) (lf 16912859182) (lf 14564139169) (lf 14564139169)) (lf 4094107701) (lf 118211795902611) (lf 16980549869)) (node (node (lf 88521357582479) (lf 128656685744206) (lf 88521357582479) (lf 88521357582479)) (lf 1414163272303001642) (lf 51133398212635) (lf 3309873)))) (node (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 88521357631633) (lf 16913219674) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472891) (lf 139103053766813)) (node (node (lf 43433863667727) (lf 3277173) (lf 43433863667727) (lf 43433863667727)) (lf 15637815465) (lf 127008023060679) (lf 136905372803303)) (node (node (lf 10537312403) (lf 10604027934) (lf 10537312403) (lf 10537312403)) (lf 35737416605713) (lf 44535523139655) (lf 16309313715)) (node (node (lf 50031738707979) (lf 12483076154) (lf 50031738707979) (lf 50031738707979)) (lf 1396146674501828630) (lf 14295916693) (lf 3260675))) (node (node (node (lf 1188989886728839174) (lf 3440975) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (lf 35737953509409) (lf 6375989279)) (node (node (lf 113811198697607) (lf 3506559) (lf 113811198697607) (lf 113811198697607)) (lf 129204361715851) (lf 14027399367) (lf 1630362445917470762)) (node (node (lf 12282159251) (lf 1335363) (lf 12282159251) (lf 12282159251)) (lf 132504104607917) (lf 5436465229) (lf 9298276040562678857908)) (node (node (lf 8043618172539944263818) (lf 128655746220096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023607) (lf 119311441748167) (lf 3211543))) (node (node (node (lf 13624254603) (lf 3539291) (lf 13624254603) (lf 13624254603)) (lf 1368103) (lf 614467) (lf 8929260084949279064226)) (node (node (lf 97316511015049) (lf 128652524994576) (lf 97316511015049) (lf 97316511015049)) (lf 12685025453) (lf 50033081278475) (lf 132507057873101)) (node (node (lf 10134659209) (lf 16643981347) (lf 10134659209) (lf 10134659209)) (lf 102816619585683) (lf 132505178546321) (lf 1121530463204868280)) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184565) (lf 12691900403601495457864) (lf 3326245))) (node (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (lf 6715398561535624495238) (lf 1745101) (lf 128108608413863)) (node (node (lf 3422740499) (lf 128653330300956) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 6241755211) (lf 13577380161131920359472)) (node (node (lf 972878685320429716) (lf 113261912113206) (lf 972878685320429716) (lf 972878685320429716)) (lf 12416622771) (lf 120410953375891) (lf 16980484285)) (node (node (lf 87971601793174) (lf 16913121358) (lf 87971601793174) (lf 87971601793174)) (lf 12685107379) (lf 12765570287405265141786) (lf 3408183))))) (node (node (node (node (node (lf 1138823) (lf 3326265) (lf 1138823) (lf 1138823)) (node (lf 18144022470673) (lf 131955757547606) (lf 18144022470673) (lf 18144022470673)) (lf 1548349) (lf 120410684874907)) (node (node (lf 17043571204107) (lf 3178861) (lf 17043571204107) (lf 17043571204107)) (lf 3825541159) (lf 47834058006599) (lf 127008761233574)) (node (node (lf 10403094675) (lf 10603487262) (lf 10403094675) (lf 10403094675)) (lf 96768768688270) (lf 7315628109) (lf 132506990739664)) (node (node (lf 32437673631771) (lf 126456051843126) (lf 32437673631771) (lf 32437673631771)) (lf 16443187381) (lf 1744981) (lf 25636634718))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 10805813393) (lf 16107044965) (lf 10805813393) (lf 10805813393)) (lf 139101174472877) (lf 1135028616763703452)) (node (node (lf 113809185431691) (lf 3424633) (lf 113809185431691) (lf 113809185431691)) (lf 32438747504683) (lf 127008023044231) (lf 128108608430249)) (node (node (lf 954862087519248530) (lf 16241639454) (lf 954862087519248530) (lf 954862087519248530)) (lf 91882494649641645356941328) (lf 12322848423588720590862) (lf 139104933028083)) (node (node (lf 102814874558611) (lf 16241868858) (lf 102814874558611) (lf 102814874558611)) (lf 101717107859607) (lf 14832803989) (lf 3449251))) (node (node (node (lf 13490069641) (lf 3162451) (lf 13490069641) (lf 13490069641)) (node (lf 10773348927599370633250) (lf 16913350762) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 106115557171377) (lf 12987084340327049003088)) (node (node (lf 7600842271574581174410) (lf 95667175669776) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288703019) (lf 15638077641) (lf 130307900137643)) (node (node (lf 12282159239) (lf 14631067738) (lf 12282159239) (lf 12282159239)) (lf 132504104607889) (lf 7583965261) (lf 13872528070710125068344)) (node (node (lf 85837127663781805736280076) (lf 13826023502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11511308769138242388008) (lf 118761685926038) (lf 3359007))) (node (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (lf 56628003266567) (lf 1728707) (lf 958565)) (node (node (lf 114910844559497) (lf 86871887822876) (lf 114910844559497) (lf 114910844559497)) (lf 15906218125) (lf 120410416455883) (lf 9298240007368016167084)) (node (node (lf 12416376969) (lf 13087653934) (lf 12416376969) (lf 12416376969)) (lf 8929043885775664726162) (lf 1728595) (lf 1990891)) (node (node (lf 17044242358287) (lf 2064451) (lf 17044242358287) (lf 17044242358287)) (lf 16711622825) (lf 16711885015) (lf 3359023)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 2214846481) (lf 14630559834) (lf 2214846481) (lf 2214846481)) (lf 33539064438813) (lf 6241869901)) (node (node (lf 43433863553039) (lf 3285391) (lf 43433863553039) (lf 43433863553039)) (lf 7046897705) (lf 56630151012359) (lf 66527500755017)) (node (node (lf 12013723795) (lf 102265185058846) (lf 12013723795) (lf 12013723795)) (lf 35737416622125) (lf 13758980237) (lf 132506722107568)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 9002857885867424759956) (lf 6241853525) (lf 1056881))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 1335331) (lf 16643981413) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 778319)) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (lf 58827831894059) (lf 1646665) (lf 136904835670185)) (node (node (lf 47832446984211) (lf 12214255651) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 113813078204559) (lf 139104933028053)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 101167352135830) (lf 48934106587159) (lf 3383707))) (node (node (node (lf 1812062219) (lf 3408215) (lf 1812062219) (lf 1812062219)) (node (lf 1417385) (lf 16644980856) (lf 1417385) (lf 1417385)) (lf 869298094524989600) (lf 12987084340326780502048)) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (lf 4094042157) (lf 15638012041) (lf 1062978719843958954)) (node (node (lf 118208171532435) (lf 15436374118) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 101553901283135817486237712) (lf 136905641107641)) (node (node (lf 121508719730843) (lf 14631329882) (lf 121508719730843) (lf 121508719730843)) (lf 106115288719529) (lf 1777753) (lf 3490079))) (node (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (lf 127005338443943) (lf 11953940565911115726914) (lf 2007269)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189349391) (lf 129206375243915) (lf 62129722695761)) (node (node (lf 12416360585) (lf 131953073193006) (lf 12416360585) (lf 12416360585)) (lf 3825639475) (lf 12470404363979179180050) (lf 1925307)) (node (node (lf 10551960965571011592206) (lf 13825253454) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 33539064422427) (lf 1794139) (lf 3506479)))) (node (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 4362346525) (lf 131956025983066) (lf 4362346525) (lf 4362346525)) (lf 106115557187765) (lf 12839352759550854397980)) (node (node (lf 25840603750407) (lf 3506545) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 118211393167559) (lf 108807456308923179341512744)) (node (node (lf 14161436819) (lf 113260301500446) (lf 14161436819) (lf 14161436819)) (lf 35737416622097) (lf 14832738445) (lf 134706483716307)) (node (node (lf 50029859659787) (lf 113262180548666) (lf 50029859659787) (lf 50029859659787)) (lf 31339772698647) (lf 14564368595) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 811043) (lf 128658296356966) (lf 811043) (lf 811043)) (lf 35738222010417) (lf 6376087583)) (node (node (lf 113811198697611) (lf 3408255) (lf 113811198697611) (lf 113811198697611)) (lf 102815948431499) (lf 7047094345) (lf 1925227)) (node (node (lf 47832446984199) (lf 12885426211) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607919) (lf 114363102445710) (lf 9298276040563618513108)) (node (node (lf 120407194820747) (lf 12885729344) (lf 120407194820747) (lf 120407194820747)) (lf 1515577) (lf 12617996333166656897046) (lf 3244303))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (lf 1876141) (lf 106115221553312) (lf 13060772240729089523746)) (node (node (lf 79724190736521) (lf 9664503824) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 58829174317131) (lf 13429720636300764741676)) (node (node (lf 118209782210711) (lf 16107462768) (lf 118209782210711) (lf 118209782210711)) (lf 102816619602099) (lf 114912858284177) (lf 136905573990584)) (node (node (lf 8117288054694580748428) (lf 15436636262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297257) (lf 66526426882121) (lf 3227941))) (node (node (node (lf 112711552835723) (lf 3424615) (lf 112711552835723) (lf 112711552835723)) (lf 127005875364007) (lf 1679561) (lf 1612345848116068390)) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (lf 1360113478899417102) (lf 8634058123378647646346) (lf 13577380161132188991568)) (node (node (lf 14564139145) (lf 102266795671606) (lf 14564139145) (lf 14564139145)) (lf 3825639445) (lf 133605361361107) (lf 16980549853)) (node (node (lf 87421577519247) (lf 131955220676686) (lf 87421577519247) (lf 87421577519247)) (lf 1414163272303001626) (lf 12765570287955625001034) (lf 3162419)))) (node (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910173) (lf 15435874405) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 139103053717661)) (node (node (lf 81605370651179753903570950) (lf 3309941) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637881001) (lf 118210990497927) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 15369224222) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 44535523139599) (lf 16309182643)) (node (node (lf 87421711769747) (lf 15369453626) (lf 87421711769747) (lf 87421711769747)) (lf 1396146674501730326) (lf 14832836821) (lf 3293443))) (node (node (node (lf 9731907719) (lf 3457359) (lf 9731907719) (lf 9731907719)) (node (lf 1859747) (lf 16913317990) (lf 1859747) (lf 1859747)) (lf 11806492703664571351088) (lf 6241853521)) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (lf 8633913991695816810658) (lf 14564270279) (lf 1630362445917274154)) (node (node (lf 14429642899) (lf 1597603) (lf 14429642899) (lf 14429642899)) (lf 132503030833297) (lf 5436465225) (lf 2039929)) (node (node (lf 8043618171440365453450) (lf 131954281152576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66524279136297) (lf 119311441748119) (lf 3277079))) (node (node (node (lf 10403045515) (lf 3244381) (lf 10403045515) (lf 10403045515)) (lf 30239724216359) (lf 680003) (lf 8929278099347788546210)) (node (node (lf 114908697059465) (lf 131951059927056) (lf 114908697059465) (lf 114908697059465)) (lf 11879686285) (lf 58829979607051) (lf 139104396091597)) (node (node (lf 12416376981) (lf 16644333688) (lf 12416376981) (lf 12416376981)) (lf 133603213631667) (lf 941365585509941392) (lf 2072819)) (node (node (lf 8117414157133615890572) (lf 1982531) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16711622837) (lf 136903762043093) (lf 3162407))) (node (node (node (lf 918820095555379338) (lf 3342697) (lf 918820095555379338) (lf 918820095555379338)) (lf 8486285992611741450374) (lf 1876173) (lf 127008828350631)) (node (node (lf 5570224147) (lf 131951865233436) (lf 5570224147) (lf 5570224147)) (lf 97318524477583) (lf 7315497035) (lf 132507057856721)) (node (node (lf 972878684649324680) (lf 117659958689846) (lf 972878684649324680) (lf 972878684649324680)) (lf 12685058227) (lf 133605092909203) (lf 139104664527069)) (node (node (lf 87971601793166) (lf 119861129461846) (lf 87971601793166) (lf 87971601793166)) (lf 12685107355) (lf 121510733439131) (lf 3424567))))) (node (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 16242098262) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026805) (lf 990912328639266970)) (node (node (lf 43431850270727) (lf 3244397) (lf 43431850270727) (lf 43431850270727)) (lf 7046766631) (lf 56630151028807) (lf 1908841)) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (lf 96768768655502) (lf 14027432139) (lf 132506990739632)) (node (node (lf 50029859676187) (lf 128655075131446) (lf 50029859676187) (lf 50029859676187)) (lf 12685058197) (lf 5973385299) (lf 8658034801))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 12953329821) (lf 16108003440) (lf 12953329821) (lf 12953329821)) (lf 139101174472861) (lf 1135028616763637916)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 58827026571307) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 12322848423038629232654) (lf 136905641320661)) (node (node (lf 120407060603027) (lf 136351925076026) (lf 120407060603027) (lf 120407060603027)) (lf 100617327796375) (lf 16443416725) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384611) (lf 16242311280) (lf 1384611) (lf 1384611)) (lf 106115557171361) (lf 12986931216839938277408)) (node (node (lf 7600842271574581174406) (lf 100065222246416) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094009387) (lf 14027399305) (lf 15772442827)) (node (node (lf 14429642887) (lf 1335397) (lf 14429642887) (lf 14429642887)) (lf 8855301943827497320616) (lf 7583965257) (lf 13872528070709319761976)) (node (node (lf 86322065875085) (lf 14362001475) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719541) (lf 972895731106496662) (lf 3408159))) (node (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (lf 88858040197222780681601030) (lf 1859779) (lf 1876195)) (node (node (lf 114910844690577) (lf 10940022812) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 14563860617) (lf 113261375242286) (lf 14563860617) (lf 14563860617)) (lf 8929061900174174208146) (lf 50033618231379) (lf 1990875)) (node (node (lf 10551960966121102983190) (lf 2064579) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1531963) (lf 16711885013) (lf 3408175)))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 4362346527) (lf 15369715802) (lf 4362346527) (lf 4362346527)) (lf 35738221912093) (lf 6241869853)) (node (node (lf 25840603750411) (lf 3375473) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (lf 62125695688749) (lf 14832771277) (lf 16443662563)) (node (node (lf 32437673615379) (lf 16912924726) (lf 32437673615379) (lf 32437673615379)) (lf 1499191) (lf 7852466261) (lf 8657969217))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 16644874360) (lf 319523) (lf 319523)) (lf 9298023808194401697964) (lf 778271)) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (lf 90068884532266470469812234) (lf 5436416071) (lf 8855486620552901755048)) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (lf 97318524493969) (lf 114363102478534) (lf 139104933028021)) (node (node (lf 102815008776339) (lf 113262583201856) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 48934106488855) (lf 3293449))) (node (node (node (lf 2885804043) (lf 3424599) (lf 2885804043) (lf 2885804043)) (node (lf 1482921) (lf 2064626) (lf 1482921) (lf 1482921)) (lf 106115490054320) (lf 12987084339227268874272)) (node (node (lf 44533509529617) (lf 113259361976336) (lf 44533509529617) (lf 44533509529617)) (lf 3288702989) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 118209782145171) (lf 15704342563) (lf 118209782145171) (lf 118209782145171)) (lf 32439284441139) (lf 132505178595533) (lf 136904835801273)) (node (node (lf 103914386137229) (lf 1597541) (lf 103914386137229) (lf 103914386137229)) (lf 12953526455) (lf 5973401685) (lf 3522847))) (node (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (lf 100616656707719) (lf 1646787) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189316623) (lf 129207314800843) (lf 62129722695729)) (node (node (lf 14563844233) (lf 16241770542) (lf 14563844233) (lf 14563844233)) (lf 4094074931) (lf 120410953392339) (lf 1794235)) (node (node (lf 88521357615255) (lf 15369617486) (lf 88521357615255) (lf 88521357615255)) (lf 32439015923739) (lf 51133398278219) (lf 3522863)))) (node (node (node (node (lf 873787397950750854) (lf 3350935) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 4362346513) (lf 16242131034) (lf 4362346513) (lf 4362346513)) (lf 106115557187757) (lf 121510733455517)) (node (node (lf 43432789794823) (lf 3539313) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 127007486189767) (lf 108807751456828358694338600)) (node (node (lf 7748434236364146507923) (lf 117658348077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 50031738740763) (lf 117660227125306) (lf 50031738740763) (lf 50031738740763)) (lf 30239992635415) (lf 14832804051) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 131956831289446) (lf 1368227) (lf 1368227)) (lf 35738222010401) (lf 6376054863)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (lf 102816082649227) (lf 7047159881) (lf 59930565173323)) (node (node (lf 10256777044238822162438) (lf 12886237248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 132503030849681) (lf 113813011087502) (lf 9150688575524852891828)) (node (node (lf 120409073901723) (lf 15369502784) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 12617996333166656798742) (lf 3490065))) (node (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (lf 1876149) (lf 1597507) (lf 133606435250403)) (node (node (lf 97316511015053) (lf 15369109520) (lf 97316511015053) (lf 97316511015053)) (lf 12684992683) (lf 58829979623499) (lf 13429734148748914294828)) (node (node (lf 118209782145159) (lf 1982499) (lf 118209782145159) (lf 118209782145159)) (lf 100617462112403) (lf 132505178595473) (lf 1121530463204868280)) (node (node (lf 8117414157133615939732) (lf 15705071722) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622839) (lf 8120901717) (lf 3260709))) (node (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 127005338427527) (lf 1745097) (lf 1612345298024710182)) (node (node (lf 5570207763) (lf 15369207836) (lf 5570207763) (lf 5570207763)) (lf 1360113478899384334) (lf 1679437) (lf 13577380161132188991536)) (node (node (lf 828750302433935496) (lf 105565330604086) (lf 828750302433935496) (lf 828750302433935496)) (lf 7852204085) (lf 133604958691475) (lf 16980549821)) (node (node (lf 720663361889681550) (lf 16242032718) (lf 720663361889681550) (lf 720663361889681550)) (lf 1414163272302936090) (lf 12765570287955625000986) (lf 3277107)))) (node (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 10805829777) (lf 15436914790) (lf 10805829777) (lf 10805829777)) (lf 106115557138589) (lf 139103053652125)) (node (node (lf 81605370723237347941498886) (lf 3342709) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637749897) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 12147990677) (lf 126454441230366) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 44535523106831) (lf 1099011914909499570)) (node (node (lf 87421711769739) (lf 126456320278586) (lf 87421711769739) (lf 87421711769739)) (lf 1396146124410372118) (lf 16443449557) (lf 3326211))) (node (node (node (lf 11342520455) (lf 3490127) (lf 11342520455) (lf 11342520455)) (node (lf 335907) (lf 131957099724906) (lf 335907) (lf 335907)) (lf 11806492703664571351072) (lf 8657805393)) (node (node (lf 6420178585566483398790) (lf 85771570872336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8633913990596238000266) (lf 15638012103) (lf 1630361895557480490)) (node (node (lf 10671546503) (lf 13825064995) (lf 10671546503) (lf 10671546503)) (lf 106114751733905) (lf 7583965263) (lf 66527500640313)) (node (node (lf 8043618172539877081226) (lf 16241918016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023605) (lf 119311441649815) (lf 3375389))) (node (node (node (lf 11476787339) (lf 3293533) (lf 11476787339) (lf 11476787339)) (lf 56628003282983) (lf 811075) (lf 827491)) (node (node (lf 114909770817679) (lf 16241524752) (lf 114909770817679) (lf 114909770817679)) (lf 15906250925) (lf 99739700883462732043010058) (lf 139104396091565)) (node (node (lf 14563860629) (lf 2064419) (lf 14563860629) (lf 14563860629)) (lf 133602945163411) (lf 1080978823360118928) (lf 2072811)) (node (node (lf 1302559) (lf 1982659) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 14564384981) (lf 3211559))) (node (node (node (lf 918828891648401546) (lf 3359083) (lf 918828891648401546) (lf 918828891648401546)) (lf 8486322021408760414342) (lf 1876181) (lf 127558852821190)) (node (node (lf 3422773267) (lf 16241623068) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 6241787981) (lf 132507057856689)) (node (node (lf 972878685320429704) (lf 119858981978166) (lf 972878685320429704) (lf 972878685320429704)) (lf 12148170901) (lf 8929206034056162730178) (lf 139104664395965)) (node (node (lf 87971601760398) (lf 15369683030) (lf 87971601760398) (lf 87971601760398)) (lf 12550824107) (lf 14832853195) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b52529c5790b85 0xc8c4b14a558cc6 0xc5c46549638632 0x1482462c963118a) (w 0x117c33849638c5a 0x8d43394a5788b2 0x130c2404a59845e 0x14dc25d853294b7)) (q (w 0x297e459887294bb 0x20643e2c8b30f89 0x298e45387e894c3 0x79a532c8b31031) (w 0x15442994a67832e 0x1eac40f4a69815e 0x29ae45388a4903f 0x1202536c6570cfd))) (q (q (w 0x22cc3f24a6f8bc6 0x229445388648fcb 0x1d02432c7450c9a 0x65c4cf48a58d12) (w 0x1f144314a719422 0x1e1253ac1eb14e7 0x218a3d6c7ad1162 0x22cc4584a779166)) (q (w 0x29ee3c2886314f3 0x22cc4034a7d8c9a 0x28dc2a588d8900f 0x248c2a588c094ff) (w 0x21de3d388769503 0x228a541c08911b1 0xed41d64a7994f2 0x2a1e14a86b2950b)))) (q (q (q (w 0x296a544c02d0a69 0x2a3629a8a8b8a0e 0x22c4547c8b3111d 0x15442aa84809523) (w 0x2a563d587ce9527 0x1f54443c8a1110d 0x221c41347d58daa 0x1eda36ac46d0daa)) (q (w 0x98c17947b790d2 0x2a5e18b8442910f 0x2a6650a860f11f9 0x22f254dc8bb0f09) (w 0x1f3e3e787850f56 0x2a763f588930f95 0x14d254fc40b11f9 0x49c1d64aa18906))) (q (q (w 0x2a960a385c89547 0x2a9e314862b13f9 0x83c554c19703d1 0x2a3654685369557) (w 0x2ab6314862f1231 0x2434557c2ad05e9 0x1cfc37d49099212 0x223c221864d1563)) (q (w 0x2842559c81910c6 0x1fd255ac9fd093e 0x9141a987d11156 0x2ade0aa82008feb) (w 0x1ac255cc3bb0731 0x14ba55dc4bf0cf6 0xe1439d4abd89d2 0x12ec26185c8957f))))) (q (q (q (q (w 0x21ce54788729583 0x12ec254854f0901 0x2b1654e81e89587 0x2062563c37b06c1) (w 0x1b643824ac9900e 0x2b3634d87069597 0x7aa567c5e50eb1 0x113a530c44114c2)) (q (w 0x50c0ff4ad187c6 0x2b560a181fa95a7 0x7ec0a0814312f9 0x2b6605e81fc95af) (w 0x2b6e4e48943002d 0x279c4b980b1002d 0xf4c0bb4add92c2 0x243c213892895bf))) (q (q (w 0x2b8e434886695c3 0x2b9e3258ae5903a 0x115241ec8931079 0x21a441f4ae98682) (w 0x1ff2575c7ed107f 0x29cc3254aed8f4a 0x2156459885495df 0x22bc4044af190c6)) (q (w 0x5a57ac7c715e7 0x2a9a4a2c9cd128a 0x2b9c2204ad595aa 0x25844f3801695cf) (w 0x26b449b801695ef 0x264c4998016926f 0x2be60ce819f1267 0x9143dc888d0fad)))) (q (q (q (w 0xb6c21841198232 0x2bee22884550f73 0x1f6c23687a11059 0x2bfe24f852e95fb) (w 0x29ba45bc8b70f09 0x2f44f54a6f8bbe 0x2cc4f54b0192d2 0x1e9c3f54b03928a)) (q (w 0x206c583c2f7160b 0x6ec00681b89037 0x6ee4a480168373 0x18a450749498902) (w 0x2c2e3148a1a9613 0x1f24427c8a7109d 0x22cc4254b0d8b6e 0x2c3e57687c89097))) (q (q (w 0x225e37d87ab112d 0x5a588c10b02b1 0x22e2497c979125e 0x1fae3c287eb1126) (w 0x5040bb497985ee 0x1eac3f74b13879e 0xc1258bc2f7162b 0xc9c2294b198562)) (q (w 0xeca58ec4251637 0x174c4c64b1f84ea 0x212c431497d92fa 0x1f363d487cc9097) (w 0x192a590c5e50ea9 0x7f23d4c7a910ce 0xc9c12c4b238166 0x28cc4b08973164b)))))) (q (q (q (q (q (w 0x2ca605e8304964f 0x2c9e593832d12e5 0x250e4ff894304b1 0x9624ffc82308d9) (w 0x1f6a4b0ca3312c2 0x20b43d0c2450f42 0x7f23edc46d06ea 0x4e40fd4a338162)) (q (w 0x1d52596c1af1657 0xcb45924b2f8e4a 0x2c4e1108b12964b 0x802572cae50881) (w 0x8ec1d94b31836e 0x6bc4a24b33846e 0x80259ac1b70366 0x11942e54b378162))) (q (q (w 0x2f41004b3988c2 0x2cf619a844e9677 0x1fea3eac7d50489 0x6c40fd47fb95e6) (w 0x2d064598836967f 0x22bc42b4b4390c6 0x19d2426c84d168b 0xcd45254b4790ea)) (q (w 0x1c943a84b4992e6 0x2d3641e87ca9697 0x249a3d2c7a5168d 0x1e244c64b478f12) (w 0x1ff653187fc969f 0x1094531c33b08a5 0x8dc11d83aa96a3 0x14bc03080be96a7)))) (q (q (q (w 0x11842554b558a6a 0x2c941be83aa96af 0x1a0a592cb5304ea 0x9d41844b5384ea) (w 0x14cc255806716b3 0x240a5adc0b50a6a 0x29944584b5d8816 0x23e2532c7850882)) (q (w 0x26925afc99f0816 0x1a125b0c8ff0816 0x19d25b1c46108ce 0x259400b4b658d12) (w 0x2ccc00b492b9256 0x250400b4b339672 0x18bc4924941938a 0x2da61bf812496cf))) (q (q (w 0x28ea5b5c61903a9 0x2b0c3864b6d8f12 0x187c21581da9587 0x177c2b985c496df) (w 0x9f611b827c96e3 0x1c2c38384c50d61 0xe04389836696e7 0x9ac196830696eb)) (q (w 0x22ee43488ba96ef 0x29225bcc7cf03d5 0x1d4a5bdc78d0f12 0x17aa5bec6690cda) (w 0x1c325bfc47908fe 0x158a5c0c4c30992 0x14d429b84c30a0e 0x1e9e3d388909707))))) (q (q (q (q (w 0x224623b847b0ac5 0x14d243fc8b310fd 0xab41fb48b38946 0x2e1e18a8442970b) (w 0x1e0c18a881b0885 0x16402f80e89037 0x1c1c28886e89713 0x2e2e128829d0e1a)) (q (w 0xe25c6c21903f5 0x206c4694b8f8942 0x26cc58080ad04c6 0x20c316862913d6) (w 0x2c060ce81fa9037 0x1d1a5c8c3830861 0x14e429a4b939146 0x2e5e33586e8972b))) (q (q (w 0x1e4a5ccc7fd05f1 0xc3e88b9b9156 0x2b44644b9d848a 0xbe25cfc995121a) (w 0x132c0244ba1855a 0x96c1a683a89747 0x1e543c98002974b 0x1e5625d8b568f27)) (q (w 0x14ca5d3c0350a69 0xafa3cac5370f2a 0x22bc3f34ba985aa 0x2b241fb4bab9012) (w 0xd04218844e9593 0x25c25d6c24d049e 0x27da4b8c9a7055a 0x18b44f54baf8c5a)))) (q (q (q (w 0x154c2404bb18c52 0x2ed613182f89767 0x8023d5c7ab101d 0x199c32d480f824e) (w 0x2e40ff465b847a 0x13bc31589e8976f 0x110a4f4c62d154e 0xc6437d4bb98776)) (q (w 0x1a243a34bbb8a96 0x20de5478836977b 0x2a3e344854b0df5 0x1cda5dfc3bb121d) (w 0x224c4414bc18b3e 0xb5c16d83049107 0x2f0e14783049127 0x22025e2c2ad0d79))) (q (q (w 0xcfc0744881915e 0x2f262a98534978f 0xfda380c7010dcd 0x1e8e3d184051012) (w 0x2c0a404c7ab07e5 0x2ec428c80b90c52 0x2f2e185870c9607 0x21125e6c6291421)) (q (w 0x20c2422c8231156 0x2f449548319156 0x12fc1504bcf8172 0xc5446e4bd18982) (w 0xba418b8bd392da 0x2f4e4628bd297ab 0xe725dec7831779 0xd341d64bd784b6))))))) (q (q (q (q (q (q (w 0x2f6e3b389be97b3 0x21d25eec4950b91 0xa441d64875914e 0x127c29b48a784fa) (w 0x2f6c31489b297bf 0x2f8602e853297b7 0x14ca5f1c59d0901 0x12f42e24be5817a)) (q (w 0x1c2c14d86b097cf 0x1d744df4be98e0a 0x2fb625085ca97d7 0x14da3fec7fd05e5) (w 0x165c2404bef8172 0x1d641c2873897e3 0x2fac4e14bf38ea2 0x2c5e58b88a897d7))) (q (q (w 0x1aba5fac6870eb1 0x2fde3a88755053a 0x1e0c37d88730ce9 0x2fe614d875890e7) (w 0x1af25fdc2bb0611 0x2f429b4bfd9106 0x98c58b8bbc97ff 0x1fbe44b87ee962f)) (q (w 0xeca44bc29104f9 0xe0c22948a7914e 0x2e6c4114bbd88aa 0x1142411c46d0006) (w 0xd445ce4b9b86fa 0x108c0e94c01869e 0x91c00b4c0380e2 0x301618c8b16848f)))) (q (q (q (w 0x772603c0a103f9 0x2bf41224c098846 0x115416d845095fb 0x1ff63fe839e9817) (w 0x120232cc6670cb1 0x270a023c251008e 0x12f42534c0d8f22 0x2b965728648981f)) (q (w 0x1896312847b0c4d 0x14da313c54b0c99 0x21a444a4c1180ca 0x304e2bc85c4912b) (w 0x14ba552ca6f1549 0xa743aa4c1589de 0x2f9c2e54c178ea2 0x30661ab83ac97cf))) (q (q (w 0x1d12457c8af0f8d 0x192253cc78514f2 0x2d1445a4c1b94f6 0x134c26d8822983b) (w 0x131425d8682983f 0x308e57a83f69843 0x1c1a374c5130dd1 0x1a6c3864c258682)) (q (w 0x16dc425864c984f 0x30a611384509097 0x299c42bc8af10ad 0x208a457c1970bf2) (w 0x17e2615c5690ace 0x1ba2616c4d9030e 0x30be386870505be 0x30c63b587650b05))))) (q (q (q (q (w 0x79a619ca730c99 0x127c2e54c35830a 0x2f0e5e18308986f 0x30e629a802f16a9) (w 0x20d25f0c06517c1 0xc270879f102e 0x30ee0568534906b 0x219a61ec21f03fd)) (q (w 0x87c0fb4867912a 0x2c3c1cd48958142 0x30ce61981e6987f 0x79a620c53f0de9) (w 0x1932586c133161a 0xcfc22a4c438a7a 0x311e147827c988b 0x2142624c42708a1))) (q (q (w 0x22ee2db87851176 0x30a245ac8b50f09 0x48c0be4c4b8832 0x20b6416846c8247) (w 0x1a02626c03d02ed 0x1bf43a84c4f806e 0x22c453b86448dfb 0x214643488509163)) (q (w 0x22f245dc1331175 0x1e141fc8a778f56 0x1ffe41087fe98a3 0x314e3c2839b117a) (w 0x31562e180350b89 0x14ba62bc3d70ead 0x115262cc5330062 0x12a42e14c5b876a)))) (q (q (q (w 0x31642554c5598aa 0x14fc37c44ab8a5e 0xeb4019827c98bb 0x17343224c5f8756) (w 0x318e578864a98c3 0x1e12632c13303cd 0x218444e4a919522 0x319e23687231056)) (q (w 0xec2634c6890ce1 0xa443ac4c6b852e 0x11b2636c6a30d02 0xdc2534827904e) (w 0x1a12637c67f0d02 0x1d42543c67f150e 0xbc29a4c718d36 0x31d6431864a98e7))) (q (q (w 0x1aba63bc19707f1 0x65c2fc4c79852a 0x31f60a485ca98f7 0x1b52415c82b08d9) (w 0xa1c34c4c7f85a2 0x1e12143c6710cee 0x211423646999162 0x22c62f38754908b)) (q (w 0x1e1242cc86910b1 0x4cc1cd4a7794ee 0x16a609085a89903 0x17da53bca7707e9) (w 0x148260ec785183a 0x127c2e14c838916 0x321e34d8704990b 0x1492644c08b03d1)))))) (q (q (q (q (q (w 0xf443aa4c8b8906 0x196e233865a991b 0x19625b4c10716d1 0x8ec1b34659847a) (w 0x9ee11b827a86cf 0x1cd2140c2370501 0x11942c047358cda 0x1cde33687368b03)) (q (w 0x197239cc66d0e71 0x1184253465d847a 0xd9611d8364894f 0xaf22c1c4650b05) (w 0x8e415f42bd8472 0x15fe232857e857f 0xda213fc23704fd 0x19a455d43698476))) (q (q (w 0x12a623084a89577 0xd821b1c23b06c5 0x19b455f43618476 0x1cee336873a957f) (w 0x13d2160c2390581 0x19ac37344f588c6 0x2a2e2318a8a8dcf 0x1aca357c6690d5d)) (q (w 0x19ac37146b38cd2 0x1b9633586e48dc7 0x2b1a358c6690d61 0x8ec5ba4ac78476) (w 0x2f4e2198bd296eb 0x2f3a581cb031559 0x19b45e04bcf8166 0x2ea611c8ba89783)))) (q (q (q (w 0x30c2607c461181d 0x1e1c4524c3188ca 0x1a563308694914b 0x138a391c6650e45) (w 0x116c27044e388b6 0x137e22d84de89c3 0x1a5a157c231055d 0x8cc1a946978cc2)) (q (w 0x99e117826686a7 0x15b236bc6630dad 0x11742b5456d88ba 0x9a611782688ad7) (w 0x1242249c4590925 0x8d4329449188b2 0x195611a86548ca7 0x2dba5b8c13d16e1))) (q (q (w 0x19ac3804b6f80f6 0x299e31a8a668e03 0x2ab2647c0b117f5 0x1e343134ad595aa) (w 0x2aae3178aaa8c4f 0x2c923fac2330fe9 0x116c41a4b25888a 0x2d6e0088b5a906b)) (q (w 0x212a40dc81b1559 0x116c60f484b8c56 0x2b963c88ae4983f 0x30ca615c45d1855) (w 0x11845614c338c5e 0x2ace3c58ab29587 0xa648c54b0c9d 0x1e7c001479d8f3a))))) (q (q (q (q (w 0x1e5e3cb80028f3f 0xa3ccc7990005 0x1f4412240038f36 0x1f463e982448f37) (w 0x9123e9c7d70489 0x209423642458fb2 0x11b6414846c8faf 0x1e123ecc8bd0f09)) (q (w 0x21a43e047859172 0x1f0e41087c28f83 0x1ec2410c8ab10d9 0x22ac3ee47b19156) (w 0x1e5e45687968fbb 0x1f5a3e8c8ad0fa1 0x22843cc47d7915a 0x209645088268f33))) (q (q (w 0x1f4a001c88d0005 0x223423647d3911a 0x1ebe43087ae88db 0x217a413c8611065) (w 0x21843ce482990c2 0x20ae430882a8f3b 0x20123f0c8170fc1 0x205c3cf4805902e)) (q (w 0x8de11b80168f3f 0x5a125c24b002d 0x8b400b423d847a 0x8e611c8016845b) (w 0x5a11dc23b002d 0x24ec00b42498492 0x20ce4a38016902f 0x5a42fc907002d)))) (q (q (q (w 0x256400b4861929a 0x21b64aa801690d3 0x5a446c8e7002d 0x254400b48a192ba) (w 0x5e46180169157 0x962004c00904b1 0x4c12c400f801e 0x96649e82588027)) (q (w 0x1952329c45f0ca5 0x197c329465588be 0x195632f86548ca7 0x19620ddc9d10375) (w 0x199c32e465988ce 0x22b614a8aba8cbb 0x8b211ec4670479 0x115c40b422d9272))) (q (q (w 0x20ce4e78832902f 0x1c0212cc9d104b1 0x244c42f47018a22 0x21864ea886090bf) (w 0x21b2434c9df10d1 0x23bc446486d93b6 0x22864f188a0911b 0x5a455c9d71155)) (q (w 0x18e46324017919a 0x22be31a88ae9173 0x22ea45ec00516b5 0x136464148bb8c72) (w 0x23365a288389187 0xb7c12686b10e19 0x23be5f488e7972e 0x241e00780090475)))))))) (q (q (q (q (q (q (q (w 0x1c2a49dc40b087d 0x1a3c57e493d8a26 0x43c453468f8d1a 0x1eb440c4947800e) (w 0x25462de83ac929b 0x2fa24aac4e50955 0x60c0fe49598dba 0x18427a495d8106)) (q (w 0x275629a852f13a3 0x1c1438682df172d 0x4c4095879e9577 0x1c9c6384b5b83d6) (w 0x320e211845298cb 0x1602649cb451169 0x25342214c95821e 0x4c004892a992f))) (q (q (w 0x1c0de492b801e 0xd7c0a583ac9933 0x32761a68a849937 0x79a64fc28f0755) (w 0x1492650ca9b0f9a 0x1142043c087091a 0x253421f448d876a 0x145ab85349947)) (q (w 0x12ac27a8ca580c2 0x32a609385c8994f 0x2a8a655c02f046d 0x21e434a4aa3869a) (w 0x7fa656c7d110f3 0x20c5504caf814e 0x5440ff4aa18b6e 0x114416d83489963)))) (q (q (q (w 0x105c2294cb388aa 0x15942e24cb58676 0x251e08a8946996f 0x172a65cc3cf1851) (w 0x25ac4954cbb8062 0x2116422856a9257 0x17124b5c53f0d31 0x187c2404cbd8286)) (q (w 0x1e84445461d8c3a 0x25cc3ae896e8c3f 0x120c2b285c29117 0x43c2c145f58bea) (w 0x19fa65fc5c90b86 0x114a660c49b0d3a 0x126c33f4cc3868a 0x1c2c2628706998b))) (q (q (w 0x1d1c1bb8722998f 0x5242e443778e82 0x13fc27d85209993 0x14400d879e9997) (w 0x15b2666c5250a42 0x333e2d985b701fa 0x2096412885d0c29 0x138a42ec41f001d)) (q (w 0x138e292852100a2 0x31fa668c50d01d5 0x1a2437a86fb0a0a 0x334e3d0887c98ff) (w 0x1a0266acb6902f9 0x172266bc685097e 0x13245654cd9894a 0x20642214cdb8986))))) (q (q (q (q (w 0x337e08d811699bb 0x32fa670c1110759 0x2aea671c4770936 0x32da672c4750d3a) (w 0xd741d54ce7824e 0x33ae1da843e99d3 0x186630c86170901 0x27fa676c34508a9)) (q (w 0x2a6a271c4e31062 0xf4422747a98f52 0x19fc01b827a99df 0xdec1b34cf18d02) (w 0x2a2a679c3b30762 0x1a9c2404a8b8b2a 0x17842ee848099eb 0x33de350867e8bbb))) (q (q (w 0x3362662c6a11989 0x179c2404cd982ae 0xf8c22a4cf98bd2 0x16742878a5a99f7) (w 0x33f61f1875894b7 0x33fe39783cb0ea5 0x1d52680c6870ce9 0xe2439c4d038796)) (q (w 0x341e1ea87589a0b 0x1aa438382970eb1 0x10c0bf4d098db2 0x1abc12787389a17) (w 0x343e57885f89a1b 0x307a688c5390e19 0x1ca46814c1f825a 0x33962618ce49a07)))) (q (q (q (w 0x3a2689c3d70ea9 0x105c2274d1580ee 0x331632b8cc49a2f 0x7f268cc8210f35) (w 0x1aba68dc0ad0436 0x1b6c2404d1d8536 0x347e24f867e8db7 0x1722690c0ad03f9)) (q (w 0x14da544c4a11512 0x20c42704d23814a 0x1a6c13e483193fe 0x1dc0e94d258d52) (w 0xac0be4d27844a 0x2f3a694cb57006a 0x8c2494bcf8272 0x32fa011c5b50b66))) (q (q (w 0x14ca249c477092a 0x53c61b4d2b80be 0xc7419087a09a5b 0x34c609981ea9a5f) (w 0x14ca1b6c36d0fe9 0x8a42284d3389a2 0x34de1e884509a6b 0x1a0a69cc50917c5)) (q (w 0x21642fc46838d0e 0x12fc2974d3b9536 0x34fe27985329a7b 0x15f46a0c14f0b89) (w 0x351628587049a87 0x2f3e0fd8bcf03f9 0x2eca273c4e70a5d 0x1a9c55d4bb38a9e)))))) (q (q (q (q (q (w 0x17126a3c4810aa6 0x274429a4d498afa 0x17aa4e8c49f15fe 0x7f26a5c47508f6) (w 0x299a6a6c53700ca 0x13242f54d4f8266 0x354e24a89d49aa3 0xd82473c50b11cd)) (q (w 0x351455d4d5586fa 0x239e4738be89aaf 0x1d944ea84bf1575 0x35662a984750ece) (w 0x22725f8c50917e1 0x219c3264d5b9056 0x357e2e9864c9abb 0x35862e5852d0c0d))) (q (q (w 0x160a6b1c0db0091 0x43c6424d658b2a 0x30da6b3c49f0b92 0x2a1a6b4c1130216) (w 0x1d626b5c67f0992 0x35b635183e587ca 0x120267bc49719ed 0xefc3d04d6f8a22)) (q (w 0x1d1c37984429ae3 0x2b8c53588190c9a 0x35ce54d88b70f5a 0x7e2433c8670df5) (w 0x52c0fd4d75833a 0x35e620f81d29aef 0x27526bdc34d0755 0x336e23a84bd19b6)))) (q (q (q (w 0xfda6bec72f0ea9 0x144c3824d7f8f56 0xf843ac4d818902 0x36162cf87389b07) (w 0xe243a94d878ea6 0x362e0a081fe9b13 0x17da6c6c0ad03fd 0x43c11b4d8f831a)) (q (w 0x3dc08c4d918066 0xa24167859106ea 0x11040e281c30bee 0x207c3e18855087e) (w 0x3de205886b10c6 0xb3c28185910fb5 0x4660e281c30512 0x17220e2c19d125d))) (q (q (w 0x8e2167cb411916 0x50c4be450380c6 0x1f0e19983068b23 0x1f6e29b855109e9) (w 0x2fb425086050a6d 0x17242ca8a8c9917 0x7126c9cbed0942 0x155c29941c5833e)) (q (w 0x63c0c9879e9b2b 0xc34188879a9b2f 0x6440ca879c9b33 0x367628086d69b37) (w 0x367e18683110489 0x260c009800f125d 0x1d944c54da18012 0x369619b83049b47))))) (q (q (q (q (w 0x343e0cb8d0f0c89 0x8026d3c32b0609 0x262a6d4c1b10272 0x2d429b4dab8ece) (w 0x36be2ca85809b5b 0x36c65e1827f0611 0x2ea41844db38576 0xafc1804ba9860e)) (q (w 0x262c3ae898e9b6b 0x36e63b182be9b6f 0x32526ddc337060d 0x141c27a4c958b2a) (w 0x17ec42685b29b7b 0x2d0e5a18522909b 0x36826adcd5b06ed 0xf7c22a49839306))) (q (q (w 0x36fe1ec84509b43 0x1142641c3391905 0x2bc1834dc1883e 0x76408281dc9b87) (w 0x371e14a827e9b8b 0x37260ff80310b91 0x1c2a6e5c22308a9 0x18d40f44dcd85b6)) (q (w 0x125c2404dcf830e 0x374610988e4892f 0x2ab6556876716cd 0x2d9e25080a90a61) (w 0x374e25080a90a69 0x2fce5f98d0d17ed 0x2fde2e18d910b91 0x3436126832b16e5)))) (q (q (q (w 0xbda6eac74f0d61 0x2eba3f7c7830fde 0x11026ebcbb10ece 0x35942e44ac99592) (w 0x8ea6b2c4a117da 0x27a45d44dd9821a 0x54c01a803317fe 0xafa4f4caad000a)) (q (w 0x2ea46d8827f049a 0x37766d880631bb7 0x2ffc6decdbd0a69 0xc240318ba89bbf) (w 0x14d454585c89bc3 0x12845f68bff1517 0x2cfe0a68b3e9bc7 0x17146f2c4bd0951))) (q (q (w 0xb1c5ce4de78b96 0x37ae13a83b09bd3 0x37b605e81430401 0x18ac6f68767140d) (w 0x281a6f6caad1bae 0xc226f7c7670c56 0x2ffa6f8c239046e 0x2ffa6f9c46108c6)) (q (w 0x37bc2508bed0c0a 0x6d40d88df113d2 0x37cc05e8ded036e 0x378a0dbcaad1bae) (w 0xeb24f4c0bd02a6 0x1b2c6ed8de382e6 0x1b2c6f18db08d97 0x35a408881130b8a))))))) (q (q (q (q (q (q (w 0x2cd40ff8065128a 0x27f44f480bd0402 0x18a40db8a0f0c56 0x1712365caad1bae) (w 0x80408881131bc6 0x27f44f481ff128a 0x18a40db8a0f0c56 0x376e5568dd7017a)) (q (w 0x376c6ee8765142d 0x1b2c5ff849f166a 0x2f41008a0f13d2 0x6dc4fe8aad1bae) (w 0x21ca6edc62b0c52 0x153c50c8a150d12 0x120c6f98a6f0bca 0x27f45ff8539156a))) (q (q (w 0x18a40db8a0f0c56 0xc14185830904b6 0x2f941008ddb00c6 0x2ab46eb80bd0d96) (w 0x37761bf817c90e7 0x2cd41d0871d06ce 0x127c6d88309001a 0x2f9418280e70092)) (q (w 0x1b2c5ff849503fe 0x18c5e18a0f13d2 0x375c05e82011bb6 0x27f443985c5155a) (w 0xe863158629036e 0xcac33a86891429 0xf2440c800f14be 0xf5c5ed8a190886)))) (q (q (q (w 0xe841d683b50896 0x36c4182825b0616 0x376c03183091786 0x2ffc2418ab5093e) (w 0x7fc10082030d96 0x27f44f480bd0f06 0x18a40db8a0f0c56 0x36c21d0caad1bae)) (q (w 0x14d4299849f00ce 0x27f40a183a08897 0x2ab431481b70c56 0xe863ae8b0a836f) (w 0x2512365c0b31a99 0x2c0a439c153029a 0x21cc0ff81fb1ad2 0x2ec424f8aad0d96))) (q (q (w 0xa5413d49e9954e 0x251213dc67f0d0a 0x32f40fc8113033e 0x234c47a80ad0286) (w 0x2c0a52fc217042a 0x7fc2e28ab58226 0x28640a18ad50bca 0x2b565538aad0776)) (q (w 0x206e219881b15a5 0x297c46985bf1b19 0x206e250881b042e 0x7fc0fd8ab50b95) (w 0x2ab456a881b0286 0x27a45e68aa71762 0x2e408888a69037 0x5540ff81fb1606))))) (q (q (q (q (w 0x2a9c5d881b7155a 0x301450a4a5f93d2 0xa5c14e8a190e1a 0x10c255ac3b507c2) (w 0x28643a984510eee 0xc643f786870d12 0x2ba450a47ef8a96 0x93c1268ab50fde)) (q (w 0x1c7c50b47ef84c6 0xe2443a86770ca2 0xcec17b80130fd2 0x98c22a84510616) (w 0x286255ac9691966 0x173418c8b170bca 0xe143a6873a95ab 0x285c3ae871f0b3e))) (q (q (w 0x2c2e43a86770ca2 0xbdc1858dd50e19 0x2b5450a8b0b0fd2 0x17343f78ab5076a) (w 0x171424184950a56 0x67408881130b96 0x21cc46981fb166a 0x2cc58180ad0172)) (q (w 0x2ec45848aad0106 0x6dc4b48263154e 0x206c5ed89e9179a 0x2ab45698a5f12fe) (w 0x17223f7c629154e 0x206e2508bed0b2a 0x1afa439c0b91961 0x2e445949698ca2)))) (q (q (q (w 0x297e5d583f293d3 0x1a1255ac14d03f5 0x37bc3f74ad5893e 0x2c5e24f827a9617) (w 0x1d9c05980b910d1 0x2ab43f78b0b167e 0x2cd63f78767175e 0x7fc0da815310d1)) (q (w 0x2c2c59f8b3503fa 0x1fbe55687ef0ece 0x6c4585c76710d1 0xd9c1d64b35836a) (w 0x33cc13e824f0522 0x2ab459a83a09757 0x2ab459a8629142e 0x99412f8b9c966b))) (q (q (w 0x18a41d08a1684bf 0x2ce45848d9284cb 0x1fbc55681ef166a 0x2c2618c88c88743) (w 0x7bc59a8c8b0741 0x2ab20f7c7ef155a 0x28ba0f7c1ef0402 0x196c36643a196fa)) (q (w 0x143c2b1465b8eca 0x1b363148a168ac7 0x287a59acb1505e5 0x2ebe33386691a3e) (w 0x127c5ef8a8b186d 0x16542dd8a8c9517 0x2ec619d8d168b77 0x7ba5e6c7650d99)))))) (q (q (q (q (q (w 0x21a20f7caad0286 0x12fc2e44be589e2 0x7bc6eb4bff8992 0x1dfe3bf8d0483df) (w 0x172c2e280311bc9 0x2eac0178cf2980b 0x297e52f82f89917 0x32c601780310d09)) (q (w 0x2e40598b0b1605 0x2c0e55681ef1bae 0x193c682c54b148d 0x1a1c51588df185e) (w 0x1fb443a8ae30cea 0x1e0c1568bb50fd2 0x2b404187ef0406 0x182455681ef1bae))) (q (q (w 0x1d843b38a4104c6 0x25bc3b3876f134a 0x1d9c51c8767036e 0x14ac24181f11ac2) (w 0x17142e68dd70b96 0x7bc0f98b030af6 0x193e6d587ef155a 0x171432781730761)) (q (w 0x7bc3f781f30af6 0x17120b9cb03155a 0x354a327c5730b3a 0x992581c4751582) (w 0x1dac5e6417382e6 0x15ec366417382e6 0x30dc3428719047a 0x1fbc0f98173093e)))) (q (q (q (w 0x7bc6eb80b90166 0x15f43664173955a 0x2e40598237186e 0x2ab40f98b391bae) (w 0x9960f781730fde 0xa04453835f0d99 0x5cc11b81b704ca 0x7cc59c80b90166)) (q (w 0x7bc6eb87ef155a 0x2d746488b9e84cb 0x1f9457188190882 0x14640ef87830fda) (w 0x2f4c2e285cd0c12 0x10c42278bdb1496 0xd5c12684950c32 0x2b0c1488281114e))) (q (q (w 0x172c1478d610c9e 0x30dc13e8251052a 0x9943b787610af6 0x2e40598173046e) (w 0x2b40f981f11672 0x80c0f78aad1bae 0x25ca366c1b70fde 0x2f6c5e986cd05ee)) (q (w 0x2b0c30c8431089e 0x9441488295051e 0x12544538357049a 0x172c140827d0c9e) (w 0x1dbc3b08c371ac2 0x96c11b82650af6 0x2cc05680b902e6 0x7c40f98b391bae))))) (q (q (q (q (w 0x6dc55681ef0106 0x52c56d41738fde 0x37bc55341b782a2 0x96c6bd417382e6) (w 0x2c543d582f307e6 0xeac0a88dd883df 0x12645e441f18762 0x2aec25f853484cb)) (q (w 0x1a6c340464f8aa6 0x1e0e12d82f28d9b 0x1b6a3f7c08303fd 0x142427a46db9702) (w 0x2a9e25f8b5692e7 0x7f2556c4bd16ad 0x1d8c2164bb5833e 0x23404d88c0885b))) (q (q (w 0x245404488ce9793 0x122c2924bc99792 0x2f6e2a186fa979b 0x16d2648c09b16f1) (w 0x8344654d4d8266 0x14fc2914d53921e 0x31063c68c409ac3 0x1f623d2c7a51075)) (q (w 0x26c48748099012 0xccc4df483b935e 0x244344d7b91be 0x226d5ca2b001e) (w 0x241a6eac32d064e 0xafa6ebc32d064e 0x378e1808ddb85ae 0x3c00482390601)))) (q (q (q (w 0x3c004823704b2 0x3c00489329bcb 0x9646f24ded933a 0x37be05b81fe9bcb) (w 0x6c45954df5827e 0xc0402e8caa9bef 0xb3c4314cab860a 0x37b60098dec859f)) (q (w 0xd96201876906c9 0x160a6f2c0131bc9 0x217a2fec5fd0b2e 0x4c48e8009001e) (w 0x4c49b4df9923a 0x37ee4db8009001e 0xeca6fec32b1955 0x24da6ffc273028a))) (q (q (w 0x14445cb4e01816e 0x3816383870d1c07 0x8e2700c0b11c01 0xc0418382b1016e) (w 0x335c2534e078656 0xecc0888d769c13 0x383632b86849c17 0x26c64dc848b1361)) (q (w 0x383e14b82910601 0x1602708c21f195d 0xacc5d44e138b2e 0x1b7c6864e158612) (w 0x385e05b82009a1b 0x386614b829105fd 0x386e2a0854b13e9 0xc2270ec60f1205))))))))) (q (q (q (q (q (q (q (q (w 0x2ffc3584e1f84e6 0x388e30788ea9c43 0x9fa712c6d90e0d 0xc1418080b70522) (w 0x26a43ae89a49c4f 0x38ae43886529c53 0x2ad2290c4d90a41 0x18c15f4e2d833a)) (q (w 0x379a70cc1fd1c32 0x6bc55a4e2f8afa 0x2ac0588016835f 0x54c70b4ab5816e) (w 0x38c60aa8b329c2f 0x2cca719c2730765 0x38d60aa80a1014e 0x80271bc0310401))) (q (q (w 0x38ee6ec8e398186 0x286a71bc1531c6d 0x10542284e3d9c3a 0x136c2698c2a9c7f) (w 0x390e14c81769c83 0x74c0eb851500fd 0x391e01981fe9c8b 0xc1a724c3e108a9)) (q (w 0xcc1834e4b84ee 0x132463c4e4d805a 0x1d62727c7530eaa 0x1ce42cf847718f2) (w 0x6401d4e519c9e 0x1ebc12240198972 0x34406982c90032 0x157c23a85608033)))) (q (q (q (w 0x34623d855c8077 0x34e05280a910bd 0xafa164c53f0c95 0x934707830700be) (w 0x1bda148c2970522 0x157e18b84b98d12 0x113a2b0c04502f1 0x1cb460b47af8836)) (q (w 0x394e3ae89249c1f 0x1cbc3c083830ea5 0x395e26c85f89cab 0x12a272cc55b0901) (w 0x396e2c18cbf000e 0x1a0272ec2ad0d75 0x227c3914e5f8d46 0x398e03281be9cc3))) (q (q (w 0x345a732c4ef0a65 0x14244ea4e6787a2 0x2942734c4ab16ae 0xf441d54e6b8f12) (w 0x34ee0c68d3a9cdb 0x2dca737c03717ed 0x39ce12a8e7185c6 0x1d6273ac2d70601)) (q (w 0xf3422a4e7787a2 0x52c7054e79865a 0x1c5c08a83669c17 0x326c4df47178702) (w 0x39f61d383089cf7 0x131435787030609 0x3a061c083aa9cff 0x2b6a741c7170759))))) (q (q (q (q (w 0x12fc62a4e859666 0x10942274c558b86 0x17c1804e87864e 0xeac08683669d13) (w 0x1d944924e8b8762 0xc0413a8b729d1b 0x3a3e12682d705c6 0x112a748c149122d)) (q (w 0x3a24183444b816a 0xd0419d8df89d13 0x1d4c2cf86da9d27 0xeaa36dc7591c0a) (w 0xc1a74ace8b07f6 0x14d274bc29b052a 0x193a74ccaa71cfe 0x13d452e464f88ea))) (q (q (w 0x1aa47024e9b88ea 0xdc26080489d3b 0x230274fc5c902fe 0x228a750c20f042e) (w 0x25ea751c8a50f5a 0x202752c9890a7e 0x47c0c0408180b6 0x102c10a8ae69d4f)) (q (w 0x33e41ee8ea695cf 0x1976233865c9d53 0x3642380c2df0e01 0x16f464a4d9188ca) (w 0x1dfe2d1877e992b 0x1ba22fec1130bf9 0x19a463c46e98cd6 0x6de0aa81b698f3)))) (q (q (q (w 0x34e26a9cea11aa5 0x11945f84d3988c6 0x34e05680d297e3 0x241a63dc63518f5) (w 0x18e46a649078026 0x384609f8e109a9b 0x38ca686c2551a19 0x18cc6164e3382ae)) (q (w 0x230e31988c2985b 0x2aa2644c63b1911 0x130c66d4aa98c6a 0x34c631c8d3099b7) (w 0x157a164c78d0591 0x2c552455f8f0e 0x211622e8844954b 0x112a22dc45b1061))) (q (q (w 0x11942dd444b800a 0x20c65be8e4e8b77 0x3a8a727c24d1d39 0x95c7544e9d8f0e) (w 0x255623a89549d43 0x21324b5c78d12d5 0x2c6c9484d8c62 0x97e117825e9b27)) (q (w 0x2d6a347c6610d1d 0x140634b5b8c72 0x96448340c5818a 0x124e2f08492818f) (w 0xb222f0c62d1ac1 0x18b44b542c98c5a 0x25ae05e8dde920f 0x31fa6b0cbc31d31)))))) (q (q (q (q (q (w 0x63407b4c7f8f0e 0x377e2058a6481ef 0x1492373c2d90dcd 0x18ac2458541011a) (w 0x1e643da809e9d33 0x19430084f49d47 0x3aa610489028c03 0x32ea4cec99d1bd9)) (q (w 0x9cc6794cbb805a 0x3aae3a787069bdb 0x39126edcddb05fd 0x3420f811d033a) (w 0xf6c6c48450823b 0x203e041880e9c8b 0x29b432b8c4f094d 0x195e1698afc894f))) (q (q (w 0x804536c0051931 0xdc33d8dc6989f 0x3ab6210844e9933 0x3ac66f28eaf878e) (w 0x3ace4fd854111c5 0x3ad645f854111e1 0xc0474482d9057d 0x3ae61e3844e9d6f)) (q (w 0x26ca75dc475172d 0x21c432a4ebd8ec2 0xd9c003827c9d7f 0x3b0e1be8e951d83) (w 0x3b16334866b0e0d 0x3b1e4fd848b1479 0x1a123bdc77b0e0d 0x12a42e44ec98a56)))) (q (q (q (w 0x9d41358b728953 0x3b3601683b09d97 0x35da75dcebb0d61 0x9d44184ecf833a) (w 0x52c1af83b29da3 0x3b5674d8b569da7 0x3b441d8496b92d6 0x120c268884c9daf)) (q (w 0x18c655484d8a66 0x3b6e364865c9db3 0x1ace3408cd70d65 0x335e51e868914a1) (w 0x33860a58ce11aed 0x14d276ec60f11a5 0x5040fd4edf815e 0x312610e8c489dc3))) (q (q (w 0x19fa34bccd30d2d 0xa3c74a4cd38cba 0x3b961478e8a9dc7 0x9926e0c21d1b81) (w 0x9f41d84ee78172 0x12246154bed97da 0x7c413982369dd3 0x52c0a88df09dd7)) (q (w 0x3bbe1ab83aa9ddb 0x3bc63a983810759 0x2932779c20308a1 0x37c277aca390d12) (w 0x37540078ef78026 0x3be6193832d04b2 0x2400780131141 0x38243424a2f945e))))) (q (q (q (q (w 0x3bee3ae89c29c13 0x3bf600284f30f29 0x2c56d81b71671 0x3c0677a86fa9dff) (w 0x1afa781c4d90bf5 0x14e44774f0589b2 0x1cae395871e91df 0x3b2783c5990b89)) (q (w 0x22b429a4f09815e 0x10546f24f0b860e 0xcec7334f0d882e 0x3c463b6865c9e1f) (w 0x1c085827d0751 0x3c560a483ac9e27 0x28ac78bc0131b55 0x1f603e82e69e33))) (q (q (w 0x2400780130479 0x9d43594f1b8cce 0x3c7e1aa80c69e3b 0x3c790c013046d) (w 0xc9c68b4f2384b2 0x3c9e2cc87389e4b 0x34f2409c7d31025 0x14d269ec6af098a)) (q (w 0xd744924f29806e 0x10741aa84029e57 0xce419f8f1e8807 0x3cb601a83b0883b) (w 0xcc1378f1f0759 0x3cc6697882c9e5f 0x1d62766c02f1d99 0x1ce2261c4c50986)))) (q (q (q (w 0x100a799c35d06aa 0xc6446044038352 0x3aee75d8e049e6b 0xeaa79bc14f0759) (w 0x9c478f4f3984ea 0x39da79dc3ad0762 0x3cfe3548f3d9b0e 0x3d063a98d850eb1)) (q (w 0x3c6a7a1c3e10d46 0x3c2a7a2c3cb07aa 0x244554f0b817a 0x3d1e5118013001e) (w 0x3d2600980090471 0x4c00780091281 0x98c4bd49ef93de 0xd042274f4b93e2))) (q (q (w 0x3d3e37f87529e9b 0x23426c8b430c8d 0x14bc0b989410a82 0x275c4a287030b9a) (w 0x1d8430487530eaa 0x5c7a787810ebe 0x4400a846312ca 0x2d0e101800b08c2)) (q (w 0x2324299808d1329 0xbcc17b82ad0106 0x191c2a089f69ea3 0x19d424188df0a5e) (w 0x21d45718a3902e6 0x191e7a887e90fda 0x191c4c582631471 0x5ac1c646479482))))))) (q (q (q (q (q (q (w 0x173410186469ea3 0x349477746479116 0xec2777c0070026 0x61447a4f53828a) (w 0x3d5e0f48aa91eab 0x26947ab8b070f95 0xcc1008e531792 0x31647668f5304b6)) (q (w 0x5cc10183450616 0x191c77781bd10d2 0x1d843af875d0616 0x1a6c38186870c12) (w 0x1d4c353861d1a72 0xcec5a1873d0742 0x1d544458f4d068a 0x1d8c22784510f02))) (q (q (w 0x58c5d54647967a 0x2c1c1b48f50960f 0x191c002800d001e 0xe843a987550d36) (w 0x114439e87630eba 0x2cf47a6844f0676 0x33c2323c44f1e9e 0x1cbc78b4b078d36)) (q (w 0x3d34323866d0e4a 0x36aa323c44f0676 0xe845a1c0130eba 0x191c21084250e7a) (w 0xab40c288fa9b57 0x1f1c57983f307ea 0x1ddc3a94eef9eae 0x191e6d586470d52)))) (q (q (q (w 0x3d526d5c7250ea5 0x544344f4d832e 0x2d0a7a7c00b0022 0x37925a1c66b0dbe) (w 0xf8c3234f519d8a 0x1f6160807c8c8f 0x261a160c08d13ed 0x3c5a7aac975055a)) (q (w 0x1e0419d866d070a 0xe163ae8c250e0e 0x3c5a7acc7890f51 0x183c47f4f1787b2) (w 0x5a7aeca171eb7 0x4c004888d0426 0x15c03f4f5f801e 0x29f203fc1dd03ae))) (q (q (w 0xf7c78b4f618f12 0x140058e6e9e2f 0xbc15f83049cdf 0x19ac78b4f63800a) (w 0x6340cb88e49e2f 0x3d9e0c388ea9ecb 0x1d741c286df1e2d 0x1116222877a870b)) (q (w 0x3c5e17a8a9d1551 0x21827b4c00f002d 0x287c00780130012 0x2c141798263143f) (w 0xab40b987890f0a 0x3d1c4ce892b145e 0xf643b1875f1306 0xcd419d83cf19e2))))) (q (q (q (q (w 0x1de461287070616 0x19743238445070a 0x113a1c2c75d0ebe 0x1142222c3850ef6) (w 0x22446f477b8842 0xbd457585229257 0x2bae7618c5e9307 0x22478b4c2588a2)) (q (w 0x5543ca89f69ed7 0x136434083b102a2 0x17e4041825b09a2 0x2c1442c8aaf05e6) (w 0xab40b9880b101a 0xd340a083ac9017 0x3d6c156880b07f2 0x202c0c688fe9017))) (q (q (w 0x2cd659a87d89017 0x23a447c878904c6 0x29327adc1731202 0x5cc58287850f12) (w 0x26341318a3a9edb 0x3dbe11084509477 0x22d457983f7080a 0x3db41798a3b0f12)) (q (w 0x202c6788f5b031a 0x191c5208173055a 0xc2c3ae875f0cba 0x111419a888b0682) (w 0x1d744d283851892 0x1d743b08a170ec6 0xab41068f6a870b 0xc2c52088df124a)))) (q (q (q (w 0xe1450b89a5068a 0x1d7422283351116 0xe163af87630ec2 0x29d2222c5570e19) (w 0x1132405c2c90136 0x88c2294a3b876a 0x3d6e2cf8abe94eb 0xe7a7b6c3170881)) (q (w 0x1a8c6c14f7186a2 0x74c03c86209ee7 0x61453b4f7583ae 0x131c06e80489eef) (w 0x7ec082817901bb 0x1d427bcc13903fe 0x28d27bdc66d0cd2 0x1494291848b09b2))) (q (q (w 0x2f5446289bc9efb 0x261c1318a349eff 0xd1a7c0c2f7155e 0x3e0e07780eb0532) (w 0x114a64bc3bb192d 0x2ac6d24f858666 0x3e2619c84529f0f 0x3e2e17282df01dd)) (q (w 0x65c7c6c08903d1 0x3dae1568f6a9f1f 0xaba7c8cd2f113d 0xabe17982f7009e) (w 0x9a2621c5d91885 0x3e4e17982f5003a 0x3e4a595c19d1655 0x14d23eec79b0fba)))))) (q (q (q (q (q (w 0x2a44594f938106 0x34ce0418d329f2b 0x1b527cbc0ab03f9 0xaec18246d58a0a) (w 0x3e6e05a83049f33 0x2ea27ceccb11c11 0x67c6034f9f8176 0x13be2778c589f43)) (q (w 0x3e8e05284f10a65 0x1d4a7d2c1930f25 0x9b472f4fa78d36 0x3ea60c288f29cbf) (w 0x328a6bfcd7f0fb1 0x35d2651c62f041e 0x5cc3d64fab8272 0x3ebe21f88191f5b))) (q (q (w 0x23427d8c4231285 0x20c1834a8f951e 0x107c1ec8c289f67 0x3ede1c484309f6b) (w 0x7b27d8c41f1f61 0x1d5257ac3f715ea 0x37027dcc72907b6 0x4bc3c94fbb87b6)) (q (w 0xc0e15183029f7b 0x3efe1be837b1679 0x131e26684c70e19 0x2e8a798c5451e61) (w 0xe1c0bd81770052 0xbc6e34fc18706 0x3f163078d8e9f87 0x14ca7e3c75d140d)))) (q (q (q (w 0xa422b1ca5d0ac6 0x3682712c29d1c4a 0x183c3d44fc98442 0x2e0428984809f97) (w 0x63c7d24b818e16 0x3ef27d2c79b031f 0x9746004fbd8252 0x3f3615282ab04c2)) (q (w 0x282a404c2ad1011 0x1cb45d94fc79f8e 0x254047879c9f9f 0x3f4e36c870a9fa3) (w 0xbd25c0c59d1701 0x5cc3ec4fd5953a 0x1c343708cf49faf 0x156472c4cf58e16))) (q (q (w 0xfca7ecccf51cb3 0x3fc1b64fdb855a 0x3ba07fc3f707e6 0x39346ec436d80ee) (w 0x9d46f583ab1d12 0x20c41c08e509fbb 0x38961988e249fbf 0x2b6a6dace891b69)) (q (w 0x132468e4adb8276 0x1d5268ecb2f1b56 0x33fc39786af0992 0x3f8e12d83ae9fc3) (w 0x1c8a07fc0ff087d 0x163e3a187470b1e 0x1c3230fc61f0dad 0x14c234ec69d0ab6))))) (q (q (q (q (w 0x2a4437d46d789a2 0x1fbc5574a918d12 0x17a43ac47ef962a 0xeaa2f4c3d70d42) (w 0x2aa27f2c37d0706 0x13645e24fe78136 0x3fae1358e8a9fd3 0x1e0e15687830d01)) (q (w 0x3aa699cd330d79 0x3f041d44fed82ce 0x1c1a7e0c37d049e 0xcd462f46db8db6) (w 0x2ee27f7c3d10d36 0xcac5234bb9862a 0x7ac54e82f89fe3 0x3fce3ce8d9e953b))) (q (q (w 0x116622c845d0b71 0x96c17783071115 0x14c27fac30b0106 0xae47274ff78906) (w 0x3fe618f84428573 0x30fe0998c3f1171 0x292a409c8130821 0x2d45e14ffb8a96)) (q (w 0x29860448a609787 0x2b327fec3b70f35 0x212a7ffc2e305b6 0x121624285d10a7a) (w 0x2982800c0bb0611 0x3acc6af4a61862a 0x13340244d5f94a2 0x233c29f88dc899b)))) (q (q (q (w 0x174c5244e1b9c36 0x400e32586490a96 0x27aa802c5a31e65 0xd0c38650078a82) (w 0xc12804c5570d52 0x26c0f5500b8652 0xcbc1358306a01b 0x404618b8a64a01f)) (q (w 0x3d2612c800f1e91 0x404e39783dd0ea9 0x405642c85ad0bed 0x25e280bc6df0e15) (w 0x4054650497984c6 0x231a80acc1b1536 0x10fc18a88e10776 0x1a1c68850198882))) (q (q (w 0x317618b8c5c9a23 0xb2280dc2370755 0x1572433c53f10ce 0x4076663870b0a1e) (w 0x407e47e81871429 0x20b2810ca0d1049 0x373a308c6130c22 0x65c80a4613952a)) (q (w 0x40960cb8ca0a047 0x1d02813c2711d15 0x912332c6650cc2 0x20ac1df83c10812) (w 0x15245c38a652053 0x18446b8843ea057 0x96c1da83b0a05b 0x1d62817c2f70886)))))))) (q (q (q (q (q (q (q (w 0x4cc4bf50318d36 0x118433f503393fa 0xcf41b6503588ce 0x40de27c85f886db) (w 0x183445a87a9168a 0x23fc0c39014a073 0x3c7c62f503b942e 0x40fe03b81d8a07b)) (q (w 0x3da2820c04301d1 0x25d27b4c0090026 0x1e40ea5043832e 0x411e3968754a08b) (w 0x60281fc42b207d 0x4840ea50498092 0x413608f8176a097 0x406a827c3151ed5))) (q (q (w 0xa4c1d8501b8476 0x25c64b88a42a0a3 0xc5c51289d91fe5 0x342e1e98d0a9fe7) (w 0x119c005846104f5 0x1eee3dd8136a0a7 0x41561e483591e29 0x415e3c58317192d)) (q (w 0x3f446cd812b1941 0x2e641cf5059812a 0x40463c790109733 0x5da82dcf330ea9) (w 0x85c45f505d8086 0x4ec42f505f842a 0xf743948754a0c3 0xeec2e98746a0c7)))) (q (q (q (w 0x122c33b50658f22 0x25ec1dd89f8a0cf 0x24042e988f2a0d3 0x41ae1db87a091e7) (w 0x3c00480131119 0x2f4c44a886ca0db 0x22560cf8894a0df 0x41c62f3812102f5)) (q (w 0x41ce2e8853d14f9 0x3c004801310d9 0x41de10a88f0a0eb 0x41e63c882151bbd) (w 0x22aa83dc60b1059 0x49c1ce507d833e 0x33e403780e8a0ff 0x66c3ce508182ce))) (q (q (w 0x4146828817ea107 0x1d4a841c1992105 0x233463d50858e52 0x1e7c81c882ca10f) (w 0x23c04a81e303ca 0x16d477485b6a113 0x1a3634683769dd3 0x1e7c305889d105a)) (q (w 0x78c0958c1b20b2 0x174c04a808f1dd2 0x22dc42787ad1146 0x19140f09036a0b3) (w 0x2d1482c860d1836 0x174c3d688b510c6 0x416610488eca06f 0x23b263bc2ad18ed))))) (q (q (q (q (w 0x183c616508b8c1e 0x42361718706985b 0x13760ca84dd0bf5 0x23aa847c2d51e91) (w 0x184c42d50918412 0x290a309cc2d0412 0x30b65228a3f0c8e 0x3d5a849c5d314f1)) (q (w 0x246447a809b0412 0x3c6a84ac99913d6 0xab452150978676 0x2bbc6e75099934e) (w 0x83445f4aef8c1e 0x1084517509b8412 0x3cd4491509d884a 0x427e11584529e6b))) (q (q (w 0x292a84acdcf2129 0x3aa449450a18f1a 0x268c1568a3e9d53 0x26a45548928a147) (w 0x429e2108dbea14b 0x33560a48cd51e29 0x42a612782530691 0x2302855c22b19d9)) (q (w 0x24326e8d09b1ba2 0x297a856c9950136 0x2c244d14a5f855a 0x42be0a48a0a9613) (w 0x23aa858c2091869 0x265a84acf57212a 0x3d9c80a4fa99f52 0x3e3c45f5015a046)))) (q (q (q (w 0x40543e68e230c1e 0x10a46fd50b39536 0x3c0048944a16b 0x152c53e50b78026) (w 0x41d65139074a173 0x42ee4d18fe71429 0x35f2507ca0f216d 0xce453a50b78796)) (q (w 0x42fe46b8f68a17b 0x7aa860c4252179 0xd1483a50c38112 0x3e3448b50c58672) (w 0x8a47244f8d91a2 0x33a479e50c7867e 0xf34127828f0536 0x43267ef83b099d3))) (q (q (w 0x234a865c3cd15d1 0xbda866c9eb011a 0x285446990cd0632 0x433e7f28e8aa19b) (w 0x31a868c76713ed 0xce422650d38742 0x107c78c50d58452 0x2de44278aa0a1af)) (q (w 0x8a46764aa1916e 0x29f429c8aa099db 0x108c20f8a0e9543 0x34d62138d34a1b3) (w 0x379a86dc5931ab5 0x43761d885cb006e 0x286a86fc53f14f9 0x108c86a50a5a14a)))))) (q (q (q (q (q (w 0x1c744a88c8ca1ab 0x19e438f47118e22 0x1d2433f46798ea6 0x19ec73b467f8b86) (w 0x19e4387867f0b7e 0x19fe38883ad1cda 0x1c3e1d385bf0d09 0x1c3c1d8867b0b95)) (q (w 0x1c6c3898c8d0ea6 0x113a33fc7110cfe 0x393a387c33b211a 0x3fec47147118682) (w 0x236a870c64d12a3 0x22446988c918ee 0x21ac54a87ab03d6 0x65c50d50e1a1c2))) (q (q (w 0x35ac2e450e39352 0x320e1148c829ad7 0x2322872ce3d1835 0x79c04488d3032e) (w 0x108c42e50e783d6 0x3b0c34d8f3ca1d3 0x237a761c3d106fa 0x2eca875c9f70a82)) (q (w 0x2ebc61c85c90b2a 0x2ce43378c37093e 0x268c5548a14a1db 0x1934471854b0112) (w 0x35aa3e7c7cf14f6 0x291253dc49f175e 0x29ea6b5c9a9055a 0x3ca45d54a7b8cde)))) (q (q (q (w 0x2eaa794ccf31916 0x43be4a38cf3006e 0x3c62813c24f204d 0x3c3c81e50f1882a) (w 0x317a81ec3d116fa 0x43261e88b7d2192 0x3cfe1e6824f1e7d 0x1722879c3fb089d)) (q (w 0x2479050f5893e 0x2e4a790c00f04b2 0x65c4f54b938f5a 0x7ac0f3809b215a) (w 0x27ac30788f0a15b 0x43e63448b92a1ef 0x2f7c87dc4631519 0xe041b350fd893e))) (q (q (w 0x44067118998a1ff 0x1cde5e08f070e6d 0x38125e0c22903ad 0x1a7e12683410d3e) (w 0x228c2a2854721b5 0x1eb47b08c1b1d3a 0x108c7a34f078d12 0x8dc73650db9f6a)) (q (w 0x31c00491038026 0x3ed4211800f04b2 0x4ec3b38daea20b 0x1ca47f283ad0cf2) (w 0x19e682a8d0306b2 0x303e01a85bf181d 0x1a8c73687130ea5 0x441484d510784e2))))) (q (q (q (q (w 0x10c2884c2031a6e 0x115416d91050cf2 0x441c5be82031a6e 0x30a43b390e48cf3) (w 0x442e2118960a20f 0x441c872910d9f6a 0x1d9c87050e58ece 0x89c22a8341067e)) (q (w 0x49c1a691070862 0x93413883b10756 0x43863b290e5049e 0x426c46b8fb51ed1) (w 0x3ed44b048d7841a 0x114422a82db1ed3 0x96c59a50e58406 0x23ec4758fe5055a))) (q (q (w 0xd3440451078862 0xcfc1d588db1192 0xb6c88390e504e2 0x114422a84050616) (w 0x43841018209041a 0xb7c1a450e18eca 0x89c874844c8693 0x441e218844ca1cb)) (q (w 0x14da7c6cfa91f19 0x43ee0418fa9a1f6 0x3ed461484231e31 0x42565e49094a21f) (w 0x293a888cfb51e31 0x441461450e1a1c2 0x4ec60c511396fa 0x445634d8e769833)))) (q (q (q (w 0xc2c3e387a3089d 0xab41068f6b1f1e 0x442c61447a3832e 0x1c742e24f6b9f6a) (w 0x2862885c1491e2a 0x265a859c5d32166 0x280c46889fd0f46 0x3dac6e8910b2166)) (q (w 0x1d943b3869f2156 0x1e8e87085cd222a 0x3ec4468c1491d3d 0x3a2c2118a2f0ba6) (w 0x17341138fb51852 0x425487683b09d3f 0x2a6c50387cd0292 0x3a7c6e882e92166))) (q (q (w 0x42ac2e69115204e 0x3dae3d190e10ed6 0x1714024856f19a9 0x15be0a48cd91982) (w 0x29447d8c5d31415 0x42ac887856f212b 0x409c7b5865d0ee2 0x43842e691150f46)) (q (w 0x1e8e8898e9e8adf 0x409c3d190d52221 0xe2467747a38eca 0x40ec8574e9fa152) (w 0x9e42d3804902fa 0x442474f8e8b0e72 0x2df43b2902705d2 0x38f42f485cd0eaa))))))) (q (q (q (q (q (q (w 0x43842b787a30ed6 0x34dc16d8fb69ed7 0x3dac7dbc22b19f6 0x43843d185cd0eaa) (w 0x12409183669ed7 0x171467181151862 0x281c0a48f1519b2 0x17343b58a510ba6)) (q (w 0x1246ee4123a04e 0x48c8704c3186ce 0x2282091cf6b0eca 0x32442e989f91a7e) (w 0x8244794ce3940e 0x49c07280db19c6 0xeb478a82790302 0x30641be8fe5070e))) (q (q (w 0x114422a82db0862 0x1e8e11587a30b9a 0x17140bd859b16d1 0x48a479c1491e2a) (w 0x43843b28f6b0f46 0x38f480a8a1a8247 0x3dcc88987a38ece 0x282c33c90e10b9a)) (q (w 0x49c5bc46798cfe 0x12461c817d1792 0x9e433d85a71122 0x442474f8e8b0e72) (w 0x1a843aa8b7d05d2 0x43842e68f731cee 0x444c7db86790ade 0x43842e68f730eaa)))) (q (q (q (w 0x89c0248cd48adf 0x15c413888d10936 0x33642e283b10b92 0x29442e98a0b0292) (w 0x7bc3ec42718b9a 0xcfc7a3899d055a 0x30a422a84050616 0x7be86a822b1f6a)) (q (w 0x7bc33cc8f32129 0x43842e682710456 0x30c2091c56f0246 0x17242e2849b022a) (w 0x282c0a48f1519b2 0x409c2e68a510ba6 0x19e4813910e83df 0x15bc09181ef0456))) (q (q (w 0x306a091d0e10b9a 0xe0464681ef8b9a 0x3b0c677833b21a6 0x444c62f91091c7a) (w 0x1cf43b2876b1e7e 0x3944745427196fa 0x58c646456f96fa 0x3a7c8648cb30cf3)) (q (w 0x9c43b2856f049e 0x317a138c12305d2 0xce4882843106fa 0x8ac67d8d37067e) (w 0x48c1748b7d04e2 0x19ee3448bba84e3 0x89c22a8341221d 0xdc08a8baa8cff))))) (q (q (q (q (w 0x3c542e485c50762 0x174c50388918292 0x38f45288c1b0b9a 0x1d943b5867f1ba2) (w 0x19fe091827105d2 0x23460a48bed21b9 0x1152479c03704f9 0x89c7da8cb31dca)) (q (w 0x37443b587ce96d3 0x1d94174867f16d2 0x2eee2e98a508f9f 0x22445b48dd11f1a) (w 0x2a6c3e687cf0b9a 0x9c4174867f0eca 0xcfc88342718246 0x3a2a33fc24f049a))) (q (q (w 0x31143e7cc5f1d82 0x3092448c22b1f6a 0x8ac3b288910cfe 0x9c6138812305d2) (w 0x436c21188091339 0x22461a68c29080a 0x2da61748c5f06b2 0x2fb6464880911b5)) (q (w 0x1f345f6820d2185 0xeac093834d1536 0x1154202828f0762 0x2da65b482271852) (w 0x115419f889118bd 0x224611382e91f6a 0xba462f835912c1 0x48c4488b6897db)))) (q (q (q (w 0x1c5c3aa427184e2 0x224662f85e511a2 0xba444887a31415 0x1e8e09182711ba2) (w 0x95419d8e71089d 0x317c3d1835912c2 0x238a448c12305d2 0x223c4488a4b0cf6)) (q (w 0x28f43d18a510f5a 0x22447147a38246 0xec40938b791123 0x934218844f051e) (w 0x9c46e887a3049e 0x115416d8bec8f47 0x8ac33f822b08a2 0x293c09182710f46))) (q (q (w 0x1d74091c3cf1252 0x48c2138cb884e3 0x1e8e12f8b348cff 0x1084468c33f20d9) (w 0x30d453388f496d3 0x30963af812297db 0x7940938bd907f1 0x26947ab8bed055a)) (q (w 0x1eac54d87cd1482 0x19fc1e787610fb2 0x9c6612812304e2 0x115447b842516d1) (w 0x80c104909b08a2 0xf3c33f812304e2 0x9c4729812284e3 0x48c3b48a4e8247)))))) (q (q (q (q (q (w 0x19fe1158c4484e3 0x41b2562cac505e9 0x3fec46f4b6991ee 0x23425eccfb114fa) (w 0x114422a8415082e 0x9c2468cc4b11ee 0x406a091c1230ec6 0x29f2138c46309e2)) (q (w 0x152c47e4c259d66 0x67c5914c31917e 0x238c85c8a4a9647 0x67c766901a9873) (w 0x406a625c1fb03fe 0x312e64d8c4b02a2 0x11546e0833f04b1 0x88c86a8fa11896))) (q (q (w 0x2840da81fc9973 0x406c13c81f099c7 0x37760a88cae83e3 0x38d671a815503fd) (w 0x39c6889828f19f5 0x3a7e0bf90510091 0x34dc67d8e710f71 0x11bc2398e9f0bd6)) (q (w 0x3b3480d83591666 0x17464d83ad0762 0x8840a081fb03fe 0x409c0248b128f73) (w 0x322c1b3837f08de 0x33841d68ecd2036 0x5040fd81ff00ba 0x6f23dcc7b90442)))) (q (q (q (w 0x2c4e64d8cb90ece 0x7fc02e8ce110d1 0x1ee47088b1303f6 0x5040fd81ff00ba) (w 0x1ee609182e90442 0xeca589c7651155 0x42342294c8b8e3a 0x1740de4cb98676)) (q (w 0x3a7e2bc8cba9ce3 0x298a760c1b11aed 0x67c0fd4a638846 0x1ee61e787b89d87) (w 0x27e2772c14b10d1 0x237a7b5c8e1011a 0x2cc10042c18582 0x3ede11081229f1b))) (q (q (w 0x372300c5090c01 0x1d746ac40dd804a 0x3dfe1748f7e9ab3 0x3bfa7fdc33f2189) (w 0x18dc5e64eff8022 0x148631985208c6f 0x3eaa5e6c6291f89 0x18bc8584fab8432)) (q (w 0x137631a84dc8c5f 0x25527d0c21b1f41 0xf2c778495588e2 0x476129811c9de3) (w 0x2a5a7a1c24f1e85 0x18b46214a978f1e 0x3f163548fee9887 0x3cfa25cc7870971))))) (q (q (q (q (w 0x1e1c33d4f3f8c8e 0x2dce7628b728cf7 0x3c4a34bc6610d2d 0x1c7bc4f138222) (w 0x3f061c18fc09ef3 0x3f3236ac6630da9 0x18e45864fcd8466 0x272e4e590208c73)) (q (w 0x187a530c20b14c1 0x8ac468461f8cc6 0x2b0e7628ac291a3 0x2b9a432c78910c9) (w 0x18c47be4ae78f22 0x18b6316880a961b 0x3002405c7911945 0x95467a4c018466))) (q (q (w 0x33d612a8fd89947 0x400a31dc63b1921 0xf4479e4c918c56 0x18a63148aee9e7b) (w 0x3942577c24d1c31 0x2df47ef4e1996fa 0x18ae3158d5e9ca3 0x1b6a6afc0112101)) (q (w 0x18c477446db9d8a 0x356e3328d5a8c63 0x2b4a00cc2310031 0x5477f4ee98442) (w 0x47610e811c9dff 0x395a621c7891885 0x18d47c746338c66 0x219e3c688668c6b)))) (q (q (q (w 0x2ee262ec78f18b9 0x1e2c64b4bb98f16 0x2e067628b80992f 0x18a267ac33d19e9) (w 0x58c6af46298412 0x395e1e38f189abf 0x3427bec5410a45 0xd0478c40d188ee)) (q (w 0x32d42288455082a 0x3e3c1e68e569f1f 0x1ee47db8cb50ed2 0x32cc20a8ee29f1f) (w 0x1ee4174845108aa 0x3b927c7cfb71f1e 0x37740fe81fb0142 0x48c7c7845107fa))) (q (q (w 0x21a21fecfb70f72 0x1da41fe4ee58366 0x3b721fec3cf0f72 0x29f454c8c310a96) (w 0x1d8c1fe47b99836 0x3d767ae8c1a9dbb 0x3c623dcc7610f71 0x3b8c22a4f8f867e)) (q (w 0x1f62771c4510842 0x26747a381410fde 0x1084212830b1dc6 0xff4091845108aa) (w 0x1d7c1e78edd1f6e 0xf1c3bd47ef87fa 0xff43ae87ee8ef7 0x30146278de68fdf)))))))))) (q (q (q (q (q (q (q (w 0x33847668b32980b 0x5540fd81ff00ba 0xd261a48452989f 0x7c276ec83d0c6d) (w 0x3bd45c94ee399c2 0x3f660c689029f6f 0x23fc04482051b9d 0x3f7e49288df142e)) (q (w 0x43c27f7c3cd1e31 0x107c2265003882e 0x240079102a02b 0x1054674825921a6) (w 0xb6c1e88b7d0e7a 0x93c14d8f3c99d3 0xe247e287529e7b 0x2842810c3d106fa))) (q (q (w 0x1f347ab503b8916 0x150c31b4f579536 0x116622c89c6a0a3 0x3c00982371c11) (w 0x3a524e3c2590012 0x174c4cb506d84d6 0x80c1158bd8a103 0x3f9474a508d949a)) (q (w 0x2d8c7ee509b84ea 0x2cf444550a984ea 0x42be3f7908d079e 0x25bc762906d1e19) (w 0x1124223908d0fde 0x21a2836d0af082a 0x3aec5b950b18276 0xea476690b09d77)))) (q (q (q (w 0x1e52858c3071d12 0x21a2362c3050d8a 0x309436280b51832 0x10c475d90b104e6) (w 0x1b1684d8b7305c6 0x281a263c4c70091 0x10c47df86c51776 0x89c5d68b7305c6)) (q (w 0x41b4445909b0456 0x1fbc85784470892 0x1142223d08d0406 0x400c193832d1cae) (w 0x105c7f746c5865a 0x1b145de845308aa 0x1b163f784471116 0x2eee193832d1cad))) (q (q (w 0x3c6c59283c708a1 0xc9c1968f1d0cce 0x29346e88bd89caf 0x11442188fc10282) (w 0x2f661998327079e 0x2f665ec83cf08a9 0x2f645dd90d708a1 0x3fba5ddc327065a)) (q (w 0x2ef422984550846 0x222c3628bd91776 0x3bf2362c4470fde 0x2ef47a84bbb816a) (w 0x2f66865888b066a 0xcec2298e8f1115 0x111c3628bd904aa 0x80c61c44478fde))))) (q (q (q (q (w 0x1b16528822b1f62 0x2c6a5eccf071479 0x3a246f14b1b8846 0x30e672b827508a6) (w 0x16046d784772091 0x30646ff871f0ece 0x11441c48359070e 0xf3c22a8333065a)) (q (w 0x19641e78455164e 0x222c3b286c51872 0x1b1622387ef0ed2 0x2cf45d68e731d75) (w 0xa546da4c39866a 0x108c7028ebb052b 0x222c19a8b3d1872 0x42a261cc7650ed2))) (q (q (w 0xf3c61c888b066a 0x111e3f784470d8a 0x3c62362c7ef12dd 0x118463e4c3984d6) (w 0x32a62418ca89bc7 0xf3c78a835d0d89 0x3c9461c4dff888e 0x5241d883551bfe)) (q (w 0x111c1e78f1506ba 0x41541748b269873 0xd347bb8928964f 0x240a6ffcf150442) (w 0x113c2028dff044e 0x222c4d48b2708aa 0x293c61c84470fde 0x2c9e3f7888a888f)))) (q (q (q (w 0x3faa223c3cf088d 0xc9c2274c39849e 0x1dbc50b4dff8846 0x39ce1e690269caf) (w 0x3a3e1e6832d1fb9 0x3aee70d81971865 0x373a65bc5cd196d 0x266447588c90112)) (q (w 0x1c2c1718b909ea3 0x41344b9188aa 0x8cc3e887f50fbe 0x197c3318e5c8003) (w 0xb341b782830002 0x2abc63b83f705f2 0x2bcc4408b05055a 0x9a60cb87c70f96))) (q (q (w 0x1f7e50b818711fd 0x34b27bbc3cd1871 0x1d8c2234d2d8afa 0x249c74e891e9f63) (w 0xab46284fc19246 0x118c05f85369fd7 0x2fe00584610022 0x317a7f7c9091241)) (q (w 0x1d428b4c9f993e 0x111c3ae86c480eb 0x8843bd8f188d8b 0x1b142238e871eee) (w 0x400e223875d1f62 0x400a3dcc7b9088d 0x174c5175003879e 0x2a3c50049439286)))))) (q (q (q (q (q (w 0x2143cf4a018ba6 0x7a4098812b0c22 0x17440c2862f1922 0x269c480892711c2) (w 0x28244ad89e1145a 0x174c5008a048c5f 0x1084227830b0c5e 0x8ac11387b91286)) (q (w 0x2b8c3e682032006 0x30e43c287a71536 0x3ec436284471d0e 0x174c502462f879e) (w 0x42044d347b99492 0x111c3ae862e9403 0x3ec47bb8f188c5f 0x1b143178b1d0ef6))) (q (q (w 0xcb422a462f888e 0x111c3ae862e9413 0x2a3e3ae8f188c5f 0x324658e877b1cf2) (w 0x3c6474383b51f6d 0x400e3078a189f6f 0x238411489010ec2 0x2b8c1018c1b0c4e)) (q (w 0x189c6bd50279536 0x3abc2198a9b15c6 0x3ec47bb90271f6e 0x291c22386c50406) (w 0x1b1464884470eba 0x96c5b24c91888e 0x17241d88fb78906 0x1734813c149079e)))) (q (q (q (w 0x2842824c8b710ea 0x29fc47c8fcb0ec2 0x3244824822b044e 0x2934223862f0406) (w 0xb245788632a093 0x4122578c18d0c1e 0x291a824c4470eba 0x21d4813506d8eba)) (q (w 0x39e450f8a2f116e 0x41b4824877b163a 0x1b143178c910b9a 0x3d3448c462f888e) (w 0x3d444864c919eca 0x1d747bb8de49cf3 0xcd46868ec51d5e 0x111c7d8862f164e))) (q (q (w 0x2c9e2128f888c5f 0x3c727a8c4d91305 0x1d743b1865d1eee 0x111c317875f0d8a) (w 0x3abc1e78e8a9e3b 0x1d8c362833504ea 0x111c3178f1d0eba 0x18be1068626888f)) (q (w 0x31a2362c33f0899 0x11946f14f1d8906 0x3e261358e889bc7 0x3e627d8c35f1e6d) (w 0xa4c13e4f998146 0x380410b8ab4a04f 0x2f664f28bd8956b 0x14d2700c21b1aed))))) (q (q (q (q (w 0x382a824c0af1daa 0x7fa44bcce1112e 0x42061018141156a 0x3b82846c20f1249) (w 0x2cb484041a18342 0x42be0a48e84a137 0x24a284dc2032135 0x2ac61e50b1841e)) (q (w 0x5242db8fc6987b 0x45467950b3824e 0x19945ec50b98766 0x21825ecc7ad1146) (w 0x236448f88971f42 0x2b46c550c391f2 0x27ec4718929218b 0x1eb444786fb0a7e))) (q (q (w 0x83c86190c98d12 0x2f641018215042e 0x222c22389c3062e 0x3bf60528efca1b7) (w 0x80c87c843b2191 0x30f2864c20f042e 0x432446c891f0282 0x270c5ec8217041e)) (q (w 0x21b25ecc44721b6 0x2f6452550c99f42 0x83c54890c297b3 0x80c3218215042e) (w 0x96c64550c3862e 0x28f445b887516ca 0x5242e285c90906 0x2f642e685d31f8e)))) (q (q (q (w 0x1d8c5ecca4b149e 0x436e22389be9917 0x7aa86ecdf31be1 0x14fc04d8ab30f8a) (w 0x52456d50e1862e 0x41860a0906095b7 0x43b64da89ab1e0d 0x409475e50f19372)) (q (w 0x2842881c991121e 0x44164cf891f204a 0x244648d89111e0d 0x441e4ca902513d5) (w 0x441448890e11542 0x3f1c88187610ba6 0x111c09381410292 0x2446645888b17b2))) (q (q (w 0x2eaa550c54720f5 0x357437d507b8eba 0x34fe0528d3e9abb 0xf041df86630cad) (w 0x157c2a28a5714b2 0x223c5598875152e 0x1eb445b90111032 0x40fa32bc689062e)) (q (w 0x3e0c02290e18c3a 0x244483d510381d6 0x24460068c8b17b2 0x5240f690371f8d) (w 0x412c2405109824e 0x440c2aa85510c3a 0x15460358011014a 0x1722825c60b18fd))))))) (q (q (q (w 0x1364825812718c2 0x178424189b1090e 0x26bc0f6853f0a4a 0x65c47685511076) (w 0x232c603890f0412 0x223c3e6883f0cf6 0x26cc3d68a9b10c6 0x26dc4da89b91322)) (q (w 0x121e101888b1356 0x245429f8a91123d 0x354c472891d0aa2 0xc5c10a820f1dc2) (w 0x121e101888b090e 0x121a41dc2031dc1 0x2f6422389110ec2 0x87c46544879916))) (q (q (w 0x111c3d6888f0cf6 0x111c49b888b1aee 0x408c550864c980f 0xc3de81370ba6) (w 0x2aa404a808f0f3e 0x2a6c81c88630f9a 0x4de0cb90250f5a 0xe3c603890f1d7a)) (q (w 0x24d44da89ab1116 0x111c49b80f51322 0x40fc85a81d68f7b 0x26dc02180450c3a) (w 0xaa1935a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252569993152190516990543462439),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,3033037474736217297269997036726999104165650446),(17,6937391252185562137352696987500616),(29,131955422773392),(35,7822338328240803946633),(58,71334740861516989502693515),(62,321265438430319699119964784956359499186314),(63,544755279439118145865691332752),(64,918845935957803149),(67,100949106390483070995275783),(95,932352336927637648),(98,927837191354318991),(99,1026919683100868776),(104,117112015798416),(105,932325396946477086),(110,114910240563337),(123,3936255768729775226597012765958295095372677149),(127,3568546647687428735825185226986654275631120416),(140,212523165492200682788326650029407069528578917757329434),(142,7121258451406152687760),(145,7121267458053705023535),(155,95792025170378600884739000618207815711984537634594834),(185,95),(199,117570471193471488694116358),(208,842273746370945181),(215,968376734960574611),(219,824246153117778006),(220,981886983952629915),(221,125903880405126),(226,6715331001493094449206),(247,977351494192562208),(248,69822624248208381566926986),(278,80273610948643),(283,873790146729820294),(284,873792345753075846),(285,873796743799586950),(286,124804368777350),(290,14905419600110310195234),(291,873791246241448070),(292,873793445264703622),(293,873797843311214726),(300,107214464712872),(303,2089335797133173826439968242941962),(306,1085481323139809415),(307,10846928735012546469894),(308,5821316506247402456388216608251918),(312,66196326490279354777616518),(317,8523413684433464967302),(318,1035923583082487942),(319,1035927981128999046),(320,1035927981531652230),(323,7302553858654636807934968194465862),(328,1053944579802652841),(330,70730757467960454830981289),(343,747805852612901954708832616486),(348,623997044324275582642374926505),(350,1053944579064430763),(351,1053944578930204810),(352,1089984369185382415),(356,1585329197416046624),(359,874050957662513207375844466702),(385,792729752825872427),(420,594282854833084683580800762000),(425,1378131176279400466),(432,837769598330101906),(433,1089973376620331187),(434,56826413423925238221193362),(435,1089973376486105234),(436,1089973376620322962),(438,72845455256526777952116878),(443,113652751997893262065729620),(450,139104396050625),(464,15369437304),(498,136904768684201),(510,9298028308491601166383),(513,6899906541816393212043),(526,68915893003520062491336849),(534,9334917296341418082460),(546,1085495067438088337),(547,1116998822741934174),(549,7933036814229268979851),(556,1540348726613663766),(557,262473514573395310948597170186),(566,14794739153262386675778),(578,4722758339472834953238),(579,2765619113909058361098835951269470760579506270),(582,106115489857593),(584,12027664488512367419398),(585,9187568539678377894089),(587,69823878752919380542677186),(595,73450914556265487358607560),(596,69521204589668203077222534),(597,69521130771167260737863874),(604,13577348635934797389872),(609,136903225057464),(611,8892123369431062618246),(614,1049431081818857606),(622,12765628834200420605963),(623,12175256455500821782538),(624,12175328513094859710474),(625,3724368744495445259213762556098501381221564482),(627,1058460275534569670),(631,1058466322915647623),(634,1053962173263995018),(641,873792346357121158),(656,12322906976431257542726),(680,344405636788765227344826750128653058842763),(687,111225640025577860217970735),(688,7969898751338625532049),(689,8855432564711244300430),(693,1522263958689046546),(694,1522266157712302098),(695,5111783787408652625982233968566452),(703,1089990970954121427),(704,981902380739747986),(705,1089990970819895442),(711,113652751997893262065467444),(712,9150404803113427607606),(724,9003002018649834406045),(733,8412692696942356586638),(750,9187505488733838868674),(752,1504264403250921486),(756,136904701452471),(762,856719797112265680849350508615),(766,133055739748507),(768,128657693171867),(776,15052993575241854238749),(777,3948013102772724670478),(780,8412710713539151020189),(782,9335079443521531822237),(783,33853944681719847509622818),(786,138553297944732),(787,12987016786332369551377),(788,4722776354418281652238),(789,871585959134056316423593713696),(790,34155548960833047976206358),(791,12987016786332369543185),(792,465523393786755840861655188370248951742470),(793,12765628834750780792858),(794,86441553675605619815735313),(795,12322888959833724805134),(796,26599578080272879938953242),(797,4722722293080878473238),(803,139104932995265),(807,9298244509316563935374),(809,23757373539),(810,23757406307),(811,21270102383926278005299457223217766432),(812,15705358563),(813,1062978720112394410),(814,16242262243),(818,1693423836756484184),(828,9187577533131589427351),(829,13577348635934461386769),(831,106115221495953),(833,127006881923177),(838,931043344366741602292701233225),(839,2454431560583041301546289728946210),(842,13282160193960348811304),(843,297137347494716228791800496162),(844,576512435524665424),(846,1085494517279621265),(847,9298244509318174482601),(855,1080992019110232232),(856,1117020816129196200),(857,9150666051479267508390),(866,7121289990348245041297),(869,932353985255563403),(870,1121528813870399654),(874,32947139713123221101887532),(875,936862535235256395),(877,623997044324478254521815269548),(881,1135039063399416012),(882,1135039063399415980),(883,1080994218401956011),(884,1135037413930541228),(894,9187577559523492823249),(896,130307833077937),(903,1085495066498629805),(904,9298280541963685470377),(907,134704335896755),(913,204517015191604),(917,8966135550450710519986),(922,1135043461982863572),(923,9150688575523980214422),(924,1135041812513849524),(925,1135043461982617780),(957,1139516820879220896),(959,134706416558269),(961,747785909949320968928634470447),(962,28455207006),(969,14351864145614343323654),(970,8486466158039661658246),(971,14499438098204019736582),(972,14647012050793696149510),(973,14315123789751604543522),(974,14942159955973048975366),(975,15089733908562725388294),(976,15089887040847405711394),(977,1427387905658387964943227540529507236644536330),(978,1508763056686546982),(979,3481969),(980,576512435524599840),(981,3547451),(982,27717009502),(983,1139516821147680944),(984,3186959),(987,3514641),(988,1117024663345430617),(989,14462634693044599930886),(990,1551071079980178542407118813893080700735579426093462454304),(992,3514653),(993,869290946491195534),(994,3383583),(998,3514655),(999,599232499111769452597506064552),(1000,14499591230488700059682),(1001,14794739135668052885538),(1002,269902968788123804504984715298),(1003,14499591248083033849922),(1004,28992077918),(1005,579421832554398342737652990090),(1006,411078048925814595148352666896638757109794),(1007,1089990967060324379),(1008,3350823),(1010,3383599),(1013,20335034462),(1015,869295341987151919),(1018,30225137972940911122120722),(1021,2580791),(1022,16624574910307145563291670),(1023,3547447),(1026,3350841),(1027,3383611),(1028,38689574254271261716135983),(1029,35738154893343),(1031,87421509361679),(1033,247606446115881701997610811420),(1035,80273610948675),(1037,968391031765778567),(1039,3547457),(1040,3187043),(1041,2028448957264014187361744988487686),(1042,247616118703174372530829410332),(1043,3318091),(1044,3318109),(1045,14942313105852063088706),(1046,15052993570294320398402),(1048,9187577558973266985127),(1049,80273610948709),(1050,262466865186225991416331452422),(1051,3023183),(1053,100615985512481),(1054,3481935),(1055,3514703),(1058,30226318708694410943070226),(1061,38688873246482259215908886),(1062,4219253764885110406635521900691482),(1063,3449175),(1064,3514711),(1066,3383643),(1067,2842911),(1068,3514715),(1070,68915893012521213693763723),(1071,711649014735487006),(1072,1035908187906162790),(1074,36574286111354382004453408),(1075,4169432585602442068000),(1076,133050705985670),(1078,1080944184179867760),(1081,932345738918355079),(1082,3449191),(1083,3481959),(1084,14462751814677760114728),(1087,3383659),(1088,3416427),(1089,3481963),(1091,11142297321521979711530),(1093,1425454),(1094,702641815480746012),(1096,1134986274088935439),(1097,103915594293390),(1098,716158662482206859),(1099,69519986919886462005698694),(1104,1116972981198831736),(1106,13872496542763753201752),(1107,8486326530506415587462),(1109,1053922586415644778),(1110,136355079839911),(1111,27808651491856696322809878),(1112,136905573966008),(1113,1040445877024571527),(1114,27918336094),(1115,28186771550),(1116,10551929453568162258970),(1117,4722762847470307696671),(1118,64685206127272410331078795),(1121,100949254004974105169363023),(1122,864786795631353905),(1126,2842959),(1128,869297544768921628),(1131,7121217923956435329055),(1139,5111781311226121239412233716981960),(1143,5111781311226121239412233448521809),(1145,1035937327380496551),(1155,62128581705807),(1156,747772005199160331514836926478),(1160,2765619113909058361094302294951449717486895136),(1173,1089950277815230479),(1175,819735405792378934),(1177,837749804301860922),(1179,864771402066083904),(1181,96718788228419618752167965),(1182,1085489020191482032),(1184,927821796849270862),(1185,9150548929847785488473),(1186,981864992377716826),(1187,1035943925054292115),(1188,64080595611984007657504902),(1190,21542994014),(1192,138554572406865),(1194,8486488679886492393677),(1196,626472622171585122908373622984),(1198,87971600752655),(1200,138550546104488),(1201,1504246261309063238),(1204,1630427866859126826),(1205,38884584370724171464149310769110007942),(1208,9150639005139001606187),(1209,1053963823470960778),(1212,38689426680315922522431502),(1214,1117010367546597430),(1217,232756908816962640674497576974),(1230,837768498281513018),(1240,8486466149785069477952),(1251,571997215260455925765106925736),(1253,65889888668765151050661916),(1256,70730683825120790760251596),(1258,8634058125577939419334),(1268,1040445877024710791),(1271,927840490828922958),(1279,14315123807345938333762),(1280,1117010367815032890),(1284,869295894897696928),(1287,981883686357368922),(1295,1035926881885814886),(1303,1116991675178483832),(1305,788217906391629963),(1309,869298093987987513),(1321,1094495120471548102),(1322,1639370194860736556),(1323,196819561537603),(1324,196819561537571),(1325,1026942225639678146),(1326,113813011112078),(1327,32340979549720044529565710),(1328,316941062212165265560269144081),(1329,1085473624679514269),(1330,4722789856972772868128),(1331,10551947470165694996502),(1332,932357836364963985),(1333,3449209),(1334,981886983818403975),(1335,1026940026482163906),(1336,8486484160886587252763),(1337,2892063),(1338,869298093987979409),(1339,4722789854223926706202),(1340,4722911482202540408888),(1341,74962256293718162583183510),(1342,576512435256164384),(1343,1080990364070625361),(1344,1080950781651853342),(1345,8486150848330982481935),(1346,100617260548153),(1347,74962256293719262832951494),(1348,972895730972352647),(1349,8523422700980246069390),(1350,68916778559838786648817806),(1351,139100301918376),(1352,38690090848697360352673840),(1353,8412670175645416308881),(1354,3547423),(1355,11806425149669892284448),(1356,1080983767806247005),(1357,28723642462),(1358,232746933813729620145547165710),(1359,8855139778499468304443),(1360,5131925047061783959144243833937984),(1361,101167351095319),(1362,1026938926232289415),(1363,1049465171377447046),(1364,10551947470165694996494),(1365,10551947473466041819150),(1366,1035947225669755014),(1367,11142315338119512449038),(1368,911162559004888571988586995760),(1369,1020099166546584232057572294688),(1370,7084337941660231131169),(1371,968374535870169230),(1372,11437526296992653131814),(1373,9298244509318241714380),(1374,936862535705477259),(1375,1135043461982617785),(1376,118211527385238),(1377,72846340956976084891861126),(1378,232747236229669978938445873166),(1379,837771247731761298),(1380,316932297315501115712523730970),(1381,1139543212648366288),(1382,1121528814205984944),(1383,136904768676024),(1384,136902151209136),(1385,118208238706830),(1386,1040455773166624934),(1387,720663361889157174),(1388,932341340871843994),(1389,824241754198818902),(1390,9297875165764312416302),(1391,6752269527285719269512),(1392,851267201528234014),(1393,3514721),(1394,28413151358205853526523936),(1395,28413151322177056440451101),(1396,1085473625417785504),(1397,599232499222458924788975255720),(1398,3449143),(1399,579412160262253579036209176718),(1400,34156102417216048789192733),(1401,3416379),(1402,232750863449850680044907839502),(1403,138548264124550),(1404,6862904954082770862138),(1405,76169447916704787734986908),(1406,2028448957264014187371642338213922),(1407,1040449725382910154),(1408,720663362091008147),(1409,8634058129426230091926),(1410,3481903),(1411,75264524642109965081100456),(1412,8855274904080005603375),(1413,120406322266246),(1414,827014676888993628745944915982),(1415,2547999),(1416,7896026205551691227270),(1417,1094454983061979242),(1418,3547439),(1419,69823804979453883109982342),(1420,792729753295634571),(1421,869290946961080477),(1422,1139516820342284448),(1423,1040432131183337622),(1424,136905573982392),(1425,932333094467510411),(1426,69823878667341090608521391),(1427,1139516820207960209),(1428,932341891634380959),(1429,87971601817747),(1430,102815075917971),(1431,1139547611231617208),(1432,986391133402873998),(1433,7932924192900087103622),(1434,4722789847626051567654),(1435,788217356300238987),(1436,14430003350),(1437,932341340804694166),(1438,1085473625686343855),(1439,986406526632845459),(1440,3383631),(1441,1139543212782157992),(1442,3416411),(1443,136350046101534),(1444,1135013220848631854),(1445,1139547611231748312),(1446,2744607),(1447,136351656714294),(1448,1139543209829310624),(1449,1044962120432017583),(1450,62871780463815627174445190),(1451,1035945575462789254),(1452,1040432130981970062),(1453,8296213655892576140887563882840074),(1454,1134992872366907451),(1455,8486340029205837258813),(1456,1089973374874558525),(1457,15503745190),(1458,13208413754460270542886),(1459,7933036814230610911367),(1460,810742502202245148),(1461,66196252509633430609363084),(1462,136354877939814),(1463,9334975834338937225364),(1464,14430150803),(1465,9150670557827942449320),(1466,134702658117778),(1467,869295345141883022),(1468,4722789838828884639758),(1469,16644964481),(1470,16711983288),(1471,136354811551958),(1472,8892326058356624605360),(1473,8855414550312466382990),(1474,11585037196439035699226),(1475,96718788228417968880746513),(1476,6494024117452704669832),(1477,76171219020309195453202601),(1478,87421711761558),(1479,64987400504012844940984455),(1480,5111763970090420414582973640474780),(1481,4722911475605470642232),(1482,113812742193233),(1483,1135037413930401964),(1484,16624574905800796888285198),(1485,869295895300432032),(1486,2028404384168011861222355525255174),(1487,6862832853051513225232),(1488,11142315338119445266446),(1489,977373487780929670),(1490,828762946816860199),(1491,936862532081139847),(1492,8633913992245169733770),(1493,599232499111764944048062873734),(1494,76171218835662161023672476),(1495,125908511481958),(1496,1085473625619234989),(1497,8892357580805304344770),(1498,720663362090942603),(1499,932333094467453063),(1500,96718529974000387191210001),(1501,8671005660219421614219),(1502,106115020226720),(1503,7084261359569871495198),(1504,66498041368780108440174737),(1505,932341341543014539),(1506,13355929156954310008879),(1507,58336906516558436010918024),(1508,927828394320977935),(1509,132506722107441),(1510,1558295504352665629),(1511,932333094467485742),(1512,7416487435123968778406),(1513,1080959577744744497),(1514,1080943079768596527),(1515,1396207697464320022),(1516,5111781310923741998835121844592734),(1517,111225898279992691517685777),(1518,972895730905194646),(1519,1040449725315760270),(1520,114363102093451),(1521,8412710712439907877058),(1522,8929210533806894891142),(1523,118211594494102),(1524,74962293209726508034818248),(1525,1572928),(1526,708167594684214036332414230550),(1527,932356186828955783),(1528,1026942225236975816),(1529,5111783787408652626005325860470984),(1530,136903694680169),(1531,7969961822627082592394),(1532,1121515066820534441),(1533,1058442130840731787),(1534,1914089222441615402),(1535,128107534688406),(1536,2028404386284037923462673126735878),(1537,58337054090517623562469515),(1538,4665494015684523987948788457373846),(1540,66498041301227763498385548),(1541,106115221528736),(1542,16913006721),(1543,119310837670039),(1544,932353984919879819),(1545,1094495120471548054),(1546,1058466322915647686),(1547,136905573990569),(1548,101167352160403),(1549,576512435524665376),(1550,4722789871818260496410),(1551,136128068501605072126751667837006543773702),(1552,127007620407462),(1553,1292566082363932698),(1554,76169927342868727736238112),(1555,1121528813870252208),(1556,106115490054301),(1557,2028466291749516060052333485178886),(1558,1053948423730757738),(1559,76171219020335037466517712),(1560,1080949682140225564),(1561,38688873214930670927953942),(1562,86441664356061815668711446),(1563,1040449725517127830),(1564,8929061902373466005673),(1565,936862535235395729),(1566,96217938968721),(1567,26296202859679909463449626),(1568,1657386792527921231),(1569,1585333594590093344),(1570,869295894494970001),(1571,1035925232752582790),(1572,1139516820946149533),(1573,601697498784172188944473235594),(1574,6789122477538799657095),(1575,968375087236645023),(1576,4722789853673566847002),(1577,4722789852024635015190),(1578,70428415467721786926940354),(1579,1121530463204868279),(1580,114363102478471),(1581,106114684551225),(1582,13577312604387052888111),(1583,8486331036855090659496),(1585,12802616899589953421344),(1586,9187573055923462799573),(1587,35364769950886800243834932),(1588,13208413754460270772294),(1589,824256049930616982),(1590,1121523315976634537),(1591,70126220951341723301773506),(1592,1121530463808970968),(1593,936862535235461255),(1594,15200693629172195131424),(1595,94904624852840169098043423),(1596,1080992019110232231),(1597,12765561280205473407007),(1598,118211594469559),(1599,500915750973232424705161973518060919259202),(1600,11437373169657520209951),(1601,106114483200145),(1602,1040450275608510671),(1603,1121528814205984976),(1604,10551893412126692425745),(1605,5030631862444605782028022495256670),(1606,1121530462130938039),(1607,1058442130840871051),(1608,981871590654828571),(1609,23287824478),(1610,119861331779735),(1611,4464535439940503601184),(1612,128106460790951),(1613,1094475876803010707),(1614,100615380738099),(1615,8486331036855090684078),(1616,4722789838828884672534),(1617,75264524556531677361733805),(1618,69521130771167260804972683),(1619,4746653365566915466453483746033858),(1620,118761684787223),(1621,7158129430352400441490),(1622,2271889873848535090615370251567138),(1623,720663361621205127),(1624,127008760782983),(1625,72542670448848202592682128),(1626,1085473625619144864),(1627,118207567044691),(1628,1085495066498539680),(1629,118211594018951),(1630,118761685926047),(1631,8929206035155875692742),(1632,1085494518957662409),(1633,1085473625686147217),(1634,9187573052624927908041),(1635,132506990485680),(1636,118761685827767),(1637,12322848430735546228806),(1638,67963555842068352477073370509482319890),(1639,846853144571350802404473471046),(1640,62871706699349633019265160),(1641,1089999768255258822),(1642,65289927314005958895829128),(1643,1135043460975173737),(1644,1040450275608289415),(1645,9335137988668561154249),(1646,15200693613226860347424),(1647,7748434238013682401427),(1648,828762947488833683),(1649,986376289995858059),(1650,9298244509318174679241),(1651,118761684885527),(1652,76171513983568989845381297),(1653,11806749443478283321376),(1654,1085473625417687185),(1655,1121502422705299632),(1656,8560329705972183711912),(1657,8929061901822569136274),(1658,9187564032778806075537),(1659,1121523315976560841),(1660,1121521666105114818),(1661,136902151110816),(1662,136904768684225),(1663,1139547610493149365),(1664,1612416766616059942),(1665,1121529912375042229),(1666,133057013751825),(1667,1121523865061089449),(1668,9335174030111171870889),(1669,7969817691493806293137),(1670,9335169526511208620205),(1671,2596381189803451020675567996854303),(1672,132502963167313),(1673,136905573990583),(1674,53199119357155448965939336),(1675,869297544769175725),(1676,13097638680886774136866),(1677,932332544577454225),(1678,76473745663680668939780273),(1679,1044962122311327951),(1680,932333094467485841),(1681,932356186828841099),(1682,9187564044322335940742),(1683,6936754980772325261457),(1684,69521204585161304848138388),(1685,936862535503929483),(1686,8966158069548157690003),(1687,123616834470152191827386402),(1688,10551929453568162258958),(1689,109415461452963107158966287),(1690,1139516820946133137),(1691,1121502422705299616),(1692,1026942225639629000),(1693,38689094629935189449990173),(1694,8855486620551492485288),(1695,1058460275534078091),(1696,972895731106373779),(1697,1094493471136735379),(1698,1085495067505434827),(1699,5111783787106199801156788100366530),(1700,1094493471136465043),(1701,136354006221005),(1702,12617969311018801094687),(1703,86441553801713007995387935),(1704,1117020815256895700),(1705,105563720646689),(1706,851282596369686674),(1707,9298244509318241714379),(1708,133606837706953),(1709,7626502960196928499227356578775106),(1710,316946806048807617728801538080),(1711,616563056342517055309944569995),(1712,576949579437753854169768378502),(1713,7379494858986439647366),(1714,73148055835488931839885447),(1715,1040450275608486035),(1716,1040449725315375251),(1717,1135035761440448555),(1718,136904701575337),(1719,8744783628215627874498),(1720,1012671525831125987456742391842),(1721,316949224232488240312916312096),(1722,5903674262249538740366),(1723,824246703410593939),(1724,58337349238422802915295372),(1725,1089968428347293712),(1726,1139547609419415733),(1727,4722789854223926640666),(1728,596757225045801650684908077250),(1729,1121523865061171369),(1730,1135041812513890484),(1731,76171514204269013099806900),(1732,1121523863249158325),(1733,100616052662414),(1734,932333094467453073),(1735,104575551798932480008347677),(1736,116009685147786),(1737,8412683685340961161351),(1738,1085481323206942862),(1739,123615100291544634567647238),(1740,117269494144196338226946082),(1741,122407096840658888262115334),(1742,1639371844329545772),(1743,122105197422654854925770786),(1744,106114684625056),(1745,15772074038),(1746,1085463728873414798),(1747,1085463729074946190),(1748,120407194755214),(1749,1139547611231748280),(1750,932356186829086859),(1751,981904030141407378),(1752,8486322025257252274310),(1753,71032878224384719387189382),(1754,8633913992795529773222),(1755,1490998),(1756,1139539360129310858),(1757,1085463728604979342),(1758,70730204160228680669446282),(1759,106115490029728),(1760,869295895300268189),(1761,932341891634348177),(1762,8117414157133615882380),(1763,1049465169229701254),(1764,7969961801734012715143),(1765,869295894964723857),(1766,1085497266528559277),(1767,10551947455322220896270),(1768,86871888756769),(1769,968388282986668167),(1770,8412584591307564245127),(1771,564559297937638673671957897362),(1772,873796744135131270),(1773,579413066993516285054074077322),(1774,824246703410520199),(1775,38689094508320405579890717),(1776,8633913992245169840270),(1777,14430003383),(1778,8412526042313250930856),(1779,8486470663288824971398),(1780,16616688737389691836617105506075492358),(1781,1040432681274695830),(1782,73146875099735434166681735),(1783,788217906391597191),(1784,7158124910807975280774),(1785,113812541137055),(1786,96218006151303),(1787,120407261962387),(1788,810742502202261534),(1789,864790096045736000),(1790,72844938756707061037490322),(1791,869295894897729693),(1792,6752224489640446550161),(1793,1135037413930442924),(1794,9298244509318241452204),(1795,72844938756707060769087634),(1796,8523413693231168536710),(1797,824250002012627091),(1798,1094503917571063974),(1799,1139547609419653289),(1800,10671497351),(1801,995415378779332754),(1802,6862977020473640075402),(1803,968370137823658119),(1804,623997044361407791257462669479),(1805,131955220938833),(1806,138548934844507),(1807,824254950485901447),(1808,9150634525731381903510),(1809,837755298839748666),(1810,9335137971074227364009),(1811,69520060742900351029821599),(1812,1523770),(1813,27381252195),(1814,968361891486474387),(1815,73450730012249808406995078),(1816,7932924197847889428614),(1817,968374537145409671),(1818,7932924198398517723281),(1819,968383331963191431),(1820,510083890325488161882828259462),(1821,4178656753193337445729113929236614),(1822,138553096110173),(1823,869297544769216672),(1824,2028466291749516073564784185065478),(1825,6789199049178630766740),(1826,1121523863517569184),(1827,752189109372567687),(1828,1121502421899878560),(1829,1040428282691043463),(1830,96768768532615),(1831,9298280541963685331113),(1832,623997044361407791257462661287),(1833,16979836958),(1834,9335174027362191507637),(1835,16241877082),(1836,8892357580805304238225),(1837,4908912642396202648349303235002568),(1838,13355929156955920621615),(1839,1121523315976298665),(1840,224308224491572),(1841,8043694749126906568850),(1842,1058466322915647630),(1843,9187347846252058771629),(1844,38884584378153020884084269259488247942),(1845,16913465473),(1846,1121502422369714342),(1847,118761685573767),(1848,8043618171440365453455),(1849,8929264569304701395113),(1850,851277098341736614),(1851,1121523865061171383),(1852,5801308944722386652897029327806496),(1853,7084378487251889446976),(1854,6752314571529672384654),(1855,70428415436174596618125454),(1856,1103483076057931942),(1857,9039854957905986379926),(1858,6752183951195412414550),(1859,1139516820946280621),(1860,96768768655499),(1861,8929061902373466046630),(1862,15771877406),(1863,8523269566496677159081),(1864,824245603361538078),(1865,8892199937224012447774),(1866,8929075413172348158118),(1867,128104850071694),(1868,12322888959833657434129),(1869,8634058125027780444298),(1870,4464634545523806421080),(1871,1094495120403849351),(1872,75263159416390583873413256),(1873,1582191371073917348503010435743750),(1874,1080977172481056822),(1875,7969822201690503487624),(1876,138549069578273),(1877,9187564045974489211056),(1878,1139516820946329776),(1879,1139516820879220912),(1880,626466575771387920914379538600),(1881,138552290705489),(1882,927827294809628700),(1883,8744810635517526139046),(1884,869298094457921712),(1885,39881018406491248729342502866801385494),(1886,139101106552896),(1887,27381284963),(1888,986388934446801043),(1889,720663362091008139),(1890,16175112368),(1891,1135033563759697991),(1892,8523413690482456576143),(1893,614091105974070521880817033383),(1894,101167351849095),(1895,824246703410618515),(1896,75264635363083714307678375),(1897,1094475325906346131),(1898,4746653365566915461945481910894726),(1899,75264635363083714307678358),(1900,7158129430351393734795),(1901,16242204843),(1902,15680196381248863199246),(1903,936862535235526801),(1904,100616052662426),(1905,69822624248208381634142346),(1906,8929066392227318743174),(1907,1085481323139948679),(1908,118210453299342),(1909,58639691477383589835980938),(1910,58639654547857848767987850),(1911,318540520065172189792365734151937308483598),(1912,1121523862846480534),(1913,106115490054177),(1914,1117025763930808425),(1915,4624869764775942602002249773301894),(1916,8412584591307564245134),(1917,16309026880),(1918,8671005660219421368459),(1919,107214665932886),(1920,911198831244116019300633542704),(1921,104576031423285595711594522),(1922,13355924648408021327914),(1923,2596448044912875760095877795430432),(1924,62871780364736984255660168),(1925,74961997935707891241967775),(1926,68915893012529460567990440),(1927,9187564022332975931565),(1928,16242204859),(1929,69520023853914703256576147),(1930,118209849516210),(1931,225322920576877649162462814222),(1932,133052987965608),(1933,124806650757288),(1934,13208765039629923311714),(1935,8412557571359201657000),(1936,1026919682631073959),(1937,8412526040113757872262),(1938,869297544769167533),(1939,1135041812513841332),(1940,4908912639373555927299068930474130),(1941,842273747646005278),(1942,896317493198766215),(1943,68915671629080378624761991),(1944,18777373889420711876228171802628988962),(1945,9298262511619103187123),(1946,8855148803289835233310),(1947,968375087236792467),(1948,1040432681274720431),(1949,69823878640316744065187990),(1950,76171514204247570341306537),(1951,9187568552321285021865),(1952,9298280542513306992820),(1953,9298280542513239957673),(1954,1121521114201645228),(1955,1053941280395296874),(1956,1026919682631098536),(1957,8486430115490425069607),(1958,981870484633411611),(1959,1982659),(1960,2170450587824128617949406171578382),(1961,101167352037511),(1962,8633913996085943459883),(1963,539789009958180624066190499854),(1964,544987238133006368),(1965,1135043461982658745),(1966,73148055569733119357157408),(1967,68915413320611903751454753),(1968,544987237864570912),(1969,70729023428980979902242951),(1970,711654509138894875),(1971,6862891406993494630427),(1972,1135013220513546397),(1973,9150512881256066572303),(1974,96718788444595699669393440),(1975,106115490054303),(1976,11437247068317056942099),(1977,1121523315305357481),(1978,5111707026057354508643886771110033),(1979,8929093428670369226921),(1980,7969934784534362185875),(1981,16711983320),(1982,12322848423038628798478),(1983,1080969473349263407),(1984,747786514375139103323181146126),(1985,4868293345967603203088656224075916),(1986,869298093920878737),(1987,1085463728873529489),(1988,824255500577480843),(1989,8744693534779314937998),(1990,932332544376094859),(1991,8929093425371431665809),(1992,112736502093620529255030818),(1993,114363102445583),(1994,1040445877024596103),(1995,788217906391629969),(1996,1058442681200550027),(1997,932341891634380939),(1998,8523413693231168536719),(1999,70729798237268071574225031),(2000,87421711687819),(2001,986402681496150155),(2002,16616688732437931716369072554770653190),(2003,1121530463808970936),(2004,8412692695292820635790),(2005,87421711704206),(2006,3383424),(2007,576496490458316832),(2008,1094492919300546707),(2009,96768768655375),(2010,12953493661),(2011,13208765064919227703399),(2012,1121529912375124149),(2013,1121502422235340957),(2014,117570471175457090184601610),(2015,1085473625216540847),(2016,614090803520939400525949632542),(2017,1049465169229701263),(2018,75264524651099022461124785),(2019,1753174),(2020,106114684625055),(2021,4722789871267766075421),(2022,247607957310063223079140941863),(2023,626472924550663518751311913154),(2024,122406174417886809864421391),(2025,1139543212648169648),(2026,1292559484488859662),(2027,3539072),(2028,1134992874111721499),(2029,11585037196439035723823),(2030,8523269561548874842287),(2031,86447125308449252069998639),(2032,626472924366146514227314466984),(2033,828762948696719399),(2034,103916131229862),(2035,86441553765684210439553055),(2036,109411771653779054783848495),(2037,38689574254270711356317722),(2038,65591900280287259140407436),(2039,747786512751789650465547075598),(2040,1089968428348186736),(2041,4867939252799351648780355394158598),(2042,3288653839),(2043,936862535503691847),(2044,96718788228417968478093329),(2045,869293696008462448),(2046,960671696029278924051612762146),(2047,1121528813870096557),(2048,932341341542989959),(2049,1117012562409136157),(2050,9298262516566905512115),(2051,981897974504890385),(2052,1121528812259319953),(2053,788225053955334286),(2054,86441664446142054620454934),(2055,824254950418817166),(2056,4169387534761486311456),(2057,139104932790453),(2058,7121271974300937879709),(2059,1139543210835968173),(2060,6490985146439458115534816635379744),(2061,7158165463545855164550),(2062,8892393614549924053136),(2063,8855419025868774957083),(2064,75264524470952838343073969),(2065,316941063208429079121145102367),(2066,38689094625413994817773590),(2067,1035923583015133318),(2068,164713282643592123120496317047152742703138),(2069,16070165170858910959921888795082789625953285091625541593989137),(2070,239464121622724994253444375838036232366468323587915805),(2071,53175245572228331539964286925090848782),(2072,1121528813870317752),(2073,8043744286519219970071),(2074,15571148995),(2075,1427412406487388534725992931516859474868690959),(2076,4722789871267564748826),(2077,8486484108109022879815),(2078,616566985831122729758635704488),(2079,76472675437228434505547921),(2080,6494015110253449953420),(2081,6863008500583537827867),(2082,66498483964537087903039633),(2083,1139547609419653304),(2084,38884584370724171501186922900899315846),(2086,6789217058629136597128),(2087,264946673867810079443064709137),(2088,100949475365900790123339790),(2089,127006680727726),(2090,133605092679861),(2091,36574175430877293685628960),(2092,864776894657339423),(2093,623997043402050974995499638963),(2094,6789163015433138372753),(2095,85771571175457),(2096,824241754198818846),(2097,136905506881717),(2098,13872496536164938293303),(2099,13208332681419566997542),(2100,9150512902143969075257),(2101,1012665177679264895597375979554),(2102,16980508784),(2103,39880369406529993249254890604539158577),(2104,9187437916593795080342),(2105,4722789869068676046880),(2106,1080962878159519856),(2107,927827290380312609),(2108,423374103060545565),(2109,626467179976043310095843606662),(2110,70728027219221609805037674),(2111,1396198901371297830),(2112,7084373979254215557153),(2113,122407096840672632358789126),(2114,1121529913448792245),(2115,12359732910583863271455),(2116,11693128263868441511412161149334610869874262687759),(2117,864776896603971648),(2118,133051510693921),(2119,1026919682966642856),(2120,837755296490463263),(2121,4722911482202540400696),(2122,138555109851225),(2123,8892353066758370107560),(2124,9150639005135377129515),(2125,7084391998051845398561),(2126,9335169500120178032760),(2127,106115489988753),(2128,16913399937),(2129,8855491099955487432747),(2130,86447494243346119557120014),(2131,139101174407328),(2132,1040432681274704047),(2133,132504104665233),(2134,47524322924691855586246767918727815190),(2135,7932924190700526944342),(2136,138549068832801),(2137,12618397188168578957382),(2139,1139547609419407541),(2140,8929174493463661822102),(2141,5801363423756554586020167551287327),(2142,869298093786652817),(2143,810742502202146832),(2144,1139516820207952017),(2145,2564834813437034856389896583550054982960406561),(2146,932345738918355089),(2147,1121502421430018193),(2148,72541415948638605697663088),(2149,1085473625350676640),(2150,747788327321254800621033611302),(2151,8929075414271926919334),(2152,14698528846),(2153,6789212565475876470904),(2154,869295894763380881),(2155,8929093430318898413725),(2156,8043649714780571410522),(2157,9150675032283665907776),(2158,62568368241635472765436038),(2159,4722875441310490812448),(2160,5132014190835235847306773620015249),(2161,1135026965347295259),(2162,68915892990005414580166795),(2163,5801308944721869864786460504481814),(2164,8412584596254762442891),(2165,133054732566609),(2166,3894539593125353250173881888014368),(2167,599232500034174211926862971030),(2168,4665429616505060632225841207050272),(2169,869297544769200304),(2170,1040450275608486038),(2171,981897978934173774),(2172,38690090848697360352739384),(2173,8412692695292820635663),(2174,69823878775441777262977166),(2175,1103514962096447634),(2176,981886983817895994),(2178,4665494006917892983032106361028630),(2179,4422075381112023131038133562630166),(2180,214027325366496255488117271801274596170683138290475034),(2182,1135013221654397085),(2184,1089977224239841437),(2186,9187564043225643098295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c03b842b03a5 0x2a840bb83c907a6 0x4ec10488ed0236 0x80c6bb8d53121e) (w 0x26dc4dc89370f7a 0x121c6458bd9088e 0x198c2eb8f068f7b 0x151c2af8a570cae)) (q (w 0x22dc548888f10ea 0x157e34483170f5a 0x195e08d822502ed 0x2aca550c55f1115) (w 0xc5c7008a7f0f5a 0x301c09b891e980f 0x28744e9894b071e 0x4de50880f5133e))) (q (q (w 0x1d8409b8b5f2021 0x322c5ec8aa110c2 0x4de44587bd090e 0x223400b8d1b1281) (w 0x10a40094aa190be 0x301e30e903f03ae 0x195c08d8043008a 0x354c48e88e50276)) (q (w 0xed455080151aee 0x80c5488b930a7e 0x2a8654886430d12 0x318642f906103f5) (w 0x31846bb8aa1123d 0x80c10a8217041e 0x121c3de8317026e 0x4de4458bd9088e)))) (q (q (q (w 0x18f437a86b718fd 0x175c34485fb0bee 0x52483d44878bb2 0x26e487685d31f8e) (w 0x17147e346b7801a 0x43b43dec5cd0ba6 0x1adc49b810b0226 0x80c6c546b79372)) (q (w 0x442483d4aa180ba 0x1f3449a89b51356 0x26cc4dc888b1536 0x243c10488ed0356) (w 0x1adc0c1800d1542 0x195c0218f1298ff 0x346e0858e7b0372 0x69c73dd059121d))) (q (q (w 0x346c4654f138362 0x2e4c44783b50cf6 0x44c3de8f130f5a 0x1adc63f89370216) (w 0x1ade44589b90d12 0x14e429f8be113e1 0x311c81380ec98ff 0x44408588a681db)) (q (w 0x4dc35b855f10c2 0x222c2238bd91916 0x6dc599455f9222 0x3fdc85949118362) (w 0x14e429f8851122a 0x50448f8a911536 0xc5c83d805d00ca 0x1adc2af820f1116))))) (q (q (q (q (w 0x342238bd91916 0x430c4454b33826e 0x1adc2af8b331a37 0x111c6458bd9026e) (w 0xbdc5d283f49667 0x14fc58a87ab173e 0x2a443ec83b5086e 0x83c10b831721f2)) (q (w 0x67447c4ba58106 0x60c0ff8ba510c2 0x83c83082150406 0x17dc2c5845a974b) (w 0x69c48c4f138bf2 0xab4789885f11ca 0x151c42c8d7f0556 0x10dc320853f0a8a))) (q (q (w 0x3f0487c8a911536 0x2e9448f890d1236 0xc5c0c18d1b1666 0x157c10782151116) (w 0x2f6464581370d6e 0x2f548154137888e 0x2a643058fa111ba 0x254c7b08c1b09fe)) (q (w 0x1eb440c8a2513b2 0x41e447e455f942a 0x2b5c0a0906f0432 0x157a35bc38f0ba6) (w 0x26f444586b70ec2 0x1ade00689a3088e 0x3ec2048ff30f45 0x428c63b83f706de)))) (q (q (q (w 0x28944ec8953147e 0x268c0cb87d90f56 0x2a6411285508f47 0x1e8c69f85391eb2) (w 0x18d44fa809511ba 0x285485d90251556 0x268c51389bd1116 0x154654d87cd0096)) (q (w 0x102c83c82ed1afd 0x154231ac8fd03d2 0x111c35b89230ec2 0x4dc51b8c8b17b2) (w 0x10fc1ba8d9e8aa3 0x102c83c81c31056 0x23f454c85d70bb2 0x27644a9819f0abe))) (q (q (w 0x1eb43df8819144a 0x70e0c18a152072 0x248c650812720f5 0x268c4de888b0386) (w 0x248a0e1c183001a 0x70c0da81ab0c6a 0x26f44458a9b0f9a 0x2f642a881831346)) (q (w 0x70e6458137088e 0x1ef21bac2191aed 0x2a645e68c1b0aca 0x268c0a5837511fa) (w 0xdd650a8a9b10b2 0x159484487bd0d19 0x20d463d85fb0c16 0x40e43d1889d0d6a)))))) (q (q (q (q (q (w 0x49c04a808f1fa2 0x42ec8128aab032e 0x26f450a83751246 0x268c51289d912a6) (w 0x1f343d688a301ea 0x111c3b08a9b10b2 0x67454c437590da 0x11a434645518362)) (q (w 0x1e4c44e88430a9a 0x26c04a808f1fa2 0x154449181e90112 0x306c45187cd09fe) (w 0x254c3d68a9b1ec2 0x1ef40c180f513b2 0x21b41ba810b0226 0x322c4458bd90386))) (q (q (w 0x43220e1c137146e 0x23f446e89231d9e 0x80c10a8217041e 0x111c09b89bd0386) (w 0x2c40a08200826f 0x43dc60d41c3826e 0x1ec44ff4375a1be 0x189c04f85470c16)) (q (w 0x218c86f8f611836 0x121c78e45518f5a 0x1ef47e385650b92 0x40e42a885cd0ba6) (w 0x2aa40cb81270036 0x26444da89ab204a 0x21643e687ad111e 0x121e45b88751536)))) (q (q (q (w 0x157e2e48fb719e5 0x26e448784871d79 0x41e447c46358096 0xc1412d830b16ca) (w 0x14d403384830612 0xdd488080b50a66 0x14e460d88b710ea 0xb4c25c43759ec2)) (q (w 0x20b469787a114ca 0x3a741e083bf0b26 0x1a2452b8a5921f2 0x199445b8875111e) (w 0x4412346c7ad1146 0x284455485510036 0x1a344e9899f123e 0x306c33285450a8e))) (q (q (w 0x1f343d688a31ec2 0x3e442c745519536 0x10fc22183790d6f 0x197c1d883b50e86) (w 0x29645b28c6904b6 0x101c1fa43798d12 0x1e4c55980fb1a5e 0x17dc4ff882d0c7a)) (q (w 0x2aa40cb801b2072 0x267c48f8a11220a 0xde44a589d3143a 0x1ef42e485650906) (w 0x175c2ec8fc70292 0x12c2a885cd0ba6 0x1f343d688a31032 0x1f643d58a9b10b2))))) (q (q (q (q (w 0x1d843d1c8b710ea 0x1d8c17484470c6a 0x70e09b8bd90386 0xdd6223837521e1) (w 0x23b44d98c931799 0x21d41bc46359322 0x1eb445b88191146 0x29fc07b864a86f3)) (q (w 0x23e4508821f0c1e 0xde44a58a1d133e 0x17242b284830c6a 0x3f1c0aa81ff0f7a) (w 0x6d41ba85cd0ba6 0x17422381b3033e 0x15142a3868c81ef 0x3a421bacf611836))) (q (q (w 0x157a31ac1271942 0x174c3de8fc70af2 0x21d409390ed0b9a 0x121c45b8ca11366) (w 0x12c00689b9121e 0x17242418378890f 0x17342e98fc70c6a 0x35c4405437986ea)) (q (w 0xc7447c8b5f0c22 0x3d6455981ab0642 0x274c4a587ad0f46 0x121c1bc891f143a) (w 0x3d842ec84470306 0x1d8c243837918fe 0xba45ec844701ee 0x3de0e18183026e)))) (q (q (q (w 0x206418e85472059 0x1eb45328f611836 0x17247db90b88387 0xde60a78d430f7a) (w 0x43b42e685d31f8e 0x121e45b8875126e 0x174c7e38379215d 0x21d424383750b9a)) (q (w 0x337c5af4379916e 0x13c62883f7069a 0x4c40c7879f03d2 0x2cec4ff882d123e) (w 0x16cc09385650b12 0x2bc29a84830b6e 0x15142a38a7f13e2 0x1f3442887ab0a72))) (q (q (w 0x1f647b08c1b21be 0x274c4a58fc71536 0x3d44cf89b9143a 0x182c42285fa890f) (w 0x28742a88a110336 0x2a6c42c8c1b133e 0x1d847b085470a8a 0x2bc59d853309a2)) (q (w 0x437c29c8a7f13e2 0x16ac07a82e91ec2 0x111c4dc8487029e 0x154611281d2890f) (w 0xc8c2028d2711b1 0x110c21f8a1f11f2 0x21641da83c9179a 0x9ac79b8a111032))))))) (q (q (q (q (q (q (w 0x4542bd87ad1536 0x1ef485c85650212 0x174c7e381491a86 0x21844cf84870b9a) (w 0x111c3b183791372 0x121e07b813717b2 0x3a122afc5ab215d 0xdd42e9857b95b6)) (q (w 0x26ca1bac93710c2 0x1d9451c4611a116 0x14e453f89f12092 0x42c3de8f6121be) (w 0xde424383750226 0x111c09b80f71916 0x41e419081c28d1b 0x1a340d388f916be))) (q (q (w 0xdd4089810b0f7a 0x28744e9894b090e 0x3dc1bc899f1372 0x35ca0e1cc8b088e) (w 0x26e40e18f37076a 0x44c64587bd06f2 0x111c1ba81110216 0x239207bc48701ee)) (q (w 0x70e73d8215041e 0xdd6492820f137d 0xde64d7820f1229 0x28cc243c75d06e9) (w 0x43846fd468d8406 0x43846fc47a3936e 0x178c3d1820f123a 0x9ac33a84830b92)))) (q (q (q (w 0x70c6a9820304b6 0x83c48f47a38292 0x83c63049ab9372 0x1a36101868d126e) (w 0x10c0228b7f180d 0x43e41da865702f6 0x46c00a8fc70ba6 0x30643d183b093b3)) (q (w 0x80c6bb813b002a 0x1ef46a190b8944f 0xf2487c87a30b9a 0x21d44ec8a27076a) (w 0x354c00a8689116e 0x80c6bb813b0386 0x35dc3b189ab088e 0x4dc5ec84470d1a))) (q (q (w 0x4202346c0f70406 0x3c0c4d747a3801a 0x121a4ecc9bb1366 0x420409b44878f46) (w 0x2e8c0bb47a3888e 0x7fc13580ab02f6 0x44408581050752 0x174c87c83b50f46)) (q (w 0x4dc07b868d0406 0x3b3c05e8c048753 0x157c48881ff0226 0x23e20dbcfc7036e) (w 0x26e443082151d9e 0x80c84d81b70752 0x4dc07b868d090e 0x217a0dbc44717b2))))) (q (q (q (q (w 0x43e21d4c937041e 0x44c3de89ab150a 0x6dc1d481110216 0x2f64223868d090e) (w 0x27a07bc0f7026e 0x20b43da90730a92 0x6c095879f0f32 0x29948148442826f)) (q (w 0x1eb440c80cd0a92 0x6de02280ea819b 0x3de07b906d17b1 0x2942243c4090f41) (w 0x2c455b468d8eba 0x1e8e0a58b3a8f33 0x216460d8cb70bed 0x5c408b47b59536))) (q (q (w 0xd7c2be8fb11a86 0x3dc5264911829e 0x3de07b8a510eba 0x202c53b81271939) (w 0x1d747ad4a279942 0x169c0ed4a578e3e 0x29fe10c8ee094b3 0x12a255bc94d170d)) (q (w 0x12a62c184770b2a 0x293a56bc6cf0d79 0x2d7e3b48b338ec6 0x36925bfc0671a55) (w 0xc2c5614ba38146 0x25364df894d0886 0x2e9649290371551 0x26944ab88ff14fe)))) (q (q (q (w 0x183c4ee87cd1472 0x22dc53586651536 0x222c7e385d31836 0x255c5d24bd996be) (w 0x2f640a48baa974b 0x30aa5eccb5f001a 0x16d44ab848f095e 0x379a602ca390b6e)) (q (w 0x4dc55444a98952 0x2a6c3e689a512ae 0x301e60d860d0c16 0x2cdc174804b124a) (w 0x27743328c05024e 0x3d844288a6b0c1a 0x12c54d88b71836 0x23fa630cfc70ba6))) (q (q (w 0xeb41b3837f03b6 0x29942218405076a 0xc1402d830b137e 0x12a405a8b7f0a66) (w 0x182430785390292 0x31840068c1b1ec2 0x1a3a634c7ad1032 0x14e41b58f590c1a)) (q (w 0xc141588b7f1e92 0x202c221830b059a 0x8d422f89250e7e 0x22dc43a86770cea) (w 0x2d42eb87ad1032 0x1cfe1e08ff888bf 0x101c3d887a1013e 0x6c4ff882d0812)))))) (q (q (q (q (q (w 0x65c5549039144e 0x28744cf891f220a 0x11fc22f894b13a6 0x120c28c825b04d6) (w 0x26fc2548cf30b06 0x17640a485c50b92 0x206463485cd0bae 0x3454d87ad0f9a)) (q (w 0x31843cc82e90096 0x27e5ec844716be 0xcac0be83c9001d 0x117e5d183050092) (w 0x4294305860d0199 0x26a44af89e511c6 0x3d843e689c31462 0x24c23d8ca9b1836))) (q (q (w 0x274e118823318a2 0x287649490372149 0x257c4f28e3d14fe 0x29ac33287cd0eba) (w 0x174c54d8c1b116e 0x28f25ecc88b1f8e 0x24a25eccbd90eba 0x26a2630ca4518ee)) (q (w 0xd346304c698eba 0x38f40a48a7f114e 0x1eac60d8c690eba 0x31fe5af888b0fb2) (w 0x5243de871d114d 0x31fc5af809f17b2 0x31fe5af809f17b2 0x42224acc9590901)))) (q (q (q (w 0x24a4852902501f6 0x28c44af89e518c2 0x1f643d58a9b0f9a 0x429409b902498c3) (w 0x183471e8a7f1252 0x306c7b087cd0c16 0x28c44af89e51536 0x8940774c8b8ba6)) (q (w 0x14e4051833700d6 0x306c7b087b11c7a 0x1e841e0858e996f 0x1024203889b0d1e) (w 0x40e4513846d105a 0x24a445b819714d6 0x28c44e1895f13ca 0x32dc2eb85d9147a))) (q (q (w 0x31a46458fc70f32 0x1d74174804b088e 0x27c5af80f718fe 0x3e2204fc09f0eca) (w 0x29fc47f468f8662 0x1eb443186490c1e 0x289e81289248f33 0x31a64928fe713ed)) (q (w 0x19943e687991749 0x27747e387ad1146 0x24923ccc88b1536 0x2e963ca80831552) (w 0x28e45af87991349 0x29fc47b89588f33 0x256247bcde316e2 0x31fe48e895996e2))))) (q (q (q (q (w 0x31fc63b8a2312b1 0x379c1a68cdb11ee 0x53c4a388a70b8a 0x1eac3cc8de30abe) (w 0x293c04f89a50fb2 0x14e4324860f01ee 0x222c3d688630c9a 0x2e94634479996be)) (q (w 0x172487787bc91ef 0x17342e98fc70292 0x2f643cccb5f0f32 0x295c6a1495996be) (w 0x157c7d8835f128e 0x196404f89591447 0x1d7c52747998f32 0x1e643b2879912b3))) (q (q (w 0x11f42858be88f33 0x2f664ea852f08ea 0x20c0668da511bd 0x23fc53f89251552) (w 0x27744d289bf12ae 0x182c307860d0cca 0x306c53e88a30f9a 0x343415f87ad1536)) (q (w 0x3f1c2e980f7149e 0x111c5af809f0f32 0x351427a40cd92b2 0x20c5d48533115a) (w 0x2f645818c7f1552 0x1e8e3af814f0f46 0x38845e5cbcb0885 0x42e479b826b076a)))) (q (q (q (w 0x53c3d18de7022a 0x20643e68539137e 0x378c3d68a9b14fa 0x111c2af8a4f134a) (w 0x27c3cc80cd01ee 0xed44a6479996be 0x45485c8f37115a 0x17343de85c90ae6)) (q (w 0x3342af814f0f32 0x3dc04f8b5f088e 0x20c1b68960819b 0x42941e483d3044a) (w 0x4ec53f83ad0f62 0x29f43e68e3d0a72 0x2bdc1af8a9b1836 0x33407b875d088e))) (q (q (w 0x157a08acb5f013e 0x174c08a45739222 0x27c06685731f8e 0xcc41358300813f) (w 0x45604f8a16819b 0x4542b9c75d1435 0x7cc776409f813e 0x12f4260817c822b)) (q (w 0x1e6620583f68983 0x27c3d1c761149d 0x25364d889ae9223 0x27e04f87671221) (w 0x11e3558047099d 0x35fa355c1490951 0x26a44e18b5d1ad6 0x3d740cf88689223)))))))) (q (q (q (q (q (q (q (w 0x31a460349b1813e 0x27743ca8925134a 0x398c7e38a17180a 0x27c0df805d0096) (w 0x13fc54d88510f9a 0x228c3328c1b14fa 0x301659989b10f5a 0x17473185330d55)) (q (w 0x29f429c809f037e 0x1aae6028b331362 0x297423f859b08bd 0x174031858304d6) (w 0x33cc2548bab00ca 0x17340aa857b0f7a 0x1e0222fc5d31f8e 0x32ac00787010852))) (q (q (w 0x33cc5d5826b1a1a 0x2f8423f859900c6 0x1ef425485fd0b06 0x378c52781830c6a) (w 0x6fc0dc85d31f8e 0x3dc04f86ab08be 0x401c46944299666 0x1ef40ce8f5c88bf)) (q (w 0x27c214810b0226 0x209447b89a488ff 0x12b422e858909ea 0x120c5ab85b308ea) (w 0x2a6c42887cd1f8e 0x31a44d2445d89fe 0x11745ec8a9b0f9a 0x1eb445186651116)))) (q (q (q (w 0x340dc81c11836 0x44c3de8a7d0a72 0x11fc04f84290216 0x117650b80f71666) (w 0x2d5c23a84f51749 0x24409b44a997b2 0x12a449289f71552 0x182c4ee89a5144e)) (q (w 0x14e454d87cd13a6 0x199460d8a7d09fe 0xba450b87ad1146 0x1ef4006818308ba) (w 0x10a4085847f0226 0x2ccc7e380f7013e 0x22b45e589be826f 0x14e479b83b3076a))) (q (q (w 0x3dc3d68a7d1032 0x172c22387bd0222 0x10a408981370216 0x4de527875f013e) (w 0x10a6032805d0f29 0x4da22ec4c116ad 0x1da409bca4f0ec2 0x27940cf8a1c88ff)) (q (w 0x12a657b8e3d147a 0x12b68808feb11f5 0x60c4e9875d0951 0x15cc60d87d9152a) (w 0x222c45b8a6b0cca 0x424a254cfc70ba6 0x44c38f8721150a 0x196425481110216))))) (q (q (q (q (w 0x10a461244a99f8e 0x130657b80631746 0x219423b847b11dd 0x1c8433683b5157e) (w 0x42c089871f075a 0x12a43ae84c10222 0x27c07b8fc70ba6 0x12a623f8659026e)) (q (w 0x3ac0ee816d075d 0x10141a6822501da 0xfdc62887b10c6a 0x26a46b58609033e) (w 0x1eac29c805700ba 0x29f457b8c1b1222 0x3b644581830fb2 0x229c0cf834d0959))) (q (q (w 0x19640c181551446 0x1d7407643af9116 0x27c23f85ab0ae6 0x3b62548137088e) (w 0xebc3ae8c611351 0x60c0a487b50c1e 0x4dc2b984a9013e 0x17642eb847f1116)) (q (w 0x3451140ed81da 0x12a432c813701da 0x37f482a896081db 0x27c2af80630d1e) (w 0x3b43ae84a91bc6 0x3cda076c0f7026e 0x44c6a183af94ae 0x27c25480ed0222)))) (q (q (q (w 0x4dc3b38659026e 0xdd204fc1370eca 0x3b6223809f1076 0x23fa09bcaa110d1) (w 0x4dc0ce89bf042a 0xdd40768447013e 0x24a209bc09f088e 0x11fe77d820f0eba)) (q (w 0x27c41d84a9888e 0x136458944ad826e 0x34c4a0848b0a4e 0x1e140ff883d0106) (w 0x251410b801720c2 0x225c2bd893710c2 0x80c22381df1542 0x34c254809e81a7))) (q (q (w 0x34e04f8137095a 0x24dc0d182151119 0x80c760883b1542 0x4dc84690da826f) (w 0x1d9c223809f01a6 0x69c1d440d381a6 0x1d7470244a98356 0xac402286b106ea)) (q (w 0x1a3c5d18f991712 0x111c6a983370406 0x143c35887088983 0xb8c0ea862108ea) (w 0xf247ba842f00ee 0xecc1d6857704d6 0x1d743b4835f022e 0xea409d811b01da)))))) (q (q (q (q (q (w 0x354c0e183370982 0x27c10184471076 0x232a076c0f701a6 0x45e82f88ed0426) (w 0x42c0ce81ff0156 0x270a260c2032102 0x11fc1ba455fa162 0x111c07684c106eb)) (q (w 0x26da069c0d3013e 0x12b2076c91d041e 0x34c09b81c30952 0x293404fc447013e) (w 0x3f8a069c09f0d1a 0x155c7d14137876a 0x12a61398f9e88ff 0x3592256c65d0d09))) (q (q (w 0x2f486e44c1800e 0x3be458c800e8ae7 0x160e1ac872a8af7 0x17f623084630a5d) (w 0x18d623284610b85 0x8dc11d81410765 0x239c3348d568d1b 0x1ac61eb8cd48d57)) (q (w 0x19ae334866b0e09 0x2a1a380c6e90e15 0x6ec346846f08c2 0x8f456a41bb847a) (w 0x1c2624f8d6717ee 0x2ae2395c6d315f9 0x54c65747ad84c6 0x1ed60a18c3c8f63)))) (q (q (q (w 0x1eb64c487ad146d 0x2eda3ecc14d1a91 0x91c359483b827e 0x1eb44b64865846e) (w 0x1a041478e4e8f5b 0xd8244bcb070d36 0x1c7a1b0cac71736 0x14da473c5970b46)) (q (w 0x54c6e448ed89ea 0x23de05c820091df 0x165c65e491182a6 0x35ac0468f50923b) (w 0x291447189fb1436 0x18cc50d496d82e6 0x286a4d8ca4513f6 0x3adc38549b79fb2))) (q (q (w 0xc401685c893a7 0x2de404588d2943b 0x5cc8838173204a 0x5cc0cb85f69447) (w 0x289e04588e28bef 0x1c0653183450e01 0x2d0442a85f50a41 0x192a2fac17309b2)) (q (w 0x5cc101821d181a 0x303410b864a950b 0x2d22550c1731386 0x1ba480e830b12da) (w 0x218c5428aa114c6 0x18244718eb30bea 0x27ec52286eb0c4a 0x1f6457b4a859436))))) (q (q (q (q (w 0x2a1410d8fa111de 0x1d7431287690eca 0x2a6e0b98a9a950b 0xab478b4aa195c6) (w 0xc2c7498f47141e 0x3a4a55fcfb50682 0x2b1e1a08fb511ae 0x136404590871ef9)) (q (w 0x29144fd8a1b11c6 0x1d943ae86091252 0x26ea57ec173150a 0x83c4d94b07841e) (w 0x143c47389489627 0x3c6c0078cc7018e 0xa7438080130012 0x3b145de86e91c0a))) (q (q (w 0xd146418ced0452 0x24f2374c7650eba 0x222c29c8621066e 0x17147f3864b0b2e) (w 0x21540938a9510c6 0x83c63d88af10b6 0x27ec50d89c309b2 0x1ba46068929148a)) (q (w 0x1d943048a8515fa 0x165e0b9875d0c4a 0x233a2fac5f518e9 0x26ca380c9af042e) (w 0x236a42dc8d3042e 0x3ec3fa48af842e 0x17d60b985f491cf 0x2462542cc9318f5)))) (q (q (q (w 0x2c1c4904afd9626 0x2b7418c896c960f 0x2bdc7d08bb511c6 0x1d943ae87d911de) (w 0x2a1449448ef8ed2 0x14fc2fa820311de 0x286c52590a109b2 0x18242cb8a4513f6)) (q (w 0x5cc3ae86250eca 0x165e3b4875d1352 0x2154291895d0c65 0x17d60b984d91682) (w 0x298c2878ac71701 0x1d7431286210dd2 0x27ea477c2030b3a 0x1794528496d8eba))) (q (q (w 0xfb435e861f0782 0x215443f84431362 0x218c2048407103e 0x17343248ae510d6) (w 0x21fe0b9895f148a 0x2a160a18b0115ed 0x2b1e4718fa11c22 0x136443f8203042e)) (q (w 0x25b45228a1b1386 0x18243758b810616 0x143c27b86250eca 0x30342cb859d0c42) (w 0x5cc0f74add8eba 0x218c10c85f483df 0x286c525853f0c8a 0x182456e89fb148a))))))) (q (q (q (q (q (q (w 0x165c31285cd0eca 0x17d60b9875d181a 0x24a426c820f10fd 0x27ec5228a1b1386) (w 0x18243758b810616 0x188428784f70eca 0x1d7460685970b3a 0x5cc60d487f8bea)) (q (w 0x136429f8d0e95bb 0x291450d8a4b1252 0x17d443f89fb1603 0x1d943ae8609181a) (w 0x17d60b985970b9a 0x5c2a0808d1305 0x4c00784d9055a 0x27bc5078f470012))) (q (q (w 0xc2c19a888b1f6a 0x30bc5c08a630536 0x143c23e87650dd2 0x189410e859d0c42) (w 0x306a23ec1730eba 0x41d243fc1732142 0x320c7da8ffb1f92 0x173434c853f1c36)) (q (w 0x11f485089fb02e6 0x165c3ae86250c12 0x2f2455f447d8bea 0x2e0419d83351116) (w 0x18943b288ef0dd2 0x16743ae86210a1e 0x1a6623e85f50b2e 0x1ba62e6860910fd)))) (q (q (q (w 0x27bc021833f01e5 0x8344678c831f6a 0x189448a86e90406 0x167431085150a1e) (w 0x11f434c90a11602 0x1d943ae86090bea 0x26a40b985970b9a 0x188223ec7690eba)) (q (w 0x1d7423e847308e2 0x11f61a08e4888e3 0xbe228ac8570c65 0x165e0b982630fd6) (w 0x341a2fac50f1279 0x28445546218d52 0x1a667d088aa8c4b 0x3922374c3d71e29))) (q (q (w 0x31ea3f5c3e117f2 0x21fe0b9820f18c6 0x2852477c32d1c91 0x282249ec9eb0a7e) (w 0x12745524a0987be 0x9443348cf0893b 0x2f344784abf8cce 0xcdc34e4b0193d6)) (q (w 0x2c4e1df879a8d3b 0x2c664d9821511e9 0x27e25c0c3170879 0x1e245174b898f12) (w 0x2e6e3c48970945f 0x26ba5d1c2291f09 0xab44b44ba5a0ee 0x2a7e54f89bc9757))))) (q (q (q (q (w 0x40f25e5c33f1c91 0x7a25ecce770d52 0x267228ac1730a2a 0x1a125fcc33d0686) (w 0xbd2602c4a504ee 0x98c4c44c079792 0x49c1674c1b946e 0x5cc29f862d0592)) (q (w 0x30960ae81d2859f 0x30be47d82151375 0x347260ec1731839 0x32541d64c61852e) (w 0x79e0b981e698c7 0x16ca0f5c17303d5 0x5cc32645b382e6 0x19260b986488c9b))) (q (q (w 0x7b20f4c17303d1 0x5cc2fc41ed82e6 0x192e0b9864a8bf3 0x16da322c1730c89) (w 0x5cc2dc45b782e6 0x16d60b985b48b73 0x2aca2fdc1730bf5 0x5cc2914ab382e6)) (q (w 0x14960b985248a47 0x2de2293c1730a4d 0x5cc5724b7982e6 0x189e0b9862695cb) (w 0x314a61ac1731869 0x5cc53c4c5382e6 0x22de0b988b694f3 0x1e1245ac1731169)))) (q (q (q (w 0x5cc666478582e6 0x31460b98c5098d3 0x328263ac173199d 0x5cc0434c7f82e6) (w 0x322e0b98cca810f 0x8a271c17309c5 0x5cc53e402382e6 0x324e0b98d3a94fb)) (q (w 0x377a650c1731b1d 0x5cc5734caf82e6 0x1ea60b987a895cf 0x260a65bc1731d39) (w 0x5cc53b498382e6 0x325e0b98c9694ef 0x3d6265ec1731ec1 0x5cc7774ccb82e6))) (q (q (w 0x20260b98808999b 0x2bd2532c17314c9 0x5cc7e54af582e6 0x2cd60b98b34999f) (w 0x25e266ac1732045 0x5cc81c497982e6 0x337e0b98d7e99b7 0x41e2530c17314c1)) (q (w 0x5cc82b4cf182e6 0x341e0b9901099e7 0x2b12687c1731e0d 0x5cc3f74ac582e6) (w 0xff60b983fc8fdf 0x43e2091c1730245 0x5cc54e4d1b82e6 0x349e0b98f56953b)))))) (q (q (q (q (q (w 0x2fb2695c1731ef9 0x5cc8734bed82e6 0x2e4e0b98b929a5f 0x116269dc1732159) (w 0x5cc223445982e6 0x34fe0b98d5c888f 0x2ada04fc173013d 0x5cc4ec4ab782e6)) (q (w 0x3de0b980f693b3 0x35ca6a2c17321bd 0x5cc5484d4982e6 0x35760b990249523) (w 0x18ba6b2c1732019 0x5cc069462f82e6 0x5ce0168e1e81a7 0x1e345238647149d))) (q (q (w 0x35c61d6898a9acf 0x360a6b9c3051115 0xf846c38d778d52 0x35fe323824f0d52) (w 0x434a6c1c8510b6d 0x318c38f4d8786b2 0x363e01b8f2c98c7 0x39a4255800512e5)) (q (w 0x25ce81e8aea8957 0x3792575c02f04fd 0xc126d2c3e107b6 0x280a6e4c3011f86) (w 0x3d9a501c4d9161a 0x3232586c1e714ce 0x7aa6efc3d11d06 0x395c4d24de38116)))) (q (q (q (w 0x381650e87089bfb 0x5fc65980db19f5 0x17940a182211dd2 0x1e8c50b4e1f87c6) (w 0x32a665485249c43 0x222a539ca730c95 0x1d8c4d24e49987a 0x39a63b08a169caf)) (q (w 0x260e26c82ad1305 0xed41858fdd1115 0x3a0e3b789a49cf7 0x11047b68e7b087d) (w 0xf2c74087549cf7 0x5cc7888e089d23 0x37ac7ee8e8b05aa 0x29429a4e9384ea))) (q (q (w 0x14cc4598be49d3b 0x192c28286f89167 0x2f962a28863111e 0x293c75ec75f1481) (w 0x1d637080749d83 0x3bbe29d860d0c95 0x1aba781cedb0d09 0x6140f44bff97fe)) (q (w 0x2247ea81ea9e0f 0xf2c7408fa69e23 0x3c4e29889f69d03 0x37a278bc28505e5) (w 0x3e40298021050a 0x7ac0f482f705ea 0x37a61b98a95162a 0x373278ec4091cad))))) (q (q (q (q (w 0x1a9c3864dcd8dbe 0x3d463968c709e5b 0xb7e64382df184d 0x1f7234bc28d0d2d) (w 0x1fdc1a94f579e2e 0x110c6f484408fef 0x2c548174de9903e 0x31e41d84f59903e)) (q (w 0xf5c2e48759097e 0x6744344f5b8bca 0x22547088f5d83f6 0x29c05088689ec3) (w 0x2a8655086449ecf 0x23fc10b8f6111bd 0x80c1078925042a 0x4fc7d088689efb))) (q (q (w 0x23fc46f8f7d0272 0x83c10a8217124a 0x1e242e98aa09efb 0x25e47a18a389543) (w 0x312418582db1e32 0xf8c67d8fbb08a2 0x3d0e5508a4d1ace 0x18240ec8427149d)) (q (w 0x50c4c58a071e86 0x1544b790eb0282 0x67c04180b10166 0x26fc1018fa1176a) (w 0x4e44344f439efa 0x2f1c78c4f89827e 0x72e211841f0396 0x29325e3cf431f11)))) (q (q (q (w 0x3bc67d85391542 0x36fc2108a4e9e87 0x3d0c19c833f1e32 0x7f450b80570c1e) (w 0x3e240508a0719c6 0x23fc10988df0286 0x3df44df8203178e 0xf141458b34978f)) (q (w 0x124445282ad0cea 0x11a42c3858b106a 0x20bc423856b08d6 0x3f443cb80031006) (w 0xe7c1ce8351069e 0x27dc5ef8a3904c6 0x7b42fc809b012a 0x21643ff88a310ee))) (q (q (w 0x3eb43c285ab0f9a 0x2c4460e8a9b1fae 0x255c4ee81231316 0x60c4928127137e) (w 0x59422a43c58f1a 0x237c4df8d7b01d2 0x3a486a8f8e8923 0x200e0ad815d023e)) (q (w 0xf1420f860903b9 0xd1419f8a471e32 0xf164df88030672 0x3a4021816521c9) (w 0x285c248896f078a 0x6a40d58065134a 0x14025806b00ba 0xf1646f89bf1456))))))))) (q (q (q (q (q (q (q (q (w 0x604248c3d91e31 0x77452d8339067e 0x28ac40180eb01d2 0x23440df48a593be) (w 0x34d439a48d18bda 0x6b41b4838d0b3e 0x3a840c088d1142e 0x277c19f8f1907b2)) (q (w 0x71c03c80770396 0xf7c24841ad91fe 0x1dc0d6844d038f 0x51401381cb114a) (w 0x42c1e28869005a 0x9e47f88df137e 0x1dc0d6c1c708a9 0x23fc69a8f748397))) (q (q (w 0x4343b78368878b 0xf1430d8735071a 0x3a9c0918bc10b3a 0x1e3408f841f1d42) (w 0x3844b78a471e32 0x72c1998345067e 0x277c03b8079038e 0xcfc820412391fe)) (q (w 0x74c211841f1e32 0x48e47f81231006 0x72e0ea8a5b0301 0x35e21e2c52f13ed) (w 0x35c19f8f19023e 0x309486a40d7835a 0x48c06b80770846 0x82446f88ff004e)))) (q (q (q (w 0x80c5e38925041a 0x281a013cf7d137e 0x143c2408ac11542 0x5b452680f30a72) (w 0x74c1f186090b4a 0x1dc21190d503b2 0x35e4ef8a2b0672 0x71c08f8c451e31)) (q (w 0x10c86b412381ae 0x71c091817703a6 0x1b1478c412381ae 0x71c08f81cf02db) (w 0x38480a8f188b4b 0x48c2d281770086 0x237c47f80d7038e 0x7ec492820d0412))) (q (q (w 0x9c7be89bf0406 0x5dc021911081af 0x47c0b64123838e 0x320c0e381230392) (w 0x5b624185b68247 0x82446f812311fd 0x3df44df8203041a 0x293a091c0d7004e)) (q (w 0x1a0c51c45a59892 0xc64447897917b6 0x298c3c48a471f5a 0xf8c0e3898b149a) (w 0x25bc4fb85a5079e 0x2dc05c8031005e 0x6747b0886911be 0xc660ff805d0106))))) (q (q (q (q (w 0x241a1e7d0c1149d 0x42ac0bd8a470b9a 0x285c30783cf038e 0x3d9c4fb81050362) (w 0x23fc10988df015a 0x48c49281ff0632 0x3df44df820301ae 0x38c0ee4027804e)) (q (w 0x38e54a8fd681af 0x39dc223412383da 0xf3e0588da68633 0x3ca2d2c00d1db1) (w 0x1e430dc1d502de 0x1b161568c508d07 0x293239ac22103f5 0x8ea401c7891ace))) (q (q (w 0x17ea452d001016a 0x233429148d1968a 0x2b066de8536919b 0x1a12588c09f1381) (w 0xe4c2da4bc184ea 0x215e42b85fa978f 0x2f6e00780091ded 0x309627487750a2d)) (q (w 0x26fa69ac4e900d1 0x36e26b3c75d0f22 0x359c6064d7996fe 0x1b743538ca6981b) (w 0x3f4c3858c270e1a 0x1d7c2554ca78bfa 0x1a6c37f874b0f02 0x12ae65385fd0d4e)))) (q (q (q (w 0x40d23adc3dd0eb5 0xb2c1fb4ca78d36 0x18d44e442cb85a6 0x359e3b089cc9393) (w 0x15fe3968e5b0afd 0x32226d3c75f13ad 0x31ba5a6c523169a 0x342432e4c6fa06a)) (q (w 0x31b63548b4b18da 0x34260cb88571551 0x8026dcc6fd0f01 0x1e0c4f94dbd8222) (w 0x1d8c3af89950cba 0x259c5c388190fca 0x233c380830b0656 0x27bc36f8cf5159a))) (q (q (w 0x40d47a88c0d135e 0x1c943978c6d0d36 0x1e0e81883b518e2 0x2436e8cf71291) (w 0x321c78d8013001e 0x1cbc3c18bb305be 0x1a6c81a8c6d0cda 0x33723c1cc711ea2)) (q (w 0x1dcc3a849499f5a 0x1aa45a147738e0a 0x1aa454749678ee6 0x24743c04a8f8ee6) (w 0x329427484810e5a 0x252248ec0b30a66 0x2d0e60683b51aa6 0x1d543968c250901)))))) (q (q (q (q (q (w 0xb7419e830b1686 0x2a3c6e6891d0e16 0x19ac3b986a712ce 0x2d0e04481e8923b) (w 0x26fc547891d0491 0x3504255491d8eba 0x1d8c3b08e8b128e 0x251e3858c470eba)) (q (w 0x80c7c089491321 0x42429981790106 0x1e0409e85c517e2 0x19ac1da874b0956) (w 0x2c14385830b0d4e 0x1d2e3b08c0d0f0a 0x4241008b6f1fbd 0x32fc2e2852d0226))) (q (q (w 0x267c4bc89748213 0x33c4487452d9f02 0x2dbc73c8d2f11ca 0x53408581031aa6) (w 0x14d45538109024e 0x1cb43ba84810a2e 0x19ac3b0874b0eaa 0x1a9c354804905ba)) (q (w 0x14b40418a9b0f9a 0x251c4458785160a 0x1dcc19e832b123a 0x2a3c6e6875d0ebe) (w 0x30344b3870b0616 0x98c4c540498ec6 0x2a0c48f41038cea 0x8640de41098206)))) (q (q (q (w 0xd40848bb70402 0x20c3b085350906 0x1e1443a8b050a5a 0x30344458763116e) (w 0xcf418587730d0e 0x14385875f0656 0x2a3c3ae8049000e 0x12ac64f410992ce)) (q (w 0x2a241958dcd0ec2 0x1d8c1b344ab8e16 0x12400381090956 0x1dcc4b38a8f0eba) (w 0x1262fe87832026 0x1f3441684dd16b5 0x18342d685d1168a 0x22d454d8b790c16))) (q (q (w 0x20c6b387a914fa 0x14e46d389c90a6e 0x24e4231845708c2 0x354c6068913139e) (w 0x2b8c32541098aae 0x10fc4df4457903a 0x30343ae84570957 0x1242ab8d530a72)) (q (w 0x10ac78c452d880a 0x9548238bb28e97 0x2cbc084874b085a 0x10b6024852d076a) (w 0xed42558b61137d 0x1cb43b1875508ae 0x303412a8bb30eba 0x4242ab8d530a72))))) (q (q (q (q (w 0x102c6758b2e88af 0x207c3b1899d1e32 0x37ec5b4864b10d6 0x354c29c8c0d08ae) (w 0x1cb46dc44578aae 0x12ae2a98bb30c3a 0x42421684571ef6 0x30343d4442d8092)) (q (w 0x9447078bb288af 0x10b60248109085a 0x14b65f68b0d1331 0x3f3a216d0130859) (w 0x202c308466d8cda 0x3ebc6fd474b880a 0x1014606874b0856 0xe0c1da8d53182e))) (q (q (w 0x1d542ab87611ca6 0x1824084866d1b72 0x303421f86108213 0x124084842c8e97) (w 0x18747af87a88213 0x7f2216cc0d04b2 0x142148f8d02c2 0x80c3a584568ee7)) (q (w 0x14e40098f790856 0x30347d688190ec2 0x10ac3a54775880a 0x3eb440c84571e32) (w 0x1dca215c405181a 0x3c6222bc0b315a6 0x80c41d84570492 0x14e41c187750856)))) (q (q (q (w 0xed43ae8f4f0ec2 0x1f622b807c8857 0x80c03e83dd0859 0x12ac30487a90c12) (w 0x305c381842b1b72 0x19b437e87510eaa 0x14e460682e91e9e 0x1d7c2a785530aae)) (q (w 0x1f63ae87631ef6 0x3264215c0051581 0x1d4438183071b8e 0x222c05e8df30cda) (w 0x1f63b0875f00fa 0x349401b800511d9 0x115e689807c885b 0x1f3c10b83b5156d))) (q (q (w 0x26b46f98965002e 0x19b40058011002a 0x1f431084570e5e 0x155c08487630eba) (w 0x1263c18c0d0092 0x27da03ec18d1709 0x3a4a024c0490eba 0x1e1222bcdeb0292)) (q (w 0x41a44d744ab8f4e 0x1bf619186f88c43 0x1e144a487a71561 0xace159900a8e97) (w 0x149a3a8c8510b71 0x16c641f81ed0b62 0x3023b9ca030a45 0x1dd65bb826b1d12))))))) (q (q (q (q (q (q (w 0x1e0e11882350d7d 0x1c2a489c09b03d9 0x2ff43c2491d8aae 0xd967da83649273) (w 0x251e01f814515bd 0x3ca4b2c4d91a55 0x22324b3c0790ab2 0x275c4c989cd15e2)) (q (w 0x223600a89db138a 0x42124d6c3831b11 0x220c3c249cd87b6 0xc145758300939f) (w 0x2a0e67c8b2e9407 0x14cc29a84e5092d 0x14fc32644979526 0x2ac630785f8951f))) (q (q (w 0x2a6a56fc28b1959 0x2bc62918aeb907e 0x2c367d38d852061 0x17ea49cc4d91271) (w 0x1444114b2f89b2 0x328463d80fd0b0e 0x7a400d885919b6 0x61463f8a9b0f9a)) (q (w 0x208e3d48add0966 0x2e7226fc4f909bd 0xfdc027801b0552 0x2a6c3e68c7f03d2) (w 0x20b2027c8b515e6 0x2d3227cc5cf0ba2 0x2bac4614b4d8116 0x114414b908e96b7)))) (q (q (q (w 0x6345584b8588a6 0x2fb66068a649563 0x84621982110816 0x122c5fecd831535) (w 0xc6c18f8b12982f 0x34e2589c441087e 0x12f62998535097a 0x2d32605cc0b1819)) (q (w 0x28fc4fa8e1b09b2 0x81c49d4b4d91ba 0x30963b48a46840f 0x3a2418480a30695) (w 0x303445a434b856e 0x273e4e786be98db 0x32864d383bb1321 0xd1e1248247068d))) (q (q (w 0x262c49280271a61 0x28540cb89a2994b 0x93436f8b72995b 0x337618b82f2997f) (w 0xf4469b8ce908a9 0x33ae1358f0c99d3 0x93c67bc4c90d5d 0x15b269cc56f0ea6)) (q (w 0x35062db85b90b0e 0x269452082ad1669 0x36165458a069acf 0x3fa6c4c4070489) (w 0x840c78d99080e 0xbe40f4830d0622 0x20641568aaf16f2 0x1eac54a8b151f5a))))) (q (q (q (q (w 0x3fe2198c0d1fae 0xee42048fa503d1 0x299454a812f076e 0x30347eb8b791292) (w 0x4cc6c24da78866 0x1e6a6dcca2b024e 0x7947de83f5080e 0x314c0c78ffc9b7f)) (q (w 0x1eac6008dbf18fe 0x36fe2198c0d1fae 0x10241dc8091012e 0x206422084431b4e) (w 0x37362198c0d1f5a 0x1582668c50719a1 0x2245624561844a 0x2b6e0a28ada958b))) (q (q (w 0x2f8a352c6a5099d 0x132e0bb817b0996 0x3660be80d902f5 0x35a0d2c1a503a5) (w 0x17844fd40d781ce 0xe8c14d90f281cf 0xff44454be39cee 0x2ec43b183fda142)) (q (w 0xd545f180c71e4a 0x32ca5f1c3a316fa 0x3c945d8841d02c6 0x2df41aa80c71a2e) (w 0x43ca20ecbe30746 0x10741d187631e7a 0xa6c744441d86ba 0xe8c1aa835d1e82)))) (q (q (q (w 0x115c1a54bb1874e 0xd2e05a8011161a 0x1abc23b84c920b5 0x115e1aa835d1e82) (w 0x2df40634be38746 0xd2c5f183010656 0xe8c1aa835d1762 0xd2e20e82b7074e)) (q (w 0xc045d8c32b018d 0x21a2066c355019a 0x40f21adc35b06ba 0x18ec4924be39e7e) (w 0x5141ad4d17981a 0x206286808086b7 0x31fa066c2b70199 0x70c286cc0d0fbe))) (q (q (w 0x2c345f18f2b024e 0x3341ae83550ec6 0xe9c1ad83a316fa 0x34d45e447df8ede) (w 0x33d46a98b790106 0x49c3aa8cf908f6 0x34d66068b7d0022 0x29668028a591e65)) (q (w 0x3a543ef80711a6a 0x31c15a888b0802 0x3d0458686a917c6 0xd541ae8f2b0ec6) (w 0xd6c1d18b7d019a 0x2a6a066c141074e 0x1bec52547df981a 0x2c366068fad111e)))))) (q (q (q (q (q (w 0x2f8e5058d830fbd 0x34d61ad82b71cf9 0xd6c69a87630695 0xa6c22b4d359116) (w 0x3d041a58b5905fe 0xe9c1d1835506ba 0xd2e1ad82b7019a 0x28526c1c35d004d)) (q (w 0x383e4918a3f0a2a 0x7be85081ef0ea9 0x7ba15ac2b505cd 0xe8c6c18609200a) (w 0x1d520f7c763019a 0x29640ed81d902d6 0x394e5bc892482d7 0xa6c2278d1713ed))) (q (q (w 0x360c69a8141024e 0x1d8c1aa83a31e82 0xb3c80f4d1786ba 0xb3c3168e0e859f) (w 0x38f449489fb0136 0x1a140938c0f0ede 0xb3e002865d1c12 0xb3c0d4807102d5)) (q (w 0x7bc68b80c708ae 0xd6c1d3835506ba 0xe8c5be8141019a 0x1db43b18d831a6a) (w 0x292c18b89c282d7 0x5ae1fd816a83df 0x29640e9815f0ea9 0x70c6a981a900d6)))) (q (q (q (w 0x5041ad84510ec6 0xb3e1fd82030746 0x1972316c76319d1 0x296656a8bdf09e6) (w 0x24a2286c50d1249 0x33a60418bdf96f2 0x107460682cf024e 0x143268bc7630282)) (q (w 0x2fcc2d38181044a 0x2df40938d5f0eaa 0x2f7c44889288a1b 0x1ab414f876f0a1a) (w 0xd6c09384570536 0xe8c7a08c0d059e 0x50420e888b06aa 0x3343b1834b06ba))) (q (q (w 0x24ac49444579a2e 0xf0a286cc0d17be 0x13e4400879f047e 0x2f94080866308da) (w 0xdcc22c85b90dee 0x12cc428888f012a 0x31fc53289491496 0x2c343ef8fad17be)) (q (w 0x24a45f18a0b137e 0x120415a85850616 0x1b403484e90dc6 0x100474a84830a1a) (w 0x296434280c707fe 0x345c22b86a30d42 0x1cf41c7876d0cba 0x12c00883a7024e))))) (q (q (q (q (w 0x2df40b580cd06b6 0x3d043438c0d059e 0x222c1aa83a306ba 0x50420e87630696) (w 0xf543548f4080db 0xec479d8e50819b 0xd7406383d5019a 0x2df2066c06d06aa)) (q (w 0x29cc0f5410187ae 0x2fec05a80831c36 0x8fe2c3845a82d7 0x2aa215ac22108a9) (w 0x318474540e381c6 0x191c4fd42cf851e 0x1da4434434b9712 0x17f44e243559266))) (q (q (w 0x65c13481e886b7 0x33d42f38c6484d3 0xf2c3948fa686bb 0x1ca46318d0287ff) (w 0x3852200c3cb06b2 0x9d470480051962 0x115e1998454883b 0x7fa22ccca713b5)) (q (w 0x116e05e8ad90216 0x3bb45dd82bb16b1 0x11b605e8df302aa 0x3582214c0050851) (w 0x58c18c8bf30926 0x111c019827505fa 0x3c941358f1e8927 0x3942286c3b1075a)))) (q (q (q (w 0xe048698e870e26 0xeb476b8deb04d6 0x111c1e8873d0762 0xf4474389fa8d43) (w 0x1cbc4fd46ad888e 0xf441358ed113de 0x2452371c6ad088e 0x2d644f581f31d76)) (q (w 0x1a1432e8edb0ed6 0x1d4c10184c90d5e 0xe0469b85cd181e 0x375c6c38fe51d22) (w 0x2df439e8333065a 0x4344e2812707a2 0x433a0f9c4471cda 0x1b8c0f9844f12da))) (q (q (w 0x111c1e889950d5a 0x9ac6da41f38d42 0x2ca467446ad9bca 0x100435682d71126) (w 0x1d943ae87670cb2 0x80c854812716fa 0x111c1e8844f08aa 0x1ddc1c4856e8dc7)) (q (w 0x113c37190cf1da2 0x1b8e22383d12152 0x118c18c8aad1519 0xf445be87951ac2) (w 0x9c469e4777888e 0x3cdc0b183190926 0xe243988d370eee 0x3b4417d82fd0ade)))))))) (q (q (q (q (q (q (w 0x2df401983a704ea 0x9c6196844707a2 0x3a2c69b81631d21 0xf441388319a19e) (w 0xf4418c4271888e 0x1cbc77c4319888e 0x9c418c8ed105fa 0x9c622383d116fa)) (q (w 0x3b4417e87291df1 0xc9c1388d871cda 0x1a840f986e3065a 0x111c1e88b7d0e7a) (w 0x1184231853683e7 0x14dc283853484e3 0x238c78889288633 0x88c6c644639ad6))) (q (q (w 0x1a863f7888a8a0f 0xce467741f383e6 0x1d7461c46e3884a 0x41b48504777879a) (w 0x7ce0f9878d03e6 0x31e2448c47509e9 0x3ee44e68e6d0992 0xd6452744c986b2)) (q (w 0x58c605492b9cda 0x2dd4646892b21a6 0xf4473683b1021a 0x3f94228492b8e7a) (w 0x24ac735496d878e 0x115419d90d29257 0x24ac3f749db92da 0x3e9c3818f289257)))) (q (q (q (w 0xd5c1ac83811de2 0x44521d3c3d1074e 0xeb4381cc9f02c6 0x317a1d3c3d1074e) (w 0x33bc1be83891f4e 0x3c8a1d3c3d1074e 0xeb462f80331ffe 0x1d9c2a7842c93df)) (q (w 0x25cc3858ecd0eca 0x1c3c7ff82e31a4a 0x1cf467789ef21a6 0x3c82216c3d116fa) (w 0xf445be842d0676 0x34dc8108454885b 0xe9e1e8842d074e 0xe9c216ce6b088d))) (q (q (w 0xe9e0f9888b1256 0x9f613e88f318e5 0x10b46bf87651c9d 0xe9e0f983a70682) (w 0x432c5a8877b145d 0x61456248f38c8e 0x111c3ae88029257 0xe9e0f983a70c8e)) (q (w 0x222c1d3834b0fdd 0x1d944fb43a783e6 0x20c29c862893df 0xb8c44988f10e16) (w 0x1dc42008de51bfe 0x33bc3238ec513d6 0xf4485489ef0cb2 0xe9c19a834b088e))))) (q (q (q (q (w 0x2a8c53b462983e6 0x43443144a5998fe 0x3bac16b83ce8c53 0x1d9c2008c9b1bca) (w 0x1964314891513ee 0x33bc4e28ec513de 0xe9c19a83d12152 0xf3e0f9834b088e)) (q (w 0xf3c12686a90db5 0xd2c22383d10c8e 0x27140f983a7066a 0x197476483068697) (w 0x32fc3af901704ea 0x111c6f28e6b0eba 0x3b141e383d1079a 0x3a1c75843c7866a))) (q (q (w 0xe2433c83ac879b 0x115459e83cf9f7e 0x18a62168335078e 0x5f233cc9e719f1) (w 0x11cc2d38cab0216 0x3c9c39c877f0c0e 0x279c5d944738ece 0x323423987710e4e)) (q (w 0x153c294865b0cf2 0x2bc05d870b098e 0x379416b889305c6 0x3b141e6842d0c52) (w 0xcd41e390a9167a 0x1ab43b28e94879b 0xf34127824d04d6 0xcd41e38b3d1d8a)))) (q (q (q (w 0x7ce0f983a70696 0xe9e1fe834b8ec6 0xbec3b7849313ed 0x105475c84c90e62) (w 0x3b4413982751e46 0x143406683ab04d6 0x2df431683a71e4a 0xd2c21690a107a2)) (q (w 0x1b41d8434b83e6 0xe9e1e88e6d00db 0x1c0a1e3c76903e5 0x3c8c20a8eb9167a) (w 0x3cbc1d683c71e7e 0x191c1d38f0f019a 0x7cc1e88b7d0c5a 0x1d8c216434b8696))) (q (q (w 0x354a0f9c34b03e6 0x19221a5c20310e6 0x1b41d543c78ba6 0xf36354870c80db) (w 0x2d521fec0a904c9 0xf7c22644739d3a 0x338c4554493867e 0x3032263cdf71c22)) (q (w 0x51483045299006 0x12632380488c0f 0x3062249c22b0925 0x67470046298792) (w 0x19e63c78f6c8cb7 0x2caa2d2c0110b49 0x23cc60646a98432 0x1cc63c68a8e8e07)))))) (q (q (q (q (q (w 0x27a39cc63517ed 0x11d424e409f8f12 0x1dc63c68be4893b 0x2fa239fc78b0e7d) (w 0x18d462a466b8cd6 0x1dfe0ef8d3a8c6b 0x1ac23c5c78d1a7d 0x44545ec46b18bca)) (q (w 0x21fe3c8887e9007 0x2f6a479cc0d1621 0x198456f49c584b2 0xd76653835c93df) (w 0x25aa239c00508e5 0x1e1c548496b817a 0x11e23b804694e7 0x1a0a3c7c78f1cf5))) (q (q (w 0x1e446a44683844a 0x15fe3a4857e8f23 0x11024b9cf3f12e5 0x27a220c433181a) (w 0x11e424e409f8e7a 0x2a363c38d1a893b 0x3512547c3cb1fc1 0x156c0234a918f1a)) (q (w 0x156e19a888a808f 0x1dd2562c1491eb5 0x1c942bf4775865a 0x1c961e889728aff) (w 0x25ce1ef83d90011 0x380a56fc69b0db5 0xd765668c2706ba 0x242a0d1c1a31719)))) (q (q (q (w 0xc344f74b0d977e 0x2ca61858fb29623 0x2e125aaca931ba5 0x1ce25becfb5044e) (w 0x32c424f800521fa 0x14ca5c2cb1715aa 0x170a5c4ca5d1ade 0x45406047158e2a)) (q (w 0x3a2439b8c0501be 0x9d420e8781060e 0x30680b8d0d0dbe 0x1c2c18380df0ab9) (w 0xcd476585f5198e 0x19a438181f30a32 0x1de42238b7b070a 0x8744804115885a))) (q (q (w 0x2d147f38ab1124e 0x80c4208839152a 0x249c7b28514883b 0x238431f82230452) (w 0x1e241018d2b0a46 0x88c493451589b2 0x107428a809b1ed6 0x107626c87890a32)) (q (w 0x427475780c11bc9 0x222c7bb8335022a 0x30b44d389e3083a 0x197433487891432) (w 0x2dec3af83850e06 0x1d743b187610f1a 0x7cc28c8447085a 0xc2c5578b488183))))) (q (q (q (w 0x149481d89fc822b 0x224c229441d8ee6 0x23342fc442d864e 0x145612d806c888f) (w 0x93c06083d1059d 0x1a8c6d58e72859f 0xeaa2aec0c107a2 0x1cf41d090d31e42)) (q (w 0xb3a1d5c0c107a2 0x1dec1d582cf8aba 0x289c494455d88aa 0x18fe3bb83aa8beb) (w 0x1572351c3331d5e 0x2d622aec0c107a2 0x3b5c607875d1e06 0x1cbc6be8a8f1da2))) (q (q (w 0x222c743877720ea 0xf440f98519011a 0x1c0e3b180830182 0x248c04d86a31115) (w 0x1c0c46e82230dc6 0x1a8e06081f30ec6 0x3041e88e870c7d 0x111c1118e1a8c7f)) (q (w 0x184c0c684d91246 0x1d846168a151532 0x1cf40f985190ebe 0x268c35181c10182) (w 0x70685087630f1a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,252569993152190516990543462439),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,3033037474736217297269997036726999104165650446),(17,846849518089030855946956030024),(19,1982497),(29,131955422773392),(35,596752388456989396940082192529),(36,1139547611097399374),(39,11693206324639258850398830625206598190873434079250),(54,1121499123901980838),(58,72845898136035275971076235),(62,94904624852840719457837085),(63,544755279439118145865691332752),(64,111611974221965),(67,12322888955985366491143),(79,126456119214201),(95,932352336927637648),(96,16644579511),(98,927837191354318991),(99,1026919683100868776),(102,76171514141193877023252652),(104,117112015798416),(105,1117019163707097216),(107,66498631664601462463430801),(108,7969822184647267852431),(110,114910240563337),(113,4722776342873476685838),(115,12323560061601359413262),(118,125906967576609),(123,9150666050926625734784),(127,145657469730908957690501276348923060150286),(128,16711983287),(129,108207789899353300258045999),(132,626472924402976964624937893966),(138,747791953176245818842841309198),(139,105563586428961),(140,212523165492200682788326650029407069528578917757329434),(142,7121258451406152687760),(145,576477796478664718),(155,824256598410469415),(181,326710121866309827087149520399402233225238),(182,1540340479873966102),(185,824254950485975175),(199,117570471193471488694116358),(208,842273746370945181),(209,120407194837142),(210,56826413324833400558870668),(214,1089977224508309664),(215,968376734960574611),(219,7674750846158937112716),(220,981886983952629915),(221,614090803557945502307043065990),(224,8855306450724786806813),(225,105563720744993),(226,6715331001493094449206),(227,133053860487340),(229,37887237383853617310972179197287563400),(243,1288047087694594070),(244,1288047087694594062),(245,1288047087694561294),(246,1288046537603203086),(247,1135039060378001455),(248,69822624248208381566926986),(249,12953509966),(259,96718788228419618752159773),(264,292766414593564689),(278,80273610948643),(283,873790146729820294),(284,873792345753075846),(285,873796743799586950),(286,124804368777350),(287,2150183032896596138257680794451978),(290,14905419600110310195234),(291,873791246241448070),(292,873793445264703622),(293,873797843311214726),(300,107214464712872),(303,2089335797133173826439968242941962),(306,1085481323139809415),(307,10846928735012546469894),(308,2170470394863982308192167309598734),(312,13893132430),(317,8523413684433464967302),(318,8486439136440018600103),(319,1035927981128999046),(320,1035927981531652230),(323,7302553858654636807934968194465862),(328,1053944579802652841),(330,70730757467960454830981289),(343,747805852612901954708832616486),(345,1058442131310518414),(346,106115221553311),(348,623997044324275582642374926505),(350,1053944579064430763),(351,1053944578930204810),(352,1089984369185382415),(356,1585329197416046624),(357,1414190210337841178),(359,76473413397077670831202473),(367,1121528813870252205),(385,792729752825872427),(396,113813212414094),(419,594269858843580798572375916678),(420,594282854833084683580800762000),(421,7637816838259188228129),(425,1378131176279400466),(426,80273610948666),(429,13960241230),(430,623997044398305785206686482577),(432,7121280982050149761170),(433,1089973376620331187),(434,477901681577580705850852589714),(435,1089973376486105234),(436,1089973376620322962),(438,72845455256526777952116878),(442,12886196257),(443,113652751997893262065729620),(444,927847086958428193),(450,139104396050625),(464,15369437304),(467,1121502422638190758),(468,7084261373319203307553),(469,869295345477451944),(471,5030639288877022623496438497558675),(482,1089985472590561358),(483,12987084355170455969824),(486,1121528812326486185),(487,5050916736745845983284035736428705),(498,136904768684201),(510,1085481323139833991),(511,9187573055923462529205),(512,9187573047676252905653),(513,6899906541816393212043),(526,827014676889565655717609332750),(532,1035945575932190859),(533,8634058125027579117703),(534,869290946961080462),(544,1441187618913386528),(546,1085495067438088337),(549,7933036814229268979851),(555,869295894897623185),(556,136904701403248),(557,932341340871843987),(558,69521130730622216217723014),(559,981897978128842833),(561,5111746632279486936555646731157526),(566,8670902060383414247575),(568,1094496220117393614),(569,7674777888649368551563),(574,1121528811319795872),(575,1085487920612253835),(578,4722758339472834953238),(579,1012665177679282912195445588002),(582,106115489857593),(584,1089977225112289448),(585,106115489931409),(587,571997215002192502084613578894),(590,14430052487),(595,73450914556265487358607560),(596,70729798237272470224715911),(597,3022976),(598,1089999768187879590),(604,13577348635934797389872),(606,8412710712440176369806),(608,8929206034605582499975),(609,136903225057464),(611,8634062602786066014314),(612,75264598469620856327168181),(613,564567458592812495182918500500),(614,1049431081818857606),(622,12765628834200420605963),(623,12175256457150223441930),(624,12175328513094859710474),(625,454634856505781752285016908601761049657410),(627,1058460275534569670),(631,1058466322915647623),(634,1053962173263995018),(636,15052993573043837698114),(641,873792346357121158),(643,932351236409311377),(646,68915893003520612515569814),(650,1121499123901980711),(656,12322906976431257542726),(657,1504246261309063182),(658,1504246261309030414),(659,1504245711217672206),(660,1982593),(662,86446239720617418101612566),(680,6936682921528617214092),(685,132504104607790),(686,76473413397077670831161504),(687,138551351296033),(688,7969898749689358090385),(689,8855432564711244300430),(693,1522263958689046546),(694,1522266157712302098),(695,5111783787408652625982233968566452),(697,7637740263871517638790),(701,68915892971990466314748043),(703,5132066197918740406717715165331656),(704,981902380739747986),(705,8966135550450710536373),(711,113652751997893262065467444),(712,9150404803113427607606),(715,4722830383870988599310),(722,96768768565387),(724,9003002018649834406045),(728,8701861847966236941350088009269262),(729,1540279456911474758),(730,1540279456911474710),(731,1540279456911376406),(732,1540278906820018198),(733,8412692696942356586638),(750,9187505488733838868674),(752,1504264403250921486),(756,136904701452471),(762,1134993977180282895),(763,12765561280206010277919),(764,1558296054712582170),(765,1558295504352788506),(766,13960339651),(768,128657693171867),(771,100615448510494),(776,981890282352779328),(780,8412710713539151020189),(781,4462667441651053942844626727739532),(782,9335079443521531822237),(783,33853944681719847509622818),(784,9150512907648506642489),(786,70728027169676516144496746),(787,1585329197147226129),(788,12282405011),(789,871585959134056316423593713696),(790,1121502422638190752),(791,1585329197147217937),(792,465523393786755840861655188370248951742470),(793,12765628834750780792858),(794,8597218685024632193230),(795,12322888959833724805134),(796,26599578080272879938953242),(797,4722722293080878473238),(799,9334921798291979403439),(802,1585337443753328720),(803,139104932995265),(804,1585337443753328672),(805,1585337443753263136),(806,1585337443484827680),(807,9298244509316563935374),(809,23757373539),(810,23757406307),(811,6789108966739850436744),(812,15705358563),(813,824246153520504977),(814,16242262243),(818,1693423836756484184),(821,9150670557827942711496),(822,76473745672688416541237442),(828,11806425149670160719904),(829,13577348635934461386769),(831,106115221495953),(833,544759209186050283942687490193),(838,7158160946752088260742),(839,1085468127255666827),(842,13282160193960348811304),(843,297137347494716231541116469282),(844,70728027219216661935603818),(846,1085494517279613073),(847,9298244509318174482601),(848,106115154428032),(850,69823436013043914066174088),(852,10671595667),(853,623996742093032377856596467912),(854,579424854020289055635369484460),(855,1080992019110232232),(856,9187446939187756105864),(857,9150666051479267508390),(859,511805949951475375629373439289954530631714),(866,4722848400468722704410),(869,932353985255563403),(870,1121528813870399654),(874,32947139713123221101887532),(875,936862535235256395),(877,623997044324478254521815269548),(882,1135039063399415980),(883,1080994218401956011),(884,136903627563186),(894,111225898279994890608189457),(896,927847086018904097),(900,69823436044572409723961478),(903,1085495066498629805),(904,9298280541963685470377),(906,9039999095636198351046),(907,134704335896755),(913,204517015191604),(914,616567288468572639522689835182),(917,153825742750172195953045889649568328777762),(920,1585329197147611168),(922,106113543651478),(924,972895730300936330),(925,1135043461982617780),(927,11806461178465904492561),(933,316949224232465717916732882976),(936,1932092074401251350),(941,1121530463204868277),(952,1855545174051389472),(954,510089633608669632947941408902),(959,708167596529302768272017711126),(961,199018785882147),(962,3473536),(965,4169432583403485921312),(967,792351447766887042228163149856),(968,4464621020978478514208),(969,14351864145614343323654),(970,8486466158039661658246),(971,14499438098204019736582),(972,11584848044703789326362),(973,14315123789751604543522),(974,14942159955973048975366),(975,15089733908562725388294),(976,15089887040847405711394),(977,1982683),(978,1508763056686546982),(979,3481969),(980,70374918848544),(981,3547451),(982,6288141257870824840332470433357874),(983,1139516821147680944),(984,968361891486376071),(986,118209245339793),(987,3514641),(988,1117024663345430617),(989,14462634693044599930886),(990,115458788237401),(992,3514653),(993,869290946491195534),(994,3383583),(998,3514655),(999,599232499111769452597506064552),(1000,14499591230488700059682),(1001,14794739135668052885538),(1002,269902968788123804504984715298),(1003,14499591248083033849922),(1004,1094493471136538771),(1005,579421832554398342737652990090),(1006,411078048925814595148352666896638757109794),(1007,3506368),(1008,3350823),(1010,3383599),(1013,1121515067424448672),(1015,106115154051119),(1018,30225137972940911122120722),(1019,1801469541252227090),(1021,2580791),(1022,16624574910307145563291670),(1023,3547447),(1025,75264524574537829064302766),(1026,3350841),(1027,3383611),(1028,4722848401019082522671),(1029,35738154893343),(1031,87421509361679),(1033,247606446115881701997610811420),(1035,80273610948675),(1037,968391031765778567),(1039,3547457),(1040,3187043),(1041,21269676401327491859645459886298619933),(1042,247616118703174372530829410332),(1043,3318091),(1044,3318109),(1045,14942313105852063088706),(1046,15052993570294320398402),(1048,9187577558973266985127),(1049,80273610948709),(1050,262466865186225991416331452422),(1051,3023183),(1053,113810192195719),(1054,3481935),(1055,3514703),(1058,30226318708694410943070226),(1061,38688873246482259215908886),(1062,4219253764885110406635521900691482),(1063,3449175),(1064,3514711),(1066,3383643),(1067,1292583126337929242),(1068,3514715),(1069,981890281547448353),(1070,68915893012521213693763723),(1071,711649014735487006),(1072,1035908187906162790),(1074,614090803558139176332473483398),(1075,4169432585602442068000),(1076,133050705985670),(1078,1080944184179867760),(1081,932345738918355079),(1082,3449191),(1083,3481959),(1084,14462751814677760114728),(1087,27808651518886542639063071),(1088,3416427),(1089,3481963),(1091,11142297321521979711530),(1093,1425454),(1094,39881586497198854681197312772311924768),(1096,1053962173196869770),(1097,103915594293390),(1098,716158662482206859),(1099,623997044324487282064853745838),(1104,1116972981198831736),(1106,512565815771121345115649622159),(1107,8486326530506415587462),(1109,1053922586415644778),(1110,136355079839911),(1111,1053921484755968033),(1112,136905573966008),(1113,73148535468849800378728590),(1114,3408000),(1115,3440768),(1116,10551929453568162258970),(1117,4722762847470307696671),(1118,64685206127272410331078795),(1121,100949254004974105169363023),(1122,864786795631353905),(1128,1878051077896093722),(1131,7121217923956435329055),(1139,30225137972940911122120727),(1142,70730204160229230425260170),(1143,1121502421832769696),(1145,9150620994039631102016),(1147,932332544376094855),(1155,62128581705807),(1156,747772005199160331514836926478),(1160,968387730009702535),(1161,10551893420373029634070),(1166,1085497266461343889),(1173,146091433479693359695507202065),(1175,819735405792378934),(1177,837749804301860922),(1179,864771402066083904),(1180,4722852930459380867114),(1181,96718788228419618752167965),(1182,1080983771161509969),(1184,927821796849270862),(1185,9150548929847785488473),(1186,981864992377716826),(1187,824251651279978631),(1188,576496490189815840),(1190,8486466157489234174016),(1192,138554572406865),(1194,8486488679886492393677),(1196,1982699),(1198,87971600752655),(1200,138550546104488),(1201,1504246261309063238),(1202,12322906976431189925902),(1203,72845344589573134576918664),(1204,1630427866859126826),(1205,4746653365566915461932288912212102),(1206,869295345544511648),(1208,9150639005139001606187),(1209,1026926830329102471),(1212,4722830383871055749134),(1214,1117010367546597430),(1217,264946674421302480245042307086),(1230,837768498281513018),(1237,1035933478015516705),(1238,136904768463029),(1240,104581381609640746623402010),(1243,1135026963334258715),(1250,8412526041763293757582),(1251,571997215260455925765106925736),(1252,14497112150),(1253,65889888668765151050661916),(1254,1121529913448865973),(1255,576519582752784426),(1256,70730683825120790760251596),(1257,72846414644858892733243558),(1258,8634058125577939419334),(1260,856725237389638869256136818714),(1261,4888538614952556745798021771690104),(1268,1040445877024710791),(1271,277330306866150144393750085666),(1279,14315123807345938333762),(1280,1117010367815032890),(1281,8486322025807343861928),(1284,106114617516192),(1287,981883686357368922),(1294,118761685377159),(1295,1035926881885814886),(1297,4422075381112613579960434238414870),(1303,1116991675178483841),(1305,788217906391629963),(1309,869298093987987513),(1321,1094495120471548102),(1322,1639370194860736556),(1323,74962366951659658565591218),(1324,455617247535904041732648722458),(1325,1026942225639678146),(1326,113813011112078),(1327,32340979549720044529565710),(1328,38688024574639534078345233),(1329,1085473624679514269),(1330,576496490458251296),(1331,10551947470165694996502),(1332,932357836364963985),(1333,3449209),(1334,981886983818403975),(1335,1026940026482163906),(1336,8486484160886587252763),(1337,544997684231667760),(1338,869298093987979409),(1339,576493741612089370),(1340,576527280542253112),(1341,74962256293718162583183510),(1342,70374650413088),(1343,100615985537178),(1344,1080950781651853342),(1345,76473745663674070125265080),(1346,76170259456336695204593798),(1347,74962256293719262832951494),(1348,972895730972352647),(1349,8523422700980246069390),(1350,544997684231733304),(1351,76473745650164369345388712),(1352,62128313196576),(1353,8412670175645416308881),(1354,3547423),(1355,11806425149669892284448),(1356,1080983767806247005),(1357,3506304),(1358,14206428078128464511811598),(1359,8855301932278463569979),(1360,66526628208720),(1361,101167351095319),(1362,1026938926232289415),(1363,1049465171377447046),(1364,10551947470165694996494),(1365,10551947473466041819150),(1366,1035947225669755014),(1367,11142315338119512449038),(1368,1558295503815794717),(1369,124523824041323385426673696),(1370,7084337941660231131169),(1371,4722659247634904252433),(1372,11437526296992653131814),(1373,9298244509318241714380),(1374,936862535705477259),(1375,127008962429102),(1376,8634058125027579117706),(1377,72846340956976084891861126),(1378,1121528264047386807),(1379,9298127375041100488720),(1380,316932297315501115712523730970),(1381,1139543212648366288),(1382,1121528814205984944),(1383,136904768676024),(1384,136902151209136),(1385,118208238706830),(1386,1040455773166624934),(1387,1630433364417265706),(1388,932341340871843994),(1389,100615448510550),(1390,70374918914080),(1391,623997044324473750922187899052),(1392,851267201528234014),(1393,3514721),(1394,3394597262067920928800),(1395,3394561233270834855965),(1396,1085473625417785504),(1397,2744448),(1398,3449143),(1399,579412160262253579036209176718),(1400,576504738070741006),(1401,3416379),(1402,18136064199188363872485390),(1403,138548264124550),(1404,6862904954082770862138),(1405,76169447916704787734986908),(1406,981890282486972449),(1407,1040449725382910154),(1408,104580127104908851625443387),(1409,8634058129426230091926),(1410,3481903),(1411,1053947876525031457),(1412,8855274904080005603375),(1413,120406322266246),(1414,7084369466306188484638),(1415,2547999),(1416,2271889873847502041422045460684834),(1417,64474048483590812123112580156039102481),(1418,3547439),(1419,69823804979453883109982342),(1420,981890282352754721),(1421,869290946961080477),(1422,1139516820342284448),(1423,1040432131183337622),(1424,136905573982392),(1425,932333094467510411),(1426,69823878667341090608521391),(1427,1139516820207960209),(1428,96218407903247),(1429,87971601817747),(1430,102815075917971),(1431,12765628834200420999194),(1432,986391133402873998),(1433,1982651),(1434,576487143736950822),(1435,788217356300238987),(1436,14430003350),(1437,932341340804694166),(1438,1085473625686343855),(1439,986406526632845459),(1440,3383631),(1441,10551749296938616569873),(1442,3416411),(1443,136350046101534),(1444,1135013220848631854),(1445,1139547611231748312),(1446,4868357723079779336615812139311130),(1447,136351656714294),(1448,1139543209829310624),(1449,1044962120432017583),(1450,68916704772862491541774471),(1451,1035945575462789254),(1452,1040432130981970062),(1453,38689574294820702671994959),(1454,1134992872366907451),(1455,187),(1456,1089973374874558525),(1457,15503745190),(1458,13208413754460270542886),(1459,7933036814230610911367),(1460,810742502202245148),(1461,66196252509633430609363084),(1462,136354877939814),(1463,9334975834338937225364),(1464,14430150803),(1465,9150670557827942449320),(1466,134702658117778),(1467,869295345141883022),(1468,576478346570022926),(1470,1026926830530420893),(1471,114363102224523),(1472,96718788444595699669467183),(1473,8855414550312466382990),(1474,571997215260460432665081200814),(1475,96718788228417968880746513),(1476,71637267482341324170477710),(1477,76171219020309195453202601),(1479,64987400504012844940984455),(1480,5111763970090420414582973640474780),(1481,576527279736946744),(1482,113812742193233),(1483,1135037413930401964),(1484,16624574905800796888285198),(1485,9150639005139001679915),(1486,2028404384168011861222355525255174),(1487,6862832853051513225232),(1488,11142315338119445266446),(1489,869298093920854161),(1490,927847086824210465),(1491,936862532081139847),(1492,8633913992245169733770),(1493,13356465085309967097903),(1494,76171218835662161023672476),(1495,125908511481958),(1496,72846193157825370428661928),(1497,8892357580805304344770),(1498,720663362090942603),(1499,932333094467453063),(1500,96718529974000387191210001),(1501,8671005660219421614219),(1502,106115020226720),(1504,1040455772025577647),(1505,932341341543014539),(1506,13355929156954310008879),(1507,103366404595866018702090291),(1508,927828394320977935),(1509,1121502421430042769),(1510,1558295504352665629),(1511,932333094467485742),(1512,7416487435123968778406),(1513,1080959577744744497),(1514,1080943079768596527),(1515,1396207697464320022),(1518,972895730905194646),(1520,114363102093451),(1523,118211594494102),(1525,1572928),(1526,864726866609963040),(1527,932356186828955783),(1528,1026942225236975816),(1530,136903694680169),(1532,8892168412026620747834),(1533,1058442130840731787),(1534,576509136654090262),(1535,8855486620552029077654),(1536,2028404386284037923462673126735878),(1537,58337054090517623562469515),(1539,91281500151110780208930858),(1540,66498041301227763498385548),(1541,101166680899713),(1542,1572993),(1543,119310837670039),(1544,932353984919879819),(1545,1094495120471548054),(1546,1058466322915647686),(1547,4722830402015615115286),(1549,8855473083357954695207),(1550,576511335945879578),(1551,136128068501605072126751667837006543773702),(1552,127007620407462),(1553,1292566082363932698),(1554,16107659376),(1555,1121528813870252208),(1556,106115490054301),(1557,2028466291749516060052333485178886),(1558,1053948423730757738),(1559,1053947876390813729),(1560,1080949682140225564),(1561,38688873214930670927953942),(1562,10551803340134145040406),(1563,1040449725517127830),(1564,8929061902373466005673),(1565,936862535235395729),(1566,96217938968721),(1567,26296202859679909463449626),(1568,1657386792527921231),(1569,1585333594590093344),(1570,869295894494970001),(1571,1035925232752582790),(1572,1139516820946149533),(1573,601697498784172188944473235594),(1574,6789122477538799657095),(1575,968375087236645023),(1576,576493191252230170),(1577,576491542320398358),(1579,1121530463204868279),(1580,114363102478471),(1581,106114684551225),(1582,13577312604387052888111),(1586,9187573055923462799573),(1587,35364769950886800243834932),(1588,8296332496021207130562548075782162),(1589,824256049930616982),(1590,3408064),(1591,8560329705974331457736),(1592,1121530463808970968),(1594,103375627981416972908396614),(1595,94904624852840169098043423),(1596,1080992019110232231),(1597,12765561280205473407007),(1598,118211594469559),(1599,576478346570055702),(1600,11437373169657520209951),(1601,106114483200145),(1602,1040450275608510671),(1603,1121528814205984976),(1604,10551893412126692425745),(1605,1504253408134668358),(1607,1058442130840871051),(1608,981871590654828571),(1609,4722780864068108902429),(1610,119861331779735),(1611,544971292731113504),(1612,128106460790951),(1613,1094475876803010707),(1614,100615380738099),(1615,8486331036855090684078),(1616,9150449853946866901047),(1617,75264524556531677361733805),(1618,10552627581337849225230),(1619,136905372786883),(1620,100953275899579284265820174),(1621,7158129430352400441490),(1622,8855419042361449373723),(1623,4722659249284238802973),(1624,127008760782983),(1625,72542670448848202592682128),(1626,1085473625619144864),(1627,544999334170386520),(1628,1085495066498539680),(1629,118211594018951),(1630,66526359715872),(1632,1085494518957662409),(1633,1085473625686147217),(1634,9187573052624927908041),(1635,132506990485680),(1636,118761685827767),(1637,66526628151328),(1638,38884340828257813667862648739894386702),(1639,576510785451458589),(1640,7564079388915934544008),(1641,1089999768255258822),(1642,38689020838453094954303519),(1643,1135043460975173737),(1644,1040450275608289415),(1645,576510785250131994),(1646,11142342363015744405542),(1647,576493741612023834),(1648,828762947488833683),(1650,9298244509318174679241),(1651,118761684885527),(1653,564558995558641344821335548071),(1654,1085473625417687185),(1655,1121502422705299632),(1656,35738087718941),(1657,4464621008333423632416),(1658,9187564032778806075537),(1659,1080992019110371496),(1660,1121521666105114818),(1661,136902151110816),(1662,136904768684225),(1663,1139547610493149365),(1664,1612416766616059942),(1666,133057013751825),(1667,508942496047685664),(1668,27506087995559712257204238),(1669,7969817691493806293137),(1671,316949224232528779308175999008),(1672,132502963167313),(1673,136905573990583),(1674,53199119357155448965939336),(1676,13097638680886774136866),(1678,76473745663680668939780273),(1679,1044962122311327951),(1680,932333094467485841),(1681,932356186828841099),(1683,65892213129641477445771278),(1684,69521204585161304848138388),(1686,8966158069548157690003),(1687,708167595791243854139286085654),(1688,10551929453568162258958),(1689,109415461452963107158966287),(1691,1121502422705299616),(1692,41875732791404047301230847084618776759),(1696,103375627981416422011224082),(1697,1094493471136735379),(1699,5111783787106199801156788100366530),(1701,136354006221005),(1702,12617969311018801094687),(1703,86441553801713007995387935),(1704,1117020815256895700),(1705,105563720646689),(1706,851282596369686674),(1707,9298244509318241714379),(1708,133606837706953),(1709,7626502960196928499227356578775106),(1710,4722776342873476685846),(1713,7379494858986439647366),(1714,10551893420373096783894),(1715,73148646000651463796580390),(1716,1040449725315375251),(1717,1135035761440448555),(1718,136904701575337),(1720,1089972276840022070),(1721,96768432914478),(1722,5903674262249538740366),(1723,1121528812863496361),(1724,9335106457972940046507),(1725,1089968428347293712),(1726,1139547609419415733),(1727,1121529364297031849),(1728,596757225045801650684908077250),(1730,73148535509381643444011094),(1731,73449032767664997121982584),(1732,1000285777286429109445917474850),(1733,100616052662414),(1735,109413756493959),(1736,116009685147786),(1737,8412683685340961161351),(1738,1085481323206942862),(1739,123615100291544634567647238),(1740,117269494144196338226946082),(1741,122407096840658888262115334),(1742,1639371844329545772),(1743,122105197422654854925770786),(1744,106114684625056),(1745,15772074038),(1746,75264044855604722401665196),(1747,16616688747295328213842359873312120846),(1748,120407194755214),(1750,932356186829086859),(1751,981904030141407378),(1752,8486322025257252274310),(1753,71032878224384719387189382),(1755,1490998),(1756,73148535414770310765076503),(1757,1085463728604979342),(1758,806231754541260942),(1759,9135121246392914320891094153031535434934031302662),(1760,869295895300268189),(1761,932341891634348177),(1762,8117414157133615882380),(1763,1049465169229701254),(1764,8597218666330316988586),(1765,869295894964723857),(1766,16616952421097869300463539164922773535),(1767,10551947455322220896270),(1768,86871888756769),(1769,968388282986668167),(1770,8412584591307564245127),(1771,564559297937638673671957897362),(1772,873796744135131270),(1773,579413066993516285054074077322),(1774,824246703410520199),(1775,75263602214816145382760598),(1776,8633913992245169840270),(1777,10551893412126692392977),(1778,8412526042313250930856),(1779,8486470663288824971398),(1780,589390329183402365469699661432475378507790),(1781,1040432681274695830),(1782,73146875099735434166681735),(1783,788217906391597191),(1784,7158124910807975280774),(1785,113812541137055),(1786,96218006151303),(1788,810742502202261534),(1789,864790096045736000),(1790,16241082426),(1791,869295894897729693),(1794,69823436044572409724002442),(1795,72844938756707060769087634),(1796,8523413693231168536710),(1797,824250002012627091),(1798,1094503917571063974),(1800,10671497351),(1801,995415378779332754),(1803,968370137823658119),(1804,623997044361407791257462669479),(1805,131955220938833),(1806,138548934844507),(1807,75264487676546081145290911),(1808,1982554),(1809,837755298839748666),(1810,9335137971074227364009),(1811,69520060742900351029821599),(1812,1523770),(1813,27381252195),(1814,968361891486474387),(1815,73450730012249808406995078),(1816,7932924197847889428614),(1817,968374537145409671),(1818,7932924198398517723281),(1819,968383331963191431),(1820,510083890325488161882828259462),(1821,4178656753193337445729113929236614),(1822,138553096110173),(1823,869297544769216672),(1824,2028466291749516073564784185065478),(1825,6789199049178630766740),(1826,1121523863517569184),(1827,752189109372567687),(1828,87421241925678),(1829,1040428282691043463),(1830,96768768532615),(1831,9298280541963685331113),(1832,623997044361407791257462661287),(1833,8928935770787439362062),(1834,9335174027362191507637),(1835,16980525114),(1836,8892357580805304238225),(1838,13355929156955920621615),(1839,1121523315976298665),(1840,224308224491572),(1841,8043694749126906568850),(1842,1058466322915647630),(1843,9187347846252058771629),(1844,16980525146),(1845,16913465473),(1846,1121502422369714342),(1847,118761685573767),(1848,8043618171440365453455),(1850,851277098341736614),(1852,5801308944722386652897029327806496),(1855,70428415436174596618125454),(1856,9187564043223428407462),(1857,16242139194),(1858,6752183951195412414550),(1859,1139516820946280621),(1860,96768768655499),(1861,8929061902373466046630),(1862,15771877406),(1863,8523269566496677159081),(1864,1121515066753458342),(1867,128104850071694),(1868,12322888959833657434129),(1869,8634058125027780444298),(1871,1094495120403849351),(1873,1582191371073917348503010435743750),(1874,1080977172481056822),(1876,138549069578273),(1877,9187564045974489211056),(1878,1139516820946329776),(1879,1139516820879220912),(1881,138552290705489),(1882,927827294809628700),(1883,8744810635517526139046),(1886,16980525162),(1887,27381284963),(1888,1982570),(1889,720663362091008139),(1890,16175112368),(1891,1135033563759697991),(1894,101167351849095),(1895,824246703410618515),(1897,1094475325906346131),(1898,4746653365566915461945481910894726),(1902,15680196381248863199246),(1903,936862535235526801),(1904,100616052662426),(1905,69822624248208381634142346),(1906,8929066392227318743174),(1907,1085481323139948679),(1908,118210453299342),(1909,58639691477383589835980938),(1911,12987084338676909056032),(1912,1121523862846480534),(1913,106115490054177),(1914,1117025763930808425),(1916,8412584591307564245134),(1917,16309026880),(1918,8671005660219421368459),(1919,107214665932886),(1920,911198831244116019300633542704),(1922,13355924648408021327914),(1923,10551803340134145040398),(1924,62871780364736984255660168),(1925,74961997935707891241967775),(1927,9187564022332975931565),(1928,14508844018487257410486289),(1929,8929160991461879169102),(1930,118209849516210),(1931,11142090152090762821673),(1932,133052987965608),(1933,124806650757288),(1934,1139543750994272301),(1936,1026919682631073959),(1938,869297544769167533),(1942,1121528812326690992),(1944,18777373889420711876228171802628988962),(1946,8855148803289835233310),(1948,1040432681274720431),(1954,1121521114201645228),(1955,1053941280395296874),(1956,1026919682631098536),(1957,8486430115490425069607),(1958,981870484633411611),(1961,101167352037511),(1962,8633913996085943459883),(1963,411078048925822023393198867443441444667426),(1964,8782736489774992637541603795533838),(1966,73145915760947314608390278),(1969,70729023428980979902242951),(1970,711654509138894875),(1971,1089958530797150351),(1972,1135013220513546397),(1973,9150512881256066572303),(1975,106115490054303),(1976,11437247068317056942099),(1977,1121523315305357481),(1979,8929093428670369226921),(1983,1080969473349263407),(1985,4868293345967603203088656224075916),(1986,869298093920878737),(1987,1085463728873529489),(1988,133051578507402),(1989,8744693534779314937998),(1990,932332544376094859),(1993,114363102445583),(1994,1040445877024596103),(1995,788217906391629969),(1997,932341891634380939),(1998,8523413693231168536719),(2000,87421711687819),(2003,1121530463808970936),(2004,8412692695292820635790),(2005,87421711704206),(2006,3383424),(2007,576496490458316832),(2008,1094492919300546707),(2010,12953493661),(2012,1121529912375124149),(2013,1121502422235340957),(2014,117570471175457090184601610),(2018,75264524651099022461124785),(2019,1753174),(2020,106114684625055),(2022,247607957310063223079140941863),(2024,122406174417886809864421391),(2025,1139543212648169648),(2027,3539072),(2029,11585037196439035723823),(2034,103916131229862),(2035,86441553765684210439553055),(2036,109411771653779054783848495),(2038,65591900280287259140407436),(2039,747786512751789650465547075598),(2040,1089968428348186736),(2042,3288653839),(2045,869293696008462448),(2047,1121528813870096557),(2049,1117012562409136157),(2052,1121528812259319953),(2055,824254950418817166),(2060,6490985146439458115534816635379744),(2061,7158165463545855164550),(2072,1121528813870317752),(2073,8043744286519219970071),(2081,6863008500583537827867),(2082,66498483964537087903039633),(2086,6789217058629136597128),(2087,264946673867810079443064709137),(2088,100949475365900790123339790),(2089,127006680727726),(2090,133605092679861),(2094,6789163015433138372753),(2095,85771571175457),(2097,136905506881717),(2098,13872496536164938293303),(2099,13208332681419566997542),(2101,1012665177679264895597375979554),(2104,9187437916593795080342),(2106,1080962878159519856),(2110,70728027219221609805037674),(2111,1396198901371297830),(2113,122407096840672632358789126),(2119,1026919682966642856),(2120,837755296490463263),(2122,138555109851225),(2123,8892353066758370107560),(2124,9150639005135377129515),(2127,106115489988753),(2128,16913399937),(2129,8855491099955487432747),(2130,86447494243346119557120014),(2131,139101174407328),(2132,1040432681274704047),(2133,132504104665233),(2139,1139547609419407541),(2140,8929174493463661822102),(2142,869298093786652817),(2143,810742502202146832),(2146,932345738918355089),(2147,1121502421430018193),(2150,747788327321254800621033611302),(2151,8929075414271926919334),(2154,869295894763380881),(2156,8043649714780571410522),(2161,1135026965347295259),(2164,8412584596254762442891),(2165,133054732566609),(2170,1040450275608486038),(2173,8412692695292820635663),(2174,69823878775441777262977166),(2175,1103514962096447634),(2182,1135013221654397085),(2186,9187564043225643098295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b4605855d2141 0x3041e881c1088f 0x3041e884468383 0x1e3411388fc888f) (w 0x12b20e0c1c1088e 0x35f45478359181e 0x39b40f98519049e 0x111e06083d10762)) (q (w 0x5cc34286c91751 0x33bc20a83aa82e7 0x1f3a256c0c11cce 0xb3c54783ab1d0e) (w 0x157606083d11a3a 0x9d41d5875f088d 0x70435044479d0e 0x3abc3d7863f0c27))) (q (q (w 0x111a31fc0c107a2 0x157416780c107a2 0x1d8c0e086a10c7e 0x3b3401a8172859f) (w 0x37ac1d38b631bb2 0x3041e882751e72 0x2dd469c8e9082e7 0xe843b28e4d1df2)) (q (w 0x184c0b982cf0e7a 0x39b41d8810d074e 0x111e06083d11d9a 0xe047488cf70ea5) (w 0xb3c1e8856f1eee 0xe9c736861302e6 0x376c677455d8182 0xe8476684471baa)))) (q (q (q (w 0x13241d383d10e7a 0x30430981730aba 0x39b41d8810d15ee 0x111e16780c107a2) (w 0x14fc4318b410839 0x406c525814f0592 0x1d9c71e83ad111a 0x1ab470c8dff0e26)) (q (w 0x115425683890406 0xe8404182fd19de 0x7cc28c82cf0e7a 0x111c418827304d6) (w 0x304309817307a2 0xc9c4498cee8abb 0x9ac06084c90756 0x15743098173088e))) (q (q (w 0x38643148af68993 0x5cc1e882cf0992 0x184c22382730182 0x269451189288993) (w 0xeb469b8203024e 0xccc0e0876b1ca2 0x1db42b78389089e 0x20c42648765059e)) (q (w 0x3041e88173088e 0x5040f985190c26 0x13243b28e51075a 0xf443098173088e) (w 0x1ea20b9c2cf0182 0x28cc35044479c36 0x5cc0e0821d033e 0x132471e84468993))))) (q (q (q (q (w 0x7cc28c82cf0382 0x222c1108a32888f 0x5cc0da81c10fde 0x2bac8284447888e) (w 0x49c5ff8ef08993 0xf442b7824f16f2 0x157616781c10182 0x7cc045863f8ece)) (q (w 0xf447da856e8d47 0x28f22b7c2cf0182 0x132450546c9859e 0xb3c0e086a30d92) (w 0x349a351c1f30116 0x10722b7c1c10ade 0x377c6f3441d95d6 0x378c39881270b9a))) (q (q (w 0x21045a08a9510c6 0x1b2606081f30a32 0x1b8e52284d91435 0x1d9420e86c90bc2) (w 0x5cc00286a30ade 0xb3c0e085191c36 0x2d3220ec1f30116 0x15bc50a8cad0eca)) (q (w 0x10740f9808b0a32 0x281476e87848adf 0x10742b7863f146e 0x7cc28c8e1b0116) (w 0x24a416788e30382 0x266220ec447059e 0x1d9c2f089a109b2 0x265c2ae86c90eca)))) (q (q (q (w 0x7040b980050992 0x2324045899f1346 0x111c20e890d03e6 0x1d643438866883b) (w 0xc2c3b78e3d02c6 0x9ac1d584ad0806 0xadc612850d1e4a 0xb3c39e83a10c26)) (q (w 0x1b431681f302e6 0xade06083d1083a 0x184c13583330959 0xadc06083d100da) (w 0x10761c4857a8807 0x1cf41d0883104d6 0xccc67781730146 0x9ae15b80c107a2))) (q (q (w 0x3f9417f82b10861 0x33bc22a822904d6 0x3041e883330146 0x100c15b8173059e) (w 0x1072051c1c10d42 0x20c462382fd051e 0x9ae002873d0742 0x39b44b68dd70d41)) (q (w 0x80c69b845504d6 0xf4439e83a10146 0x3400881c10182 0x5ac49140a382e6) (w 0x15428b860910ce 0x1b1c6478bfb19f2 0x1a1c342865d0d82 0x3a443a98203181e)))))) (q (q (q (q (q (w 0x2dd46c38d370076 0xc9c59283331bae 0x184c8548e8f0616 0x39b41d383b1024e) (w 0x1cf41d081f30a32 0x440e080c107a2 0x5ae0518173001a 0x28c0b582750d41)) (q (w 0x33ac59e40a38382 0x28c39e83a1066a 0x1b606083d100da 0xeb403681631005) (w 0xe84787862d019a 0x30432383d10e7a 0x88c471406d8146 0x33604d808d1252))) (q (q (w 0x58e06083d10569 0x1d943928fff15bd 0x33bc051864707a2 0x2a8c54e416b8182) (w 0x5ac5228d6b14be 0x26a406681631252 0x1b4051864713ce 0x33bc20281f305d2)) (q (w 0x3041e884550406 0x303c669416384b6 0x327c7e2911507fe 0xf440f98519075a) (w 0xcec1a083ab0182 0x361c294416b8146 0xba41e8873d02d6 0x304051833b0682)))) (q (q (q (w 0x1d94294416b8fde 0x58c3f7816b02e7 0x5ae0b987ee82c7 0x55441f8e991415) (w 0x28f423188e30fda 0x3341858345022a 0x276c2278e810406 0x1cf46bf90cf1d16)) (q (w 0x49c73681f30dd6 0x29144d483d10762 0x33606080a30c8e 0x1cf419d83411b0d) (w 0x45605180c107a2 0x35940b9c2211251 0x80c7ed880d0f9a 0x4546778455080a))) (q (q (w 0x26a40b58a45019a 0x7cc03680a30c8e 0xec40938e6d069a 0x33606083d102c6) (w 0x282c24587a50c6d 0x37406886b1147a 0x1a1c12d853901be 0x1c3c04183010e16)) (q (w 0x37fc44982d705c6 0x191c0f98519049a 0xcd48548455167a 0x3041e880cd1116) (w 0xf3c21840d18146 0xcd422a8b3d0c8e 0xf4403680cd1116 0x1b606880a30182))))) (q (q (q (q (w 0x33b420f87750755 0x7cc28c8ecd00da 0x28c066888b167a 0x1b606880c107a2) (w 0xc145bb83cf1e91 0x1cf41d080d100da 0x222c19a8455167a 0x3041e880a3019a)) (q (w 0x222c19a84550442 0x28c06083d1019a 0x24a487189b080db 0x6e402b81dc8147) (w 0x89c58d4057837e 0x27ac0cb89948183 0x65c59740cd922a 0x3761478c6a81a3))) (q (q (w 0x39a06fc05d037d 0x39e4fd8a4b0dc6 0x2bc208ac5871089 0xc8c3a5416389b2) (w 0x6e6586892682d7 0x29220dfcca112e9 0x7064c489bd0776 0x7a20f9c60f1045)) (q (w 0x167c39d426b8f9a 0xad609e8656851f 0x26a215bc12718fd 0x37c0ed42cf96ba) (w 0x15c0eb405580aa 0x37e1988bb080af 0xc2217ec48b0b65 0x86c6ee42ff914a)))) (q (q (q (w 0x376415d82fe8743 0x37ac79c82750276 0xccc1ed8eac8577 0xe9e67c8cfc85ff) (w 0xeae2ce8a5b1b01 0xf3e4de853f135d 0x80c09f802503fd 0xf3619883cc87a3)) (q (w 0x37e208cc4b30231 0xda2201c329065e 0x1d3438f441d821a 0xebc6a1835f1f62) (w 0xd7c2be8d2d0cb2 0x20dc37d43af9a86 0x148a223c6890c6e 0x3d94475446389b2))) (q (q (w 0x12b67a68999030e 0x16c2264c2ad13e5 0xab466f450d8f9a 0x15be821897e8abb) (w 0x31b43ef850d11a1 0x1bf2286c09b09b2 0xc5c37c45878a86 0x14d403087088b3f)) (q (w 0x337a2d8ca8915fe 0x23822f0c18d0816 0x1c7174613842e 0x3ad4307845e8c5b) (w 0x238222fcadd14fa 0x20b231fc9010436 0xf6c71f46a18962 0x1ac60968f708d47))))))) (q (q (q (q (q (q (w 0x1b065668511184d 0x1b1e2408bb31e59 0x1b262b885df0b89 0x29f237ec69f212d) (w 0x3b743e547038ba6 0x1c3e6f185410116 0xc246d880370855 0xab4443442b817a)) (q (w 0x1c965f08f8c8e27 0x3e1c6fa81390a05 0x149a281cc3d1f2e 0x3f3466f4737907e) (w 0xa7c266474d94ee 0x13361eb8f52853f 0x26fa3b9c0b71c95 0x1b477d477580da))) (q (q (w 0x12ac37d47758eea 0xc540448de88957 0xd2e036834a8eef 0x25223b6c76d09e9) (w 0x83c491477b97a6 0x1ebe13984cc8f4b 0x12023bbc7771fad 0x5f426187550b4e)) (q (w 0x9f418c810119f2 0x1ebc1eb81450016 0xdc1378279005e 0x37b2014c4cd0052) (w 0xb45d34101800e 0x2a4c6688b6682fb 0x2a4250800b154a 0x1b46ee80ed007a)))) (q (q (q (w 0x9f60a2881b0406 0x35a261c3c92099 0x2a4c09081790b3a 0x345403b82db01d6) (w 0x133624c85ea81af 0x251c68580390242 0x130c06b800904de 0x9f443981c301da)) (q (w 0x80c1a580a9007a 0x514014806d0016 0xb9c28981d881af 0x1425440ed80f6) (w 0x126402084ce84fb 0xb9e18b878a8083 0x17ec2fc85890ad5 0x336c54d883510b2))) (q (q (w 0x1e24616434b8f1a 0x371c7444499981a 0xb5c15f86db000a 0x2cf419a8e4f1406) (w 0x1bc5bf80688953 0x1be0528be109d2 0x32f2289c3171291 0x4022cec3170e96)) (q (w 0x67445045eb828a 0x50c39a474b833e 0x12ec38a8cc08e6b 0x12046628abb0902) (w 0x17746328c711696 0x1a6c6538ec50d82 0x3c8478d86cc8977 0x1e2e18c84808e2b))))) (q (q (q (q (w 0x1c6411e814d186d 0x87403d8c088f5f 0x2e405987ae80f7 0x1e2a3d7c66721fa) (w 0x2ed23c5c49f175e 0x108c00947cb843a 0xdec84747cf883e 0x8f405b8ba88fdf)) (q (w 0xecc06e87ee9007 0x7da06ec2fb1dd6 0x4fe05b813f14da 0x7fc100821d14d9) (w 0x3c144a741f782a6 0xc1217dc231046a 0x169402a81db00b2 0x38b44344055801a))) (q (q (w 0x29323f7c7b11f42 0xa6422a480d8eaa 0x384477281fc9037 0x1232411cb2d1ece) (w 0x3f343a68c53080a 0x3f5c58a82f505ee 0xed43a6839c891b 0x20c62298455080a)) (q (w 0x3f5c3ff848d0616 0x3f5c3ff8830891b 0x20de0138fe69063 0x20d441ccab111fd) (w 0x10140e3855d0846 0x21644ab845308aa 0xd2c52348359536 0x262c18583450e26)))) (q (q (q (w 0x255c001884700da 0x8ac51c883513ba 0x23c09981291b72 0x336c58a80830036) (w 0x9c7eb80e318fe 0x65c4fb806d1316 0x2694492852912de 0x38a1a5ca171666)) (q (w 0xd2c46f820d0112 0x2ccc4d2896f124a 0x31221a5c529142e 0x174c47f8a4d07c6) (w 0x152c3138ccf106b 0x2d440e38c4890cf 0xf1c307822111fe 0x2b8c0138647149a))) (q (q (w 0x71c228488d9536 0x20c419f8f190842 0x7fc0fe81270306 0x237c11180ad164e) (w 0x2b8c4468a4710ce 0x25bc51489dd1536 0x2ccc4d2806d1316 0xd2c0138529142e)) (q (w 0x8fa418ca4f13ee 0x324c15582ad0966 0x1ea456e8cdb183a 0x23fc51c860f0b2e) (w 0x21a40c186a91ad2 0x50c04180b303f6 0x28a41108ee91076 0x27dc013806d1316)))))) (q (q (q (q (q (w 0x7da11fca17140e 0x20c411f41f78172 0x2ccc4d2896f0696 0x14f408a423f8a52) (w 0x183c6678bcd15ba 0x2b8c77788591452 0x118c76041159536 0x8743f790eb0582)) (q (w 0xd2e54d883f0a32 0x43ac07e82230919 0x333c5e681150a3a 0x23fc0c6860f1926) (w 0x28a44ee80270696 0x216428c806d1316 0x269208aca071536 0x1f3450b8b33106e))) (q (q (w 0x14a44b7823f1536 0x2c9c0e390aa8447 0x146429f90eb148e 0x333c41a8a7c838f) (w 0x9c5278221038e 0x8fc1118925022a 0x26944b78a170a52 0x14a47eb41159666)) (q (w 0x220c69941c7952a 0x452111c78516f2 0x145417941158f46 0x25bc20482c7134a) (w 0xc345328115137e 0x1e1458289bf12de 0x239a11fc115181a 0x359c63b8285072a)))) (q (q (q (w 0x35744b78a291482 0x4546068027134a 0x29542a3859e8697 0x3f443c9888913fe) (w 0x31ec2fd860b01fa 0xd2c35a853309a2 0x26942048d5d032e 0x1e143d38a9b10b2)) (q (w 0x3eb43b888b515e6 0x20c2898d0706e6 0x26c4fb8095011e 0xc5c4ee8fd71bd2) (w 0x30345148957004e 0x12364b78115137e 0x1f8c1228285055d 0x31fc07e85fa855f))) (q (q (w 0xabc6cd879d01fb 0x216435a853309a2 0xabe3c28b051536 0x13045458ac501ed) (w 0x4a4095898b140e 0x28ac0c88c7f024e 0x285c08a8027181a 0x1bdc35c85f88983)) (q (w 0xa34307818705e6 0x29041228411050a 0x1e9c54d8859055e 0x341c1b98785160a) (w 0x25404780830a26 0x3f5c6f4809b13ee 0x255c013831713ba 0x4544df8c0d1452))))) (q (q (q (q (w 0x12341f3881512de 0x10408d8346855f 0x1142e6818101e2 0x1614305848115ba) (w 0x3e0c416807900d6 0x1bdc11285470d0e 0x103c16988ff0b3e 0x28ac51489dd0586)) (q (w 0x1e9c68386eb13be 0xc5c7d687710f0a 0x9c4b78513076a 0xabc08a8c0d137e) (w 0x254047879f142e 0x27dc3d184c11fa2 0x37a437580830136 0x9c18b89dd1fae))) (q (q (w 0x4544df8c0d1452 0x27fa020c95712de 0x12ac53e8585096e 0x1e4c02085391526) (w 0x2544fb87a30982 0x37a4041809b011e 0xc5c7d68fd70ee2 0x28a44ee89570dd6)) (q (w 0x30344b789df1456 0x10608a89bf004e 0x2a6c42c819101f9 0x174c2d3880c81fb) (w 0x374c2408a071a52 0x1394459886907fa 0x3d407e8a1708fe 0x134429a89df1456)))) (q (q (q (w 0x10452385570a66 0x30340138949076a 0xabe2e68115137e 0x39944d28bc51481) (w 0x18342828a170ede 0x25bc51489dd13fe 0x45460687851106 0x29340848a4e8587)) (q (w 0x1e4c16185d9068f 0x29f42e6858d055e 0x2a6c57181df0c96 0x155c29984d10a32) (w 0x2540478041148e 0x9c7eb89dd1bd2 0x26fc6068a2912ae 0x262a161c96f022a))) (q (q (w 0x127c25083bb013e 0x4544df8a070bb6 0xff41e3834687fb 0x12cc31e854d08d6) (w 0x2b8c52380270b9a 0x146408a8c0d1536 0x1d8c3af834a868f 0x293c1bb8a4d047e)) (q (w 0x214445d8c751316 0x22d457988b714d6 0x25245328373076a 0x26fc0138c0d1536) (w 0xb4c35e423f822a 0x19c4178825f0caa 0x281c24f8a390cea 0x153423484b5047e)))))))) (q (q (q (q (q (q (q (w 0x211c1a3864909fe 0x21bc44e884310a6 0x77c7e887930006 0x21d454d8ae30192) (w 0x14643c28883116e 0x14d4241853309a2 0xdcc0208a470aae 0x254047894914ca)) (q (w 0x9c7eb89dd1bd2 0x26fc6068a2912ae 0x8fe161896f022a 0x374c503812b0b6d) (w 0xabc50b847f10d2 0x9c11f80f501fa 0x4546068a9b10a2 0x14d4241853309a2))) (q (q (w 0x8fe0208a470aae 0xc04780ff1d05 0x15b473288471482 0x28a44ee8957142e) (w 0x4544df802712de 0xbb456b8a4081ff 0x293c0f48fd30e16 0x4c42c480ff0be2)) (q (w 0x22ec2db85b30256 0x220c42887cd12de 0x120c29984d10f0a 0x2b8c324830b0a6a) (w 0x4540138c0d1536 0x3bc03584f481ff 0x3f4c38582250dba 0x17b43078a4f11fe)))) (q (q (q (w 0x1202157c5570a66 0x1394161c86916e2 0x12541578a1708fe 0x192407f8a070942) (w 0x2b8c01389df1456 0x14cc08a8c0d1536 0x10452385570a6a 0xb0a07fc23f0616)) (q (w 0x277c51584a1092a 0x1a1c01481028587 0x355c3278a3916ae 0x174c5268109184e) (w 0x399427282c3140e 0x146408a896f08fe 0x155c29a84830a66 0x1ac3b641038b9a))) (q (q (w 0x23fc11280ef00f2 0x31ec2fc89a5030e 0x3fc0818a17055e 0x14cc268823f0616) (w 0x21d454d885903be 0x155c08a8c0d116e 0x3eba07fc041148e 0xed40d28103880a)) (q (w 0x46c0bc80d901aa 0x373c4d288ff044a 0x21a454d87cd1556 0x2de409380a50152) (w 0x26fc01380ff0106 0x75206cc115181a 0x5e42b080d50c32 0x3a0a084c2250236))))) (q (q (q (q (w 0x285c08488ff1e0e 0x21a44ef8a2b01b2 0x2de409380a50152 0x3fc04181e90306) (w 0x303454d87cd004e 0x183c71040d9822a 0x9c60685cd0c92 0xed432b4109822a)) (q (w 0x75420280d51016 0x23fc112811b03ae 0x173432486090212 0x21a4093818301b2) (w 0x2a40528b7903d2 0x26fc01380ff0106 0x303454d8ae30f9a 0x4846a840d5822a))) (q (q (w 0x3c644a383d30542 0xbc07984c300ee 0x186a06cc225007a 0x36407840ff844a) (w 0x89408d816f10d2 0x20ac2c2848081b3 0xefc0bb8d9f008a 0x75c202880b076a)) (q (w 0x329407f806b01b2 0x29bc67c8a07149a 0x77c4ef8a2b0d06 0x37a4185863b024e) (w 0x28a44ab8fd713ba 0x25bc04d81e90306 0x14ec29c82250f9a 0x3544fb8a7d0a7a)))) (q (q (q (w 0x2a6c57186490c12 0x4544df8027181a 0x75c1da810281b3 0x11c78c40ff82f6) (w 0x3cc240803100ee 0x28ac01e896701e2 0x145a023c22513be 0x10c2408f190dc2)) (q (w 0x3bc0798061008a 0x47c023886900d6 0x36407f811b0242 0x29f432485390c12) (w 0x10452389df1456 0xc2c31d812715c6 0x255c7eb89dd1bd2 0x26c0f481831452))) (q (q (w 0x9c4b780d513ee 0x303454d87cd137e 0x1d206cc225022a 0x120478c80ed03a2) (w 0x17c03080450086 0x21a403580ef01e6 0x48408f8e59008e 0x8944ef8a2b0236)) (q (w 0x3fc30e8a4e8087 0x3642e680430ac2 0x291c4ef8a2b044a 0xc2c31d81270082) (w 0x255c7eb89dd1bd2 0x26c0f481831452 0x9c4b780d513ee 0x303454d87cd137e)))))) (q (q (q (q (q (w 0x3c1c6fe4041822a 0x104021c8ff030e 0x3544fb809b03d2 0x30344b78a9b0f9a) (w 0x1dda020c115004e 0x25bc51489dd12ae 0x4544df8027181a 0x2fb2020c04111be)) (q (w 0x11e08a89bf004e 0x167c25b828d0e55 0x17e3c287a70956 0x1d8c30f82851acd) (w 0x454606895705a6 0x1d6527837312de 0xa144c581a11acd 0x4544df8c0d0772))) (q (q (w 0x104492821912de 0x176413183c281ab 0x20b44008d670ca6 0x1f4c1f38e5d10e2) (w 0x27744ab88130f42 0x290408a8c0d1452 0x23fc06a837312de 0x183c02f80751e3a)) (q (w 0x220c1b9858d0c1a 0x1e1455b87a914fa 0xc54023875f1482 0x25bc51489dd12ae) (w 0x4544df8027181a 0x3d72023ca4f0a72 0x87c7d0805f9f12 0x1d602089251c22)))) (q (q (q (w 0x237c03a8ccf11fd 0x4540138c0d008e 0x2692023ce210a72 0x1eac41188ff00fa) (w 0x29047eb821f00ea 0xc2c18a8fd311be 0x11c0208925181a 0x341c5238a17149e)) (q (w 0x4544df896f004e 0x26fc0138c0d14ca 0x11e5278761022a 0x1f67d58bb510d1) (w 0x87c03a882316c1 0x1044928115137e 0xb042314075808e 0x1d450b89f721d6))) (q (q (w 0x1e8c4b78a9b107e 0x1f206ac115181a 0x2abc10c80831076 0x10449289a516c2) (w 0x1d446f8315008e 0x30347eb8b15137e 0x290406a896f022a 0x293c3af8a4f0ec6)) (q (w 0x114458e84908083 0x11e02082211412 0x1a241dd86b7192d 0x228c4df8a2912ae) (w 0x1ada03acc0d1f5a 0x1f65148957086a 0x28ca06ac5010fa9 0x37d402f80d9833e))))) (q (q (q (q (w 0x262a02fc0410432 0x163a076c3bb028a 0xb34203879b0516 0x22dc64b8faf14d6) (w 0x26fc6068a2912ae 0xf741c640ff9132 0x2f40f489248207 0x337a084c0410106)) (q (w 0x1ccc3c041158a52 0x5be2a98bb30c3a 0x24943be821900fd 0x3ec08f81e7071a) (w 0x33fc526873f0fea 0x237c1a68a291316 0x47c081407f876a 0x40e1dd8a4d0e5e))) (q (q (w 0xcdc37f86dd00fd 0xcc41958f190206 0xd340208335137e 0x29342e9874080ff) (w 0xe3450387210e5e 0xed4343811f1e2a 0x2492081c1031316 0x27dc644817980be)) (q (w 0x1fc081870502de 0x3c642048b611292 0xcac19889bf11be 0x28ac1858335066e) (w 0x1f3402083e713be 0x10147eb881f1536 0xdbc1a688b714d6 0x49c1c98d7080ff)))) (q (q (q (w 0x5e2081c3b5069a 0x2a6c3e6810303ce 0x18d44618a0682df 0x1d242bf80491472) (w 0x1d0c526869b0cda 0x1d843908a1702de 0x187429c8a410f02 0x331c38586870ebe)) (q (w 0x20fc4ef8a2b0e0e 0x12645b8a6b1536 0x169402c812103b5 0x4245c48305057e) (w 0x1de450b893913ee 0x1044ef8a2b0ec2 0x1b6452086df0d9e 0x1af454d87cd09a2))) (q (q (w 0x12436786d91482 0x101403f83e716c2 0x220c5278c5119be 0x19bc32940498f0a) (w 0x3adc35d8f6304fe 0x290402086cf0dbe 0x14e430487a880b3 0x208402c870b0f02)) (q (w 0x1d0c2c787211132 0x29ac3af83850d0e 0x1b43c28883116e 0x38941da8647149a) (w 0x26fc0208a4f167a 0x10141b7807f0092 0x293c1f38cdf18a2 0x1fe12682948093))))))) (q (q (q (q (q (q (w 0x31fa024c5290091 0x303462889490206 0x2b245b08179137e 0xc2c1f38c0d137e) (w 0x293434982448207 0x1b3c1658e551056 0x1bec37c8687096e 0x1dc43d586090b1a)) (q (w 0x3f5c53e87a9111e 0x255c294854b1f5a 0x291c5278a2913ba 0x10cc6bd830b0092) (w 0xcb41938f1906d6 0x23fa081c0410206 0x11c113892503e6 0x337c50b840508a6))) (q (q (w 0x28a44ee89570ec2 0xeb2023ca4f0206 0xf9413f416f87ae 0x281c2f28d931b8e) (w 0x49c0b7898b1172 0x61e0848a2b03ce 0x1f43fa83c11291 0x61c5268ef500ea)) (q (w 0x17c49281e701f6 0xd343e68109060e 0x10242038b6114d6 0x337c45b8c511536) (w 0x28e408183e71452 0x26fc0208049148e 0x2b42023c529008e 0x36fa03ac103080a)))) (q (q (q (w 0x7a4190812f0122 0x17c4928dcd18fe 0x1d44df840916c2 0x28a44ee89570a52) (w 0x11c4fb8049148e 0xadc492407587ce 0x1b4606805f02de 0x262c03689bf16c2)) (q (w 0x71c1a683e700ea 0x14a46284075822a 0x1e1c628407580ea 0x1245238075149a) (w 0x1f429f8f00822b 0x3eb41b78a6b111e 0x293477a8cdf116e 0x1d408a8a4713ee))) (q (q (w 0x26fc6068049008e 0x262c183806d04ea 0x1040f488b90106 0xcd468240498206) (w 0x1d602089bf1af6 0x37aa081c37b163d 0x85466741158282 0x25c07e879e82df)) (q (w 0x20f426c84630122 0x20f429086a10f0a 0x19c56041878f0a 0x19c74d41a18a6e) (w 0x5e20d2cb570f2a 0x104182808301c6 0x36120e3c529004e 0x20c0248047024e))))) (q (q (q (q (w 0x38c0cb8d5d0546 0x2a6c3e68a2b038e 0x9c3d4860f11fe 0x61c4fb8e570a52) (w 0x163451489dd12ae 0x1ea4527860d14fa 0x25645208529004e 0x1ea430788ff02f2)) (q (w 0x293c73480270a52 0x1261f48ab8808f 0x281c2d7805f1ca5 0x96c33a84830e72) (w 0x14a445b8875004e 0x89c50441798b9a 0xec401b809e830f 0xed40a485c91bd6))) (q (q (w 0x10464b89491316 0x281c023830b0b9a 0x9c2948a7d0ba6 0x23fc6678a16806f) (w 0xcb478c8fb50ec2 0x293c01b89bf064e 0x9c2948041149a 0xf6c5fa4037808e)) (q (w 0xcb45238f190df6 0x223c0208335064e 0x14a453e85cd1f5a 0xdc023830b004e) (w 0x1bec7f88f18838f 0x35f43ac86870536 0xed4527830b0082 0xdc0e389bf1292)))) (q (q (q (w 0x29f42e680470616 0x14a47d6888f004e 0x189c3638a46806f 0x1e0446f90eb0e5a) (w 0x76c16e82e500ee 0xd9c088810716de 0x9c4ef8a2b04a6 0x169459b8054808f)) (q (w 0xd5c3c086ff2036 0x1cbc67f8a8f06fe 0xeb40238f190ec2 0x30e44ef8deb0202) (w 0x357473440478082 0x156093805f124a 0xdc7d68863008e 0x18244a483b5080a))) (q (q (w 0x2ccc4d28b6115ba 0x293c013852914ca 0x112c64c8ba8808f 0x22ec503875f159e) (w 0x20c4fb85350906 0x17c4928da71b9a 0x27744ab80471316 0xdc29c80411452)) (q (w 0x26945278949076a 0x14a45328b3316c2 0x16242da4047804e 0x5246ae8a070c2a) (w 0x17ac04f8deb024e 0x91402f8829124a 0x293464b83c11316 0x2d842058409008e)))))) (q (q (q (q (q (w 0x2b7427f8b33134a 0x213c0208a2912ae 0x29941b98037116e 0x9c2948949076a) (w 0x174c0a48a06808f 0x2d8402a8a4e838f 0x9c2948a65134a 0x147c27a8f1280ab)) (q (w 0x120c0bc8b6f0106 0x3408881070ec2 0x3c6412d90ff0cea 0x30e474583ad0d0e) (w 0x42dc3ac875f0eaa 0x14e429488b710ea 0x37ac51c85cd006e 0x17ac04f41798082))) (q (q (w 0x1546f58179149a 0x293c4a483b50082 0x14a45328b61008e 0x31ec7344055804e) (w 0x20c4fb853309a2 0x17c4928da71b9a 0x26945b080551316 0x2d1451489dd12ae)) (q (w 0x14a45328539116a 0x11c31e8a4f004e 0x27a023cb33006e 0x15685483b104e6) (w 0x1e4402fc4b513dd 0x9d485c87bd0e8e 0x406080809f0cde 0x1a1c0bcc70d148d)))) (q (q (q (w 0x4040e387470f22 0x255c21f82cd080e 0x22dc53580270082 0x14e42948fad1032) (w 0x2694023830b006e 0x154076809e8203 0x1d8c08083b52152 0x2934023830b0082)) (q (w 0x1f6379807c80ab 0x1fc12d804900b1 0x1d7c385870d13a6 0x101c410807d148e) (w 0x29ac02089a501fe 0x1e1444188b715da 0x10fc18584330a72 0x2064013898b0776))) (q (q (w 0x14a402a87631f5a 0x1265268047006e 0x14e4241851b0789 0x370c46f405589a2) (w 0x291c29f854b13ee 0x16629c804113a6 0x152c4fb8edf11bd 0x1f629c80410a7e)) (q (w 0x27dc2ee848b140d 0x1b7435689d5216e 0x291c3b0870b0dbe 0x28e433a848300fa) (w 0x1d7c02c825b04ea 0x1044ef8a2b0ec6 0x14e429488b710ea 0x1d8c4e94059806e))))) (q (q (q (q (w 0x1af402a867504b6 0x290451c8a030546 0x1c2c7e98c270d9e 0x22dc43a8041079a) (w 0x14e429487851106 0x1561858059006e 0xa8c26886bd1d79 0x237c05783050a66)) (q (w 0x14fc2a586f113ee 0x220c0208055148e 0xdc29c85290f0a 0x1bcc0bc40558616) (w 0x14e402480550d0e 0x11e023830b006e 0x1261398275013d 0x3c22023c047149d))) (q (q (w 0x93414990c70102 0x320c41c8a1680ab 0x1542688f190ec2 0x2bc17f83070a66) (w 0x14fc2a589f711be 0x191c3b18a47134a 0x22d45a28041149e 0xdc03a85390a52)) (q (w 0x26fa02ac047137e 0x3c6202cc0470456 0x1645de8cc305c6 0x14fc523870b21d6) (w 0x11c03a89bf13ee 0x42aa02cc0370a72 0x291c3868059053a 0x14e44fb90eb0a7e)))) (q (q (q (w 0xdc02389bf00ea 0x24940938c3c80b3 0x281c2e988bb17fa 0x291c5b28a39093e) (w 0x96c24188ad0e1a 0x10405783070a6a 0x14e429488b710ea 0x26fc036898b00ea)) (q (w 0xdc02a8a4d008e 0x326429a407d80b2 0x142c537407f860e 0x32646e3852f0e12) (w 0x6b411380428103 0x28ac040830105b2 0x424041870b13be 0x1fc05d80b5004e))) (q (q (w 0x281c020806d0e1a 0x249403f8083194a 0x152c523870d1e16 0x15402c807d11be) (w 0x11c4df807500da 0x2a6c3e680370a72 0x314a013c5290082 0x303463f8faf07d6)) (q (w 0x1d9401340378866 0x42a41ac80de8083 0x65c0f640439e72 0x1563b38026808f) (w 0x19aa02cc75d004d 0x2bac29040758d9e 0x1fe3ec802680fb 0x378a040c471004d))))))))) (q (q (q (q (q (q (q (q (w 0x9a06fc08b1952 0xcdc22240ed8ae2 0x406706802681ff 0x4260cf819d0471) (w 0x5e6305860d13fd 0x6b6306853b0c89 0x71e29b804109e9 0x22e463808b12f5)) (q (w 0xe320f6c8410a49 0x1504425423987b6 0x1e24326423f8916 0x191c3c690a284a7) (w 0x237213fc88b1736 0x1e243c688e10c8e 0xa16445827f1e22 0x35aa146c78d0931))) (q (q (w 0x9fe1748c0d04fe 0x191c23e86a312c1 0x9fa149cc0d196a 0x10544b0427f96be) (w 0xe7a14acc0d082e 0x1b44c7429d901e 0x24a215bcc0d055f 0xadc60681331ede)) (q (w 0x3f1c38e85ca8583 0x1a1c33a84830582 0xe7c0938027139a 0x98c3f48aed10ea) (w 0x3e9c51e82b7110e 0x39ac4b083db0702 0xcec1a0830b069a 0x12b41fc42c1981a)))) (q (q (q (w 0x2bcc3b187611cf2 0x3ed43f687cd0fce 0x30343238345168e 0xc2c17982210587) (w 0xb9660684510406 0x44471d82c3180d 0x12943b18369001a 0x1d7432e8ad50d0a)) (q (w 0x96c1318b6d16c6 0xba4228820305ca 0x2d3c1a2830b069a 0x1b413f82c10c8e) (w 0x3dbc5a342c3981a 0x30340368b4f0266 0x28bc1bd82c31f8e 0xcec13f82c10c8e))) (q (q (w 0x36f2161cc0d0682 0x20c3ae8369083a 0x2e72172cc0d00da 0xfe4206818b0312) (w 0xbd43f38af31fb6 0xd3412e826105ca 0x269c4ad8a2d13c2 0x37044808c0d0c8e)) (q (w 0x11441018285168e 0xdec1b5828d05d2 0x1b43238b4f0ffa 0x1e2413f834d181a) (w 0x28bc1a2830b0ec6 0xcec13f82c10c8e 0x6261618c0d0682 0x42820c5c75d06c5))))) (q (q (q (q (w 0x81449541898312 0x62602c8188840b 0x3034036876306c5 0x3034227875d06f6) (w 0xf8c73542858312 0xa146068189089e 0x62e20d818a8313 0xa161be8c0d00da)) (q (w 0xb8c4b042c18312 0x238c1a29009123a 0x24a404d808913f6 0xb04161cc0d1cd6) (w 0x269a160c18906fa 0x1d9c66642e38f12 0xb961a68189080a 0x80c6e883df20b9))) (q (q (w 0x43408382e305ca 0x35541b18a2f168e 0x106c21384250c8e 0x6241be8c0d00da) (w 0x3ffc51e41078582 0xf9c52f843104c6 0x43615b8e6b080a 0x108c51e869f12c1)) (q (w 0x26a452f810d04c6 0xb0408382b716be 0xdf4202834d181a 0x4282083c28d0312) (w 0xdf4606806d0316 0x62e14e8a5e821b 0x303434f8fff12c1 0x1fec0c5429d9cd6)))) (q (q (q (w 0x35544d4811107e6 0x10141a68c0d00da 0x28f413183fb056e 0x41c14282b7053a) (w 0x6241be828d021a 0x1c44735410784fe 0x44c0fd410d981a 0x2c843b38daf192a)) (q (w 0x9c1c48fb90e3e 0xf8c1108c0b12c2 0x41c3378659021a 0xa720c4cc0d1cd6) (w 0x62451e869b135a 0x273432e41899cd6 0x62e036869b112e 0x303473583db1edd))) (q (q (w 0x88422942858312 0x303408689610676 0x3032086c2850312 0x9a0c4ce6b15a2) (w 0x47c11c82858e52 0x2d7c4d482051206 0xd1419d88e312c2 0x30340c4830b0682)) (q (w 0x24a4735810704fe 0x1b041d34107821a 0x62c37e8abf0313 0x1b434d8897194e) (w 0x8144814239981a 0x258447189a9083e 0xb6c1a083450526 0x39ac606830b0892)))))) (q (q (q (q (q (w 0x22485588e2840b 0x3f1c0c2813315ea 0x107c4d48b211206 0xf8c20284150712) (w 0x39ac15b8107181a 0xa3613f810d1252 0x240c0c28b5f1351 0x80c11388e31686)) (q (w 0x1fb43e684552156 0x81414682c305f2 0x28f4131810707c6 0xadc08689290472) (w 0x9fc1748c0d1cd6 0x30041f9410780b2 0x16408390a0821b 0x81602c90a0820f))) (q (q (w 0x9a083c041020d 0x1c9c0134239894e 0xf841ed896084ff 0x164735428d981a) (w 0x1640b98cfa8527 0x42820b9cc0d0526 0x222c0b9829d866a 0x5ce02c8c0d020e)) (q (w 0x3034083829d1115 0xf8436d429d80b2 0x1b46e48a03049a 0x222c19a829300b2) (w 0x622160cc0d020e 0x3b1414982c10d36 0x3034083888b066a 0x164850805913ce)))) (q (q (q (w 0xb067dc80268313 0x115422982d71b49 0xcd476281890526 0xb0e083888b181a) (w 0x62416b83e31679 0x81460681071116 0xe244b042e38526 0xa3422787551aee)) (q (w 0x81419a829300b2 0xb9660681071116 0xb9214ac2b90529 0x16414a42b985c6) (w 0x222c60683350312 0x2cf214ac293020e 0x303416b82d91d56 0x62414981071116))) (q (q (w 0x77c0b942b98572 0x6146118c3482e7 0x240c20282951352 0xa341138133089e) (w 0xae410182b71252 0x1640b982050586 0x3f1c0c482a30526 0x12a20b9c29d181a)) (q (w 0xae425d8769051a 0x42844f38765066a 0x41c445806d02e6 0x9c1498059181a) (w 0x290c0b18a18820f 0x9ac54d4163820e 0x626316802682e7 0x26e083809b02e5))))) (q (q (q (q (w 0xd64201417393f6 0x33ea102cf392152 0x41c5c0426b8666 0xa4e08384aa851b) (w 0x8c4119822f1731 0xa7602c89fa852b 0x9a15bc579004d 0x1c7c01342b986b2)) (q (w 0xb8e38c80268587 0x110a172c71b004d 0x41c21e42ed820e 0xbfe083864c85e3) (w 0x1d12180c1070c91 0x41c3a34341820e 0xd2e2ba8026868f 0x9a1abc577004d))) (q (q (w 0x41c37c43598afa 0xd9e08386f486c7 0x19121b4c1070ded 0xd7c013436b820e) (w 0xdde083843e86bf 0x2de21bdc1070df5 0x41c56e437d820e 0xe060838c5286ff)) (q (w 0x22ea1c2c1071865 0x319401343a7820e 0xf160838fac875b 0x3f5a1edc10714f1) (w 0x41c45b43e1820e 0xfae08388b487cb 0x1e121fdc1071535 0x326c01343fd820e)))) (q (q (q (w 0x10360838c508807 0x9a207c10718fd 0x350c013441194a6 0x105e6ac8026882b) (w 0x356a20dc10714f9 0x41c657441d820e 0x10fe08387a8887b 0x2022221c10714ed)) (q (w 0x41c5324449820e 0x113e083858e8897 0x2cd2231c107199d 0x4154013446b820e) (w 0x11fe0838cd488e3 0x2e1a246c1070cc9 0x41c4bc4491820e 0x12960838cda8933))) (q (q (w 0x1212253c10719bd 0x41c5304485820e 0x12ae083862a8953 0x9a259c1071a1d) (w 0x41c5c944c19896 0x14160838ab68a03 0x9a07bc10701ed 0x41c6ae451594ae)) (q (w 0x34e08380d28a43 0x165a294c583004d 0x41c60e452f820e 0x15360838a228a77) (w 0x25222a9c1071ddd 0x41c7ac4561820e 0x81e08382068adb 0x13a2b8ca83004d))))))) (q (q (q (q (q (q (w 0x41c49d404f820e 0x15de08390188aeb 0x305a2bcc1071625 0x41c4e7457d820e) (w 0x160e08389388aff 0x2d6a0f9c10703e5 0x41c1e3458f820e 0x48e0838122878f)) (q (w 0x9a1ffc3ff004d 0x41c52c435d86ba 0x100620080268b2f 0x117a2cfcd2d004d) (w 0x41c2f0445f820e 0x169e0838fae8b4b 0x111a0b5c10702d5 0x41c2c34447820e))) (q (q (w 0x16ce08386c48b0f 0x9a071c10701c5 0x41c3bb43af875e 0x1576083855c8bb7) (w 0x9a2f0c1070e99 0x41c28945eb8f5e 0x17c6083877a8a27 0x9a2cec1070b39)) (q (w 0x1b2401346159826 0x12ee25d80268c37 0x88a30eced3004d 0x3a7c0134223820e) (w 0x3f608380fc8c4f 0x9a0b7c10702dd 0x41c38140438086 0x1f6083807c8c57)))) (q (q (q (w 0x8fa0d6c1070359 0x418c0134107820e 0x9e1028026847f 0x10241f882c50881) (w 0xee41db83930f36 0x268a102c7ab103e 0x9d430e42c5953e 0x18b641e83fc87e3)) (q (w 0x24ba31ac24d1715 0xca4007463b9c62 0x150421f4645865e 0x140588db28c93) (w 0x192632489ae8c97 0x27ea326c19f166d 0xa8c3678a450b06 0x16450d86c300b2))) (q (q (w 0x16450d458380aa 0xffc32c84008c9f 0x2dfc5af82be87ff 0xb643618b970a9e) (w 0x35e232ec0590b06 0x197437386e50a22 0xb6636182d90b06 0x2e52288cbcd1201)) (q (w 0x151c798465d8106 0x23ec10489208ccb 0x1a0e42783e48cdb 0x9b419780ab060d) (w 0xcbe431836a84db 0x5d622a817501e5 0x427a217c2db085d 0x2344c146938672))))) (q (q (q (q (w 0x1a8e54a83e08d43 0x32645cb850b0a61 0xc1c2ab8445123a 0x184c4e0450b815e) (w 0x264410a88ea8c27 0x14462888a188d6f 0x10fc31590031201 0x1b161588f9a8d87)) (q (w 0x242a363c54506d5 0x1b264ba897f01c6 0x1b6e00580110751 0x3ce19e807701e5) (w 0x1b764b9803d0301 0x1b7e1ec83df001d 0x37e2370c20d002d 0x174c54646e79412))) (q (q (w 0x32e0658aae8de7 0xc5c4628e11126d 0x122433846f585d2 0x85c4e146f7896a) (w 0x19a463746f991c6 0x14e4197447988f2 0x5c10b89368cd3 0xfe01f81768df7)) (q (w 0xc2223cc66708f1 0x84213bc0b704ee 0x2342b64667862a 0xf2c7a289c68dfb) (w 0xdda1e5c47907aa 0x207c17844798776 0xb3c4e142f187c2 0x1bfe13e809e859f)))) (q (q (q (w 0x1c0e1dd85d30f21 0x2582332c665087d 0x95c128870580b2 0x2941d4425184aa) (w 0x1a0c2da42559aa6 0x344c48b89270ba6 0x49c6d785810b32 0x52402a810f0aca)) (q (w 0x294549853084af 0x1c26041837c8d07 0x34bc388c19710ad 0x299a38cc8d31192) (w 0x1c464d989910e22 0x250c2cc86af18ad 0x16d454985570aaa 0x20c42780170a6a))) (q (q (w 0x15941be83e50bb6 0x8b441982470eea 0x11941258249102e 0x1c246f8401784a2) (w 0xdf42ca90fa845b 0x2b6c116888b002e 0x43c2328127028a 0x5e128814904ae)) (q (w 0x160423d810111d9 0x30841a58480845b 0xb4232817d0632 0x8f4016822d04a2) (w 0x52408780170d0a 0x95c3ba820f1b22 0x13c412a8536802f 0x752116c00500da)))))) (q (q (q (q (q (w 0x9546a9806b1822 0x1b40e18203000a 0x16c03281d4848f 0x16042cd824684ab) (w 0x34a116c22d1c26 0x2f0c73f83a50eae 0x1445e8b590612 0x16042cc84771b5e)) (q (w 0x184033810f0292 0xab43cc4067802e 0x26cc509899911ea 0x1f1c5798b450bf6) (w 0x1c42123c52d095a 0x89420287190952 0x222c123825503b6 0x13cc02d806500ce))) (q (q (w 0x1b42b2812709a2 0x166c7098257045a 0x52400b8b5f0b02 0x1a8c6974067821e) (w 0x348c6d682479116 0x8b40938b5f00ce 0x43c12b8149002e 0x19e1288682802f)) (q (w 0xfea00bc055002d 0x95e241822d8ea2 0x17040938fc70aca 0x14da00bc017074b) (w 0x56401680350c06 0x71a23bc017021e 0x5640168035000a 0x11dc2c0847b002e)))) (q (q (q (w 0x16449441c7821e 0x12a602c8af688ef 0x11e79a80471611 0x71a0eac22703a9) (w 0x30843c542b7856e 0x16c43378d911c0a 0x13c623285c10b7a 0x1e2c26282e31a3d)) (q (w 0x8940db8bf085c7 0x2a4c052806700d6 0xdf2262c25108ca 0x36c2279c1271f26) (w 0x20c697888b0342 0x141fd837d0f9a 0x19bc05a82e28aab 0x3b42328a930aaa))) (q (q (w 0x13cc549824704a2 0x10415b812716be 0x71c2e080ed08ee 0x91e128801708ca) (w 0x3be2171c20d11c5 0x68412a8f9b023e 0x95612880b51b5a 0x11dc549805905c5)) (q (w 0x91c23281c701da 0x95423942e384a2 0x9561018d531ba2 0x13a402d81b70901) (w 0xb8c12a80a500ce 0x17040768041056e 0x91c1018465038e 0x13a431141b784a2))))) (q (q (q (q (w 0x19e2328067098a 0x83446485f711a5 0x182403383fb10b2 0x11dc15b8565036e) (w 0x91c0e385c101da 0x51c370406796be 0xdf40418ac0836f 0x17040878127036e)) (q (w 0x19c23b8041056e 0x170429a41b7838e 0x3b423281b71526 0xd52123c251038e) (w 0x22ac430852f055a 0x222c1238083005a 0x19c2788041021e 0x5c6db81c701da))) (q (q (w 0x5c0578ac0802f 0x10415b8067036e 0x144a00bc1c70b82 0x19e491890f0372) (w 0x13d20dbc141002d 0x36c444541b98c06 0x11ec2728580838f 0x6e602081b8848f)) (q (w 0x10fa12ac511134d 0x15c436142b78a72 0xadc1288e3d0c7a 0x214424185b513aa) (w 0x159423283fb045a 0x49c0fe821902c2 0x13d403280b31f8e 0x43c00b8143048e)))) (q (q (q (w 0x3f1a0b0c6030082 0x49c24185c10b72 0x86406c42478aca 0xd5608784a885c7) (w 0x5841d280b30a6d 0x2fbc1aa4465802e 0xe940b0801708ca 0x18142fd894482c3)) (q (w 0x60c0fa853709a2 0x7d600b810f0aca 0x20c5d080411155 0x2c5412381f503fa) (w 0xfec1f0885110b2 0x98c1018b5f1266 0x222c0db81611b6e 0x7d600b810f0ae6))) (q (q (w 0x1594093825704f5 0x7d44308b171f8e 0x43c11e80170ae6 0xc640dc410f836e) (w 0x43c05c80350a6e 0x80c3654035802e 0xd42b2812704ae 0x58400b81431f8e)) (q (w 0x10645be8364802f 0x2cc3e5403584a2 0x16fc2ef8fa8821f 0x5c2e1416184a2) (w 0xcec02e8562836f 0xb7419c81d303ba 0x30a4229815d0dbe 0xb0a0dcc251044e)))))))) (q (q (q (q (q (q (w 0xd840fac0410cb2 0x1cec20c824780da 0x1fac14c81810242 0x108c36f800f08aa) (w 0x89c7da81b9084e 0x140ac8017190a 0x7520dcc25100da 0x91c24085a30242)) (q (w 0x1b401a85c3092a 0x441288c85044e 0x6e402d84e900ca 0x1b40028159002e) (w 0x89c0e58abc806b 0x6e612880730022 0x29bc0dc805d02c1 0x16fc0af816902ce))) (q (q (w 0x140ac8011006a 0x15a01ac25100da 0x3a4287833f10ba 0x17403990d501d6) (w 0x3ae12881a90356 0x145c21384230dc9 0x30a40e6804100ae 0x6ac0d480eb0076)) (q (w 0x29bc039822700ca 0x752075c2510022 0x1cc1138b6b0102 0x3ac128801114de) (w 0x5640af816902ce 0x3ae01a806d000a 0x57e0b282271035 0x30a40b3c25121d1)))) (q (q (q (w 0x57e0b2815f0373 0x57c0c08c030dbd 0x57e12880eb044e 0x2020b2cb1507c1) (w 0x3140ec80690bfe 0xc9c03882d521aa 0xbda038c227089a 0x20fc58a85251e96)) (q (w 0x126c0e5c3fb07c2 0x386c24084cf0906 0x2040ec80730076 0xcb44458bc900aa) (w 0x1c400784930536 0x564008844d0616 0x5740758035044e 0x57c090811f02b6))) (q (q (w 0x1c6128806d000a 0xa6c26784830395 0x4332039c06d0616 0x28f424c8263008e) (w 0x1f3458a8411131e 0x1cc5e883fb07c2 0x14093806d0502 0x222c5e48167084e)) (q (w 0x11e70d803b0832 0x59c023849b0d49 0xaf403440478076 0x39a039c76b09d6) (w 0x2f24073c3fb107e 0x160c28b41cb9116 0x3140e584ed00d2 0x11c24080730076))))) (q (q (q (q (w 0x108c2138011018a 0x56450482510832 0x5740758035044e 0x1b4002812102b6) (w 0x1c40e781d102ce 0x1c40b38c4502be 0x46113815f02ba 0x72436f881b0301)) (q (w 0x944113842302ce 0x57404080568077 0x6a401d82271852 0xd407580110356) (w 0x46036800502b2 0x89c01ac3df15d1 0x6e453186de8077 0x94411380110076))) (q (q (w 0x9440608de48023 0x8a41a289668077 0x15e1288480808f 0x2a92034c25114dd) (w 0x944543407184a2 0x4e128801280e7 0x22007c251001d 0x9446a3400984a2)) (q (w 0x3ae12885dc818b 0x18620adc25114b5 0x94467c415d84a2 0x59e1288d9282bf) (w 0x31a0c0c2511515 0x9442dd40c784a2 0x6e61288bb28353 0x3be20e5c2511bc9)))) (q (q (q (w 0x9447a441cd84a2 0x746128857a839f 0x12f20eac2511389 0x94484741d984a2) (w 0x95e12884ca848f 0x2d52140c2511525 0x944356429984a2 0xb0e1288f20857b)) (q (w 0x25ca16ac2511709 0x9441d542dd84a2 0xcee12884968633 0x1f3a1aac2510e29) (w 0x94406e436184a2 0x10e128804281bb 0x1b721b2c2510c89 0x94436f43a584a2))) (q (q (w 0xeae08f81d284a3 0x104620281830ab9 0x2ef422a82910395 0x87610e8a630833) (w 0x1196182842d057d 0x390428d81350b6d 0x190429e853b0bf2 0x12061fd885910a2)) (q (w 0x89c0608fb50dcd 0x126658d8418892f 0x126e642801721e9 0xee0c38fb50075) (w 0x5760ae81a703ad 0x27920c3c0bb02cd 0x1041d741a780b2 0xbb459481ea83af)))))) (q (q (q (w 0x33ea25ec81f152a 0x6540f444c58456 0x86c0ff41958122 0xc8c10585608997) (w 0x133e05382008417 0x38d2272c0b902cd 0x73a275c21b1c5a 0x5436d41cf85ae)) (q (w 0x218c4a882fe89db 0x10e433242ff878a 0xc84409860f034e 0x182c63344f1863a) (w 0x3f1a279c1a70c1a 0x1446241849f074e 0x34003865b1c71 0x2bda28bc14b033a))) (q (q (w 0x196c1d0851b9f42 0x19e40e085a68a4b 0x144a2aac3c51032 0x1e4a2b1c9f50c42) (w 0x2660d380990126 0xfa61f48c251345 0x2cc450a8a990bf1 0x14402684cb058a)) (q (w 0xfa4297801b0f26 0x2d142f88a37015a 0xe7409380fb07d6 0xdbc6cc8c1b0382) (w 0x15541f28aed0f5a 0xba464b8a250866 0x69c4a98a491312 0x58b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,252569993152190516990543462439),(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(8,7121154867514808877195),(9,98967590600851),(11,14161666199),(12,3033037474736217297269997036726999104165650446),(17,846849518089030855946956030024),(19,69822255308818909634895902),(20,136903090692231),(26,132504104542368),(27,19647221536770239666315286),(29,106114684674205),(31,6789163015433138372743),(32,235),(33,1085494516138827951),(35,8892253987565024190600),(36,100617059360889),(39,1193225992035504769351963476334033625973735442),(42,219),(43,116561924391106),(44,253),(47,277330306866190676790396420130),(51,614090802119094960401670209566),(52,119311441690818),(54,1581239),(55,936862535705043083),(56,118211191816327),(57,9150666051479267770566),(58,9150670554527931367533),(61,66498484113164672034906260),(62,481935193277063238),(63,118761685508243),(64,121510666363086),(67,12322888955985366491143),(69,7600878292668978028559),(76,14351922699557398528015),(77,355810211233259546),(79,126456119214201),(81,856730678146176996345218580572),(95,932352336927637648),(96,106114617548957),(98,623997044324487271618218393794),(99,98968060395688),(101,747748125482682656079890096145),(102,8043708259925788049435),(104,104576031409769848825667615),(105,136354878382214),(106,269902968788146322503121567778),(107,113811735502881),(108,788217906391654539),(110,3935240602664227160002476675055754),(111,6775032974612055878588697816588305),(113,409860003831472142),(115,9298240005717674803214),(117,1121515618656944322),(118,14430150867),(121,72845455256526777952116872),(123,1117024664419754118),(126,409868250168680467),(127,1085495067438080145),(128,129208120033446),(129,8523229028602338467990),(131,31133086873890274567962641),(132,7158106903557298151558),(134,427411269541433626037819477481425268195334),(135,932351236409368715),(138,1040432681274695839),(139,105563586428961),(140,25942769225122153660669548427196984680334556897306),(142,7121258451406152687760),(145,17044175241230),(155,824256598410469415),(159,65893320146010616366334087),(173,121510599205058),(174,542278190656160757165270925459),(175,136903761952962),(176,977399330532155534),(177,74962034874184199735730190),(178,303),(179,968387729405624455),(181,36574175408367542556950545),(182,1540340479873966102),(183,50033148305437),(185,9298086780513523327002),(186,65591900428919791745638540),(188,14315123812294747291714),(190,114363102060679),(192,1040449725315334286),(195,968387731083411591),(196,1035946125620854931),(197,623997044324487282062639145134),(199,117570471193471488694116358),(202,10551947481160811274251),(208,8634058125027579355278),(209,120407194837142),(210,4746653365566915461945483857084550),(211,67),(212,977399330801049742),(214,1585317102519705677),(215,968376734960574611),(219,972895730905170071),(220,1085484072456282306),(221,614090803557945502307043065990),(223,9150449853955188408377),(224,9150666030035837517881),(225,105563720744993),(226,6715331001493094449206),(227,8486322022506594091054),(229,810744701695393960),(230,869293696008708238),(231,103915929821352),(232,7121253956603356496011),(234,810744151738220686),(235,118211393020051),(236,995414828620832910),(243,1288047087694594070),(244,1288047087694594062),(245,1288047087694561294),(246,1945599024791339022),(247,1135039060378001455),(248,69822624248208381566926986),(249,247615513354708236595070492701),(250,134155855347890),(251,65894390201300223350005895),(258,589433529093262897542433812401564720250903),(259,11806208973589243486237),(261,508942495779119121),(264,292766414593564689),(270,596757828217281727059444621469),(273,515045622238861879591110434838),(278,47834259308566),(283,873790146729820294),(284,8671014676764995207368),(285,873796743799586950),(286,124804368777350),(287,16711876789),(290,14905419600110310195234),(291,98967926169768),(292,873793445264703622),(293,873797843311214726),(296,106115288629387),(297,1585333595194130464),(298,104581233963612967367802962),(299,66800678679089828917854356),(300,107214464712872),(303,2089335797133173826439968242941962),(306,1085481323139809415),(307,10846928735012546469894),(308,2170470394863982308192167309598734),(309,1121502421832695953),(310,1040427732532715665),(312,13893132430),(315,1040427732599824519),(317,8523413684433464967302),(318,8634008573885799587975),(319,16712114389),(320,954878033860771985),(322,16712114357),(323,7302553858654636807934968194465862),(326,11806425149670160793647),(327,1135043461982658740),(328,1053944579802652841),(329,62129386946608),(330,247723820377620494),(332,7933054828628583522439),(334,1687630),(335,128102769434758),(343,16913014838),(345,1058442131310518414),(346,7932928700348072337544),(347,14026506272),(348,12282405043),(349,581901641568037320048244023430),(350,70729023460508926341406892),(351,1053944578930204810),(352,136903694753973),(353,98967590600871),(354,41210936217152255158690726470429827104),(356,1585329197416046624),(357,1414190210337841178),(359,1135012671697158205),(362,69823804979456633566838958),(364,1941675),(366,106115288629383),(367,1121528813870252205),(369,96217939026059),(370,1859763),(371,34155991723241357808361504),(374,1441187618644951072),(376,35738154893360),(381,1630431714076123171),(382,12618036865563303231567),(383,1135039057157095456),(384,193520221224992),(385,792729752825872427),(396,8892375600152152965314),(407,226505570058320),(413,69823546711526053099217038),(416,1693419988130136120),(419,1693419987324829752),(420,594282854833084683580800762000),(421,14698586323),(425,1378131176279400466),(426,9187564043223227007144),(427,14295916691),(428,14430134419),(429,13960241230),(430,76171514199766513923522705),(431,12282388627),(432,869298643206906003),(433,1657386792527724592),(434,810745251450986635),(435,1657386792527921232),(436,1657386792527921200),(437,193520221225040),(438,72845455256526777952116878),(442,12886196257),(443,1441187618913452064),(444,927847086958428193),(445,1657386792259289136),(446,17594266599438),(447,6174736416),(448,30790016974870),(450,3246987262537337356310),(464,824246153520488583),(466,65289115477109534092304519),(467,396364600662482975),(468,7084261373319203307553),(469,6936791011218813042828),(470,1121528813870317781),(471,1053960524197716115),(482,413),(483,1585333595462623264),(485,75264155630656302309892268),(486,1121528812326477993),(487,1080977173152145472),(488,87420369428513),(493,66528238829624),(496,432),(498,420),(501,416),(504,1040432130981879955),(509,428),(510,424),(511,9187564044875044675765),(512,1121520566660423861),(513,101167351980179),(518,32438948806682),(519,17594266632214),(520,851265548905308207),(522,118761685704851),(523,16174932169),(524,70729281728434558066852000),(525,5906235424),(526,930967483385968439540060848194),(532,1035945575932190859),(533,579425459663898571157869510815),(534,869290946961080462),(535,9298023808194401697969),(542,292766414593589277),(543,6174670880),(544,1441187618913386528),(545,32989308665882),(546,1085495067438088337),(547,299615645461887276137289482254),(548,481918149437308975),(549,35738154827808),(551,13873626949018397900852),(555,869295894897623185),(556,136904701403248),(557,932341340871843987),(558,69521130730622216217723014),(559,8043708243432174190624),(561,50033148035101),(562,579414275919335899682846130314),(565,26391433527334),(566,8670902060383414247575),(568,14429905077),(569,7674777888649368551563),(571,1294366),(572,11806461178467179749408),(574,1121528811319795872),(575,3394610784961363705887),(576,16617195864489124752838068570528423962),(578,391856603189739542),(579,1012665177679282912195445588002),(582,206716307021912),(584,11806208971939372072977),(585,106115489931409),(587,869290945954422814),(588,70729281728434558066753693),(589,127008090284239),(590,14430052487),(594,50032946708506),(595,32989308600346),(596,9799024774),(597,106394770402106483938091040),(598,8043618172539943247899),(601,36574175471428934000197664),(604,13577348635934797389872),(605,1121528813870309552),(606,1072108970650359255324858507286),(608,58639691477375343498862730),(609,6752323570481717493896),(610,136902151110801),(611,8634062602786066014314),(612,8634004010904221769771),(614,74961407666921881160179847),(615,716157013214765191),(622,12765628834200420605963),(623,12175256457150223441930),(624,12175328513094859710474),(625,454634856505781752285016908601761049657410),(626,968387730009669767),(627,1058460275534569670),(629,968374535870193809),(630,107215269904417),(631,1058466322915647623),(632,18777373906752778862311267744736485410),(633,4316988524344170315828),(634,1053962173263995018),(636,15052993573043837698114),(640,66527433523256),(641,8892204438073719906449),(642,292764765259038737),(643,932351236409311377),(645,5111763977948954719381432126767249),(646,475401317208959994908270387226),(648,8523328116583991533599),(649,508942495779250208),(650,9150602993386829324466),(651,7600882812768327278739),(653,9297875171811827785862),(656,409860003831472150),(657,1504246261309063182),(658,1135007722082902161),(659,1504245711217672206),(660,1017930627868450997),(662,86446239720617418101612566),(663,463901001343385614),(669,50583642456090),(678,539804123670973299462550839318),(680,6936682921528617214092),(681,1585317101915709472),(682,614090802119094909275252056096),(685,132504104607790),(686,481918149437284378),(687,138551351296033),(688,35737886392352),(689,5030631855191235327246594361122848),(693,1522263958689046546),(694,1072111387911702669827462397966),(695,8043618185727237677083),(697,7637740263871517638790),(698,11806208973589243494429),(699,792356585258722879859044245536),(700,7870367244415686452791706793541649),(702,463919145969901590),(703,58830449360938),(707,13577312604387052888081),(711,3948067152569081397327),(712,9150404803113427607606),(715,55617339480852335115362330),(718,4464621016580431929376),(719,1040449725315604627),(722,409863304178384925),(723,35738154893344),(724,9003002018649834406045),(729,481917599077490714),(731,1540279456911376406),(752,247607957346974727824092749850),(756,136904701452471),(757,69823841881953629843873951),(762,1134993977180282895),(764,1558296054712582170),(765,1558295504352788506),(766,13960339651),(768,128657693171867),(771,100615448510494),(776,981890282352779328),(777,1116998270368808993),(778,120411020517526),(781,14430150806),(782,100616455315603),(783,33853944681719847509622818),(784,9150512907648506642489),(786,70728027169676516144496746),(787,120410952818823),(788,12282405011),(789,66526292607008),(790,335),(791,1585329197147217937),(792,465523393786755840861655188370248951742470),(793,12765628834750780792858),(794,9298244509315087335593),(795,12322888959833724805134),(796,26599578080272879938953242),(797,7932816104309470052406),(799,9150310227519171952656),(803,139104932995265),(804,7600923300078620508177),(805,8671005642625087955083),(806,788217356501565579),(807,1785946),(809,23757373539),(810,23757406307),(811,6789108966739850436744),(812,15705358563),(813,824246153520504977),(814,113812741693455),(819,292766414526455825),(820,226513421828184),(821,9150670557827942711496),(822,1053929184693141537),(828,11806425149670160719904),(829,13577348635934461386769),(831,106115221495953),(838,7158160946752088260742),(839,1085468127255666827),(841,106115489964177),(842,13282160193960348811304),(843,297137347494716231541116469282),(844,70728027219216661935603818),(846,1085494517279613073),(847,9298244509318174482601),(848,264946674421302480245042307089),(852,10671595667),(853,623996742093032377856596467912),(856,11437373171306787553299),(857,9150666051479267508390),(859,864793393505976353),(864,1121528813870227632),(866,932341891634405515),(867,1585329197416120397),(868,65893320177534707198853134),(869,932353985255563403),(870,1121528813870399654),(874,32947139713123221101887532),(875,936862535235256395),(881,1135035763588194379),(884,136903627563186),(889,544997684231725112),(890,58034306063719059505422383),(891,13208332681419567013961),(892,138551351181345),(893,7084207329024163233825),(894,8782736489773184856622380259475473),(895,70730646882077102843486329),(896,927847086018904097),(897,4464621020428722692128),(898,12081004712),(903,31133049944347491539533841),(905,91277847448039477437923375),(907,134704335896755),(913,204517015191604),(914,936862532618076299),(920,1585329197147611168),(922,118210453299354),(923,1932087675817869326),(927,11806461178465904492561),(933,9150301219222755262584),(941,1121530463204868277),(952,1855545174051389472),(953,1040428282691182727),(954,1499200),(959,708167596529302768272017711126),(961,199018785882147),(967,792351447766887042228163149856),(968,4464621020978478514208),(969,14351864145614343323654),(970,8486466158039661658246),(971,14499438098204019736582),(972,11584848044703789326362),(973,14315123789751604543522),(974,14942159955973048975366),(975,15089733908562725388294),(976,15089887040847405711394),(978,1080950779504238625),(979,3481969),(981,3547451),(982,6288141257870824840332470433357874),(984,968361891486376071),(986,118209245339793),(987,3514641),(988,1117024663345430617),(989,14462634693044599930886),(992,3514653),(993,869290946491195534),(994,3383583),(998,3514655),(1000,14499591230488700059682),(1001,14794739135668052885538),(1003,14499591248083033849922),(1005,579421832554398342737652990090),(1006,411078048925814595148352666896638757109794),(1007,3506368),(1008,3350823),(1010,3383599),(1013,1121515067424448672),(1018,30225137972940911122120722),(1019,1801469541252227090),(1023,3547447),(1025,579424551788798115483334361226),(1026,3350841),(1027,3383611),(1039,3547457),(1040,3187043),(1042,247616118703174372530829410332),(1043,3318091),(1045,14942313105852063088706),(1046,15052993570294320398402),(1049,80273610948709),(1053,113810192195719),(1054,3481935),(1055,3514703),(1058,30226318708694410943070226),(1062,4219253764885110406635521900691482),(1064,3514711),(1066,3383643),(1068,3514715),(1069,981890281547448353),(1071,711649014735487006),(1072,1035908187906162790),(1074,614090803558139176332473483398),(1078,1080944184179867760),(1081,932345738918355079),(1082,3449191),(1083,3481959),(1084,14462751814677760114728),(1087,27808651518886542639063071),(1088,3416427),(1091,11142297321521979711530),(1093,1425454),(1096,1053962173196869770),(1098,716158662482206859),(1099,623997044324487282064853745838),(1104,1116972981198831736),(1107,8486326530506415587462),(1109,1053922586415644778),(1111,1053921484755968033),(1112,136905573966008),(1116,10551929453568162258970),(1131,7121217923956435329055),(1143,1121502421832769696),(1145,9150620994039631102016),(1147,932332544376094855),(1155,62128581705807),(1156,747772005199160331514836926478),(1160,968387730009702535),(1161,10551893420373029634070),(1166,1085497266461343889),(1175,819735405792378934),(1177,837749804301860922),(1182,1080983771161509969),(1184,927821796849270862),(1186,981864992377716826),(1187,824251651279978631),(1190,8486466157489234174016),(1194,8486488679886492393677),(1198,87971600752655),(1200,138550546104488),(1201,1504246261309063238),(1202,12322906976431189925902),(1204,1630427866859126826),(1205,4746653365566915461932288912212102),(1208,9150639005139001606187),(1214,1117010367546597430),(1230,837768498281513018),(1237,1035933478015516705),(1238,136904768463029),(1240,104581381609640746623402010),(1243,1135026963334258715),(1252,14497112150),(1253,65889888668765151050661916),(1256,70730683825120790760251596),(1260,856725237389638869256136818714),(1268,1040445877024710791),(1279,14315123807345938333762),(1280,1117010367815032890),(1281,8486322025807343861928),(1284,106114617516192),(1287,981883686357368922),(1294,118761685377159),(1295,1035926881885814886),(1305,788217906391629963),(1309,869298093987987513),(1326,113813011112078),(1329,1085473624679514269),(1331,10551947470165694996502),(1332,932357836364963985),(1333,3449209),(1334,981886983818403975),(1336,8486484160886587252763),(1337,544997684231667760),(1338,869298093987979409),(1341,74962256293718162583183510),(1343,100615985537178),(1344,1080950781651853342),(1346,76170259456336695204593798),(1352,62128313196576),(1354,3547423),(1355,11806425149669892284448),(1360,66526628208720),(1363,1049465171377447046),(1364,10551947470165694996494),(1366,1035947225669755014),(1367,11142315338119512449038),(1369,124523824041323385426673696),(1370,7084337941660231131169),(1376,8634058125027579117706),(1377,72846340956976084891861126),(1379,9298127375041100488720),(1381,1139543212648366288),(1382,1121528814205984944),(1385,118208238706830),(1386,1040455773166624934),(1388,932341340871843994),(1392,851267201528234014),(1393,3514721),(1394,3394597262067920928800),(1395,3394561233270834855965),(1398,3449143),(1399,579412160262253579036209176718),(1403,138548264124550),(1404,6862904954082770862138),(1405,76169447916704787734986908),(1406,981890282486972449),(1407,1040449725382910154),(1408,104580127104908851625443387),(1409,8634058129426230091926),(1410,3481903),(1411,1053947876525031457),(1413,120406322266246),(1415,2547999),(1416,2271889873847502041422045460684834),(1418,3547439),(1419,69823804979453883109982342),(1420,981890282352754721),(1421,869290946961080477),(1422,1139516820342284448),(1423,1040432131183337622),(1424,136905573982392),(1425,932333094467510411),(1427,1139516820207960209),(1429,87971601817747),(1436,14430003350),(1437,932341340804694166),(1438,1085473625686343855),(1439,986406526632845459),(1441,10551749296938616569873),(1442,3416411),(1444,1135013220848631854),(1449,1044962120432017583),(1451,1035945575462789254),(1452,1040432130981970062),(1455,187),(1457,15503745190),(1458,13208413754460270542886),(1460,810742502202245148),(1464,14430150803),(1465,9150670557827942449320),(1473,8855414550312466382990),(1479,64987400504012844940984455),(1480,5111763970090420414582973640474780),(1483,1135037413930401964),(1487,6862832853051513225232),(1488,11142315338119445266446),(1489,869298093920854161),(1490,927847086824210465),(1492,8633913992245169733770),(1493,13356465085309967097903),(1494,76171218835662161023672476),(1499,932333094467453063),(1500,96718529974000387191210001),(1501,8671005660219421614219),(1502,106115020226720),(1504,1040455772025577647),(1507,103366404595866018702090291),(1508,927828394320977935),(1509,1121502421430042769),(1511,932333094467485742),(1514,1080943079768596527),(1515,1396207697464320022),(1518,972895730905194646),(1520,114363102093451),(1523,118211594494102),(1525,1572928),(1532,8892168412026620747834),(1536,2028404386284037923462673126735878),(1546,1058466322915647686),(1549,8855473083357954695207),(1551,136128068501605072126751667837006543773702),(1556,106115490054301),(1557,2028466291749516060052333485178886),(1559,1053947876390813729),(1560,1080949682140225564),(1563,1040449725517127830),(1565,936862535235395729),(1567,26296202859679909463449626),(1568,1657386792527921231),(1569,1585333594590093344),(1570,869295894494970001),(1572,1139516820946149533),(1574,6789122477538799657095),(1575,968375087236645023),(1580,114363102478471),(1581,106114684551225),(1582,13577312604387052888111),(1588,8296332496021207130562548075782162),(1590,3408064),(1595,94904624852840169098043423),(1596,1080992019110232231),(1598,118211594469559),(1600,11437373169657520209951),(1601,106114483200145),(1603,1121528814205984976),(1605,1504253408134668358),(1608,981871590654828571),(1611,544971292731113504),(1614,100615380738099),(1617,75264524556531677361733805),(1619,136905372786883),(1621,7158129430352400441490),(1622,8855419042361449373723),(1624,127008760782983),(1625,72542670448848202592682128),(1626,1085473625619144864),(1627,544999334170386520),(1628,1085495066498539680),(1629,118211594018951),(1630,66526359715872),(1633,1085473625686147217),(1636,118761685827767),(1637,66526628151328),(1643,1135043460975173737),(1644,1040450275608289415),(1646,11142342363015744405542),(1648,828762947488833683),(1650,9298244509318174679241),(1651,118761684885527),(1656,35738087718941),(1657,4464621008333423632416),(1658,9187564032778806075537),(1661,136902151110816),(1662,136904768684225),(1664,1612416766616059942),(1667,508942496047685664),(1668,27506087995559712257204238),(1669,7969817691493806293137),(1672,132502963167313),(1676,13097638680886774136866),(1680,932333094467485841),(1687,708167595791243854139286085654),(1688,10551929453568162258958),(1696,103375627981416422011224082),(1701,136354006221005),(1702,12617969311018801094687),(1703,86441553801713007995387935),(1704,1117020815256895700),(1705,105563720646689),(1707,9298244509318241714379),(1713,7379494858986439647366),(1714,10551893420373096783894),(1717,1135035761440448555),(1718,136904701575337),(1721,96768432914478),(1722,5903674262249538740366),(1732,1000285777286429109445917474850),(1733,100616052662414),(1735,109413756493959),(1738,1085481323206942862),(1739,123615100291544634567647238),(1740,117269494144196338226946082),(1742,1639371844329545772),(1743,122105197422654854925770786),(1744,106114684625056),(1745,15772074038),(1748,120407194755214),(1755,1490998),(1757,1085463728604979342),(1759,9135121246392914320891094153031535434934031302662),(1762,8117414157133615882380),(1763,1049465169229701254),(1765,869295894964723857),(1768,86871888756769),(1774,824246703410520199),(1776,8633913992245169840270),(1781,1040432681274695830),(1783,788217906391597191),(1784,7158124910807975280774),(1785,113812541137055),(1786,96218006151303),(1788,810742502202261534),(1789,864790096045736000),(1795,72844938756707060769087634),(1796,8523413693231168536710),(1797,824250002012627091),(1800,10671497351),(1803,968370137823658119),(1805,131955220938833),(1806,138548934844507),(1807,75264487676546081145290911),(1809,837755298839748666),(1811,69520060742900351029821599),(1812,1523770),(1813,27381252195),(1814,968361891486474387),(1816,7932924197847889428614),(1817,968374537145409671),(1819,968383331963191431),(1822,138553096110173),(1824,2028466291749516073564784185065478),(1825,6789199049178630766740),(1826,1121523863517569184),(1827,752189109372567687),(1828,87421241925678),(1831,9298280541963685331113),(1838,13355929156955920621615),(1839,1121523315976298665),(1840,224308224491572),(1841,8043694749126906568850),(1847,118761685573767),(1848,8043618171440365453455),(1850,851277098341736614),(1856,9187564043223428407462),(1858,6752183951195412414550),(1860,96768768655499),(1862,15771877406),(1867,128104850071694),(1868,12322888959833657434129),(1873,1582191371073917348503010435743750),(1874,1080977172481056822),(1876,138549069578273),(1881,138552290705489),(1887,27381284963),(1889,720663362091008139),(1891,1135033563759697991),(1894,101167351849095),(1895,824246703410618515),(1898,4746653365566915461945481910894726),(1903,936862535235526801),(1904,100616052662426),(1905,69822624248208381634142346),(1907,1085481323139948679),(1909,58639691477383589835980938),(1913,106115490054177),(1918,8671005660219421368459),(1919,107214665932886),(1931,11142090152090762821673),(1933,124806650757288),(1948,1040432681274720431),(1954,1121521114201645228),(1955,1053941280395296874),(1962,8633913996085943459883),(1963,411078048925822023393198867443441444667426),(1972,1135013220513546397),(1973,9150512881256066572303),(1977,1121523315305357481),(1983,1080969473349263407),(1986,869298093920878737),(1987,1085463728873529489),(1989,8744693534779314937998),(1994,1040445877024596103),(1995,788217906391629969),(1998,8523413693231168536719),(2000,87421711687819),(2003,1121530463808970936),(2010,12953493661),(2013,1121502422235340957),(2014,117570471175457090184601610),(2019,1753174),(2020,106114684625055),(2024,122406174417886809864421391),(2029,11585037196439035723823),(2034,103916131229862),(2036,109411771653779054783848495),(2038,65591900280287259140407436),(2039,747786512751789650465547075598),(2042,3288653839),(2045,869293696008462448),(2052,1121528812259319953),(2055,824254950418817166),(2061,7158165463545855164550),(2072,1121528813870317752),(2073,8043744286519219970071),(2082,66498483964537087903039633),(2086,6789217058629136597128),(2087,264946673867810079443064709137),(2089,127006680727726),(2095,85771571175457),(2098,13872496536164938293303),(2099,13208332681419566997542),(2101,1012665177679264895597375979554),(2104,9187437916593795080342),(2106,1080962878159519856),(2110,70728027219221609805037674),(2111,1396198901371297830),(2113,122407096840672632358789126),(2120,837755296490463263),(2122,138555109851225),(2124,9150639005135377129515),(2127,106115489988753),(2130,86447494243346119557120014),(2131,139101174407328),(2133,132504104665233),(2142,869298093786652817),(2143,810742502202146832),(2146,932345738918355089),(2147,1121502421430018193),(2154,869295894763380881),(2156,8043649714780571410522),(2161,1135026965347295259),(2182,1135013221654397085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f4417c805303d1 0x367c16280671f7a 0xe7407d836f1b32 0x2bb458287cd0f5a) (w 0xff41fd8555192e 0x28941748c1b07ca 0x704524898912a6 0x21b2029c1a70866)) (q (w 0x60405280a906b2 0x34c40938fc7186e 0xfec3e6898906fa 0x3ef41b7879a80cf) (w 0xbbc047839d0732 0xc345ea831100ce 0xf942aa8c9715da 0x29244c48953144a))) (q (q (w 0x69c02984330382 0x19e10d8d7480a7 0x1b5a052c0591495 0x99a162c5f90a72) (w 0x1a2c1178021183e 0x19543388677050e 0x20ac3f0886f10f6 0x134c26c848b105a)) (q (w 0x419c4a54021834e 0x94a11ac22f046a 0x8ac13542538ba6 0x6547de817884cf) (w 0x106c1bf87cd0a7a 0x1f2135c1a707f6 0x69c31e81790962 0xe6c58781e6850f)))) (q (q (q (w 0xbe63d289bc85df 0xfca1f4c3331379 0xf6483a43f3880a 0x2b40fc44cb87be) (w 0x120419744d3843e 0x86c7cb432f878a 0x14f61018e2c8903 0x13ca2aacc9d0885)) (q (w 0x218c1a0830106e2 0x1f243e284af14d6 0x22e431c8385187e 0x70410784af8266) (w 0x29244c48a25137a 0xdc425a84f28ae3 0x218c1a083470602 0xbbc3e487c514d6))) (q (q (w 0xa177c1e7070a 0x69c3ce4003834e 0x15ee0d3879e896b 0x20aa2c0c1a71049) (w 0x69c4ff4583834e 0x166e0d3882c8b33 0x1e4a2d1c1a70fad 0x69c3cb45b1834e)) (q (w 0x16e60d38c688b6b 0x365a271c1a709c5 0x69c20e45bb834e 0x97e0d3825e883b) (w 0x3ef22dec1a71fa1 0x69c60045bf834e 0x63e0d3818e8b83 0x420a2e1c1a70da9))))) (q (q (q (q (w 0x69c25945db834e 0x13e0d3804e8967 0x13e22eec1a71b7d 0x69c0f944f9834e) (w 0x177e0d38ea283e7 0x178208cc1a70231 0x69c08645e1834e 0x5e60d38178821b)) (q (w 0x2d449180531115 0xd64076886d0bd6 0x69e53d8181186e 0x42256c1df0959) (w 0x191c0c54011801a 0x7ce10481f28317 0xbd21f3c3e70a99 0x2c540f4844107da))) (q (q (w 0x1f7c1f087cd103e 0x230418a8fee87db 0x10c22a6c88b121e 0xccc7c28bbd0932) (w 0x2ab40ad85308863 0x17c631a8bac8a63 0x413228fc51f0b6d 0xcfc19c896105ba)) (q (w 0x270c01e807901d2 0x3aa4106820f11c6 0x127402b89290406 0x3a630d89e715ee) (w 0xd8424ec33f1b41 0x7621b0c11b03ba 0x1e41b080810a1e 0x83410788e31386)))) (q (q (q (w 0x2f9c2e280571d52 0x80c4f380e906b2 0x3a602a861b1252 0x2d7c0208d6b0a5d) (w 0x30dc5348a3d1116 0xd844c780810a12 0x238c4e1807900da 0x15c754820d041e)) (q (w 0x80c4f3835917ce 0xd86041861b1252 0x2a4023804101cd 0x83410788e31386) (w 0x287401280691d52 0x3a4041836115ee 0x9649489e700aa 0x222a023c5651a11))) (q (q (w 0xf5c6c740e79752 0x3a42f285c881d3 0xf5c76640e982ae 0x9cc0028b5f1752) (w 0x24a4871850c86c3 0x23417a45099436 0x1494481450d862a 0x26a450d85090b4a)) (q (w 0xf8458a850d11c6 0x35ac02a806d1386 0x3a450589fb16be 0xd844458029148a) (w 0xd8613a8e8081d3 0x2bdc32581b50dc5 0x37d40ff81fd0272 0x258c0418e991116)))))) (q (q (q (q (q (w 0x19bc2a0862d0c6e 0x14261c78a0b0916 0x864481816f1435 0x143e2a082211386) (w 0xc6c18f906b09f1 0x10f426a85a70836 0x15044af8a31148a 0x13ec21f431b9352)) (q (w 0x28c42e885cf09c6 0x106c505848b12c6 0x1dbc167831b0d6a 0x122c4b1850f0bda) (w 0x8844e182191206 0x18b450585410a12 0xc7e31686368637 0xc6c49481330e1d))) (q (q (w 0x17d418f431b9416 0xc7e50585410192 0xf5c6d481b51dd5 0x1b8c3158a510402) (w 0xc1a27dca0b13ce 0x2bdc139830901ba 0x279c10081b1036a 0x17442e7802081bb)) (q (w 0xff4315841b10ee 0x222c04180dd1436 0x18b474c863712c6 0x122c2a08a31024e) (w 0xc7c18d898f1416 0x138c35a84fa8043 0x322c720888b0106 0x3a6431b808712c6)))) (q (q (q (w 0x173c316843f045a 0x8424281070282 0x122c18d898f063e 0x1504505895f1462) (w 0xb6c3f589608043 0xf8c110845508a2 0x21c1c48754810f 0x21e1f1822108a2)) (q (w 0x3760d9819f059d 0x6cc4d48cf11385 0x118a083c19f1206 0x6d450d82130a96) (w 0xba45a4819f1206 0x41e083833311c6 0x18c00689e71955 0x341858106801b))) (q (q (w 0x9d40578dba801b 0x52c0eb8188820f 0x6ce0ab81668363 0x6d62218393081d) (w 0x1e6a116c1811f8d 0x391c2b942db8b62 0xc7e19b83e88637 0x1ca01dc3350075)) (q (w 0x42fa039c46f08c2 0xe4e7da8b1b1412 0x279a033c13900cd 0x1cdc1fd43e980b2) (w 0x12dc34b44438916 0x1104176873106e6 0x37aa237c81910c6 0x16fc0bc41038206))))) (q (q (q (q (w 0x1f3457181951886 0x11ba242c95f1462 0x12de1bd836305a6 0x222a1b1c5c306c5) (w 0x65c4c844e396a6 0x16c40bc44fb9366 0x258c291801f0962 0x7e0ca81910be6)) (q (w 0x299c04b85b50f75 0x16620bcc1951552 0x6542df826b0bae 0x354a258c3fb0f9a) (w 0x125a194c329064e 0xccc1948dd111ae 0x143e848890c8a13 0x170222bc4571115))) (q (q (w 0xfd425382a50556 0x962152c3e10f56 0x27240b490d51f6a 0x5a46228b390b56) (w 0x5a62d58b391392 0x443212cc2030939 0x96484f83f5884e 0x15ce0a38c4c8a4b)) (q (w 0x5746e281d90101 0x11406d80e101ca 0x47c09e82b502f6 0x56c5f0808081c3) (w 0x5ec0e981dd0356 0x384125801100d6 0x1c141ec811f0ae6 0xce412c820302d2)))) (q (q (q (w 0x4612c83f50a4a 0x3865b482091bf1 0x39600884930d26 0x19fa0aec33908a9) (w 0x386070816987be 0x4407084251d51 0x82447e40e181ca 0x108475440e59246)) (q (w 0xf64228801101c2 0x126a008c20301c2 0x22070c18102c2 0x260a382dd007e) (w 0xfe471820d1251 0x5fc2e4802b053d 0x4402c803e82c3 0x30c31380808023))) (q (q (w 0x3f241ef8e42807f 0x17457b81050026 0x2b4c3d887350103 0x19a40ba41058286) (w 0x1fc71e83c50b9a 0xb846418249167e 0x17408290bd0672 0x2b4c3d88b390e6a)) (q (w 0x38f41b541058286 0x386c659817100f6 0xf14431824d0b9a 0x298c65a81bc80f7) (w 0x1c4313800700f6 0x174082803f0062 0x2dc0a18bb70e6a 0x30a201fcad3143a))))))) (q (q (q (q (q (q (w 0x2416e81250392 0x186c39a8007007e 0x20456940098286 0x16400481430e6a) (w 0x114a01fc2030022 0x17ac06183271cea 0xa3c28a81f50cfa 0x1fc57d85cb0bca)) (q (w 0x6bc35483590222 0x414004803f0492 0x1cd41018ad300ba 0x50c59c861b00b2) (w 0xf446b1403f8022 0xe1c0bd81770bc6 0x80c5698bbd08a2 0xf6412780110286))) (q (q (w 0x29c37c4011807e 0x1044ec403f8022 0x1c43af88ae80e3 0x32ec2b285fb09b2) (w 0x1c043ef885910b6 0x45c0d1803f0022 0x60c05c80a70022 0xfe101815303f6)) (q (w 0x232c02089651375 0x2362038c0831366 0x7fa03dc9b9042e 0xfe0a98203007e) (w 0xc1c1848297048d 0x16400280248103 0x30ba012c03f028e 0xfec41f852709b2)))) (q (q (q (w 0x2e9402085cb0906 0x50c08b8083015a 0x4458c81bd0226 0x50c10181ff00aa) (w 0xfe0a1820303f6 0x50c01f80a103fd 0xfe0088203022e 0x22aa053c5cd0935)) (q (w 0x2b1a092c041055a 0xfc10180c900b2 0x9429e86fa828f 0x50c1018ec30022) (w 0x222a012c03f028e 0xd94744403f9f0e 0x157a0a3c10304ea 0x4601280590022))) (q (q (w 0x3b4012c27f03e9 0x5d6057888a82e3 0x171402b81132089 0x44e09e811b16e2) (w 0x420d1c3371115 0x125402b401196be 0x13141a28e1e8357 0x175c1b141afa18e)) (q (w 0x14fc16485e1058e 0xbdc55782f51522 0xf14447830b1ff6 0x2b8c62183e1162a) (w 0x109c08241bd87f6 0x3ed445081bd14ea 0x13ac4978011035e 0x1ec47168fa11066))))) (q (q (q (q (w 0x2ac4a0888b0436 0x7fc28381830106 0x3e84499814303f6 0x41610d87b11c5a) (w 0x14ba0d7c0ad15a5 0x2b4a092c861024a 0x38b449981250106 0x6f610d8ad2824b)) (q (w 0x2a1426c875f1155 0x149c5858e2d128a 0xfec41f827b0906 0x222c09281bd0106) (w 0x6bc4a0823d125e 0x86c3d88e2d1f42 0x4965af87b509d6 0x6a62e481a90b95))) (q (q (w 0x196032860509e9 0x6be0fd81390d31 0x6bc0cf819d1155 0x128c3ed419d9c22) (w 0xe6a0d7c0051f2a 0x1ac41a885e1086e 0xf843ff80111f8e 0x8540ce88fa837b)) (q (w 0x80c4dd8b07115e 0xb43128158833b 0x108c24e8f46805b 0x7260ce8203083e) (w 0x3d1c1ec8ef30339 0x6740e4849300ee 0xb60168fec80ef 0x248429885110a69)))) (q (q (q (w 0x5dc283803d01b6 0x1b44c389d7005a 0x41f40ac402d8c02 0x435403683a502f6) (w 0xb448389f281b7 0x182406d85cd02b6 0x47c51f855103ba 0x43542268f47068a)) (q (w 0x124c008820313ae 0xb603b819d0392 0x36e1ec86931e8d 0x6740e48493005a) (w 0x36e24980da805b 0x3d1c6a582850719 0x36c86a825702f6 0x37142a881110216))) (q (q (w 0x124c03b802d0236 0x4410189d70392 0x3124522402d833a 0xb446d820d1242) (w 0xd243c04077833a 0xdac3048a45163a 0x298c3908a3f0a96 0x3d1c2e983410846)) (q (w 0xf8c1ef83d91486 0x2b8c4518077076a 0xb446d83fb078a 0x440ce8fc70406) (w 0x94433f8f46805b 0x236c52290a7164e 0x23ec101819d0426 0x60c1974077805a)))))) (q (q (q (q (q (w 0x4e428381fb13e6 0x253c70880771156 0x1b44c38fc71442 0x131c509860f0022) (w 0x19b40ce821311b6 0x1de01688fb0406 0x3d1c34383890eb5 0xce42288a3f0526)) (q (w 0x13145e590ab0616 0x190c2e98a4307c6 0x84c46d80770b9a 0x3f1c0ce802d11f6) (w 0x2912016c2030022 0x339c29d407780b2 0x154c25840db881e 0x4461e288630a42))) (q (q (w 0x103a08fc13d0479 0x20fc306801f0962 0xfec2ec8ccb0f9a 0x253c4f98a910a7e) (w 0x4e651f802d1442 0x13e20acc1330a41 0x3444280415b8af6 0xdc41c041778836)) (q (w 0x5ee2c1889d0e46 0x3c5a0c8c191081d 0x16bc2dc419d8512 0xcac44541c98256) (w 0x7662048f5683a7 0x12320fac4090881 0x65c3e482ef14d6 0x214428f41fb94ce)))) (q (q (q (w 0x91e20d83fb06fa 0x39042bd8ebf0ded 0x92e871840e8493 0x3e72126c3cd1115) (w 0x3fa127cf1b0586 0x151c20d40ff8d36 0x263c6a789a884a3 0xb5c0e542579436)) (q (w 0x9660408dea8397 0x12ba13dc5d30965 0x26dc4d842898776 0x4561eb8114851f) (w 0x72641f81c909f1 0x96214bc48d1459 0x25fa081c2750206 0x24b44ba88e903e6))) (q (q (w 0x14742fc42599302 0x20c081429f887e 0x1f3420781e9024e 0x310c25842b587f6) (w 0x154c4cd89a712ea 0xa1a16bc3fb15c6 0x290c143c26b0b7e 0x1f340ca8a2d131a)) (q (w 0x12144c742dd87f6 0x7a4207829f14a2 0x16c214fc3fb0f9a 0x261c2cc84d901fa) (w 0xfec3e681951302 0x438c15a829e85c3 0xbbe02c8c6d168a 0xbbc44590e30135))))) (q (q (q (q (w 0x193c0ef837500b2 0x29e0538fc685df 0x3622184c84d0a69 0x12d42bc873f0812) (w 0x16f43fc43278b62 0xcbe1b7832b86a6 0x2fa1a4c23715a9 0x27ea05fc5fd0aae)) (q (w 0x2d62177c05905de 0x8ea0d0c0b50342 0xc2c58f8e8906be 0x207c25e82ed024e) (w 0x68411e42ed84ea 0x31f20d0c27d1782 0x14d42688083008e 0xe12023c49f15fe))) (q (q (w 0x6e40768c37024e 0x65c02383538a72 0x38a4177849b0b9a 0x168c1208878808f) (w 0x182c306854909e6 0xd041a3830104a6 0x9065188a51212a 0xbb4471886b1152)) (q (w 0x9f40218775076a 0x3f1c375866f020e 0x3f4197855c820f 0x13440cb895f0b66) (w 0x413c47185570a66 0x19bc1c782690106 0x41c4458a451386 0xbbc0208e29008e)))) (q (q (q (w 0x2f0405f404780b2 0x77c023846708c2 0x4f457b404785de 0x2ec6848565186e) (w 0x14d427484d10106 0xd4c24f89d115fe 0x65c24d80410b9a 0x41e17780591352)) (q (w 0x28c484a8289131d 0x4f64e1819714a2 0x38a40238fc700b2 0x32ec08f4107820e) (w 0xb546848565186e 0x14d423d84d10106 0x77c4e88aff08e6 0x153c034411f893e))) (q (q (w 0x26a4020849b023e 0x11c08382ef00b2 0x3f1c09e8e28820f 0x279c0238059020e) (w 0x20c5d0404780b2 0x41e342853504b6 0x47e24f859f0341 0x3502023c0470c9d)) (q (w 0x83c023413d8906 0xdb4285404797d6 0x6862ab80af066e 0x3f2134c2b51115) (w 0x9a2144c2ad09c2 0x176413542698136 0x152c55941118222 0x126c500426b8646)))))))) (q (q (q (q (q (q (q (w 0x126c7e342d58b9a 0x1e44176c5cd0ba6 0x269c0df879085df 0x20c070432f85aa) (w 0x444290434781c6 0x27d413489890223 0x285451289531346 0xd4e0238cad1492)) (q (w 0xd8e29f846f06f5 0x9a2081c1031115 0x27e44d3836b832e 0x2a5441f801e86e3) (w 0xf841fd8a91087e 0x266c498853f04d2 0xa242de401f86d6 0x102412287dd104e))) (q (q (w 0xc5c04783bf0782 0x222c58a85131a0e 0x38c15a83e1094a 0x27b449f8995019a) (w 0x19bc0ef8371003e 0x51c4a2401f871e 0x336420a814911a6 0x17340b58fc71116)) (q (w 0x27ac548862b0b3a 0x7e00f893d1432 0xe042eb836f09e1 0x2a4416b8c970b4e) (w 0x25d44d389311336 0x10416e4147837e 0x34409c416b92b6 0x171417d856505c2)))) (q (q (q (w 0x310c3158fc70082 0xb242e6858d02d6 0x65c29f8a91094a 0x148409380e3012e) (w 0xfec42c83c510c6 0x7c0a38c6d1102 0x177a09cc04706a6 0x211442c89f309ba)) (q (w 0x82c00d80410252 0x38c29084a507f6 0x175c4ca893f13da 0x188438187910bb2) (w 0x3344fc897b0ac6 0xd4c00f81df0272 0x120c6454139808e 0x49c20585c91396))) (q (q (w 0x17342ec85d71f8e 0x10fc01b85a7107e 0x26641fd8a910e06 0x28644bf893d0776) (w 0x11c00f813913d6 0x164528401f86a6 0x30ac11883f88273 0x151c14b83090fea)) (q (w 0x129412985d30a72 0x228c43183e10f56 0xb1c35d4147878a 0x20843d086ed0ca6) (w 0x16642cd841d0f1e 0x182c40f88a31102 0xefc1e085450a8e 0xdfc1f083c518da))))) (q (q (q (q (w 0xb544d087910836 0x264c4cd8931134e 0x101c000416b8cde 0xc5c235819d0812) (w 0x25c43c78a9718ee 0x207c58a87ab1116 0x278c52183e1056a 0x65c1c7866f145a)) (q (w 0x3f1c09581468003 0x102404181270302 0x23c29083bf0782 0x341c18b83ed012a) (w 0x415a888b0a26 0x294020816b032e 0x600f838f008e 0x51e330866306d1))) (q (q (w 0x382000c0010c9d 0x25f43c840e1815e 0x11c19789a282d7 0x69a0cec001003e) (w 0x7ec5c181270176 0x126c24f85cd01c2 0x14c44589891492 0x3f1c3dc857080a7)) (q (w 0x7c02381c100a6 0x14e0ce81970002 0x20c09381330459 0x263405dc0e30a42) (w 0x166c243804e81c3 0x129430585470256 0x261c23f862b0a42 0xefc1e08981125a)))) (q (q (q (w 0x5aa027c1970776 0xd1c7e3804f02b2 0x400f805301c2 0x602027c19d0082) (w 0x49c81988d3015e 0x33cc01b820b1116 0x286450a897f0776 0x7c000804f1332)) (q (w 0x4444bb4001808e 0x26d449a89af0eea 0x44e089911366 0x11e0008774803f) (w 0x7c02380bb12ed 0x600089b31322 0x18c0358fe50755 0xc1c5d48b5906ca))) (q (q (w 0xc2c181401f84ea 0x61078000808f 0x2faa00fc0af003d 0x325c4c740018002) (w 0x20fc2e680de809f 0xf841fd841b152a 0x7d4447836280a7 0xed42b0406b9032)) (q (w 0x14e2a080528177 0x37e33086631881 0x61420581b5040d 0x2070c3c51032) (w 0x4bc0f5400180aa 0x8bc66e895282b3 0x6161f7839e82d7 0x27a0cec3bb14a1)))))) (q (q (q (q (q (w 0x2ec1d841a78366 0x120c5b2825b1fea 0x20c1f288750352 0x134407e85de8177) (w 0xba456085370096 0xa7a0dac0830a32 0x7061fd8859032e 0x222a0f5c02111c5)) (q (w 0xb4435d41f58dfe 0xb4c06a41fb8552 0xf0421a84b906f6 0x341c2898689077e) (w 0x81e02c90e281ab 0xec2116c133006d 0x154103422f8092 0x1e8444f844e84d3))) (q (q (w 0xec415c80808513 0x55e0ab82731c66 0x82c04285bf0409 0x19aa102c40f07c2) (w 0x214193420b897e 0x1b641058aca810b 0x1584023840c8417 0x12471983b5069a)) (q (w 0x165a023c09f045e 0x12c4484049876a 0x6d42ef879516ae 0x20c28c82e904fa) (w 0x222c0d38172836b 0x11e2078127008e 0x3c4261834312c1 0x14e4112803d06da)))) (q (q (q (w 0x4ac129808511c6 0x7cc48180471f8e 0x20c4af8a31013e 0x206450d80e30036) (w 0x103c09383c510c6 0x15ac2bd8848808f 0x1b8c06880fd0b12 0x2440208a450146)) (q (w 0x6c4af81df13f6 0xfec42c8a1b01c6 0x38c05d85ab081e 0x28f420781271436) (w 0x38a409c80471496 0x2ee02c800104d2 0x292c05d827b1f8d 0x28f47148a31008e))) (q (q (w 0x9a409c800100b2 0x28c408889fa808f 0x15a05dca1b12be 0x3bc0788079008a) (w 0x186c11280bb0502 0x3f1c481808511c6 0x95c07081290616 0x49c023898f009e)) (q (w 0x20c00d88190f9a 0x38c1e283fb081e 0x28c44af89e71436 0x38a4134813900b2) (w 0x9f4445404780aa 0x12602485a6810b 0x49c0d4861b0355 0x77c85281e70106))))) (q (q (q (q (w 0x15a05dd0e313ce 0x16fa088c06917ba 0x11c5f5412b89ba 0x15f42ea8c2a808f) (w 0x110c0f180970122 0x6ae0088fc70bf6 0x122c31984d91916 0xd9a0f3c0111f8e)) (q (w 0x11a117c6d109fe 0x92431b4269841e 0x15f426d81e30262 0x216441f823503ce) (w 0x15a41f2887507f6 0xbf40d580111f8e 0x447e385d3035a 0x216442883c510c6))) (q (q (w 0x35c479413187f6 0x6b61628aa08357 0x222c2ab831f0e19 0x1a1c344808f05f2) (w 0x6b4306841d0c62 0x120c244848f0ace 0x48c1d38d4d0106 0xde40d589770266)) (q (w 0x228c42888590262 0x26cc27d83c507f6 0x44dc89b5126a 0x27042e981df1aa6) (w 0x11c0088fc704d2 0x16846a882a08263 0xd0c1e9826f1a16 0x3cc2618dfb128e)))) (q (q (q (w 0x23cc29c83cf007a 0x49c0f18db70c6e 0xfec2be83a7107e 0x77c6a989b90406) (w 0x26bc7e389c10ba6 0x40e18011129a 0x3ce023826903be 0x222c04182631741)) (q (w 0x305476f85351376 0x8bc4dd41ad8aae 0x162c20e876b0d8e 0x6b44de8689196e) (w 0x2c5424184891a9a 0x218c44788a310a2 0xf141fd83e1074e 0x77c6a989b91322))) (q (q (w 0x447e389c10ba6 0x3cc0d589770262 0x61348001008e 0x11e14283dd0ea5) (w 0x562079c53f13f5 0x1fdc2064097812e 0x3f420382a30006 0xcdc3718049060a)) (q (w 0x2442fa888b0082 0x38c0b9801b0106 0x77c4fd895f0a42 0x38a40cb8059071e) (w 0x2460a781888093 0x2a42024c0490c9d 0x14fc1fd85210392 0x18345258a3112be))))))) (q (q (q (q (q (q (w 0x1f340bc413188fe 0x1b8c4af83fb01fa 0x38a41c780590b56 0x4c44fd414f853a) (w 0x38a40a78fc700b2 0x752024c0490082 0x193a098c2b3201e 0x65414340498092)) (q (w 0x27ec518895f0146 0x1f3442c8a45131e 0x77c02c83fb0a42 0x104051c64f1c52) (w 0x112a024c0550092 0x53e1e2888f096e 0xcdc34e823906b9 0x431c86c41598d36))) (q (q (w 0x299c29688d31746 0xf9c3bf80c91116 0x5720b9c3fb0f9a 0x14c47183e30456) (w 0x17142b280d1141e 0xfec42c82c11ee6 0x1dc2f289fb024e 0x16471481730082)) (q (w 0x6442a9815a80a7 0x24c44cc8247012e 0x13443187cd1336 0xf141fd8173019a) (w 0x3f1c099837d081e 0x103a029c1df00a6 0x70450d4097840e 0x14c14e806d00b2)))) (q (q (q (w 0x266416b899481a3 0x1b404b80d11262 0x1640e0405380a6 0x26c045888b04ce) (w 0x25ec2b7897501c6 0x154036805312fe 0x22e113839280a7 0x22c1148c830861)) (q (w 0x25e11e83488117 0x14441be865d0835 0x56e2f2849a81a3 0x15ba0aec06d1b6d) (w 0x9fc458417380aa 0x14c2e980d082f3 0x28640ae81898266 0x3f1c09980550a42))) (q (q (w 0x6247e3419182ba 0x6260c889a702ba 0x61c6588bab1115 0x134403080e3128a) (w 0x1dc57f808306b2 0x10429c8181186e 0x34420d8881024e 0x173402a815d07d6)) (q (w 0x38a402981890936 0x15fc2bd8e2a80c3 0xfac44082ad0f06 0x4354697888a8303) (w 0x61e1f18227085a 0x61c4ce4189941e 0xb047b98189032e 0x12b43e680d10b9a))))) (q (q (q (q (w 0xdf420783fb0106 0x5740298fc70266 0x1840ad805500c2 0xec256405380a6) (w 0x1ce233807280c3 0x1422068caaf0059 0x61e1018455065a 0xc2c17583f30899)) (q (w 0x198c27e84f88313 0x194c29b8e5d0a22 0x15ec0c0886f09a2 0x16cc11983510b7a) (w 0x20c1f588810cde 0x4cc091808f012a 0x17041da8c808323 0xc4c1878261089a))) (q (q (w 0x2e8450684270616 0x64c65690e301a2 0x2bb410181e1032e 0x3f1c1f08b1507ca) (w 0xb40368db70022 0x3f1c6db81910327 0x1b444580550022 0x6420cac053005a)) (q (w 0x1540168195095a 0x36dc0088fc71116 0x646020806d00a6 0x1640ef808b1d51) (w 0x6440cac053041a 0x244c4fd41918082 0xfec3e6813321c6 0x12b20d5c0111f8e)))) (q (q (q (w 0x1640d541938326 0x14c0368db700aa 0x1040ca888b0322 0x211c09e85368323) (w 0xd440c0800309a2 0x20c04a808f0466 0x214409981230b66 0x235427c400387f6)) (q (w 0x14cc29b85570a22 0x6042bd84d109ae 0x23c044823306a2 0x16cc0018083012a) (w 0x81c099866f0246 0x36dc0088fc700aa 0xb4445819100da 0x194c0fd400380a6))) (q (q (w 0x1fc443883250113 0xa0c130818f0b76 0xa540688ba1041a 0x2c54016813303c2) (w 0x3f1c1f5888107c2 0x1014661413d8022 0x4f4091855d1792 0x77c219802d0006)) (q (w 0x36dc09982030cde 0x14c0088fc700da 0x10444581910dd6 0xc02081948007) (w 0x3ed40b4899c8007 0x143c10688c91906 0xe02981df0006 0x14e189830f0b81)))))) (q (q (q (q (q (w 0x98c1858a3b0739 0x197c339413d8e26 0x21d451e80530cc2 0x292c156846b07ca) (w 0x7a40978397011e 0x1f34871840f0b66 0xc0ae805907f6 0x14e02a888b00ee)) (q (w 0x82472e86d30825 0x21bc40a8a370ca6 0x2c5444085bd027a 0xd3c1a8840515da) (w 0xf841f581230466 0x4cc2d9855d07ca 0x447e38db70326 0x222c02a80530406))) (q (q (w 0x1dc001806d0866 0x3ed40e6845280a7 0x20c1578427044e 0x14c0ef82590d92) (w 0x438a097c06d00aa 0x58467e416980aa 0x49c2f283e304ce 0x2114095859882c3)) (q (w 0x294425985d90bae 0x7cc481822702c2 0x257c50d8a31094a 0x1f3445c885900ee) (w 0x292c207812907f6 0x22e47e38055147a 0xfec3e6805302d2 0x287a094c003025e)))) (q (q (q (w 0x3ed406082271412 0x16409440c191f2 0x77c1f181868253 0x39458d84ca8257) (w 0x2402072c1870406 0xed407286f30116 0x3040ef81870256 0x447e3820d0412)) (q (w 0x16400180530252 0x176412840538082 0x98c0c2852e8117 0x447e3813303c2) (w 0x14c02a80608183 0x39bc3a78b7280c3 0x10146e38e97167a 0xa8c16c84a70e0e))) (q (q (w 0x3f1c0418305060e 0x103c3e6813303d2 0xc19a806d07f6 0x5ca030c05300c2) (w 0x1840ae40e580da 0x1542978a1080c3 0x154697412983ca 0x1f3415681970252)) (q (w 0x4ae445800307f6 0x186c2418d011585 0x11ac0d481670616 0x233c0938fc70106) (w 0x22e40f4839711b2 0x16cc04d8b43081e 0xfec3e682ad0256 0x222c00183e510ea))))) (q (q (q (q (w 0x77c02a80cc8257 0x4a41fd87cd1aca 0x33600182ad032e 0x155c48e86cf0445) (w 0xab40cb8129019a 0x104a066c3450006 0x120c0d4412983e6 0x4a450889eb0cea)) (q (w 0xb3419282430516 0x11ac02a87f11022 0x3f1c041808f0b7e 0x8cc1a78397024e) (w 0x157420788b903d2 0x32406685b30136 0xf943e688750256 0xc375843307f6))) (q (q (w 0x39404dc88b055a 0xdbc19581e8819b 0x157420787cd01f6 0x334072c3fb0b66) (w 0x184445809b125a 0x104029806d00ee 0xa440e58a0280c3 0xcd40c38453177a)) (q (w 0x80c00181df00da 0x29c43b08a3c8137 0xf945768db70182 0x3652060c00300da) (w 0x60446c89f109a2 0x20c04a808f027a 0x48c4898351080a 0x2c5406085b30aba)))) (q (q (q (w 0xf941f087cd15da 0x1dc04d888b07f6 0x4cc001820300a6 0x1b46db80111f8e) (w 0x26a40208061041a 0x6dc088400380b2 0x14e02b849500d2 0x18604e85b50f65)) (q (w 0x2e7c0fe40698036 0x3a3204dc003121a 0x27600181831a42 0x306057833308c9) (w 0x1a602680f900d1 0xc2c0348c5b0739 0xab413187130a5e 0x15464884971116))) (q (q (w 0xf843ff8b15123e 0x241428c80c90136 0x3484001809d1242 0xed40c440cd8306) (w 0x3e61f087ab0702 0x17cc72e86f1087d 0xb3419281810ca6 0x176c7ed886f0fe6)) (q (w 0x2e841418261072e 0x146421980691212 0x22041f087ab162a 0xc490890507d6) (w 0x222c0cd81990cde 0x1704437808880d3 0xa0c13080f90bb6 0xf8458a89091742))))))))) (q (q (q (q (q (q (q (q (w 0x241448d83eb1102 0x226445819b0006 0xc2c1da8ae10899 0x18413082f3073a) (w 0x222c15680690112 0x32440cc819b092e 0x33433780551232 0x2c54219809d1242)) (q (w 0x32404d83e10ffe 0x60c69089050a32 0xe0c0e840698006 0x2bc0608f850522) (w 0x11da044c88b08ae 0x10844d4409b8006 0x114419f8339133a 0x388c15b409d9b96))) (q (q (w 0x6bc4998af917c2 0xed41ce8263133e 0xf843ff8999013a 0x42c09380ad0112) (w 0x346204ec5071a42 0x1af432f86530596 0x18412e80510afe 0xc2c557846b003a)) (q (w 0xd442028a75027a 0x16cc2ae8233069e 0x141c093809d055a 0xc02a80890136) (w 0x1eac3ff8b150a32 0x3241f5888107c2 0x76020807700d2 0x2b8c1bf83c7014d)))) (q (q (q (w 0xc6c6f0405187f6 0x1a656c80bd08b6 0x1a2044d09505fd 0x18e56c842b00c6) (w 0x11540ff83b520fd 0x1c4c5d0830b0106 0x222c51e82631352 0x1ffc58a806d00c6)) (q (w 0xada04ec07707c2 0x1a40878be11c7a 0x53404b40a795b2 0x17ac2ca86cb0b96) (w 0x126c24f81f7162e 0x4744a2409780da 0x2c8c53189e9141e 0x1443158e3d0a72))) (q (q (w 0xe5412040af9432 0x120c84a85b711c6 0x2b8c428825b0d0a 0x19bc1e288a307f6) (w 0x22434f80af0dd6 0x104422940c19f8e 0x11ac041830b03fa 0xab41f08b151742)) (q (w 0x9045e385b28193 0xdfc47185f30bde 0x304328857f212a 0x1bac34f80af0192) (w 0xab404b8fc70112 0x2b8c42880a71116 0x1dc1e288a307f6 0x10404e89a90cde))))) (q (q (q (q (w 0x16400e80550136 0xf8c6b68cb28113 0xd5204bc2ff0b9a 0x62c23e869b1972) (w 0x27404480a7012e 0x15404d804100b2 0x37ba00ec15d003a 0x174c548408982a6)) (q (w 0x2765428e3c812f 0x292a053c0ab0f85 0x27ec52885d31522 0x30619a8772815f) (w 0x1a6c65c8e4506a9 0x389c22a40cd88fa 0x114a07cc06d066a 0xcd407c8bbd039e))) (q (q (w 0x3ee19a841881f3 0x2b4c0cf8a1d0139 0xb242e68e3d0e6a 0x292c1fd8ae31522) (w 0x24a40578fc713f6 0xc494409d8006 0x38f41648a4a8007 0x4432057c3fb15c6)) (q (w 0x4461f184511796 0x386c20d85cd010d 0xc4fd80af0222 0x16400e8055013a) (w 0x27613180c8810f 0x2401d800f0185 0x41401a8ad31f6a 0x39c4569400994c6)))) (q (q (q (w 0xdfc2e6807f0e6a 0x2600180091c7a 0xd653180351ed1 0xd471e909506fd) (w 0x28f2004c0590012 0x222c4d480c904c6 0x2423e80cd01f2 0x21c02c800300aa)) (q (w 0x36dc00e804100ee 0x26a001c3e900da 0x222a001c0030442 0x150c03e40098666) (w 0x238c4fd8ec71436 0x8f4432401d9496 0xee139888a806b 0x222a03ec0b71115))) (q (q (w 0x9d4445407f8662 0x2de196888a810f 0x222a058c0b11115 0x2d444540ab8156) (w 0x2f605e888a816b 0x229a061c2b11115 0x37c444540cd85d2 0x4466f9888a820b)) (q (w 0x222a091cdf51115 0x381c445412995de 0x4be59d888a8257 0x222a09eceeb1115) (w 0x25ac445414d96b2 0x576807888a82a7 0x222a0b0cb1b1115 0x2eec44541679466)))))) (q (q (q (q (q (w 0x5ce347888a82d3 0x222a0c0c2e9112d 0x397c44541859f0a 0x6260ea888a830f) (w 0x222a0c5cb1f1115 0x10b4445418f857a 0x64e79c888a8323 0x222a0cac46d1115)) (q (w 0x140c44541978576 0x4fe09f888a8337 0x222a0d4c8031115 0x385c44540d981b2) (w 0x10e021888a8357 0x222a013c0271115 0x9b444541ad85c6 0x7061b2888a836f))) (q (q (w 0x222a0e4c6c51115 0x193444541cb84ee 0x74655a888a839b 0x222a0eac21d1115) (w 0x126444541e19bc2 0x79625e888a83c7 0x222a0f3c2e90a2d 0x120444541e987e2)) (q (w 0x36006888a83e7 0x222a0fbc2e90a99 0x45444541fb86c2 0x3fe07f888a822b) (w 0x222a040c0811115 0x37bc44542078652 0x226044888a8413 0x2fa07dc0fb1115)))) (q (q (q (w 0xba482940bf85d2 0x4c6098888a841b 0x222a0dac1b51115 0x1a444540a7814e) (w 0x5660ac888a80d3 0x222a031c0631115 0x684445411f823e 0x306060888a8343)) (q (w 0x222a07cc0f91115 0x55c445401f803e 0x876477888a82af 0x15a110c0111f8d) (w 0xac55342238d4e 0x1aa457b402b81e2 0x2402078caa11c7a 0x15403142278426))) (q (q (w 0x240558d7280c7 0x3e40ea85f08453 0x73c11440f98ab6 0x61422b8bbd0252) (w 0x1dc00e80090156 0x884036806300aa 0x26c020805901f2 0x26a200ec0030406)) (q (w 0x26c0018203013a 0x28f40208077003a 0x644161401d80b2 0x2405580a7177a) (w 0x340344009836e 0x80c02c8063979e 0x27600180410136 0x72c01a811d0025))))) (q (q (q (q (w 0x5840f182bf016e 0x89a053c0730012 0x29c471813f01e2 0x16402a82211c36) (w 0x10404d82030012 0x29e04e801d0006 0x20c2a080f102c5 0x3040c889fb11c6)) (q (w 0x15411080a701f6 0x26c101800900b2 0x274001801d0082 0x2740068166813b) (w 0xc04d820300b2 0x2761018062801b 0x3eec0b0824f0311 0x84c48140a7843a))) (q (q (w 0x16404e80a711c6 0x10404d8009001a 0x7400180110406 0x3606780ca8013) (w 0x83408581af0069 0x1b46908507015a 0x1aa441d8034813b 0x80c036820d021e)) (q (w 0xc004801d0136 0x27ec37186be814f 0x2de15683eb1102 0x1acc340829b1f91) (w 0x7405380b70ca2 0x38a4064825b00aa 0x26c020807700b2 0x29e00480030406)))) (q (q (q (w 0x7402c869f1ed1 0x80c0538a630082 0x2f8404e40a78006 0x84c618409d9a42) (w 0x63447e40b791c6 0x27ec49e89070c66 0x2a8429c80b7013a 0x7404d82030ba6)) (q (w 0x294471483eb168a 0xc110804100ee 0x1640538e3d0012 0xd145c8401d80aa) (w 0x14e400688e31986 0x294471e801d1542 0x2c5402a8e29014e 0x884101805907c2))) (q (q (w 0xc004804100ee 0x2abc4ae855c801b 0x33ec228830b080a 0x26a41f08b1507c6) (w 0x80c04d807700b2 0xc0048041001a 0xb6a001c06d1b6e 0x101c1444009825a)) (q (w 0x169c4518321063a 0x361dd83c5192e 0x20bc391858b0045 0x763e987d11136) (w 0x2cac011c1d10209 0x80c0cd812320be 0x1de105853480db 0x280204dc0031385))))))) (q (q (q (q (q (q (w 0x20c297409d824a 0x29e0c183ef03f2 0xa92036c3e900d9 0x2cac08b40a7814e) (w 0x4d418880a6816f 0xe741788399024e 0x32053c3e10ffe 0x1772006ca3119ae)) (q (w 0x134a047c08f012a 0x88c3ac40958306 0x23da060c15f02f2 0x66a064c17d14da) (w 0x141447140cb843e 0x6b47168034819f 0xd610c80890432 0x27044de8097135d))) (q (q (w 0x48c5958af68113 0x45a04bc219035a 0xc5c1b440cb8196 0x35b41ee835481e3) (w 0x3e6653815f2062 0x2ac10180b703a1 0x2de118816a8157 0x3ee0938bd703c1)) (q (w 0x2342a186b90a45 0x1602085c50d0b0e 0xab47f486bd09aa 0x2abc0968098821f) (w 0x1b44377817b0b32 0xf6c3488593021e 0x22041f08b150a02 0x1a4400e410f87d6)))) (q (q (q (w 0x174c832829707b6 0xfec42883c51146 0xab466e825d0776 0x102420383e1162a) (w 0xf1440c83bb051a 0x37c0878906803b 0x37e1e2888f0ba6 0x292c4af800d14a1)) (q (w 0xc02c89c31c52 0xd43818fc6801b 0x29442d382cf1252 0x1cc05289c3033a) (w 0xc0008059001a 0x270c0ce8512801b 0xc02c800d1496 0x7fc07d81fc801b))) (q (q (w 0x80c02080030156 0x26c0ce8929006b 0x402c83e10ffe 0x3ee00680738006) (w 0x28f2087c0590135 0x6745258a510de6 0x1640068221021e 0x294406f801c823b)) (q (w 0x2c5405b819d0442 0x19bc4e1821507c2 0x10401680fb023a 0x340018e2900b2) (w 0x16a2006c0591496 0x9fc30b85e70696 0x1bc0898af6803b 0x18241408299044a))))) (q (q (q (q (w 0x36c23a847b11c6 0x286c85280bb040a 0x3402a85e521c6 0x257c4f383e1152a) (w 0x3844818a4b1462 0x164714810f03be 0x3f1c02a82568177 0xf8454a838f0176)) (q (w 0x2ee087804900b2 0xb3c47183230881 0x18c0018219043e 0x1041e28819021e) (w 0x16405d89291496 0x15404b80ae80c7 0x18c4fd80bb1252 0x1c4c51e406380b2))) (q (q (w 0x2c545258317148a 0x43c02c8e2907c2 0x106a057c04100c6 0x1afc02685db09be) (w 0x3f1c329840d09f2 0x209c41082610722 0x1e6c3d08cdd02b6 0x35ac55789fb048a)) (q (w 0x10241dc8a451462 0x2c54440806b080e 0x257c68385130ee2 0x38a41e283e107d6) (w 0x104006873d00b2 0x43c18b80af0cde 0x13602c8a4b00c6 0x8542af80971205)))) (q (q (q (w 0x7600e833a80c7 0x18409381990379 0x6bc57b804b112a 0x279c28c801d1436) (w 0x7604180671462 0x10dc20380090701 0x24c369810d0b82 0x28f400e89fb18ba)) (q (w 0x344389825d04c2 0x7bc37c890319ba 0xab45188a4b0abe 0x1eac1e2888f005a) (w 0x8841f08b15016e 0x38a402c800d00c6 0x85410782170082 0x260268003021e))) (q (q (w 0x3605e81e1025d 0x11142ab802b1875 0x232404e8176803b 0x76056801c8057) (w 0x12e153830d110d 0x92a026c1d31945 0x2c847e389550266 0x1540514061850a)) (q (w 0xc000892880c7 0x1344b0406780b2 0x179405181b9047e 0x49c72780550c36) (w 0x8b401b830b1f8e 0x38a4020838f0ac2 0xde02c89e70012 0x934026806112c1)))))) (q (q (q (q (q (w 0x1644f380c10a9e 0xed4031800902f2 0x19c020838f006e 0xde02c8929021e) (w 0x11e4030c097059d 0xf1440c800314a2 0x1841bb406380b2 0x43c1e288190006)) (q (w 0xdfa030c059006e 0x26dc22584630232 0x25c16789031c3a 0x257c5188a1b00c2) (w 0x1641e287bf0006 0xdc02a810f1c52 0x12c188808e806f 0x28f449488870a5e))) (q (q (w 0x29144af8a311ad6 0x10402c83e1162a 0x18608780371c52 0x163c04c88851b39) (w 0x3f1c4fd86b11fd2 0x240c10d8125003a 0x238c02a8a1b0b4a 0x12c297830b062a)) (q (w 0x35ac51e871304c6 0x2c543758a4512be 0xfac44083e10ffe 0xdc714804100b2) (w 0x76004810f00c2 0x3e2c0778079172d 0x14e4221870b0106 0x15457e858f09b2)))) (q (q (q (w 0x26ac0d081a306f2 0x88410181c31aa6 0xa8c0e34037805a 0x60c0f0803307ee) (w 0xd40fe81ff086e 0xe3c00180370156 0xf843d587ff0012 0x74020820300b2)) (q (w 0x29a019ce29021e 0x1c4c13184390876 0x8841018a31147a 0x43c71480330abe) (w 0xf8458a8003005a 0x7600e804100b2 0xce087806300cd 0x2ee4167830b0055))) (q (q (w 0x269c0df8479192e 0xf1440c8003071e 0x19c01980590012 0x17c129402b821e) (w 0x49444f8fc7089e 0x101c18888e30f42 0x257c5188409059e 0xeec23c804f1772)) (q (w 0x24375838f0006 0x218c40c801d0cde 0x294402c83c51146 0x19c01980590056) (w 0xce039802b821e 0x974280828b08d5 0x11a47304035877a 0xd3c1868b110f42))))) (q (q (q (q (w 0x1c8a01bc44905e2 0x21f444f869508d2 0xdc20484070f42 0x42548328341006a) (w 0xf14451895f1462 0x1bac71482ad0776 0x164004801d0cde 0x43c01982210022)) (q (w 0x29440158041005a 0x3fc0ac402b80b2 0x25c11689288067 0xb3c18584bb1f8e) (w 0x2400185a70ac2 0x164087802b003a 0x1fc4b040359c52 0xa1402b86c103a6))) (q (q (w 0x40c47d38ce504fe 0x1640208035076a 0x24375802b08b2 0x6b40364035803a) (w 0x4401981171aa6 0x7402c8003006a 0xce087802b0012 0x1244185835d11c5)) (q (w 0xd61e288190ac2 0x257c204861f1cb9 0x1b04185844b148a 0x339413f805709ee) (w 0xedc1dc90311f4e 0x22047148035076a 0x43c375845907d6 0x2401981810ca2)))) (q (q (q (w 0xac1c7801d00b2 0x2fe41ae40358082 0x1a6c10b80471192 0x7402c8009021e) (w 0xde01a80410056 0x1be419e855901f1 0x39743678c87159a 0xb41f58881006e)) (q (w 0xcc0c08651006a 0x164004838f0006 0x26015801d0082 0x11640dc85e70759) (w 0x8dc366401d8dd6 0x244c7402b847a 0x242c0fa89268067 0xd600180010012))) (q (q (w 0x3da019c0590065 0xde0208033010a 0xbbc54083b5004d 0x15408f8fc70c56) (w 0x242c4918927121e 0xc00080370082 0x50408140278012 0xdc01380bd0066)) (q (w 0x20c0718a1a804f 0x12e0e4818e808f 0x13e71e8ae71205 0x18240ed812100a5) (w 0x398c02d84e910fe 0x1c5c3ab405389a2 0x17941d885c518f2 0x16e37483d70292)))))))) (q (q (q (q (q (q (w 0x152c027805314ba 0xc4e18a1b11c6 0x26a4525892904e2 0x12c185842f0382) (w 0x16400183af020a 0xa402a840104e2 0xcc01380410cb2 0x16b431781b4809f)) (q (w 0x103c2fd80fd0036 0x3f1c8718a1b214a 0xf8454a83c510c6 0x22043c183fb10b2) (w 0x24a45228a4b07d6 0x154027879509a2 0xcc02c80290082 0x2d457b401b804e))) (q (q (w 0x24a402389a8809f 0x6e02c801b00aa 0x1540aa8b0300b5 0x50409740478082) (w 0x10402381530852 0x6c019802900aa 0xb940c3401b804e 0xf5c0c982b9018e)) (q (w 0x1040a680e70186 0x9c00d8033010e 0x49c0f283e0808f 0xd7c0c9818b076a) (w 0xa40238929009e 0x9c04380590eea 0xcc08a801b0066 0x4c200dc0270036)))) (q (q (q (w 0x354c1d481750c52 0x6540ff402781ae 0x5a401380478156 0x36dc00882030006) (w 0x59a013c0090036 0x4410180690852 0x35cc0d28ac0809f 0x10040c482070392)) (q (w 0x354c0ba815d00aa 0x9c01b804f0cb2 0x36dc06b80110006 0x65a013c0090036) (w 0x354c0ba81310792 0x11c0438b6301ae 0x7c0e140378406 0x36dc01b82031aa6))) (q (q (w 0x2f3a00fc0030012 0xdc00f80ab03c2 0x80c6db8027010e 0x6e00480030036) (w 0x64a00fced51581 0x10401a402785ca 0x3c0e9804a806b 0x412007c01b02e6)) (q (w 0x7e138801f075e 0x4a012c3570049 0x940dc804d049a 0x1541ff801506be) (w 0xffc00784a90082 0xd4014804100aa 0x15a00ac0330036 0x13a420b80170a52))))) (q (q (q (q (w 0x11c42148795025e 0x196402a801f001e 0x2f400d8041010a 0x5601980150222) (w 0x217c1af86070315 0x5c1e4800e802f 0x402080850086 0x54019801b0006)) (q (w 0x3c0a0800c801f 0xcc00a80870082 0x20429582de801b 0x7ec3668f4509c6) (w 0x21c021800d0d36 0x3600d8033002a 0x3e49380d7013d 0x54426783a114d9))) (q (q (w 0x19ec07b88cb002b 0xc4de89b91382 0x52c1af80cc802f 0x5fc2c284cc8037) (w 0x2e3c112859b0072 0x2a04045803d028a 0x2abc368808301ee 0x3c447287a104b6)) (q (w 0xf04235888f162a 0x10f42038409076a 0xf141f0868914e6 0xc5c6838513055a) (w 0x246c490890f123e 0x248c493890d120a 0x10400680030002 0x35451a401f8066)))) (q (q (q (w 0xf144478a21147e 0x961f08b15016e 0xd6289813719b9 0xf144478055002d) (w 0x5e019801f001a 0xca012c0251485 0x3844464403781ee 0xf144d189a704d6)) (q (w 0xd3401a80a48073 0x2c5401c82ad0b66 0x60c0a8802507c2 0x5c01b815111ee) (w 0xcc020800d003e 0x3c4398036802f 0x401980170406 0x474640178006))) (q (q (w 0x1d435e401f8006 0x14e4012cc5909a2 0x69c1328fc70c56 0x5c04f8c6d1102) (w 0xab4004890b124e 0x2434006801f1242 0x7da01ac0030002 0x7c01a80830152)) (q (w 0x249c1f08b15013e 0x400680091216 0x8640fc401f8006 0xc0201ac009038a) (w 0x183c0c6816f0232 0x1f042058cf10aea 0xf1440c83fb15c6 0x14e403b898e806f)))))) (q (w 0x23a401a8591197a 0xc4bb8017006e 0x26344c0892d12ea 0x2400f876b12fe) (w 0x73 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1581242),(4,1523767),(6,13893058606),(7,74961887250726654008631326),(8,1761313),(9,98967590600851),(10,8043618186284040855687),(11,1117024664419950778),(12,3033037474736217297269997036726999104165650446),(13,8486326520059243053103),(14,1121528813870260431),(15,9150621002286169833504),(16,9298122840100021993489),(17,480378769548791265721774882849),(18,60152597443605768708121431821190520874),(19,1040456320841867310),(20,136903090692231),(21,75264524642092370478841990),(22,15704342561),(25,1523894),(26,56221765943081749382807686),(27,30226503090553558160113693),(28,5030619483044950811525409986887712),(29,100616522227758),(31,1085460979356147758),(32,235),(33,1085494516138827822),(36,927843782182043679),(40,1040445321496985632),(42,219),(43,116561924391106),(44,253),(50,1053958324973297819),(51,16644522142),(53,68457675951880885056771382506451910688),(55,936862535705043083),(56,100953349583007976342020160),(61,1035933477075992609),(62,87420772081710),(64,833264898251276334),(67,127005875298350),(68,74962256181109471610142752),(72,1035946125621125267),(74,932332544107618331),(77,16912957504),(79,126456119214201),(82,1966192),(85,864778549226487841),(88,87420772114478),(91,1360219033223684131),(95,1085481322737287215),(96,1121528812058198200),(97,95119232557102),(98,623997044324487271618218393794),(100,65894131946879341313622151),(101,72844938833260557180977185),(103,9297807567233841750048),(104,91282532722869768208785422),(105,136354878382214),(108,720663362090917934),(110,9298023791699646570557),(114,264937002055370742445702897690),(116,1135044010999996551),(117,1121515618656944322),(118,14430150867),(121,138552290451537),(123,1117024664419754118),(124,1121528813870219436),(128,129208120033446),(129,1040432129304018990),(131,6125859696912937899834266526113839),(132,7158106903557298151558),(133,7464753769368126177029977337618449),(135,1523776),(139,105563586428961),(145,87971601637422),(146,118208171581585),(149,72844938747696012753780782),(156,2031736),(158,58639691477374792870477870),(163,202317723639856),(166,1040432130646196270),(167,2434168957717639181860742751338528),(171,968374534729162798),(178,303),(182,1540340479873966102),(184,1121522765482598578),(188,16711852216),(197,1040432131183132718),(211,8486470661638013960313),(212,579424551788757579237524848686),(213,968361341394935854),(216,1035946124077424787),(217,968387731620216967),(221,614090803557945502307043065990),(225,105563720744993),(230,716158662482157614),(235,118211393020051),(236,27586980878749665626088987342541916282733447168034),(240,8633913987296629211182),(243,7600882804521855770671),(244,1040432129908039726),(245,9298122862641621360672),(246,1945599024791339022),(248,69822624248208381566926986),(249,716158662750642222),(260,720663361621123118),(264,292766414593564689),(272,704545),(285,873796743799586950),(297,1585333595127021600),(298,104581233963612967367802962),(303,255045873156951779398740230154),(319,16712114389),(320,954878033860771985),(327,856730678146176996343204773947),(329,62129386946608),(334,1687630),(348,12282405043),(353,98967590600871),(356,1585329197416046624),(359,1135012671697158205),(367,1121528813870252205),(370,1859763),(371,34155991723241357808361504),(374,127007485534297),(396,8892375600152152965314),(426,9187564043223227007144),(429,13960241230),(442,12886196257),(468,7084261373319203307553),(482,413),(485,75264155630656302309892268),(496,432),(500,195),(501,416),(509,428),(510,424),(511,9187564044875044675765),(513,101167351980179),(525,5906235424),(532,1035945575932190859),(543,6174670880),(547,299615645461887276137289482254),(558,69521130730622216217723014),(559,8043708243432174190624),(571,1294366),(597,106394770402106483938091040),(608,58639691477375343498862730),(612,8634004010904221769771),(626,968387730009669767),(627,1058460275534569670),(629,968374535870193809),(630,107215269904417),(631,1058466322915647623),(636,1837523629521952844),(637,8043645209524696244251),(642,292764765259038737),(646,11142189240628413808657),(649,508942495779250208),(653,9297875171811827785862),(682,6752183903911110189082),(686,481918149437284378),(694,1072111387911702669827462397966),(698,11806208973589243494429),(699,792356585258722879859044245536),(712,9150404803113427607606),(718,4464621016580431929376),(723,35738154893344),(729,481917599077490714),(731,1540279456911376406),(756,136904701452471),(766,13960339651),(776,981890282352779328),(777,1116998270368808993),(778,120411020517526),(782,100616455315603),(789,66526292607008),(797,7932816104309470052406),(799,9150310227519171952656),(804,7600923300078620508177),(811,6789108966739850436744),(813,824246153520504977),(819,292766414526455825),(828,11806425149670160719904),(838,7158160946752088260742),(848,264946674421302480245042307089),(853,623996742093032377856596467912),(859,864793393505976353),(890,58034306063719059505422383),(893,7084207329024163233825),(894,8782736489773184856622380259475473),(896,927847086018904097),(914,936862532618076299),(927,11806461178465904492561),(933,9150301219222755262584),(952,1855545174051389472),(954,1499200),(972,11584848044703789326362),(979,3481969),(987,3514641),(1007,3506368),(1010,3383599),(1026,3350841),(1027,3383611),(1054,3481935),(1055,3514703),(1064,3514711),(1066,3383643),(1068,3514715),(1081,932345738918355079),(1088,3416427),(1104,1116972981198831736),(1145,9150620994039631102016),(1160,968387730009702535),(1175,819735405792378934),(1204,1630427866859126826),(1238,136904768463029),(1268,1040445877024710791),(1334,981886983818403975),(1343,100615985537178),(1352,62128313196576),(1367,11142315338119512449038),(1393,3514721),(1394,3394597262067920928800),(1403,138548264124550),(1404,6862904954082770862138),(1407,1040449725382910154),(1408,104580127104908851625443387),(1410,3481903),(1418,3547439),(1425,932333094467510411),(1455,187),(1457,15503745190),(1488,11142315338119445266446),(1499,932333094467453063),(1575,968375087236645023),(1580,114363102478471),(1619,136905372786883),(1630,66526359715872),(1636,118761685827767),(1648,828762947488833683),(1658,9187564032778806075537),(1667,508942496047685664),(1705,105563720646689),(1707,9298244509318241714379),(1733,100616052662414),(1745,15772074038),(1755,1490998),(1774,824246703410520199),(1796,8523413693231168536710),(1797,824250002012627091),(1800,10671497351),(1805,131955220938833),(1812,1523770),(1816,7932924197847889428614),(1819,968383331963191431),(1822,138553096110173),(1828,87421241925678),(1858,6752183951195412414550),(1874,1080977172481056822),(1881,138552290705489),(1895,824246703410618515),(1904,100616052662426),(1905,69822624248208381634142346),(1907,1085481323139948679),(1918,8671005660219421368459),(1919,107214665932886),(1954,1121521114201645228),(1962,8633913996085943459883),(1973,9150512881256066572303),(1983,1080969473349263407),(1998,8523413693231168536719),(2000,87421711687819),(2003,1121530463808970936),(2019,1753174),(2052,1121528812259319953),(2061,7158165463545855164550),(2072,1121528813870317752),(2104,9187437916593795080342),(2124,9150639005135377129515),(2146,932345738918355089),(2161,1135026965347295259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x102c2ae80950aed 0xc4bb803511d2 0xf1440c800912ea 0x50c7e34035801a) (w 0x14e429a84830b6e 0x21444c68591197a 0xd401ec12707f6 0x2400f8039130e)) (q (w 0xbdc155825e806b 0x101c20480f505ea 0x231c2bb892f062a 0xd404180ad0166) (w 0xf141f08819162a 0x25d40018977003e 0x3400489851302 0x171c0328536806b))) (q (q (w 0x3f1c2e689110942 0x263401e862b0836 0x9429c854f0172 0x3b9c6d18f55130e) (w 0x241f580351102 0x9600f8017001a 0x4264470831505e9 0xe60698024806b)) (q (w 0x26a201ec15109c9 0x86448040478ebe 0x18ac47083150422 0x322025c5390aae) (w 0x5445db84ef0432 0x12c012801f0072 0x1dd47e38bb7001a 0x940a88047007a)))) (q (q (q (w 0xf600b801f0072 0x3164023c0590d55 0x69c7e3862b0a72 0x2e400b8ee7134e) (w 0x9401e801f0072 0x31647738046809b 0xf45db8fc70096 0x1dd40268151001a)) (q (w 0x5c00f80b90366 0x3a00bc039004a 0x5c6db80030002 0x196c48040018012) (w 0x27c10a86131142 0x10a40fe400f91e6 0x4439800f0166 0x5c10180111b6e))) (q (q (w 0x762000c0090006 0x341c2898b15080e 0x25a2007c31707c2 0x127c57f810709a2) (w 0x49c0b64017855a 0x7e05987250a6a 0x196c012c3b5019d 0x3f1c00f868d0806)) (q (w 0x14e42fe89e9002e 0x214458a88811c7a 0xfac4d480510836 0x270c52283fb07c2) (w 0x3400182ed00b2 0x19c01980010082 0x29fa00bc13900aa 0x36dc00186b715f2))))) (q (q (q (q (w 0x431408b401f8012 0x155c1ad40398406 0x2c8c37d81bb0d1a 0x21cc28c80391d9e) (w 0x19c00b8db70406 0x600480030002 0x117414084e700ad 0x195c08d9071008a)) (q (w 0xa477e83a90276 0x13b40e180110406 0x392008c3d71aa6 0x264449a89bb09f6) (w 0x5e00680090006 0x16487180e51489 0x15400b80b71c52 0x3400483e1162a))) (q (q (w 0x39200bc4770082 0xc1ba403da1c6 0x171200bc017008b 0x1d540b880ed0746) (w 0x11e06280eb04fe 0x34004895f0079 0x1640208055148a 0x355c299403d9c52)) (q (w 0xf601e84768097 0x1bc67a80130751 0x154060817907fe 0xf5c05f80290022) (w 0x466a990090aae 0xe2c03c89ad03b9 0x3e9c18c80f906aa 0x1a6c16f85e92062)))) (q (q (q (w 0xf5c2ab90090022 0xcc00181c31aa6 0x400b800d017e 0x29fa008c03d0406) (w 0x87c6c5401381ba 0x341c00982ce802f 0x26c0148af70022 0x164001800d0002)) (q (w 0x4e02c8a4b0066 0xcc00983d70805 0x1c92009c0010022 0x3bfc31d80470a9e) (w 0xa42d5815503ae 0x10a453f8902807b 0x28c450d8af7006e 0xf44e189a912be))) (q (q (w 0x16400880550012 0xc00980330052 0x3400d80410002 0x401980290022) (w 0x6e00e804a801b 0x6a015cca70055 0x104014802b0166 0x1a6c019801100b2)) (q (w 0x6e0008013001a 0xf54161801d05bd 0x3400d84030c3a 0x44009805507fe) (w 0x602080010066 0x3b3c59190c50df5 0x36dc10188730072 0x2400180110002)))))) (q (q (q (q (q (w 0x4024809a8003 0x238a006c47700b2 0x28f401081411c92 0x4079401193f6) (w 0x6e0a08e488027 0x7600084c91329 0x2652010c56d03d9 0x171416485651602)) (q (w 0x20742e6885515c6 0xb3c33c8ae51032 0xc5c00080031c7a 0x16744ad814e8053) (w 0xf0a015c53f062e 0x53c27c868b100a 0x1dc429f8a910526 0x51c2898d0706e6))) (q (q (w 0xde18b83c5111e 0x106a01cc07d02ad 0x16430a80130b9a 0xf6006803302aa) (w 0x38f40e680391c61 0xf402c8013087e 0x3401981b102aa 0x1f40588e848027)) (q (w 0x55400981e90206 0x4e00685ab0066 0x4f41d982b90101 0x2c01d815100fa) (w 0x3407b8005000e 0xb947ce40058066 0x50404381030316 0x4c0068001000a)))) (q (q (q (w 0x400840058066 0x34009803300b2 0x1f4058823a800f 0x9a005c1030316) (w 0x2c40a680c31e8a 0x2c0a88e090352 0x21c0f48b630082 0x4c0198005000e)) (q (w 0x27ea002c00d0002 0x13ac47183e10dfa 0x402c81550052 0xc5c006803300aa) (w 0x222003c005021e 0xb9a008c0010006 0x174c3448e111c36 0x3daa009c9f913e2))) (q (q (w 0x8420d85d31c22 0x14fc18b81510916 0x3dc00880130056 0x1c7e38001000a) (w 0xa72008c00d0066 0x2dc01b40138002 0x9e00483e1162a 0x4439e810f0026)) (q (w 0x4600280071f8e 0x24752859d1319 0xa6002810f0002 0x2654004801d001d) (w 0x10400089ed127e 0x87c464400f8cde 0x15b4041808d03fe 0x3f1c4d3825310d6))))) (q (q (q (q (w 0x3c29f800d062e 0x44003810f0052 0x60c3cc401d800a 0x20c0ff82010c7e) (w 0x1f944038aaf0a1a 0x256c84c8a4300d6 0x10429f83170c56 0x3c0068fc70cde)) (q (w 0x140088007021e 0x340148141003a 0x4c39e8026801f 0x1c7e3810f001e) (w 0x15d2002c0a5000a 0x22fc205818d0aaa 0x544104400791a6 0x460d58e30801f))) (q (q (w 0x2654464810b1341 0x377407b40138002 0x146db80670406 0x1bd4223401d8012) (w 0x362c0cf80830156 0x1ec70d8ecf14fe 0xc38081170c26 0x36dc11082030002)) (q (w 0x19c00e8009000a 0x196c7d0868c803b 0xb40b28ba0804f 0x1a34705825b0082) (w 0x3b846c5808300ba 0x80c6ee801f0036 0x240028db700ce 0x43c06880128037)))) (q (q (q (w 0x4043d38b05107a 0x9e40188f7f07fa 0x362c37d800b0106 0x3b3c53f819f0282) (w 0x36dc1018003022e 0x740338009000a 0x12009c0a50036 0x17480d401b808a)) (q (w 0xf5c7708d8b19c2 0x130200ec2031bba 0x45c53f819f07ae 0x36dc1018003003a) (w 0x4c00d801d8012 0x32002c3e9000a 0x7ca006c00306ea 0x27c3a540138212))) (q (q (w 0x6e10c8a7f0246 0xbdc65e83bf0031 0x1504282873f0a1a 0x2654464808d062a) (w 0x1f7c3db80011336 0x2c541e288190006 0x199c478401987c2 0x3dac01a401f919e)) (q (w 0xa600080031382 0x8200cc019134d 0x120c04683150a82 0x3f1c0a08cc9000e) (w 0x17341e288190ba6 0x422f8019003e 0x3b3c06c8022800f 0x246db800f0006))))))) (q (q (q (q (q (w 0x32a007c203001a 0x3c00680050006 0x7fc10c8610801f 0x5446580710c92) (w 0xc4d789c1013e 0xcc1fe883d00aa 0x313a00cc001001a 0x49400d8219004a)) (q (w 0x340aa801900b2 0x1c01440198066 0x34a003c3e1162a 0x29b471b401b802a) (w 0x17242b28255013e 0x6c22f85cd0b8a 0x5541fd88590002 0x3401980550032))) (q (q (w 0x6c02c84aa8033 0xcc1e2886300aa 0x647e38001001a 0x3400a80268033) (w 0x7e18a86a08037 0x340f481410015 0x3b8a005c0330032 0x29fc10c819f004a)) (q (w 0x16400d800b0136 0xcc00c800d00aa 0x1c05080168043 0xed420181f10082) (w 0x8400182cf0b4e 0x34019801900b2 0x1e087800b00aa 0x29144718eb3003d)))) (q (q (q (w 0x85c464400b9436 0xd34020802d0b66 0x1a34038802f0766 0x1f7c0c1819f107e) (w 0x1c040a08a7f1b16 0x4001801b03ce 0x36dc00680550406 0x5e003800f0012)) (q (w 0x104167855d0059 0x1adc770818300b2 0x80c001800f002e 0x240038db7001a) (w 0x1e0f58a3c8007 0x4403e803b03c1 0x3402080090c76 0x7a404840098066))) (q (q (w 0x40aa81cd0012 0xfa004c00d0066 0x10407480070026 0x7400089fb00b2) (w 0xcc00280590006 0xf2a003c009001a 0x10c0f480870256 0x140008009000e)) (q (w 0xe00680330006 0x10400580150a35 0x40f38055021e 0x1644fd8033001a) (w 0xe00080031c52 0x41fd8859051d 0x1540018e3d0082 0x2d7c1f480591352))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h62 h76 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z4118,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u125 Z1492 125),Z2311⟩,⟨⟨(R Z298 u66 66),Z3803,(R Z298 u66 66),(R Z298 u66 66)⟩,Z969,(R u98 (R Z1745 u66 66) 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z424 1),Z3959,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z1917 34),Z2901⟩,⟨⟨(R u76 Z617 76),Z4042,(R u76 Z617 76),(R u76 Z617 76)⟩,(R u82 Z1323 82),Z2112,(R Z3229 u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z809 76),Z4143,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1539,(R Z2376 u112 112)⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,Z1021,Z1790,Z2681⟩,⟨⟨(R u76 Z498 76),Z3976,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1200,(R Z1979 u55 55),Z2965⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,Z1369,(R u98 Z2158 98),Z3328⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3688,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u18 Z891 18),(R Z4159 u57 57),(R u18 Z891 18),(R u18 Z891 18)⟩,(R Z1630 u31 31),(R u48 Z2450 48)⟩,⟨⟨Z348,Z3897,Z348,Z348⟩,Z1075,(R u98 Z1829 98),(R u125 Z2731 125)⟩,⟨⟨(R u76 Z544 76),Z3994,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1226,(R u48 Z2020 48),(R Z3092 u59 59)⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,Z1412,Z2211,Z3456⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,Z934,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z391,Z3916,Z391,Z391⟩,(R u82 Z1119 82),Z1875,Z2795⟩,⟨⟨(R u76 Z597 76),(R Z4016 u62 62),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1282,(R Z2062 u112 112),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z726,Z4099,Z726,Z726⟩,Z1438,Z2257,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z781 48),Z4122,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1502,Z2329⟩,⟨⟨Z308,Z3816,Z308,Z308⟩,(R u18 Z981 18),Z1754,Z2652⟩,⟨⟨(R u65 Z441 65),Z3963,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1936 98),(R Z2908 u119 119)⟩,⟨⟨Z624,Z4046,Z624,Z624⟩,(R u82 Z1332 82),(R u34 Z2122 34),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z817,(R Z4147 u57 57),Z817,Z817⟩,Z1545,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,Z1032,Z1795,Z2691⟩,⟨⟨Z524,(R Z3980 u62 62),Z524,Z524⟩,Z1211,Z1988,Z2995⟩,⟨⟨Z652,(R Z4064 u62 62),Z652,Z652⟩,(R Z1388 u95 95),Z2166,Z3337⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3706,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z902 82),Z4163,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1646,(R u48 Z2458 48)⟩,⟨⟨Z353,Z3902,Z353,Z353⟩,(R u18 Z1082 18),(R u98 Z1839 98),(R u125 Z2744 125)⟩,⟨⟨(R u76 Z548 76),Z4004,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1231,(R u48 Z2029 48),Z3111⟩,⟨⟨Z703,Z4082,Z703,Z703⟩,(R u76 Z1423 76),(R (R Z2221 u111 111) u123 123),Z3463⟩⟩,⟨⟨⟨Z244,Z3763,Z244,Z244⟩,Z941,(R u34 Z1720 34),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,Z1129,Z1882,Z2804⟩,⟨⟨(R u76 Z601 76),Z4024,(R u76 Z601 76),(R u76 Z601 76)⟩,Z1287,Z2077,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z748 u31 31),Z4103,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1452,(R u76 Z2269 76),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,Z4127,Z791,Z791⟩,(R Z1525 u62 62),(R u48 Z2342 48)⟩,⟨⟨Z315,Z3829,Z315,Z315⟩,(R u82 Z998 82),Z1768,Z2664⟩,⟨⟨(R u65 Z449 65),Z3967,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,(R u98 Z1943 98),(R u125 Z2944 125)⟩,⟨⟨Z631,Z4050,Z631,Z631⟩,Z1343,(R u34 Z2132 34),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z4151 u62 62),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1551,(R u63 Z2394 63)⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,Z1052,(R u34 Z1801 34),Z2697⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,Z1215,(R Z2006 u111 111),Z3007⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,(R (R Z1392 u95 95) u123 123),Z2185,Z3382⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3722,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z909 82),(R Z4167 u62 62),(R u82 Z909 82),(R u82 Z909 82)⟩,(R (R Z1655 u95 95) u128 128),Z2488⟩,⟨⟨Z377,Z3907,Z377,Z377⟩,(R u18 Z1089 18),Z1852,Z2756⟩,⟨⟨Z555,Z4008,Z555,Z555⟩,Z1247,Z2041,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z716,Z4090,Z716,Z716⟩,Z1427,(R u48 Z2228 48),Z3488⟩⟩,⟨⟨⟨Z281,Z3774,Z281,Z281⟩,Z952,(R u98 Z1731 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,Z1141,Z1893,Z2875⟩,⟨⟨(R u76 Z607 76),Z4032,(R u76 Z607 76),(R u76 Z607 76)⟩,(R u18 Z1297 18),Z2093,(R u125 Z3175 125)⟩,⟨⟨Z752,Z4108,Z752,Z752⟩,(R Z1468 u31 31),Z2283,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u76 Z804 76),Z4131,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1529,Z2364⟩,⟨⟨Z319,Z3842,Z319,Z319⟩,(R u82 Z1008 82),Z1779,Z2673⟩,⟨⟨(R (R Z483 u2 2) u12 12),Z3971,(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,Z1192,Z1958,(R u125 Z2955 125)⟩,⟨⟨Z637,Z4055,Z637,Z637⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2151 98),Z3321⟩⟩,⟨⟨⟨Z139,Z3682,Z139,Z139⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z4155 u57 57),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1620,(R u63 Z2401 63)⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,Z1064,(R u34 Z1814 34),Z2710⟩,⟨⟨(R u76 Z539 76),Z3990,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1222,Z2011,Z3016⟩,⟨⟨Z667,Z4073,Z667,Z667⟩,Z1399,(R Z2196 u59 59),Z3417⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1663 1) 34),Z2537⟩,⟨⟨Z384,Z3912,Z384,Z384⟩,(R u82 Z1109 82),Z1866,Z2781⟩,⟨⟨Z564,(R Z4012 u57 57),Z564,Z564⟩,Z1265,Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z721,Z4095,Z721,Z721⟩,(R u76 Z1432 76),(R u48 Z2240 48),Z3495⟩⟩,⟨⟨⟨Z288,Z3794,Z288,Z288⟩,Z963,(R u98 Z1737 98),Z2624⟩,⟨⟨(R u1 Z417 1),Z3955,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z1906 34),(R Z2883 u55 55)⟩,⟨⟨(R u76 Z613 76),Z4037,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u18 Z1306 18),Z2102,(R u125 Z3211 125)⟩,⟨⟨(R Z772 u111 111),Z4112,(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R Z1473 u31 31) u61 61),(R Z2300 u61 61),Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3586,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z777,Z4119,Z777,Z777⟩,(R Z1494 u95 95),(R u125 Z2319 125)⟩,⟨⟨Z300,Z3806,Z300,Z300⟩,(R u18 Z971 18),Z1746,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u65 Z434 65),(R Z3960 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1178 u119 119),(R u34 Z1918 34),Z2904⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,(R u82 Z1325 82),Z2115,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z811,Z4144,Z811,Z811⟩,Z1540,(R Z2377 u112 112)⟩,⟨⟨Z329,Z3858,Z329,Z329⟩,Z1023,Z1791,Z2682⟩,⟨⟨(R u76 Z501 76),Z3977,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1202,(R Z1982 u55 55),(R (R Z2990 u57 57) u62 62)⟩,⟨⟨Z648,Z4061,Z648,Z648⟩,Z1370,(R u98 Z2160 98),Z3331⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3689,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u18 Z893 18),Z4160,(R u18 Z893 18),(R u18 Z893 18)⟩,(R Z1631 u31 31),(R u48 Z2453 48)⟩,⟨⟨Z349,Z3899,Z349,Z349⟩,Z1076,(R u98 Z1836 98),(R u125 Z2735 125)⟩,⟨⟨(R u76 Z545 76),Z3996,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1227,Z2021,(R Z3093 u59 59)⟩,⟨⟨Z694,(R Z4078 u62 62),Z694,Z694⟩,(R Z1418 u12 12),(R (R Z2217 u111 111) u123 123),Z3458⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3758,(R u65 Z237 65),(R u65 Z237 65)⟩,Z935,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z395,(R Z3917 u62 62),Z395,Z395⟩,(R u82 Z1120 82),Z1877,Z2800⟩,⟨⟨(R u76 Z598 76),Z4019,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1283,(R Z2063 u112 112),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z729,Z4100,Z729,Z729⟩,(R u76 Z1439 76),(R u76 Z2258 76),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,(R Z4123 u62 62),Z785,Z785⟩,Z1503,(R u48 Z2330 48)⟩,⟨⟨Z309,Z3817,Z309,Z309⟩,(R u18 Z983 18),Z1763,Z2654⟩,⟨⟨(R u65 Z443 65),Z3964,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z626,(R Z4047 u57 57),Z626,Z626⟩,(R u82 Z1334 82),(R u34 Z2125 34),(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z820 76),(R Z4148 u57 57),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1546,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,Z1037,Z1796,Z2692⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,Z1212,Z1991,Z3001⟩,⟨⟨Z653,Z4065,Z653,Z653⟩,(R (R Z1389 u95 95) u123 123),Z2170,Z3339⟩⟩,⟨⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u82 Z903 82),(R Z4164 u62 62),(R u82 Z903 82),(R u82 Z903 82)⟩,Z1649,(R u48 Z2459 48)⟩,⟨⟨Z362,Z3903,Z362,Z362⟩,(R u18 Z1083 18),(R u98 Z1840 98),(R u125 Z2746 125)⟩,⟨⟨Z550,Z4005,Z550,Z550⟩,Z1234,(R u48 Z2031 48),Z3112⟩,⟨⟨Z705,Z4083,Z705,Z705⟩,Z1424,(R (R Z2222 u111 111) u123 123),Z3464⟩⟩,⟨⟨⟨Z275,Z3764,Z275,Z275⟩,Z948,(R u34 Z1723 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z401,Z3945,Z401,Z401⟩,Z1130,Z1887,Z2859⟩,⟨⟨(R u76 Z604 76),Z4027,(R u76 Z604 76),(R u76 Z604 76)⟩,Z1288,(R Z2088 u57 57),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z749 u31 31),Z4104,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1453,(R Z2270 u112 112),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 Z792 48),Z4128,(R u48 Z792 48),(R u48 Z792 48)⟩,(R Z1526 u62 62),(R u48 Z2344 48)⟩,⟨⟨Z316,Z3830,Z316,Z316⟩,(R u82 Z999 82),Z1769,Z2665⟩,⟨⟨(R u65 Z450 65),Z3968,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,(R u98 Z1948 98),(R u125 Z2945 125)⟩,⟨⟨Z632,Z4052,Z632,Z632⟩,Z1344,(R u34 Z2134 34),Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z4152 u62 62),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1606,(R u63 Z2396 63)⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,Z1053,(R u34 Z1810 34),Z2699⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,Z1216,(R (R Z2008 u111 111) u119 119),Z3010⟩,⟨⟨Z658,Z4069,Z658,Z658⟩,(R (R Z1393 u95 95) u123 123),(R Z2191 u59 59),Z3384⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3725,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),(R Z2512 u57 57)⟩,⟨⟨Z378,Z3908,Z378,Z378⟩,(R u18 Z1094 18),Z1854,Z2757⟩,⟨⟨Z556,Z4009,Z556,Z556⟩,(R Z1259 u57 57),Z2043,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z718,Z4091,Z718,Z718⟩,(R u76 Z1428 76),(R u48 Z2229 48),Z3489⟩⟩,⟨⟨⟨Z282,Z3784,Z282,Z282⟩,Z960,(R u98 Z1732 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R (R Z1151 u31 31) u55 55),Z1894,Z2878⟩,⟨⟨(R u76 Z610 76),(R Z4033 u62 62),(R u76 Z610 76),(R u76 Z610 76)⟩,(R u18 Z1299 18),Z2094,(R u125 Z3208 125)⟩,⟨⟨Z755,Z4109,Z755,Z755⟩,(R (R Z1469 u31 31) u61 61),Z2285,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z805,(R Z4132 u62 62),Z805,Z805⟩,Z1530,Z2365⟩,⟨⟨Z320,Z3847,Z320,Z320⟩,(R u82 Z1009 82),Z1780,Z2678⟩,⟨⟨(R u76 Z486 76),Z3973,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1196,Z1959,(R u125 Z2956 125)⟩,⟨⟨Z638,Z4057,Z638,Z638⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2152 98),Z3323⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3683,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u82 (R u65 Z864 65) 82),Z4156,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1623,(R u63 Z2402 63)⟩,⟨⟨Z345,Z3885,Z345,Z345⟩,Z1065,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u76 Z541 76),Z3991,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1223,(R u48 Z2013 48),Z3017⟩,⟨⟨Z668,Z4074,Z668,Z668⟩,Z1401,Z2198,Z3424⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3741,(R u65 Z227 65),(R u65 Z227 65)⟩,Z917,(R u34 (R u1 Z1666 1) 34),Z2538⟩,⟨⟨Z385,Z3913,Z385,Z385⟩,(R u82 Z1113 82),Z1867,Z2782⟩,⟨⟨(R u76 Z593 76),Z4013,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1273,Z2056,(R Z3123 u128 128)⟩,⟨⟨Z722,Z4096,Z722,Z722⟩,Z1433,(R Z2247 u12 12),Z3496⟩⟩,⟨⟨⟨Z293,Z3799,Z293,Z293⟩,Z964,(R u98 Z1739 98),Z2630⟩,⟨⟨(R u1 Z420 1),Z3956,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,(R u34 Z1910 34),(R Z2884 u55 55)⟩,⟨⟨(R u76 Z614 76),Z4038,(R u76 Z614 76),(R u76 Z614 76)⟩,(R u82 Z1316 82),Z2103,(R u125 Z3212 125)⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R Z4113 u62 62),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R u125 Z1480 125),(R Z2302 u61 61),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3587,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z779,Z4120,Z779,Z779⟩,Z1500,Z2320⟩,⟨⟨Z302,Z3810,Z302,Z302⟩,(R u18 Z972 18),Z1751,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u65 Z437 65),Z3961,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z621,Z4044,Z621,Z621⟩,(R u82 Z1329 82),Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u76 Z814 76),Z4145,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1541,(R Z2378 u112 112)⟩,⟨⟨Z330,Z3860,Z330,Z330⟩,Z1025,Z1792,Z2683⟩,⟨⟨(R Z510 u66 66),(R Z3978 u57 57),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1208,(R Z1983 u55 55),Z2992⟩,⟨⟨Z650,(R Z4062 u57 57),Z650,Z650⟩,Z1375,(R u98 Z2161 98),Z3333⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3697,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z4161 u62 62),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1643,(R u48 Z2456 48)⟩,⟨⟨Z350,Z3900,Z350,Z350⟩,(R u18 Z1077 18),(R u98 Z1837 98),Z2736⟩,⟨⟨(R u76 Z546 76),Z3998,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1228,(R u48 Z2025 48),(R Z3094 u59 59)⟩,⟨⟨Z695,Z4080,Z695,Z695⟩,(R Z1420 u12 12),(R (R Z2219 u111 111) u123 123),Z3460⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,Z936,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z398,Z3940,Z398,Z398⟩,(R u82 Z1121 82),Z1880,Z2801⟩,⟨⟨(R u76 Z599 76),Z4021,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1285,Z2064,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z735,(R Z4101 u62 62),Z735,Z735⟩,(R u76 Z1440 76),(R u76 Z2259 76),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 Z786 48),Z4125,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1508,(R u48 Z2331 48)⟩,⟨⟨Z310,Z3823,Z310,Z310⟩,(R u18 Z985 18),Z1765,Z2655⟩,⟨⟨(R u65 Z446 65),Z3965,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1184,(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,Z1337,(R u34 Z2128 34),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z830,Z4149,Z830,Z830⟩,Z1547,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,Z1038,Z1799,Z2693⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,Z1213,Z1997,Z3003⟩,⟨⟨Z654,Z4066,Z654,Z654⟩,(R (R Z1390 u95 95) u123 123),Z2174,Z3341⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3718,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z906 82),(R Z4165 u57 57),(R u82 Z906 82),(R u82 Z906 82)⟩,(R Z1653 u95 95),(R u48 Z2460 48)⟩,⟨⟨Z363,Z3905,Z363,Z363⟩,(R u18 Z1087 18),(R u98 Z1841 98),(R Z2749 u119 119)⟩,⟨⟨Z551,Z4006,Z551,Z551⟩,Z1235,Z2034,Z3113⟩,⟨⟨Z707,Z4084,Z707,Z707⟩,Z1425,Z2223,Z3465⟩⟩,⟨⟨⟨Z276,Z3765,Z276,Z276⟩,Z950,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,Z1132,Z1888,Z2871⟩,⟨⟨(R u76 Z605 76),Z4030,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u18 Z1290 18),(R Z2089 u57 57),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R Z750 u31 31),Z4106,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1455,Z2276,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u48 Z793 48),Z4129,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1527,(R Z2354 u62 62)⟩,⟨⟨Z317,Z3831,Z317,Z317⟩,(R u82 Z1000 82),Z1777,Z2670⟩,⟨⟨(R u65 Z452 65),Z3969,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1190,(R u98 Z1949 98),Z2946⟩,⟨⟨Z633,Z4053,Z633,Z633⟩,Z1349,(R u98 Z2145 98),Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4153,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1617,(R u63 Z2398 63)⟩,⟨⟨Z342,Z3882,Z342,Z342⟩,Z1057,(R u34 Z1811 34),Z2700⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,Z1217,(R (R Z2009 u111 111) u119 119),Z3012⟩,⟨⟨Z659,Z4071,Z659,Z659⟩,Z1394,(R Z2193 u59 59),Z3385⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z912 82),(R (R Z1657 u95 95) u128 128),(R Z2513 u57 57)⟩,⟨⟨Z380,Z3910,Z380,Z380⟩,(R u82 Z1103 82),Z1855,(R Z2778 u62 62)⟩,⟨⟨Z557,Z4010,Z557,Z557⟩,Z1262,Z2044,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z719,Z4092,Z719,Z719⟩,Z1429,Z2231,Z3491⟩⟩,⟨⟨⟨Z283,Z3787,Z283,Z283⟩,Z961,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z406,Z3951,Z406,Z406⟩,(R (R Z1153 u31 31) u55 55),Z1903,(R Z2880 u55 55)⟩,⟨⟨(R u76 Z611 76),Z4034,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u18 Z1302 18),Z2096,(R u125 Z3209 125)⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,(R (R Z1470 u31 31) u61 61),(R Z2297 u61 61),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z806,Z4141,Z806,Z806⟩,Z1532,Z2374⟩,⟨⟨Z322,Z3848,Z322,Z322⟩,(R u82 Z1011 82),Z1781,Z2679⟩,⟨⟨Z491,Z3974,Z491,Z491⟩,Z1197,Z1962,(R u125 Z2957 125)⟩,⟨⟨Z645,Z4058,Z645,Z645⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2154 98),Z3325⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3684,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z4157 u62 62),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1628 u31 31),(R u48 Z2446 48)⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,Z1071,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u76 Z542 76),Z3992,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1224,(R u48 Z2016 48),Z3071⟩,⟨⟨Z669,Z4075,Z669,Z669⟩,Z1403,Z2200,Z3427⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3745,(R u65 Z231 65),(R u65 Z231 65)⟩,Z922,(R u34 (R u1 Z1668 1) 34),Z2539⟩,⟨⟨Z386,Z3914,Z386,Z386⟩,(R u82 Z1114 82),Z1872,Z2793⟩,⟨⟨(R u76 Z594 76),Z4014,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1274,(R Z2059 u112 112),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z723,(R Z4097 u57 57),Z723,Z723⟩,(R u76 Z1436 76),Z2252,Z3498⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3800,(R Z295 u66 66),(R Z295 u66 66)⟩,Z966,(R u98 Z1740 98),Z2636⟩,⟨⟨(R u1 Z421 1),Z3957,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1161,(R u34 Z1911 34),Z2897⟩,⟨⟨(R u76 Z615 76),Z4039,(R u76 Z615 76),(R u76 Z615 76)⟩,(R u82 Z1319 82),Z2106,Z3220⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4114,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u125 Z1483 125),Z2309,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,(R Z4121 u57 57),Z780,Z780⟩,Z1501,(R Z2324 u111 111)⟩,⟨⟨Z307,Z3813,Z307,Z307⟩,(R u18 Z974 18),Z1752,Z2647⟩,⟨⟨(R u65 Z440 65),Z3962,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,(R u82 Z1331 82),(R u34 Z2119 34),(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z815 76),Z4146,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1542,(R Z2379 u112 112)⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,Z1027,Z1794,Z2690⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,Z1210,(R Z1984 u55 55),Z2994⟩,⟨⟨Z651,Z4063,Z651,Z651⟩,Z1381,(R u98 Z2163 98),Z3335⟩⟩,⟨⟨⟨Z186,Z3703,Z186,Z186⟩,⟨(R u82 Z901 82),(R Z4162 u57 57),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1644,(R u48 Z2457 48)⟩,⟨⟨Z351,Z3901,Z351,Z351⟩,(R u18 Z1081 18),(R u98 Z1838 98),(R u125 Z2743 125)⟩,⟨⟨(R u76 Z547 76),Z4003,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1230,(R u48 Z2028 48),(R Z3096 u59 59)⟩,⟨⟨Z702,Z4081,Z702,Z702⟩,Z1421,(R Z2220 u123 123),Z3462⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,Z938,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z399,Z3942,Z399,Z399⟩,Z1126,Z1881,Z2802⟩,⟨⟨(R u76 Z600 76),Z4022,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1286,Z2065,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z747 u31 31),(R Z4102 u62 62),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1447,(R u76 Z2265 76),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u48 Z787 48),Z4126,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1514,(R u48 Z2333 48)⟩,⟨⟨Z314,Z3826,Z314,Z314⟩,(R u82 Z997 82),Z1766,Z2656⟩,⟨⟨(R u65 Z447 65),Z3966,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1186,(R u98 Z1942 98),(R u125 Z2943 125)⟩,⟨⟨Z630,(R Z4049 u62 62),Z630,Z630⟩,Z1341,(R u34 Z2131 34),(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4150,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1548,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,Z1048,(R u34 Z1800 34),Z2696⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,Z1214,(R (R Z2005 u111 111) u119 119),Z3004⟩,⟨⟨Z656,Z4067,Z656,Z656⟩,(R Z1391 u123 123),Z2179,Z3357⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3719,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z907 82),(R (R Z4166 u57 57) u62 62),(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1654 u95 95) u128 128),(R u48 Z2461 48)⟩,⟨⟨Z373,Z3906,Z373,Z373⟩,(R u18 Z1088 18),Z1850,Z2753⟩,⟨⟨Z554,Z4007,Z554,Z554⟩,Z1236,Z2040,Z3117⟩,⟨⟨Z714,Z4089,Z714,Z714⟩,(R u76 Z1426 76),(R u48 Z2224 48),Z3467⟩⟩,⟨⟨⟨Z277,Z3773,Z277,Z277⟩,Z951,(R u98 Z1730 98),Z2594⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,Z1135,Z1892,Z2872⟩,⟨⟨(R u76 Z606 76),(R Z4031 u57 57),(R u76 Z606 76),(R u76 Z606 76)⟩,(R u18 Z1293 18),Z2091,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z751,Z4107,Z751,Z751⟩,Z1464,Z2281,Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3613,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u48 Z797 48),(R Z4130 u57 57),(R u48 Z797 48),(R u48 Z797 48)⟩,Z1528,Z2362⟩,⟨⟨Z318,Z3832,Z318,Z318⟩,(R u82 Z1007 82),Z1778,Z2671⟩,⟨⟨Z455,Z3970,Z455,Z455⟩,Z1191,Z1955,Z2948⟩,⟨⟨Z634,Z4054,Z634,Z634⟩,Z1355,(R u98 Z2148 98),Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4154,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1618,(R u63 Z2399 63)⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,Z1063,(R u34 Z1813 34),Z2706⟩,⟨⟨(R Z536 u12 12),Z3988,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1218,(R (R Z2010 u111 111) u119 119),Z3015⟩,⟨⟨Z660,Z4072,Z660,Z660⟩,Z1395,(R Z2195 u59 59),Z3397⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3735,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z914 82),Z1659,Z2525⟩,⟨⟨Z382,Z3911,Z382,Z382⟩,(R u82 Z1107 82),Z1860,(R Z2779 u62 62)⟩,⟨⟨Z558,(R Z4011 u57 57),Z558,Z558⟩,Z1264,Z2047,(R Z3121 u123 123)⟩,⟨⟨Z720,Z4094,Z720,Z720⟩,(R u76 Z1430 76),(R u48 Z2235 48),Z3493⟩⟩,⟨⟨⟨Z287,Z3789,Z287,Z287⟩,Z962,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u1 Z415 1),Z3954,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1154 u31 31) u55 55),Z1905,(R Z2881 u55 55)⟩,⟨⟨(R u76 Z612 76),Z4035,(R u76 Z612 76),(R u76 Z612 76)⟩,(R u18 Z1303 18),Z2100,(R u125 Z3210 125)⟩,⟨⟨(R Z771 u95 95),(R Z4111 u57 57),(R Z771 u95 95),(R Z771 u95 95)⟩,(R (R Z1471 u31 31) u61 61),(R Z2299 u61 61),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u76 Z808 76),Z4142,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1538,Z2375⟩,⟨⟨Z323,Z3849,Z323,Z323⟩,(R u82 Z1012 82),Z1789,Z2680⟩,⟨⟨(R u76 Z497 76),Z3975,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1199,Z1965,(R Z2962 u123 123)⟩,⟨⟨Z646,Z4059,Z646,Z646⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2157 98),Z3327⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3686,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u18 Z885 18),Z4158,(R u18 Z885 18),(R u18 Z885 18)⟩,(R Z1629 u31 31),(R u48 Z2449 48)⟩,⟨⟨Z347,Z3896,Z347,Z347⟩,Z1074,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u76 Z543 76),Z3993,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1225,(R u48 Z2019 48),Z3091⟩,⟨⟨Z670,(R Z4076 u57 57),Z670,Z670⟩,Z1407,Z2205,Z3451⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3747,(R u65 Z232 65),(R u65 Z232 65)⟩,Z924,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z388,(R Z3915 u57 57),Z388,Z388⟩,(R u82 Z1115 82),Z1874,Z2794⟩,⟨⟨(R u76 Z595 76),(R Z4015 u62 62),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1277,(R Z2061 u112 112),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z724,(R Z4098 u57 57),Z724,Z724⟩,(R u76 Z1437 76),(R u76 Z2253 76),Z3500⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3801,(R Z296 u66 66),(R Z296 u66 66)⟩,Z967,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u1 Z423 1),(R Z3958 u57 57),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1176 u95 95),(R u34 Z1916 34),Z2898⟩,⟨⟨(R u76 Z616 76),Z4040,(R u76 Z616 76),(R u76 Z616 76)⟩,(R u82 Z1322 82),Z2111,Z3222⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4117,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,(R u125 Z1491 125),(R u125 Z2310 125),Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
