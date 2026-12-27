import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1773900 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 13577380161132188794928) (lf 141838208024582) (lf 141838208024582)) (node (lf 56628540153895) (lf 3211591) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441222253529727008) (lf 117661569302606) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 8120901705)) (node (node (lf 113810124955787) (lf 13872528070710125068344) (lf 113810124955787) (lf 113810124955787)) (node (lf 1360113478899417126) (lf 3441009) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 129207314768011) (lf 1966192) (lf 129207314768011) (lf 129207314768011)) (lf 68725718556701)) (node (node (lf 118208171532423) (lf 8658067569) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094107701) (lf 3359103) (lf 4094107701) (lf 4094107701)) (lf 62127843418129) (lf 6375989279)) (node (node (lf 720663361889681550) (lf 3522863) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1414163272302936090) (lf 117658348077086) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 119311441748167) (lf 1612345298024710182))) (node (node (node (lf 11208417415) (lf 16174940336) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 3490145) (lf 127005875364007) (lf 127005875364007)) (node (lf 178126521466952) (lf 123159664394326) (lf 178126521466952) (lf 178126521466952)) (lf 121510733439179)) (node (node (lf 1204243) (lf 16711876792) (lf 1204243) (lf 1204243)) (node (lf 3288719377) (lf 3424627) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 136355146301546) (lf 1695823) (lf 1695823)) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 8657969249) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396146674501828630) (lf 3473791) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 123709085573265) (lf 123709890961617)) (node (node (lf 270365) (lf 3359035) (lf 270365) (lf 270365)) (node (lf 8389107771) (lf 123156980039726) (lf 8389107771) (lf 8389107771)) (lf 118761685926086) (lf 66528037642343))) (node (node (node (lf 13624270987) (lf 1666395641519816754) (lf 13624270987) (lf 13624270987)) (node (lf 7046897705) (lf 3424615) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151111) (lf 136353804124246) (lf 118211393151111) (lf 118211393151111)) (lf 120960977617050)) (node (node (lf 1278101) (lf 14020102025498824769596) (lf 1278101) (lf 1278101)) (node (lf 7583703081) (lf 3473785) (lf 7583703081) (lf 7583703081)) (lf 113813078204559) (lf 6510338135)) (node (node (lf 121506572230797) (lf 3350935) (lf 121506572230797) (lf 121506572230797)) (node (lf 466999) (lf 100065222246416) (lf 466999) (lf 466999)) (lf 12470404365078758055954) (lf 123709823844512)) (node (node (lf 6509830161) (lf 3408193) (lf 6509830161) (lf 6509830161)) (node (lf 12685099164) (lf 123157516910646) (lf 12685099164) (lf 12685099164)) (lf 1777753) (lf 1925290))) (node (node (node (lf 1171471) (lf 16309174450) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 3457387) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 133055940280416) (lf 1663051) (lf 1663051)) (lf 68725987057755)) (node (node (lf 5838921751) (lf 16980345020) (lf 5838921751) (lf 5838921751)) (node (lf 1466419) (lf 3391869) (lf 1466419) (lf 1466419)) (lf 114363102445710) (lf 6376087631)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (node (lf 991289) (lf 86871887822876) (lf 991289) (lf 991289)) (lf 133605361344659) (lf 194620672491619)) (node (node (lf 123705863954589) (lf 3547567) (lf 123705863954589) (lf 123705863954589)) (node (lf 1499311) (lf 113262180548666) (lf 1499311) (lf 1499311)) (lf 8120901719) (lf 68727060930605)))) (node (node (node (node (lf 1138823) (lf 13577380161131920359472) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 3457359) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441222253529661472) (lf 123159127523406) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 136904298930391)) (node (node (lf 113810124955783) (lf 13872528070709319761976) (lf 113810124955783) (lf 113810124955783)) (node (lf 1360113478899417102) (lf 3457393) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 128656686538890) (lf 1982578) (lf 128656686538890) (lf 128656686538890)) (lf 68725718491165)) (node (node (lf 118209782145159) (lf 1056893) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 3383707) (lf 1499191) (lf 1499191)) (lf 62128917192777) (lf 106390194929471084095537184)) (node (node (lf 1318945) (lf 3359031) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 123155906297886) (lf 1548349) (lf 1548349)) (lf 119311441748119) (lf 1892550))) (node (node (node (lf 13356032135) (lf 16174940336) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 3514795) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 1753174) (lf 1630279) (lf 1630279)) (lf 121510733373595)) (node (node (lf 5570453523) (lf 68726792364093) (lf 5570453523) (lf 5570453523)) (node (lf 7583703087) (lf 3375481) (lf 7583703087) (lf 7583703087)) (lf 12322848423588720623686) (lf 139103322218653)) (node (node (lf 120407194820755) (lf 1056881) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396146674501730326) (lf 3506559) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132505178595473) (lf 123709890896033)) (node (node (lf 2214830097) (lf 3522875) (lf 2214830097) (lf 2214830097)) (node (lf 8389107765) (lf 1425454) (lf 8389107765) (lf 8389107765)) (lf 118761685926038) (lf 1630362445917470794))) (node (node (node (lf 13624369291) (lf 1666395090623021106) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 3457383) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 138552827412566) (lf 127008023044231) (lf 127008023044231)) (lf 120960977551514)) (node (node (lf 1237015) (lf 14020102025498287898684) (lf 1237015) (lf 1237015)) (node (lf 7583703057) (lf 3539321) (lf 7583703057) (lf 7583703057)) (lf 114363102478534) (lf 6510338127)) (node (node (lf 121506840682645) (lf 3449251) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639543) (lf 117657408552976) (lf 8120639543) (lf 8120639543)) (lf 133605361377491) (lf 123709823778976)) (node (node (lf 794657) (lf 3440961) (lf 794657) (lf 794657)) (node (lf 1532087) (lf 1490998) (lf 1532087) (lf 1532087)) (lf 66526426882133) (lf 15772237994))) (node (node (node (lf 43433863667727) (lf 68727597867123) (lf 43433863667727) (lf 43433863667727)) (node (lf 102266259726474) (lf 3285391) (lf 102266259726474) (lf 102266259726474)) (node (lf 129207314800843) (lf 136354475212896) (lf 129207314800843) (lf 129207314800843)) (lf 68725718605853)) (node (node (lf 47832447049751) (lf 1056863) (lf 47832447049751) (lf 47832447049751)) (node (lf 63225878470707) (lf 3416479) (lf 63225878470707) (lf 63225878470707)) (lf 113813011087502) (lf 6376087583)) (node (node (lf 10805829783) (lf 3326245) (lf 10805829783) (lf 10805829783)) (node (lf 1515702) (lf 113260167282716) (lf 1515702) (lf 1515702)) (lf 119861130453138) (lf 1612345848116297798)) (node (node (lf 123705863954577) (lf 3195205) (lf 123705863954577) (lf 123705863954577)) (node (lf 1499295) (lf 117660227125306) (lf 1499295) (lf 1499295)) (lf 66526963769429) (lf 62129454063665)))) (node (node (node (node (lf 9799024774) (lf 1974480) (lf 9799024774) (lf 9799024774)) (node (lf 56628540203047) (lf 3277139) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441222253261226016) (lf 1687630) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 16644776150)) (node (node (lf 113811198828687) (lf 2040024) (lf 113811198828687) (lf 113811198828687)) (node (lf 1360113478899384334) (lf 3482023) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 128657491845258) (lf 2031736) (lf 128657491845258) (lf 128657491845258)) (lf 139103322218715)) (node (node (lf 1269787) (lf 8658034801) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 3408255) (lf 31339772796967) (lf 31339772796967)) (lf 62127843385361) (lf 106390194929471084095471648)) (node (node (lf 270367) (lf 3424567) (lf 270367) (lf 270367)) (node (lf 4094124085) (lf 1294366) (lf 4094124085) (lf 4094124085)) (lf 119311441649815) (lf 1892518))) (node (node (node (lf 1122438) (lf 1990771) (lf 1122438) (lf 1122438)) (node (lf 100067236438150) (lf 3342691) (lf 100067236438150) (lf 100067236438150)) (node (lf 12027664488512367419398) (lf 128657222615126) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 120410684874907)) (node (node (lf 14161207443) (lf 14020102025498824900700) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688721) (lf 3424633) (lf 62125695688721) (lf 62125695688721)) (lf 12322848423588720590862) (lf 138553297944732)) (node (node (lf 120407194820747) (lf 1056865) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515577) (lf 3539327) (lf 1515577) (lf 1515577)) (lf 132506252353681) (lf 123709823844560)) (node (node (lf 6509830173) (lf 3350935) (lf 6509830173) (lf 6509830173)) (node (lf 8389107757) (lf 113261912113206) (lf 8389107757) (lf 8389107757)) (lf 118761685827734) (lf 1630362445917470762))) (node (node (node (lf 13624500363) (lf 1990866) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 3359083) (lf 32438747488267) (lf 32438747488267)) (node (lf 126457663250566) (lf 1785946) (lf 126457663250566) (lf 126457663250566)) (lf 120410617757850)) (node (node (lf 3691241495) (lf 2072796) (lf 3691241495) (lf 3691241495)) (node (lf 132503030849681) (lf 3219847) (lf 132503030849681) (lf 132503030849681)) (lf 936862535504150670) (lf 6510338079)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 1179664) (lf 66524279136297) (lf 66524279136297)) (lf 120410953375891) (lf 123709555343520)) (node (node (lf 6509830161) (lf 3473729) (lf 6509830161) (lf 6509830161)) (node (lf 1532079) (lf 128655075131446) (lf 1532079) (lf 1532079)) (lf 6510288983) (lf 68727060930667))) (node (node (node (lf 113809185431687) (lf 13872528070710125199448) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094042157) (lf 3375473) (lf 4094042157) (lf 4094042157)) (node (lf 120410416439435) (lf 1884262) (lf 120410416439435) (lf 120410416439435)) (lf 68725987057749)) (node (node (lf 118208171532435) (lf 25636634718) (lf 118208171532435) (lf 118208171532435)) (node (lf 133603213631667) (lf 3441021) (lf 133603213631667) (lf 133603213631667)) (lf 1712209) (lf 6376054863)) (node (node (lf 10805829775) (lf 3359023) (lf 10805829775) (lf 10805829775)) (node (lf 1414163272303001642) (lf 117658213859356) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 1761367) (lf 1612345848116297766)) (node (node (lf 160532187676712) (lf 3260741) (lf 160532187676712) (lf 160532187676712)) (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 8120901717) (lf 13577380161132188991568)))) (node (node (node (node (lf 13355786375) (lf 1974448) (lf 13355786375) (lf 13355786375)) (node (lf 56628540137479) (lf 3375457) (lf 56628540137479) (lf 56628540137479)) (node (lf 11806492700915523780640) (lf 133054732320846) (lf 11806492700915523780640) (lf 11806492700915523780640)) (lf 1794139)) (node (node (lf 7674566190327676371080) (lf 2039992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1450033) (lf 3359091) (lf 1450033) (lf 1450033)) (node (lf 6241787981) (lf 2064508) (lf 6241787981) (lf 6241787981)) (lf 123709890977949)) (node (node (lf 50031738740763) (lf 1056889) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396146674501828646) (lf 3441023) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 132506252353743) (lf 106390194929471083827036192)) (node (node (lf 2214846481) (lf 3522871) (lf 2214846481) (lf 2214846481)) (node (lf 4094124061) (lf 117659421818926) (lf 4094124061) (lf 4094124061)) (lf 118211661586583) (lf 15503769766))) (node (node (node (lf 10403045515) (lf 1666395641519816786) (lf 10403045515) (lf 10403045515)) (node (lf 3825606697) (lf 3359079) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 133055269191766) (lf 127008023109831) (lf 127008023109831)) (lf 120960977617098)) (node (node (lf 7748434236364146507923) (lf 14020102025498824900668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 3449251) (lf 7583703085) (lf 7583703085)) (lf 114912858300615) (lf 6510338139)) (node (node (lf 120409073868939) (lf 3326211) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136309) (lf 85771570872336) (lf 66524279136309) (lf 66524279136309)) (lf 1728595) (lf 1013430876934635680)) (node (node (lf 270353) (lf 3375425) (lf 270353) (lf 270353)) (node (lf 8389107741) (lf 117659958689846) (lf 8389107741) (lf 8389107741)) (lf 118211594469526) (lf 1925322))) (node (node (node (lf 10470137994) (lf 1990834) (lf 10470137994) (lf 10470137994)) (node (lf 58827831894059) (lf 3441003) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973352521) (lf 1835104) (lf 5973352521) (lf 5973352521)) (lf 1810525)) (node (node (lf 3691175943) (lf 2072764) (lf 3691175943) (lf 3691175943)) (node (lf 11879694480) (lf 3375485) (lf 11879694480) (lf 11879694480)) (lf 114363102478478) (lf 6376087639)) (node (node (lf 18144022421519) (lf 3547567) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639543) (lf 136349106503696) (lf 8120639543) (lf 8120639543)) (lf 133605092909203) (lf 63229100089443)) (node (node (lf 88521357631633) (lf 3522881) (lf 88521357631633) (lf 88521357631633)) (node (lf 1532063) (lf 136351656640566) (lf 1532063) (lf 1532063)) (lf 66526426882121) (lf 68727060930637))) (node (node (node (lf 113810124972175) (lf 13872528070710125199416) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189349415) (lf 3408241) (lf 26941189349415) (lf 26941189349415)) (node (lf 129206509461643) (lf 1917034) (lf 129206509461643) (lf 129206509461643)) (lf 68725987057741)) (node (node (lf 118209782145171) (lf 8658067577) (lf 118209782145171) (lf 118209782145171)) (node (lf 102266796662930) (lf 3539325) (lf 102266796662930) (lf 102266796662930)) (lf 62128917192781) (lf 6376054815)) (node (node (lf 10671546511) (lf 3457327) (lf 10671546511) (lf 10671546511)) (node (lf 1414163272303001626) (lf 1277980) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 48934106488855) (lf 1612345848116068390)) (node (node (lf 1368103) (lf 3342661) (lf 1368103) (lf 1368103)) (node (lf 1441222253529727024) (lf 1523770) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 8120967257) (lf 13577380161132188991536)))))
set_option maxRecDepth 65536 in
private def p1773900 : Prog := (q (q (q (q (q (q (q (q (w 0x9ba195c2c3051d 0x95c13b432d8586 0xcbe15782ac84ef 0xabc150433184e6) (w 0x2cc08242a1855a 0xcce161825c855b 0x8f219ac1e90439 0xb0212cc2590582)) (q (w 0x8f414383378586 0xce619582aa850f 0xcee0f4833503b6 0xa4a134c2c304d1) (w 0x7860f0829384aa 0x8f419bc3370555 0x97219fc335067b 0x46c0c7425d865a))) (q (q (w 0xd0e161829c8683 0x4121a2c0850141 0xb2c11e43478156 0xd2606980c68597) (w 0xa3a1a5c0e901fd 0x9a4137428f8686 0x22604481e48687 0xa0a144c28b0511)) (q (w 0x94c1324283854a 0xae415d827084a7 0x424128827e84cb 0x43c099427184b6) (w 0xb1e163823c8517 0x9d4052825504bd 0xd3e0788236869b 0xd460d981bd0611)))) (q (q (q (w 0xba6181802505d1 0x6c4180802505cd 0x6dc18a402585d2 0x6bc18a41b78616) (w 0xb0c13141af862e 0xba6198822084c7 0x32c198c26304dd 0xd560d2823486a7)) (q (w 0x8f412f82a50591 0x95c13040a5814a 0x98615d82b884bf 0x94603e825104b5) (w 0x96e0df81b105c5 0xbea0b3c1670275 0x5aa15cc2fd0362 0x6fc185416b82aa))) (q (q (w 0xcb416041bf85ca 0x77a15dc23d0206 0xa3c10141df83d2 0xc240da82e0851f) (w 0x6d418b425b84b6 0x95415141b585ca 0xaac16182948583 0x2a41a68104852b)) (q (w 0xb0c15342ab8476 0x8c41328100854f 0x99604282aa8463 0x37a161c2a70539) (w 0xaaa06fc1010686 0x97408142ab80ea 0x2a4074825d8146 0x98414f42e18476))))) (q (q (q (q (w 0xc640d98306853f 0xbc40d982ec85f7 0x95e12b826a85db 0xc02135c11b03dd) (w 0x88a178c3030362 0x95413a42fd83d2 0x8ec07380de84ab 0x95612a82a281bf)) (q (w 0xbc206fc0bb01bd 0xcc406442a386a2 0xa9414c42f18202 0xaa415782968533) (w 0x37612b80dc852f 0xab2152c0230009 0x8ec17e42a98476 0x8ce0fa8232855b))) (q (q (w 0x80208ac11502dd 0xabc14842fd83ea 0x3e00781368523 0x772157c11102dd) (w 0x4bc0b443018672 0xc140dc83148607 0x21414781dc8373 0xc12147c23b03d2)) (q (w 0x1f20dec30b037a 0x4c09d407d84e2 0x4ca138c02100c2 0xcdc11043078236) (w 0x70a18cc21b047a 0x4c09141c3850e 0x402091c191031e 0x402196c24301de)))) (q (q (q (w 0x7aa174c24705d2 0x1c00641eb83ea 0x36164823c800f 0x85a007c013001d) (w 0xb1411e40bd817a 0x9fe13f8108858b 0xa8619a82a103f9 0x5a2133c27904cd)) (q (w 0x60c0e6427982e2 0xcc60f481da8593 0xcd219bc33d0445 0x9412d4335848a) (w 0x96e122833a804b 0x422000c24f0001 0x9f4084424f84f6 0x8f6166823c8213))) (q (q (w 0x422127c2b5049d 0x9b400041098536 0x961a880248003 0x4ca136c2430695) (w 0x45c03e427b8216 0x9f612c826e822f 0x942008c0110249 0x9f408240ed81da)) (q (w 0x56e016815a8537 0x85a000c0010519 0x9f4080428d8172 0xafc13b810684fb) (w 0x600081d8820f 0x75c19a829503d5 0x7dc03e41d98436 0x3a4174407d83f2)))))) (q (q (q (q (q (w 0x95410141eb81b2 0x7d411641f7820a 0x44c04581e683f3 0x83c01581508117) (w 0x86c0fc402b8422 0x54613781048227 0x7120fcc0e90575 0x2c04641c5850e)) (q (w 0x402005c1e503c6 0x3a4081408d81d2 0x80e08c827a8207 0xa0213dc10f03c5) (w 0x2c4128424f849e 0x47c09b40af815e 0xa2c00881388163 0x7ec0824011821e))) (q (q (w 0xcbc13781c70446 0xb2c16382590512 0x4cc0c48168838f 0x62612b80e08267) (w 0x26004802d0009 0x5540b781310329 0x4c606c82f6805b 0xabc088818d0275)) (q (w 0x63612a82fc8277 0x4e2003c007004d 0x7f200ec111003a 0x240b640278586) (w 0x27c0f6400982d2 0xa4c14c81ff03ba 0xbc204fc23b0582 0x4120b4c23b01a2)))) (q (q (q (w 0x2fc10c41dd86a6 0x63408141fb82a6 0x3440ee41038166 0x77607e81b4831b) (w 0x7ba10cc06f0551 0x6cc18241218242 0x43c0f34251862e 0x17e02f81b483cf)) (q (w 0xc4c07381a905b9 0xc3404b82e104ba 0x8ec0ca81910236 0x25400041a98152) (w 0x2ec0518213012e 0x9bc1878333054e 0x4140a781590106 0x3440d482ab04ca))) (q (q (w 0xbbc15c80710152 0xb407b802505a6 0x8ec014804b01f6 0x6418b81b1035e) (w 0x17c0da8251003e 0x9440108023000a 0x7ec17d4001836a 0x1b406882ed01be)) (q (w 0x4ec17682f905b6 0x3ec18b81b3000a 0x134024804501ee 0x6d400081af00c2) (w 0x6c406882ee8033 0x8e0da80fb062e 0xc34012c11b03e5 0x9a40708093012e))))) (q (q (q (q (w 0x39c011810104de 0xb9c15c82dd00da 0x11402480190546 0x6d411d806101ee) (w 0xc5c0d881af03ba 0x6c418540198002 0x652014c3170047 0x1408e804d02ce)) (q (w 0x6401483050082 0xc5c0d981af036a 0xf418540198002 0x400c804b00c2) (w 0xc5c0d881af036a 0x660eb820e8003 0xa600080590369 0xb6000805b0369))) (q (q (w 0x43201ec2270649 0x3ec1794041849e 0x2b41474045836a 0x12e12f80a08093) (w 0xbc0c880530061 0x7ec191402f82aa 0x31c05c80bb005e 0x344082826f04c6)) (q (w 0x31a017c2ff00c6 0x3ec01740318176 0x21405581af01ee 0xb402280010476) (w 0x77417581b50052 0x11613d831c805f 0x814190402f805e 0x14e0b7812f009b)))) (q (q (q (w 0x52c02cc0b7040d 0x44409c805b8642 0x14e029819480bf 0x1408e805b026d) (w 0xb402f805302aa 0x774014802f035e 0x40da805d04a2 0x822000c3170046)) (q (w 0x1c09c4023827a 0x7c03081d300a2 0x812014c0010292 0x37411e402d828e) (w 0x66c0838232805f 0x45a028c0ef00d6 0x27404780c1024e 0x7fc117822d03fa))) (q (q (w 0x25c0f640538482 0x17607a80be80b7 0x17e0eb81e10019 0x1b60bc81750635) (w 0x1b4188817f0611 0x1c60b1815a80db 0x8ca041c24105f9 0x1dc014408f8482)) (q (w 0x1de12581028053 0xc6204ac245067d 0x90c118409d847e 0x14612580508143) (w 0x7e2051c2450225 0x2cc02840ad8486 0x4c0c5812480a3 0x2fe07780a08027))))))) (q (q (q (q (q (q (w 0x7c40f780150135 0x1060be8040802b 0xc94191821b064d 0x31e0f4821e8183) (w 0x20a06ec1530429 0x20a047c08f053e 0x2bc13f40838582 0x16c14b8210815f)) (q (w 0x12c11e405b83ae 0xee01d80ca8097 0xd2206fc0d30535 0x3ac07640e184ce) (w 0x67c0ce827e81d7 0x40e0c4823c81db 0x2ba033c06700ed 0x9140634077827e))) (q (q (w 0xbe04b802e815f 0x2b2063c0e3046d 0x2ac15d41058156 0x20e0418274820f) (w 0x292086c0d10261 0x85419140a5810a 0x3ae07580ec8227 0xd1a076c24b020d)) (q (w 0x91c06f41078496 0x45e0d281cc81bf 0x5aa029c07d00a5 0x364083407d807e) (w 0x1cc175825904de 0xbaa083c0f90642 0x3ec0df411b81f2 0x4be0c18224824f)))) (q (q (q (w 0x49a098c001024e 0xd54000413781ba 0x7d404f82b08277 0x3040f4833503ae) (w 0xc7c1918321064e 0x5c41758325063a 0x5b409b8131013f 0x3e409380430222)) (q (w 0xb940e083048087 0x3ec09d80430223 0x3e400e80588087 0x4440008127028e) (w 0x49c04580fb0086 0x44404d8024803b 0x3e4079801d0006 0x104111400381f6))) (q (q (w 0x9cc195832f03b6 0xaa40a0814504de 0x8ec0f480b303ee 0x6ec18a401d81b2) (w 0x3ec001802585ca 0x10607d82e48007 0x7da021c0710429 0x16611d81e901b2)) (q (w 0x1c607d81370049 0x9e2045c13b0049 0x6410e810b029e 0xcac153832f0662) (w 0x75c11d82b7057a 0xc0c0c7409b83d2 0x4c6001800481b3 0x1f40c180f9013d))))) (q (q (q (q (w 0x6fc03880010262 0x45203ec0250116 0x1401f815504d6 0x9403e81bf0006) (w 0xc9c03382fe8007 0xb5419082e5063e 0x4007813d0292 0x47409d8193009e)) (q (w 0x26c05140058006 0xc7c19380c1064a 0xc74190800f8646 0x65c0df8071007f) (w 0x4002813b025e 0x26c1164005837e 0xc8c11d80c1064a 0x442027c32703ea))) (q (q (w 0x940018121000a 0x764101825a8007 0xc8c18f80c103ae 0x3040fa82a0800b) (w 0x7a411d831f064e 0x7d4013801880cf 0x3ec00140198476 0x9e01680008007)) (q (w 0xe07d81110006 0x79a016c0210161 0xa004c10f0012 0x3ec088812704f6) (w 0xc7403383208007 0xc9c002832480cf 0x9ec0b8831d0642 0x44410280010592)))) (q (q (q (w 0x5841a04005846a 0x7340888005060e 0x19a002c1bf0002 0x60c192826b04f6) (w 0x364033c00102e2 0x40028147027a 0x7a400c40718222 0xc94060831f063a)) (q (w 0x53c19083270646 0x51c09e827b00e2 0x8940888001000a 0x9ac09e814700ce) (w 0x8d40008111000a 0x6fc06e8025037e 0xa2c08f8008800b 0x1600280248013))) (q (q (w 0x6618f804f0639 0xfa027c1830649 0x60c00281a5032e 0x81413d826b0002) (w 0x43c099403f8222 0xc84112801880cf 0x65c102806704d6 0x14088803f034a)) (q (w 0x3a00cc0dd0002 0xc84112804504d6 0x51c0e481a5032e 0x6400281110002) (w 0x1601281bf01ba 0xcbc11082350181 0xb5408682a904e6 0x8ec1028321064a)))))) (q (q (q (q (q (w 0x1ec03181710006 0x374000800503a6 0xc179400f8372 0x3bc03482e88033) (w 0x9619380c105be 0x40d381a502e2 0x402780d701ba 0x3c00c81b9007f)) (q (w 0x66001810c801f 0x3e00781cd0001 0x3bc06080690141 0x69c19382df01ba) (w 0x64000800f032e 0x2007c00106aa 0x3c0dc4019822e 0x1e40d6400f837a))) (q (q (w 0xb3a027c0050002 0x4d2033c06900de 0x55c0b08271054a 0x1c60028043042a) (w 0x494021802100c1 0x13c0ea80710026 0x4e00780050002 0xcb2010c0f7069d)) (q (w 0x10e0018063021a 0x400981ab0041 0x1440264013800a 0xc7c19382df05aa) (w 0x43403d8079062a 0x4009800503a6 0x3f400240218006 0x4c11a8020809b)))) (q (q (q (w 0x21c01b818c8027 0x1ec16a80b3003a 0x14000823b00c6 0x88a00ec00305e6) (w 0xbac06b80850602 0x740ea8171009a 0xc7419081d703d2 0xc7c1918011004e)) (q (w 0x8ec009832505e6 0x57409480030002 0xd141754011801e 0x3c419980930132) (w 0x2cc11b826f03e2 0xb5419081ad0552 0x241798205063a 0x18c03c807b021a))) (q (q (w 0xc00081cd03aa 0x26008800f000a 0x5940038029002d 0xb403d801f0272) (w 0xb52003c001000a 0xacc13b80070432 0x9ec06b831d055a 0xc9417982050642)) (q (w 0x44001800902e2 0x30405f4007801e 0xb7c179832701a2 0x65c0d3806301ba) (w 0x400c81cd03aa 0x92004c0070006 0xfc0e98079046a 0xc9417980dd01ae))))) (q (q (q (q (w 0xc000800902e2 0x6dc003c007000a 0x5a414680248013 0xb7c01c817901de) (w 0xc2c19282f3064e 0x1e408680090032 0xc00081d500c6 0x1c0c28007000a)) (q (w 0x26059808e800f 0x12007c0b300b1 0x36c113401181ee 0x1c00bc0030027) (w 0x1c09e800e800f 0x2cc0418218801f 0xc8200cc007027a 0x1bc1928045001e))) (q (q (w 0x3e0038001028e 0x1c000814905a9 0x3e0db81b9001e 0x76003813d0091) (w 0x6dc007812f0001 0x72c0a98122801f 0x7e00780070002 0x75c18e80fd0015)) (q (w 0x42415382850056 0x6840d1826f0302 0xb7c05f8043004a 0xc9418f83230182) (w 0x18c03c810d003e 0x61c00280030002 0x2fa00fc15d001e 0x65c0d382df00d6)))) (q (q (q (w 0x4417f40218002 0x7440b8806f03d6 0x53406082d50042 0xc94190810d01ba) (w 0x1c0018001003e 0xc7200fc327001e 0xbac05d805b0016 0x7d407b80fd05fe)) (q (w 0xc9c06e83230436 0x7c19282f3063e 0xd5400780050006 0xbaa00fc00f0002) (w 0x75c00e802181fa 0x374191827b063a 0xbcc18f832105aa 0x7c0a38149064a))) (q (q (w 0x1c00280030002 0x16000812f001e 0x6f2004c0ef0011 0x2416f4005800a) (w 0x4f418f82d5064e 0x5240d381a5032e 0x3c00281470642 0xc82004c0070002)) (q (w 0x1c0008005028e 0x52400c82d4801f 0x34c18f80070002 0xb4200ec005001e) (w 0x43400e82f50032 0x400281490006 0x6200ec00f000e 0xbdc19482d701a2)))))))) (q (q (q (q (q (q (w 0x140a48003003a 0xc9c00780070002 0x600b8009046a 0x44000804d0029) (w 0xe01a82f28003 0x2b2002c0010385 0x20406540078002 0x412c400981aa)) (q (w 0x460538206801f 0x5e039806505c5 0x9f200cc0010575 0x1a416c401d8002) (w 0x406f401f80ca 0x9e03482de804b 0x4aa014c0010259 0x404e402b8002))) (q (q (w 0xd6000823c805b 0xb1201bc001058d 0x400640398002 0xfe000805e801b) (w 0x252021c0010389 0x401740498002 0x1360008104805f 0x292025c0010095)) (q (w 0x4081404f8002 0x16600080ec80a3 0x41a02dc001066d 0x40e3405f8002) (w 0x18612183268003 0xc82034c24d062d 0x91c192406b8496 0x72411a806080df)))) (q (q (q (w 0x894035820500d2 0x3c0a8406180de 0x76030801c80d3 0x1a2035c0f505d5) (w 0x18400c406f8156 0xe603080388033 0xbfa034c06100d1 0x3e4179407181ee)) (q (w 0xa609e802880f3 0x17a03dc2430119 0x934000405f8492 0x1f60d582de8003) (w 0x9b2041c0ab0401 0xbc025826f018a 0xbe0748097001e 0x12a043c0610069))) (q (q (w 0x5a025c093014e 0x57c0ef408b81f6 0x354004808100b6 0x91401a826703d2) (w 0x3e030800e8013 0x3fa01ac2170645 0x564191405b80c2 0x23603081fe8103)) (q (w 0x12047c0610201 0x18401b400580c2 0x36030800c806f 0xfa04ac06104b9) (w 0x374191403f80c2 0x10e03080428133 0xc8a04dc20d0181 0x184027409d817a))))) (q (q (q (q (w 0x1460308050809f 0x12a037c06100dd 0x184041404b80c2 0xbe030802e8107) (w 0x1da030c0e1010d 0x1cc18b40778286 0x1a60668068813f 0x3aa050c1990085)) (q (w 0x8c01540918122 0xae03e82388047 0x27a03ec267010d 0x23a013c0270356) (w 0x9dc02d408f81a6 0x3f4172405b810e 0x29c05b802500ca 0x5dc0678052810f))) (q (q (w 0x7a402480af02e6 0xb0401c8261065e 0xdc1488009001a 0x39c01583268013) (w 0xb52015c0e301d2 0x29c054820b029a 0xd201cc0ab0642 0x25c08d40498172)) (q (w 0x14404981f1063e 0xc5417f80470056 0x11e07980fb05ca 0x32a028c06505c9) (w 0xbcc097810d0006 0x334113810c80a7 0x4402880248127 0x46009832505e6)))) (q (q (q (w 0x1f401d80530615 0x14e02382f30126 0x322001c0470005 0xbcc04980030092) (w 0x79418e4003808e 0x24c001809b015e 0xdc197805300fe 0x441908013064a)) (q (w 0x72001c04700aa 0x8d411b80e3004e 0x94c00180470126 0xe40104003806e) (w 0x3dc17f802b00b6 0xc17280470126 0xbfc015801c8007 0x9401c806a8023))) (q (q (w 0x30c04980108043 0x30c00983250042 0x4407982f28023 0x4600880788043) (w 0x4417580390031 0x4601082ff0056 0x19a010c0fb00a1 0x7440ea81a7029a)) (q (w 0xb400481710642 0x4403180030436 0x44c040805c8013 0xc940048027806a) (w 0x3e417980930026 0xc2c0018355064e 0xc403882e48013 0x794013807f0076)))))) (q (q (q (q (q (w 0xc7404482f30126 0x94c001830b0012 0x15c0144009806e 0x42c0d380cb039e) (w 0x78c172801f00fe 0x11407e830503ca 0xbcc0088063063a 0x264049802d02e2)) (q (w 0xd54193812f064a 0x534043401f8006 0x2bc1908205040e 0xcbc1798093003e) (w 0x34141803704a6 0xc1aa80990136 0x84004812f064a 0x15c06540038022))) (q (q (w 0x2c18e8085009e 0xac17f80f705ca 0x24c01b805b04a6 0xbac01c801105e6) (w 0x19400840038006 0x182001c0030082 0xbac005831d010a 0x1a401e400985e6)) (q (w 0x81c00b8009014e 0x2e400180f701ea 0xc12004c09d006a 0x9ac02581190046) (w 0xfc18f81f103de 0x32c019816d0216 0x94c141817100da 0xdc006802d010a)))) (q (q (q (w 0x3d4175800b063a 0xbcc0018325021a 0x4c193800901e6 0x27c050400981e6) (w 0xc18b8205027a 0x260048315064e 0x1a005c0cd0079 0x29c05a82d500ea)) (q (w 0xc9c0018317040e 0x252003c00905fe 0x3ec00b82e50036 0xc7c04b802f05e6) (w 0x2dc0a58305002a 0xc1028207014e 0xc9c00482ff01d2 0x62003c00705d6))) (q (q (w 0x26001831700e6 0x1c0638207014e 0x9403b8042800f 0x38c0728239032e) (w 0xc5c000801d02f6 0xc9400383210006 0x27a000c0c3021a 0x4c000400d8006)) (q (w 0xbfc00680790186 0x2ac06380088003 0x417580070642 0xc9c026811a8003) (w 0x1c19082ff0002 0x2a004c0030116 0xbcc006807b011e 0x419380e90012))))) (q (q (w 0x3d417f800f04de 0xc9402f810c8003 0xc5c00281710452 0x3403780cd0006) (w 0x1c190800105d6 0x2340a18090800b 0xc18b822b0106 0x3403780590156)) (q (w 0x4175800f053a 0xe00280070642 0x65c0018239064d 0xbac02c80e3000a) (w 0x1c190800d0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1773900 : (runProg 5 (evenMask 217) (s1773900,get4 s1773900 0) p1773900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h32 h55 h59 h61 h76 h95 h96 h97 h114
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R u114 (R Z3933 u76 76) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1773900 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z2883 u55 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z926,Z3644,Z926,Z926⟩,⟨(R u32 (R Z1629 u31 31) 32),Z4103,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u12 Z2243 12)⟩,⟨⟨Z341,(R Z3094 u59 59),Z341,Z341⟩,⟨(R (R Z1151 u31 31) u55 55),Z3828,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1898,(R u114 Z4146 114),Z1898,Z1898⟩,Z2348⟩,⟨⟨Z556,(R u63 Z3266 63),Z556,Z556⟩,⟨(R u18 Z1299 18),Z3880,(R u18 Z1299 18),(R u18 Z1299 18)⟩,Z2027,(R u63 Z2402 63)⟩,⟨⟨(R Z772 u111 111),Z3543,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3970,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2198,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2910 u116 116) u119 119) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,Z3762,Z961,Z961⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4115,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2307⟩,⟨⟨Z406,(R (R (R Z3121 u116 116) u122 122) u123 123),Z406,Z406⟩,⟨(R u32 Z1190 32),Z3837,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1958,Z4160,Z1958,Z1958⟩,Z2365⟩,⟨⟨Z648,(R u63 Z3272 63),Z648,Z648⟩,⟨(R (R Z1364 u31 31) u59 59),Z3884,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,Z2046,Z2472⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z3589,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨(R u32 Z1504 32),Z4025,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R (R Z2217 u111 111) u123 123),Z2652⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z2934 u59 59) u61 61),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z985 18),Z3787,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1790,Z4122,Z1790,Z1790⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u90 90) u106 106),(R Z3200 u61 61),(R (R (R (R Z511 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z511 u66 66) u76 76) u90 90) u106 106)⟩,⟨(R u32 Z1200 32),Z3862,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z1997,(R u63 Z2388 63)⟩,⟨⟨Z706,Z3328,Z706,Z706⟩,⟨(R u32 (R u12 Z1400 12) 32),Z3901,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,(R Z2086 u33 33),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u12 Z795 12),Z3615,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z4041,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,Z2223,(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125)⟩⟩,⟨⟨⟨Z300,(R (R (R Z2964 u113 113) u123 123) u125 125),Z300,Z300⟩,⟨Z1064,Z3806,Z1064,Z1064⟩,⟨Z1852,Z4138,Z1852,Z1852⟩,Z2332⟩,⟨⟨(R u12 Z522 12),(R (R (R Z3229 u118 118) u122 122) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1235,Z3874,Z1235,Z1235⟩,(R (R Z2009 u111 111) u119 119),(R u63 Z2396 63)⟩,⟨⟨(R u95 Z753 95),Z3341,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z3940,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,Z2109,(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z807,Z3620,Z807,Z807⟩,⟨(R u127 (R u95 Z1597 95) 127),Z4053,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,(R u12 Z2233 12),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2884 u55 55),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z3684,Z934,Z934⟩,⟨(R u32 (R Z1630 u31 31) 32),Z4105,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,Z2255⟩,⟨⟨Z344,(R Z3096 u59 59),Z344,Z344⟩,⟨(R (R Z1153 u31 31) u55 55),Z3829,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1901 u97 97) u102 102),(R u114 Z4148 114),(R (R Z1901 u97 97) u102 102),(R (R Z1901 u97 97) u102 102)⟩,Z2349⟩,⟨⟨Z558,(R u63 (R u32 Z3268 32) 63),Z558,Z558⟩,⟨Z1341,Z3881,Z1341,Z1341⟩,Z2028,Z2458⟩,⟨⟨Z777,Z3572,Z777,Z777⟩,⟨Z1500,Z3972,Z1500,Z1500⟩,Z2200,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2911 u116 116) u118 118) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z963,Z3763,Z963,Z963⟩,⟨Z1746,(R u114 Z4117 114),Z1746,Z1746⟩,Z2311⟩,⟨⟨(R u1 Z426 1),Z3197,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1191 32),Z3858,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z1979 u55 55),Z2371⟩,⟨⟨Z657,(R u63 (R u32 Z3273 32) 63),Z657,Z657⟩,⟨(R (R Z1366 u31 31) u59 59),Z3885,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,Z2047,Z2476⟩,⟨⟨(R u32 Z791 32),Z3596,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u32 Z1513 32),(R u114 Z4027 114),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R Z2219 u111 111) u123 123),(R (R Z2721 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2938 u59 59) u61 61),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,Z3789,Z1023,Z1023⟩,⟨Z1792,Z4123,Z1792,Z1792⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z512,(R Z3201 u61 61),Z512,Z512⟩,⟨(R u32 Z1202 32),Z3864,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2005 u111 111) u119 119),(R u63 Z2390 63)⟩,⟨⟨Z710,Z3333,Z710,Z710⟩,⟨(R u32 Z1401 32),Z3907,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2102,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z3616,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R u114 Z4043 114),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z2226,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z320,Z2966,Z320,Z320⟩,⟨(R (R Z1070 u81 81) u86 86),Z3823,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1892,Z4139,Z1892,Z1892⟩,Z2339⟩,⟨⟨Z531,(R u63 Z3235 63),Z531,Z531⟩,⟨Z1248,Z3875,Z1248,Z1248⟩,(R (R Z2010 u111 111) u119 119),(R u63 Z2398 63)⟩,⟨⟨(R u95 Z756 95),Z3496,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z3949,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,(R (R Z2112 u97 97) u106 106),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z812,Z3633,Z812,Z812⟩,⟨(R u127 (R u95 Z1598 95) 127),Z4054,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,Z2235,Z2878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z935,Z3703,Z935,Z935⟩,⟨(R u32 (R Z1631 u31 31) 32),(R u114 Z4107 114),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R (R (R Z2273 u76 76) u100 100) u106 106)⟩,⟨⟨Z346,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z346,Z346⟩,⟨(R (R Z1154 u31 31) u55 55),Z3830,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1903 u97 97) u102 102),(R u114 Z4150 114),(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩,Z2358⟩,⟨⟨Z618,(R u63 Z3269 63),Z618,Z618⟩,⟨Z1343,Z3882,Z1343,Z1343⟩,Z2030,Z2459⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z3575,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,⟨(R u32 Z1501 32),(R u114 Z3974 114),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2205,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),Z2912,(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R (R Z964 u81 81) u84 84),Z3774,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1768 u33 33),Z4119,(R Z1768 u33 33),(R Z1768 u33 33)⟩,Z2320⟩,⟨⟨(R u65 Z447 65),(R Z3198 u61 61),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1192,Z3860,Z1192,Z1192⟩,(R Z1983 u55 55),(R (R Z2380 u102 102) u106 106)⟩,⟨⟨Z659,(R u63 (R u32 Z3274 32) 63),Z659,Z659⟩,⟨Z1394,Z3886,Z1394,Z1394⟩,Z2057,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u32 Z793 32),Z3613,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u32 Z1515 32),Z4038,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R (R Z2221 u111 111) u123 123),(R (R Z2722 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1037,Z3801,Z1037,Z1037⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4126 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u12 Z518 12),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1218,Z3868,Z1218,Z1218⟩,(R Z2006 u111 111),(R u63 Z2392 63)⟩,⟨⟨Z724,Z3335,Z724,Z724⟩,⟨Z1403,(R u114 Z3911 114),Z1403,Z1403⟩,Z2103,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u32 Z797 32),Z3617,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z4045,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R u12 Z2230 12),Z2755⟩⟩,⟨⟨⟨Z333,(R Z3092 u59 59),Z333,Z333⟩,⟨(R u18 Z1087 18),Z3826,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1893,(R u114 Z4142 114),Z1893,Z1893⟩,Z2341⟩,⟨⟨Z551,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z551,Z551⟩,⟨Z1274,Z3876,Z1274,Z1274⟩,Z2011,(R u63 Z2399 63)⟩,⟨⟨(R u95 Z758 95),Z3536,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3950,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2170,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3637,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u127 (R u95 Z1599 95) 127),Z4056,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,(R u12 Z2239 12),(R Z2880 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z937,Z3758,Z937,Z937⟩,⟨(R u32 Z1632 32),Z4111,(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2276⟩,⟨⟨Z401,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z401,Z401⟩,⟨Z1182,Z3833,Z1182,Z1182⟩,⟨(R u34 Z1916 34),(R u114 Z4152 114),(R u34 Z1916 34),(R u34 Z1916 34)⟩,Z2359⟩,⟨⟨Z634,(R u63 (R u32 Z3271 32) 63),Z634,Z634⟩,⟨(R (R Z1363 u31 31) u59 59),Z3883,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,Z2045,Z2460⟩,⟨⟨(R u32 Z785 32),Z3579,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u32 Z1503 32),Z4023,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2211,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2933 u59 59) u61 61),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u18 Z981 18),Z3784,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1789,Z4121,Z1789,Z1789⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z455,(R Z3199 u61 61),Z455,Z455⟩,⟨(R u32 Z1197 32),Z3861,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z1985,(R u63 Z2385 63)⟩,⟨⟨Z664,Z3327,Z664,Z664⟩,⟨Z1398,Z3896,Z1398,Z1398⟩,Z2064,(R Z2483 u111 111)⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z3614,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u32 Z1516 32),Z4039,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2222 u111 111) u123 123),(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1038,Z3805,Z1038,Z1038⟩,⟨(R u34 Z1810 34),(R u114 Z4134 114),(R u34 Z1810 34),(R u34 Z1810 34)⟩,Z2329⟩,⟨⟨(R u12 Z520 12),(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z3873,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R (R Z2008 u111 111) u119 119),(R u63 Z2394 63)⟩,⟨⟨Z729,Z3339,Z729,Z729⟩,⟨(R u12 Z1404 12),Z3916,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2106,Z2499⟩,⟨⟨Z805,Z3619,Z805,Z805⟩,⟨(R u127 (R u95 Z1595 95) 127),Z4048,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,Z2231,Z2767⟩⟩,⟨⟨⟨Z335,(R Z3093 u59 59),Z335,Z335⟩,⟨Z1130,Z3827,Z1130,Z1130⟩,⟨Z1894,(R u114 Z4144 114),Z1894,Z1894⟩,Z2343⟩,⟨⟨Z554,(R u63 Z3265 63),Z554,Z554⟩,⟨(R (R Z1282 u81 81) u90 90),Z3879,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2025,(R u63 Z2401 63)⟩,⟨⟨(R u95 Z767 95),Z3540,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u114 Z3954 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2179,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z917,Z3641,Z917,Z917⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u114 Z4058 114),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u12 Z2242 12),(R Z2881 u55 55)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1773900 ok1773900)
