import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2399983 : Store4 := (node (node (node (node (node (lf 155655) (lf 15638077641) (lf 3490135) (lf 155655)) (node (lf 12013756563) (lf 14832836821) (lf 12013756563) (lf 12013756563)) (node (lf 12081004712) (lf 136905372803303) (lf 12081004712) (lf 12081004712)) (node (lf 12282405043) (lf 1056887) (lf 12282405043) (lf 12282405043))) (node (node (lf 40134926082057) (lf 15906513101) (lf 3391851) (lf 40134926082057)) (node (lf 118208171532435) (lf 118761685926038) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035927981531652230) (lf 1941613) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101717107957911) (lf 3383707) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 43432789811215) (lf 113813011087502) (lf 3424633) (lf 43432789811215)) (node (lf 237595) (lf 1558297154291384394) (lf 237595) (lf 237595)) (node (lf 15906218155) (lf 16443531475) (lf 15906218155) (lf 15906218155)) (node (lf 1116994424494424216) (lf 3408175) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 96217938911367) (lf 1728595) (lf 1277980) (lf 96217938911367)) (node (lf 10671579287) (lf 1810641) (lf 10671579287) (lf 10671579287)) (node (lf 26941189333009) (lf 7986798647) (lf 26941189333009) (lf 26941189333009)) (node (lf 56630687948871) (lf 3391803) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1204363) (lf 630859) (lf 3473755) (lf 1204363)) (node (lf 1237015) (lf 65426781003847) (lf 1237015) (lf 1237015)) (node (lf 56628540203047) (lf 136904835915945) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074931) (lf 1056889) (lf 4094074931) (lf 4094074931))) (node (node (lf 11476770955) (lf 1695823) (lf 3539307) (lf 11476770955)) (node (lf 118209782210711) (lf 48934106505241) (lf 118209782210711) (lf 118209782210711)) (node (lf 15637749927) (lf 15906472108) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135830) (lf 3359007) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 25840603750407) (lf 132505178595533) (lf 3375485) (lf 25840603750407)) (node (lf 86871888846994) (lf 1810525) (lf 86871888846994) (lf 86871888846994)) (node (lf 1433647) (lf 1859763) (lf 1433647) (lf 1433647)) (node (lf 172627352436762) (lf 3522863) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 7600770206283894702214) (lf 14430150867) (lf 1490998) (lf 7600770206283894702214)) (node (lf 10671595665) (lf 1884387) (lf 10671595665) (lf 10671595665)) (node (lf 132503030849709) (lf 113643749955258445950812216) (lf 132503030849709) (lf 132503030849709)) (node (lf 127008023060679) (lf 3350935) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 2617368583) (lf 13826097355) (lf 3514795) (lf 2617368583)) (node (lf 30238650327059) (lf 103367511432038939215052822) (lf 30238650327059) (lf 30238650327059)) (node (lf 127005875314855) (lf 1117020816129196200) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058227) (lf 3187075) (lf 12685058227) (lf 12685058227))) (node (node (lf 11476885643) (lf 12322848423588720590862) (lf 3441009) (lf 11476885643)) (node (lf 7896026205551422750854) (lf 14564384969) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15637881001) (lf 13577380161131920359472) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 3490079) (lf 1515577) (lf 1515577))) (node (node (lf 113809185431691) (lf 14027448465) (lf 3383707) (lf 113809185431691)) (node (lf 10478164998020038606868) (lf 121510263619740) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1360112928808026126) (lf 1675405039931916340) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 499741) (lf 3326259) (lf 499741) (lf 499741))) (node (node (lf 1204243) (lf 117661972979858) (lf 1966192) (lf 1204243)) (node (lf 1286297) (lf 128108608643271) (lf 1286297) (lf 1286297)) (node (lf 132503030833297) (lf 136905574121688) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008023044231) (lf 3359055) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13355835527) (lf 14027432139) (lf 3359079) (lf 13355835527)) (node (lf 100615985504407) (lf 119311441649815) (lf 100615985504407) (lf 100615985504407)) (node (lf 127005875298439) (lf 199018853187658) (lf 127005875298439) (lf 127005875298439)) (node (lf 1499191) (lf 3449251) (lf 1499191) (lf 1499191))) (node (node (lf 1155085) (lf 114363102478534) (lf 3309941) (lf 1155085)) (node (lf 1269787) (lf 136903762043033) (lf 1269787) (lf 1269787)) (node (lf 11544125578) (lf 132506990543024) (lf 11544125578) (lf 11544125578)) (node (lf 136901614297257) (lf 3260709) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 113811198713999) (lf 16174948553) (lf 3539327) (lf 113811198713999)) (node (lf 17044242358287) (lf 6376054863) (lf 17044242358287) (lf 17044242358287)) (node (lf 96218677297294) (lf 8121147495) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745101) (lf 3473719) (lf 1745101) (lf 1745101))) (node (node (lf 12013707411) (lf 7852433429) (lf 136354877866086) (lf 12013707411)) (node (lf 160532187676712) (lf 127558852591782) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 1711438234930479196) (lf 1466419) (lf 1466419)) (node (lf 14027399367) (lf 3342675) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 141838208024582) (lf 8560262142083443769480) (lf 3539287) (lf 141838208024582)) (node (lf 14161240211) (lf 16443482325) (lf 14161240211) (lf 14161240211)) (node (lf 1368103) (lf 132506789404873) (lf 1368103) (lf 1368103)) (node (lf 12148170899) (lf 1056863) (lf 12148170899) (lf 12148170899))) (node (node (lf 756688309946753158) (lf 15906611405) (lf 3441003) (lf 756688309946753158)) (node (lf 118209782145171) (lf 118761685827734) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288670247) (lf 925805) (lf 3288670247) (lf 3288670247)) (node (lf 101717107859607) (lf 3375385) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 1712209) (lf 3449251) (lf 43433863553039)) (node (lf 2080595987) (lf 1558297154291384346) (lf 2080595987) (lf 2080595987)) (node (lf 12685025453) (lf 16443531443) (lf 12685025453) (lf 12685025453)) (node (lf 3422904347) (lf 3440943) (lf 3422904347) (lf 3422904347))) (node (node (lf 113810124955783) (lf 5839167571) (lf 113260167282716) (lf 113810124955783)) (node (lf 10671579279) (lf 14765719760) (lf 10671579279) (lf 10671579279)) (node (lf 62125695688745) (lf 7986667575) (lf 62125695688745) (lf 62125695688745)) (node (lf 56630687883271) (lf 3473723) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 9799024774) (lf 647243) (lf 3490139) (lf 9799024774)) (node (lf 30238650343447) (lf 65426781003799) (lf 30238650343447) (lf 30238650343447)) (node (lf 10847144912192706764806) (lf 136905372803273) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7852171315) (lf 1056881) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403045515) (lf 43435743043599) (lf 3285391) (lf 10403045515)) (node (lf 118209782145159) (lf 66526426882073) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416589993) (lf 13577380161132188991568) (lf 12416589993) (lf 12416589993)) (node (lf 828762948696850582) (lf 3408159) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 43432789794823) (lf 14027448521) (lf 3391869) (lf 43432789794823)) (node (lf 86871888846986) (lf 761885) (lf 86871888846986) (lf 86871888846986)) (node (lf 1360113478899417126) (lf 1728691) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 172626681348122) (lf 3162419) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 44533509398543) (lf 118211795902611) (lf 1687630) (lf 44533509398543)) (node (lf 1302685) (lf 1892455) (lf 1302685) (lf 1302685)) (node (lf 97318524493969) (lf 113643749955258445145505848) (lf 97318524493969) (lf 97318524493969)) (node (lf 127008023109831) (lf 3547567) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 9597689991) (lf 13691871370) (lf 3162467) (lf 9597689991)) (node (lf 47832447049751) (lf 103367511432038389123694614) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617059360903) (lf 1117024664621220008) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685090997) (lf 3293443) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624369291) (lf 12322848423038629232654) (lf 3457393) (lf 13624369291)) (node (lf 10330573028832560988168) (lf 16711885015) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400875) (lf 132506789224625) (lf 1400875) (lf 1400875)) (node (lf 66524279136281) (lf 3522847) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 96216999387271) (lf 16174948557) (lf 3408255) (lf 96216999387271)) (node (lf 10478164998020038606860) (lf 778327) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 96768768688294) (lf 16712114389) (lf 96768768688294) (lf 96768768688294)) (node (lf 178126521466952) (lf 3359031) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 3422740499) (lf 1744981) (lf 2031736) (lf 3422740499)) (node (lf 1286289) (lf 128108608413863) (lf 1286289) (lf 1286289)) (node (lf 132503030800529) (lf 136905574121656) (lf 132503030800529) (lf 132503030800529)) (node (lf 963883583378350214) (lf 3457359) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 11208417415) (lf 14832738507) (lf 3424615) (lf 11208417415)) (node (lf 118208171548823) (lf 118211661586583) (lf 118208171548823) (lf 118208171548823)) (node (lf 819750800968704134) (lf 199018853187626) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11437512781245968695318) (lf 3482023) (lf 11437512781245968695318) (lf 11437512781245968695318))) (node (node (lf 774704907479523466) (lf 936862535504150670) (lf 3342709) (lf 774704907479523466)) (node (lf 2080612379) (lf 16711885013) (lf 2080612379) (lf 2080612379)) (node (lf 4094042157) (lf 132506722107568) (lf 4094042157) (lf 4094042157)) (node (lf 136901614297241) (lf 3309861) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 96217938911371) (lf 14027399313) (lf 85771570872336) (lf 96217938911371)) (node (lf 1288081172555055126) (lf 6376054815) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1450033) (lf 8121147479) (lf 1450033) (lf 1450033)) (node (lf 14228750536) (lf 3506487) (lf 14228750536) (lf 14228750536))) (node (node (lf 10403111059) (lf 14564368595) (lf 10403111059) (lf 10403111059)) (node (lf 1417385) (lf 127008761233574) (lf 1417385) (lf 1417385)) (node (lf 3691421747) (lf 1711438234930479164) (lf 3691421747) (lf 3691421747)) (node (lf 14564270279) (lf 3408215) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1138823) (lf 1663051) (lf 3359067) (lf 1138823)) (node (lf 14161436819) (lf 9003002018649834406036) (lf 14161436819) (lf 14161436819)) (node (lf 30239724216359) (lf 132506789404841) (lf 30239724216359) (lf 30239724216359)) (node (lf 12282388627) (lf 974943) (lf 12282388627) (lf 12282388627))) (node (node (lf 1138699) (lf 14832738445) (lf 3457387) (lf 1138699)) (node (lf 100615985488007) (lf 118211594469526) (lf 100615985488007) (lf 100615985488007)) (node (lf 11879653543) (lf 7584194637) (lf 11879653543) (lf 11879653543)) (node (lf 100617327796375) (lf 3375389) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 25840603750411) (lf 62127843434513) (lf 3187075) (lf 25840603750411)) (node (lf 2080595979) (lf 1558297154291318810) (lf 2080595979) (lf 2080595979)) (node (lf 11879686285) (lf 16443400371) (lf 11879686285) (lf 11879686285)) (node (lf 172627352502314) (lf 3457327) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 113811198697607) (lf 5839151123) (lf 1294366) (lf 113811198697607)) (node (lf 10671546511) (lf 1859683) (lf 10671546511) (lf 10671546511)) (node (lf 62125695688721) (lf 2039929) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211393167559) (lf 3506491) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1105927) (lf 5302214667) (lf 3539291) (lf 1105927)) (node (lf 47830836387863) (lf 103367511432038939215151174) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617059377319) (lf 136905372803241) (lf 100617059377319) (lf 100617059377319)) (node (lf 7852171285) (lf 8658034801) (lf 7852171285) (lf 7852171285))) (node (node (lf 11476787339) (lf 12322848423588720623686) (lf 3375473) (lf 11476787339)) (node (lf 7895918115861830975622) (lf 14564384981) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879653513) (lf 13577380161132188991536) (lf 11879653513) (lf 11879653513)) (node (lf 101167352037526) (lf 3440927) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43433863667727) (lf 132505178595529) (lf 3416479) (lf 43433863667727)) (node (lf 85772310036618) (lf 14832803997) (lf 85772310036618) (lf 85772310036618)) (node (lf 1360113478899417102) (lf 134155586912434) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 499765) (lf 3277107) (lf 499765) (lf 499765))) (node (node (lf 9731956873) (lf 14295916691) (lf 1753174) (lf 9731956873)) (node (lf 1302681) (lf 13208400238713586335782) (lf 1302681) (lf 1302681)) (node (lf 132503030849705) (lf 136905641238745) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211393151111) (lf 3178821) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 10134610055) (lf 13826089098) (lf 3260771) (lf 10134610055)) (node (lf 100615582834835) (lf 119311441748167) (lf 100615582834835) (lf 100615582834835)) (node (lf 127005875364007) (lf 7315677227) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622741) (lf 3326211) (lf 12416622741) (lf 12416622741))) (node (node (lf 13624500363) (lf 114912858300615) (lf 3482023) (lf 13624500363)) (node (lf 12416393365) (lf 14564384921) (lf 12416393365) (lf 12416393365)) (node (lf 385067) (lf 132506990739664) (lf 385067) (lf 385067)) (node (lf 101717107974297) (lf 3178789) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 113809185431687) (lf 14027432081) (lf 3473791) (lf 113809185431687)) (node (lf 8117414155484147122316) (lf 778319) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 16712114357) (lf 96768768688270) (lf 96768768688270)) (node (lf 1679561) (lf 3408183) (lf 1679561) (lf 1679561))) (node (node (lf 5570224147) (lf 6241820755) (lf 126458199326806) (lf 5570224147)) (node (lf 1253521) (lf 127558852821190) (lf 1253521) (lf 1253521)) (node (lf 797232803100295312) (lf 136905573990584) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1035941177416278150) (lf 3490127) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 13355901063) (lf 15906480331) (lf 3457383) (lf 13355901063)) (node (lf 118209782161559) (lf 118761685926086) (lf 118209782161559) (lf 118209782161559)) (node (lf 1035923583082487942) (lf 199018852991018) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11437512781245968597014) (lf 3514795) (lf 11437512781245968597014) (lf 11437512781245968597014))) (node (node (lf 1171471) (lf 114363102478478) (lf 3375481) (lf 1171471)) (node (lf 2080612379) (lf 16711885001) (lf 2080612379) (lf 2080612379)) (node (lf 7315234829) (lf 2007267) (lf 7315234829) (lf 7315234829)) (node (lf 136901614280857) (lf 3211559) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 113810124955787) (lf 132505178546321) (lf 1179664) (lf 113810124955787)) (node (lf 1288081172555055118) (lf 6375989279) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 26941189365777) (lf 8121147447) (lf 26941189365777) (lf 26941189365777)) (node (lf 1630279) (lf 3522871) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 14832804051) (lf 12013723795) (lf 12013723795)) (node (lf 1482921) (lf 1908841) (lf 1482921) (lf 1482921)) (node (lf 3691405331) (lf 1711438234930348092) (lf 3691405331) (lf 3691405331)) (node (lf 15638012103) (lf 3424599) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1204359) (lf 5302231115) (lf 3391835) (lf 1204359)) (node (lf 810733705035423890) (lf 1761367) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 30239724199943) (lf 136904835915977) (lf 30239724199943) (lf 30239724199943)) (node (lf 100067639189650) (lf 210015311806558) (lf 100067639189650) (lf 100067639189650))) (node (node (lf 9597722763) (lf 8707854109071898132620) (lf 3506539) (lf 9597722763)) (node (lf 118208171532423) (lf 1777753) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416524455) (lf 132507057627309) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135846) (lf 3522845) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 43432789794827) (lf 14027448525) (lf 3219847) (lf 43432789794827)) (node (lf 253979) (lf 1558297153620230170) (lf 253979) (lf 253979)) (node (lf 15906250925) (lf 1859795) (lf 15906250925) (lf 15906250925)) (node (lf 172627352502298) (lf 3506479) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 113811198828687) (lf 1522263958689046546) (lf 1425454) (lf 113811198828687)) (node (lf 87421510402190) (lf 23757373539) (lf 87421510402190) (lf 87421510402190)) (node (lf 97318524526737) (lf 113643749955258445950943288) (lf 97318524526737) (lf 97318524526737)) (node (lf 127007486189767) (lf 3522875) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 1543626759) (lf 113813212455051) (lf 3318163) (lf 1543626759)) (node (lf 47832447000599) (lf 103367511432038939215151126) (lf 47832447000599) (lf 47832447000599)) (node (lf 100616656707719) (lf 1080992019110232232) (lf 100616656707719) (lf 100616656707719)) (node (lf 12416622771) (lf 3162371) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624270987) (lf 12322848423588720623630) (lf 3408241) (lf 13624270987)) (node (lf 7896026202252887867526) (lf 136903762043093) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15637815465) (lf 13577380161132188794928) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 3473695) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96216999387275) (lf 16174948559) (lf 3359103) (lf 96216999387275)) (node (lf 86871821664394) (lf 14832738461) (lf 86871821664394) (lf 86871821664394)) (node (lf 1360113478899384334) (lf 2007157) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 499757) (lf 3309875) (lf 499757) (lf 499757))) (node (node (lf 11879456911) (lf 14430134419) (lf 1884262) (lf 11879456911)) (node (lf 1302673) (lf 13208400238713586106406) (lf 1302673) (lf 1302673)) (node (lf 132503030849681) (lf 136904835801273) (lf 132503030849681) (lf 132503030849681)) (node (lf 127007486173319) (lf 3293509) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 11208351879) (lf 7315496973) (lf 3309923) (lf 11208351879)) (node (lf 118207768879251) (lf 119311441748119) (lf 118207768879251) (lf 118207768879251)) (node (lf 127005338427527) (lf 7315480619) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 3416479) (lf 16443187381) (lf 16443187381))) (node (node (lf 7453250302387237781643) (lf 113813078204559) (lf 3277173) (lf 7453250302387237781643)) (node (lf 12416393353) (lf 136903762043081) (lf 12416393353) (lf 12416393353)) (node (lf 96218878664843) (lf 132506990739632) (lf 96218878664843) (lf 96218878664843)) (node (lf 136901614297269) (lf 3195173) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113810124972175) (lf 132505178579089) (lf 3506559) (lf 113810124972175)) (node (lf 1302559) (lf 778271) (lf 1302559) (lf 1302559)) (node (lf 96768768655502) (lf 136355885252788) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745097) (lf 3424567) (lf 1745097) (lf 1745097))) (node (node (lf 10134659219) (lf 7852499029) (lf 136353804124246) (lf 10134659219)) (node (lf 86871888822416) (lf 127558852821158) (lf 86871888822416) (lf 86871888822416)) (node (lf 1080961228892078224) (lf 136904768684216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1035945575462789254) (lf 3539279) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 13356032135) (lf 14832771277) (lf 3506535) (lf 13356032135)) (node (lf 100615985488019) (lf 972895731106496662) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035927981128999046) (lf 199018181902378) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11437512780695877238806) (lf 3547567) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 25840603766799) (lf 114363102445710) (lf 3408249) (lf 25840603766799)) (node (lf 1946378259) (lf 16711884953) (lf 1946378259) (lf 1946378259)) (node (lf 11879686315) (lf 2007251) (lf 11879686315) (lf 11879686315)) (node (lf 833265998702641304) (lf 3359023) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 113811198697611) (lf 16174948497) (lf 1245208) (lf 113811198697611)) (node (lf 1288081172555022350) (lf 1810649) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 62125695688749) (lf 7986798679) (lf 62125695688749) (lf 62125695688749)) (node (lf 56630687899719) (lf 3359035) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14161207443) (lf 16443416787) (lf 14161207443) (lf 14161207443)) (node (lf 1482925) (lf 66528037642343) (lf 1482925) (lf 1482925)) (node (lf 1378131176279400466) (lf 1711438234393477180) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14564335817) (lf 3473751) (lf 14564335817) (lf 14564335817))))))
set_option maxRecDepth 65536 in
private def p2399983 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ee22e816508cd 0x8f223ec1ff03b5 0x53223fc24103f2 0x11441d44481807e) (w 0x120e22183c28753 0xe1a1dfc451077d 0x10f2242c3a1089e 0x11441ef448788a2)) (q (w 0x12261cd841c87bf 0x8fa243c48707a5 0x86423e448b802a 0x2a246c23f08fb) (w 0x7940f681db041e 0x1246228842c891f 0xe7c1d9444f889e 0x1256084814a8927))) (q (q (w 0xe1a1dfc3bf0859 0xe7c22c445788ae 0x6a21d9c3b3070e 0xd6c23a44978112) (w 0xd7c23b447586b2 0x37223ac47508f2 0x12341204477818e 0x123609a814c88f3)) (q (w 0x5fc1da84450795 0x2a407343cb81f2 0x7f417983108933 0xd5e0cb83568937) (w 0x127619d8221066d 0x7fe0fc81ff0545 0x61a20cc4910831 0xc0419b4491831e)))) (q (q (q (w 0x128613d847c893f 0xfd21f9c43507e5 0x128e1e383f58822 0xf92202c4510809) (w 0x11341f043e5873a 0xf961f2840a894b 0x8e2253c4050891 0xe6c1e244a983d6)) (q (w 0x32c00480c88957 0x32e12381da8193 0x121c0ce44ad88d6 0xf6e1ce83da890f) (w 0xeb41fec44307f9 0xd8c23444af8522 0x10d422a44b188da 0xf221e2c387078a))) (q (q (w 0x4540d743c9873e 0x12d6226844a8967 0xdd21cec39d0761 0x19c0aa43b18572) (w 0x12e602e800a896f 0x11aa25dc05b01cd 0x19c07344b98972 0xd761ae8472897b)) (q (w 0x11441f844bf88d2 0x1146226840687e3 0xe2423943fb87f6 0x130e1f983ae8983) (w 0x37a241c48307ad 0x32401b44af895e 0x45417c40c98436 0x131e08a8158898b))))) (q (q (q (q (w 0x8fc11e81f7006a 0xc9c19a44c980be 0xece1d980de8997 0x8fa219c39b0865) (w 0x4d40e444cd83de 0xefc19644cf83a2 0x134e095817489a3 0x2a1b5c43d06d5)) (q (w 0x54221ec0a70142 0x11141c744838906 0x135e09a815089ab 0xe3e1c8838f0005) (w 0x10ba1c8c1f903ed 0x7411f442f896a 0x9041c8823c89b3 0x136e09f81388723))) (q (q (w 0xf8426ec44d0781 0x138612681da89bf 0xf9a271c10902a1 0xf7c224439f873e) (w 0xf9e1cd83d887bf 0x55221ac4350849 0xf9c20e44e5824a 0x139e226842087cf)) (q (w 0x138e1cb83c109c5 0x532274c39f0389 0x137421043bf877e 0x13ae12782e289bb) (w 0xdfa276c0630015 0xb4c23644ef8646 0x13ce13782a489e3 0x8dc017800b0146)))) (q (q (q (w 0x79415681da89eb 0x119227bc2a50542 0x13ee07384f985ae 0xd3227ec0a909f1) (w 0xab41ab84ff85d2 0xa9415081eb0566 0x13ec019800b0106 0x13c427e84f50352)) (q (w 0x140616a846a89eb 0x21427d82370549 0xcc27d45038102 0x1194281800b0972) (w 0x8a427e84f505ae 0xa8a27ac4f10a02 0xa8a27ec2b103ca 0x9ec13e82e3046a))) (q (q (w 0x8d627e84f703b6 0x11f416a823f08d5 0x7c15182a504f6 0x13c427a80170036) (w 0x7c00b824108fb 0xc8c19744f58a02 0x106e221841a865f 0xbfc19084d1029d)) (q (w 0xec238822708f6 0x3ec0928129093a 0x3ac16f8467023a 0xf402e806700ae) (w 0x11f4081838301ce 0x11bc27b824709ea 0xb5423582a503d6 0x2a415082b308e6)))))) (q (q (q (q (q (w 0x49c0d4444389e2 0x19c040849d823a 0x8f4054846b0972 0x13dc0f582470886) (w 0x11ac27a847d054a 0x20627880a905aa 0x11f413484ad0479 0x20c25c846b09fa)) (q (w 0x2a416a84f50102 0x7ac120444389e2 0x49c254811c89a3 0x9ac04284ad0352) (w 0x110c07384b900ce 0x13c405484fd0102 0xb5423584f508fa 0x11ac12584ac8103))) (q (q (w 0x110e015823c810b 0x1182040c08109f1 0x121c1b3447d83a2 0x11cc1a781b305fe) (w 0x4a40438377050a 0x11bc08f80fd024e 0x22405081eb08be 0x13dc14e80ed01d6)) (q (w 0x11a408183850706 0x121e27882ad0102 0x121a256c03109c9 0x1194127847105c2) (w 0x91c114808505ae 0x6c00f829e890f 0x13c404282ad090e 0xa040ed429f8452)))) (q (q (q (w 0x121e033823c8503 0x12a4040812109f2 0x8ea27ac4f1053e 0xa7c27a8017003e) (w 0x18c090429f8a02 0x119411e84a9090e 0xb5416b846b010a 0x12e227ac08109e2)) (q (w 0x39a25cc46b00c6 0x2c090811f095a 0x90400f81eb0536 0xb5c23584650972) (w 0x13c427a826b05aa 0x4e2135c29f0102 0x4941358155006a 0x7ac090811f01f6))) (q (q (w 0x140400f808109e2 0x20411b85008103 0x10f4279408184d6 0x2c04082d708ca) (w 0x486278826b005e 0xa72135c06708c9 0xa7e04282ad04d2 0x2042788229047e)) (q (w 0xb5423581210103 0x128625082a28243 0x52c17683150659 0x48400b808085db) (w 0x56423340818a02 0xce409783108243 0xc8c2388315866a 0xe6c212831d0642))))) (q (q (q (q (w 0xf8e0e881c907c6 0xb4c04182a508d9 0xac40ed4425819a 0x4d409042b1855a) (w 0x6b423444ad8266 0x85227ac1b10366 0x12b41f142158066 0x11b415081eb0566)) (q (w 0x33421282d30106 0x2040ea8219042a 0x118401980b9040a 0x1192041c0330426) (w 0x20e04182d701d6 0x594238824f0671 0xc740a5832102b6 0xe5c1cc84210786))) (q (q (w 0x76a10ac3d507ae 0x20c27d43d5857a 0x11b411b84f28107 0x119411484b905a6) (w 0x702041c08305ae 0x20c28041c181f6 0x90413784b88107 0x11ac04182d308da)) (q (w 0xa9416b846505aa 0x76a11bc2d308da 0xcdc23843e384fa 0x3ec0a283230622) (w 0xde419082270076 0xda421f83970896 0xee23983850706 0x6141f084e308d1)))) (q (q (q (w 0x74409a834d0392 0xec1a782e90182 0x119424384670596 0x11ac254846f05ae) (w 0x1184169846d05aa 0x119401e805d0972 0x20c16a846b05ae 0x20422f847309ea)) (q (w 0xa5415882b3047a 0x3ac07680ef054e 0x119411b84fd05c6 0x11b416a846b05ae) (w 0xa8201dc08305a6 0x12e416f822784de 0x11b416b84650076 0x11ac11e82d505a6))) (q (q (w 0x13da01dc08305aa 0x91c042808384d2 0xb54278803b08d6 0x67409a82148077) (w 0xec04483850366 0xf9c0ce42158212 0xdd417e81b105de 0x42410a847306e2)) (q (w 0x123c0ac828308ce 0xe1411e8205006a 0x2a423480890102 0x3bc22e809b08be) (w 0xec21e80a10972 0x11bc0ee82d708ca 0xb8c16a846b03d6 0xf0c20e82ec842b))))))) (q (q (q (q (q (q (w 0xe841cc839b085a 0x6741e983d707b2 0xe141c181b305fe 0x85411f42378212) (w 0x28416a84b908d6 0x85601d82d708ca 0xa64158820f0475 0x12e421e846b042a)) (q (w 0xb5c23280a105aa 0x4c418742158076 0x85211dc37106ea 0xbba141c2d5053e) (w 0xe141c183310832 0xbf41a98370852b 0x4bc1bb4295852a 0x56409b81770256))) (q (q (w 0x42414a429f82ae 0x20414f846708f6 0x59411b429588e2 0x11041a78366846f) (w 0x3ac0438399050a 0xcc407e843105c2 0x56409b815b02ee 0xbfc11b846702ae)) (q (w 0xe0c14a84730366 0xec0448081070a 0x117c16b84650972 0x94422e80850486) (w 0xb54235824f08e2 0x77414d81eb08de 0x85404282ad0506 0x10f4050809b08d2)))) (q (q (q (w 0xb5c23584650152 0xc7201dc03b05aa 0xec2784081886a 0x21612580ca8077) (w 0x8e204dc0670481 0x12740d740cb849e 0xc26a83ec81fb 0x9640ed41b383a6)) (q (w 0x8de0fd81f2842b 0x92e1b8813106e9 0xa0e16d808d01b5 0x114a14ac44d0755) (w 0xb061c382c108a2 0x81e103820d0365 0xca2106c2b30541 0xc0419d42ed8446))) (q (q (w 0xda606380da86cf 0xda414ac295080d 0x6ca1bcc0c7058a 0xf520d9c26504c6) (w 0x94c10a42638576 0x82c05e82c4842b 0xcd40a382ec84a7 0x7ac15242ed8676)) (q (w 0xe0e2728158854b 0x10021c2c0330885 0xbda0cdc19b07b6 0x472182c111060a) (w 0x114c1c34397824a 0xdee224837a8733 0x11621cdc4110801 0xe1c0e583a1873e))))) (q (q (q (q (w 0xf4e1f583dc8787 0xf5614e801d0541 0xf5e11e80190471 0xf561ea81f50539) (w 0xf5e11c83d703ed 0xb8a11dc2b30475 0x31c1e143d98566 0xf7604980da87b7)) (q (w 0xf86111822105c5 0x6b21f3c44f070d 0x7c0f943ed8256 0xdc2200c2f505ee) (w 0x5c11f44078602 0x107606381ca8833 0xf520e9c3ef03a5 0x104420543ef8566))) (q (q (w 0x71c1d083868817 0xe860f0822c838f 0xcd2208c1eb0539 0x10406e44218602) (w 0xda616b8368884b 0xa7a064c2cf0191 0xe4c001429f80b6 0xe1ca80028727)) (q (w 0x3e21cac3b501f1 0xee407c43b5876e 0x3e61dd80f8876f 0xe1a1dcc459070d) (w 0xfac1d3438788aa 0xeee2228412874f 0x10521dac4470769 0x10ac1db43eb8856)))) (q (q (q (w 0xe4e2078392876f 0xf420e9c40f03a5 0xfa400143d187d2 0xfa6094849a8007) (w 0xde21eec2db07b9 0x894064437985ae 0x89600284c88193 0xcea1d0c20b0741)) (q (w 0xca40a380fb0622 0x103e24983688623 0xce21d9c2d70765 0x2f41ee44138446) (w 0x105626180dc87bb 0x8fc11c802f0425 0xcec0a383288857 0x129c1624431866a))) (q (q (w 0x74416580c106fe 0x11061a98406887f 0x94a221c4510731 0x1fc13842538596) (w 0x111e08182f8888b 0x33220ac415045d 0x91420a444b800e 0xf7c0e444158082)) (q (w 0x27c0d4444d86fe 0xc04176444f830a 0x115615d844088a7 0x116622b839d01b5) (w 0xbc00281f7047d 0x125a247c213005f 0xf9c195449782f2 0x2f416582c28657)))))) (q (q (q (q (q (w 0xb0610582c087cf 0xc0e0f4830305e9 0xbda0f4c1e905e9 0xa8a24dc2fb03fa) (w 0x46a0f8c0a703e2 0x127617b82f5003e 0x76a253c30b03b5 0x7a2157c2b7055e)) (q (w 0x7ec20041e9860e 0x6dc1ba42b785ea 0xc240dc83768803 0x86410d83d88953) (w 0x10061aa8400895b 0xf5a261c30b0861 0xa8a0fdc23903f6 0x902245c1ed0916))) (q (q (w 0xb411e44c980a2 0x138e05182a489ab 0x74e0e9843906a1 0xa82140c21b0501) (w 0xcd221cc26f0146 0x92427044e5843a 0x76c12684c289c3 0x13c6095833a8987)) (q (w 0xc42279c09306d1 0x13942184311843a 0xc46188831489cb 0x75421581fd0861) (w 0x86c1f14315849a 0xc240dc837287c7 0xf961f281c88613 0x98a27ac39f0391)))) (q (q (q (w 0x30416144f7848e 0x6c03f800a89f3 0x7b60f682a289f7 0xb3616782cd03b5) (w 0x14c0ab450185c6 0x140e0b7815480a7 0x902282c16902a9 0x93c11e450780be)) (q (w 0x142e13d82708a13 0x14360ab84db02b1 0x12ba287c13902a5 0x9ec22244af811a) (w 0x111610c821284f7 0xfee16383fb0519 0x37208fc129023d 0x144e05e851185ae))) (q (q (w 0x13ba28ac10302b1 0xf7e0e884cf07be 0x133e14e84fb0545 0xefe1978135077d) (w 0x8fa03ec07d0015 0x26e04d8445888a 0x6b2250c4a1047d 0x4a408d44fb822a)) (q (w 0x72208dc2f505f6 0x137418e412989be 0x46e0f5811a85eb 0xa920a5c3c90295) (w 0x12860f584d10942 0x137600b801905f5 0x137e052809f0015 0x145e0028009015d))))) (q (q (q (q (w 0x1f226fc4df01cd 0x14660d681a7014a 0x93421881fd047d 0x146e18082f6849b) (w 0x14760bd81cd0389 0x7da28fc21b0425 0x91419841fd83fa 0x13a627483b88663)) (q (w 0x1486235804d08c9 0xca2291c0610015 0xca619b833b0442 0x7ca19bc05b0a45) (w 0x78423641f38936 0x49c0a9452388de 0x9f413845258256 0x10fe105843e84fb))) (q (q (w 0x6ba293c2150675 0x6407345298226 0x75c16840a7814e 0x45c0ab452b83aa) (w 0x96c0ed452d89ba 0x6c0ab425584aa 0xb409c401b802a 0x49c07d852502ae)) (q (w 0xbfc196425b8256 0x13c618684f0865b 0xb12292c21505c5 0x9740ed452f8416) (w 0xe2c191832a84bb 0x14c609a831a8657 0x14ce12880590479 0xf5c0fb821b0855)))) (q (q (q (w 0x133e00f84ce8857 0x804187833302a9 0x55c01681528403 0x7f4100823e805b) (w 0x8060ea824c83fb 0x7560ea821308fd 0x9ea126c30d0651 0xe2c197427b852e)) (q (w 0xc3e1c584ee852f 0xe82197c0ab0a51 0xb5c1f3433385aa 0xf9e16e84248743) (w 0x11da129c2d504a5 0xe2c1ef442585ae 0x3ee07d824c87bf 0xfea126c2dd0829))) (q (q (w 0xb6c25742dd85a6 0xb0616a82c085b7 0xefa04dc0670135 0xe0c0fe43bf8716) (w 0xe0e002844a83fb 0x47e00f82f3023d 0x13721fdc1e105dd 0x540d644158692)) (q (w 0x11de07584608897 0x12be04f8185035d 0x4dc0054337866e 0x13760c081850202) (w 0x7da277c3230635 0x26e04d81d583aa 0xc4e17b849b0625 0x126e17e81dd0989)))))))) (q (q (q (q (q (q (q (w 0x6ca294c1dd05f1 0x44c00541b383be 0x17c00541df8a32 0x7cc17d453580ca) (w 0x14de216829683e7 0xc7a29cc20b058d 0x2740d4453b8416 0xac616782b08a7b)) (q (w 0xb3e187842f052d 0x112a0d6c01d0359 0x28c0d44017802e 0x112e08a81a6885f) (w 0x14fe0db81b90201 0xbd609a82f50919 0xde224ec3010939 0x1426743798416))) (q (q (w 0x534251822e899f 0x52e0a583b8829b 0x5fc1a883d10875 0x11ec238418b8316) (w 0x10ee191853087a3 0x70223dc1e10461 0xf9416241c181fe 0x105e20b82e687cb)) (q (w 0x14320aac05f02a9 0x3141c744a380ca 0xe3e1808372818b 0xee22a0c2bf06e9) (w 0xc5c16244f589ea 0x115410a431786fe 0x151604282e28a87 0x67a2a3c22303b5)))) (q (q (q (w 0x31206cc15101b2 0x414061c3950186 0x147406c81cf020e 0xf4c1e483c3038a) (w 0x13a2062c3b9073e 0x1141c940d9826a 0xc9c25340458092 0x972024c3390676)) (q (w 0x1f2082c04904ae 0x13ec0d3802d0036 0xb4287407d822a 0x6440c981a6820f) (w 0x64e1a481ae8323 0x12320e2c04d0849 0x562094c1350252 0x40c29441cf80ca))) (q (q (w 0x11ac021845c84af 0xe4e249851284bb 0xdda253c0c708b1 0x1c06744e98602) (w 0x120c0cf450f800a 0xfee08483fa833f 0xf6a0dec1bd0201 0xa421edc179026a)) (q (w 0x6ce1af828f0366 0x40220ec1350839 0xe4c2064483827e 0x2ac005425384a6) (w 0xa8a28ec0a30727 0x12141b5452983d6 0x15260f5847886d7 0x8de00e8299046d))))) (q (q (q (q (w 0xbda14cc01f0239 0xd24088c111025e 0x153602e84a08a97 0xf4202ec05d01cd) (w 0xb6423d43d18292 0xcb61c6832c85b3 0x14ba0d9c2d30365 0xd7c1fd42d385aa)) (q (w 0x4160b8810485ab 0x4020b8c2d707b5 0x9141df41418282 0xe3606083de85af) (w 0x69a1dfc0bb0505 0x6ba1edc1150692 0x4540ab801b082a 0xb5e0b282d68037))) (q (q (w 0x42a1fdc3c90919 0xed41e583bd0002 0x54409d81890246 0x4d4246841d0392) (w 0xeac1d784a50956 0x9bc2714001818e 0x13400081c48217 0x48e086802c809b)) (q (w 0x11aa09dc185085d 0xd426a41c58a72 0xef60278502876b 0x11aa091c16d0245) (w 0xac1c843cb8a46 0x111412040338066 0x334075850e882b 0x128a20ec007000a)))) (q (q (q (w 0x107426f442f8226 0x21411c441d80c6 0x14602880f6888b 0x21223dc3530475) (w 0xd5a041c2470106 0x4ec1a682b3055a 0xd5e06a80f68277 0xa8c1a582f3035d)) (q (w 0x10c16b42f38542 0x3941a382a485af 0x2860508226854b 0xcec101812d0045) (w 0xdd4248834c825b 0xada113c35304d2 0x49407d44918602 0x3ee24e830105ee))) (q (q (w 0xacc220826907dd 0x84e109824087df 0x119a24ec06301cd 0x4d425f84a3898e) (w 0x82c1c483e50582 0x1184235847303a2 0xec15082610592 0x11841ef84708583)) (q (w 0xbcc08f829f08ce 0x7d4160840706e2 0xcfc06680050062 0x14ac15082a304de) (w 0x3ac07780e301c2 0x2a066c0b90592 0xa8c073826f0032 0x386066843d0542)))))) (q (q (q (q (q (w 0xb4a071c21b0421 0x12fc1c480c10886 0xec239846108d6 0x84616480a9023f) (w 0xf0422884f908c1 0xbb408183d1029e 0x119c08f82f3035e 0x9841a581f5007a)) (q (w 0xa8415180e70976 0x3bc00282c90422 0x53e01d82e10a56 0xe9c01b803901a5) (w 0xb4c1f2840d0266 0x11ac06081d10416 0x33407182c908c2 0x11c201bc03b01c2))) (q (q (w 0x7d42038461071a 0xa841518467067e 0xb2401b80e500b6 0x3840a7852b000a) (w 0x47a01bc0eb019a 0x109423240398592 0x148424683c7073a 0x5bc0de80f6819b)) (q (w 0x56c066846702d2 0xf8419f833906ea 0x114c18682d107aa 0xdc176803907de) (w 0x10fa01cc2e10a56 0x118423583230716 0x118a066c03b08e2 0x11440e481d105a6)))) (q (q (q (w 0x31c1b483ab094a 0xe601c80cc81c3 0x6ba071c04108b5 0xa84151834b07d2) (w 0xd2c26781ae823f 0x10e41c982a10016 0x6f609a8466829f 0x4cc0de83bd01ed)) (q (w 0x22404e846501c2 0x3da070c14f023e 0x4041518105013a 0x114c200830d03ea) (w 0xb84176800507de 0xb8429582ed01c2 0xb2401b8039029e 0xec2534039819a))) (q (q (w 0xec06382c281c3 0x124c1f3845c823f 0xa84130811f081a 0x11ac06383790112) (w 0xe416480f308ca 0xf9201bc2df006e 0xe601d80c103a2 0xd54203411f8416)) (q (w 0x6f614a82d2829f 0x4241b083c502a1 0x87c20941518076 0x11cc1ac846e8423) (w 0x87e0dd853c8437 0x8ca14fc38b08e1 0x11ac22e820b0086 0x45c02942c18076))))) (q (q (q (q (w 0xec0de80dc80a7 0x45e13d81a881bb 0x6bc19780a30015 0x36e01d80da8147) (w 0xa3206fc03b01bd 0xec16241a98076 0x9ee01d82c2837b 0xa4a146c03b0521)) (q (w 0xec14742918076 0xa4e01d82c6851f 0x8c2117c03b045d 0xec11642318076) (w 0x8ce01d8232845b 0xee2161c03b0909 0xec1cc42c58076 0xb7e01d8456858f))) (q (q (w 0xf0a179c03b070d 0xec22c432f8076 0xcae01d832a867f 0x71a0a6c03b0299) (w 0xec18b41c78076 0x36601d80d8862f 0x52a062c03b0189 0xec27a414b8076)) (q (w 0xdae01d836a86b3 0x123a01dc03b0389 0x93c19c83d7043a 0x103424980da838b) (w 0x12b411a81bd0112 0xe6c14641bd840a 0xe040cd828e843b 0x66c047845e8337)))) (q (q (q (w 0xd320cdc46d08d2 0x70c0404117822e 0x6a416e819b07fe 0x63c0db834d04c2) (w 0x51c09583210202 0x6c41b78527066a 0x11b415f82a70702 0xe2040c2150566)) (q (w 0x4cc23080398596 0x119c081815901d6 0xb541778465007a 0xfcc24484f30466) (w 0xa3420183ff0926 0xfda0cdc381011e 0x119c160804307f6 0x12422e815b02d2))) (q (q (w 0x45c0c08101020a 0xbf4186819b08d2 0xf2c105808106e6 0xacc23682a708d6) (w 0xba415f845f042a 0x7c0d6408188de 0x6140058017047e 0x4d424a4017822e)) (q (w 0x73c20184670792 0x7740fb801f051a 0x3fc0ba401f8702 0x3fe0038065030e) (w 0x119c09a8109033d 0x2c0c1810102d2 0x11a41c0817901fe 0x9ac23340ff807a))))))) (q (q (q (q (q (q (w 0xf24249848d09e6 0xd34130828f0806 0x8fc01e806f01fe 0x5c234808f003e) (w 0x56c26d830d06de 0x7ec0e2802f09ca 0xe04174846f0102 0xacc23682bd054e)) (q (w 0x5e15f845f042a 0xb6c0ba848708c9 0x8f40ee803d00de 0xa3200fc3810472) (w 0xf4c1fe819d04ae 0xb9418c84290846 0x7c23584910416 0x4040db8469011e))) (q (q (w 0x6c40958321064e 0xe3c210852709ca 0xe0422f80170602 0xacc23682bf054e) (w 0xbd200bc263042a 0xc84235820b0086 0xcd4233845d03f6 0x8540b6817309ca)) (q (w 0x7e194815b0202 0x10e10a84cb04c5 0x7c17b81250201 0xacc19e80430652) (w 0x149400b836d06aa 0x11a40dd845e802f 0xb8a00fc093011a 0x38a021c0170576)))) (q (q (q (w 0x100c24980df07ba 0x2d414282610522 0x100a037c38101ee 0xa141308291081e) (w 0x1bc07881bf032a 0x11940f0838108d2 0xaa4008820680df 0xbbc16c822d04ca)) (q (w 0x106c1f98291051a 0xda41d683af07fa 0x7c03781bb08be 0x92c139838108ca) (w 0xd4c1b882fd06ea 0x21a008c2bb03c2 0x7e142834d00f2 0xcca037c3f30665))) (q (q (w 0x40c177841f07ea 0xffc1488089035e 0x7c130834b00de 0xbf41c0840105d2) (w 0x11bc0f0835306e2 0x7e15d80ed01d6 0x984148806f07fd 0x6fc0478195050a)) (q (w 0x3b422f801f08d2 0xdd412583810022 0x11bc0f0825f0486 0x10c236846b08aa) (w 0x75c27583ef06a6 0x151a008c0170576 0x5e1b8833506a6 0x47c10283d708d5))))) (q (q (q (q (w 0x1428f401f8072 0x145201cc42b07ae 0x122411982ef007a 0x82c169840907e6) (w 0x4cc09a84670796 0xe0423080c1003e 0xe400fc46b08de 0xb3400b845305fa)) (q (w 0xbb201cc0110592 0xe600880390616 0x7ec19a82fd003d 0xaf414082c9059a) (w 0x4413182230842 0x794096401f8072 0xb3407980f10616 0xf8c14e40398566))) (q (q (w 0xba411340438196 0x6f2037c0a10152 0xb440378465017a 0x2a037c4ad046a) (w 0x14cc02f80f7012e 0x274028800a80f3 0x119c08484690872 0xbbc13082a100f2)) (q (w 0xeb4228841b04f6 0x119405e85130756 0x14601e84610702 0x8f402880a10971) (w 0x1184037848b0452 0xc0402181dd08de 0xe4295801705fa 0x7c15980370916)))) (q (q (q (w 0x4417080110592 0x5e02080de8023 0x53200fc49301bd 0x7b201cc20b026a) (w 0x2405640438156 0x51c1b34051800a 0x124c162406f8842 0x20602d850480f3)) (q (w 0x1202043c135065d 0xb2c23b409782ca 0x2d6127806e8157 0x1442065c2950525) (w 0x1302071c3f70926 0x4a2008c29f0022 0x13c41bb40f7807a 0x117c047846881ff))) (q (q (w 0x38e071822e811f 0xfcc1718243045d 0x144406e83af0592 0x1410940dd8416) (w 0x42614580da820b 0xbca094c2f106e1 0xb0c1bd412d886a 0xf320a3c3230716)) (q (w 0xdc1ec414d87d6 0x4c05b802282cb 0xbe411f812700da 0xc1c0f383770406) (w 0x441634013857a 0x1b6096831e8047 0x40205bc08b01c1 0x4416f412782d2)))))) (q (q (q (q (q (w 0xeca0b9c21d025b 0x1e421241838112 0x2f408483a080f3 0x2ca084c4050752) (w 0xa9c22f808d0042 0xe3c20381b10376 0x10dc1db832308e2 0x6341a7835103a6)) (q (w 0xdf409e821704f2 0x4406980d106fe 0x74405e84730596 0x4241d183a50892) (w 0xd8c234846508de 0x1082010c35b06be 0xc8c23880b38a86 0xa2c14940bd8642))) (q (q (w 0x11ca068c40b01b6 0xd7c237835b017a 0x109c24980d0817b 0x1442068c31d0852) (w 0x1172069c0c70002 0x34c01f80db81e6 0x5da084c36306be 0x89427b824f0952)) (q (w 0x82c235853308fe 0x4cc09b803501a2 0xa1c263850d02ae 0x11a408a835b08e6) (w 0x3461af846f06c6 0x734173814d02fd 0xd8c0e481cb09de 0x4c166413d86be)))) (q (q (q (w 0x51414b80d50486 0x4cc0a9815b0286 0x40405a8471027a 0x1dc03d81b9036e) (w 0x1c40c284b3034e 0x11cc032805f0016 0xd8c234811506b6 0x8ca009c35f08de)) (q (w 0x11ac01d820b0512 0x139c21983f30026 0xeac1d784a508a2 0x119c068803d0a22) (w 0x119405e80c70212 0x1ba009c02108c2 0x91411840718a86 0x6dc1aa838e80ef))) (q (q (w 0xd5408b840080f7 0x11ba05ec1b70302 0x1401940d186be 0x40408681068067) (w 0x90410c823e820f 0x47414c84188213 0xcfc24b81c6821b 0x476186833a822f)) (q (w 0x20209ec10f0219 0xb2c08f4081826e 0xbe01783d6823f 0x26a0a1c1d708f5) (w 0x440b8409b80ce 0x5361a0829c828b 0x33a0b8c12507d9 0x24034402b8056))))) (q (q (q (q (w 0x103c21440cf800e 0x11740208078830f 0x636232801108d6 0x9e013802b01a9) (w 0xed2015c16d024d 0x77410e40d5849e 0x66e1318376824f 0x4ea08ec16d0239)) (q (w 0x614137810b05d2 0x12d4011410b8872 0x67e0dd85408277 0xd620d3c20b045d) (w 0x8841b341a9826a 0xe1402e41ad893e 0x6f60da810080bb 0x9440dfc24f07a1))) (q (q (w 0x4640c982fa8387 0x5420a419383de 0xd7c23781ef0326 0x11920c9c00b08da) (w 0x21c05c849d028a 0x5e4008850d08ce 0x94411f801d035e 0x44c09e414580aa)) (q (w 0x15412884cd028a 0x2e40bc808680ab 0x44e052849d035e 0x156005819300a9) (w 0x44a09ec42f08cd 0x440c141138022 0x21c0e680c2828b 0x5740d7817901b2)))) (q (q (q (w 0xfc2468161028a 0x12ac006811308ca 0x432006c01105e6 0x464087814b037e) (w 0x52409a800d0206 0x2c09e845d0022 0x14003819300aa 0x36002842e800f)) (q (w 0x1e00382b30085 0x11b2021c01509b1 0x9d4133405581a2 0xbdc09883128187) (w 0x12540228416821b 0xb9a087c135091a 0x3e41dd804502a2 0x43c0af8163072a))) (q (q (w 0xf6207cc1350876 0xacc1ae410f8486 0xc0a089c36308da 0x10c40ed81f9029a) (w 0x6b41578441080e 0xcf407d41198602 0x53c095810102d2 0x46415984e9080e)) (q (w 0xd740cc836308da 0x42608481da8233 0x46409ec36108dd 0x3fe18680fe8233) (w 0x85412c826907a9 0xa942a441458566 0x9a40f581088297 0x3ac06641098822))))))))) (q (q (q (q (q (q (q (w 0x46402d8109029b 0x4f41b1846d03d2 0x284005811306ba 0x11b409e811303e2) (w 0x4a414e40a186c6 0xd740508347067a 0xd8c2368113027a 0x2c030850c8143)) (q (w 0x44e0c784b28213 0x4a6097812505f1 0x54c296813109b9 0x7020a8c11500fa) (w 0x25609c800b012a 0x11b400880130765 0x61425980890216 0x1194032805f0016))) (q (q (w 0xa32009c46700ce 0x94c230405f8936 0x6d40288037004e 0x5a40808191032a) (w 0x11940678069005a 0x542013c01508d6 0x12cc0c7802b0692 0xcdc0098131004e)) (q (w 0x1492013c467022a 0x8dc14d8037050a 0x6540da84b300a2 0x5a40808181032e) (w 0x640348123005a 0x45419b8027098a 0xaa00cc01308ce 0x9e225807d0302)))) (q (q (q (w 0x2a00cc4670032 0x119c08a802d0036 0x10b41f881a68037 0x91400882fd0662) (w 0x14da015c45d08e2 0x13140ee807707e2 0x914233815b0056 0x4c235801908e2)) (q (w 0xcdc067801b08ba 0x4e0098467022a 0x66088812b07b5 0x55c263813f02ee) (w 0x6e23381150026 0xae24c803706ad 0xd6c172820b00d9 0x11ac015846d03e6))) (q (q (w 0x14018802901aa 0x6540c881330022 0x9c0da807b08e6 0x4fc00d816d0202) (w 0x4540098157098e 0x454009850d08ce 0x104235401388ce 0x9e01e850c8037)) (q (w 0x1372014c12b0379 0x2b4014844b0a96 0x240028157027e 0xf42638115004e) (w 0xb7a004c4670026 0x137409784c5024e 0x55c26380110896 0xa32015c467022a))))) (q (q (q (q (w 0xb941cd806d0456 0x35423581f305be 0xaac015812b02ee 0x224004809908be) (w 0x55c09f81330022 0x131c08a8027000a 0xd6c2338013007a 0x5c426e400988da)) (q (w 0x4540ab84c70966 0x1ec0bb402b88ce 0x2423980190202 0x4fc01380050056) (w 0x4c01e8157098e 0x6a004c467022a 0x2a4262846503d6 0xf40ab8171025e))) (q (q (w 0x1042324019822a 0x28c06a80a908d6 0x4040bb81810966 0x55c09f80090032) (w 0x1174009803d098e 0x14ea004c467022a 0xd4268846b030e 0x119402784c70266)) (q (w 0x12cc04480a90a3a 0x6dc08a810d05ca 0x5ac08081810896 0x24233816f02ce) (w 0xdac1cd805e8027 0x11b4155835b05be 0x6dc22f84730026 0x112c04481b10052)))) (q (q (q (w 0x5ac08081810966 0x24233801102ce 0xc6c00f84288027 0x50424f84710646) (w 0x4cc03e8095036e 0x22419b8465007a 0x28c0f982e50966 0x54c016800b030a)) (q (w 0x14c08a815700b2 0x96c23380090026 0x26233801300fa 0x5ca000c00101bd) (w 0x1182009c2ab06b6 0xf4424640198182 0x7e09a80c48037 0x10d40bd817d01f1))) (q (q (w 0xb14179801f0792 0x9e045845e803f 0x402014c3450541 0xb6037802b829e) (w 0xb12018c0110585 0x4419f404f8022 0x14e008831680a3 0xd6202cc01101b1)) (q (w 0x44070405f8022 0x1a600880b680cb 0x21a036c011022d 0x44226406f8022) (w 0x1e6008807880ef 0x7a03ec0110351 0xae401440118022 0x6ec1d8821f013a)))))) (q (q (q (q (q (w 0xa608a84ae803f 0xb2c0e880530391 0x21e23b80538182 0x8c224840b094a) (w 0x1182045c031025a 0xd425b409580a6 0x11ac08f8460813b 0x1ec17480bc8147)) (q (w 0x2f609b8154816f 0xae0b681690055 0x1112060c13b061d 0x31c06540c584d2) (w 0x81413080cb86d2 0x3160448465018a 0x5413881d90425 0x33e062807f0016))) (q (q (w 0x98404482050195 0xd7c00040cb88ca 0x141c233803f025a 0x6641b4845d073a) (w 0x31406584c908da 0x60448465019e 0x11cc063835b00a1 0x9c413f819f08da)) (q (w 0x7405684650112 0x6000829b00fe 0x2c400a801d0209 0x1fc13881d90002) (w 0x414d80c48003 0x39428b82128003 0x9a4000824701da 0x3b4057801d010a)))) (q (q (q (w 0x214134800100fe 0x1fc07680ae802b 0xa6c072823e803b 0x72056c0150002) (w 0x5400080ad0086 0x1fc13e82e2802b 0x142c00080150152 0x400a80a900fe)) (q (w 0x117c0098472803b 0x11f405582ce8027 0x70c021c47101d6 0x2ae127824308ce) (w 0x10c1c8815b0139 0x2ac00581490012 0x74121824f01ca 0x1fc00a80a50152))) (q (q (w 0x5614e80018002 0x7620880010a51 0x1c408040438566 0x74156847880ff) (w 0x9541ec409d83d6 0x28e09a80a28157 0x93c0a240ad8452 0x17e05d805e815f)) (q (w 0x120a058c11309f5 0x3160ab81590256 0x9a4065c35309fd 0x13f40f28014819f) (w 0x3560b48466802b 0x13ea06cc11d08cd 0x2c608a80b1018a 0x1160bf8045079d))))) (q (q (q (q (w 0x31607a808d08bd 0xf4049809d08d9 0x119a06fc07900ca 0x13400440b18162) (w 0x30a026c2eb0332 0xc01d82d307f2 0x12c02380910126 0x4b403c80650816)) (q (w 0x11ac0268469097e 0xf404e404b818e 0x240cc82eb01a6 0x117407a845e809b) (w 0x1e4032803f011a 0x24026846d06b6 0x37a026c04b08e6 0x12c0268469097e))) (q (q (w 0x13615a846c8097 0x24616682b10029 0x1422006c00d08cd 0x30e12782010622) (w 0xc1fc80c504cd 0xb4c023807504ea 0x35c235818d0076 0x19403c800f018e)) (q (w 0x36a001c12d0816 0xcac230832d00d6 0x11c417f80530646 0x102c1cf80030186) (w 0x13c01e842d0892 0x11cc03c8031025a 0x3e025846f0436 0x1442016c0ff0059)))) (q (q (q (w 0xe740398189008a 0x4b4037807d00a2 0x11605781648077 0x9e01380930099) (w 0x119a023c06108cd 0x5240ba404b82da 0x18608a8466809b 0x119a02dc05b08cd)) (q (w 0x4dc233406780ce 0x1ce0a484d280d7 0x46a03ac14901f9 0x14d423340938292) (w 0x31625e8466815f 0x119a06bc1df08cd 0x7f4233409b8136 0x37e091846681b7))) (q (q (w 0x3ea070c149072d 0x20423340e58292 0x3b608384668103 0x119a07ac44b08cd) (w 0x42423340a18142 0xae015846681f3 0x119a05ec0bd08cd 0x52c00e40298052)) (q (w 0x3c043846481f7 0x13c1cf80310892 0x66425f812d0816 0xc4224809481fb) (w 0x4b4205804f073e 0x119207fc0f1012b 0x3fc043845f00d2 0x13c1cf80310892))))))) (q (q (q (q (q (q (w 0x1172034c12d0816 0x11ac079820b049a 0x119402180c7019a 0x1a405084b1027a) (w 0x21e0cc847101fa 0x1192007c00f08c9 0x4604384710022 0x31c235852101b9)) (q (w 0x11b402182b308ca 0x3c0088363027a 0x10c0a64011810e 0xd8c09e835d08da) (w 0x122008c01100d2 0x1404230404981aa 0xc540288053004e 0xc4224824f018e))) (q (q (w 0x4b4205804f073e 0x11940018011027a 0x4f40454027827a 0x6403e4027804e) (w 0x2b2028c0eb08fa 0x111c0ce406981d6 0xe3c14681b103ba 0xafc2368355011e)) (q (w 0x114c1ec8101054e 0xca410a804b0056 0xc040cc807108aa 0x13c1e9802701fa) (w 0x4408c812d0736 0x14c419080b28057 0x139c01580e505ca 0x440cc81190046)))) (q (q (q (w 0x3b2008c0fd004e 0xf403c4027817a 0x12e00884688057 0xacc048808305c5) (w 0x3c422f828308da 0x194029808908c2 0x322029c465018e 0x151404281db076a)) (q (w 0x42c0a180150016 0x3c025800d0566 0x1e60ea841480cb 0xe7c205844900a5) (w 0x13c09680310926 0xc6007806500aa 0x1192029c10b015d 0xc402980550056))) (q (q (w 0x20c02e402b8096 0xc608580a90016 0x11d2029c14708e1 0x13fc1a780530336) (w 0x36c00081a50346 0xd410780c50242 0xc41c8809b0066 0xac03380eb08fa)) (q (w 0x12c004804b001a 0x361a480f48003 0x37c08080d5004d 0x42c00540278002) (w 0x9b4065402b80f2 0x12406c81008063 0x2dc0c2803109c2 0x2dc013802b015e))))) (q (q (q (q (w 0x40078027800e 0x30c000402b8096 0x4015802700ce 0x2402540018096) (w 0x1ba000c001004f 0xae03a80b902f2 0x39a018c0a90932 0x82418e402b8056)) (q (w 0x9415581b3064a 0x4c005845f03c6 0xac044809f0132 0x11c4007803108da) (w 0xe6c09a847308de 0x86c01184e7025a 0x6a009c04b0002 0x107200dc03d00ae))) (q (q (w 0xf2400d8013000a 0x3c000821b009e 0x40c25740058096 0x30c01e84b909ae) (w 0x8a410d804f0792 0x3c02580050002 0x153427684a0800b 0x2009c0a90216)) (q (w 0x24a00dc00f00a2 0xab403180fb0026 0xd6c236801d013a 0x6c00780050002) (w 0x3cc230400588e6 0x6e01f801388ba 0x400880c70075 0x11f402f8460803b)))) (q (q (q (w 0x4d404b845d01e6 0x8e000804f0792 0xb24048847d00ed 0x15415981430a8a) (w 0x4d401180c70646 0x96002800108e2 0x8c06980210035 0xbac000801108e2)) (q (w 0x94002804308da 0x684150401b88ca 0xd4c1ba80cf04d2 0x3da010c4c3055e) (w 0x11f4063850902b6 0x5428084ad0422 0x15415983d90042 0x14000804b003a))) (q (q (w 0xc2200ec01b049e 0x1ec0808305067a 0x14025801d016a 0x17200dc4650036) (w 0x42c00580210492 0x62a00ec0070152 0x1f402c8277017e 0x8ea010c1470182)) (q (w 0x541068075068a 0x5600382b30152 0x3ac230847d0041 0xd94000801108e2) (w 0x11b4068801b000a 0x14000804b002a 0xdbc28c40158036 0x71427284eb01c2)))))) (q (q (q (q (q (w 0x741eb802f0856 0x93c0258007062a 0x1400d8001002a 0x641658076800f) (w 0x3ac191846108fa 0x6c0008471026a 0x49419e851a802b 0x3bc039804d071e)) (q (w 0x5412780b506ce 0x6c0028001000e 0x31c10580e28003 0x2a002c00108d6) (w 0x1e058804700b6 0x128c035853f0019 0x2e0f980f900b6 0x3a41e8825d0071))) (q (q (w 0x36000846b015a 0x560a180370155 0x11ac22e80410009 0x54087800108ca) (w 0x1192002c001006e 0x11b41af80010006 0xe237800f000a 0xe00180010299)) (q (w 0xf6415181ff03e9 0x1615980370152 0x1405380eb0705 0x11b415980a90546) (w 0xa002c00106be 0x32004c04b0012 0x11ac077845d048a 0x11c4004800f0002)))) (q (q (q (w 0x119429080d2801b 0xbac00480010022 0x5607780098006 0x423582d708b9) (w 0x294054800a8033 0x12c0308029000e 0xc00680190002 0xe2388009002a)) (q (w 0x11f4236835f00d9 0x11840dd80bb003e 0x3c4008846908de 0x3cc0c64007801e) (w 0x97c0b240098002 0x118405d83e708ba 0x124c23580030012 0x260078001009e))) (q (q (w 0x2341df80170025 0x13c249800908da 0x4003845f08d6 0xd7c022846c800f) (w 0xc000846f000e 0x6aa003c465001e 0x4940948343046e 0x1ec29f8101071e)) (q (w 0xb415982b70096 0x115403882150a4e 0x1c00783010002 0x25407580078006) (w 0x1a401340098436 0x1c004800108d6 0x600080a28013 0x2e04080df0201))))) (q (w 0x11ba006c44f01ad 0x3ac0258095000a 0x6e403f8009000e 0x1c05b800b001a) (w 0x4001804b0012 0x701d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2399983 : (runProg 5 (evenMask 217) (s2399983,get4 s2399983 0) p2399983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h31 h32 h55 h57 h80 h96 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u121 := (R (R (R Z4076 u32 32) u57 57) u96 96)
  have u126 := (R u127 (R u125 (R u121 Z3151 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3162 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3163 121) 125) 127)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2399983 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u98 Z1837 98),Z3722,(R u1 Z9 1)⟩,⟨(R u65 Z449 65),(R u98 Z2154 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2678,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u121 Z1265 121),(R u63 Z3233 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z161,(R u98 Z1943 98),Z3803,Z161⟩,⟨Z551,(R (R Z2219 u111 111) u123 123),Z551,Z551⟩,⟨(R Z969 u81 81),Z2753,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1370,Z3341,Z1370,Z1370⟩⟩,⟨⟨Z309,(R (R Z2010 u111 111) u119 119),Z3860,Z309⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R u45 Z2297 45) u61 61),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u82 Z1109 82),(R u121 Z2946 121),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1446 u96 96),Z3538,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z343,Z2064,(R (R Z3946 u32 32) u96 96),Z343⟩,⟨(R u80 Z751 80),(R u112 (R u80 Z2476 80) 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1188,(R u63 Z3036 63),Z1188,Z1188⟩,⟨Z1763,Z3591,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u53 (R u45 Z1860 45) 53),Z3738,(R u65 Z28 65)⟩,⟨Z512,Z2184,Z512,Z512⟩,⟨Z935,Z2682,Z935,Z935⟩,⟨(R u18 Z1293 18),(R u63 (R u62 Z3265 62) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1958,Z3809,(R u65 Z226 65)⟩,⟨Z557,Z2232,Z557,Z557⟩,⟨(R u82 Z1000 82),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3460,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z317,Z2040,Z3873,Z317⟩,⟨(R (R Z667 u93 93) u109 109),Z2329,(R (R Z667 u93 93) u109 109),(R (R Z667 u93 93) u109 109)⟩,⟨Z1129,(R u125 (R u121 Z2956 121) 125),Z1129,Z1129⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3543,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z348,(R u121 Z2093 121),(R (R Z4035 u32 32) u96 96),Z348⟩,⟨(R u80 Z805 80),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1212,Z3094,Z1212,Z1212⟩,⟨Z1780,Z3613,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1899 u97 97) u109 109) u117 117),Z3763,(R u1 Z100 1)⟩,⟨Z524,Z2195,Z524,Z524⟩,⟨Z952,(R Z2697 u114 114),Z952,Z952⟩,⟨(R u82 Z1319 82),Z3318,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1983 u55 55),Z3828,(R u65 Z237 65)⟩,⟨Z564,(R u112 Z2254 112),Z564,Z564⟩,⟨(R u82 Z1011 82),(R Z2884 u55 55),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,Z3465,Z1394,Z1394⟩⟩,⟨⟨Z330,(R u112 Z2046 112),Z3881,Z330⟩,⟨(R Z694 u16 16),(R (R Z2380 u109 109) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2989 u50 50) u57 57),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3561,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z406,(R (R Z2112 u97 97) u109 109),(R (R Z4075 u32 32) u96 96),Z406⟩,⟨(R u112 (R u80 Z816 80) 112),Z2623,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨Z1224,(R (R Z3118 u123 123) u128 128),Z1224,Z1224⟩,⟨Z1792,Z3680,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1932 98),Z3784,(R u65 Z127 65)⟩,⟨Z544,Z2205,Z544,Z544⟩,⟨Z963,(R (R (R u53 Z2721 53) u55 55) u61 61),Z963,Z963⟩,⟨Z1341,Z3333,Z1341,Z1341⟩⟩,⟨⟨Z247,(R (R Z2005 u111 111) u119 119),Z3848,Z247⟩,⟨Z618,Z2259,Z618,Z618⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2909 u119 119) u128 128),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨Z1429,Z3493,Z1429,Z1429⟩⟩,⟨⟨Z336,(R u112 Z2054 112),Z3886,Z336⟩,⟨Z735,(R u63 Z2399 63),Z735,Z735⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z3023 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3577,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z2137 34),Z4156,(R u65 Z440 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2645 u119 119) u123 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R u62 (R Z3198 u61 61) 62),Z1235,Z1235⟩,⟨(R u98 Z1826 98),Z3706,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1850,Z3724,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R u98 Z2160 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z917,Z2679,Z917,Z917⟩,⟨(R u121 Z1271 121),(R u63 Z3235 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1948 98),Z3805,(R Z188 u66 66)⟩,⟨Z554,(R (R Z2221 u111 111) u123 123),Z554,Z554⟩,⟨(R u18 Z971 18),(R u62 (R u53 Z2755 53) 62),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1375,Z3432,Z1375,Z1375⟩⟩,⟨⟨Z310,Z2011,Z3861,Z310⟩,⟨(R u29 Z630 29),(R (R u45 Z2299 45) u61 61),(R u29 Z630 29),(R u29 Z630 29)⟩,⟨(R u82 Z1113 82),(R u121 Z2947 121),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u29 Z1464 29),Z3539,(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨Z344,(R u45 Z2065 45),Z3949,Z344⟩,⟨(R u80 Z752 80),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1189,(R u63 Z3037 63),Z1189,Z1189⟩,⟨Z1766,Z3594,Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u53 (R u45 Z1866 45) 53),Z3739,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z518,Z2186,Z518,Z518⟩,⟨(R Z941 u17 17),Z2690,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u18 Z1297 18),(R u63 (R u62 Z3266 62) 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1971,Z3823,(R u65 Z231 65)⟩,⟨Z558,Z2233,Z558,Z558⟩,⟨(R u82 Z1007 82),(R Z2880 u55 55),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1391 u123 123),Z3462,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z318,(R u112 Z2042 112),Z3874,Z318⟩,⟨(R (R Z668 u93 93) u109 109),(R u62 (R u45 Z2339 45) 62),(R (R Z668 u93 93) u109 109),(R (R Z668 u93 93) u109 109)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u125 (R u121 Z2957 121) 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3553,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z363,Z2094,(R (R Z4067 u32 32) u96 96),Z363⟩,⟨(R u112 (R u80 Z807 80) 112),Z2594,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1214,Z3096,Z1214,Z1214⟩,⟨Z1789,Z3620,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3765,(R u65 Z115 65)⟩,⟨Z531,Z2196,Z531,Z531⟩,⟨Z960,(R Z2699 u114 114),Z960,Z960⟩,⟨(R u82 Z1325 82),Z3325,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1984 u55 55),Z3829,(R u65 Z238 65)⟩,⟨(R Z590 u16 16),(R u112 Z2255 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1023,Z2904,Z1023,Z1023⟩,⟨Z1404,Z3467,Z1404,Z1404⟩⟩,⟨⟨Z332,(R u112 Z2051 112),Z3882,Z332⟩,⟨(R Z695 u16 16),(R u63 (R u45 Z2394 45) 63),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u121 Z2994 121),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3572,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u1 Z420 1),Z2117,(R (R Z4077 u32 32) u96 96),(R u1 Z420 1)⟩,⟨(R u112 (R u80 Z818 80) 112),Z2630,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨Z1227,(R (R Z3119 u123 123) u128 128),Z1227,Z1227⟩,⟨(R Z1794 u97 97),Z3684,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1936 98),Z3787,(R u65 Z128 65)⟩,⟨Z545,Z2211,Z545,Z545⟩,⟨(R Z964 u81 81),(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1364 u31 31),Z3335,(R Z1364 u31 31),(R Z1364 u31 31)⟩⟩,⟨⟨(R Z294 u66 66),(R Z2006 u111 111),Z3849,(R Z294 u66 66)⟩,⟨(R u29 Z621 29),(R u112 Z2261 112),(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u18 Z1087 18),(R (R Z2910 u119 119) u128 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1430,Z3495,Z1430,Z1430⟩⟩,⟨⟨Z340,(R u112 Z2055 112),Z3896,Z340⟩,⟨(R (R Z747 u16 16) u31 31),(R u63 Z2401 63),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1182,(R u63 Z3024 63),Z1182,Z1182⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3578,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z906 82),(R (R Z2646 u119 119) u123 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u29 Z1236 29),(R u62 (R Z3199 u61 61) 62),(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨(R u98 Z1827 98),Z3718,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1852,Z3733,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z2166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z922,Z2680,Z922,Z922⟩,⟨(R u121 Z1277 121),(R u63 Z3242 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z194,(R u98 Z1949 98),Z3806,Z194⟩,⟨Z555,(R (R Z2222 u111 111) u123 123),Z555,Z555⟩,⟨(R u82 Z997 82),(R u53 Z2756 53),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1381,Z3451,Z1381,Z1381⟩⟩,⟨⟨Z314,Z2021,Z3866,Z314⟩,⟨(R u29 Z632 29),(R (R u45 Z2300 45) u61 61),(R u29 Z632 29),(R u29 Z632 29)⟩,⟨(R u82 Z1114 82),(R u121 Z2948 121),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3540,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z345,(R u45 Z2077 45),(R (R Z3966 u32 32) u96 96),Z345⟩,⟨(R u80 Z755 80),Z2488,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1192,Z3071,Z1192,Z1192⟩,⟨Z1777,Z3595,Z1777,Z1777⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z1867 45),Z3741,Z88⟩,⟨Z519,Z2191,Z519,Z519⟩,⟨Z948,Z2691,Z948,Z948⟩,⟨(R u18 Z1308 18),(R u63 Z3269 63),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1979 u55 55),Z3826,(R u65 Z232 65)⟩,⟨Z560,(R u112 Z2250 112),Z560,Z560⟩,⟨(R u82 Z1008 82),(R Z2881 u55 55),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3463,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z320,Z2043,Z3875,Z320⟩,⟨(R (R Z669 u93 93) u109 109),(R u112 Z2368 112),(R (R Z669 u93 93) u109 109),(R (R Z669 u93 93) u109 109)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u121 Z2962 121) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3559,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨(R u80 Z384 80),(R u121 Z2100 121),(R (R Z4068 u32 32) u96 96),(R u80 Z384 80)⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z2616 u55 55),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1215,Z3111,Z1215,Z1215⟩,⟨Z1790,Z3632,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3771,(R u65 Z125 65)⟩,⟨Z541,Z2198,Z541,Z541⟩,⟨Z961,(R u53 Z2707 53),Z961,Z961⟩,⟨(R u82 Z1328 82),Z3327,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1985,Z3830,(R u65 Z239 65)⟩,⟨(R u80 Z603 80),(R u112 Z2256 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z2906 u119 119) u128 128),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1423,Z3488,Z1423,Z1423⟩⟩,⟨⟨Z333,(R u112 Z2052 112),Z3884,Z333⟩,⟨Z722,(R u63 (R u45 Z2396 45) 63),Z722,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),(R u121 Z2995 121),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3574,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2122 34),Z4118,(R u1 Z421 1)⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R Z2641 u119 119) u123 123),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R Z1229 u96 96),(R (R Z3120 u123 123) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z1795 u97 97),Z3686,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1937 98),Z3789,(R u65 Z129 65)⟩,⟨Z548,(R (R Z2217 u111 111) u123 123),Z548,Z548⟩,⟨(R Z966 u81 81),(R (R (R u53 Z2724 53) u55 55) u61 61),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1366 u31 31),Z3337,(R Z1366 u31 31),(R Z1366 u31 31)⟩⟩,⟨⟨Z300,(R (R Z2008 u111 111) u119 119),Z3858,Z300⟩,⟨(R u45 Z622 45),(R u112 Z2266 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u18 Z1095 18),(R u125 (R u121 Z2943 121) 125),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1436,Z3500,Z1436,Z1436⟩⟩,⟨⟨Z341,Z2056,(R (R Z3903 u32 32) u96 96),Z341⟩,⟨(R (R Z748 u16 16) u31 31),(R u63 Z2402 63),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1185,(R u63 Z3025 63),Z1185,Z1185⟩,⟨Z1746,Z3579,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z907 82),Z2647,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u29 Z1247 29),(R u62 (R Z3200 u61 61) 62),(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨(R u98 Z1828 98),Z3719,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z1854 45),Z3735,(R u65 Z25 65)⟩,⟨(R Z506 u66 66),Z2170,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z934,Z2681,Z934,Z934⟩,⟨(R (R Z1282 u81 81) u93 93),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R (R Z1282 u81 81) u93 93),(R (R Z1282 u81 81) u93 93)⟩⟩,⟨⟨(R u65 Z221 65),Z1955,Z3808,(R u65 Z221 65)⟩,⟨Z556,Z2223,Z556,Z556⟩,⟨(R u82 Z998 82),Z2795,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3458,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z315,(R u112 Z2039 112),Z3868,Z315⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R u45 Z2302 45) u61 61),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u82 Z1115 82),(R u125 (R u121 Z2955 121) 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3542,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z346,(R (R Z2088 u33 33) u57 57),(R (R Z4019 u32 32) u96 96),Z346⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1211,Z3093,Z1211,Z1211⟩,⟨Z1778,Z3596,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1882,Z3756,(R u1 Z99 1)⟩,⟨Z522,Z2193,Z522,Z522⟩,⟨Z951,(R Z2696 u114 114),Z951,Z951⟩,⟨(R u82 Z1316 82),Z3317,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1982 u55 55),Z3827,(R u65 Z233 65)⟩,⟨Z562,Z2252,Z562,Z562⟩,⟨(R u82 Z1009 82),(R Z2883 u55 55),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3464,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u112 Z2045 112),Z3880,Z329⟩,⟨(R (R Z670 u93 93) u109 109),(R u112 Z2370 112),(R (R Z670 u93 93) u109 109),(R (R Z670 u93 93) u109 109)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2965,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3560,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨(R u80 Z387 80),(R u121 Z2106 121),(R (R Z4073 u32 32) u96 96),(R u80 Z387 80)⟩,⟨(R u112 (R u80 Z812 80) 112),(R Z2619 u55 55),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1218,Z3117,Z1218,Z1218⟩,⟨Z1791,Z3639,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1924 34),Z3773,(R u65 Z126 65)⟩,⟨Z542,Z2200,Z542,Z542⟩,⟨Z962,(R u53 Z2710 53),Z962,Z962⟩,⟨(R u82 Z1329 82),Z3331,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z244,Z1997,Z3847,Z244⟩,⟨(R u80 Z608 80),Z2257,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1052,(R (R Z2907 u119 119) u128 128),Z1052,Z1052⟩,⟨Z1424,Z3489,Z1424,Z1424⟩⟩,⟨⟨Z335,Z2053,Z3885,Z335⟩,⟨Z724,(R u63 (R u45 Z2398 45) 63),Z724,Z724⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3017 u114 114) u126 126),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3575,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z2134 34),Z4122,(R u65 Z434 65)⟩,⟨(R (R u80 Z824 80) u96 96),(R (R Z2642 u119 119) u123 123),(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,⟨(R Z1234 u96 96),(R (R Z3122 u123 123) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1796 u97 97),Z3688,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1942 98),Z3791,(R u65 Z130 65)⟩,⟨Z550,(R Z2218 u111 111),Z550,Z550⟩,⟨(R Z967 u81 81),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1367 u31 31),Z3339,(R Z1367 u31 31),(R Z1367 u31 31)⟩⟩,⟨⟨Z308,(R (R Z2009 u111 111) u119 119),Z3859,Z308⟩,⟨(R u29 Z624 29),(R u112 Z2268 112),(R u29 Z624 29),(R u29 Z624 29)⟩,⟨(R u82 Z1103 82),(R u125 (R u121 Z2944 121) 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1441 u96 96),Z3536,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z342,(R u112 Z2057 112),(R (R Z3925 u32 32) u96 96),Z342⟩,⟨(R (R Z749 u16 16) u31 31),(R u112 (R u80 Z2474 80) 112),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1186,(R u63 Z3035 63),Z1186,Z1186⟩,⟨Z1754,Z3589,Z1754,Z1754⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2151 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2652,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1259 u17 17) u57 57),(R u62 (R Z3201 u61 61) 62),(R (R Z1259 u17 17) u57 57),(R (R Z1259 u17 17) u57 57)⟩,⟨(R u98 Z1836 98),Z3721,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2399983 ok2399983)
