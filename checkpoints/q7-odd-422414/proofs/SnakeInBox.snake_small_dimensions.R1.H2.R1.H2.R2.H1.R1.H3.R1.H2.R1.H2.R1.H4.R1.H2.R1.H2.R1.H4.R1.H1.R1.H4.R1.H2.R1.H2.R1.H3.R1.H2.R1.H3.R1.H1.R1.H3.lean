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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1982693) (lf 155655) (lf 155655)) (lf 12685058227) (lf 990912328639266970) (lf 3293515)) (node (lf 10035389090457605750792) (lf 12685090993) (lf 136904835915945) (lf 3441021)) (node (lf 352291) (lf 58829979623499) (lf 9298262528114529304756) (lf 16643981340)) (node (lf 7315234859) (lf 133605361361107) (lf 3547567) (lf 138550679928886))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 101717107957911) (lf 6376054863) (lf 3424599)) (node (lf 15944596496403) (lf 1679555) (lf 68727060930667) (lf 11677319184)) (node (lf 30239724216359) (lf 5436448781) (lf 136905641238745) (lf 16912449566)) (node (lf 97318524477583) (lf 14832804051) (lf 3522847) (lf 14362894422))) (node (node (lf 80396297311661228071944203) (lf 136901614297269) (lf 860261) (lf 3359079)) (node (lf 117659959222418) (lf 56630687883271) (lf 13577380161132188794928) (lf 286744)) (node (lf 8486322024707362447522) (lf 12322848423038629232654) (lf 70926889361469) (lf 16107462768)) (node (lf 11215841098488869093392) (lf 119311441748119) (lf 3506479) (lf 119860592590926))) (node (node (lf 17043571204103) (lf 12685107371) (lf 128108608413863) (lf 3457393)) (node (lf 50031738740763) (lf 1646665) (lf 16309313715) (lf 16643981336)) (node (lf 32438747504683) (lf 14027448525) (lf 1056863) (lf 11677810734)) (node (lf 100617462112403) (lf 16711885015) (lf 3473723) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 16913309820) (lf 1335431) (lf 1335431)) (lf 12416622741) (lf 51133398229021) (lf 3457359)) (node (lf 5570224147) (lf 12617973936) (lf 136904835670185) (lf 3383707)) (node (lf 1400995) (lf 58829979607051) (lf 8121147447) (lf 12214255646)) (node (lf 11611234445) (lf 120410953375891) (lf 3457291) (lf 117660227125306))) (node (node (lf 13355835527) (lf 101167352135846) (lf 14832836817) (lf 3277145)) (node (lf 14228299922) (lf 1876169) (lf 110016824881924623227781164) (lf 13825064976)) (node (lf 56628540137479) (lf 15906480331) (lf 136905574121688) (lf 12482723875)) (node (lf 792729753094504590) (lf 14564368533) (lf 3260709) (lf 15436636262))) (node (node (lf 11476787339) (lf 16711622837) (lf 1908965) (lf 3359083)) (node (lf 10330428896601853558792) (lf 118211393167559) (lf 132507057660081) (lf 12482723864)) (node (lf 3825541159) (lf 114363102478534) (lf 14020102025498824769596) (lf 16912449571)) (node (lf 132503030849705) (lf 118761685926038) (lf 3277107) (lf 13825294414))) (node (node (lf 43433863667727) (lf 68723570860085) (lf 127558852591782) (lf 3342709)) (node (lf 10478020865789331144716) (lf 7047094345) (lf 68727597867093) (lf 11677319196)) (node (lf 58827831861259) (lf 16174948559) (lf 8658067569) (lf 138550143057966)) (node (lf 133603213631667) (lf 1117012018962530504) (lf 3547567) (lf 14630600794)))) (node (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 14832853197) (lf 3211601)) (node (lf 10403111059) (lf 811075) (lf 59930565173323) (lf 3506559)) (node (lf 1417385) (lf 113813212455051) (lf 2039929) (lf 14362001438)) (node (lf 15906349229) (lf 8929206032956583854226) (lf 3522841) (lf 126456320278586))) (node (node (lf 13745036271623) (lf 1515577) (lf 14765719760) (lf 3490139)) (node (lf 30238650343447) (lf 1026937276964864194) (lf 1135039063399366828) (lf 15435874320)) (node (lf 127005338443943) (lf 14832738445) (lf 2072819) (lf 13825761358)) (node (lf 1450033) (lf 1761367) (lf 3260711) (lf 16107724912))) (node (node (lf 13624500363) (lf 33539064487963) (lf 65427989127239) (lf 3539307)) (node (lf 1269787) (lf 118210990497927) (lf 132506990543024) (lf 14362001432)) (node (lf 11879653543) (lf 113813011087502) (lf 16980549853) (lf 11677491246)) (node (lf 1080961229026328744) (lf 48934106603545) (lf 3408183) (lf 138552290541646))) (node (node (lf 113259295359110) (lf 68723570810909) (lf 66527500755017) (lf 3424633)) (node (lf 17044242358287) (lf 14564270279) (lf 136905641320661) (lf 13825064988)) (node (lf 96218878664843) (lf 1728595) (lf 3187075) (lf 117659958689846)) (node (lf 1482805) (lf 12765570287955625000986) (lf 3260741) (lf 138553095848026)))) (node (node (node (node (lf 1105927) (lf 16643981418) (lf 1105927) (lf 1105927)) (lf 11437512781245968695318) (lf 1135028616763703500) (lf 3227987)) (node (lf 14161240211) (lf 1859779) (lf 1630362445917470762) (lf 196624)) (node (lf 1876141) (lf 1679437) (lf 113643749955258445950943320) (lf 868382)) (node (lf 1360113478899384334) (lf 5704933397) (lf 3408159) (lf 136351925076026))) (node (node (lf 1812062219) (lf 66524279021593) (lf 1035953273856082082) (lf 3514795)) (node (lf 118209782145171) (lf 47833655336967) (lf 70926084186161) (lf 16643981328)) (node (lf 127005875364007) (lf 44535523106831) (lf 1990843) (lf 15435874339)) (node (lf 62125695688745) (lf 103367511432038939215151126) (lf 3359023) (lf 16644595832))) (node (node (lf 24740957921293) (lf 1414163272302936090) (lf 13208400238713586106406) (lf 3285391)) (node (lf 50029859676187) (lf 127008023044231) (lf 16443662515) (lf 15435874328)) (node (lf 15637815465) (lf 62127843434513) (lf 139104664527069) (lf 119858445107246)) (node (lf 32439284424723) (lf 12691900403601495457864) (lf 3522871) (lf 126458199326806))) (node (node (lf 44531361882121) (lf 16980091067) (lf 136905372803303) (lf 3219847)) (node (lf 1288081172555055118) (lf 15638077641) (lf 139104933028053) (lf 15435874332)) (node (lf 837764100167843978) (lf 12470404363979179180050) (lf 3350935) (lf 12214681654)) (node (lf 7852171315) (lf 14832853203) (lf 3293511) (lf 1876074))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12148170901) (lf 1810525) (lf 3359055)) (node (lf 1204243) (lf 1548473) (lf 136905372803273) (lf 3473789)) (node (lf 417827) (lf 58829979639883) (lf 9298276040562678857908) (lf 16912449564)) (node (lf 4094042157) (lf 120410819158163) (lf 3383707) (lf 12482797626))) (node (node (node (lf 79187223900077411688054791) (lf 16644980856) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 101717107859607) (lf 6376054815) (lf 3473751)) (node (lf 29139004497941) (lf 1745091) (lf 68727060930637) (lf 12214255632)) (node (lf 56628540153895) (lf 7315496973) (lf 136905641238713) (lf 11677319203)) (node (lf 96218744414351) (lf 16443416787) (lf 3178789) (lf 14631329882))) (node (node (lf 9597722763) (lf 12416639145) (lf 893029) (lf 3424615)) (node (lf 117659959222406) (lf 98530627489893313900199942) (lf 13577380161131920359472) (lf 1335320)) (node (lf 8486285992611741450374) (lf 114912858300615) (lf 68727329235005) (lf 1982499)) (node (lf 11879702701) (lf 119311441649815) (lf 3522863) (lf 13825253454))) (node (node (lf 25840603766799) (lf 846779546229620890) (lf 127008828350631) (lf 3482023)) (node (lf 102264984453258) (lf 5436416071) (lf 16309182643) (lf 16912449560)) (node (lf 58827831877675) (lf 132505178595533) (lf 974943) (lf 131953073193006)) (node (lf 133602945179827) (lf 136903762043081) (lf 3506491) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 15435907174) (lf 1597575) (lf 1597575)) (lf 16443187381) (lf 68725718605853) (lf 3490127)) (node (lf 3422773267) (lf 581699) (lf 8855486620552901755048) (lf 3408255)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 7986798679) (lf 12482723870)) (node (lf 15906218155) (lf 133605092909203) (lf 3457297) (lf 119859250413626))) (node (node (lf 11208417415) (lf 101167352135830) (lf 1810649) (lf 3359067)) (node (lf 14228553877) (lf 1745101) (lf 139104396091597) (lf 14362001424)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 136905574121656) (lf 12483584058)) (node (lf 96768768688270) (lf 16443482325) (lf 3309861) (lf 868419))) (node (node (lf 13624270987) (lf 16711622825) (lf 1941733) (lf 3391851)) (node (lf 10330573011789929414664) (lf 127007486189767) (lf 132506789224625) (lf 548888)) (node (lf 2751782921) (lf 936862535504150670) (lf 14020102025498287898684) (lf 16912769148)) (node (lf 16174686383) (lf 118761685827734) (lf 3309875) (lf 131955220676686))) (node (node (lf 113811198697611) (lf 33539064438813) (lf 127008761233574) (lf 3252619)) (node (lf 10478164980977407000588) (lf 5436416009) (lf 68727597867061) (lf 12214255644)) (node (lf 90067113590792198824411146) (lf 16174948557) (lf 8658034801) (lf 102266795671606)) (node (lf 133602945163411) (lf 1794139) (lf 3178821) (lf 131956025983066)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 30239992635415) (lf 16980353243) (lf 3244369)) (node (lf 12013723795) (lf 1630403) (lf 59930564976683) (lf 3539327)) (node (lf 1482921) (lf 120410416439435) (lf 66528440393833) (lf 14630469662)) (node (lf 1433647) (lf 1744981) (lf 3391773) (lf 12483117114))) (node (node (lf 22541666230281) (lf 31339772715033) (lf 1859683) (lf 3539291)) (node (lf 47830836387863) (lf 1630279) (lf 1080994217999302828) (lf 868368)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 2072795) (lf 14362001443)) (node (lf 26941189365777) (lf 48934106587207) (lf 3309863) (lf 1982531))) (node (node (lf 7453250302387237781643) (lf 11584825526706189451290) (lf 65427854647335) (lf 3260781)) (node (lf 17044376608787) (lf 127008023109831) (lf 132506722107568) (lf 14630469656)) (node (lf 12416524455) (lf 1712209) (lf 16980549821) (lf 13087653934)) (node (lf 1466419) (lf 48934106505241) (lf 3424567) (lf 119861129461846))) (node (node (lf 113261375774858) (lf 68723570745373) (lf 66527500754985) (lf 3449251)) (node (lf 1288046537603203086) (lf 15638012103) (lf 136905641320629) (lf 14362001436)) (node (lf 102816082649227) (lf 50033618231379) (lf 3227907) (lf 119858981978166)) (node (lf 3825639475) (lf 12765570287955624935450) (lf 3293509) (lf 15435874405)))) (node (node (node (node (lf 4764803079) (lf 16912449642) (lf 4764803079) (lf 4764803079)) (lf 11437512781245968597014) (lf 6376087639) (lf 3277139)) (node (lf 14161436819) (lf 696393) (lf 1630362445917274154) (lf 229392)) (node (lf 1876149) (lf 5436448843) (lf 113643749955258445950943288) (lf 16107044894)) (node (lf 1360112928808026126) (lf 5973385237) (lf 3440927) (lf 138550948364346))) (node (node (lf 5033287691) (lf 11511025036863824265240) (lf 8929260084949279064226) (lf 3162467)) (node (lf 118209782145159) (lf 56630687948871) (lf 70926084153393) (lf 16912449552)) (node (lf 127005338427527) (lf 12322848423588720623686) (lf 1794235) (lf 15436374118)) (node (lf 62125695688721) (lf 103367511432038939215052822) (lf 3408175) (lf 16912449603))) (node (node (lf 42333143965709) (lf 1414162721943142426) (lf 13208400238163494748198) (lf 3375473)) (node (lf 50029725442067) (lf 7896134315035445444742) (lf 134706483716307) (lf 868376)) (node (lf 15637881001) (lf 62127843418129) (lf 139104664395965) (lf 11677769774)) (node (lf 11289650596080848748562) (lf 14564384981) (lf 3211577) (lf 14362165334))) (node (node (lf 44533509398537) (lf 16980091061) (lf 132506789404873) (lf 3375485)) (node (lf 1288081172555022350) (lf 15638143177) (lf 139104933028021) (lf 868380)) (node (lf 1417261) (lf 120410953392339) (lf 3449251) (lf 131953610063926)) (node (lf 7852204085) (lf 14832853195) (lf 3342663) (lf 16107044965))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 16443154611) (lf 68725718605909) (lf 3408207)) (node (lf 3422724115) (lf 1548465) (lf 136905372803241) (lf 3539325)) (node (lf 811043) (lf 50033081278475) (lf 8121147495) (lf 1335326)) (node (lf 11879686315) (lf 133604958691475) (lf 3424519) (lf 13087752250))) (node (node (node (lf 10134610055) (lf 16913416316) (lf 10134610055) (lf 10134610055)) (lf 100617327796375) (lf 6375989279) (lf 3490135)) (node (lf 46731190542357) (lf 1679561) (lf 68727060930605) (lf 12482723856)) (node (lf 30239724199943) (lf 14027432139) (lf 136905641107641) (lf 11678277678)) (node (lf 792729753094504590) (lf 14832836821) (lf 3195173) (lf 1876163))) (node (node (lf 11476770955) (lf 16711622839) (lf 958565) (lf 3457383)) (node (lf 963870385950048390) (lf 98531217785703672605851654) (lf 132507057856721) (lf 11677319192)) (node (lf 8486322021408760414342) (lf 114912858267791) (lf 14020102025498824900700) (lf 1982627)) (node (lf 132503030849709) (lf 118211661586583) (lf 3244337) (lf 15369617486))) (node (node (lf 43432789811215) (lf 1548349) (lf 127558852821190) (lf 3539313)) (node (lf 119859250946194) (lf 4899528713) (lf 1099011914909499570) (lf 245788)) (node (lf 32438747488267) (lf 14027448521) (lf 210015311806558) (lf 16241770542)) (node (lf 133602810945683) (lf 16711885013) (lf 3522875) (lf 15369715802)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 16443220149) (lf 68725718556701) (lf 3539279)) (node (lf 5570453523) (lf 614467) (lf 9150634525732254580904) (lf 3441023)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 7986798647) (lf 1597470)) (node (lf 12685025453) (lf 8043744303020015894674) (lf 3375385) (lf 12483076154))) (node (node (lf 13355901063) (lf 101167352037526) (lf 1810641) (lf 3391835)) (node (lf 1237015) (lf 1876173) (lf 139104396091565) (lf 14630469648)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 136905573990584) (lf 1597603)) (node (lf 96768768655502) (lf 14832803989) (lf 3326245) (lf 1597546))) (node (node (lf 11476885643) (lf 1116994424628740264) (lf 2007269) (lf 3441003)) (node (lf 10330573028832560988180) (lf 113812943986823) (lf 132506990739664) (lf 1597464)) (node (lf 7046766631) (lf 114363102478478) (lf 14020088509751603462204) (lf 100067235512366)) (node (lf 16174686381) (lf 118211594469526) (lf 3326259) (lf 16242032718))) (node (node (lf 113811198697607) (lf 68723570860077) (lf 1908841) (lf 3375481)) (node (lf 10478164998020038606868) (lf 5973286921) (lf 13724918087123332661300) (lf 12482723868)) (node (lf 90068884478223274941366282) (lf 16174948553) (lf 1729453183732744304) (lf 13087719478)) (node (lf 6863008549520194945170) (lf 51133398278219) (lf 3195205) (lf 16242131034)))) (node (node (node (node (lf 1597587) (lf 16107044970) (lf 1597587) (lf 1597587)) (lf 65424633159703) (lf 16980353237) (lf 3293521)) (node (lf 14161207443) (lf 1663171) (lf 58830516477995) (lf 3277185)) (node (lf 1876137) (lf 981896882577490058) (lf 66528440295513) (lf 1875998)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3522845) (lf 131953878499386))) (node (node (lf 40133852274697) (lf 66524279136281) (lf 13060754226330580041762) (lf 3318163)) (node (lf 47832447000599) (lf 47834058006599) (lf 1135037413527748780) (lf 16107044880)) (node (lf 127005875314855) (lf 1695823) (lf 2072763) (lf 14362632278)) (node (lf 62125695688749) (lf 103367511432038939215151174) (lf 3244331) (lf 1982659))) (node (node (lf 1155085) (lf 1414163272303001642) (lf 13208400238713586335814) (lf 3309933)) (node (lf 17044376608779) (lf 118211393151111) (lf 16443662563) (lf 827416)) (node (lf 15637749927) (lf 44535523155985) (lf 16980484317) (lf 113261375242286)) (node (lf 32439284441139) (lf 66526426882073) (lf 3473719) (lf 14362124374))) (node (node (lf 113261375774854) (lf 12685107381) (lf 66528037642281) (lf 3539321)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 139104664576213) (lf 14630469660)) (node (lf 837765199746654370) (lf 50033618214931) (lf 3293443) (lf 15369420854)) (node (lf 4094074931) (lf 12765570287405265141786) (lf 3342661) (lf 15436914790)))) (node (node (node (node (lf 1543626759) (lf 16242311280) (lf 1543626759) (lf 1543626759)) (lf 11437512780695877238806) (lf 6376087631) (lf 3293523)) (node (lf 7748434236364146507923) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 245776)) (node (lf 1026919682631073954) (lf 7315497035) (lf 113643749955258445950812216) (lf 1982494)) (node (lf 97318524510375) (lf 7852499029) (lf 3473695) (lf 13825065027))) (node (node (lf 5033385995) (lf 11511308765289750364200) (lf 1089996469384528034) (lf 3228003)) (node (lf 100065692762246) (lf 47834057990151) (lf 13577380161132188991568) (lf 229400)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 138554707230906) (lf 1335402)) (node (lf 62125695672337) (lf 103367511432038389123694614) (lf 3440943) (lf 16913031292))) (node (node (lf 11543879818) (lf 103916399648939) (lf 128108608643271) (lf 3408241)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 134706483585203) (lf 16107044888)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 1139544861982818492) (lf 15369355310)) (node (lf 11289668610479358230546) (lf 136903762043093) (lf 3359035) (lf 131955757547606))) (node (node (lf 10035244958226898321416) (lf 16980091053) (lf 132506789404841) (lf 3391869)) (node (lf 10551960965571011592206) (lf 1663051) (lf 136905641074869) (lf 16107044892)) (node (lf 3288703019) (lf 133605092925651) (lf 3482023) (lf 16241836086)) (node (lf 7852171285) (lf 14832853147) (lf 3162443) (lf 16108003440))))) (node (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 12685090997) (lf 51133398294557) (lf 3440975)) (node (lf 5570207763) (lf 1515697) (lf 132506789159081) (lf 3359103)) (node (lf 1368227) (lf 58829174300683) (lf 8121147479) (lf 11677319198)) (node (lf 12684992683) (lf 133605361377491) (lf 3391755) (lf 113262180548666))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 828762948696850582) (lf 12913148743045081579550) (lf 3539287)) (node (lf 12080816274) (lf 1745097) (lf 110016382146554406048989228) (lf 1597456)) (node (lf 56628540203047) (lf 14832738507) (lf 136904835801273) (lf 12215148598)) (node (lf 96768768688294) (lf 16443449557) (lf 3227941) (lf 15435874371))) (node (node (lf 10403045515) (lf 136901614297257) (lf 1876195) (lf 3211625)) (node (lf 48929945346069) (lf 98531217821732469624815622) (lf 132507057856689) (lf 12214255640)) (node (lf 3288670247) (lf 113813078204559) (lf 14020102025498824900668) (lf 16644333688)) (node (lf 11879702697) (lf 118761685926086) (lf 3162419) (lf 126457662455886))) (node (node (lf 43433863553039) (lf 33539064504349) (lf 127558852821158) (lf 3309941)) (node (lf 119859250946186) (lf 5973352521) (lf 2007157) (lf 1335324)) (node (lf 58827831894059) (lf 132505178595529) (lf 8658067577) (lf 136351119769646)) (node (lf 102816619585683) (lf 16711885001) (lf 3350935) (lf 126458467762266)))) (node (node (node (node (lf 1335435) (lf 16242229350) (lf 1335435) (lf 1335435)) (lf 9002857885867424759956) (lf 14832853205) (lf 3178833)) (node (lf 14161191059) (lf 680003) (lf 9150666052578913616040) (lf 3473791)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 7986667575) (lf 13825064990)) (node (lf 15906250925) (lf 8929188018558074372242) (lf 3424537) (lf 15369453626))) (node (node (lf 13356032135) (lf 100617260679318) (lf 1777873) (lf 3473755)) (node (lf 17044108140563) (lf 1876181) (lf 132507057627309) (lf 1875984)) (node (lf 100617059377319) (lf 15906611405) (lf 136904768684216) (lf 13825064995)) (node (lf 96218677297294) (lf 9003002018649834406036) (lf 3211559) (lf 16107044931))) (node (node (lf 13624369291) (lf 1531963) (lf 1892455) (lf 3457387)) (node (lf 10330573028832560988168) (lf 127008023060679) (lf 132506990739632) (lf 13825064984)) (node (lf 3825606697) (lf 114363102445710) (lf 16980549869) (lf 102266258800686)) (node (lf 16174686377) (lf 1777753) (lf 3359031) (lf 136353267253326))) (node (node (lf 95667109314694) (lf 68723570860061) (lf 66528037642343) (lf 3408249)) (node (lf 10478164998020038606860) (lf 14027399367) (lf 139104933028083) (lf 1597468)) (node (lf 102816082665643) (lf 1080978823360118984) (lf 3162371) (lf 113261912113206)) (node (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3227973) (lf 136354072559706)))) (node (node (node (node (lf 873787397950750854) (lf 1982570) (lf 873787397950750854) (lf 873787397950750854)) (lf 11437512781245968695334) (lf 16980353229) (lf 3162451)) (node (lf 12013756563) (lf 1728707) (lf 1630362445917470794) (lf 3309953)) (node (lf 1482925) (lf 981897982089117834) (lf 66528440295481) (lf 15435874334)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3359007) (lf 16241868858))) (node (node (lf 1138699) (lf 66524279119897) (lf 13060772240729089523746) (lf 3342687)) (node (lf 47832447049751) (lf 56630687899719) (lf 1974385) (lf 1982480)) (node (lf 100617059360903) (lf 44535523139655) (lf 1990875) (lf 14631067738)) (node (lf 26941189333009) (lf 103366625961301253300994070) (lf 3309867) (lf 16643981379))) (node (node (lf 15944059559947) (lf 1414163272303001626) (lf 13208400238713586335782) (lf 3342701)) (node (lf 32437673631771) (lf 127007486173319) (lf 16443662547) (lf 1875992)) (node (lf 12416589993) (lf 44535523123217) (lf 16980484285) (lf 117659421818926)) (node (lf 32439150206995) (lf 66526426767385) (lf 3506487) (lf 15369683030))) (node (node (lf 44533509398543) (lf 12685107373) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 1288081172555055126) (lf 14564335817) (lf 134706483601589) (lf 1875996)) (node (lf 783720904639398026) (lf 12470386349580669698066) (lf 3326211) (lf 126456051843126)) (node (lf 3557187605) (lf 121510733439179) (lf 3211591) (lf 868453)))) (node (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 101717107957927) (lf 6376087583) (lf 3342675)) (node (lf 1220629) (lf 1646787) (lf 1941613) (lf 1335312)) (node (lf 1368103) (lf 6241787981) (lf 113643749955258445145505848) (lf 16643981342)) (node (lf 97318524510351) (lf 14564368595) (lf 3490079) (lf 13826023502))) (node (node (lf 5033517067) (lf 12416639157) (lf 827491) (lf 3342691)) (node (lf 117657878806662) (lf 56630151012359) (lf 13577380161132188991536) (lf 245784)) (node (lf 6715398561535624495238) (lf 12322848423588720590862) (lf 2072701) (lf 16107044899)) (node (lf 62125695639569) (lf 119311441748167) (lf 3457327) (lf 117661569302606))) (node (node (lf 1171471) (lf 12685107379) (lf 128108608643239) (lf 3441009)) (node (lf 50029859659787) (lf 8486466154191170060422) (lf 16309313747) (lf 1982488)) (node (lf 1400875) (lf 12396716465226540220488) (lf 1056887) (lf 126455514972206)) (node (lf 102816619602099) (lf 14564384969) (lf 3391803) (lf 16242098262))) (node (node (lf 10035389090457605750796) (lf 1135011022429913260) (lf 136904835915977) (lf 3416479)) (node (lf 319523) (lf 50033081294923) (lf 9150688575524852891828) (lf 1982492)) (node (lf 3020251149) (lf 118211795902611) (lf 3514795) (lf 136351656640566)) (node (lf 12416622771) (lf 14698569931) (lf 3244363) (lf 1982565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1152414c387078d 0x115a415c28b0522 0xac2416c0ff020a 0xbbc1a6482f85ee) (w 0xacc1e3483186a2 0x20d603181969067 0x165a41bc6890c81 0x19cc2de48398d12)) (q (w 0x19cc338483b8c86 0x19c4339865e907b 0x16e634485b88ce3 0x20fe23785050a31) (w 0x21062c186870ac9 0x1a1a421c6890cd9 0x20dc33648458d12 0x177634485dc908f))) (q (q (w 0x19b2424c57d0c89 0x212e2b28845908a 0x123a2e7c8430b9d 0x941a7484382aa) (w 0x213e192882e909b 0x1a2432d4851869e 0x1682343c68710a7 0x16e432d48558b02)) (q (w 0x159242cc19510af 0x160434946918d22 0x16722d0c5a10aca 0xd3a42dc5bf0cc6) (w 0x2b4115485d8566 0x141428387d890bf 0x204428587e090c3 0x38407c486190c2)))) (q (q (q (w 0x1d9c283875690c7 0x141c287877e90cb 0x1f84284877090cf 0x21441a8486790ce) (w 0x1414284877690a3 0x1dfc286881090d3 0x59c0cb486990d2 0x21b6383870b10d7)) (q (w 0x21be35582d30d61 0x76c2d186770b8d 0x118424645c7821e 0xc441a4487185e6) (w 0x21d6105850290e7 0x159c27582690a8d 0x134c19684ce84d3 0x6e423a84be90ef))) (q (q (w 0xbbc17b83ca8373 0x1906429864088eb 0x12842378459097a 0x12fa43cc5050ace) (w 0x1284237851f0ce2 0x3e2338c5050ace 0x7fc0f6487b90b6 0x21fe23c84ce90fb)) (q (w 0x5a440c13908cd 0x19ea441c7a10e6a 0x198c30445838b06 0x182a442c68f0c13) (w 0x22262e088878c72 0x165a2bdc57b0ba5 0x106c38945d38b06 0x18ae344862a9117))))) (q (q (q (q (w 0x177a446c57f0bc5 0x22462cc888f8cfe 0x5a446c88d0c61 0x19ea39bc7a30e6e) (w 0x1ef400b48938c56 0x1cac00b48958e96 0x15e42fa472b8f0a 0xac244bc5ad053a)) (q (w 0xb4c1a4489986ca 0x226620888989137 0xac2346c68d0ac9 0x1c6244ec417082a) (w 0x4e40d3489f82ce 0x15f42df48a18396 0x39c00680e49147 0x39e1b082b081cb))) (q (q (w 0x229639084230fc5 0x229e38784230f7d 0x229c21284210e21 0x86c2bf85d6914f) (w 0x19cc31045d78b3e 0xeec454c59b0c43 0x1f8c28388269157 0x165e4298596915b)) (q (w 0x1992429c57b0b35 0x1dba457c4c30b02 0x1c42458c7cf0a12 0x5a459c7090a1e) (w 0x1a3a393c76d0e4e 0x6642b285bf0cc6 0x22de2c085c2916b 0x8ba45cc1710355)))) (q (q (q (w 0x19fc33e48bb8272 0x22f62bf859e8cfb 0x1d2c3b481c30239 0x22ac07a48bf9012) (w 0x6642bf85c09183 0x71c3b4459f8b3e 0x1cd408e48bf917e 0x17ac14e47358fae)) (q (w 0x20243a5811c9187 0x1e2428387988e97 0x1c44283871e918b 0x2326284871e918f) (w 0x15e42d648cb8e12 0x13bc2964579821e 0xe261c483c88b5b 0x2336083810b045d))) (q (q (w 0x233e14982970799 0x1742468c1cb0511 0x8742e8c257111e 0x160e2c1860291a7) (w 0x18b2301c6890c05 0x159c39048d58cfe 0x236642980f291af 0x3ca46dc2d3069d)) (q (w 0x72c3b348dd90aa 0x237e2b48567103e 0x1c3a470c4ef0a51 0x18242ce48e3867e) (w 0x1f62473c33f11cb 0x11a2474c7dd08f2 0x1b72475c13108fa 0x238a476c6e30ad2)))))) (q (q (q (q (q (w 0x15fc2ce860b01f6 0x15fe2df85c10afa 0x16fe38384230ead 0xd3c1a4804b00dd) (w 0x238e14982de8c17 0x23be38a84230fad 0x14a478c8ab01f5 0x23ce193841101ca)) (q (w 0x23d63aa84250e0d 0x1f4a445c88b0e21 0x222e4458423083e 0x23de38684230f41) (w 0x14447cc139035d 0x1ac1a7834d05be 0x23f629c871c91f7 0x23fe149829908d5))) (q (q (w 0x714268818b034d 0x107c3f7490186d2 0x11bc22c49038e3e 0x1c943a98016920b) (w 0x233c46680168e4b 0x1e7c3988016919b 0x66442d80fa8e63 0x50e0838142920f)) (q (w 0x134426782f90919 0x81426c81ee9213 0x4bc0e381ac9217 0x243e28587de921b) (w 0x1e4438b80d70df1 0x244e2d080fa9223 0x2456224844d0a55 0x245e17b82fb09a5)))) (q (q (q (w 0x1922330c57d0cc1 0xb5c1a746498d12 0x9bc0b382588d13 0x44408b824c9233) (w 0x5060a981409237 0x12d248ec66d0a3d 0x19f4337491f8896 0x15ba337c51b0a8a)) (q (w 0xc2d189218cee 0x15bc0014923821e 0xbbc471456f8ae2 0x249633e865c8ae3) (w 0x147a493c02d069d 0xd322e7c21b0b9e 0x5e22b8c3510ae2 0x19fc2dd4929830a))) (q (q (w 0xa222efc5df1257 0x24be0e7892d84fe 0x1d9a498c1110226 0xac2499c79902ce) (w 0x49c0cd493586ce 0x16062c085e4926f 0x15222f2c26f0de9 0x111c21d493984de)) (q (w 0x177433d443b821a 0x15f62be85d49277 0x6ba2eac46f0a3d 0x13fa49ec11f02be) (w 0x236410c493f874e 0x193a46cc2350162 0x25062f0864f8cc6 0x250e0c3818d0355))))) (q (q (q (q (w 0x19124a2c1510355 0x59c24d457d8afa 0x126c4a082588c8b 0x251e33f864a9283) (w 0x12ca4a4c2430511 0x160412a44c98992 0x215e42b81969297 0x185a325c92b0c95)) (q (w 0x24ae2f586178cee 0x22622fec6770bf9 0xda42184899881e 0xbd4179815c929b) (w 0x158c2b085d482bb 0x1756250854a85eb 0xac24a7c1d30455 0xf341e482c907b6))) (q (q (w 0xf7c16483ca92a3 0x10c41a183ca92a7 0x2544158839f0742 0x1284260495592a6) (w 0x190e339864292af 0x25660a181530455 0xd324adc2d306a1 0x1044158495d808e)) (q (w 0x25861d282b092bf 0x258e19584750792 0x12324b2c2c90691 0x259e26684d102b2) (w 0x25a61ed83df0561 0x13424b5c2d50799 0xf9c158496d86d2 0x25c61d082b092df)))) (q (q (q (w 0x14a4297820b0a01 0x25d6207895e92e7 0x15f622c857d0435 0x14a4296815b0915) (w 0x130c320845892ef 0x39a320c5630ac2 0xda41a440e786ca 0x170e45785c292f3)) (q (w 0x5a457c959045d 0x17aa361c6cd0d86 0x17ae14e80031242 0x29405080350062) (w 0x248a490c0cd019e 0x140a4acc1d503b2 0xac24bdc55b041a 0x225c087497d86da))) (q (q (w 0x1f4c06e86f2912f 0x1d5c20d875892ff 0x5760ae82de8837 0x1584250840b0a95) (w 0x10e622384389303 0xf224c1c2f105b5 0x18c3514985870e 0x2cc07b49878e9a)) (q (w 0x118c21d49898846 0x262e33f85988877 0x21162b288450a39 0x15941f788d50d15) (w 0xcc11c80ce931b 0x26464488258931f 0xf224c9c0d71312 0x214c07d499587c2))))))) (q (q (q (q (q (q (w 0x12d24ccc219132f 0x73c26744b5865e 0x267625084969337 0x3da4cfc47909a5) (w 0x262c31649a181c2 0x3841f989a10c5b 0xdd41b985ea9317 0x25be1f2896e9347)) (q (w 0xfca4bec36b12f9 0x12d24d2c30301b2 0x269e26984cd031e 0xf324d4c0d701ed) (w 0x25140d749ab85a6 0xd3c013860a928b 0x13e027895c935b 0x3ea429c8530431))) (q (q (w 0x3da454c3b91152 0x257605b88ab9156 0x26be09a847d08cd 0x15924d8c1510285) (w 0x17d414e468b8d16 0x131626285288beb 0x1a4a312c6390c49 0x17a42ec49b38b02)) (q (w 0x159410c86930bb3 0xf1c01683c8936b 0xd340148348936f 0x26ee13782569373) (w 0xf1a4dec3691371 0xb7a4dfc9b705ba 0x25da16fc3491372 0xf8421849c187c2)))) (q (q (q (w 0x27161e487569387 0x50a425c84b107d 0x271e114822b0056 0x10c24e4c0b701ed) (w 0x25da4e5c32f065a 0x2736158896f0746 0x1592262c4c50861 0x25411546878d0e)) (q (w 0x274609a8466939f 0x15122f7c5ef0539 0xb6a4e9c4bd124a 0x27562328467005e) (w 0x210e232884308d5 0x1b124ebc4790a51 0xb7a4ecc74d046a 0x38412d49db85fa))) (q (q (w 0x277e298876893bb 0x55424549e18ad2 0x279607083f293c7 0x11da2f9c5f30539) (w 0x53622a845b029a 0xa7222dc3e1137d 0x18e431844779256 0x18e64d985648c63)) (q (w 0x1d8a495c0b70431 0x212e3af85051096 0x26ce42583d50d89 0x259a4f3c2ab06dd) (w 0xf6c4df49e986d2 0x18e631c825693d7 0xf1a4f6c2bb0675 0x11e426649ef85a6))))) (q (q (q (q (w 0x2216442856493e3 0x3e24f9c06501f1 0x14b2473c06511ce 0xa4c21d49f5848a) (w 0x10e608684388877 0x4fa0f7c10b03dd 0xa5c1c6413f820e 0x13fe22684fe871b)) (q (w 0x10f2280c44d0a01 0xa4c16d443d821a 0xe4614b839085b7 0x5e20bac10902e9) (w 0x4240bb41798212 0xe3e14b838e82ef 0x21c20a2c1070289 0xa4c16e48718892))) (q (q (w 0x7b608581ec85bb 0x140a43ac44d10e9 0xa5418a4503889a 0x12ce22584b2862b) (w 0x213a18bc295062d 0x1124245484f852a 0x123e224848e8917 0x1232258c44b0961)) (q (w 0x42c43e448d8892 0x242e085890a90fb 0x24fa0a0c1070281 0x424494493f889a) (w 0x260e14989829253 0x5b24bdc3ab12f5 0x15ac41f416d8202 0xb1e14582c6907f)))) (q (q (q (w 0xc2a186c28d0619 0x1114276430b851a 0x77608181dc89db 0x12a20edc10303b5) (w 0x110c25344a98886 0xde61478378894f 0x5aa1bbc28f06ed 0x3fc096416b8202)) (q (w 0x4ae07f812a825b 0xb0a162c28b0589 0x41421a42c38516 0x10de0828436886b) (w 0x2682264c44b0991 0x15ac0dc49a1883e 0x171e08185c68373 0x5724b1c8cf12c5))) (q (q (w 0x4447d415d8526 0x2546467895091f7 0x239a4d1c28f1345 0x233c4aa48e7884a) (w 0x15d62ba800292ab 0xa2bbc5770005 0x161401140038ae6 0x15ce2c480408047)) (q (w 0x43a020c5870081 0x169408745858b46 0x16262d3810e8b0f 0x43a2d1c5a9021d) (w 0x17b414e410f8b56 0xa762f8829c8b4b 0x1592213c637084d 0x1a3c2b245a78d26)))))) (q (q (q (q (q (w 0x16a634a856c8acb 0x164a2b6c6970ad9 0x19fc02045938cfe 0x163e339858e8083) (w 0x162a011c6730045 0x198c2b9458b8cc6 0x16462f485908ae7 0x18ea2cac5e90b29)) (q (w 0x19e42c345ab8cee 0x169633c85a48b0f 0x18622f4c66b0c79 0x19ac00145ed8cd6) (w 0x162633585888007 0x16c22f7c66b0bdd 0x196432945b18cb2 0x168e32c85a28be3))) (q (q (w 0x17e214ec6590539 0x18d430045f98c6a 0x185631a86148c03 0x15d230cc6350c39) (w 0x18d42f945758c6a 0x17362f385cc8be7 0x5a2bbc5e70aed 0x43400b4107820e)) (q (w 0x4260848016821b 0x5a085c10b002d 0x1cec00b45e78e0a 0x18d63a280168c3b) (w 0x5a31bc741002d 0x1d1c00b463b8dce 0x194e39e80168c7b 0x47200bc69f002d)))) (q (q (q (w 0x3c08e40098012 0x4e009811c801f 0x10d208ec72d0239 0xa4421b44358522) (w 0x10d621f8434886f 0x10e221bc43f086d 0x111c21e46598532 0x198e0aa8870887b)) (q (w 0x432335c44d12f5 0x1e9408e410d8532 0x132619684c8823b 0x18722f3c70d0bcd) (w 0x1ed431a461d8f52 0x18de3d886368c6b 0x18f231dc6ef0c75 0x1eb4329463d8f72))) (q (q (w 0x5e35380168ca7 0x262a339c4231391 0xcc44794677883e 0x19e600288fa8663) (w 0x4a33fc50911b1 0xc0c4f6468f841e 0x12f425089de8d27 0x1d9c34ac76108de)) (q (w 0x181234bc763139a 0x9bc31c469f91aa 0x2622353c6e901ba 0x1b14374870701ba) (w 0xda434987548dcf 0x123426946ef86a6 0x1c1648f818f0222 0x22f4373472d92ce))))) (q (q (q (q (w 0x106c3a787590d22 0x1b9e3af87570a16 0x27a239dc0dd1375 0x26042a58763093e) (w 0x223c2ee868b0cf6 0x1ba406e826f04ae 0x1d9c282875d0806 0x21544d0473d8ebe)) (q (w 0x80c05347418cca 0x74c3b0873d075e 0x88443e40a78126 0x24c053852d0407) (w 0x1b9c1ed83c9137e 0x13943ac875d0562 0x14e43a785310ed2 0x862053c7530872))) (q (q (w 0x2d406e826f0ba2 0x24c1e487570dd2 0x8c43a6887d0d8a 0x1d9c1f2852d048a) (w 0x1d3c053855f0ace 0x14c429c81d30ed2 0x1d74158843909ca 0x26ca053c7590ea6)) (q (w 0x106c2b286090dde 0x1d7c28287590eae 0x174621887690ace 0x2104373c41f0e0d) (w 0x11bc25084bd0cb6 0x17444df894d0ec6 0x10c4282856706a6 0x13c41d587690ece)))) (q (q (q (w 0x29c27383a709ea 0x1d4c3ae82b10ebe 0x1a5a053c7610eb2 0x159430486610dde) (w 0xdf43ab850b0ec2 0x1d7c3a9875d0562 0x159c4ef44f586a6 0x1a5e20586e88ba3)) (q (w 0x1da418188d507de 0x1bbc29887550c0a 0x17443b389cd129a 0x1d643af843109ea) (w 0xe7c1d083710ec2 0x29c1be841b0eae 0x14dc3a9875d0562 0x3c004810a814f))) (q (q (w 0xdac34a876287df 0x1b9c35344f586a6 0x14e40e987690e9e 0x1d4c21c84e50a62) (w 0x1a563af85050eb2 0xbf4181834b0ea9 0x38407c83f500be 0xfc406e86e88ddf)) (q (w 0x1bbc383473d8806 0x1cf421883e9077e 0x198445e863109ea 0x1d8415585650d22) (w 0x1b9c1b887670a0a 0x1d9c34a85390e9e 0x13d63ac80a70ebe 0x10c4197828709a1)))))))) (q (q (q (q (q (q (q (w 0x25dc34ac52d06d6 0x142c35346ef8eba 0x1bbc1f087570836 0x14e40e987690e9e) (w 0x10e43af84e50a62 0x13d43ac80a70ea6 0x1d1e37780a68e8b 0xee405a88af0e99)) (q (w 0x25404d86910c4a 0xe34362850b000e 0xf3c1f087570836 0x13d43a283710e8e) (w 0x13d605382ab0ebe 0x26223a2c32f09a1 0x1c1c06e873b1122 0xf843ab86c50dd2))) (q (q (w 0x159c3b187670d2a 0x74c3b4874f0ad2 0x1a5627285310a72 0x13d42e886ef0ecd) (w 0xc0c3aa46ef814e 0x182c20580b30cee 0x1d8c1b586e90e0e 0x14e43b4874f0ad2)) (q (w 0x1b1400388e30a62 0x1bbc1f08757071a 0x13d434a85d10ece 0x29c15587530872) (w 0x225a21cc7610eb2 0xe6c0bf814f05ce 0x12f425f851b0a32 0x20f407680ef04b2)))) (q (q (q (w 0x1a042ca85810cc2 0x12842a486850d06 0x1d8c13780dd08de 0x100c19589a70dd2) (w 0x1c8c3a8875b0eba 0x1da428287610632 0x10744d987568737 0xdac1b08755137e)) (q (w 0x7c4246839b0862 0x14e4281874f0226 0xaac3af87530a62 0xe6e3b384e7014e) (w 0xd84425841d0ea9 0x1b9c42544f586d6 0x225a34ac3cf0eb2 0x1014238c47108e6))) (q (q (w 0x151c2a2851904da 0x1a2c420867d0cda 0x259c24f86e70a0a 0x1d3c0f884f50d2a) (w 0x14c429c87690a06 0x1d743b3839b079e 0x1d7c39187510eb6 0x1d6405383190556)) (q (w 0x1a4a1cdc43909ce 0x10743ab850b110a 0xd4c1b08755137e 0x18642e544058862) (w 0x142c1cc81db06ee 0x18ac420873d0a1a 0x1cec37381f7010a 0x19ec2ca858101da))))) (q (q (q (q (w 0x37413785490d0a 0x10143ac84030dd2 0x1d64053875f0ea6 0x13bc3b484e70ec2) (w 0x14e43a784390736 0x1ba42058938810b 0x106c28588410cf6 0x1d3c04283e10eae)) (q (w 0xe6c27787690a72 0x10e427387590ebe 0x1302042c43909ae 0xf04115439b8d0e) (w 0x11ce2e88766880b 0x26a44c480ad1389 0x124c2a644c18ac2 0x235433e825907e6))) (q (q (w 0x130436244f5911e 0x14844d344c18e0e 0x9bc27a85990982 0x1d7420186e901ba) (w 0xdac2b084e70ec2 0x1d3c3b485690ec6 0x9bc27a85988983 0x1ba407089890816)) (q (w 0x270c3ab87070d8a 0xdac29c874f0982 0x13bc3b485690ec6 0x139c053876108e6) (w 0x18b407c40a78ac2 0x13062ba85ca88e7 0x10e404284d7014d 0x27843b140858eb2)))) (q (q (q (w 0xc3c16f40a786d6 0x21629b80848873 0x259a2e5c0d90ce5 0x239407c45d18956) (w 0xc5234ac3410c33 0xd3c1a486ef8096 0x1cf64f787548e47 0x1334269818f123d)) (q (w 0xe041be841a8e8f 0x1d46432868a8703 0xf2405686770e0d 0x12843b189d70ea2) (w 0x2354315867b0a96 0x1ba413780dd07e6 0x100c1d283a10756 0xfca3a8c3030e9e))) (q (q (w 0x102c06e854b1126 0x1e96374875b84de 0x19da425c7630942 0x1c1c362840b0166) (w 0x22163ab88718dd2 0x1c1a46cc4f113ad 0xcec30688551342 0xf1c1e482b3015a)) (q (w 0x10c41a9888506fa 0x23cc1ed888491e7 0x1d843aa83030ea2 0x1d4c3ae82b1010a) (w 0x14e43a785310ed2 0x1d323a8c5370eb2 0x1a2c287886513ea 0x1d8c250854b0cfa)))))) (q (q (q (q (q (w 0x1d844f7875704de 0x13940e9863891e7 0x23643a3886508ba 0xbf4479836912f2) (w 0xe844f783ab0806 0x1ba406e876904de 0xe844f7875710e2 0x174c2a548f38ed2)) (q (w 0x102c06e898911f7 0x1ba438386c504de 0x25ee1be89ee9273 0x1d8c25089390eae) (w 0x1da43b088f3129a 0x1d8c250893891e7 0x1d3c29887690ec2 0x260629b87590a72))) (q (q (w 0x117c118822913b1 0x74c33684e50a3e 0x14c43b486a71082 0x14dc3ac85390e9e) (w 0x26041b4874708da 0xe9c3ab876710ca 0xf3c1ed839f12de 0xac4042875111e6)) (q (w 0x1d3c29887530eba 0x1a9e29b87590a72 0x106c20e83db0e79 0x14dc3ac86a70702) (w 0x1d4c3ae82b1010a 0x106e46a868a8703 0xe32353c40b1349 0x24942a3473d812a)))) (q (q (q (w 0xc0c44d87548ea3 0x2439248f385fa 0x11a2392c00f0026 0xcf24c0c46d023e) (w 0x186603283590c32 0x26224c5c05f01f1 0x1b1437489b381b2 0x24e424989929377)) (q (w 0x1c1c13788f30eae 0x27cc3aa49398d8a 0x1d5c319889b10aa 0x1a8449c887107e6) (w 0xcac37480dd0e0e 0xe040428403064e 0x1d3c29887690ec2 0xc0c3d248718a72))) (q (q (w 0xd843b187550942 0x1da43b0838106d6 0x1e9629c874f0a62 0x2143b088f307d1) (w 0x1e9421883810556 0xa1c4a7438190e2 0x16043a684d104ae 0x18cc05680b10ec6)) (q (w 0xfcc33b849f0942 0x384205826f0eb6 0xe0436287070dd2 0x14c43b487610f4a) (w 0x23ea1c0c5390e9e 0x9bc4c980f90926 0x21c623c89a68e9b 0xd3402f874d0e0d))))) (q (q (q (q (w 0x1b1406e83030eaa 0x1d5c3b484030dd2 0x23ee17e876111e6 0xedc1f6874d0dd1) (w 0x2cc07c859b0c42 0x17c3ab870701c2 0x23ec21883cf0d8a 0x1d541a683490566)) (q (w 0x1d8417e830311e6 0x21c442543b78ed2 0xfb63b487610eba 0xedc1f689c31109) (w 0x1da43a783810f4a 0xe0604285310a72 0x8a21cdc4a10735 0x14dc3ac43b782a2))) (q (q (w 0xf321c0c38107db 0x1b9c3ac474d8716 0x1e9616c83cc8dcf 0xe061c085370dcd) (w 0x1d9c425c3e511b1 0x277c2b485670ec6 0x2143ae87530562 0x21c43b348858702)) (q (w 0x27843b487630ace 0x2143ae8753113a 0x23ce1c08885014e 0x14ac2cc84e709e9) (w 0x26ec070840b04de 0x1d5c38386e9050e 0x1d9c23c83e110ee 0x1d642b485670ec6)))) (q (q (q (w 0x14dc21887690e9e 0x29c47985310a72 0x2141c08561110a 0x22f407b40a78ec2) (w 0x19f42a443818d22 0x15142c1833a910b 0x16622c1c4a10606 0x92c3924885910a)) (q (w 0x1d92479c75d0492 0x238c1a748fb814e 0x24e618a804b000a 0x41a4ddc0ad0795) (w 0x74c42f49c5804e 0xf5405988a890bf 0x129c2f986549153 0xaec03288c08cab))) (q (q (w 0xeec02f885c9183 0x1c1c06b89f290bb 0x225a4e4c6a10dd2 0x12f2251c4a50946) (w 0xdc41e444a58d0e 0x36420583f0939b 0x277e15983cc93b3 0x1c924f0c0290799)) (q (w 0x11dc1bb47258eba 0x2636181898c88ef 0x1d9232bc5790cad 0x12842a249e98a62) (w 0xf1c04a839093db 0x11ec23249f78796 0x12843b049f9859e 0xbcc17784cc93f7))))))) (q (q (q (q (q (q (w 0xeec00e834093fb 0x742bb49ff857a 0x187c19f833b0076 0xed41dd808906f2) (w 0xee05d87a4803b 0xed623582f308cd 0xac230fc2d90795 0xbec3a347a585a2)) (q (w 0x21544e4874e9403 0x244a3a7c8650b4e 0x14e43a748658166 0x16ac21a474f8eca) (w 0x280e1b688fa9393 0x281615382cf13ed 0x11ee152847b0e8d 0xdc42cc88d513b1))) (q (q (w 0xbbc06c83c713e6 0xf7c29b84310eb2 0x14dc20c4a07814e 0x1ba438386a1140e) (w 0x1d9405382a5054e 0x8a2374c7690e9e 0x239419e470783d2 0x1ba64f486e88e9f)) (q (w 0x5b2503c4e70a55 0xa22504c5890b6a 0xbc09f4a0b848a 0x7ba506c46708ca) (w 0x283e117822d03fe 0xac2508c39f109d 0x11921eec3e307ba 0x2ec30f4a1388fe)))) (q (q (q (w 0x119417889d4942b 0x28661028500942f 0x275c50dc3ab12e5 0xcac4174a1d88f2) (w 0x120c4b9482f874a 0x14042964a1f854e 0x13ec120852a9443 0xa9c17c89729447)) (q (w 0x289e120852c944b 0x14a2514c20d0a01 0x91c2974a2b89f2 0x23ea517c481145b) (w 0xc9c4e148fb854e 0x44c2804a31864a 0xb44c14a338916 0x289e2798a26946b))) (q (q (w 0xf3251bc0b101ed 0x10642184a39815a 0x28ee1f580a7054a 0x29c1f382f911f6) (w 0x1d941f686e90eca 0x28f613b828887db 0x1d7a51fc1e9138d 0x160c23289d308a2)) (q (w 0x28ec3b082ef0942 0x139c3b488fb09aa 0x29c1f383ed0a52 0x11463ac86e90eca) (w 0x210433d89fb0a89 0xfb429484e708a2 0x1ba43b280a707ce 0xfb63b285370ed2))))) (q (q (q (q (w 0xfb61f683590d41 0x25f4228c4830e8d 0x1d743a983ed0ec6 0x1d9405382a511f6) (w 0x1a5c3ac43ed8dd2 0x1d9429b83ed0ed2 0x122a1f6c7650a62 0xb4c232458382b2)) (q (w 0xd2417882de8d2f 0x1d8627e852c8dd3 0x213616a884d0795 0x27ee15384f912ed) (w 0x50a51dc3a30561 0xac2520c48508f2 0xb244fb4a4389f2 0x1241a64a45854e))) (q (q (w 0x292605c89aa948f 0x3ea2fbc5a50bed 0xbf41a64a4b816e 0x293e013813e949b) (w 0x199e2f9866709d9 0x147a4b0c32712c1 0xbcc1a44a519302 0xe2c05c83c894a7)) (q (w 0x295e19484cc94ab 0x24d252cc3bf0691 0x884272493586c6 0xac41b3845094b7) (w 0x25961b3896488a3 0x139429c809310f9 0xd3a52ec3c90a5a 0x1bbe169889b0dde)))) (q (q (q (w 0x1c8a528ca510435 0x29861528a5f8592 0x1d1a382c3290e09 0x1c144b34a5794ae) (w 0x1c8c17987468e0b 0xd9e1b382a50a6e 0x3841f9862d01f9 0x25c6193897094c7)) (q (w 0x1002532c2b30775 0xd42533c3cd068e 0xe7c1c842d785ae 0xf2c04a89ee94d3) (w 0xbec4214a6b85a6 0xb2c5094a6d88ca 0x29be0a8813e9427 0x29c6164838b078d))) (q (q (w 0xa94539c2f10e45 0x2236446825894eb 0x39c20c8a730861 0x1d741f6875511f6) (w 0x1d9405382a50ea6 0x1d4e05980fa87db 0xfb63b2853707d9 0xfb23aac1d30451)) (q (w 0x13ec29643ed93d2 0x120c04287648ebb 0x1d9c2b4876308f2 0x1d92042c3ed0ace) (w 0x23cc392852b09e6 0x21426981cd039e 0x159c3b385690ec6 0x1d8c501876907da)))))) (q (q (q (q (q (w 0x2161f687690ad2 0x26621f6c2bb11cd 0x156429448f38162 0x2164f480849407) (w 0x962239c4730d4d 0x27c437449e98b02 0x11e42324a73865e 0x29e61b0896e94ef)) (q (w 0x14ba53dc53712e5 0x104c4a64a7d8496 0x10e021805c94ff 0x14ac02ec3a70a01) (w 0x2a0e06e83f09503 0x2a160158095020d 0x6aa543c26f0a95 0xe7c4284a8982be))) (q (q (w 0x2a2e4b582d50796 0x29ba546c06b0699 0x6aa537c0270342 0x1ac1a84a8f838a) (w 0x2a4e1cf838c9523 0x2a564a28145035d 0x6ba1d2c3a512bd 0x69a494c1ad1252)) (q (w 0x14c43c0495f82f2 0x2cc4784a978efa 0x1cf61cf873c91e3 0x116254cc3250629) (w 0x512423c51f108e 0x4c40d34a9b82aa 0x2a7e23c8468953b 0x1ba550c0dd1231)))) (q (q (q (w 0x2a8e00680070386 0x2a9606c841f01f1 0x1752553c06f0699 0x24ee13789191276) (w 0x1c12554c11f0331 0x11c2004a019402 0xc4c1a48351105e 0x286e50d85289557)) (q (w 0x28ce4b98a3312ed 0xf2a556c8b71551 0x173a557c3c7150a 0x1194235846d023e) (w 0x4440e289088b9f 0x170e2e181989563 0x215e4ab816710ad 0xb544b58a690795))) (q (q (w 0x2ad6049810a9567 0xf2a54cca99069d 0xb72508c34f1422 0x2ade1e683c905e2) (w 0x6ba55cc1390459 0x2a5255dc109020e 0xd3c1a682d300a2 0x2afe298892c957b)) (q (w 0x11942358155027d 0x2b062ef8258827f 0xb544b5839f0795 0x177e2ef82549587) (w 0x11aa325c64b0935 0xb4c09f4ac585a6 0x54c0f7822a958f 0x2b2650781430226))))) (q (q (q (q (w 0x28ca565c1bb0d49 0x1d4425f4acd8592 0x14bc296846d09ce 0x2b3e48a88048ea3) (w 0xb0e14585f70585 0x1fd22fbc8b70329 0x2b4622384490d2e 0xb4c4ad8a111355)) (q (w 0xe7c1df88509423 0xa4421f892295a7 0xbec17983ca8523 0x2b5e141852c95ab) (w 0x283a2adc55b1451 0x66a56ccac9004e 0xa423545df8bbe 0x11d452f4adb804e))) (q (q (w 0x47c3aa4add854a 0x22dc2c0819504aa 0x2b7e23c84668eab 0x2b862d2861106bd) (w 0xc52571c5310fd9 0xbcc4714ae5864e 0x2ba6250854695cf 0xc52575c2f111c5)) (q (w 0x1644914aed854a 0x2840764aef80ae 0x120c26640db81b6 0x19c034869c95e3) (w 0x1c3c03186a895e7 0x23d40424af595e6 0x2be61f088a695ef 0x244a57dc3590985)))) (q (q (q (w 0x143c1dc4afd80d2 0x35c3784aff816e 0x1bf2580c7870e1e 0x2c0e3ca871b01ae) (w 0xd024ccc0b71331 0x2c163e5880d0576 0x16da4a5c94b0b4d 0x18d20b5c16b0aea)) (q (w 0x15d6400800f0012 0x16de0e381c30011 0x2c1e0e381c307dd 0x3c0048109034d) (w 0x3c0048107023a 0x3c004872a9613 0x4745844b0b8f1e 0x69c02389c49613))) (q (q (w 0x4c58549c58356 0x2c260098b089617 0x179a586c3a10721 0x4c38a8009001e) (w 0xcb448f4b0f8e2a 0x69a588c4cf09a6 0xed416d4b1384c2 0x55c0a981a6962b)) (q (w 0x2c662568ab0962f 0x1d6a58dc137035d 0x2b542464b1d8606 0x2c7e4be84d295ab) (w 0x10d2590c2870359 0xcea21ac5790c7e 0xc0c19e433b8606 0x248e01889228c7f))))))))) (q (q (q (q (q (q (q (q (w 0x8ba591c5390d6d 0xdfc1584b25826e 0x2ca61948968964f 0x268a0bbc17704c5) (w 0x106217fc30505fe 0x1c62182c2a5054e 0x26dc05e4b2b8942 0x4ec0d64b2d8792)) (q (w 0xac0d64b2f95b6 0x14144204b31804a 0x14b417d89e29667 0x278c2974b358a56) (w 0x2cd428083a7054e 0x2ce60ce8228966f 0x2cee0d6804902f1 0x55c0a98111162e))) (q (q (w 0x2cf623784be962f 0x11ea59fc2790511 0x2d06153829f12fa 0x10c25a1c24b167d) (w 0x15fc0cc4b4592fa 0x2274262855c8aff 0x2d1e298871c898b 0x13ec2ae82070a55)) (q (w 0x2d2e18187129693 0x1c5a5a6c30307e5 0x1c44463850b08f2 0x1ac0368ab4969f) (w 0x2d460d68229045a 0xb725a9c3a301cd 0x2d561c889f7000e 0x12962b484a10949)))) (q (q (q (w 0x56c5abc2fb091d 0x59c24c4b598a4e 0x2d76240846696b7 0x2a6a5afc8b70c65) (w 0x2d8600380950456 0x2d8e01a8033112d 0x1c8a5b2c2451479 0x238e16f88e3064e)) (q (w 0x1b225b3c2450451 0x2aba5b4c79907aa 0xbe42474b6b805e 0x2dbe122852e96db) (w 0x81426e809b03dd 0x122c26581aa89bb 0xa9c4f34b7185f2 0x2dce102822893cf))) (q (q (w 0x27d41e484dd0455 0x23344414b75848a 0x2de605c85e696ef 0x26fa5bdc137017d) (w 0xa225bec3c705e6 0x2c225bfc1c304fa 0x69a5c0c4d10322 0x24c0f740498092)) (q (w 0x10c25c1c22d0452 0x12cc2ae4b8586a6 0x2e261558415170f 0x2e2e21884c90ab9) (w 0x6b255ec06b1579 0x73458740498092 0xda457a4b8d839e 0x92c1248b0e971f))))) (q (q (q (q (w 0x2e0c12f82289723 0x2b9c5b8834e9727 0xa9418a8830972b 0x2e662428b10972f) (w 0x2e6e1e382f30a5d 0x20fe41f8b330cd9 0x7424b0c96114e5 0x139c1074a7392fa)) (q (w 0x152404f8b3383a6 0x223c33e80ed04ae 0x10f25cec26f0b26 0xec4445443d8532) (w 0x13260c784c8973f 0x1cf2542c2971509 0xeac2ad43c18782 0x12d622584b48ab7))) (q (q (w 0x25c239ec44913c5 0x107c4f24971852e 0x255e2b4895693c7 0x17521f7c01307dd) (w 0x108c57f45d58ad2 0x2bfe08c8b1893cb 0x269258cc0bb1649 0x107434949a5883a)) (q (w 0x276620f89d88d27 0x1a9a4f9c42513e5 0x107c43146a7883a 0x287e1548a1e90c7) (w 0x292a53ac2f714e9 0x4141484a4b8846 0x2c961f18b9a8523 0x27ea147c28f08ed)))) (q (q (q (w 0x11143334477855e 0x27ee0028abc8ccf 0x5aa49dc5691275 0xa5c569416b8202) (w 0x2b4e48a8b34957b 0x20fa59ac1111731 0x15a44e9483f8ad6 0x27fe21089fe93a7)) (q (w 0x186221cc2a50871 0x108c4544619884a 0x128e22184a29153 0x2a2a555c0111555) (w 0x11042384a8b8016 0x23c621188f088e3 0x1d42460c4211181 0x14242e747518ad2))) (q (q (w 0x1cc00280748b9f 0x30400380c280e7 0x30608e83ee80eb 0x29ea061c3e31489) (w 0x46455843e38a66 0x298e20f8a6287df 0x22a24c6c41d1319 0x142c46048a98a0e)) (q (w 0x215e2b488569183 0x2c2a4a2c9451729 0x944f04a7b8f1e 0x2ac645e80f893c3) (w 0x1e42585c137141d 0xa225cac7890a16 0x118454d4b999236 0x9ec1444b9b805e)))))) (q (q (q (q (q (w 0x2e8e5848ba1847e 0x69c024818b02f1 0x2e9e29b8712974b 0xd225d4c23f0511) (w 0x8fc5844bab95ce 0x25bc4fa4bad8486 0x2ec6152891e975f 0x1c925d9c2bb08b1)) (q (w 0x50a392c243047e 0x2e4c5dac1ef000e 0x112c2674bb78402 0xaec4094bb98892) (w 0x155c2674bbb8fa2 0x2efe2708ada977b 0x24225e0c90100e1 0x8b25e1c139025e))) (q (q (w 0x2ec42464bc5804a 0x2f1e09c8ad29763 0x1344e24bc9845a 0x119c1da848e9797) (w 0x2f361ac869c891f 0x2f3e40782bb0f99 0xaac1d0836f0861 0x2e9c38e4bd1854e)) (q (w 0x24825e9c40b174f 0x272424c4037806e 0x10f423249c98b0a 0x2f5e2988b8297ab) (w 0x2f6616082b71345 0x8a2493c06d124d 0x8141154bdb83c2 0x10b45c54bdd8a56)))) (q (q (q (w 0x208a5c5c27b085e 0x2aea5efc80f08de 0x4742db800f0026 0x18725f0c1c3038e) (w 0x70c2db800f0026 0x4c31e45b7838e 0x2f8e4028009001e 0x139258acb1508d5)) (q (w 0x13dc2724be58cb2 0x2f9e27384e489ef 0x8a2589cb1311a1 0xc0c3a74be9825e) (w 0x224c2a4474f81ea 0x9dc13a8b0897d7 0xd241fd894c97db 0x2fc60e68b6497df))) (q (q (w 0x2fce1d385390a01 0x5de006809102ed 0x128a4a4c1cf1291 0x54438344a386ba) (w 0x4c2ba4a3f947e 0x238a5fbc80117eb 0x2f825fcc4310792 0x4c0864bfb80e2)) (q (w 0x2ff62238009001e 0x3025ffc139091d 0x4c0834c0183be 0x301608e800f1807) (w 0x1402603c1c31479 0xd643e64c098746 0x102c3f74c0b8d6e 0x71c1444c0d8e02))))) (q (q (q (q (w 0xeac5194c0f8496 0x122c17c8a529823 0x1ba4149834894a7 0xb5a609c42f0dd3) (w 0xbc1a742d780da 0x305e1c389b6982b 0x255a60cc3d10be9 0x255a492c5d5124a)) (q (w 0x2cac38d4c1b8cc2 0x4cc600822a9657 0x10f42354c1d8056 0x308629a8720983f) (w 0x1b92611c3c3017d 0x2de2612c7130816 0x9c5e24b799632 0xbe417b852e978b))) (q (q (w 0x30a61f080be984f 0x30ae0f481df0a01 0x79c13180910455 0x30be0dd869c985b) (w 0x8aa5d8cbb11621 0x4e41144c318172 0x8b409a8c009867 0xd4c19f4c358456)) (q (w 0x2a065408b6e986f 0x139c4fa4c39890a 0x30f615d870e9877 0x14ba00ec2bb0039) (w 0x120461fc52b00ba 0x2b040cb4c418496 0xb2c1fd83489887 0x311620784110562)))) (q (q (q (w 0x311e1e383f70691 0x1b5c00780130d85 0x194a624c6d70012 0x1fe4009800f0012) (w 0x4c00481089897 0x3c0048730989b 0xa22627c7c50026 0x20ec0cc4c51839e)) (q (w 0x314e263852a9077 0x31562ae842b0a59 0x1bd262bc127101d 0x3e44318c5981ae) (w 0x59c325886a98b7 0xa246298c548c97 0x315623c8a0c98a7 0x113427784fb17e9))) (q (q (w 0xa240e68c5118a6 0x281e2368a0698a3 0x2b3c00985310ae9 0x314413d827d0a22) (w 0x314e06b86fa8aeb 0x314424285530a55 0x13bc29545758aea 0x25060b3894089df)) (q (w 0x15d2628c0e118b1 0x5431a4c598506 0x131462ec00b0022 0x112429184830a4e) (w 0xa1c2674c5f8a62 0x31662ba8c5918be 0x14a427c85591689 0x47422584ab12de))))))) (q (q (q (q (q (q (w 0x9241258c59095a 0xa0c26245598aea 0x25bc2ac85230906 0x112c25684ab023a) (w 0x15d4125824918b2 0x15661818676898b 0x20022bac5310c69 0x14344074c598a62)) (q (w 0x2dc05886d098bf 0x15f6093857c98c3 0x1dac631c1670ef1 0x11341058bf498cb) (w 0x266c267855d039a 0x2c5b54bf58a62 0x5e40d54b6b800a 0x1b92633c005004e))) (q (q (w 0x1c3a634c0dd01c2 0x1f32635c41d083e 0xcfa636cc6b0676 0x1c4c3e08065084a) (w 0x1c3a636cc6d0d5a 0xc0c367876f146e 0x1bb2637cc6b07ea 0x31a43858c7181b2)) (q (w 0x215446a87ed18de 0x205c636860d0c0a 0x8241d783710c0b 0xacc149824d0562) (w 0x10f4233846502a6 0x50463381448413 0x318c0cd414182a6 0x16742bd88a30436)))) (q (q (q (w 0x316c38e41538b36 0x265c10d415382a6 0x54e0a9876b0e16 0x1b2438580b30f11) (w 0x1b1c0598770932f 0x319e38e8c6398c2 0xf2c1b882b30c09 0x54c0568c670792)) (q (w 0x54e3f68c6b10d2 0x181609380b10db1 0x1dbc3518c6911cd 0xf2c15986050ed6) (w 0x181638e80ad18ce 0x315c3bc863f0edd 0x181407d859d0c12 0x1fb463581530e3a))) (q (q (w 0x5045d28af7171e 0xd4c22582310412 0x126a0a0c36d06d2 0x218c1818599128e) (w 0x2c3c5c7873702ce 0x246258a7b189e 0x8fc392800f0026 0x10bc0a08bad0486)) (q (w 0x153c14384d306d2 0x112c24f84ad0956 0x14cc29a84c517ea 0xa045de41418a62) (w 0x65c42d886282a7 0x181600780168413 0x14c41b688011139 0x4c004861c8c7f))))) (q (q (q (q (w 0x18fa392c7f5001e 0x317444e463f823a 0x18fc08d853106da 0x266c26784cd039a) (w 0x5060a981410aaa 0x54e0a08bbd0511 0x2d1a31fc6e70109 0x261c104499b883e)) (q (w 0x1dac3bc81670e12 0x1ada4c3c1cb0362 0x1c741048bad80c6 0x18c0938906977b) (w 0x1a943c8870b0162 0x59c5de4bf58d92 0x2e3c6214bbd97ea 0xcf2621c16718d2))) (q (q (w 0x18fa444c1971112 0x6c40e58533177a 0x205c29a853102a6 0x18fc3f6899b130e) (w 0x10f42998535141a 0x54c0e581cf0a62 0x127c17e849a930f 0x2e3c57a84cd069a)) (q (w 0x228c327886b00be 0x59c634825b0bc2 0x18fc0d88531102e 0x1e5c29981530396) (w 0x72c29889c703a6 0x14d40a08153039e 0x18c2cf8aa49337 0x167e352870b0dda)))) (q (q (q (w 0x22f412d8863113d 0x6642dd85c1111e 0x96c0b38816913f 0x1c625dec5bb111e) (w 0x315e0b386b300c6 0x31a444f8bbd032a 0x10f4233811f0b3e 0x14cc0e5863f0a62)) (q (w 0x227e29a81530362 0x155c6258c430999 0x7340d8826504f6 0x54c0e781cb0c7e) (w 0x31ac2bf4bbd8a66 0x15fe1a98369171e 0xfa405f83a90d1d 0x153c21882f10786))) (q (q (w 0x15fc266844b0aaa 0x74c11580ad177a 0x4f4159859f113e 0x266c2338465023e) (w 0x6c4298843d098a 0x73c0e5863f039a 0x14d4299814102a6 0x153e5db89c68753)) (q (w 0x96c34b81d3138d 0x222c21280d70f82 0x223c45e8c5b0dea 0x18c43585bb0b82) (w 0x1e2c35681670e26 0x14d431f83a90fd2 0x504298843d0a66 0x54c0e581cf0362)))))) (q (q (q (q (q (w 0x54e03182088283 0x1bfa0a0c141130d 0x17dc2d3420981ba 0xbcc17d88288753) (w 0x167e21286948aff 0x86a2fbc5690ac9 0x35c51b463f816e 0x227e03489068d2b)) (q (w 0x19a24c3c62d13b1 0x7e40ed84ed0b9a 0x13b628787de83f3 0x173622684490a51) (w 0x21ac3bc81271015 0x12845ad46698332 0x2ede04983c89337 0xe6a5dec2bb067d))) (q (q (w 0xfca621c56906b2 0x20e42c6488d911a 0x20e603180f88b1b 0x59c0a94c5d81c2) (w 0x31b6031871098cf 0x2932637c18902f1 0x14dc3e94a4d80be 0x31d603581aa98e7)) (q (w 0x2a12163c5fb058d 0xc4c1a645fb8626 0x31e623c852a98ef 0x1bca5aec13116b9) (w 0x27a42d34c7b81ae 0x152c24983f293d3 0x31f6425897c8927 0x3e412c805f1511)))) (q (q (q (w 0x31fe1b084389513 0x2a22640c26f0de5 0xe02641c8550b02 0x12fa642c56918c6) (w 0x14ac2368c630e82 0x321443384f30492 0x1f7439a85690942 0x6c40e581c70386)) (q (w 0xda44cf474181c2 0x1efc2ea87dd190b 0x1f6437986a70816 0x321e3b888670a1a) (w 0x32141b3836913b5 0x1a9c20587bf13c6 0x15a43f087dd0de6 0x1a1464385a70ace))) (q (q (w 0x1e843a08c830c66 0x1f4c07087db0a7e 0x14dc4458c810a6e 0x1d063ef87110f12) (w 0x3f612c889101f9 0x14b24edc6610bed 0x222a643c4f30492 0x3846394c898a6e)) (q (w 0x8040ff88d098e7 0x1d0429887e283ff 0x27cc31689a48e83 0x32360138a9a9917) (w 0x1f7a647c0e70861 0x14c43ef47418e82 0x324e2418b1e9923 0x27ca64ac5331115))))) (q (q (q (q (w 0x59c3ed45a18b42 0x23a44258b1e992f 0x1f643d087d70fba 0x326650e843091d3) (w 0x1a2a64dc4a1097d 0x31cc12c888f1912 0x159c43387890e22 0x1e2464087e30fc2)) (q (w 0x1d043ab8c970fc6 0x49c4744c818f12 0x6ec0cb819b0362 0x9bc56048e9832e) (w 0x1aac03186f311d2 0x23a63888c730ee2 0x594092812112b1 0x325c4744c7382c2))) (q (q (w 0x1d043f187571902 0x252a3a0c7df0f12 0x32443a0475782ce 0x23a663187108e83) (w 0x134a4a5c65b15f5 0x216c0cb4c8186d2 0x281e50385469923 0x2ad264bc16704a9)) (q (w 0x2ae411480491662 0x81459b4c9d8272 0x217c12b4c9f95a6 0x257e024895e9943) (w 0x16b427782fb0b05 0x122c17d852c8b07 0x2742651ca2309f6 0x195c25449d182b6)))) (q (q (q (w 0x11bc34384c28953 0x80410382288caf 0x1a1e28984be840f 0x1912652c4870561) (w 0x4bc5c146458606 0x66408f8b82994f 0x2936526849a9953 0x47c655c0ad0459)) (q (w 0x2b044354cad81f6 0x72c4e34ac182ce 0x208a657c24508f2 0x13040ee4cb18a0e) (w 0x3ec42d819a8983 0x32ce03681ac90b7 0x1306081808b0981 0x19ce05b88530ce5))) (q (q (w 0x214e0c8818d10fd 0x32d65f884851801 0x30aa65bc48108d1 0x156c2964cb98756) (w 0x32ee03289128ab7 0x32f6287850b0eed 0xec463180b50d7d 0x32fe05f822c816b)) (q (w 0x3132660c06901f5 0x1342626c11d001e 0x49c45a4cc3895a 0x41c11448b58a1a) (w 0x1bf406c87ea998b 0x2ab6556822c998f 0xe02664c8551549 0xacc61b4ccb81c2)))))))) (q (q (q (q (q (q (q (w 0x49c41d8458986f 0x169c0568aac9077 0x3743784aad9226 0x4d45c14ccd8f82) (w 0x11142208518999f 0x1bac28487008883 0x334e23c852e99a3 0x119266ac1350e0d)) (q (w 0x271a66bc2990526 0x4c3024cd99802 0x13e429646058012 0x33760aa8b8299b7) (w 0x2062662c10b1989 0xa342cf49339266 0x30ac296428d8516 0x32c665887de99bf))) (q (q (w 0x1872670c4f30a59 0x1f2a671c011002a 0x1dc2672c7c90942 0x1dc665e87d90a1a) (w 0x3c00480130c75 0x243e487880e8c77 0x3c00480130c6d 0x1fec3d78896997b)) (q (w 0x64458848978e7e 0x13cc2954ce7899e 0x27760b389dc99d3 0x133a675c4ab13e1) (w 0x6146264ced8322 0x317e62f877c99df 0x33c63878bbd0e2d 0x18ca679c0d701f1)))) (q (q (q (w 0x131440c4cf59992 0x36430c4cf7902a 0x31743594cf98606 0x1aa267dc7930e32) (w 0x1dca67ec70f18ba 0x1c4267fc7ef0a12 0x30bc38d4cf199e2 0x1c0455087ee985f)) (q (w 0x34063cc8819104e 0x1c7c681c0d71231 0x34163cc88270e02 0x341e3c3886b0f91) (w 0x34263ca81671029 0x342e3cd88630e41 0x34363c08509104d 0x74267accf50d4d))) (q (q (w 0x1c6a687c113022e 0x3446385872110ae 0x1e522efc1670bbd 0x6ec3544acb9596) (w 0x14243cc4d138f96 0x185c1bb4d158ed6 0x1a9406b869a8c2f 0x1e2268bcb030376)) (q (w 0x35c1f64c7b98f6 0x33ee67d87e887db 0x34663bd8509103d 0x346e363850d0db1) (w 0x4c00780090e6d 0x141c05986e09a3b 0x348606b83809a3f 0x1e6265ec7fd1979))))) (q (q (q (q (w 0x3472691c7ef01c2 0x32b40cc4d1d8fca 0x1d72656c8b710aa 0x25fc12b4d258482) (w 0x1abc302497f8f12 0x1b3c58089888c0b 0x2cc03180fa9a4f 0x262403186989a53)) (q (w 0x1c42696c0f91a57 0x3b2697c6ab1072 0x1c1c54040c7818e 0x90c089815102b2) (w 0x1f440348aa48e0f 0x26cc3814d318e06 0x1f9a699c6e30fc6 0x1f4a69ac7d30a16))) (q (q (w 0x1bca69bc7ef0a0e 0x1f6a69cc7010a0e 0x340428386f31542 0x340669b88ad118a) (w 0x2fa69dc2071705 0x271c114822b027a 0x34fe56780c09a7b 0x1a34489862110b9)) (q (w 0x35062988cb090bb 0x29b26a1c3a70791 0x27bc05c8aab021a 0x2aae01d89ab05a6) (w 0x27d26a2cd0b0fe1 0x101626b84e3080a 0x351e295845f09c9 0x35261e3852108c9)))) (q (q (q (w 0x35241e1846116dd 0x8ac5b38d4709aa 0xf0c2354d47880a 0x11841e64d49844a) (w 0x27d42958d49045a 0x10146a384e109b2 0x7346768288879b 0x226c19484d0880b)) (q (w 0x29b41e54ced8dde 0x352626f88429a8f 0x26ac1698ad115ba 0x6ec3564add889e) (w 0x3c407081970fd6 0x59c45b858104b6 0x1ab407086a49a97 0x353607d80f700c6))) (q (q (w 0x4326a7c4d915a5 0x203a6a8c0b90176 0x341440c4d538a0a 0x355603189129a0b) (w 0x355e1228bdd1501 0x351e1698ad11a8d 0x35663cd81671035 0x27bc50285fb1135)) (q (w 0x1a5c536884316da 0x123c22782d315a2 0x28162278d468bf7 0x283c56c8c151591) (w 0x2b660898cce9593 0x336260ac27517ed 0x333e122891517e2 0x119266ccd531045)))))) (q (q (q (q (q (w 0xbec5104d478892 0x77c540848b054e 0x2fda510c245138e 0x4d45c94d5383be) (w 0x90c0e782890226 0x90c0898c389ab7 0x35760aa8b929873 0xa226afcb931415)) (q (w 0x198457d4d6184be 0x27bc1d189f69ac7 0xb4c1e54d6585a6 0x30400488ae9acf) (w 0x1c0406b82589ad3 0x300a6b5c7991266 0x300e007811d0012 0x11bc48ec8411239))) (q (q (w 0x271c0a882889adb 0xa544284d6f8452 0x35ce169895b1ae3 0x2e1e08b827b170d) (w 0x2c421e6c2450799 0x11f608881cf08fa 0x2aaa6bac9ad1589 0x2bd44364aab870e)) (q (w 0x333a6bbc193185e 0x18c5604d799872 0x2c0c37e86b504de 0x35ee4108795102a) (w 0x260e01683c31305 0x7426bec4d90a55 0x31ec6974d7f831e 0x35c66b883509a5f)))) (q (q (q (w 0x1bb46c0c0d90f15 0x361623c8b6e9b07 0x361e687820d1415 0x21040cc8453067d) (w 0x199432d88b70c06 0x282a229c1bb15f6 0x180e088815904fe 0x362648a8b371705)) (q (w 0x33ca6c5c02f0285 0x141432b4cf380c6 0x271c5da8b828caf 0x1ad42508b3c976b) (w 0x205a6c6c6bb0d66 0x268437a4d8f8942 0x253c12d4d919352 0x36440b380f1015a))) (q (q (w 0x175436d494f98b6 0x21ee43d81969b27 0x1fd231dc6f70c75 0x142c3ed4d958a0a) (w 0x19c2ef4d979016 0x1e4435887c70bbf 0x1aac2ef87be9b33 0x177e6cc850b0f12)) (q (w 0x169a497c111125d 0xc4c6624d998eaa 0x17543f54d9b852a 0x144e28985489b3b) (w 0x367e406850b0fb9 0x368637c850b0de5 0x368e5408d870a55 0x1bd437d86450de1))))) (q (q (q (q (w 0x312c55086f68c8b 0x3696007874b1a3a 0x18da6d3c4e3045d 0x18de30e863d1ada) (w 0x1f3a6d4c26f0dfd 0xeea6d5c6b900ce 0x14c41b34bcf979e 0x2d610880b486cf)) (q (w 0x2d021f1c5cd07c5 0x1fd42db4b418552 0x2ef62108bbc8b6f 0x10e219dc41d0675) (w 0x9045ee44398542 0x5de049817697bb 0x310231fc50f0c7d 0x109444f4c418226))) (q (q (w 0x32be2428cae913f 0x31fa59ec56b1679 0x112465a4c7f8542 0x24ae287892a996b) (w 0x242261cc4c51871 0xaa451249099772 0x2f461cf8bd0944b 0x266232ac4430ca9)) (q (w 0xa9c64949998846 0x31ce0818c729927 0x30ba4aec42312b9 0x110c2544d179a2e) (w 0x2e2e08b8b8a8953 0x2bf24acc10312b1 0x14144234afd884a 0x2a061228a80908f)))) (q (q (q (w 0x327a59bc915166d 0x10942d04c9f922a 0x107620e8b4c8b43 0x2d82512c2f71449) (w 0x143c4cc4b4d8136 0x2d8620f8c5c9333 0x19ca62ec29f1925 0x143c4ae46738a1e)) (q (w 0x15f6286857c92bb 0x721cdc5690735 0x5546af401d8842 0x368c51081130e0e) (w 0x1c1e0dd86b68843 0x2ea2510c18b1899 0x1ae2626c27b1a1e 0x3372649c6ab0a0e))) (q (q (w 0x337656a81130486 0x1d5c31c80dd0df5 0x13a411c84a29b5b 0x147c25f84c309d6) (w 0x34a438d44a38a32 0x2192694c6dd0d6a 0x1a6c35e886580c6 0x1acc43286da9b5f)) (q (w 0x1f7c1ea86de9b63 0x1adc43286de9b67 0x21963ef8cb10e3a 0x1c4a61ecc3d0e2d) (w 0x14e429b870b1542 0x1c846dbc7191b6b 0x36e637285a70b02 0x3ec03185390d49))))))) (q (q (q (q (q (q (w 0x265a6ddc691117a 0x34b406b8dbb0a72 0x36e43488daf117a 0xf543714dbb90ca) (w 0x36fe29c8d2e9b7b 0x36e46dd8691117a 0x14e46824db990ca 0x347c07d8599111e)) (q (w 0x340268fc0630a0e 0x166444785390a6e 0x231c6498d1f1b7e 0x2d1c432c8651b72) (w 0x340629a88649927 0x35c4cb8d550d49 0x34bc6968daf1a3f 0x3404697c691117a))) (q (q (w 0x347c6964c939926 0x34063488daf117a 0x21964328d411925 0x264a649c0b31351) (w 0x100c5c24d1f84de 0x64c6bc8420970b 0x1c72210c865048a 0x10862108d019a02)) (q (w 0x6ec6a0c53b0d59 0x35e629d87f09aab 0x34a42368d551935 0x326e12281931b46) (w 0x2b4015885d05b5 0x29dc23383cf085e 0x2fc423c8d85186a 0x3646bc8c9b1682)))) (q (q (q (w 0x23f46d78db11a5a 0x15943488661117a 0x21941228915087a 0x10863ef8d010842) (w 0x59c1d4485d8a6a 0x34bc61787190e16 0x91442e8b83023e 0x108443284c5189a)) (q (w 0x36dc37243a98326 0x169c69785810e42 0x3662210c3a90a72 0x1c643858c2f02ce) (w 0xea4298842090bb 0x3ec2cb84be8753 0x2cc03184a10376 0x209435b8817103a))) (q (q (w 0x32b433244218dbe 0x18c25081bb097e 0x1f8c35587db0fba 0x64c6d1846d0842) (w 0x345534421848a 0x27c44ea80bf0652 0x10bc149802d0562 0x361453b83a71aae)) (q (w 0x10845a08c7908f2 0x91448a8193087a 0xea438e890f10ca 0x18c0dd89068843) (w 0x1b7c35b881d0166 0x6ec0b3887a91fb 0x1f743c48c7b00c6 0x47c47e86ab0fb6))))) (q (q (q (q (w 0x131462685351706 0x9140c9871d0842 0x281c25f442190ca 0x12843aa86650d0a) (w 0x23f60b3871b185e 0x212c58f84f31719 0x1c6447e8b4f18f2 0x1c2c285826f0e2e)) (q (w 0x1c4438687210dca 0x23f629c8245122a 0x18c0dd826f1581 0x1ac43c88911140f) (w 0x31ec5034aa79026 0x1f8c3558a078f12 0x367c6d08aa70a16 0x2f143444aa79b2e))) (q (q (w 0xd4c1ac80bf1a0e 0x2d9c116895703d6 0x167408f86611146 0x1a9403180fb120e) (w 0x9144cb87930f36 0x1d4c35e46898a72 0x21ec2e080d7117a 0x1a623a9c16710d6)) (q (w 0x1d4c031869b1a3e 0x74c12b4b4f82ce 0x166408f888f16ce 0x9bc03189a9120e) (w 0x1bec35980b301ae 0x1d4a5a7cb4f0db6 0x2d3c35d881b00c6 0x1a2629c8d7b0d12)))) (q (q (q (w 0x59c68481bb0d65 0x166444782590ea7 0x2b2c5058d2d04ca 0x14e434481b11a2e) (w 0x18c0dd8ac08d13 0x1f6c50387dc969f 0x1a243f186f30d56 0x2e52344c539154e)) (q (w 0x3ec2cc888f192e 0x177c08f822d015a 0x9940c8896d15ea 0x78c69f81cd1416) (w 0x64c6cb89c703a6 0x34f22efc2450a22 0x13cc26c84050026 0x24c42ef8c7908f2))) (q (q (w 0x14e412289150d12 0x10841d488fd0326 0xea6210853110ca 0x2472210cb690f11) (w 0x37438145df97be 0x1e2c20586ec8d13 0x1c8469987f090cb 0x281e0318aa491fb)) (q (w 0x1c8435d87f10e06 0x1fb450386fe954f 0x2f8a5cac71d0d6e 0x305264dc27704ea) (w 0x5645404c1584ee 0x22f462d4cad8226 0x128459e4d018d22 0x9a421f84349a53)))))) (q (q (q (q (q (w 0x10d6250899b0372 0x24742368a6508d1 0x2996346862107aa 0x215a696c3591779) (w 0x10fc2e34d2f86b2 0x9644cd82690116 0x22e250875702ce 0x24ea134c0d710f5)) (q (w 0xf5436d499b81ba 0x36b43f44d338fb6 0x71c3b247578eae 0x6945e280be9a7b) (w 0x8a4116825d0126 0x44c13f8765025e 0xea469e82890222 0x2dec1154d3d8486))) (q (q (w 0x354c59c8c2d0452 0x177a59cc1c3050e 0xa24118881d1b66 0x34f46588b3916f7) (w 0x2ce641183a90eca 0x1b8c6a9c0d71311 0x2cf425087df0e42 0x35546c7881a9aab)) (q (w 0x355637f880f167a 0x1c6a6abcdbd0fc5 0x1f7436e8b031312 0x196c45e8d551af3) (w 0x35563cb88410d22 0x32c46aa81b116f5 0x35ee0598d2096f7 0x1b843cc871f0e02)))) (q (q (q (w 0x2ce45bd8d978fc2 0x2ffc3b24b399962 0x34f41d48b39087a 0x4e41038b929673) (w 0x8ec649871c96f7 0x7ec0de85870bb6 0x1bfc0a787df0d6e 0x19b42ef883f0882)) (q (w 0x20b434888bd1082 0x32c4346864308de 0x324c37e423b9b66 0x1f745c9c6dd0e36) (w 0x1a4445e880f0476 0x32c460a8d550f2e 0x326c69087988477 0x1c04370871f0166))) (q (q (w 0x8ee658823b0fc2 0x348609c88ff1939 0xa0c142823b010a 0xea41088d3d1672) (w 0x2ce65d889088477 0xda44bc866309a5 0x98c0238071062a 0x4dc10f853b095e)) (q (w 0x5bc0d381ab1786 0x25244688ba91612 0x1c125d8c1cb1772 0x574038897906d2) (w 0x121c12e82271662 0x243458881a70092 0x9dc5f68b7b025e 0x72c5dc8bb10506))))) (q (q (q (q (w 0xfbc21e8ada82bb 0x124480818b00e2 0x2d1212ec1a7035a 0xa9c48b897907f6) (w 0x134c3968663053e 0x2472243cbb906d2 0x203a69ec4d308da 0x1d0c3d987df003a)) (q (w 0x15943e686210c12 0x25f41c98cb10d1a 0x2ee46588d3d06a6 0xf5413786bc803b) (w 0x9bc3c44b6996d2 0x725b4cb690de6 0x1c400888231b66 0x6ac29e83eb090e))) (q (q (w 0x4dc09c818b095e 0x8c4584825d1786 0x2ee44a488d11752 0xea4042815d0396) (w 0x194478401d8476 0x1aec37187d11776 0x2ce212ec7e30e42 0x32c649889090322)) (q (w 0x57400e828316f6 0xea411d80850396 0x5762ef881c803b 0x1fac11dc9a10e35) (w 0x2c3a2efc46f0f2a 0x1cd4624863b1af6 0x364438d4b7b94f6 0x15242a388650942)))) (q (q (q (w 0x177c28c8b691a66 0x19b433d88bd11fa 0x1394420869109ce 0x2fc29b80950cb2) (w 0x8a41158137015a 0x14664308b7b03c6 0x244438b80b30701 0x218428c87d90db2)) (q (w 0x70c0e382871b2e 0xea400e8539010a 0x1384114451990c2 0x71c28c8bff0272) (w 0xea400e8085050e 0x12945c285d48a33 0x23f61e78b690bbf 0x35b42378d331aae))) (q (q (w 0x1be4649871696f7 0x2e163ec87910db2 0x2e4e3ee8b930f29 0x1e643808c930e3d) (w 0x2dec3f0c7e10dc2 0x19ec45e8b851726 0xa2411888410d22 0x7443085190a72)) (q (w 0x34f61ae85f296f7 0x35560de810f063e 0x3ea6abc0770949 0x1c2c25284a300ee) (w 0x1b243c986a5132e 0x12946aa84a29af7 0x110438c869d0baa 0x1bec6ab84a28883)))))))))) (q (q (q (q (q (w 0x2cc64989130d36 0x22f4420866d0cb6 0x1dc07c4d558d22 0x1aac63d84a50946) (w 0x8e42208d550fb6 0x210433d866d0cb6 0x2cf211cc691117a 0x128425280f900ee)) (q (w 0x1af435f86db01ae 0x13a46bd82390d32 0x22f4420866d0cb6 0x11bc416882b0d22) (w 0x20fc0fd868d0c86 0x324c39042399ada 0x1f8c38186e30f36 0x8e447e8d328883))) (q (q (w 0x2e4c22087e108de 0x1a4433d88bd170a 0x7443085391082 0x1afa11ccb7b04ca) (w 0x244c388871f14ca 0x3f41378d388883 0x231469b88c701c2 0x8bc0568441115a)) (q (w 0x8c41218bff09c2 0x69c02f8c9d02be 0x4e429b81ad11fe 0x14e404285190472) (w 0x303211cc01d0752 0x2342220ca870a6e 0xee2251c1cb1962 0x33c228cc789132e)))) (q (q (q (w 0xd4c1b4851918b6 0x11b427284d306e2 0x1884422891d09ce 0x22f42b286090d1a) (w 0x30942a545198d22 0x14642108b6918b6 0x19ec45e87e11a8a 0x196443088410d22)) (q (w 0x6ac10f805f0396 0x242424f818b174a 0x8c411f82431612 0x10860e58bb90946) (w 0x2ce428cc15512bd 0x14dc21047e19622 0x8e41d48539010a 0x2efc1174421803a))) (q (q (w 0x72c09c81ad1662 0x6b40bc8bc1108b 0x72c09c81a70092 0xea42108539010a) (w 0x21200ec01d0472 0x2ab211cc5390946 0x1ae438f842180c6 0x1ac42108716915b)) (q (w 0x3634210871c918b 0x210432d88ad118a 0x363c59e48ad99b2 0x231e40082b0918b) (w 0x22b645687071039 0x2f7c47ecd8f097d 0x209466c88410cb6 0x14e43b2881d0e0e))))) (q (q (q (q (w 0x8a40978bf68e0f 0x3643a7491d84be 0xa2413a891c8e9f 0x312c6948cbc923b) (w 0x29960e381b10b6e 0x9d413180d10701 0x8a4056819d0e3a 0x196c53281df0456)) (q (w 0x336448e8c071082 0x1c1c4128823180e 0x29960e18a64923b 0xf2413180991389) (w 0x69c111821f119e 0xf3c32d801d14ca 0x2fdc0b7827702ba 0x2474118823f0486))) (q (q (w 0x2663838cd91082 0x2092131c2b31375 0x26629c88230132 0x2ed2383c8ad0ec9) (w 0x2992456cb8302a2 0x64c45f8cbd13b6 0x1c6248ec1c3038e 0x12843c986fb1352)) (q (w 0x169c42a880f167a 0x209466c88410cb6 0x31da4ddc81d015a 0x2bec2618ce506a6) (w 0x203c6c6846f167a 0x209466c88410cb6 0x4dc0d0810b0a7a 0x20744dd8a0f119e)))) (q (q (q (w 0x24740d8801d03c2 0x8aa4e2ccd90132 0x6c438389c51376 0x1162383c8230132) (w 0x47c112809b13be 0x26ee1008b8303de 0x27163c989a90df5 0xce417184e90585)) (q (w 0x17542528547063e 0x10fc4e2801f0942 0x1c7422b84591226 0x8ac11480ad023e) (w 0x21541d8846f1376 0x190c420867b0b4e 0x203c40e82650d1a 0xa24412882319b2))) (q (w 0x7e383801d0132 0x205c3cb8da90bbd 0x21040ae83cf0cf6 0x264237882519b2) (w 0x203c40e801f0462 0x1f9046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(14,9298276023517228040286),(15,623996742129952887600101458014),(17,127242025229758921382625287),(27,3122293541407430269144091266337316039026720785),(29,1040449725516931207),(32,126033247002113479417102347),(33,11543896205),(36,96768768655499),(39,114363102093451),(46,1135041812513890484),(57,13825851535),(58,14362787991),(66,11677712430),(69,19084608564093071966602241492321047840042966400555072920846376),(76,623996742056120851669489549406),(83,133604085973038),(90,5838921751),(96,1026919683100868776),(97,9187568539678377894089),(99,703177750891737809656326856727),(109,85837127803408787347546131),(114,14631256219),(115,1026937277300465858),(126,232750863449850680044907839502),(131,873790146729820294),(132,873792345753075846),(133,873796743799586950),(134,124804368777350),(135,14905419600110310195234),(142,107214464712872),(149,10847144907794660253702),(150,10847144912192706764806),(159,8523413684433464967302),(160,16980517096),(161,1035923583082487942),(162,1035927981128999046),(166,59822521210100598451387586619736916038),(169,27505239328232134907518993),(181,163425616307353245215308726278),(182,10994736874783114616842),(186,102266259734699),(187,6936818040514165268627),(188,102266125508746),(220,13577348635934796931113),(237,1378131176279400466),(238,1378133375302656018),(246,837769598330101906),(247,1089973376486105234),(252,4427745545029807398930),(255,132503299317935),(257,837771247530205330),(259,103916131229862),(260,133047014350875),(284,623996742166850879347214762030),(285,10552618535651190988822),(302,76170813101879122677645400),(305,118761684787223),(308,232750560812589930811790434318),(326,355821206282387470),(327,30226318708694410943070226),(328,29922832695026112912244742),(334,14794739153262386675778),(354,12027736546106405347334),(355,15053002578592818323462),(363,1040445326933483655),(365,963883583378350214),(366,1035941177416278150),(367,69521130771167260737863874),(378,113643491664804369251631160),(383,2028466291749516073564784185065478),(386,138553297944777),(389,12175256455500821782538),(390,12175328513094859710474),(394,119860459298954),(395,119860593516682),(408,8154384220769223819403),(413,12322906976431257542726),(435,133606837706953),(443,1522263958689046546),(444,1522266157712302098),(448,4722897959304802025494),(452,986407080079573139),(454,981902380739747986),(455,1089988771796639890),(456,1089990970819895442),(461,37783285803524145237590064),(466,8412710713540291920066),(468,963870934161932335),(474,127008761258150),(475,828762948696940713),(480,119861331779735),(486,1121529913381937335),(494,9187505488733838868674),(497,1121523865262686420),(502,255041945181199823415533608977),(503,9150670557827942441133),(514,132506721910957),(525,190773858320478),(526,12765628834750780792858),(528,3732416491816265889821192767135761),(531,15052971055595389567006),(538,4237642543515028428393549876454362307396730914),(539,23757406307),(540,8486488679886492393677),(541,133056142303399),(542,1982691),(544,7707929741094086780803828830134301),(552,623997044324460250020454170818),(553,21269940102366528084781210145596252174),(557,75264118741673954950840514),(568,2454431560583041301546289728946210),(569,2535566148037980298538850506194958),(570,118211527385238),(571,9335174029561080512725),(573,1135039612752363721),(574,138554640228521),(579,5111781311225973615908502998745255),(581,1080992019110232232),(582,1117020816129196200),(583,9150666051479267508390),(585,517286689427102108695301729244003095109658),(593,76171477306276164461330607),(594,37783285803524145908793424),(595,13429734148749316948012),(596,307042983687456028022492430370),(600,138554573168812),(601,131957301805228),(602,138554371711148),(608,19949416080169151672434694),(610,16980582641),(612,15906513073),(622,134704335896755),(630,133055269232695),(631,1139547611231748280),(634,69288544868723627682199118585463791642),(635,8966135550450710519986),(639,1117027414004367540),(640,1135041812513849524),(641,1135043461982617780),(649,940873120095347696467213779004),(652,8597020504648110669993),(679,599232499222458924788975255720),(684,32342160285471893740576790),(685,9187568541327712297144),(690,233105055989854),(694,1819525176280154224),(695,14351864145614343323654),(696,8486466158039661658246),(697,128451098641342737766514699),(698,139098019938438),(699,15089733908562725388294),(700,15089887040847405711394),(701,3449143),(702,31435871654542306642878486),(703,1094502817254269129),(704,3547451),(705,76473745663680668939780273),(706,14315123789751604543522),(707,14499591230488700059682),(708,14647165183078376472610),(709,3481873),(710,2351385),(711,3449113),(712,3547417),(713,3416349),(714,3547421),(715,3023135),(719,2914918868503522131982),(720,4722897951058464817169),(721,14794739135668052885538),(722,14499591248083033849922),(723,237503102500958),(724,1801510777770672240),(725,3187043),(726,1139547611231617208),(728,3285287),(731,1035926882221416550),(732,3383599),(735,117659421892654),(737,316946806048744545341571121166),(739,30225137972940911122120722),(741,10551947485560401289245),(742,16711983320),(743,4685796227187843842207020426387478),(744,626472622171585122908373622984),(745,3121439),(746,14020088508102268911676),(747,10588962553855329222678),(748,3547447),(750,3383611),(751,7707850477267891848902857819144252),(754,981853444283801659),(755,80273610948638),(756,3252579),(757,2028448957264014187361744988487686),(758,3252563),(759,14647165200672710262850),(760,3285357),(761,14942313105852063088706),(762,15052993570294320398402),(763,1909594969401598046),(764,3318087),(765,5030636817228700979763500968902807),(766,3187019),(768,3318091),(769,76171514163711325404299433),(770,98967590600720),(772,3481935),(773,936862535235518598),(778,3318097),(779,1751947539684941842),(780,4169319985712931749905),(782,1035908187906162790),(783,1040450275608019079),(784,3449175),(786,3514711),(789,3383643),(790,2842911),(792,3514715),(794,133050705985670),(795,337599989490760232276095333974351301771320),(796,38689980082640883326271514),(797,98967590600732),(798,1116972981198831736),(799,11437373169657520111647),(800,279805884750263087619675389990),(801,3449191),(802,109415830383340978501443612),(804,3383659),(805,32644945066125572801159182),(807,3481963),(809,80273610948714),(810,277331515939597768003812868140),(811,38690090848697360352673840),(812,1884387),(816,3481969),(817,136355079839911),(819,36272091504896278249619508),(820,91282385702865980080119822),(821,136355885326525),(823,2596457950851595156754838317662264),(824,309521583996834513706558095408),(825,3209985700644520189978),(827,3394610777814538117142),(828,64685206127272410331078795),(830,3416445),(831,36572035410387666129330190),(835,911162559004915608981729017904),(836,1134975281925677083),(837,228707009478750),(838,230906032734302),(839,4949472500775224442290482588057747),(840,235304079245406),(841,100949254004974105169363023),(842,86441664356074460052430873),(843,1044962122311327951),(847,2842959),(851,104576695564619044209549341),(865,80273610948632),(883,119858445148206),(884,8486479672687237652682),(887,8523377664984039940300),(898,623996742093014362358575358152),(913,981899081869263046),(914,1035926881885814886),(915,819735405792378934),(917,837749804301860922),(918,623996742093014362358575366344),(920,927821796849270862),(922,963869287847886934),(923,981864992377716826),(925,11585118278274758623261),(926,1080992019110232231),(928,117660227911766),(930,1085489020191482032),(931,1135039612819472588),(933,1135006073687965820),(934,1094492920239800467),(935,2170450587824128617940059114618894),(936,616559428347343398083389521968),(937,8855274857350157426731),(938,1072111691360620170398830813226),(939,539780547108508440739344433199),(941,316950432973840415854866948125),(942,1139547609419415733),(944,1121515068766748853),(952,126458199982199),(978,68916704772860842610278535),(1008,623996742093014339266683461804),(1044,1094495120471548102),(1045,1612353544764842051),(1046,1612353544764842019),(1047,1026942225639678146),(1048,113813011112078),(1049,118761685925959),(1050,11142049619144025038865),(1051,3383655),(1052,10551960974367440191505),(1053,292185285143004286632610619406),(1054,3449209),(1055,4464634545523806421080),(1056,227057742037086),(1057,74962256293719262832951494),(1058,8966203114338913738887),(1059,316949223900487379383126261798),(1060,3481959),(1061,1121529914053157077),(1062,972895730972352647),(1063,1026940026280878283),(1064,68916778559838786648817806),(1065,1121528813870096557),(1066,3547423),(1067,309519165923712734181814820878),(1068,1661854653933240358),(1069,28411490944058791454490638),(1070,39880612857351002933978335751518412830),(1071,101167351095319),(1072,136354878636151),(1073,1288079525166702606),(1074,981886981737521210),(1075,136353804632183),(1076,136354878374007),(1077,11142315338119512449038),(1078,91280762353385084899541006),(1079,932354531118465040),(1080,76171514199764864455123152),(1081,936862535705477259),(1082,1135043461982617785),(1083,132506722082992),(1084,309521583996834513706021339174),(1085,28411527860067136033734670),(1086,837771247731761298),(1087,1121528814205984944),(1088,1044962122311065775),(1089,963850593868234838),(1090,10589007627788848169020),(1091,3514703),(1092,232756908816962640674497576974),(1093,14631485535),(1094,232760536037143348928926007322),(1095,3416379),(1096,2580767),(1097,3121499),(1098,1134987379708313724),(1099,594245071879327059109264850984),(1100,8412710713539755106498),(1101,1040449725382910154),(1102,1139536064882999490),(1103,2914801762269296582678),(1104,1085494516071653546),(1105,3481903),(1106,138552827412575),(1107,14362984543),(1108,4464503924087350042638),(1109,292182262275129497287248789526),(1110,599232499111769452597506089134),(1111,8486326530506415587462),(1112,1117005969500332110),(1113,117659958960158),(1114,38689426680315922522431502),(1115,3547439),(1116,792729753295634571),(1117,1040432131183337622),(1118,3514655),(1119,1135006074023149614),(1120,255042247670909128711262617617),(1121,14315123807345938333762),(1122,111230104191694040954888240),(1123,1089987671748051138),(1124,136347428249630),(1125,136351656632350),(1126,7932924192900087103622),(1127,14430003350),(1128,132503769120943),(1129,292171985335607490481387421718),(1130,3416411),(1131,138547123134494),(1132,9187573055923462799573),(1133,1040449725382910094),(1134,1950075682826665998),(1135,1116990023025008686),(1136,1139547611231748312),(1137,4665501444231601647912746288169094),(1138,2744607),(1139,2951834874649078087697),(1140,117659958689815),(1141,1085494517078286505),(1142,138554572283928),(1143,15369683039),(1144,35666558697440186103701518),(1145,292182261094393750386645344270),(1146,113261375381550),(1147,14362894431),(1148,1040432130981970062),(1149,14295613486),(1150,111230104205207038860263472),(1151,15503745190),(1152,1085481321395232934),(1153,136354072559711),(1154,108203325499062034197168166),(1155,28411527860064937010446350),(1156,9150670557827942449320),(1157,134702658117778),(1158,100617059377294),(1159,133056343752823),(1160,126456320278555),(1161,4722897959304801992718),(1162,16711983288),(1163,132505715417264),(1164,94905289007684416478355482),(1165,136351858475181),(1166,5111761500858954182307721321037918),(1167,138554371571884),(1168,3122240455364105195389349438561857214248787978),(1169,136123913954134861145157962233594213646345),(1170,37783101309053563100954672),(1171,936862533691826311),(1172,837765749099577482),(1173,11437373169657520209951),(1174,9297996783847455719596),(1175,9298244482926741192873),(1176,1135039609732268201),(1177,1116994973847191595),(1178,8892357580805304344770),(1179,11142297321521912561678),(1180,569518312424587249826945130696),(1181,309519165923766777377276010522),(1182,96216797241383),(1183,1117027414004408500),(1184,32644945066126123295170586),(1185,103915594293390),(1186,576949579437753854169768378502),(1187,3416427),(1188,132503769112745),(1189,124524082295753612439453713),(1190,132505916866767),(1191,52178000143502066857334016646756818975),(1192,8412683686994054316182),(1193,118211393167510),(1194,8412683685344585539734),(1195,13577366650333239574576),(1196,2028404386284037923462673126735878),(1197,1040449725315760270),(1198,3247018808627060531226),(1199,837766299459616934),(1200,338961285071564354922259188350926911504578),(1201,8412710711340798976150),(1202,1085485721589465289),(1203,74962293209726508034818248),(1204,1026940026482163906),(1205,968389382498336903),(1206,132506990534832),(1207,1121521666105114818),(1208,1026942225236975816),(1209,76171514204269013838266580),(1210,1026942225773822146),(1211,75264635363109006095352008),(1212,132505044336838),(1213,8966158070098450620623),(1214,1085492868750647490),(1215,94908720584037108189462578),(1216,127006881423399),(1217,119310837670039),(1218,1094495120471548054),(1219,10588994098295986184221),(1220,1288077324264357913),(1221,1288108114817835034),(1222,38689980141205272815878223),(1223,84629271881429188815798289),(1224,1292566082363932698),(1225,26296350451642499535708185),(1226,136903627784342),(1227,117660226895895),(1228,3209985700644520189966),(1229,309519165923766794970267508765),(1230,13356005721448725102666),(1231,1121528813870252208),(1232,1288079525166702614),(1233,2028466291749516060052333485178886),(1234,104576031414278396255133725),(1235,9298244508218461757648),(1236,10551960980964509982742),(1237,1040449725517127830),(1238,936862535235518631),(1239,1085494518957400233),(1240,1035925232752582790),(1241,10551947485558790660121),(1242,38689980082638684034580502),(1243,118761685926023),(1244,114363102478471),(1246,132505044336775),(1247,69521204589670402503540930),(1248,75264635363109006095343816),(1249,136903963369680),(1251,8486331036855090659496),(1252,60149757574454637334357633767800373282),(1253,15906570445),(1254,118761685434451),(1255,950360688727310483),(1256,1040455771153162409),(1257,37783212016548400826384464),(1258,70126220951341723301773506),(1259,1121530463808970968),(1260,12765709898993713274909),(1262,94904624852840169098043423),(1264,118211594018951),(1265,12765561280205473407007),(1266,12617969311018801094687),(1267,131955691233486),(1268,38689980082640883326205978),(1269,69521167687175055829696706),(1270,114852675792886373922201692),(1271,1040450275608510671),(1272,1121528814205984976),(1273,1288072926217846801),(1274,136905573990583),(1275,8929206035155875692742),(1276,1085494518957662409),(1277,7933036814229268979851),(1278,132506990485703),(1279,846851936530965895563809734663),(1280,5111781311225973656446397471883467),(1281,9335174027911947329752),(1282,74962256293718162583183510),(1283,10551947463568558104593),(1284,2150183021712667094620374800023562),(1285,136901815623856),(1286,8560329705972183711912),(1287,8929061901822569136274),(1288,8523422700980246069390),(1289,1121523315976560841),(1290,1040450275608289415),(1291,70126220951343373106135234),(1292,1135041812513849523),(1293,76171514204269013838307544),(1294,623997044361412295409798979800),(1295,9298280542513911234761),(1296,1067478468093370536),(1297,1139547610493149365),(1298,1135044011537080521),(1299,1121529912375042229),(1300,1135041812513849533),(1301,1139547610493419733),(1302,1121523865061089449),(1303,1121523315305275561),(1304,136903627743435),(1305,5111783787408652626005325860470984),(1306,977398780709626007),(1307,10551960978765486702617),(1308,118211594469399),(1309,9039931532844889342146),(1310,102816686669997),(1311,73450729886136926427553966),(1312,9187564044322335940742),(1313,76473745672681269380055234),(1314,8929206035155875651785),(1315,936862535503929483),(1316,8523364151436311453843),(1317,1288077325875011598),(1318,109415461452963107158966287),(1319,819750800968704143),(1320,511836192119654995928174181828749955620886),(1321,8855486620551492485288),(1322,1094493471136735379),(1323,1135039612819472587),(1324,8006855317922267128010),(1325,73753441132041179422449815),(1326,616567893005251421379734683830),(1327,8043748804420351656137),(1328,981902930227093705),(1329,27808651491856696255627278),(1331,544759813907237043329574289551),(1332,1089990971155439762),(1333,1040450275608486035),(1334,74962256293719262833090758),(1335,100067437764751),(1336,8966090515553747280019),(1337,564564738694185799157019934888),(1338,119861331747017),(1339,1121528813870399686),(1340,9187505488733436240066),(1341,837768498281513018),(1342,136904768684201),(1343,1139543211574493391),(1344,9298280542513306984628),(1345,104575551798932480008347677),(1346,116009685147786),(1347,114852675792881974466011165),(1348,6369384770448288597477515514339354),(1349,8412683685340961161351),(1350,936862535503962251),(1351,1085463729074946190),(1352,932356186829086859),(1353,981904030141407378),(1354,8486322025257252274310),(1355,12214829110),(1356,8043712772873949134986),(1357,1049465169229701254),(1358,1040428282691272873),(1359,1121528813870170278),(1360,94905289007702009469853725),(1361,97318390096015),(1362,1288079523287638030),(1363,1288168046523809839),(1364,1360178899908419598),(1365,5030639293108779559533449582338231),(1367,7969961822627082592394),(1368,1932095919269036046),(1369,73148055835488931839885447),(1370,873796744135131270),(1371,8486470663288824971398),(1372,1040432681274695830),(1373,7158124910807975280774),(1374,8412692696942356586638),(1375,8965955390520683790508),(1376,32340979549718945017839630),(1377,968391031765778567),(1378,1040455773166624934),(1379,69823804979453883109982342),(1380,4908912639373555927299068930474130),(1381,1080966169043017775),(1382,343046002986612181501834276447680315646151),(1383,15369437304),(1384,125908511481958),(1385,9187577558973266985127),(1386,9150634525731381903510),(1387,136905573990589),(1388,8929264565456276480169),(1389,127008760782983),(1390,614091710584567811828033904790),(1391,1121528813870399654),(1392,277328795044833386145847509058),(1393,16980328538),(1394,121510666264714),(1395,1049465171377447046),(1396,114852675792886373922201660),(1397,1035947225669755014),(1398,119860392173706),(1399,16616688715103144019930474951534026758),(1400,1121528814205796553),(1401,5301985295),(1402,13824811023),(1403,13825851438),(1404,136903761969247),(1405,111225898279992691517685777),(1406,4722897951059538599958),(1407,9335169526511208620205),(1408,113262180548635),(1409,131953878499355),(1410,6774919088359350094984720541106190),(1411,68915929865480813361356946),(1412,8412526042313250930856),(1413,73146875099735434166681735),(1414,1089992620489990290),(1415,98967590600734),(1416,1135039612819210412),(1417,8892172917825204510886),(1418,8523413693231168536710),(1419,102266997956777),(1420,968374537145409671),(1421,824254950485901447),(1422,2596457946922180315549132560752669),(1423,8892375604000108069040),(1424,101716570980494),(1425,1531920),(1426,1121514518809747640),(1427,68916704768357243050016915),(1428,8744783630964809621698),(1429,131949784834078),(1430,972895731106365586),(1431,1040455770549117063),(1432,96768768532615),(1433,6936804533561962962995),(1434,1135044011469701289),(1435,623997044361407791257462669479),(1436,76171477306276163790143656),(1437,6862981525173181964454),(1438,13577348635934797389872),(1439,139100771778736),(1440,138554640228553),(1441,1139547607473193129),(1442,8892357585203820658882),(1443,2072606),(1444,9335174027362191507637),(1445,981843547941068830),(1446,8597218682273772396691),(1447,279806789858045660521390358545),(1448,62569069330520607659778214),(1449,9039931532845224943810),(1450,4908912642396202648349303235002568),(1451,1117024664621359272),(1452,131957033476281),(1453,13355929156955920621615),(1454,1121523315976298665),(1455,2842927),(1456,10551947470166701629457),(1457,16617053857904990317674203731435069449),(1458,1121499123834814637),(1459,136901480038566),(1461,118761685573767),(1462,1117024664621293736),(1463,136904768684215),(1464,70428415436174596618125454),(1465,1103483076057931942),(1466,9187451444436852465814),(1467,6752183951195412414550),(1468,64986515114354246910296094),(1470,70428415467721786926940354),(1471,139100570378413),(1472,596756015381968140324941717672),(1473,8929061902373466046630),(1475,9335151511562272473269),(1476,9335151511561802580140),(1477,1139544860170559665),(1478,132503232192542),(1479,132505177284623),(1480,136901614207006),(1482,157246404902959),(1483,981898531710288010),(1484,1116996073896149165),(1485,128106460790951),(1486,69289822828910869462437631637948964890),(1487,14630510679),(1488,139100503318704),(1489,76472970630178407433207976),(1490,1067455378080784550),(1491,737310),(1492,103366375415984),(1493,70428415458710739180142726),(1494,133044061331471),(1495,9187577552374452469943),(1496,9150670531436777758895),(1497,108203214755541698524864550),(1498,599232499111769452597506064552),(1499,972895731106341011),(1500,16175112368),(1501,9298194954321929101383),(1502,12322888959833724805134),(1505,614091105974070521880817033383),(1506,101167351849095),(1507,75264635363083714307678375),(1508,75264635363083714307678358),(1509,7158129430351393734795),(1510,62127843434526),(1511,6937183316948720626918995979329558),(1512,131955691249870),(1513,68725718106141),(1514,133056478109894),(1515,9334890271995076182182),(1516,2089335804690251633263741172465674),(1517,828762948898177171),(1518,1121523862846480534),(1519,1117025763930808425),(1520,1026919682966675598),(1521,1116991675178483832),(1522,1099011915177935026),(1523,1094498968359288949),(1524,828762948696924329),(1525,12802616916633994362940),(1526,8412566580757278351528),(1527,8892317050607614156998),(1528,1121528810917257389),(1529,1135041810835923124),(1530,69520097240006852000219183),(1531,133052987965608),(1532,38219726978963500661728810022156288134),(1533,68916372587337482744447110),(1534,124806650757288),(1535,74962256293718160435437736),(1536,8412557571359201657000),(1537,1026919682631073959),(1538,8412526040113757872262),(1539,102816686661805),(1540,1135041812513841332),(1541,133054732312657),(1542,1117012562744901725),(1543,136901815558313),(1544,41875732793879927379801613684080050376),(1545,1035947225669820618),(1546,133053592068264),(1547,1094495120471548039),(1548,1010189298486272970121208676377),(1549,15680295474736128458800),(1550,68915671629080378624761991),(1551,133056410730662),(1552,12550373406),(1553,977390530680995974),(1555,136903225057464),(1556,1121515614361501830),(1557,9298262511619103187123),(1558,6936818046012461760659),(1559,131944684052510),(1560,968375087236792467),(1561,1040432681274720431),(1562,69823878640316744065187990),(1563,12323366402967816757262),(1564,1121529364296949929),(1565,136903694671989),(1566,1035941169831927838),(1567,9298280542513306992820),(1568,1135044011537260713),(1569,309520677302469797786270695441),(1570,69823878793458374527279298),(1571,66801232180508277658476742),(1572,98967590600728),(1573,98967590600810),(1574,1139542659402473646),(1575,927840490828922958),(1576,119850727104539),(1577,58278075949083),(1578,75264524642109965081100456),(1579,32438747488271),(1580,2072805),(1581,10552519446561636474894),(1582,1121528813668868272),(1583,133056343490679),(1584,117651435413527),(1585,117659958239255),(1586,837769589873303595),(1587,32342123247851515010080785),(1588,6107389979),(1589,13825204315),(1590,963817602411536399),(1591,102266058154122),(1592,837719562362544155),(1593,247607957310063223079140941863),(1594,932341891634380939),(1596,1121530463808970936),(1597,963872580610285595),(1598,75264598474125008059375810),(1599,1035948325181448397),(1600,132506722099376),(1601,1072109273213986158898953052186),(1602,1121528813870244016),(1603,136905506881717),(1604,16309207135),(1605,264946977058585738129508089873),(1606,1049465169229701263),(1607,8412706208291061620930),(1608,1292559484488859662),(1610,16980295775),(1611,11585037196439035723823),(1612,623997044361412295409798938832),(1613,1116996623987441784),(1614,8523269561548874842287),(1615,623997044361407791257462661287),(1616,94907466065759236446699543),(1617,626472924366146514227314466984),(1618,72846377841457033391915177),(1619,73146875104243433854066857),(1620,6125886919503658430242193880244238),(1621,101167352037399),(1622,9298280542510018601129),(1623,9187564044322940010673),(1625,932341891634348167),(1626,9187564044323208487091),(1627,1121523314097201318),(1628,9298262516566905512115),(1629,38689980082651326807457809),(1630,1080962878159519856),(1631,7896035226495579472006),(1632,10551960991960700018710),(1633,1139543210835968173),(1634,7158165463545855164550),(1635,1080983764852793371),(1636,1950108668511100942),(1637,38689980082657925756346390),(1638,981897973699403803),(1639,75264524637584925044097192),(1640,136351656632348),(1641,1121528813870317752),(1642,8966158054153451397289),(1643,15571148995),(1644,136355684073591),(1645,1139547609419653304),(1646,614091408094853985887965339798),(1647,623997043402050974995499638963),(1648,1121529912375050421),(1649,126456924520550),(1650,1080977168656080974),(1651,1135039612819316912),(1652,1121529913448792245),(1653,9335174030110903369933),(1654,72846304009446391815987376),(1655,1026919682966642856),(1657,86441664356070062005919761),(1658,37782879876059934434238478),(1659,139096274894954),(1660,34156102417216046910119953),(1661,10552519497142325985327),(1662,86445796584392752313622575),(1663,1117012566570098778),(1664,65891180066956596702601230),(1665,94905289007684416478371869),(1666,11585690321747620855855),(1667,91281500277175285891588110),(1668,1080966172666880043),(1669,10552672619530864517134),(1670,1135043457754038391),(1671,131953543487662),(1672,5111761487558076504993050994655246),(1673,1080977165501472815),(1674,1116994974384054330),(1675,1080966168439021595),(1676,1117024661198004336),(1677,126456051982360),(1678,981883686357368922),(1679,37782141862161457011204121),(1680,1040432681274704047),(1681,9150566947541339070491),(1682,1139547609419407541),(1683,10552465453945522339871),(1685,10551929449170048598031),(1686,100949475365900790123339790),(1687,2535581007247017824929279593553934),(1688,86447494189268834672042015),(1690,1035947775424913498),(1693,8929075414271926919334),(1694,1002765587665289297588407255057),(1695,6789212565475876470904),(1696,12550094864),(1697,1103500120501665942),(1698,10552672637127211581454),(1699,127008962789574),(1700,614091710584567817325323550918),(1701,8782877635490435314070044211929111),(1702,86446239720583334247784470),(1703,75264598469620855723155623),(1704,1022435325195247754),(1705,10551929455767118389273),(1708,1135009369000632363),(1709,1090003616478453929),(1710,73148609120704910645952681),(1711,75264561323905290379591846),(1712,102816686694576),(1713,128453091209501157257248785),(1714,74055635715979087561023695),(1715,1040450275608486038),(1716,569521333595312034896233693334),(1717,94909827262574146408120351),(1718,316949224417041257691215495224),(1719,8486349051803691532462),(1720,8412692695292820635790),(1721,69823878775441777262977166),(1722,69823804979454434543714478),(1723,91282754745903668275830814),(1724,1288161449186115696),(1726,1121529913448792243),(1727,1080994214576505000),(1728,8043618117555973234715),(1729,981886977240719387),(1730,1121528813870317751),(1731,9187582062569740214446),(1732,5111783787408652625982233968566452),(1733,1035937327380496551),(1736,10552519446561636474902),(1737,14020088508101262016536),(1738,126459206115447),(1741,66196326490279354777616518),(1742,940906973449409311594649436220),(1743,1080990368768385136),(1744,126458199466012),(1746,6369300603219523116353315735560239),(1747,1094490720210043030),(1749,1117005965338992655),(1754,94909642520376993504280605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21920aec74f0f15 0x22c161c54b0a6e 0x6c40da828904ca 0x22e2508b3d0372) (w 0x2b439089a90e05 0x22dc0ca811f045a 0x6ec35d41b590aa 0x1e6c6ac81b50373)) (q (w 0x22c29b8cfa836b 0x160442a8211036a 0x210433d865b0b4e 0x702045c68b128e) (w 0x43c2e285f306ba 0xf3c6b6814f0b12 0xc7c13f817b0bbe 0x17541ce846f094a))) (q (q (w 0x9942a384eb088a 0xf042ef41b58942 0x6d40f1822b09ca 0x9942a384e70a6e) (w 0x128459e81b10512 0x268439041b588de 0x14dc11587f1015a 0x7063cd891d03c6)) (q (w 0xce64d480d71941 0x169c2c088550e42 0x70414482650e06 0x7062d388550f36) (w 0x1fa405689a10e31 0x24740f185370456 0xce438c435d8f26 0x1bec2d3858110aa)))) (q (q (q (w 0x1e4c1ae828904ca 0x22c04281c1036a 0x19ec321882b105a 0x210434688550cb6) (w 0x26432c846f0b4e 0x9b43aa408b803e 0x1c5a0dac167086a 0x8ac3f380ad1342)) (q (w 0x2142db81e30a6e 0x215439c81b1036a 0x1f9c20586f8836b 0xa2413285d50a6e) (w 0x1984327867b036a 0x202c2fb85a71082 0x26404588130f22 0x14dc3f3408b803e))) (q (q (w 0x706543840b036b 0x1be2136c1670ea9 0x14143c8835d8382 0x2b401b439d8942) (w 0x30c436c835b0c3a 0x78c3588b190456 0x9bc13680850b6e 0x6c43f987a70e72)) (q (w 0x145428b86f90b22 0x1a0c33084bf12ae 0x1e440d8839d0d0a 0xde282880b0942) (w 0x26a21cec4a106b9 0x1c5c48884359942 0x21542c086f90f22 0xa24132839d0d0a))))) (q (q (q (q (w 0x204c3c8880b006e 0x26400e808b0a0a 0x2b411d4037803e 0x78c29b822b0fd6) (w 0x20342828795123a 0x9b413786fc8117 0x20840d8808b010a 0x1e542d38855102a)) (q (w 0x10d2045c80d0a0a 0x215437e871b1606 0x9943ca85a70b02 0x2034282808b0512) (w 0xde00f8099006e 0x1a142c08aa10369 0xa1c01b408b8382 0xdc452d83c8836b))) (q (q (w 0x139c29b878b13b2 0x197c315883d0a36 0x19c459e83cf0cb6 0x8ee250846f0462) (w 0xe76274840d0a89 0xfca1adc35b1a79 0x17d43c580d90602 0x147c2a183d70a6e)) (q (w 0x197c315883d0a36 0x15e41ad84bd0cb6 0x1e342508271021e 0x8ec0df87290f06) (w 0x1bb41ce82c30e16 0x128423782310d4a 0x8fc53d817b0d92 0x7c32c801d0486)))) (q (q (q (w 0x43a11dc099006e 0x13ac35281bf06b6 0x12fc25e851b09d2 0x1a0c3408661107a) (w 0x1ca453d817b0476 0x8c404c878d0f06 0x11bc01b8243047e 0x1dc431423b8942)) (q (w 0x9bc37a869b0dca 0x14dc1e784a50bbe 0x198442a867b097e 0x17dc2d388411ada) (w 0x8c400f84a10476 0x31a03bc46f006e 0x31a46c8826f0816 0x14dc3f487190df6))) (q (q (w 0x169c6b688550b2a 0x26403b87930db6 0x1de01b8231003e 0x2b454588b91575) (w 0x1946c887690fa2 0x1c8435d8aa700be 0x1e6c3de88091a8a 0x21541e78a550a6e)) (q (w 0x1dc3a585a71ada 0x8c400f8099003a 0x6d401b8243047e 0x210433d835c806f) (w 0x204c3c8880b0942 0xde00f8099006e 0x22c3428c830ebd 0x1c5c488826f0382)))))) (q (q (q (q (q (w 0x128428287910df2 0xdc28288131016 0xde00f8099036a 0x102c06e849313d1) (w 0x208413785370fd6 0x2354420867b102a 0x1e5428286fd0d16 0x7c04c8037101a)) (q (w 0x1de2208700806f 0x1c0413783390e3d 0x160442a8799104e 0x206425080770d0a) (w 0x22e4138799103e 0x1c7c06b8a891ad5 0x209c380826f050e 0x21542c0808b0f32))) (q (q (w 0x12843cc80770d0a 0x1de413881f1032 0x1da045c0630e3d 0x7e04c801f006e) (w 0x1c2c0428acb0841 0x343c45640378d4a 0x2666c8871c80ef 0x1c6c58189f30d69)) (q (w 0x6d60898ca6818f 0x2b1450281550bf5 0x22f45ca41c18d2e 0x14ec3f6423b8b82) (w 0x1bfc38e8cf90587 0x70435b87cd102e 0x207400e801f087a 0xd760dd8d2e8673)))) (q (q (q (w 0x1adc3e688170f2e 0x10f40e0882515ea 0xce400f801d010a 0x10d61218ad887af) (w 0x10d41eb843d17fd 0xce640e801f0672 0x34421ebcdb50dc9 0x30bc34e870f06b2)) (q (w 0x95a220caf50e32 0x266a222c26f01ae 0x1c6437287130816 0x1a1c2a244eb8e16) (w 0x16642ce867d0cc2 0x1e2c2508063154a 0x1e4c56586a510ca 0x35244f745158dda))) (q (q (w 0x2ec305842f06ca 0x113c1698ad115ba 0x22f441c45178a6e 0x1c6c48c85e30d6a) (w 0x1e5437e88151606 0x6ec031887a8a87 0x162639080d70d76 0x1c542758aab0881)) (q (w 0x145462187868b23 0x2b2c35285370a2e 0x145604285910f26 0x21ac3228d171231) (w 0x144a2cacaf50942 0x9bc0dd8afb0816 0x1bec35987c90fd2 0x198445186910b2a))))) (q (q (q (q (w 0x22f444789470cfa 0x2bd462d85990b3a 0x164428a85370a2e 0x7c19c8539010a) (w 0x14e40428543003a 0x35642c445138672 0x144c410879b0e06 0x144e19c8539010a)) (q (w 0x327427081c7091d 0x145609c88ff0452 0x1242708d51045d 0x1454121828717fe) (w 0x7419c85130272 0x13ac38d4513803e 0x1aec67c87f08a2f 0x206c38187210fa2))) (q (q (w 0x5743c345439042 0x1c6a0aec6ed0f26 0x71c64e44418882 0x1246a845898486) (w 0x138428a822f050e 0xbf444d87ce8a2b 0x215c325835d06a6 0x1ae425081bb0116)) (q (w 0xce429c88190f32 0x209c00f801d0ece 0xce22c8c513103e 0x4e42c4848f0a2a) (w 0x7c28987b90b22 0x3574269401f803a 0xce608981cf1292 0x1a4445e853b1729)))) (q (q (q (w 0x1c72289ccd9010a 0x1bfc3cb88171a06 0x145604285a70b02 0x1c0c3908cf30d75) (w 0x1a4445e85150f36 0x144e2898cd9010a 0x1bfc3cb8d03102d 0x2e3c46d8af48a2b)) (q (w 0xb4c4bc459180be 0x1f342e2c2fd0b2b 0x36446a89a507e6 0x2e543f685990816) (w 0x209437f88170e3a 0x7400f85130a76 0xdec58f45df810a 0x166444785148bef))) (q (q (w 0x1e5c38e80d701f2 0x35d228ac8250dfe 0x14522fdc2d306d2 0x7c289801d0b22) (w 0xac2289c5df010a 0x145620784111682 0x177e0898243125d 0x9bc0b38c6913d1)) (q (w 0x1c8438c87130a0a 0x1a0638587170dca 0x1e2c3768a070d49 0x1a1e14384d28d07) (w 0x1a0c62d894f171e 0x33ec6a680ad15aa 0x1a442d388bd0b02 0x1c1e00f85df003a))))))) (q (q (q (q (q (q (w 0x2464394c89116c1 0x1be448886b10fce 0x1414409880b0f22 0x21429b86810e0e) (w 0x2ac2340c5130a72 0x1ae406b85e30116 0x1e643808d050e3e 0x144c29c80850d02)) (q (w 0x3c448c869a8117 0x35343418c5b00c6 0x22f42c08aa719f6 0x33f2078c6910b4e) (w 0x22f417e83030b2a 0x31a420585e3111a 0x1c4c0b3826f1b6a 0x1c2c37287210e32))) (q (q (w 0xfcc2e287868b2b 0x3642cc88d50d4e 0x219437687930d06 0x4b22e2c79b0f16) (w 0x161c2e385af0002 0x110c5ad40018206 0x7d40a38001087e 0x277412c819b0306)) (q (w 0x1722000c16710d6 0x7f40ed84a70be2 0x152c2a481610646 0x96407780ed01b6) (w 0x1b6c13784450816 0x4096c81b0df6 0x1fa448c86f4828f 0x228c62881470fe2)))) (q (q (q (w 0x164c44789470cfa 0x171462d85990b3a 0x12dc10885910b2a 0x20a3c085089e) (w 0x167444789471146 0x51a000c0e10b32 0x144c04585390a6e 0x2fa2045c01f003a)) (q (w 0x2ec41418bed04be 0x7c04581cb1772 0x33742fb8ab6828f 0x4dc1118487119e) (w 0x1f842518ba5095e 0x177c4848bb90a7a 0x7400f808b0396 0x90c0da4147828e))) (q (q (w 0xdf46a184e48307 0x2b5426984750562 0x2e94111821f119e 0x1f8412183ef095e) (w 0x51c29c82390cb2 0x72c5dc8193003a 0x1c20a3c01f0116 0x10f456281db95b6)) (q (w 0x1c41c58a4883eb 0x1240fa88450212 0x4e40d388ff035a 0x7c04581cb028e) (w 0x7e29a801d803a 0xd4203bc28700ed 0xa4c008829500de 0x42643687188117))))) (q (q (q (q (w 0x22ba03bc01f00ed 0x34040e9805f1516 0x353434180ad1a96 0x1a4445e85a7010a) (w 0x1a4445e8cfb0e3a 0x1a0a0a3c08519b2 0x51c57a8d771a02 0x2fdc08c853319f6)) (q (w 0x1a442d388bd116e 0x741448ba90486 0x7c66c80850752 0x345c4f4407780ee) (w 0x10820a3c26d02ce 0x51c40a86b30376 0xa0c2d3803710ba 0x3364042807704ca))) (q (q (w 0xedc4e34037803e 0x74298803680ef 0x26645e8098806f 0x1e5c04c80b30e39) (w 0x1a4429986df0fbe 0x14c4430801f003a 0x14c440e4099803a 0x47c6558d90828f)) (q (w 0x27da0fac9050e3a 0x7d42ae82b30856 0x2e240d88b3d093e 0x2fdc13d8ba10a66) (w 0x198411884e716fe 0x35b441f88bd0c86 0x1e5c348868d0aca 0x1c920fec01d0306)))) (q (q (q (w 0x41c5c385b71172 0x39c1bf83a3141e 0x60c21883c906c2 0x2a2c4678953113a) (w 0x7f4407421f8fea 0x7c01b809919b2 0x7f600e85311046 0x2c8211cc01f0f2d)) (q (w 0xacc48281f5023e 0x364402f80ad0796 0x22f4299871d1a02 0x8e434686430d22) (w 0x26466c81fd079e 0x87a0fac01d006e 0x2b43e388bd1316 0x1ac41c085a10d22))) (q (q (w 0x208a10fc7171222 0x7c66c821f03ea 0xf3c00e80370132 0x51c00e853103fa) (w 0x14cc5ca4037803a 0x26a437c4099810a 0x22f404c41f58e2e 0x1c2a04cccd90d22)) (q (w 0x14c404c41fd8d06 0x60c5844099803a 0x2bfc5dc8ba10a62 0x7c01b80990396) (w 0x14cc3c54037803a 0x1bb4352878719f2 0x2663ca87930e16 0x1adc37f81bb04d1)))))) (q (q (q (q (q (w 0x2bd40b3871d103a 0x70404c8817010a 0xea400e8037087a 0x74298801f010a) (w 0x10f40c18bfe803f 0xdc00f85310a6a 0x30dc661401f803a 0x2e8408f8bf708d6)) (q (w 0x228c30481b10336 0x31443e6859d10f6 0x1e5c0b3871d18b6 0x14cc2c885fb102e) (w 0xea4298843d1ab6 0xdc00f8535010a 0xd140384099803a 0x1240d68cc30052))) (q (q (w 0x4e45d08b0908d6 0x10f422480990396 0x7c29881411ab6 0x30c200ec01d006e) (w 0x77c583401f83ce 0x4e41148c9d03ce 0x2660978048806f 0xe2210fc1eb1861)) (q (w 0x26c50742398172 0x14d44124269845e 0xc8e0288a4684db 0x2621c4c5d10561) (w 0xca44b340998392 0x1c8c1a482a5055a 0x72409781a68753 0x26e04d89ce8393)))) (q (q (q (w 0x14ec50780251251 0xede00380050a6e 0xeda1f7c3e11429 0x108c3ef43b7826e) (w 0x108c3ed44218e3a 0xc3c4b744758e32 0x128e29b8420890f 0x10445a285331465)) (q (w 0x17341bd82d10562 0xfbc1e48c170796 0x2c25180bb07c2 0x1f021f7c88b05a3) (w 0x129e6358713084a 0x2ec1f083cb05aa 0x1c72168c2d107de 0xc3c4dc43ef8846))) (q (q (w 0x152e40089688a27 0x2c2a583610a25 0x2ec16a83cb0a6e 0x10943e245138946) (w 0xdec3d2454b8e2a 0x2c4b489b70796 0x16be21287cc8b23 0x144c58588f50882)) (q (w 0x128c05d80070a66 0x26f2289c53b0a6e 0x128c05d896b07fe 0x2c0448c86f08b6f) (w 0x10943e487870fa2 0x6642dd888f0e3a 0x2b5443b81b115ea 0x1c507811f0266))))) (q (q (q (q (w 0x164416885370a66 0x23d4251854b0176 0xedc29d85130b6e 0xb641c38c1e8267) (w 0x128c099813d0076 0x4ce29c87de8077 0x1c5a168c03b1115 0x25aa1dbc7e7083e)) (q (w 0x109616880bb1b4e 0x128e3f8841f0e41 0x25ac21280271579 0xb4405d82d50796) (w 0x2b0c003896b0722 0xb4405d803b094e 0x1c5420f87e485a3 0xee01d82d1084b))) (q (q (w 0xea2168c0071565 0x107c39b42d585aa 0xc1439e45138bce 0x1c6a2c8cb6f16ce) (w 0x2d3a2dbc7eb083e 0x1d643c586ad18a2 0xd222e3c41f0fd2 0xf6c1e185d181ce)) (q (w 0x17de025834e8be3 0x1a06369841f0d7d 0x17461be83c50ba1 0x107c2e385e50f15) (w 0x1742275c6e709d6 0x39c1e280110bee 0x25a22e3c01106fa 0x174600883c310e6)))) (q (q (q (w 0x1a0e253806b09d5 0x139411281af09d5 0x1a0c19884190756 0x14e419185d10862) (w 0x10942e385310946 0x129c01d80b90a26 0x2f8445c800e8647 0x13de0f184f68ba3)) (q (w 0x1094275890d0ba1 0x1c1e27889c08d07 0xf1c1a284f70d05 0xc8c1b080e712d2) (w 0x14c425186590b8e 0x442db84250a72 0xec05c84a70a26 0x16da191c5371116))) (q (q (w 0x10c227bc4a309d6 0xdf44a84683913a 0x21d238ac36101ce 0x87c27283e107b6) (w 0x87e0f5838b14aa 0xac445783111519 0x1ce6467837d09c6 0xc441a6806b09ed)) (q (w 0x87c289873912a2 0x1c5429c85310cb2 0x254c467803b084a 0x129c29b888b0646) (w 0x108c2f343238a6e 0x108c38d44f79106 0x2c9c4a847398fba 0x1c623aac953002a)))))))) (q (q (q (q (q (q (q (w 0x1ab23acc7e9083e 0xf842e6475f883e 0x16be2d7871c8ed3 0x1e0e519837b137d) (w 0x1e363f6841f0e39 0x211a210c3230841 0x8ac1178231023e 0x100402388cd012e)) (q (w 0x17c41a482b3077e 0x15844b4830f069a 0xd223d2c3cf0076 0x1e943d3c293052a) (w 0x12f23d2c46f1002 0x17c06880f30b2e 0xd4420080ad0942 0x233c3d6870d0f7a))) (q (q (w 0x39c42782970526 0x11bc3d283531002 0x208c1ed85330ac2 0xa4c40083a48b2f) (w 0x165c1fd84290692 0x203a1d2c81d07be 0x108419183a50646 0x165e0d588fa874b)) (q (w 0x1bfc2c0891911f5 0x47c33281af0f2e 0x20942508879097a 0x165a3d2c46f0ac2) (w 0x23ea2cbc1b10376 0x21540d780f300c6 0x130c3208665023e 0x1e9438c86b30b2e)))) (q (q (q (w 0x14cc29d856108de 0x344071804d103a 0xacc1a183450802 0xdec1e483c7015a) (w 0x108411c853b0646 0x39c1d2843106a6 0xc8c1d284311002 0xa5c14983c681c7)) (q (w 0xf1c16488c68b2f 0x165c208840f07f2 0x190407188228c83 0x10841d285970646) (w 0xc8c2d78323101e 0x13f41228d8881c7 0xd940738977074b 0x23bc63f896f0862))) (q (q (w 0x14cc29d832311ee 0xe944e0442181c6 0x17342cb836501ce 0xc8c21083e11386) (w 0xe9607185330a76 0x39c4b78bab12e5 0x2b32210c8f711de 0x10841f083c70b9a)) (q (w 0x104420783f907f6 0x14cc191803b074a 0x14cc3c143a581c6 0xfe45be44218b2e) (w 0xa9c51289730862 0x152c57c85970842 0x14cc07183a5114e 0x5428940e38646))))) (q (q (q (q (w 0x1d7c61743a58022 0x1e32210c5b70376 0xdba071c32301c6 0x15442944323944a) (w 0x25bc5008c1286df 0xda421c88ef11ee 0x1d1c5738bef1116 0xec44584390a66)) (q (w 0xe222a5c0e306d2 0x295a1c4c3db07be 0x1cb2320c7050892 0xe22382c7470892) (w 0x144a1c4c36907c2 0x291405c83c70b8e 0xe2434189530592 0x10942a580e306d2))) (q (q (w 0x1c121c4c03b074a 0xea41648967065e 0x8bc0d087e08b8f 0x11c4668097115e) (w 0x259c1df84af14ce 0x10444bc834d0be2 0x1c1432082ad0542 0xda401d83e107be)) (q (w 0x14cc29d854b01c6 0x259422482b0855b 0x104420783fb0e8e 0x14cc156894d0b2e) (w 0xab62a580e306d2 0x14e40f185df1ad1 0xce612183388d07 0x22bc341853d1802)))) (q (q (q (w 0x2ce410f83388d07 0x1a0c03581cb0a26 0xd3432c84af0712 0xf7c4b383290be2) (w 0x38c4b483e106d2 0xec15683a5084a 0xeac5d7421f8a96 0xec1d2894d0832)) (q (w 0x32d44854339884a 0x28622f8c9f516ce 0x13444fa8caf09b2 0x269c19c82ab1396) (w 0x10942a583690b8e 0x87c4a682ad0712 0x112c26640e381c6 0x14dc2d7421f8892))) (q (q (w 0x38e07182ad894e 0x1bc43c3840b150d 0x9bc4a043398f82 0x108c63d87890de6) (w 0x16fc1c4c8a50e3a 0x100417e843517fe 0xfa405f839f0122 0x1ce4250888b0076)) (q (w 0x23bc53682cb114a 0xfa2225c0e3114e 0x13c200439f873e 0xbf41c4404f8626) (w 0x229c2df806f069a 0x2ae44e88bfe8713 0x112c1cf804f0712 0x11d453684a10596)))))) (q (q (q (q (q (w 0x14cc29b88a5087a 0x14ec39c88ef0076 0x10c444588a701c6 0xe3c122809a8897) (w 0x8aa266c88b0a6e 0x13dc0488097048a 0xec266804f0802 0x23bc4b7830f07ca)) (q (w 0x229c44588f70862 0x23dc4458c450896 0x112e07188a711de 0x7341438bdb0025) (w 0x127c52b84d108c2 0x182c0378389069a 0x26bc29d847511de 0xe7c02784f7087a))) (q (q (w 0x253429b853308f6 0x229c44580e30896 0x72c0d343898076 0xe2409c890102f2) (w 0x14cc23d839f009e 0x253444580e30a76 0x13a1c4c44b114e 0x2204037800d071e)) (q (w 0xd3429b804f887a 0x11e41f2896f0652 0xec4a6838913e2 0x229c47788f71116) (w 0x14521c4c44b01c6 0x112c1c4838f8826 0x38c44588f711de 0xe7e6a38a6c8713)))) (q (q (q (w 0x2b12225c295090d 0xb4c5358aaf021a 0x4346a8874c88f7 0x4e42fd4487887a) (w 0xf7c2438843158a 0xa54025847b07c2 0x2b4444d82d3069e 0xe24071844f0076)) (q (w 0xce667283388713 0x129c29b83890b5d 0xda42d743898712 0xda425385370712) (w 0xdec07344878712 0x7041f089ef0b2e 0x2b442438389087a 0x1e3415680e3089e))) (q (q (w 0x145642c8956899b 0x6ec61784230d55 0x2624364454b8e72 0x59c42a87890e16) (w 0x152c4ab85150cca 0x23e450785bf023e 0xec006804d017e 0x1ce41c4835301c6)) (q (w 0x1c2a2fdc0d1090e 0x11c2fd44238846 0x222c15683130802 0x100404b8b66808f) (w 0x126c08f82fd091e 0x128407184870a2a 0xd4c4ab865b0c92 0x108c3c4448f8712))))) (q (q (q (q (w 0x11c24784f68847 0xec2a58167086a 0x121c39c888b01c6 0x13420040478846) (w 0xd141a188f91252 0x11c2df813908d6 0x222c07182ad0712 0x9a2023c43d08ea)) (q (w 0x145408f804d817e 0xd4c01d854b02ce 0xe0c21184870e72 0xab41c488f701ce) (w 0x132134c88b11de 0xe0c13485bf0272 0x14ec0738475008e 0x222c47b88ef114a))) (q (q (w 0xab41c4803b099a 0x2264586404781c6 0x2b4453589ef0b2e 0xe2421480e3089e) (w 0x23dc4778898809b 0xab41c4804d1116 0x11c2668c94809b 0xf844144047809a)) (q (w 0x2b4402384871556 0xab407182d3089e 0x39c4b4897a809b 0xec568804d074a) (w 0xab41b080e3089e 0x11c64480470712 0xa5418789688077 0x1360e587e0808f)))) (q (q (q (w 0xe7428f816308e1 0x223c33e883d04b2 0x1bfc2cc859b04de 0x2c433f80f303aa) (w 0x205c3be8823046a 0x1b7c38e87b30e86 0xec2b18561101e 0x14ec3cb80d100be)) (q (w 0xd342998401104a 0x127c18c83bf0b5e 0x226c1a489670e0a 0x14cc2d7821f008e) (w 0x38e1ef83e1079e 0x19d402f80d111b9 0x2c428f834d0802 0x1df44118047046a))) (q (q (w 0x200436f871d17be 0xec2b18561103a 0x7041f083cf0b5e 0xf8421e85af01c6) (w 0x11c1ff8a58808f 0xfbc3a040478b5e 0x14ec01d804701a3 0x2c00a80bc808f)) (q (w 0xd8401d80e712a2 0xf6c40080e7052e 0x16bc01d804701a2 0x24459640478a76) (w 0xf241e383430802 0x16bc218803b06f6 0x200407340e3808e 0x11c2cb843101c6))))))) (q (q (q (q (q (q (w 0xec29d80d10b5e 0x34601d80d0808f 0x1bbc1948a6f09a1 0x38e44d8ac51ae6) (w 0xec384841f0ee5 0x1e2c20f870a84d3 0x9a411a8680855b 0x11e023878c86f7)) (q (w 0x23a21c1c00b0749 0x14dc02340b5816a 0x13440e5860a8713 0x35cc19484df13c2) (w 0xec44d82d301c6 0x25a41ed8047094e 0xe2444584250706 0x85c5998da481c7))) (q (q (w 0x73c14282870a3a 0x134c447883d0af6 0x2a423685bb0b7a 0x59c0068847126e) (w 0x1584373806f024e 0xf6c1e787590ac6 0x9a44458681046a 0xab4481804d00be)) (q (w 0x222c25382d5076e 0x190415984af069a 0x129c07183a912ce 0x10941c1896907be) (w 0x14c429c888b1386 0x2942026c389008e 0x193405685d9107a 0x137c4ce89ab0ca2)))) (q (q (q (w 0xb4c1cf82fd0866 0xf3c2b185611136 0x69c63783328153 0x49c05389fb174a) (w 0xd241598905023e 0x86a071c03b0ac6 0x144c08f838b1472 0x6ac03681a7068e)) (q (w 0x126c0af8167014e 0x192407182fd0622 0x19b40d885d9106e 0xedc17a86710cea) (w 0x1342db84a10152 0x14e429882ad0946 0x1d6402384a70ac6 0xe0c4b483df079e))) (q (q (w 0x240c3408235084a 0xe24134888b1386 0x1bbc188847a809b 0x134218406d9136) (w 0x146c0e98be6809b 0xdec2b185610432 0x199432f85d9107a 0x1284481846f097a)) (q (w 0x128c1db86590e0e 0xdf429880ad13de 0x39c38a85b712d2 0xd4c1b4836506c2) (w 0x129c2b08759009a 0x222c1c18269084a 0x233a023c0470712 0x25a40058015017a))))) (q (q (q (q (w 0x20143dc82b0809b 0x311a054c3e107be 0x132071c2b10592 0x11c208803b1002) (w 0x165c40080e2809b 0x16bc026840f0822 0xf842cb404d808e 0x13629b804c81c7)) (q (w 0x10a42cb88011131 0x14dc02680470b5e 0x13429d80d0809b 0x3461fb834a809b) (w 0x1bba026c5370099 0x171c10bc89b064e 0x129c445804706d2 0x297a16ac04d084a))) (q (q (w 0x1e3217ac89d082e 0xbd416a434b809a 0x1094253888b008e 0x11a16ac04d0706) (w 0x13427542f58856 0x158c2b0866e8713 0x2fe455a84e4873b 0xe244fd85130716)) (q (w 0x139c32c803b0a72 0xedc237837b073a 0x222c253834b00da 0xb542db87590942) (w 0x10941c1889d0946 0x11c201804d1206 0x222c25382f5109a 0x129c4458a61009a)))) (q (q (q (w 0xb56023842d009a 0x240425a81cb09a1 0xe0c2128047113a 0x25da17ac04d094e) (w 0x158c41d437b9822 0xe2417a86e68713 0x1344159805f0362 0xc9c1978979069a)) (q (w 0x2a6c23683b704d2 0x11c212889d134e 0xb541f0884d00da 0x13444584a70706) (w 0xeac52e42f58076 0xf84023803b06fa 0xcbe026888b05aa 0x9a409384210331))) (q (q (w 0x71c55f4389809a 0x14e42978a530222 0xc240798426873b 0x10fc1488579007a) (w 0x5ec0af84990936 0x3fc091812903aa 0x8640a28013034e 0x8c412582870436)) (q (w 0x2b429c82ad073a 0x144c041838b0792 0x19241c486e700d6 0x19ec45b88550bb2) (w 0x139c27985450d0a 0x16dc4bb805f0942 0xac419382f5069a 0xedc32c834b065e)))))) (q (q (q (q (q (w 0x158c2b0884d00da 0x9a45cf84030076 0xb541f084a7066a 0xe0c44e84a31116) (w 0x1343ac8047084a 0x254c42680bc807b 0xec01e8a4514e2 0x222c16a83e1094e)) (q (w 0x27bc4bb403b809a 0x39c01ec3a10756 0xf8401d836906ca 0x129c212838305aa) (w 0xee023804d1116 0x1e6440f806706b9 0x209c40c86b90ece 0x1418a40478f9e))) (q (q (w 0x33c0518b62809b 0x11e450b406d819a 0x34606883c68107 0x11e423381511669) (w 0xdf422d40f398aa 0x139207fc3e111b2 0x1f8a134c3a10756 0x4cc3a042918a6a)) (q (w 0xf842e6803c8267 0xab618a8350807b 0x207216ac2ef078d 0x14243bc42f58a6e) (w 0x20646d58ac0865f 0x1eac3fb8c728697 0x1d5c2bd81670436 0xec284868d13d2)))) (q (q (q (w 0xe0e0338ac086bb 0xe263b787790d46 0x206c35d83830fa1 0xd2c1c4835d0ace) (w 0x33441378d0c8697 0x1bac49d877a86bb 0x20821c1c7810ef2 0x1fc21c4c56b0ace)) (q (w 0xe7640d87d1083a 0x1fa21d2c6890fe1 0x8d436d43b79b3a 0xede1f883b6877f) (w 0xec33e88d5073a 0xfde5cd8aae87df 0x34141ae85670a35 0x6c4447883d0696))) (q (q (w 0x314414485990b36 0x139c33588751b22 0x2ad4272859504d2 0xb41e282dd08ba) (w 0x11b429c8531060a 0x259a1a5c03b015a 0x137c20c846b1396 0x14c418283c70742)) (q (w 0xefc3bc435d843e 0x35640b389330696 0x2bd42ca8c5110f6 0xc1416e853915ee) (w 0x14c4216821f134e 0xd2e0d8803b005a 0x13441a585c50e15 0x117413484191396))))) (q (q (q (q (w 0xc140168ab505ba 0x87c4d383f706ba 0x14e457b842d0a62 0x159c4c6434b8076) (w 0x194c44a863d0a12 0x187c39887370e4e 0xe8420c89cb12ce 0x100c1e483710716)) (q (w 0xefe10f8531060a 0x24a2207cba509a1 0xefc016834b00e2 0x269c1fb853906ba) (w 0xd2e2168531043e 0x135c26882870a59 0x21c420c89bf1396 0xc1410f834b01fe))) (q (q (w 0xe6a1a5c42d0a62 0x1c64465871b179a 0x16821aec03b0e1e 0x2e7419c869b19a2) (w 0x364462885990cfa 0xec0d888df06ba 0x1aec18186188673 0x1f443f88821074a)) (q (w 0x6ac19c87211036 0x21d4281811702f2 0x2ad427282690cd6 0xe2c23183c9015a) (w 0x2abc5b5810705ba 0xc1420181931252 0xce61a585390a62 0xe241c1850901e1)))) (q (q (q (w 0x2bdc220804718a2 0x14e429884030672 0x106a023c03b0696 0x1e6428486a70ad2) (w 0x1e4c3cd86ed0f2a 0x1c2c3b5878b0f0e 0x941e540f18076 0xce603880298052)) (q (w 0x14e429880f1008e 0x15a458e40478696 0x107437d40f18942 0x96413786f10dea) (w 0x36442cc888f11aa 0x1c6a1aec03b18a2 0x1c3c38c86e501e2 0xd72078c03b0e26))) (q (q (w 0xf240d580ad02be 0x41c297838b050e 0x14e44948b6b07ee 0x1bec4ac873a877f) (w 0x59414687f70fd2 0x21ac092812102c2 0x31440cc887b1a0e 0x16744518599111e)) (q (w 0x96a0b0c03b18b6 0x1d4c0cd835d0426 0x167444788a302c2 0x2bd41c18c5b0b32) (w 0x3c462883bf15ee 0x150c01d85390a62 0x1a920b0c3390a62 0x1bb43ca816599f2))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c3c587870f26 0xd2c02381610673 0x5d2023c5390806 0xcc426881850396) (w 0x2cb41d084191396 0x14e4298800d085a 0x72c5cd804882c3 0x1405e80730796)) (q (w 0x87c4d38161001a 0x1ce023842d0a62 0x23541f783f10bc9 0x19ec1db41618076) (w 0x9642f185dd0c62 0x19434d41758076 0x316c0ba826f0de2 0xcc40af81610b32))) (q (q (w 0x2cb41b883a10832 0x3429c85310806 0x5d601d80f118a2 0x16640b083711659) (w 0x31440ba805f18b6 0x34298840301e2 0xce429885430076 0x11e29c804700e6)) (q (w 0xf2c2718663045d 0x156439b40738792 0x2ec2f386530e62 0x2dac11740f1815a) (w 0x3c41e48b7709c6 0x720b0ca550762 0x5d601d871f0ace 0x59c2b3812d0fd1)))) (q (q (q (w 0x4b66288af71266 0x4b404c88a10919 0x57c2c9888f0cfa 0x5d46c8835d0b32) (w 0x14e42988073015a 0xec25b81610422 0x26fc26b89f48133 0x10b4298821f10e2)) (q (w 0x1f442ac87f0825b 0x26405687211036 0x87c4d3812d00e6 0x11c2168531060a) (w 0x15a440f40998806 0xec00e81758ace 0x27d426c8590830b 0x8be2988185079a))) (q (q (w 0x21427188bb05b9 0x2b469883c90796 0xc0c319867710aa 0x1f443f883a5073a) (w 0x26411787211036 0xc142018161000a 0x26601d80470a62 0x1c2c03980ad01ed)) (q (w 0x269c096803b0a72 0x14e43c7842d0a62 0x151461d818480e7 0x1cc3ca84a10ad2) (w 0x18cc31588550cf6 0x1e6c37680d9134a 0x1c2c3c587870f26 0x14e420180470132))))) (q (q (q (q (w 0x1072023c531060a 0x3841f840738d3e 0x19435d40998076 0x26843168098825b) (w 0x11e215804682c3 0xec06e826f1119 0xcbc40c41858606 0xb7611a85ce845f)) (q (w 0x3c600a801101e1 0x8d416e87050c6d 0x1b3407887270a12 0x2b421483e10ace) (w 0x233c3c280a9079e 0x5415087bd0b2e 0xa7c14982a30022 0x14e402382990016))) (q (q (w 0x11e01d84030a62 0x1a448c889118b5 0x275a054c03b18a2 0x18b420e40f189e6) (w 0xa861958744853f 0x7345c68b9119c1 0xcbe286877285bb 0x1de2198c4851459)) (q (w 0x80a19cc80b0a1a 0x17344bb42038126 0x1754449841c8697 0x2034286877a86bb) (w 0xe261c488268707 0x1e02197c32f0fcd 0x175c07b43b78a1a 0x365440243bf8076)))) (q (q (q (w 0xfbe0b3825a879b 0xfde40c856b1029 0x104638f856b0e35 0x27aa20dc0d91915) (w 0x5d41c4441f8742 0x1dfc06c8a3682eb 0xec37087010e3e 0x1c2c4c381fc8713)) (q (w 0x7f63c5879b0dda 0x10865b78485199d 0x1bb43ca81650e15 0x11ca0b2c7870f26) (w 0xec40a871b198e 0x2cb2212c0650847 0xa7c07c4427976e 0x4c465b429f8076))) (q (q (w 0xb6409d846a8853 0xb6603286a48277 0x160a21fcb4b0e31 0xf04115444182ae) (w 0x26fc20f8b548783 0x1424411441f808e 0x3da231c77d08bb 0xec07d40f78076)) (q (w 0x3e601d80f881f7 0xfca07ac03b01e9 0xec1f843f38076 0xeee01d83ba87e3) (w 0xee21dec03b0779 0xec1fa43b98076 0xcf601d833c87eb 0xd0219fc03b067d)))))) (q (q (q (q (q (w 0xec48943418076 0x11ce01d890688e3 0x26d223ac03b1351 0xec42044878076) (w 0x128e01d85a6891f 0x1a2a253c03b0d19 0xec34844af8076 0x138e01d8564899b)) (q (w 0x13d21c0c03b0701 0xec3ad44eb8076 0x21601d808489eb 0x2a0a27bc03b1609) (w 0xec25245038076 0x144e01d883e894b 0x222228ac03b146d 0xec62d451b8076))) (q (q (w 0x147e01d8bf48a3b 0x1a522a1c03b0c71 0xec24945458076 0xe6e01d839a8927) (w 0x22d207ec03b01f9 0xec4f4454b8076 0x158e01d8cba8ac3 0x33ea2b2c03b11e5)) (q (w 0xec43d45918076 0x169e01d8d6c8b2b 0x572229c03b08a5 0xec3a7415d8076) (w 0x16de01d885a8b5f 0x35322dfc03b1b21 0xec00e45c58076 0x171e01d8bce803b)))) (q (q (q (w 0x22aa2e7c03b0cad 0xec66545d78076 0x179601d8cc08bbb 0x2c6a01dc03b03e9) (w 0xca449c41f5804a 0x179e1b484d105be 0x26cc17e862d07e5 0x3643da87df05be)) (q (w 0x18cc42a80f68bf7 0x28c44aa83f3015a 0x2404042461f85fa 0x1df4124812717ee) (w 0xac41d58baf0a5a 0x190c22c811f090a 0xd3402f8aa50b36 0xd241598a1b08da))) (q (q (w 0x36436f85fb0c3e 0x25d43f6871d0dfe 0x203c2af83690806 0x20043da889d143a) (w 0x342f8877c8c6f 0x72c3b2806f024e 0x116408f86370542 0x17c552859b0c86)) (q (w 0x187c1a4834d0566 0x1c7406c85fb109a 0x286c407846d0dbe 0x100c1b4855f143a) (w 0x22744ba87ed0dfe 0x25ba2f8c8010f6a 0x20042f883e112c2 0x1c722f8c3690f6a))))) (q (q (q (q (w 0xd34159805f11e2 0xda42af83290692 0x1bfc20585fa8c3f 0x1fb426288250e3a) (w 0x1b7c30f89f10872 0x25344b783cf0fbe 0x17c44e187b51002 0x280c4a6443986d2)) (q (w 0xf9c5788483143e 0x175a21cc3690872 0x2f522ebc55f0166 0x2304159880f08f2) (w 0x1adc032855f11e2 0x1b7c05984390f9a 0x326440745f18e3a 0x17ee1e788010576))) (q (q (w 0x5fc33386550a99 0x1a9c07680ef03ee 0xa7430d83790816 0x239c1de8355011a) (w 0x17c41e983d10bf6 0x111413780d71326 0x1ffc28884b70abe 0x235444785930f66)) (q (w 0x166c31085990cfa 0x19436f80b301f6 0x1c7421c87cd0d6e 0x11a20bfc4c5104a) (w 0x47c23c8a1f05b6 0xc40a68023101e 0x1a9c17f84370032 0x1d0c3ff8511096e)))) (q (q (q (w 0xec43e68065104a 0x2cc2af83bd0c86 0x191c2d582c30c42 0xcfc1aa85a51186) (w 0xf4c1e885fb0682 0x1943d987ff079e 0x1b7c21c87cd0d6e 0xb0a00cc4c50e3a)) (q (w 0x1e5c00c85f101b2 0x167446a860902fe 0x2cc07d85990b36 0x1f3435b80650dbe) (w 0x107a00cc71d0872 0x287c50e814d92ea 0x20043ef83e11386 0x131400c817f8f6a))) (q (q (w 0x1f7a00cc6ff0872 0xe8c5be871d07da 0xd062428a7c83ef 0x14b21bcc2490ec1) (w 0xf943e687b503ee 0x10e42678283101e 0x64437f86b706a6 0x2fdc13b879710a6)) (q (w 0x25f41f2834106f2 0x7343da88010032 0xf941a0837917ee 0x1ed4400801912fa) (w 0xdfc59880bc83ef 0x1f7c042845b0796 0x1ed440782bb024e 0xacc3be83e50f9a))))))) (q (q (q (q (q (q (w 0xcfc08f82b3153e 0x16742bd86090436 0x1c7405880fb0b36 0xa2450582310efa) (w 0xd041bc8bf7039a 0xf9436f836d0abe 0xd4c3da880112fa 0x640fb84390f9a)) (q (w 0x64032871c8033 0x6621c87cd0d6e 0x1c220fbc6250775 0x112a05acc63016a) (w 0xf841b486e9043e 0x34fc13b81ec86ff 0x25fa0f6c2890402 0x2b42c0822b03a6))) (q (q (w 0x9bc4ec81610c66 0x91437987110816 0x1f8c3a087890fa6 0xf4e0c884d082c3) (w 0xfb60e68a0b085e 0x139220fc1e31a7d 0xfb420f83c18782 0x1444122852b090a)) (q (w 0x36d42c843ed8a6e 0x29c2e281fd0c8a 0x1344207825d093e 0x14e429b855f0bce) (w 0x734142868e83fb 0x2d344be848503fa 0x23c14b89150a56 0x193c313858110aa)))) (q (q (q (w 0x2a4c05a83b90c46 0x157c32c83ed09ca 0x14dc29c8161079e 0x23e1f083e70a62) (w 0x149c0fec42f0d0d 0x1642047c08f04bb 0x14dc2e28aa707ae 0x2e0446843d78a72)) (q (w 0x21421cc1cb03fe 0x189c42a858107ae 0x121421780b50772 0x23c12e89150a56) (w 0xf841e7855f02c2 0xfb429c85370a62 0x64413f408f8cb2 0x7b414484d103ca))) (q (q (w 0x147c3b541618a72 0x17c1a78af483cb 0x228c1dd82b30cd2 0x7b62cd859d0c42) (w 0x49c634826f11a5 0x2a9c38487130dca 0x7940f6803b0b7e 0x10e405381610362)) (q (w 0x14ac242842f016a 0x13940e9825d122a 0xfb4047874106e2 0xf3c288855f0cb2) (w 0x14dc1f3853107c2 0x7f463c408f8a72 0x2c3a047c08f08f2 0x29c00b816702a6))))) (q (q (q (q (w 0x312c53d8013001e 0x73c0e580091a3a 0x14e42028b110362 0x11341f385310a6e) (w 0x23c292852109e6 0x5c473870c811f 0x1e841a98c690576 0x10c43d1878519c6)) (q (w 0x14dc29c8a770b2e 0xa4c00880150f3e 0x17345a282990016 0x1a9a00bc08f129a) (w 0x1e043bc876f11aa 0x19cc2cc86eb0ee6 0x15f4384408f81ee 0x29e0478717187a))) (q (q (w 0x58600b83e50861 0xcec634840b00e5 0x30f4389870b0dca 0x1ce39087190e1e) (w 0x1be43f3840b0ab1 0xef45dd82bb1016 0x18840e984e506e2 0x16fc628859b011e)) (q (w 0x5720f6c6590abe 0x2bba0aec1ed05b2 0x36c0ea81290246 0x23c1df859301de) (w 0x33342cc840b04de 0x1bc4354876f0f82 0x1cbc36787871a4e 0x1f1c3e887c30f3a)))) (q (q (q (w 0x14e43a0807302ba 0x157c4fa80b50a6e 0x3fc29682311096 0xd4c15382a3129a) (w 0xf9427881610a62 0x2b9200bc019002e 0x1ce47182df000a 0x1c3a047c483134d)) (q (w 0x3fe3df876f1332 0x1f6438b89990eed 0x1be4137879082bb 0x14c41b6808e82c3) (w 0x23e00c85cd002e 0x1dac37580dd0ee5 0x3fc0ae82bb0afa 0x6a40428af5014e))) (q (q (w 0x1c006814500e2 0x8c403981d310fa 0xa8c1348741016a 0x64420c8a0b0512) (w 0x73426882a11442 0x21c432c8539022e 0x1cc2053c9a708da 0x4c00780730152)) (q (w 0x2431d8c4b14f6 0x214279811d0e96 0xa1c0e582dd0a5a 0x21c405384b509a2) (w 0x5c29883410b9a 0x2cb400c8539011e 0x3c08e8cc512fa 0xd042e680090026)))))) (q (q (q (q (q (w 0x14b426b84f1190e 0xa8420c40738032 0x13c403981cd0153 0x6400b85310a5a) (w 0x196421384e480e7 0x106443884f10742 0xd042e6842d014e 0xa840398245011e)) (q (w 0x5c00c8531039a 0xac414382a0814f 0x2ff4060811d04d2 0xd042e68073014e) (w 0x6400b8c87011e 0x5c21580190a6e 0x66667854e802f 0x512039c8e501f5))) (q (q (w 0x25d42184027804e 0x271c1028bb4811f 0x29e1228d8513ea 0x1e9c1bf89751299) (w 0x3fe62e8369190a 0x5162cc88d507e1 0x57612582491611 0x6a60d38c8d0355)) (q (w 0x31c20f6c55b0861 0x2d120fec0f71342 0x5da054c5970152 0x2fc009827511a2) (w 0x30041158b67183a 0x9145f88c39122a 0x97663686aa8027 0xa6635680630e25)))) (q (q (q (w 0xa8e65e85690e95 0x9b216cc24b0492 0x5c40e826d8ad2 0x1940398bbc85bb) (w 0x20743e6880f1816 0x1ce38e86b70fbe 0x1faa1a0c06501f5 0x1c6c35a87cb084a)) (q (w 0xb721dec5690dfa 0xcc06442dd8a72 0xb0c3cb43d78466 0x11ea1f6c0d701b2) (w 0x9454c441987c2 0x317c27682d305a2 0x2b12168c0050422 0xc3c1ee843d155e))) (q (q (w 0x109616987b51002 0x13b422e800505a2 0x1172168c21118be 0x1092213c4ed07c2) (w 0x1ed420c43138626 0x2d741bc85d08833 0x10f41ee82b1027e 0x30c20c83110096)) (q (w 0x1ed440082d10626 0x317c27682d308ba 0x10f4563413f8422 0x1409f82d31522) (w 0xb461088c5f09da 0xb44188c02908f5 0x1ed409f895b084e 0x4fe1088c5f09da))))) (q (q (q (q (w 0x85433288550bc9 0x302c0dd85c30986 0x1f34034855f0d6e 0x98c19f4215827e) (w 0x334c1058c0884c7 0x20cc19f420b93ae 0xde629a879685a3 0x5fc105835305a1)) (q (w 0x3ec2ce860907c2 0x143c276845d00ca 0x4fc3e6821118be 0x131435b86df0162) (w 0x14cc3f642d188ba 0x2f421e813a8833 0xf841e383cb012a 0xacc62f84ed08ba))) (q (q (w 0x3ec2ce8609067e 0xd6403286df0162 0x1c74168881d0d6e 0x4ee09f87cd0422) (w 0x6ec10a8981113d 0xcfc159813b0eca 0xd6407d859d0c12 0xb4440e86b700ca)) (q (w 0x2c409f87cd18be 0x4ee36f82110e3a 0x4fe18181670a35 0x119c4ea82230791) (w 0x287c50e894d087a 0x1ed4400852f0416 0x82e23c813b0efa 0x170445e804f1729)))) (q (q (q (w 0xd3408f805f0332 0x119c0d889bd0eca 0x21c452b88810106 0xf941b5843d163e) (w 0x200410583e112de 0x11e409d877d0f6a 0x20e1b58cea809f 0x2fdc4be84ad13e1)) (q (w 0x25bc4eb833109f2 0x11e40278a230106 0x4ec3be87b51002 0x20e1d189f4809f) (w 0x20041b4897d08b6 0x287c09d877d0f6a 0x13c48783e1098a 0x18cc02f8cc88417))) (q (q (w 0xdc44b889d9069a 0xcc421080a6842b 0xfcc17e834d00d6 0x3dc31a859911aa) (w 0x8541e480ad0172 0x1bfc3f6871d01b2 0x270c426840312ea 0x209450f820b02fe)) (q (w 0x243c28583e1098a 0x1ed4400804f101e 0x357a027c13b0efa 0x122c39e80a782b2) (w 0x270a0bfcb6f048a 0xd9406185010826 0x27d46c3817f054e 0x15444e1417f87c2)))))))) (q (q (q (q (q (w 0xaac1b089c11466 0x8e405c87550186 0x20040bf806b0c6a 0xa4027813b0efa) (w 0x20c073402987c2 0x27bc188804b1136 0x1df43da88010052 0x27d2014c3e10276)) (q (w 0x1df44ad83131aca 0x20e01483e10276 0x2dbc59b80a714a5 0xe8c1e38343048a) (w 0x39c4e0847709fa 0x1df43da880106ca 0x20c1f0804f0276 0x200444e837a814f))) (q (q (w 0x344061417f8f6a 0xf844e1817f0592 0x13c0148083014e 0x6ec64e80848053) (w 0x2aa43b240838362 0x282c64e8c151a76 0x4ec3be82450f6a 0x2a8c08f8cbe814f)) (q (w 0x20c3b281d10332 0x1ed440e890f0d6e 0x4ec3be8bc500be 0x4e455a8b6681a3) (w 0x29c068806b1572 0x2f1407d859d1146 0x1f7c36f80b300be 0x91435b80830e3a)))) (q (q (q (w 0x4ec3be881d121e 0x57c68f40d18f6a 0x200401b88f90f2e 0x1f7c09d877d0f6a) (w 0x11b447e417f921e 0x20742af8d0f1502 0x29c09d877d104a 0x3ec2ce86611146)) (q (w 0x3440bf876500c6 0x1b7c05988251882 0x1adc041871d0fbe 0x1df440e890f048a) (w 0x2e2a0bfc7b50276 0x24a45c1867909f6 0x319c0428139035a 0x10f440b80d11426))) (q (q (w 0x14d43f68797086a 0x1adc041817f0a66 0x4ec3be87b5048a 0xa4487804f103a) (w 0x10c2014c6ff0e3a 0xd02068cb59068a 0x2dcc296417f815a 0xb416d420b8482)) (q (w 0x91c21483e71572 0x358c2ce4215945e 0x19429580fb08da 0x2b40d886b7040a) (w 0x2ae464e8b8316ce 0x1ed440080370272 0x4ec3be82450abe 0x16e4236894a8447))))) (q (q (q (w 0x343c6c380a70a56 0x20742af87b50106 0x44c09d877d048a 0x88c3b280690d6e) (w 0xa43e6804f103a 0x5fc11640a78e3a 0x170c332811f10aa 0x10620bfc06915f6)) (q (w 0x1bfc40b82398b5e 0x1f7c0598a8100d2 0x5fc2368b6f07c2 0x1adc60587b50106) (w 0x9141118765014e 0x13c40e80290f9a 0x4ec3be86df0abe 0x60c24540a78e3a))) (w 0x7b45148c2704f2 0x60e4fa8b6f048a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821316506247402456388216608251918),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,9187568552322694340791),(11,16712081537),(12,5050919227134547044952727841259688),(14,16644497536),(15,968376736571383955),(17,127242025229758921382625287),(19,1035927981128999055),(20,136905439699063),(27,69823878671843590791422127),(29,1288155944110743574),(30,75264487703579776154984648),(32,126033247002113479417102347),(33,11543896205),(35,1094496220117393614),(36,96768768655499),(38,119860459298951),(39,136905439977591),(46,1135041812513890484),(54,25577393810344079191474197003519500690074068238353),(57,8929305122044192079894),(58,14362787991),(59,8486331036855090684078),(65,69822624248208378479124497),(66,1425454),(69,113812541128838),(71,8412701704691165757634),(76,12765561280206010277919),(77,116010826260627),(83,136905439895671),(84,623994625993160641048942903472),(90,14362787863),(96,1026919683100868776),(97,9187568539678377894089),(99,1288161447306461263),(104,72544146350521829964587151),(109,85837127803408787347546131),(113,16711868611),(114,14631256219),(115,1026937277300465858),(120,9187573055923462799541),(121,76171514199764864320585902),(122,1288046537603203086),(123,157232243359766),(124,157232243359758),(125,157232243326990),(126,18136064199188363872485390),(127,9187564041576577097904),(131,873790146729820294),(132,11142671185711993176078),(133,873796743799586950),(134,124804368777350),(135,14905419600110310195234),(142,107214464712872),(149,10847144907794660253702),(150,1134975281120141327),(153,14362787926),(157,16241319991),(159,264946674421302480245042307086),(160,16980517096),(161,1035923583082487942),(162,1292583676697788442),(163,16980508784),(166,569521334997426736627015286978),(169,27505239328232134907518993),(174,9187505471139035340972),(176,1035930177266040893),(178,1080977172749574202),(181,163425616307353245215308726278),(182,10994736874783114616842),(186,138555110064257),(187,6936818040514165268627),(188,102266125508746),(191,250478230740642524210951840706574749523985),(193,5050919226832315711661654052102319),(194,309517351981630540618521722909),(212,8597218666330316988586),(218,8929061902373466005673),(220,1134975283401990191),(224,74962330121229603585056975),(228,1085468127255675049),(237,1040455772562120842),(238,1378133375302656018),(242,8486340043496535490607),(246,9187568538578396356792),(247,1089973376486105234),(250,824254950485975175),(251,15827837888383175671830),(252,4427745545029807398930),(254,1288131754116505622),(255,132503299317935),(257,102266997989527),(259,103916131229862),(260,133047014350875),(261,1121515066753458342),(266,75264155630656302175609001),(267,8523391177432659263695),(271,16175112400),(279,136351656632426),(284,5132048825044604250856244641972238),(285,166592253739055),(302,117653515919375),(305,100953275899579284265820174),(308,1094498969097773234),(310,133053457375345),(326,355821206282387470),(327,30226318708694410943070226),(328,117660294545494),(332,119852807610383),(334,14794739153262386675778),(335,32342160285471891861487630),(336,132505983885488),(337,9298239976027773534337),(342,8043712773423704948874),(353,16241877082),(354,12027736546106405347334),(355,15053002578592818323462),(362,972895731106586825),(363,1040445326933483655),(364,9298280541410641150081),(366,16711639169),(367,69521130771167260737863874),(378,16107921520),(383,2028466291749516073564784185065478),(386,138553297944777),(389,12175256455500821782538),(390,12175328513094859710474),(394,119860459298954),(395,119860593516682),(401,76171514204273410609627340),(407,1035947773277429850),(412,126456051982442),(413,12322906976431257542726),(414,1504246261309063182),(415,1504246261309030414),(416,1288072926217814033),(421,9187577558973267247304),(429,122407908650548009959440401),(430,309519165923766794971609792538),(435,133606837706953),(439,1139547610493460696),(443,1522263958689046546),(444,16980525114),(447,9187564042676088807631),(448,576525625570050070),(449,1080990366620901488),(452,1288165845084602459),(454,981902380739747986),(455,8892371100401084883138),(456,1089990970819895442),(461,4612217505313005895728),(462,104581381537576550012780570),(463,9150666051479267909830),(466,1135026961186775067),(468,74962293182698311858643142),(474,127008761258150),(475,1135007169977966695),(476,12618104419557713788950),(477,12618104419557713690646),(478,1080983771161829501),(479,35665377961686688430506006),(480,604188189753717388217981264050),(486,136354878759031),(489,1085481872090595501),(491,84626836699533480374206481),(494,9187505488733838868674),(497,1121523865262686420),(502,133042987573275),(503,11585037195888675905562),(504,1558296054712647706),(505,1558296054712582170),(506,1558295504352788506),(507,136355549028458),(514,132506721910957),(519,8892267494516890919078),(520,136355549028382),(524,16980525146),(525,32342160285471891861512209),(526,12765628834750780792858),(527,73449032767664997121982584),(529,594277109926342000860335415310),(538,1089998115900416169),(539,23757406307),(541,133056142303399),(542,1982691),(543,119852069642270),(544,76473745663680668939722921),(546,11585118260681968443421),(549,9187505489833484738763),(552,623997044324460250020454170818),(553,2596428235152164009798322129870862),(557,75264118741673954950840514),(561,136355683680375),(568,576525625570017294),(569,1771099121151404851214),(570,1288061931101593622),(573,69823436044572409723961478),(574,138554640228521),(579,4722897938415691907094),(581,1080992019110232232),(582,1117020816129196200),(583,27717009526),(585,63145347830456800377835441619514777626),(593,28992077942),(594,4612217505313006092368),(595,28186771574),(596,307042983687456028022492430370),(599,27918336118),(600,138554573168812),(601,131957301805228),(602,138554371711148),(608,19949416080169151672434694),(610,16980582641),(612,15906513073),(614,28723642486),(622,134704335896755),(625,28455207030),(629,8458074324795364698291946002014234),(631,1139547611231748280),(634,38690238400125353480118301),(635,827016490278240978391219650574),(639,1117027414004367540),(640,1135041812513849524),(641,12765561280206010277917),(649,544999334170386520),(650,1288059732078313497),(651,8855419042362321920030),(652,8597020504648110669993),(654,1288149344155066382),(673,4722897940614983598106),(674,10551803352778528759833),(677,4722830383871055749134),(688,4722897940614983532570),(689,4722897951058464784401),(690,35665377961693285500264462),(694,1819525176280154224),(695,14351864145614343323654),(696,8486466158039661658246),(697,128451098641342737766514699),(698,139098019938438),(699,15089733908562725388294),(700,15089887040847405711394),(701,3449143),(703,1094502817254269129),(704,3547451),(705,76473745663680668939780273),(706,14315123789751604543522),(707,14499591230488700059682),(708,1040438178832834729),(709,3481873),(710,2351385),(711,3449113),(712,1288149352678506543),(713,3416349),(714,1771099123350428139534),(715,14497276099),(719,2914918868503522131982),(720,4722897951058464817169),(721,14794739135668052885538),(722,14499591248083033849922),(723,38690090871220856651710520),(724,1801510777770672240),(726,1139547611231617208),(728,3285287),(731,1734183115005848895502),(732,3383599),(735,1288149344155066390),(737,316946806048744545341571121166),(738,10552519497138366046230),(739,846824135369716873402795089942),(741,10551947485560401289245),(742,16711983320),(743,4722911480553876881456),(745,3121439),(746,14020088508102268911676),(747,38991104701380416334151705),(748,3547447),(750,4722897957657413672982),(751,1135039609732260009),(756,3252579),(757,2028448957264014187361744988487686),(758,3252563),(759,14647165200672710262850),(761,14942313105852063088706),(762,15052993570294320398402),(763,936862535571259531),(764,3318087),(766,3187019),(768,3318091),(769,76171514163711325404299433),(770,98967590600720),(772,3481935),(773,936862535235518598),(778,3318097),(779,1751947539684941842),(780,4169319985712931749905),(782,1035908187906162790),(784,3449175),(789,3383643),(790,2842911),(792,3514715),(794,133050705985670),(799,11437373169657520111647),(801,3449191),(805,32644945066125572801159182),(807,3481963),(812,1884387),(816,3481969),(817,136355079839911),(820,91282385702865980080119822),(825,3209985700644520189978),(827,3394610777814538117142),(830,3416445),(841,100949254004974105169363023),(843,1044962122311327951),(851,104576695564619044209549341),(865,80273610948632),(884,8486479672687237652682),(898,76171477306276165937889480),(899,616567590663134074275762970824),(906,73450656225275166661820566),(913,981899081869263046),(914,1035926881885814886),(916,11621858626441855623185),(917,837749804301860922),(922,963869287847886934),(926,1080992019110232231),(931,1135039612819472588),(933,1135006073687965820),(936,616559428347343398083389521968),(937,8855274857350157426731),(942,1139547609419415733),(948,16711983319),(952,126458199982199),(979,13960339651),(1044,1094495120471548102),(1047,1026942225639678146),(1048,113813011112078),(1050,11142049619144025038865),(1060,3481959),(1062,972895730972352647),(1064,68916778559838786648817806),(1065,1121528813870096557),(1066,3547423),(1071,101167351095319),(1073,1288079525166702606),(1075,136353804632183),(1076,136354878374007),(1077,11142315338119512449038),(1079,932354531118465040),(1087,1121528814205984944),(1090,10589007627788848169020),(1091,3514703),(1095,3416379),(1096,2580767),(1098,1134987379708313724),(1099,594245071879327059109264850984),(1101,1040449725382910154),(1102,1139536064882999490),(1103,2914801762269296582678),(1105,3481903),(1108,4464503924087350042638),(1112,1117005969500332110),(1113,117659958960158),(1115,3547439),(1118,3514655),(1119,1135006074023149614),(1121,14315123807345938333762),(1122,111230104191694040954888240),(1124,136347428249630),(1128,132503769120943),(1130,3416411),(1131,138547123134494),(1132,9187573055923462799573),(1136,1139547611231748312),(1138,2744607),(1139,2951834874649078087697),(1141,1085494517078286505),(1142,138554572283928),(1144,35666558697440186103701518),(1151,15503745190),(1152,1085481321395232934),(1156,9150670557827942449320),(1157,134702658117778),(1158,100617059377294),(1159,133056343752823),(1160,126456320278555),(1162,16711983288),(1163,132505715417264),(1164,94905289007684416478355482),(1165,136351858475181),(1167,138554371571884),(1168,3122240455364105195389349438561857214248787978),(1169,136123913954134861145157962233594213646345),(1170,37783101309053563100954672),(1171,936862533691826311),(1173,11437373169657520209951),(1174,9297996783847455719596),(1176,1135039609732268201),(1177,1116994973847191595),(1178,8892357580805304344770),(1181,309519165923766777377276010522),(1182,96216797241383),(1183,1117027414004408500),(1185,103915594293390),(1186,576949579437753854169768378502),(1187,3416427),(1190,132505916866767),(1193,118211393167510),(1196,2028404386284037923462673126735878),(1198,3247018808627060531226),(1199,837766299459616934),(1201,8412710711340798976150),(1202,1085485721589465289),(1203,74962293209726508034818248),(1204,1026940026482163906),(1206,132506990534832),(1207,1121521666105114818),(1208,1026942225236975816),(1210,1026942225773822146),(1212,132505044336838),(1213,8966158070098450620623),(1214,1085492868750647490),(1217,119310837670039),(1218,1094495120471548054),(1220,1288077324264357913),(1223,84629271881429188815798289),(1224,1292566082363932698),(1225,26296350451642499535708185),(1226,136903627784342),(1227,117660226895895),(1230,13356005721448725102666),(1231,1121528813870252208),(1232,1288079525166702614),(1233,2028466291749516060052333485178886),(1234,104576031414278396255133725),(1235,9298244508218461757648),(1237,1040449725517127830),(1238,936862535235518631),(1240,1035925232752582790),(1244,114363102478471),(1247,69521204589670402503540930),(1248,75264635363109006095343816),(1249,136903963369680),(1251,8486331036855090659496),(1252,60149757574454637334357633767800373282),(1253,15906570445),(1254,118761685434451),(1257,37783212016548400826384464),(1259,1121530463808970968),(1260,12765709898993713274909),(1265,12765561280205473407007),(1266,12617969311018801094687),(1267,131955691233486),(1270,114852675792886373922201692),(1271,1040450275608510671),(1272,1121528814205984976),(1273,1288072926217846801),(1274,136905573990583),(1275,8929206035155875692742),(1276,1085494518957662409),(1278,132506990485703),(1279,846851936530965895563809734663),(1284,2150183021712667094620374800023562),(1285,136901815623856),(1286,8560329705972183711912),(1288,8523422700980246069390),(1289,1121523315976560841),(1295,9298280542513911234761),(1297,1139547610493149365),(1298,1135044011537080521),(1299,1121529912375042229),(1300,1135041812513849533),(1301,1139547610493419733),(1302,1121523865061089449),(1304,136903627743435),(1305,5111783787408652626005325860470984),(1306,977398780709626007),(1309,9039931532844889342146),(1310,102816686669997),(1311,73450729886136926427553966),(1312,9187564044322335940742),(1313,76473745672681269380055234),(1317,1288077325875011598),(1318,109415461452963107158966287),(1319,819750800968704143),(1321,8855486620551492485288),(1323,1135039612819472587),(1329,27808651491856696255627278),(1332,1089990971155439762),(1336,8966090515553747280019),(1337,564564738694185799157019934888),(1338,119861331747017),(1340,9187505488733436240066),(1343,1139543211574493391),(1344,9298280542513306984628),(1346,116009685147786),(1347,114852675792881974466011165),(1349,8412683685340961161351),(1351,1085463729074946190),(1352,932356186829086859),(1354,8486322025257252274310),(1355,12214829110),(1358,1040428282691272873),(1360,94905289007702009469853725),(1362,1288079523287638030),(1372,1040432681274695830),(1378,1040455773166624934),(1379,69823804979453883109982342),(1380,4908912639373555927299068930474130),(1381,1080966169043017775),(1383,15369437304),(1385,9187577558973266985127),(1387,136905573990589),(1389,127008760782983),(1391,1121528813870399654),(1392,277328795044833386145847509058),(1393,16980328538),(1396,114852675792886373922201660),(1397,1035947225669755014),(1398,119860392173706),(1399,16616688715103144019930474951534026758),(1401,5301985295),(1402,13824811023),(1405,111225898279992691517685777),(1406,4722897951059538599958),(1408,113262180548635),(1409,131953878499355),(1411,68915929865480813361356946),(1412,8412526042313250930856),(1415,98967590600734),(1416,1135039612819210412),(1417,8892172917825204510886),(1418,8523413693231168536710),(1419,102266997956777),(1423,8892375604000108069040),(1425,1531920),(1426,1121514518809747640),(1428,8744783630964809621698),(1429,131949784834078),(1431,1040455770549117063),(1432,96768768532615),(1434,1135044011469701289),(1435,623997044361407791257462669479),(1436,76171477306276163790143656),(1437,6862981525173181964454),(1439,139100771778736),(1440,138554640228553),(1441,1139547607473193129),(1442,8892357585203820658882),(1443,2072606),(1444,9335174027362191507637),(1448,62569069330520607659778214),(1449,9039931532845224943810),(1451,1117024664621359272),(1454,1121523315976298665),(1455,2842927),(1458,1121499123834814637),(1459,136901480038566),(1461,118761685573767),(1462,1117024664621293736),(1463,136904768684215),(1464,70428415436174596618125454),(1465,1103483076057931942),(1466,9187451444436852465814),(1468,64986515114354246910296094),(1470,70428415467721786926940354),(1471,139100570378413),(1473,8929061902373466046630),(1482,157246404902959),(1483,981898531710288010),(1484,1116996073896149165),(1485,128106460790951),(1488,139100503318704),(1489,76472970630178407433207976),(1491,737310),(1492,103366375415984),(1494,133044061331471),(1497,108203214755541698524864550),(1498,599232499111769452597506064552),(1500,16175112368),(1502,12322888959833724805134),(1505,614091105974070521880817033383),(1506,101167351849095),(1507,75264635363083714307678375),(1508,75264635363083714307678358),(1509,7158129430351393734795),(1510,62127843434526),(1512,131955691249870),(1513,68725718106141),(1514,133056478109894),(1515,9334890271995076182182),(1516,2089335804690251633263741172465674),(1517,828762948898177171),(1518,1121523862846480534),(1519,1117025763930808425),(1520,1026919682966675598),(1521,1116991675178483832),(1522,1099011915177935026),(1525,12802616916633994362940),(1526,8412566580757278351528),(1528,1121528810917257389),(1529,1135041810835923124),(1531,133052987965608),(1533,68916372587337482744447110),(1534,124806650757288),(1536,8412557571359201657000),(1537,1026919682631073959),(1538,8412526040113757872262),(1539,102816686661805),(1540,1135041812513841332),(1541,133054732312657),(1542,1117012562744901725),(1543,136901815558313),(1548,1010189298486272970121208676377),(1549,15680295474736128458800),(1550,68915671629080378624761991),(1551,133056410730662),(1552,12550373406),(1553,977390530680995974),(1556,1121515614361501830),(1557,9298262511619103187123),(1558,6936818046012461760659),(1559,131944684052510),(1560,968375087236792467),(1561,1040432681274720431),(1562,69823878640316744065187990),(1564,1121529364296949929),(1567,9298280542513306992820),(1568,1135044011537260713),(1572,98967590600728),(1574,1139542659402473646),(1575,927840490828922958),(1576,119850727104539),(1577,58278075949083),(1579,32438747488271),(1580,2072805),(1582,1121528813668868272),(1584,117651435413527),(1585,117659958239255),(1586,837769589873303595),(1587,32342123247851515010080785),(1588,6107389979),(1593,247607957310063223079140941863),(1594,932341891634380939),(1596,1121530463808970936),(1597,963872580610285595),(1598,75264598474125008059375810),(1600,132506722099376),(1603,136905506881717),(1607,8412706208291061620930),(1608,1292559484488859662),(1611,11585037196439035723823),(1613,1116996623987441784),(1615,623997044361407791257462661287),(1617,626472924366146514227314466984),(1618,72846377841457033391915177),(1620,6125886919503658430242193880244238),(1622,9298280542510018601129),(1623,9187564044322940010673),(1625,932341891634348167),(1628,9298262516566905512115),(1630,1080962878159519856),(1634,7158165463545855164550),(1635,1080983764852793371),(1639,75264524637584925044097192),(1640,136351656632348),(1641,1121528813870317752),(1642,8966158054153451397289),(1643,15571148995),(1645,1139547609419653304),(1647,623997043402050974995499638963),(1650,1080977168656080974),(1651,1135039612819316912),(1652,1121529913448792245),(1654,72846304009446391815987376),(1655,1026919682966642856),(1658,37782879876059934434238478),(1659,139096274894954),(1660,34156102417216046910119953),(1663,1117012566570098778),(1666,11585690321747620855855),(1668,1080966172666880043),(1669,10552672619530864517134),(1670,1135043457754038391),(1673,1080977165501472815),(1674,1116994974384054330),(1675,1080966168439021595),(1676,1117024661198004336),(1677,126456051982360),(1680,1040432681274704047),(1681,9150566947541339070491),(1682,1139547609419407541),(1685,10551929449170048598031),(1686,100949475365900790123339790),(1690,1035947775424913498),(1693,8929075414271926919334),(1695,6789212565475876470904),(1696,12550094864),(1703,75264598469620855723155623),(1705,10551929455767118389273),(1708,1135009369000632363),(1712,102816686694576),(1715,1040450275608486038),(1719,8486349051803691532462),(1720,8412692695292820635790),(1721,69823878775441777262977166),(1724,1288161449186115696),(1726,1121529913448792243),(1727,1080994214576505000),(1728,8043618117555973234715),(1729,981886977240719387),(1730,1121528813870317751),(1731,9187582062569740214446),(1732,5111783787408652625982233968566452),(1733,1035937327380496551),(1737,14020088508101262016536),(1741,66196326490279354777616518),(1743,1080990368768385136),(1744,126458199466012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c17c83f91385 0x2dbc0278183181e 0xe8c122809b0722 0x1df448783e113ea) (w 0x302c0bf41838276 0x157c50581b10d6e 0x1f3438e804f103a 0x60c3b2846d048a)) (q (w 0x4ec3be8b6f16fa 0x243c1f087b50052 0x114c35b4223814e 0x1a411181ed06a6) (w 0x11b45be81830eca 0x157c3da824516de 0x13c40e813b0efa 0x203c01487cd0e3a))) (q (q (w 0xa6053890f07c2 0x72027c37303f1 0x4ec3be855f0052 0x29e0f08c308053) (w 0x14bc29684831475 0x7b6034833e8307 0x8ac1e482051811 0x88e472833e83f3)) (q (w 0x3ea168c0d701f1 0xc4603182db9922 0xc4e1208b7318f1 0xcc6002800d017d) (w 0xd0e4f8818f133d 0x3d41bdc8550945 0x10965b7801c8843 0x20d2213c00d1795)))) (q (q (q (w 0x239469644298376 0x1136035810a8873 0x239a0fac1f5017d 0x5a44d1445d86b2) (w 0x235412c847787ea 0xaf415a8409111e 0x27cc2cf829f0b32 0x133e18180d900ca)) (q (w 0x23c2276c62d07e9 0x25e41a682b300be 0x147e0cc80848a37 0x88e03282230681) (w 0x14960d08531183d 0x149e06c84ed0b95 0x1ba22a7c26504b1 0x1c8c1ee8aeb009a))) (q (q (w 0x11e466b404d8f4e 0x11402883328ab3 0xee417f833c808b 0xaf415a86210c12) (w 0x3ec111859b0b3a 0x88a17fc0650abe 0x23944f9455b8166 0xaec2ad457d867a)) (q (w 0x38427688628b57 0x10c41a9833c89db 0xa7c2ce84030c12 0x1daa2d7c30301f2) (w 0x172e33487910a96 0x7f62df81fd0f15 0xbc156c0050559 0x14c43e6402f9482))))) (q (q (q (q (w 0xf5405983b88ba3 0x179e2b487d08bcb 0x1c22f8c3e70915 0x17ee486812f0092) (w 0x41608081050939 0x14ba30fc0d90a29 0x33a2311c22d146a 0x9c0d346258492)) (q (w 0x3641c040278356 0x31e402e8cd28c4f 0x18de46b871e8c5b 0x6640cd87531595) (w 0xc2e18d830a8c73 0x3322bec0650af9 0x22404380f70b1a 0x7dc266408986ee))) (q (q (w 0x175a1bbc2bb03ef 0x5d41ea8413198e 0x104c410458d903e 0x19dc4c987eb04de) (w 0xb7454a879502be 0x1f74059858d16de 0xb2c17982cd0592 0x100c15986dd0dfa)) (q (w 0x19dc3ca458d8856 0x27d401e82dd016a 0x25d41d581750fd6 0xc9c2c682b1113a) (w 0x1ff43d884030856 0x331a01ec2fd0e36 0x18ee581858d8a76 0x51c0ba463d8e36)))) (q (q (q (w 0x175c3ee83e10c83 0xf421883cf0c7a 0x1f2c1a6834f0566 0x1b7403180650ec6) (w 0x17c1a9871b0d6a 0x191615985d6807b 0x104c3f58cc707e5 0x25a421846478806)) (q (w 0x2941cb80ea8c93 0xc6417185f3072f 0x25bc05983b911e2 0x270c21887dd079e) (w 0x1ebc29f86470ada 0xd4c3fe87b10ff6 0x190428886dd0abe 0x23542c986b500ae))) (q (q (w 0x3e42cd86210b32 0x1c6c01e86fd01aa 0xcc0a7807c8c9b 0x9cc052889700da) (w 0x1ebc07780eb04e2 0x1e5203ec7fb0e7e 0x1fac13786518a76 0x3be1f980ef0ca7)) (q (w 0x5a432846558dfa 0x195420587eb102a 0x1bf402b871b01aa 0x193441046518d6a) (w 0x164c46a80410ca2 0x35402b80f90b32 0x1bf435a871b007a 0xb9c17188f081ab)))))) (q (q (q (q (q (w 0xc644b784308c9b 0x19461a987fd0f62 0x32c1dc8079072d 0x19442f980a507a2) (w 0x270c3ee80b30c9a 0x1ebc410856d0c8e 0x1ad42af83530ff6 0x190428886dd0dfa)) (q (w 0x163c2cc88d50b26 0xf407c859b0c42 0x2cc06546478e36 0x270c21887dd079e) (w 0x2cc1e880ca8ca3 0xfcc32980ec8cab 0x1b7437e840d014a 0x3e42cc88d50b26))) (q (q (w 0x2032329c71b007a 0x28423f8577057e 0x8c44ba80cb0a5e 0x1f449087eb00f2) (w 0xf2c20180ad07e6 0x1f741ec89c307c2 0xd4c3fe87b10e7e 0x144436e86fd0d6a)) (q (w 0x166446a859301aa 0x16742c5859b0b1e 0xa7431485f501f2 0x18441af859f0566) (w 0x190432386530b4a 0xf438d87fb0f5e 0x11fc4ba865080fb 0x8c44ec852f0fd6)))) (q (q (q (w 0x32c06483cf0766 0x32605987fd0f62 0x1e4075854101d1 0x13dc2b780a10192) (w 0xcd42cf807d057a 0x1694461861106be 0xd4c3fd873f0f5e 0x35436e86fd0d6a)) (q (w 0x163c2cc88d50b26 0x3e42ce86090b36 0x191c329871b007a 0xfcc3f5407d8c82) (w 0x1f744e1840312ea 0x1ff43d882e10c9a 0x3e42cc88d506a6 0xc7c19080ee8193))) (q (q (w 0x235432380c900fa 0x157c07c85990b26 0x1b7437e871b007a 0x29432a407d8c82) (w 0x184c2b785ef0062 0x9cc2c240c98c1e 0x18ec03e40d584e2 0x269467b407d8e36)) (q (w 0x100c37e87eb060a 0x122452987cb05ea 0xc12077c2fd0a22 0xa9c1f185290aa2) (w 0x9c423f80ee84e3 0x3e42cc88d500fa 0x10c438d803d0c7a 0x3be32083e706a6))))) (q (q (q (q (w 0x8e01881290045 0xa742d4808f0779 0x1ebc2eb83cf07a2 0x1c6c3fe87b10ff6) (w 0x270c1f0814c84e3 0x1ec413887dd05eb 0xd5c19b85110ffa 0x1b7435a8353066a)) (q (w 0x18f403e831b0c82 0xdd44ec427181de 0xd7c30a80c90ada 0x32a064c55f0c9a) (w 0x2941cb839500f2 0x153430b80d4863f 0x32c24881490142 0xbac22c84551242))) (q (q (w 0xc7c57082e905ce 0xf1c1e482b3015a 0x139c1f8882106e2 0xf844e08403113a) (w 0xc3406487dd1386 0x1ebc40682710616 0x1ff43d887fb0e7e 0x1bf435a855f06a6)) (q (w 0xc6c32085110dba 0x19f446a859300fa 0x166c321858f0b32 0x1c6c01e863d01f2) (w 0x226c3ee427181de 0xd4c1ab864d0f96 0x226c06487dc85d7 0x1cfc3d787cb0616)))) (q (q (q (w 0x1bf435a83530ff6 0xbf432085110dba 0x166446a807d0636 0x18f407c859b0b1e) (w 0x326138871b007a 0xc2e37e83eb0845 0x16a4185808f0fd5 0x175c1e783d1053a)) (q (w 0x1ec43fd87af0fba 0x2072185c71b0ffa 0xc2c4e18975008e 0xbac0648335066e) (w 0x1ff43d880ef04e2 0x1b7435a855f06a6 0xc6c17e86410a22 0x1c6c01e863d00fa))) (q (q (w 0x1e5429d83bc8193 0x103419a80ed04de 0xbac2f7835f014a 0x1ad42af87fb0f5e) (w 0xc6c17e86dd0dfa 0x3e42cc859300fa 0x17fc38d803d0c7a 0x18042b685fd0c1e)) (q (w 0xc12077c6410a22 0x1f744e182f50a76 0x1e413786550f2a 0x29420680eb01da) (w 0x1ebc19a83570bde 0xd4c3fe87b10ff6 0x163c2cc85930dfa 0x14fc01e80f90b36))))))) (q (q (q (q (q (q (w 0x15340a480d481db 0x10dc1f884910112 0x100c4ba84e70fd6 0x11543ee89c31382) (w 0xb9c171864d08b2 0xd7c170829b05d2 0x183c077880d01da 0x17f42f485ed0ada)) (q (w 0x1fec39f85ff0c02 0x157c1a987fd0f62 0x144436e86fd0d6a 0x235403e831b0c82) (w 0x166c32185990cfa 0x1c6c01e863d01f2 0x1fac184881481ab 0x29457082e112ea))) (q (q (w 0x1ebc4e1840301d6 0x1b743fe87b10ff6 0x16642c9831b0c82 0x1c6c01e863d01f2) (w 0x32435a86fd00ae 0x29603e835301aa 0x2b841cb83d10771 0x2943ee80b30c9a)) (q (w 0x1b742af87fb0f5e 0x16642c9807d0636 0x18f407c859b0c42 0x32402b871b007a) (w 0xf635a86fd01aa 0x1f401e83071029 0x96201ec0d50192 0x223c46a867d0926)))) (q (q (q (w 0x1e5413788630b32 0xfc203ec539102a 0x14e440e40a5939a 0x7429a81748193) (w 0x3ae18e84a881ab 0x1df2076c4f31039 0x1c82077c71d12ba 0x22dc25141498a2e)) (q (w 0x1c72138c11f0332 0x242214dc77d1496 0x1112171c111095a 0x15a426642e79122) (w 0xbae0978bec85d3 0x111406b889101e9 0xc1e299831481eb 0x14ac08982fb0915))) (q (q (w 0x5c411430b9b12 0xc362b48567103a 0x177218ac029091d 0x18c2ca431b8162) (w 0xc7e0318472863b 0x337a190c02908e1 0x30fc24582a705f6 0x3021afc1df03d2)) (q (w 0x77c0e481a7038a 0x79c0f486348393 0x38e07180be872b 0x274a1cbcc39199d) (w 0x1c84372840b1656 0x35821d9c7130e36 0x18643e843bd8442 0xd7a1ecc8210d76))))) (q (q (q (q (w 0xef429a8cad183e 0x2ec11281e90026 0x4e1108395005a 0xe5a0b9c1730391) (w 0x7a40ef85350c5a 0x4c110891502e6 0x30a42964173844a 0xe56217834e8393)) (q (w 0x270a1c8c3a30721 0x32e40b980bf0646 0x30a42968c2b0556 0x7a40f38013000a) (w 0x14b2191c5350442 0x336a1c8ca690722 0x10f4562439787ca 0xa240ac835f017e))) (q (q (w 0x140f48c3f04be 0x894009832302e6 0x14d40f381df0442 0x91c2428c3e800b) (w 0x8b461a8c9e8027 0x7a406082470026 0x11c2009c00503be 0xb4439040c1815a)) (q (w 0x3ea0efc79b0e06 0xdec43141e78166 0x5442208b8283d3 0x97e57a84728443) (w 0x3e2191c7a70f3d 0x3352000c0e10002 0x31f41a14247848e 0x13cc63c43438232)))) (q (q (q (w 0xf04513437b8482 0xef612081e309e6 0x15221e0c5210781 0x36c22289d9009e) (w 0x157c6d081610816 0x142c28783b1049e 0x235444785930a0e 0x3844c485990cfa)) (q (w 0x1c5c28586d9009f 0x15643d840db8a16 0xf8e611839481c3 0x109451980c31289) (w 0xac09c81a107c6 0x4bc60040c3803a 0xf9e116822b180e 0x34fc5bf84d9193d))) (q (q (w 0x2f2455c812f040a 0x914288822d0456 0x3d438743f1803a 0x74c11281a500be) (w 0x16fc38741a5815a 0x151c34288550a6e 0x6945b38bc709ce 0x1bc4132818719ca)) (q (w 0x34841448d890fa2 0x91408b81c316fe 0x1e1c1f880ad003a 0x1e1c23a86f0834b) (w 0xa438784cd117a 0x4bc5e38c4f09e6 0xfc4056801d048a 0x307c245440d834a)))))) (q (q (q (q (q (w 0x260c29582fb0847 0x2c1c20f820b040a 0x91448a8511038e 0x745b380930f3e) (w 0x34ec298827e886f 0x103421b8289040e 0xfc400e8245034a 0x2c24097895e834b)) (q (w 0x1c845748718840f 0x103624784710cf6 0x1f6a21bcb790e21 0x41a220c7e315d2) (w 0x19f42208c3101c6 0x91421b85bf0b32 0x38e11280ad003a 0x142c69a80db1025))) (q (q (w 0x2b420680e30762 0x2084205807c81b7 0x1c6c3f58cc70dfa 0x2e43c4407d8a6e) (w 0x36c3c8872b0a16 0x2f1c273807d081a 0x250c0d3805f00d6 0x19641de8207030e)) (q (w 0x2b448a85310a6e 0xa241328b311a42 0x362206dc01d048a 0x34ec5e38553041a) (w 0x914690828901b6 0x2bac42840db803a 0x15c44a28295084a 0x38e00e8245122a)))) (q (q (q (w 0x10940618d9b14a5 0x13f40718c3107c6 0x2f1c0ce81a11b12 0x245401582250272) (w 0x30e0e3801d048a 0x38e1ca802d07c5 0x23fc07180250899 0x24c10582050616)) (q (w 0x9140618b671706 0xb405f40c3803a 0xbec245846b158a 0x2e0c049820b1446) (w 0x10f400e824516ce 0x68427d8be08617 0x2454061830b178e 0x30e0e3801d048a))) (q (q (w 0x2f1c0d084f317c1 0x70c061841f16ce 0xfc40d280db038e 0x7412289150a22) (w 0xa4c14a83508187 0xd44192834e81b7 0x1ab4550869a834b 0x223c35286bb0d66)) (q (w 0x1714239859900c6 0x14c408f80ad0292 0xe52149c0850a6e 0x9144fa852b08c2) (w 0xa40fb4295803a 0x974239871083ef 0xe546b982b303ee 0x2b404283cf074e))))) (q (q (q (q (w 0x22f42618d7883ef 0xa424784cd0cb6 0xd4c15883a313de 0x11fc230834f034a) (w 0xa540fb842508da 0x24540d880770526 0x89408f801d048a 0x11d438d41f781b6)) (q (w 0x3da12ec6fd0f2a 0x130c0dd869d1a2e 0x133432d88bd04ba 0x13c40148085091e) (w 0xd3c0d283530562 0x27d4236847f08c2 0x91406d8915084a 0x1d4c4c940db803a))) (q (q (w 0x2b2c43786990d36 0x14dc14981490376 0xf9414a83950a02 0x9f42278265010a) (w 0x4d460280db0512 0x7dc05689150056 0x1f20a4c01d048a 0xa5435a850100c6)) (q (w 0x36c0a483e50e36 0x245409a8c0504fa 0xa2401580ad010a 0x52600e824503ee) (w 0x2b4c088855304fd 0xa240a48293938e 0x89400e824503ee 0x746c382948293)))) (q (q (q (w 0xac0a481130286 0x9141498d6e8287 0x2d4c4f74149844a 0x30a40e483311136) (w 0x1bc008800d0096 0x7de0158245122a 0x35bc569820d0291 0x50c112824503ee)) (q (w 0xb9c23a4143803a 0x1aec18887208293 0xb442841f79ab2 0x7241f2800b178a) (w 0x91448a890b13ea 0x745b380930527 0xa4c00e41438286 0x5646be42938126))) (q (q (w 0x228c0dc8194852b 0x1e6c41082550bc2 0x14dc35641b99ab2 0x1acc34d893b0816) (w 0x228c0cd80630d6a 0x1d4c68b82550bc2 0x18e212acc2f1596 0x1c620cac19518ae)) (q (w 0x223c64b825718a6 0x265a173c1950b76 0x18c3a8847307c2 0x1e4c352870b0942) (w 0x6e412a82e70f2a 0x6e60e9811f04ca 0x95600e83e116e9 0x1a943858997063d)))))))) (q (q (q (q (q (q (q (w 0x1bcc03181e68617 0x79e372869b0d7a 0x1b8c3908d530fc5 0x22f40f382e704de) (w 0x6c418581950b82 0xa42b0431f9416 0x265c17387531a2e 0x1004225806f01b6)) (q (w 0x25c509853d12ea 0x1c00a800d0136 0x6e40f78c9f087a 0x245418f82650402) (w 0x74c116811f010a 0x95400e82450456 0x6ec17340078286 0x66a04bc7dd0d56))) (q (q (w 0x178c45188bd1a56 0x1d4c68b82530bc2 0x25e04b82e7185e 0x36e451802909c5) (w 0x282c0d88531032a 0x47c042809704ca 0x8b412a822b03a6 0x7400382450286)) (q (w 0x25e565830a800f 0x8b408f8085000e 0x50c12a801d048a 0x50e29b8028800f) (w 0x2bd42ca81670f91 0x344c3c3870f1602 0x30c04280070373 0x30e12f870e800f)))) (q (q (q (w 0xa24129c55315a5 0x30a12fc151026a 0x90c12f40c39a26 0x97e121811317ae) (w 0x44408981511259 0xa5450541518486 0x44c5c1811104fe 0x90c12f815116ce)) (q (w 0x97e2f387ca82a3 0x6d612185310369 0x21449981bb0639 0x1c0438f80d7036a) (w 0x5d42b587990d72 0x223c2a78288852b 0xb442ca85990362 0x104403186fd1606))) (q (q (w 0x6d41fb808502ce 0x5d414a87950d6a 0x546003824302a2 0x5d4298856b1045) (w 0x1c0ba8531103a 0x2b140cf81f4852b 0xbec5ed848b01c6 0x2e843ae8bc9178e)) (q (w 0x91462684fb1446 0x2052071c531087a 0x3e42cc888f1232 0x208435a808500c6) (w 0x166420584ea833f 0x14dc07c88150fd6 0x2b4c6c4805f09ce 0xa246908b511286))))) (q (q (q (q (w 0x2c0c137819f0386 0x91408b86fd0e36 0x51c41087b10f2a 0x9140768bc6833f) (w 0x74c056814881db 0x7d61228b67045a 0x2b4c53c84611359 0x3b46c389f50a56)) (q (w 0x91448a871b03ea 0x32f437e88210f62 0x1f2c3ca8147033e 0x1572076c29502a2) (w 0x39a0a3c5210856 0x154427c84310116 0x4f448a814713ea 0x14c41228c4d1706))) (q (q (w 0x25c11d81948117 0x6c46bf808b0d2e 0x4f4602827d1416 0x2e0c5da843d023e) (w 0x21448a85330a62 0x2140dc8245189a 0x108a045c29502a2 0x2f1c29882fb1306)) (q (w 0x13ec511875d1792 0x9145bf8c4f012f 0x4e40718b82828f 0x2e0a071c531048a) (w 0x38c6518009180a 0x22c5bf81470a62 0xa54122891502a2 0x1cf45768a528117)))) (q (q (q (w 0xee418c8bd881c7 0x2dbc1e7804d11e2 0x1f8c07e816901c6 0x166c05c80ad0c42) (w 0x342c66280e70456 0x17c03584f109b2 0x250c56981370e42 0x206c1d287f104ca)) (q (w 0x22fc29b828916a2 0x24542af874b1b12 0x1e6c4038749048a 0x204c0c986e30f7a) (w 0x2d9c17d873c809b 0x38e0f18c870c4a 0x30a2026c04d104a 0x24c1058a79124e))) (q (q (w 0x2ae46908b67117e 0x24540c9804d0272 0x1652026c7bd048a 0x1c8406b80631ab2) (w 0x13404281bb0e06 0x22c12f879b0d76 0x54414a80ed0ad2 0x13600b8007800e)) (q (w 0x6c4227848d1901 0x1fc40318c670002 0x22e3cd86bb1036 0x1ae468287290fdd) (w 0x14dc04585670f32 0x3412045c63706ce 0x18c1688599111e 0x159c3cc86b90e02)))))) (q (q (q (q (q (w 0x84404588250c6e 0x3b62b3874a8127 0x134049414797c6 0xa4c116404d800e) (w 0x13400e824516ce 0x31e42658ac8809b 0x7840f1820517ba 0x182a049c245044a)) (q (w 0xd320a8c0bf0786 0x34037819594ae 0x31e427e89351852 0x32bc01580e11b0a) (w 0x12dc049822b00ee 0x271a049c245122a 0x282c100820d18f2 0x3012049c2450126))) (q (q (w 0x8ac4e3802b10a6 0x14dc1b1802e81c3 0x290400c84d1178a 0x34fc20288530322) (w 0x24542888a0b01c2 0x7346014019848a 0x24c12289150032 0xbe16881e68033)) (q (w 0x24e0cc85c1117a 0xc2c049805f0329 0x10ec3318d8b0d2e 0x6c431b808b135a) (w 0xda408f80850422 0x26b2045c019003a 0xda40458c810cc6 0x1c042804d0032)))) (q (q (q (w 0x13618688248033 0xbe07d802f132d 0x6600385df0031 0xd32045cadb00dd) (w 0xd1c30540e1860e 0xbcc045848c832b 0x3c070819512f2 0x134425684ab0012)) (q (w 0x14c421e84c51902 0x90c11f8369043e 0x2ec0a8408b850e 0x8141f4822b014e) (w 0x131c2ae83a7127e 0x131429882850282 0xa242ab84d0814f 0x87c44e894d014e))) (q (q (w 0x29d2053c08b06d2 0xf5428d40e18a66 0x1fbc3e986d30e26 0x1474084415186d2) (w 0x1c72084c8b710aa 0x1e5c35b881718ce 0x546042804b02a2 0x18cc38c89e30fd1)) (q (w 0x16420cac1090c96 0x18cc42a858107de 0x65414c8c6907e6 0x5441a682fd0f2e) (w 0x2fc11381d30216 0x2e5a085c369010a 0x6c4085800d00de 0xb24269849f1362))))) (q (q (q (q (w 0xbcc4fe82cb059a 0x253453f84030e46 0x22c05382a501c2 0x742af83690646) (w 0x1c00c8531098a 0x1f3a045c5d10033 0x38600e80a78ace 0x166444789190f91)) (q (w 0x1c3c5808af505a2 0x21404587d10de2 0x150a00cc0190f0e 0x1332045c38110be) (w 0x3dc3df88bd0a16 0x8ac4fa80ad07c2 0x1f1c50581ff041a 0x640e582451a42))) (q (q (w 0x1c00e870f1602 0x1004278853c8217 0x109c02589f50306 0x25f4217836b085a) (w 0x6444a184d100e2 0x7d409b810b1612 0x1f4437885df0e1e 0x7412284c51416)) (q (w 0x1c00c81cb1772 0x17ea085c7870f3e 0x2e84584890d178a 0x5c07087d116fe) (w 0x1c00c81cb1772 0x10f40ed410b8216 0xb8c5e181ad0092 0x2c243e884ad0a62)))) (q (q (q (w 0x8fc122824301c2 0x640e58bb90216 0x245c4a640e1800e 0x25e424683a907f6) (w 0x320448086630272 0x90c584824506d2 0x42e0e58bb9047e 0x81a0a8cb7f1745)) (q (w 0x6560e58bb90226 0x3fc4fa83c10a79 0x7fc10686591672 0x6440ca81511612) (w 0x34841b48c8109a2 0x2ee4070810b11a2 0x1e00380190396 0x35bc51f8cad06bd))) (q (q (w 0x28ca00cc2451416 0x30a41c880bf164a 0x13f40ce853b185a 0x9d45d480e309f6) (w 0x2f1c09b8139180a 0xf9c0028229025e 0x3861228915180e 0x1a07fc00701aa)) (q (w 0x14d402640d581aa 0x1cf209bc0070217 0x14114815188c2 0x27d40fc83c7164a) (w 0x7c1f083910a5e 0x7e29d8535048a 0x1aec35980290949 0x1f720cac0630d6a))))))) (q (q (q (q (q (q (w 0x170c23986dd0166 0x28f41d981b1032a 0x4f42188c0506a6 0x1741d5846d02aa) (w 0x361c2808a81166e 0x91448a808509ce 0x2cc3df405d823e 0x26b4061870f0d9e)) (q (w 0x27d42958461085e 0x21408f805d15a6 0x3fc29d8535048a 0x1c06a801f026e) (w 0x2d9c002822c803f 0x7c02ec245000b 0x1c29c800701aa 0x35629c8006803f))) (q (q (w 0x1dc0bb8c291b09 0x301413a8ba911a2 0x307411580d51872 0x131402e8bf10026) (w 0x7c0038245122a 0x9d40768c9a803f 0x7c09b801c81ab 0x2c7a003c0070a72)) (q (w 0xaa462e401f994a 0x3fe28385e481db 0x61209bc5590685 0xf94515413d8816) (w 0x35613c80d482ef 0x259a0c2c21f134d 0x165c4df4195843e 0x6e63d382de833f)))) (q (q (q (w 0x169a0edc59716f9 0xa42e341e18a0a 0x7e6153870683cf 0x60a103c1011411) (w 0x142c1bb4183852e 0x89e2b585ce843f 0x114a11dc5cd1465 0x165c0a6423f86b2)) (q (w 0x90e16c8174829b 0x7e20f0c56b03c1 0x90465141f9855e 0x9e60e580848483) (w 0x17ea11fc067047d 0x11e45884293838e 0xa6626d83c6852b 0x2422154c5370099))) (q (q (w 0xaa400e42af8316 0x1ae42b586b48553 0xaa629982a88597 0xb3600e8b470c6d) (w 0x1c043f786a71031 0x106c40c42d9904e 0x1c0435c87ef181a 0x159c3f842df904e)) (q (w 0x101c2f942e78fde 0x9ac3cd42fb8812 0x1e408780e90a72 0x2244c780cb046e) (w 0xa3c30d80af010e 0xd5c1fa829d05f6 0xf3c2c988d50b1e 0x166c2be8409080e))))) (q (q (q (q (w 0xc0c14f85af0b32 0x1aec40d80d9154a 0x1d2440386e30e06 0x13416f85670f76) (w 0x7417382cd000e 0x1ae203cc3b10552 0xb7a043c6bb0ace 0x1c00e82a90ace)) (q (w 0x5a40204089859a 0x1e6c4d180af80ae 0xd5c19b82bd1036 0xbfc478853906aa) (w 0x2cc454804d0b32 0x1f8c06c8aa507aa 0x201c41386e30e06 0x19403c80890e92))) (q (q (w 0x742af82e7010e 0x1e616682a9000e 0x14d44d180af0f2d 0x15f44ff840906ae) (w 0x1ffc181829f07aa 0x205c3ef86df0e86 0x157c00385310d6e 0x166c310859901b2)) (q (w 0x226552859d0c12 0xc0c3ed88a90db5 0x166446a808907ea 0x22600380d9154a) (w 0x2b8a057c5310dfd 0xb3415480af0112 0xaa4571408980f2 0x319c04240af80f2)))) (q (q (q (w 0x205c3cb81b10396 0x14c429a84d10d6e 0x3a60578079059a 0x14c43da85550c91) (w 0x3644b485ae846f 0xa3e40b86ff0f6a 0x1e407484ab046d 0x14c414740e98112)) (q (w 0x2bc16680e906d6 0x1c03c808918b2 0xfda044c56b0c82 0x1ae4003881f19f2) (w 0x2243f782cd0e02 0x6ec23940af8552 0xbea074c0ad010a 0xc0c14f857d06ae))) (q (q (w 0x12dc2b6881901b2 0x1c0435c87ef015e 0x1c04487b71006 0x1e429f82cd0552) (w 0x4e41714089803a 0x24345d08b09035a 0x1abc00e82cb0396 0x17c03480650d42)) (q (w 0x1c16680790112 0x18140328b0e803b 0x1e642b3879a80d3 0x2266288d8080f3) (w 0x1c8435d83590b55 0x2be2b480070dc6 0xa242c185351769 0x444057827d16fe)))))) (q (q (q (q (q (w 0x113c00e8245022e 0x5545a18b82846f 0x14bc2d6860502b2 0x1a6447883cf1a4a) (w 0x9140038359179a 0x1812147c01d0abe 0x9045878c490b56 0xa76227801d000e)) (q (w 0x44c00e82450441 0x16b41e783ba8443 0x9141168b83015a 0x12ec0cc429f803a) (w 0x47c0978459010a 0x14d414e8113053e 0x181c45b86210c86 0x157c1478bbd0c1a))) (q (q (w 0x2bc147c0070576 0xf4406640af846e 0x2842ed85f3047a 0x16c5778587021e) (w 0x7dc04240a180b2 0x1d2c6208215048e 0x1fc01980a103e2 0x162c15e82b50102)) (q (w 0x166c2ce855b0b1e 0x2cc07d83590106 0x204c37187210d76 0x1eec3a488070f7a) (w 0x144400383350422 0xec42b4801d048a 0x9145eb41f7815e 0x21211ec01d046f)))) (q (q (q (w 0x300c0cc8247825e 0x16744518bd7023e 0x144456780fb0a6a 0x10d214ec01d048a) (w 0x1c5c14fc48109de 0x741228535161e 0x74122829e8553 0x8f40dd8246853f)) (q (w 0x1ac436c80b3053a 0x8f61548535053e 0x2b3c69f8c030451 0xa7600e82450a22) (w 0x78c60f423d847a 0x2f1c61981e39306 0x1d741208c4d1792 0xcd411e811309f6))) (q (q (w 0x8f600e8245000e 0x7da110c29f0441 0x1c720fbc0af047a 0x6642e088bd005e) (w 0x14c429a8b83023e 0x2dfc14480850362 0x7dc08b83b104fa 0x3320fbc01d048a)) (q (w 0x75c0f985771832 0x2cc06b826704ae 0x47c28f40a38146 0x28c3cd8005006e) (w 0xcc02d80570142 0x162c451808100fe 0xaf415a888f0b1e 0x156c2cc859b0b3a))))) (q (q (q (q (w 0x2cc1ac808301f6 0x204c37187210d76 0x1eec3a488070f7a 0x1c10880af03ee) (w 0x741228511159e 0x3a41e540378ad2 0x1408f83e101c2 0x54202bc01d048a)) (q (w 0x15c61040a185e6 0xa441f0852f0142 0x7412280050ad2 0x15c29a86ba80af) (w 0x14cc4fb40578ad2 0x34942d68b830142 0x9141cb83e10a5e 0x14c465440a1803a))) (q (q (w 0x91408b8b7f010a 0xb1a051c1b1003a 0x7c41208579089e 0x16405182210e6a) (w 0x1fc00d82e50066 0x16742c588a30102 0x31ec168835908ba 0x1ccc38886d10d56)) (q (w 0x6c405087890faa 0x7401b8057000e 0x745d082368037 0x1c440dd8092815f) (w 0x28b41f086ab0f12 0x47c0978155010a 0x2e8413e829d015e 0xdc02b801b1416)))) (q (q (q (w 0x135c514401b803a 0x270c1fe89f681d3 0x6845b88a2700a6 0x22fc02a8139033a) (w 0x6c40cc807f010a 0x47c0aa80e90512 0x2f4426e8cc50452 0xf2c1e380b90176)) (q (w 0x162c45182fd0566 0x27d429783d911ce 0xf8406b83590b3a 0x1c8435d879b03be) (w 0x15c00d87bd0fc6 0x741228007066a 0x21200dc0370ad2 0x9140038b7f15e6))) (q (q (w 0x2bd41234037803a 0x8840038335015e 0x156096872080a7 0x2ae420f8983183d) (w 0x1d741208bc71866 0x2bd4034808509f6 0x1444003833500a6 0xdc029c01d048a)) (q (w 0xde2b4800700aa 0x6c01b853500a9 0x32f200dc0070ad2 0x2145bf81b5012e) (w 0x914003833500ce 0xde35a8535003a 0x7c401980590b45 0x6c414e808100fe))))))))) (q (q (q (q (q (q (q (q (w 0x7412282890146 0x9f413d829c80b3 0xf84516405980b2 0x2bc5de81550fba) (w 0x16414f8221101a 0x16742c588a30c12 0x16a401e86dd0d6a 0x742888007018e)) (q (w 0xdc29f873f0ff6 0x3e201bc5350036 0x1ad403280c70b1a 0x18f202cc71b000e) (w 0x10043f540678036 0x1f74048809b05fe 0xf3c1f0842b1852 0x1fec00e8245000e))) (q (q (w 0x2b435a871b0e7e 0x115c24a8814812f 0xcf42af8139101a 0x26e08f803d000e) (w 0x11b404d8d090109 0x8ac01580970a5e 0x7d4222825903a6 0x19c064879504de)) (q (w 0x190c304833d05fa 0x16642cd859d111e 0x1c6c35a806500b2 0x1c01b8821007a) (w 0x6e00d801d048a 0xde38185690df9 0x91427d8bc71899 0xf843794067803a)))) (q (q (q (w 0x55437c8a2d051e 0x19400e829d026a 0x19c37280070d36 0x19e2b4801b0e06) (w 0x2cc37980570141 0xa2404281b1113e 0x194033827d16fe 0x1af4372869b0e06)) (q (w 0x6c00e8245000e 0x6c37e8569023e 0x91408b8bd680af 0x902033c01d00ba) (w 0xcd4089875d03c6 0x9141168b67000e 0xaec11e4097803a 0x1b9405082230de6))) (q (q (w 0x1bf434d805306b2 0x17400d800700ce 0x91402b822d015a 0x6e00d8037003a) (w 0x1be440981490e2d 0x1f8c0a4871080a7 0x14e029821f0de6 0x11d42cc867d0881)) (q (w 0x1bcc3f1871104de 0xbf420087e680af 0x1c5c2d08619009e 0x204c35889110db2) (w 0x139c02b404f843e 0x2a14048804f15a6 0x8a401583311852 0x91402981d30456))))) (q (q (q (q (w 0xf841e780070036 0x327a027c42b003a 0x2b4115822d1a9e 0x13e00e8245009e) (w 0x8ec24580e30c05 0x1c19a89e705f2 0x15e00e82450a5e 0xc1202ec6030039)) (q (w 0x38c02e848b0a6e 0x10c400e82450a5e 0xea02ec04f00ae 0x22f442480ad1766) (w 0x1334271822b023e 0x362448782050416 0x11b44fa80070036 0xec400e82450a5e))) (q (q (w 0x221202ec04f00ba 0x270c0b089f30806 0x204c35889110e2e 0x75c00140918fb2) (w 0xfc0b682070b6a 0x99412c82570202 0x6f422184a11416 0x2bec25e81b1037e)) (q (w 0x167415f888f0cc2 0x186414688e70b32 0x1941ac801d13e6 0x302001c007047e) (w 0x314429b82550052 0x11c4e1403f98f6 0xa415987e31052 0xfc2d088e70006)))) (q (q (q (w 0x1c19a835900ca 0x74122852f08da 0xc142bf80288007 0x7d44e1808b0e7a) (w 0x1aec35580d704de 0x91429780030d36 0x139c02b805d0122 0x7400d804f13ea)) (q (w 0xfe41824003800e 0x1c344e182f503b6 0x144456780030e22 0x174122852f066a) (w 0x1c00e804f00ae 0xc142bf83208007 0x15c05689c305ea 0x2b3c1f0842504aa))) (q (q (w 0x6c00e82450a22 0xd0201fc007066a 0xfc4cb87890872 0x1a943c8870b00ca) (w 0xe00380030f0a 0x194045803f1b3d 0x208438d8b0304de 0x1ec437e87950d6a)) (q (w 0x7412280070006 0x1f401440038036 0x9bc032808b0036 0x1e54410871b1606) (w 0x6c12280070dfa 0x2cac2a3403f803a 0xd04372872104de 0x199432e88550cfa)))))) (q (q (q (q (q (w 0x2b4273846d15f6 0x9544fa852f0106 0x91400383e10b2e 0xfc001801b003a) (w 0x1c645e98924809f 0x1c84386826f0106 0xc00e82450dca 0x15e003803f06b2)) (q (w 0x70c238841f0051 0x85402ecd21015a 0x1c19a8c331572 0x1f600e82450a22) (w 0x11b408f862308d1 0x2140dd817f0126 0x13c02b806500fa 0x7400d8245066a))) (q (q (w 0x1c01f83590006 0x167460d8792809f 0x11b45b783e1005e 0xd6400d808502fe) (w 0xfc3c280830f36 0x194001801d048a 0x172017c0070e16 0xbc6198ab90b12)) (q (w 0x13c3c2870b00ca 0x6c00e82450a22 0x18e2017c0070006 0x2bd4168859d1146) (w 0x7d408f8139010a 0x1a6c35286bb0d3a 0x1c19a8003005e 0x33d46a04003803a)))) (q (q (q (w 0x2bd435d80070d66 0xcd434d869d0d42 0xc0028139000e 0x2fca017c01d048a) (w 0x4e42958b6f1b0e 0xfe00e8245000a 0x22f432d8afb00b1 0x6c0cc85c10b72)) (q (w 0xfc236802f023e 0x1409c808515ea 0xcd400e82450006 0x9d414e402f800e) (w 0xfe00e8b651416 0x4d401f81b1005d 0x741228003000a 0x740708018805f))) (q (q (w 0x2cda00cc02f0006 0xbc00c82750a72 0x741228003000a 0x2cfc12980ae8007) (w 0x7400182451416 0xa745bf8bb48033 0x9142c182210482 0xc00c8535003a)) (q (w 0xbe29a80028033 0x2bd40cc853101b5 0xc0d8801b066a 0x13e08f8007010a) (w 0x884027806703a1 0xa72027c003005e 0x13c5bf8139012e 0x74122802f0442))))) (q (q (q (q (w 0xa72017c0190006 0x2e8459f827d053e 0xc00c802f1416 0x2342001c01d048a) (w 0x144456781cb05d6 0x7412280050006 0x664298294800b 0x36141bd898317a9)) (q (w 0xcd41158077195e 0xa7400e8245000e 0xbe00181cd039e 0x14440e681cf083d) (w 0x13e001801d048a 0x10bc4be84f113e9 0x7bc14e819109a2 0x23442888acf03fe))) (q (q (w 0x91400181cb000a 0xdac0c14005803a 0x30a405f82f508b6 0x4400680050456) (w 0x3b4690829300e2 0x2b3c00383350396 0x9145e280030a22 0x72c0174005803a)) (q (w 0x2bf4385402f8006 0xf3c1f08053121e 0x5cc11283130416 0x5c2628007015a) (w 0x73c0e6829d003a 0x74c00181cb010a 0x9c2029c02f009e 0x31e412a822d121e)))) (q (q (q (w 0x13c10280530026 0xa740428af5005e 0x6c40e681cf0396 0x14445678007066a) (w 0x7400b8245098a 0x1454740078006 0x1c50581870006 0x2fc4009402f803a)) (q (w 0x13141228511159e 0x9fa009c01d0006 0x1314100801307a6 0x7400180071416) (w 0x10bc48589f4809f 0x24c45da81eb009e 0x4c13f802f048a 0x7450584c50402))) (q (q (w 0x9fc4298003000e 0xc26282010026 0x4e00e80071416 0xc5b7842f09a5) (w 0x5e2027c01d000e 0x8340d581c9001a 0x290401f829d000a 0x282c001804f090a)) (q (w 0x8ac114802b000e 0x1600e82450026 0x14088802f138d 0x1c50580130032) (w 0x741228003098a 0x1b4c05887728007 0x14746c180f8800b 0x3605885b6800f))))))) (q (q (q (q (q (q (w 0xe02009c04b062d 0x7cc26040198162 0x204a00ec21d0436 0x14343c8402f876e) (w 0xdc44ec403f8ed6 0x14e0018132809f 0x14ba02bc3710771 0x17dc4b2405992de)) (q (w 0x139202ec2c9126a 0xdfc04740678a42 0x1de00180b480e3 0x1f617c84cb0915) (w 0x15d2041c9cb0965 0x22740058011002a 0x148c140855c8017 0x39c5fd8a728023))) (q (q (w 0x1124004800f023a 0x1d741cb843102b2 0x11fc224800b0022 0x1c3c63387c88013) (w 0x424306833f0d52 0x239a005c16515ea 0x1f0437a86ad0112 0x70c042800b0e26)) (q (w 0x2e21883530362 0x1bac3518cf90ef1 0x4fc389400f8ef6 0x30c239830b0e32) (w 0x27dc23580b5023e 0x214159807d15ea 0xa1c0e1800b0a5e 0xaac1b084ff0006)))) (q (q (q (w 0x157408881170362 0x14c421e85330a6a 0x6340c7843106a6 0xbe45218b6c8017) (w 0x2832008c1190222 0x4421e81110386 0x10c4298855d0016 0xea00ac18d031e)) (q (w 0xee12e8389044e 0x19a420880630595 0x167445e88a3099a 0x2b41e480b48117) (w 0x1fb40f2808b0076 0x6c400a81c3010a 0xe8c1a985330a6a 0x2c008817708c6))) (q (q (w 0x63c21885310aba 0xa1c02c4015831a 0x46408b801509fe 0x10c400580110a62) (w 0xc0c6818f0aba 0x2e29887b5039a 0x46423f87b50561 0x14c40058417082a)) (q (w 0xfcc06e83788023 0x302c34940158c5e 0xcd418180150c12 0x104c3f6881d0806) (w 0x1f3200ac00b0dfe 0x104c20b80150e46 0x14c440788170016 0x2274179848300fa))))) (q (q (q (q (w 0x44429880110f6a 0x1f7a008c1190016 0xbcc008801593ee 0x105408c87b5113a) (w 0xdbc00584130a62 0xc0c19e400b8016 0xee6288d828023 0xda02cc14501ed)) (q (w 0x12c23d407d802e 0x12e426889b069e 0x21a045c537008d 0x127c0d484f508f2) (w 0x441a984d109a6 0x72c30481ab00be 0x107404286b50c5e 0x3740af816706ba))) (q (q (w 0x2c8c352813d04de 0x102c181853f0006 0x21fc196899e811f 0x24e17c87228123) (w 0x203c41188c51049 0xcac19389b8812f 0x28629880288137 0x28e2b380170e01)) (q (w 0x2be28783e10265 0xac4177829913f1 0x23644eb88e10e8e 0x15645dc809107ba) (w 0x2ff456f409188f2 0x135407940b39806 0x17340ab80b3038a 0x334c4eb80f111c2)))) (q (q (q (w 0x4cc04883e108f2 0x24601482110a1e 0x14dc67f81530d71 0x93c10880851266) (w 0x24401481b10e3e 0x1c7a05cc1cb0a12 0x2ee048850905be 0x2b1c527802b1515)) (q (w 0x50c05d402b958a 0x1f3c1b48cec8177 0x143c09985090176 0xa429880b90286) (w 0x11a048c0910422 0x20bc4bd40b9842e 0x2ee02380b9126a 0x13c4296820317c9))) (q (q (w 0x2fe4178963126a 0x306296820309c9 0xac439281cd0541 0x121406084f109e6) (w 0x13141648659030a 0x11c05f83c70792 0x14343fa87a90286 0xa4127809110d2)) (q (w 0x2bc108850f0266 0x2be108809110d2 0x26e04d83dd1099 0x21404c8b5f0b95) (w 0x6c402f806b0e2e 0xac44b882a1069a 0x24d404d861d00ba 0x2bc1b8838b06fa)))))) (q (q (q (q (q (w 0x100c0a1832f008e 0xa428781330abe 0x14343d487f5049e 0x26e108809110d2) (w 0x143c09983631385 0x26c048821110d2 0x13c406083c8815f 0x131432c845106fa)) (q (w 0x143c09980af07ba 0x1ea43fa824f0052 0x84404888690a1a 0x143c4e18132815f) (w 0x24404d821110d2 0xdb41be819e8137 0x67a05fc3e112fa 0x2fc04d40c185aa))) (q (q (w 0x2bc28687f50f52 0x4cc014809110d2 0x140a048c2110a1e 0x1be40b0840b17d6) (w 0x26e273824f0abe 0x204c19782f90a52 0x270c06083710a62 0xa44348143008e)) (q (w 0x844286850f0266 0x2bc04d89c0815f 0x2444e180c106e2 0x14c4409832f0fea) (w 0x143c0998143008e 0x143410888690052 0x143c099886907c2 0xf84434409b8422)))) (q (q (q (w 0x2be108850f0266 0x14a415282c90125 0x143c09980af0696 0x50c10888690122) (w 0x174c23a40938136 0x323c20186f913da 0xce41e480ad0e2e 0x143c099855f09ae)) (q (w 0x1ea43fa80910706 0x143405088130136 0x21a404984f109ce 0x21a41f080290422) (w 0x24e108850f0266 0xcca033c06708c9 0x2fb2009c0130086 0x1445484043850a))) (q (q (w 0x26e15781a880a3 0x1b603683990199 0x1592008c0650021 0xc3be8029175a) (w 0x14ec31387ec8143 0x18c0588470815f 0x1b7c001877d0052 0x2fe38e87650d6e)) (q (w 0x2fa061c0290945 0xc2402040bf8216 0x2bbc0d98959102e 0x4940908c73032e) (w 0x7640ea83bf1146 0x18c05885990b3a 0x2e5463486ff0142 0x1b7c11a86b70e3a))))) (q (q (q (q (w 0xa43ff87b30e86 0x1fb43cb80030efa 0x2fc3b280171046 0x28630f871c8083) (w 0x1adc38e81bb18cd 0x1d94020881d102e 0x1063f680bf0f2e 0x10406188551729)) (q (w 0x14cc02640418eca 0x18c07d88550186 0xc3be87650162 0x2932020c71d0082) (w 0x2fe27184710c9e 0x10636f80410d6d 0x2c41c082510431 0x1b7a061c4a30bb2))) (q (q (w 0x1c7437f80c78c3e 0x14ec3f680030efa 0x14d402684cd117a 0x37c16140c98052) (w 0x36e12787b30982 0xc3be85450dbd 0x13401484a310aa 0x1e5c06fc6ff0e3a)) (q (w 0x2fdc0218b7f01c3 0x38e14180411002 0x10206fc53f01bd 0x44428c40e98396) (w 0xefc08f895e81e3 0x1b7c118871d0162 0xa45fb827b11a2 0xc3be80410396)))) (q (q (q (w 0x3cc48d8b7e81e7 0x13140e5814101e2 0x37c412824f0006 0x175c3ef40f38082) (w 0xd2441182b31386 0x33e418d87cd0ad6 0x132438e83cf0652 0x15743f680830966)) (q (w 0x1df435b80290a66 0x207440b827b0006 0x70c5fb86df01e6 0x209437f8041038e) (w 0x30c2b0408381be 0x208c2b582350e3a 0xc3be802909f6 0x209436f80f3103a))) (q (q (w 0x71c0e18bf701be 0x15ac18d40c38082 0x10ac3ae871d1046 0xc3be8029050e) (w 0x71c0e18bf70dbe 0x14cc04187ed0082 0x207406f88250186 0x6438e408381e6)) (q (w 0x1b7c001877d0052 0x15cc18484188033 0x6b44ac8aef00be 0x47c0948123102e) (w 0x76414482310436 0x96c132826b04ce 0x1674447857b04b2 0x2c42a285990b36)))))))) (q (q (q (q (w 0x1adc37f871d0dbe 0x1d0c00c801b0efa 0x10401487ff0f66 0x20c07980df104a) (w 0x47c00e4019901e 0x17c01c8061035a 0x15ec02087b308e2 0xd3a00dc029094e)) (q (w 0x7626981ad1736 0x12fc23686971815 0xc541cd84a10cb6 0x1f7c014843d102e) (w 0x2094074881d0362 0x132400440c3809a 0x14941f0834f0016 0x10f416986970382))) (q (q (w 0x15ac18d871c8013 0x1adc67c871c8017 0x2406fc7cd0dfe 0x30c40b85330fda) (w 0x1f7c02080e9103a 0x10f434b80de8013 0x20743ef85330fda 0xf845ab40c3902e)) (q (w 0x1fb406f881681d3 0x31d206fc533103a 0x37c169847b00a2 0x1ed406180f101d2) (w 0x10f459787df0a6a 0x3ca004c0090082 0x1fb429a87970412 0x382004c0090a66)))) (q (q (q (w 0x382004c0090192 0xa2402180e304f6 0x1bfa028c0411002 0x14411883bf07da) (w 0x104014811f0262 0x1df4004871d016e 0x16c409540c38006 0x77401080330b92)) (q (w 0x2341dd80cf0d6e 0x1b7c0f880ff07aa 0x5745fb824f1046 0x113c0c9880102f2) (w 0x18842c78049034e 0x2dc01482190c7e 0x166c2bd877d0e3a 0x30c0d6805f0536))) (q (w 0x10402880090006 0x2c5444e80d08043 0x2cbc1da846b08ce 0x1e5c07080d701e6) (w 0x2004028802102de 0x10f400483b10f6a 0x30c0d381ad0e3a 0x10c6ff0082))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,264949999373044715355489165326),(1,183),(2,981884780364947479),(3,1288149352677892110),(4,16242237526),(5,599199553374107953768796971033),(6,16624464202816157001129998),(7,8855256860545847312415),(8,100949253950924861789691921),(9,584374197506495572480309428367),(10,8929206035155674251350),(11,16712081537),(12,1089997557620621338),(13,4908778917665298994147706949255185),(14,72845455409661261185933454),(15,72846193301954303540723881),(16,1089998115229204536),(17,8539149479943677134524627072172039),(19,8486322025807343861928),(20,1982583),(21,571997215260460429914624344232),(23,1135033562149388407),(27,138554572283932),(29,119859249930267),(30,131950053294161),(31,1035930181091385402),(32,1982638),(33,1026924631440089256),(34,8707854109071897878667),(35,1094496220117393614),(37,69823436044572960352682178),(38,16913416321),(39,12766097227253968789533),(40,133053256433832),(41,1753174),(42,138546787246095),(43,12618523270815800811542),(44,3394610782210705539094),(46,596756015640326154993389813899),(51,616567590331074660502831939762),(52,810742502201614351),(54,25577393810343913037974723889035387714191533195281),(56,5050916747929848818396837545836738),(57,8929305122044192079894),(58,14362787991),(59,1753111),(60,1135043458022514746),(62,138555176263708),(65,1089968420562485274),(66,1425454),(67,138555109154832),(68,981886975428763675),(69,133605495595214),(71,4612167953620597448720),(72,132499137585207),(73,126451823632439),(75,111230473680584797617791024),(76,12765561280206010277919),(77,5030634339232965133009376467329192),(80,10552627531303157473305),(81,132499809214492),(82,104580053358461655569883162),(83,1117005965943611470),(84,623994625993160641048942903472),(87,73146911745494258012102678),(89,75264524642111064458494120),(90,14362787863),(92,8966158072847431033040),(93,601711705396749299288270102722),(95,4219253743425791741331951996624918),(96,8486475169637500330190),(97,133056410550439),(99,10552627531303157489693),(106,9150436343705391923329),(109,73146911403183852692398086),(112,16913416378),(114,14631256219),(115,1026937277300465858),(117,307042983687451524422865059874),(118,136905372541104),(119,8929043835191955079194),(120,1049440979571302569),(122,37781108803954885181751310),(125,157232243326990),(126,18136064199188363872485390),(130,199018785882147),(131,873790146729820294),(134,124804368777350),(135,14905419600110310195234),(149,10847144907794660253702),(153,14362787926),(155,1121529914053157037),(157,16241319991),(163,9298276004824792498305),(166,69521647338553068435914952),(181,163425616307353245215308726278),(186,138555110064257),(187,139104932921557),(188,102266125508746),(202,9150670557827942711496),(210,113813212414094),(212,8597218666330316988586),(220,8486466158589753508040),(239,1288168044376326158),(240,544997684231733304),(243,103372086837123639759527958),(244,4722897957657413672974),(246,12322785372643577421855),(252,9187573055373639868629),(254,1288149352677892118),(257,102266997989527),(267,8523391177432659263695),(273,2951834874649078054929),(279,136351656632426),(284,5132048825044604250856244641972238),(289,1135039059909247105),(303,1135039061318180942),(305,100953275899579284265820174),(308,1094498969097773234),(310,133053457375345),(316,16174686254),(333,1288162546549448718),(337,9298239976027773534337),(342,8043712773423704948871),(354,12027736546106405347334),(360,1288061931101593614),(363,1040445326933483655),(364,104581381672691135635120159),(365,1771099123350428106766),(366,16711639169),(372,235303877918833),(392,1771099123350428106769),(407,1035947773277429850),(412,126456051982442),(413,12322906976431257542726),(414,1504246261309063182),(415,1504246261309030414),(416,1288072926217814033),(421,9187577558973267247304),(429,122407908650548009959440401),(448,576525625570050070),(449,1080990366620901488),(452,1288165845084602459),(454,981902380739747986),(455,8892371100401084883138),(461,4612217505313005895728),(462,104581381537576550012780570),(463,9150666051479267909830),(476,12618104419557713788950),(477,12618104419557713690646),(479,35665377961686688430506006),(486,136354878759031),(491,84626836699533480374206481),(502,133042987573275),(505,1558296054712582170),(507,136355549028458),(519,8892267494516890919078),(524,16980525146),(528,4722897924669850173454),(532,11142342353119804121105),(542,1982691),(543,119852069642270),(549,9187505489833484738763),(568,576525625570017294),(570,1288061931101593622),(571,31606166133276965496078020243272295203887317729286),(574,138554640228521),(579,4722897938415691907094),(581,1080992019110232232),(582,1117020816129196200),(583,27717009526),(585,63145347830456800377835441619514777626),(593,28992077942),(594,4612217505313006092368),(599,27918336118),(600,138554573168812),(602,138554371711148),(610,16980582641),(612,15906513073),(614,28723642486),(615,145657470238023673188372106724925753237521),(625,28455207030),(629,8458074324795364698291946002014234),(630,3357676757270472679438),(634,38690238400125353480118301),(641,12765561280206010277917),(649,544999334170386520),(650,1288059732078313497),(659,27506272499037494252396573),(674,10551803352778528759833),(677,4722830383871055749134),(689,4722897951058464784401),(690,35665377961693285500264462),(695,14351864145614343323654),(701,3449143),(704,3547451),(706,14315123789751604543522),(709,3481873),(711,3449113),(720,4722897951058464817169),(727,65285942272292748158779406),(731,1734183115005848895502),(746,14020088508102268911676),(747,38991104701380416334151705),(757,2028448957264014187361744988487686),(760,9187559540726467076264),(761,14942313105852063088706),(764,3318087),(772,3481935),(780,4169319985712931749905),(783,10551947467966604615705),(784,3449175),(786,136905507012789),(789,3383643),(792,3514715),(795,138555109154846),(802,60148819182163416550948889),(807,3481963),(812,1884387),(825,3209985700644520189978),(830,3416445),(841,100949254004974105169363023),(843,1044962122311327951),(851,104576695564619044209549341),(865,80273610948632),(898,76171477306276165937889480),(906,73450656225275166661820566),(913,981899081869263046),(914,1035926881885814886),(926,1080992019110232231),(931,1135039612819472588),(942,1139547609419415733),(948,16711983319),(952,126458199982199),(1044,1094495120471548102),(1048,113813011112078),(1062,972895730972352647),(1066,3547423),(1073,1288079525166702606),(1075,136353804632183),(1076,136354878374007),(1077,11142315338119512449038),(1091,3514703),(1095,3416379),(1098,1134987379708313724),(1101,1040449725382910154),(1102,1139536064882999490),(1105,3481903),(1112,1117005969500332110),(1113,117659958960158),(1115,3547439),(1118,3514655),(1124,136347428249630),(1128,132503769120943),(1130,3416411),(1139,2951834874649078087697),(1141,1085494517078286505),(1142,138554572283928),(1144,35666558697440186103701518),(1163,132505715417264),(1165,136351858475181),(1167,138554371571884),(1169,136123913954134861145157962233594213646345),(1173,11437373169657520209951),(1176,1135039609732268201),(1177,1116994973847191595),(1182,96216797241383),(1187,3416427),(1190,132505916866767),(1193,118211393167510),(1196,2028404386284037923462673126735878),(1204,1026940026482163906),(1206,132506990534832),(1207,1121521666105114818),(1210,1026942225773822146),(1212,132505044336838),(1214,1085492868750647490),(1218,1094495120471548054),(1224,1292566082363932698),(1225,26296350451642499535708185),(1226,136903627784342),(1230,13356005721448725102666),(1232,1288079525166702614),(1233,2028466291749516060052333485178886),(1234,104576031414278396255133725),(1237,1040449725517127830),(1248,75264635363109006095343816),(1249,136903963369680),(1252,60149757574454637334357633767800373282),(1253,15906570445),(1266,12617969311018801094687),(1270,114852675792886373922201692),(1271,1040450275608510671),(1273,1288072926217846801),(1275,8929206035155875692742),(1288,8523422700980246069390),(1295,9298280542513911234761),(1298,1135044011537080521),(1304,136903627743435),(1329,27808651491856696255627278),(1336,8966090515553747280019),(1347,114852675792881974466011165),(1352,932356186829086859),(1355,12214829110),(1358,1040428282691272873),(1362,1288079523287638030),(1378,1040455773166624934),(1381,1080966169043017775),(1387,136905573990589),(1415,98967590600734),(1416,1135039612819210412),(1417,8892172917825204510886),(1419,102266997956777),(1428,8744783630964809621698),(1429,131949784834078),(1434,1135044011469701289),(1436,76171477306276163790143656),(1437,6862981525173181964454),(1440,138554640228553),(1442,8892357585203820658882),(1444,9335174027362191507637),(1454,1121523315976298665),(1461,118761685573767),(1484,1116996073896149165),(1485,128106460790951),(1491,737310),(1519,1117025763930808425),(1531,133052987965608),(1543,136901815558313),(1551,133056410730662),(1584,117651435413527),(1585,117659958239255),(1586,837769589873303595),(1600,132506722099376),(1603,136905506881717),(1607,8412706208291061620930),(1625,932341891634348167),(1640,136351656632348),(1651,1135039612819316912),(1654,72846304009446391815987376),(1655,1026919682966642856),(1658,37782879876059934434238478),(1660,34156102417216046910119953),(1663,1117012566570098778),(1666,11585690321747620855855),(1668,1080966172666880043),(1670,1135043457754038391),(1674,1116994974384054330),(1676,1117024661198004336),(1677,126456051982360),(1681,9150566947541339070491),(1708,1135009369000632363),(1715,1040450275608486038),(1720,8412692695292820635790),(1721,69823878775441777262977166),(1737,14020088508101262016536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15ac15988eb1039 0x1b7c1ea84710776 0x10f40148b5d1046 0x18843be871d016e) (w 0x6b402f829b0b36 0x2400180410186 0x14411880208067 0xb7405740218066)) (q (w 0x2d411a86ff1046 0xec4014871d0dbe 0xce001877d0012 0xdd42f982b90add) (w 0xc642c2810f06e6 0x5a42eb87ed13ca 0xf3c4b7862102c6 0x166c04183810a66))) (q (q (w 0x208c23a80d70eba 0x38411a82330dfe 0x1ecc3a180b70dbe 0xa43da88010ffe) (w 0x205c001877d0012 0x71c0e18bf703e2 0x1e5c11880410042 0x1912019c71d0066)) (q (w 0x1d7406b846b079e 0x15ac29a88230f2e 0x17c0d08471009a 0x70c5fb843d0052) (w 0x1040e5881d038e 0xc3be8009016e 0x1b7c37f8021050e 0x20c49e83be8093)))) (q (q (q (w 0x84020802901ae 0x1df400480b70066 0x12602486ff0006 0x121c238806101b5) (w 0x1243cb826d0702 0x72c40e86b70052 0x71c0e18bf703e2 0x2dc01980410042)) (q (w 0x1c74001877d0012 0x208c00587ec8013 0x1b7c5a487970a66 0xe6c412889d0a6a) (w 0x70c40e848b17ee 0x6c426481cb038e 0x10401487b51002 0x2e1a988170012))) (q (q (w 0xa41c080d70035 0x13403282388037 0x5da010c6ff0e3a 0x15ac0d388230e7a) (w 0xda400c881d02be 0x35c01087cd01ce 0x6c02685350f2e 0x1c7436f86b70162)) (q (w 0x1043da88010dfe 0x2c1a988170012 0x123429a80f08017 0x2c400d804d002e) (w 0x1bfc38e86df0d6e 0x1040e584d30012 0x31c38e40338016 0x20943f682e9117a))))) (q (q (q (q (w 0x10c444e89750dfe 0x2c01487b51002 0xd32024c033103a 0x17c04b87ed0896) (w 0x196c0d887cd01b2 0x6c2b1838108e2 0xa4400804d091e 0xcc40e800b0012)) (q (w 0xa41f6838080a3 0xadc16084768107 0x3bc00c82fd11aa 0x7f404481b90b32) (w 0xc6429987970fda 0x25bc3ef826d00e6 0x20c2b5882307c2 0x1adc37f80b100a2))) (q (q (w 0x1ffc3a1871d0dbe 0x2440787b51002 0xcc40e88170422 0x2e0058049079e) (w 0x3b400f809b1671 0xa944be81cb0e8e 0x2c400d4019854e 0x6c435b86ff0e3a)) (q (w 0x1f340b580be8037 0x158c01c80d300c2 0x2c428a827308e2 0x1c7437f824f0baa) (w 0x10c407084030d6e 0x123c33d81930f66 0x128401484a310aa 0x241088019103a)))) (q (q (q (w 0x1b7c41288170082 0x7e40087b50016 0x123c32d801b012d 0x84400c881d0052) (w 0x2c36f80410012 0x7a00dc8010f6a 0x2c152801b12de 0x2f7a00dc8010f6a)) (q (w 0x6c1a984a5144a 0x20044128019103a 0x84400480410f6a 0x66014800b102e) (w 0x203c3f686930029 0xa9c40b85330012 0x6401484cd110e 0x1f3417782f706a6))) (q (q (w 0x1fb200ac00b06ca 0x1b7c20986ff0142 0x1c7404186fe8037 0x84421883df016a) (w 0x6400d800b002a 0x5601484a310aa 0x17c3ef80231345 0xd2441882b30592)) (q (w 0x1f3417e83090602 0x16446a89a507e6 0x187c06c85990b36 0x1d0c38e86b70162) (w 0xb84004880f0ffe 0x1f7c39181e68033 0x18841e783df05e2 0x187c201859b0862)))))) (q (q (q (q (q (w 0x205c00483eb0032 0x1b7c38e80b10dfe 0x260268419054a 0x205c38e80b10041) (w 0x1adc1b287cd06a6 0x5400580090dbe 0x24001877c8013 0x2e29b82d88013)) (q (w 0x5f4087835b0d31 0x126c0fd84e9029e 0x144c0f084a5097e 0x1b2c360846f0942) (w 0x123c32d83cf0daa 0x1b6c2b384e30c9e 0xbf41f086e10a0a 0x540ca86dc802b))) (q (q (w 0x25a41ef83e10652 0x1b5c36686cf01ce 0x14c437186d907b6 0x1b2443186be802b) (w 0x17c29b85390da6 0x1b3436780e7069a 0x128c42a83db0dae 0x141429886e30ace)) (q (w 0x5436c83e10dc2 0x21ac13c40158012 0x6c436d85390d92 0x246b9805f19da) (w 0x226c18784a3116e 0x1b3c1ed80e7002a 0x6636b86cd12d2 0x267400dc5310dc5)))) (q (q (q (w 0x6436e839f0866 0x1b6c1f084e30c9e 0x5444d82fd05a6 0x1b3436783db01ce) (w 0x6a00ac0090dae 0x142400a86e10ace 0x1b8400480030d8e 0xc363401587c2)) (q (w 0x6e29c80088033 0x2200fc5370011 0x19467a40218a62 0x1b4c34c86bd0d7e) (w 0x1b8c36d8015003e 0x2e400440158042 0x339c5cc8b108047 0x302014c0030396))) (q (q (w 0x25342188b4506fa 0x6544e587048067 0xcc29b804706d2 0x1b5c36680150012) (w 0x29c402e86c28073 0x213401c82a70083 0xcc29b804706d2 0x5436686d70012)) (q (w 0x1b5c01980088073 0x287a019c0150d9a 0x1b5c019814d0116 0x287a019c039002a) (w 0x1b3436b82a70082 0x1b142a580188083 0x1ba00cc05f00d6 0x6c41a680190396))))) (q (q (q (q (w 0x1b6415880a91462 0x21340208071002e 0xcc3668369002a 0x9a200cc0390dae) (w 0x14e410140418cb2 0xeac4ca852d0082 0xcc4a680190742 0x660048039002a)) (q (w 0xda4019c2d30095 0x10641480ba8073 0xe84020838f13ed 0x8a020c431078e) (w 0x10c402082cf12ea 0x1b3400a80190dae 0x21541a086be8047 0x14dc369833b0c1a))) (q (q (w 0xacc05686cf0db6 0x241be83c9078e 0x8c1a9897d0d32 0x1b3436b80190072) (w 0x660048531002a 0x22011c04f0da5 0x98c1a04039808e 0x364369404180ca)) (q (w 0x346c06085a1070e 0x20a401140478d9e 0x166415988d5078e 0x1afc06b89f311ce) (w 0x14c435e86e30d32 0x1b3c00d86c9002a 0x1082011c00906a6 0x104c09d86e30ad2)))) (q (q (q (w 0xdc404c86d30116 0x23541e583c7015a 0xb4447385990566 0x1afc1ac806501ae) (w 0x10c420186bd0d32 0x1b7400a86cf0046 0x1b2400186c70032 0x19ec6c940238036)) (q (w 0x9bc0198d1b091e 0x2429886e30ad2 0x1b3421884030d7a 0xc00c86dd002a) (w 0xce011801b0d92 0xcc07381f90011 0x1b5c36680190046 0x12e1be80088093))) (q (q (w 0x39c024804d93de 0x1b3436b80230066 0x1340734023802a 0xce00a86cd0dae) (w 0x221c34c80410d7d 0x1b3c25184cd10aa 0x1b742b580150066 0x8c37085090032)) (q (w 0xce1a980030d8e 0x11d402380ad0e29 0x1b5c35e86990d7e 0x215436480150d9a) (w 0x1424019801b0946 0x1b842b580030d8e 0x2400c86dd0046 0x1b4c1b885028067))))))) (q (q (q (q (q (q (w 0x18c405689850792 0x15ac00484cd0702 0x1b8428480190dba 0x100c00186c70046) (w 0x1af435f80d70862 0x6c36480150066 0x1a8c032876e802b 0x8e124820e8033)) (q (w 0x93c019c0211ab1 0x5c6844041810a 0x21412780410ad2 0x11e00b88148083) (w 0x11c49985670065 0x5c40c40478326 0x11c29a881b0ace 0x64c0204047902a))) (q (q (w 0x15a440d85350f26 0x10602384b707ee 0x11e3de85670f71 0x12608d8115028d) (w 0x1ad2026c0a70fa1 0x17aa027c6bb0ad2 0x1fc176803100b6 0x15a43bd40518102)) (q (w 0x1ec202dc0030f02 0x201a02ec7bd0ad2 0x1c6a030c7fb0ad2 0xca035c7210ad2) (w 0xce00d8d090ad2 0x59c00b802100f1 0xce00d80330082 0x10637185670dc1)))) (q (q (q (w 0x1be3c085670efd 0x18dc04383110162 0x1c600180170082 0x4cc039c0b10029) (w 0x16f42bd892b0432 0xc2af8063032e 0x6ec2b286dc80ff 0x1ba03fc07f00c6)) (q (w 0x21c02080630aca 0x206001855f0c6e 0x16c035807f009d 0x1fe2af8081002e) (w 0x6ec56580f51041 0x5405a408185b6 0x1f402780810162 0x1ac02d81750006))) (q (q (w 0x1be001806e8103 0x1c0a041c6250011 0x18c00640898146 0x1bc0438637024e) (w 0xcc006c0170082 0x204c2b388108117 0x9dc06a847d011b 0x2c407e4097802e)) (q (w 0x26631b806301ae 0xcc2b380410e02 0x1e4043806f04ca 0x26e0458097002e) (w 0x1bc02080990e05 0x35c4c882d08133 0x26403c40a180c6 0x25c00b80870136))))) (q (q (q (q (w 0x22e13280330116 0xcc59a800d0119 0x272440d409788fa 0xcc6828567100e) (w 0x7b402640998206 0x33c01582b300f6 0x10f41e783e908d6 0xaac04c85391396)) (q (w 0x64c001849f123e 0x2340db81b30092 0x223c01985b7023e 0x166c2c78599128e) (w 0x2c407d859d0c12 0xae31b806300de 0x3aa03dc539183d 0x1ec68280990ace))) (q (q (w 0xd4c111833d0566 0xac4b684d1009a 0x167444789470c12 0x16dc07d811f0b32) (w 0x18c05881031682 0x6dc03f808d03e2 0x1bc12686370366 0x8c448d8087001a)) (q (w 0xa2400b804100e2 0x22c25b80330006 0x6c4038400d812e 0x360108033001a) (w 0xae001824d0511 0x77c16885690f29 0x2052038c06b006e 0x1c203dc81b0ad2)))) (q (q (q (w 0x66c2e0801b117a 0x1faa03fc00d0066 0x18c035408b8ad2 0x22f42a24063809e) (w 0x96c09985e3002a 0x5600180d70ce6 0x2b2c410826f0141 0x84c45183110852)) (q (w 0xcc03880810b3a 0x1ac01b804f00b6 0x84006806300fe 0x464151400d8036) (w 0x1e6a019c11b022a 0x1fc2031c7950ad2 0xd6401e40718116 0x1fe13a8288807b))) (q (q (w 0x3182024c1190091 0x2c5c498408180e6 0x84006808502ea 0x21401481748117) (w 0x2c4a014c021001a 0x22c014815b02aa 0x21401081750396 0xda400e4029801a)) (q (w 0xc02f8065009a 0x21401081750396 0x2ca444d4065801a 0x17e416288f10266) (w 0xc4227812b0b66 0x33c246814b006a 0x11c00183cf122e 0x163c02080290092)))))) (q (q (q (q (q (w 0x1344b68c8106d2 0x3404281750396 0x3ec2cd857b0436 0x1bc040808700ca) (w 0x10c2018c55f0042 0xda44b68031096a 0x3404281750396 0x25e2018c021009a)) (q (w 0x69c5cd891f0652 0x99406b825902be 0x234403f87010f32 0x45c0188231046a) (w 0x166444780410006 0x204043806501f6 0x72c4b68c8100de 0x134006808502ea))) (q (q (w 0x64401540318042 0x1344b68031028e 0x3404281750396 0x22018c0210052) (w 0x47c10d82350016 0x5d40e5855f034e 0x2354020800d010a 0x3ec2cd857b0b32)) (q (w 0x1bc040808700ca 0x222005c0310042 0x1940ba80fd01ae 0x840378081010e) (w 0x86c08f8b3a8063 0xac46881170462 0x6c03c803104ca 0x166c2bd855f02be)))) (q (q (q (w 0x72c014806501f6 0x21c006808502ea 0x2c010806f0102 0x13a005c0210c6e) (w 0x3404281cb007a 0x8403540298042 0x2a015c00b002e 0x92c0134031802e)) (q (w 0x2c00680850006 0x44416e827e806b 0xd414480270226 0x2c00680850006) (w 0x2e6c1e340278042 0xf8456b852f09ae 0x323a01ac00b0006 0x97c1b08349064e))) (q (q (w 0x13c4158807b099e 0x1f4030805d15ae 0x1c41328103009e 0x2401a81330a6e) (w 0x2a74019804300c6 0x86c1188289043a 0x17c07d859b0af6 0xac040811f0356)) (q (w 0x84018855f00b6 0xc5cd800b08fe 0x340428027034e 0xf3c02b8066807b) (w 0x18845cd845f007a 0x2401a813303a6 0x86c1188289043a 0x17c07d859b0af6))))) (q (q (q (q (w 0xac040811f0356 0x2c0d3855f00b6 0xc40068085004e 0x119201ec0030042) (w 0xf3c1dd82b309aa 0x4cc01e852f0a56 0x8c41448009006a 0x166c2bd86210436)) (q (w 0x6ac08f805f01f6 0x157c0408027034e 0x2c00680850006 0x84018805b0056) (w 0xa8c041800a804f 0x71c01880210386 0xd60068085004e 0x97c30480290021))) (q (q (w 0x1ec4d081a50b3a 0x14dc29c807100c6 0xf844b78c630012 0x13c019805d0056) (w 0x2140d080210062 0xc5cd8027001a 0x22008c00b006a 0xa8c0088029990e)) (q (w 0x71c01880210386 0x2c0068085004e 0x6040b489228023 0x125c24e83d70196) (w 0x8c17e809f020a 0x10bc00984e10692 0x25bc0f880610856 0x16644a3803300ba)))) (q (q (q (w 0x10cc1ba828b0b1e 0xacc258807b08d6 0x14e403188ed11e2 0x2a942cd86210772) (w 0xdc027853700e2 0x20400881af00be 0xf3c02d802b09e6 0xc64383e10266)) (q (w 0x70c151800b0abe 0x340428027038e 0xa1401080310012 0x17c46434011804e) (w 0x70c151800b0c4a 0x9c0e380310042 0x24008800d010a 0x4e014800a8023))) (q (q (w 0x61c009826104fd 0x33ba009c0210022 0xcc60782890052 0x21400580130022) (w 0x142009c021001a 0x126406683090972 0xebc219809f093a 0x22541a5838508d6)) (q (w 0xd14659839309e2 0x33e412f80e706ca 0x14dc0d6807100be 0xa1c027806100ba) (w 0x540ec810302e2 0x162c2cd858f128e 0x8c41df811f0b3a 0x20843dd80090abe)))))))) (q (q (q (q (q (q (w 0x1664447825904de 0x16c04088ed08ea 0x57c03d806b01ae 0x18c005803300fa) (w 0x44009824302de 0xd4c010800d010a 0x14dc1ce40238862 0x8c201800911aa)) (q (w 0x1664447825904de 0x57c02d808108ea 0x1f40b7806301ae 0x4403580130486) (w 0x34042800b0042 0x48c0948958804f 0x2741d680aa8053 0xa4409821700ea))) (q (q (w 0x298c02c830906e2 0x14dc02f807101ca 0x9c65981ad112a 0x1eec0118403085a) (w 0x223c08f825904de 0x16641df800903a6 0x1ec23a80d7002a 0x5ec0b7817100c6)) (q (w 0x8c41218249050e 0x1f403580810026 0xc2af805b00c2 0x2c010800d010a) (w 0x2c00b801102be 0xdc4c980628027 0x57c144826505ba 0x23b400181330022)))) (q (q (q (w 0x1b2011c0210016 0x1c429387bb0b1e 0xbf413781030b36 0x264c00a85450a6e) (w 0x10bc01b804f0666 0x6240c580630856 0x8c4121817b02de 0x20418c88ed0046)) (q (w 0x184019806b12de 0x34042805d00b6 0x440af800b0042 0xc0998013079e) (w 0x11200ac00b002e 0x10bc16e81790962 0x174019896f0856 0x3404281cb0386))) (q (q (w 0x4c008800b0042 0x4c00583e1002a 0x137c004400b8012 0x461c58008801b) (w 0x123a009c00b08e1 0x2c25140158016 0x8e00584ae802f 0xe02013c00b0999)) (q (w 0x2c27a40298016 0xc600584928057 0x22019c00b150d 0x2c4f64009826e) (w 0x2e00581e8806b 0x102c137803104b1 0x12c073403181ba 0x21a41f08770806f))))) (q (q (q (q (w 0x1060488d14807b 0x1f5a021c01b0f1d 0x1c941e6850b0ed2 0x11608c81150236) (w 0x7c3f280310ded 0x5c2c080150cf6 0x8e021802311aa 0x11428786970fad)) (q (w 0xc3ba8449088e 0x2022011c7f90046 0x2012011c0230042 0x143c28487d70ed2) (w 0x4a021c0030eea 0x45408d8b0f0102 0x10c00187750232 0x46408a811b00d2))) (q (q (w 0xd42011c0230f8a 0x314012802d07fe 0xab2021c003012a 0xc0628025005a) (w 0x254021838d0556 0x10e0108720805b 0xd3a022c093007d 0xde0118297006e)) (q (w 0x25401b80250179 0x9601683c50006 0x8c6b8402d878e 0x11e01189c0806f) (w 0x2ca024c0231421 0x946b340238046 0x12e1f0802593de 0xb4c01283db006d)))) (q (q (q (w 0xde1088044804b 0xb2020c2110081 0x2b12016c9530592 0x846864045820e) (w 0x13e02f8024809b 0x22f4028c08103f9 0x186435c4057804e 0x346467f83031a46)) (q (w 0x10411785091162 0xa2020c00300ae 0x6467a40598076 0x1de437580210f02) (w 0x10402dc7730ede 0x2f2020c01f0006 0x1761e583c70022 0x1ab4359808f00a9))) (q (q (w 0x15619f88e70d36 0xf1c0068b6b08d5 0x8402a82b300ba 0xec4e183530006) (w 0x167430483e10072 0x104287805300a2 0xc4378400d80ae 0x343e087d10f92)) (q (w 0x19f446a888f0042 0x1bb2006c0510b32 0x1e1c3c9879b0d4e 0x166446a800d0f16) (w 0xc02d80510042 0x434022400d803e 0xbf404282d71522 0xdc400884ed0002)))))) (q (q (q (q (q (w 0x26ac3b9877900be 0x1dc169801f0092 0x1db4006844f015a 0x132000c0030ed6) (w 0xc454b40118062 0x19f401cc6eb0ef2 0x26842cc888f11aa 0xc3b5801f0ee6)) (q (w 0x7c02c40018002 0x14c05b800310ce 0x13c00940418002 0x34020800100e6) (w 0x235433e80108027 0x33441c48599111e 0x4c2848cff045e 0x4600f80010006))) (q (q (w 0x22f4012805f000d 0x1040088d15004e 0x1e0068003003e 0x14c05b850f00b1) (w 0x1c025801f0002 0x2043b54001801a 0x68c0d440078006 0x72c2078c81003a)) (q (w 0x361b480010006 0x12008c0810051 0x160433d80070072 0x5401480110c62) (w 0xec0018027002e 0x7f405680a4800b 0x13ac33d85990c56 0x139c205826f006a)))) (q (q (q (w 0x8402386eb005e 0xce401e832f005a 0xdc1c18771007e 0x4001800510d2) (w 0x1dba003c01f0076 0x42007c773001e 0x3c008c001006e 0x7c01d80070006)) (q (w 0x2c01e85ae800f 0x1de43b9876f0032 0x9bc017400b8ed6 0x319443480a1098a) (w 0x143b586eb0d46 0x400680850022 0x7c01d80070006 0x14008800a800b))) (q (q (w 0x4001801f0076 0x1b940188ba68003 0x1c8401386310e16 0x19ec00b85810e32) (w 0x160008037002a 0x131400240078042 0x1c4c0188042800b 0x160433d86e5003e)) (q (w 0x9c00b80150c62 0x4464870b0e32 0x102c33d80328017 0x12c45986e5002a) (w 0x1c84001800b1656 0x1c2c00f87130042 0xc2003c001000e 0x1b9433d86310b02))))) (q (q (w 0x24400a8027002e 0x1c4c0108721000e 0x7c000870b0e32 0x1c4c21f802a800f) (w 0x1c8459586e5003e 0x1c000870b0e1e 0x20c01140078042 0x131423e84790012)) (q (w 0x1c240058007000a 0xd80030002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h55 h57 h80 h96 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4148 u57 57),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3668⟩,⟨(R Z378 u16 16),(R u96 Z1643 96),Z2682,Z3876⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z3016,(R Z3959 u78 78)⟩,⟨(R u18 Z1083 18),Z2096,Z3339,Z4049⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1370,(R u63 Z2399 63),Z3719⟩,⟨Z460,(R u98 Z1731 98),Z2755,(R Z3900 u72 72)⟩,⟨Z922,(R u34 Z1918 34),Z3111,(R Z3980 u79 79)⟩,⟨Z1161,(R u98 Z2148 98),Z3467,Z4082⟩⟩,⟨⟨Z218,Z1424,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R (R Z561 u76 76) u79 79),Z1766,(R Z2883 u55 55),(R Z3920 u76 76)⟩,⟨Z965,(R Z1984 u55 55),Z3193,Z4010⟩,⟨(R Z1203 u32 32),Z2200,Z3542,Z4104⟩⟩,⟨⟨Z305,(R u125 Z1482 125),Z2630,Z3829⟩,⟨Z634,Z1799,(R u125 Z2956 125),(R Z3938 u76 76)⟩,⟨Z1025,(R u112 Z2039 112),(R u63 Z3235 63),(R Z4029 u117 117)⟩,⟨Z1264,(R u112 Z2255 112),Z3594,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1328 82),Z2338,Z3684⟩,⟨(R u1 Z421 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2693,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,(R u63 Z3025 63),(R Z3964 u79 79)⟩,⟨(R u82 Z1108 82),Z2103,Z3366,Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),(R u112 Z2472 112),Z3729⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u98 Z1737 98),Z2779,(R Z3906 u72 72)⟩,⟨Z937,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z3985⟩,⟨(R Z1178 u119 119),(R u98 Z2158 98),Z3493,Z4092⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1433 96),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R Z586 u16 16),Z1777,Z2901,(R Z3924 u76 76)⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R Z3200 u61 61),Z4015⟩,⟨Z1215,(R (R Z2219 u111 111) u123 123),Z3559,(R Z4109 u117 117)⟩⟩,⟨⟨Z320,Z1507,(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨(R Z692 u16 16),(R u34 Z1811 34),Z2977,(R Z3943 u78 78)⟩,⟨Z1043,(R u112 Z2045 112),(R u63 Z3266 63),Z4033⟩,⟨Z1274,(R Z2273 u76 76),Z3620,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1341,(R u112 Z2357 112),Z3690⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z2706,Z3885⟩,⟨(R u82 Z906 82),Z1882,Z3071,(R Z3970 u79 79)⟩,⟨(R u82 Z1120 82),Z2115,Z3439,Z4059⟩⟩,⟨⟨Z146,Z1394,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3739⟩,⟨Z518,(R u98 (R Z1745 u66 66) 98),(R Z2801 u117 117),(R Z3912 u72 72)⟩,⟨Z950,(R u98 Z1949 98),(R u127 (R u125 Z3151 125) 127),Z3994⟩,⟨Z1182,Z2170,Z3503,Z4096⟩⟩,⟨⟨(R u65 Z239 65),Z1453,Z2602,Z3809⟩,⟨Z618,Z1781,(R (R Z2909 u119 119) u128 128),(R Z3929 u76 76)⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R u125 Z3209 125),Z4020⟩,⟨(R Z1231 u72 72),Z2227,Z3574,Z4113⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1519,Z2655,Z3860⟩,⟨Z735,(R u98 Z1827 98),Z2994,(R Z3949 u78 78)⟩,⟨Z1052,Z2064,Z3318,Z4039⟩,⟨Z1288,(R Z2299 u61 61),Z3637,Z4132⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4160 u117 117),Z88,Z88⟩,(R Z1364 u31 31),(R Z2380 u78 78),Z3701⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z912 82),Z1905,Z3092,(R (R Z3976 u79 79) u117 117)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2126 34),Z3462,Z4063⟩⟩,⟨⟨(R u1 Z205 1),Z1414,(R Z2537 u117 117),Z3763⟩,⟨Z554,Z1755,Z2874,(R Z3916 u72 72)⟩,⟨Z961,Z1965,(R u127 (R u125 Z3163 125) 127),Z4005⟩,⟨Z1189,Z2193,Z3536,Z4100⟩⟩,⟨⟨Z261,(R (R Z1471 u31 31) u61 61),(R Z2619 u55 55),Z3823⟩,⟨Z622,Z1792,(R u125 Z2945 125),(R Z3934 u76 76)⟩,⟨(R u82 Z1009 82),Z2021,Z3220,Z4024⟩,⟨Z1247,(R Z2244 u48 48),Z3579,Z4118⟩⟩,⟨⟨Z366,(R u96 Z1530 96),Z2678,Z3868⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1837 98),Z3003,(R Z3955 u78 78)⟩,⟨(R Z1074 u117 117),(R Z2089 u57 57),Z3328,(R Z4045 u117 117)⟩,⟨(R u18 Z1297 18),(R u125 Z2308 125),Z3649,(R Z4144 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1322 82),Z2329,Z3680⟩,⟨Z406,(R u96 (R u80 Z1644 80) 96),Z2690,Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z3017,(R Z3960 u78 78)⟩,⟨(R u18 Z1087 18),Z2097,Z3341,Z4051⟩⟩,⟨⟨⟨Z113,(R Z4165 u57 57),Z113,Z113⟩,Z1375,(R u63 Z2401 63),Z3721⟩,⟨Z471,(R u98 Z1732 98),Z2767,(R Z3901 u72 72)⟩,⟨Z926,(R u34 Z1924 34),Z3112,Z3981⟩,⟨Z1167,(R u98 Z2151 98),Z3488,Z4084⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1425 96),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R (R Z563 u76 76) u79 79),Z1768,(R Z2884 u55 55),(R Z3921 u76 76)⟩,⟨Z966,Z1985,Z3196,(R Z4011 u57 57)⟩,⟨(R u96 Z1210 96),Z2205,Z3543,Z4106⟩⟩,⟨⟨Z308,(R Z1494 u95 95),Z2636,Z3830⟩,⟨(R (R Z665 u78 78) u79 79),(R u34 Z1800 34),(R u125 Z2957 125),(R Z3939 u76 76)⟩,⟨Z1032,Z2040,(R u63 Z3242 63),Z4030⟩,⟨Z1265,Z2257,Z3595,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4153 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1329 82),Z2339,Z3686⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2696,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,(R u63 Z3035 63),(R Z3965 u79 79)⟩,⟨(R u82 Z1109 82),Z2106,Z3395,Z4055⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),(R u112 (R u80 Z2474 80) 112),Z3733⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u98 Z1739 98),Z2793,(R Z3907 u72 72)⟩,⟨Z940,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z3986⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3495,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1438 96),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R Z587 u16 16),Z1778,Z2904,(R Z3926 u76 76)⟩,⟨(R u18 Z973 18),(R Z2006 u111 111),(R Z3201 u61 61),Z4016⟩,⟨(R u96 Z1217 96),(R (R Z2221 u111 111) u123 123),Z3560,Z4110⟩⟩,⟨⟨Z342,Z1508,(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R Z693 u16 16),(R u34 Z1812 34),Z2978,(R Z3944 u78 78)⟩,⟨Z1044,(R u112 Z2051 112),(R u63 Z3269 63),Z4034⟩,⟨Z1277,Z2276,Z3632,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1355,(R u112 Z2358 112),Z3691⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1689 65) 98),Z2710,Z3886⟩,⟨(R u82 Z907 82),Z1893,Z3073,(R Z3971 u79 79)⟩,⟨Z1129,Z2117,Z3452,(R Z4060 u117 117)⟩⟩,⟨⟨Z158,Z1402,Z2488,Z3741⟩,⟨Z519,Z1746,(R Z2802 u117 117),(R (R Z3913 u72 72) u117 117)⟩,⟨Z951,Z1955,(R u127 (R u125 Z3153 125) 127),Z3995⟩,⟨Z1185,Z2172,Z3505,(R Z4097 u57 57)⟩⟩,⟨⟨Z244,(R Z1468 u31 31),Z2614,Z3814⟩,⟨Z619,Z1789,(R (R Z2910 u119 119) u128 128),(R Z3930 u76 76)⟩,⟨(R u82 Z998 82),Z2011,(R u125 Z3210 125),Z4021⟩,⟨Z1235,Z2232,Z3575,Z4114⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1520,Z2656,Z3861⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1828 98),Z2995,(R Z3950 u78 78)⟩,⟨Z1063,Z2065,Z3321,Z4040⟩,⟨(R u18 Z1290 18),(R Z2300 u61 61),Z3639,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4161 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1366 u31 31),(R u63 Z2394 63),Z3703⟩,⟨(R u65 Z452 65),(R u34 Z1720 34),(R (R Z2724 u55 55) u61 61),(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z3093,(R Z3977 u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3463,Z4064⟩⟩,⟨⟨(R u1 Z207 1),(R Z1415 u32 32),Z2538,Z3765⟩,⟨Z558,Z1763,Z2877,(R Z3917 u72 72)⟩,⟨Z962,(R Z1979 u55 55),(R u127 (R u125 Z3166 125) 127),Z4006⟩,⟨Z1192,Z2195,Z3538,Z4101⟩⟩,⟨⟨Z262,(R (R Z1473 u31 31) u61 61),(R Z2620 u55 55),Z3826⟩,⟨Z625,Z1794,Z2946,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z1011 82),Z2027,Z3222,Z4026⟩,⟨(R Z1259 u57 57),(R u112 Z2250 112),Z3582,(R Z4119 u117 117)⟩⟩,⟨⟨Z372,(R u96 Z1539 96),Z2679,Z3873⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1839 98),Z3004,(R (R Z3956 u78 78) u117 117)⟩,⟨Z1076,Z2091,Z3333,Z4046⟩,⟨(R u18 Z1303 18),(R u125 Z2310 125),Z3651,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1323 82),Z2335,Z3682⟩,⟨(R u1 Z414 1),(R u96 (R u80 Z1646 80) 96),Z2691,Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,(R u63 Z3023 63),(R Z3962 u79 79)⟩,⟨(R u82 Z1103 82),Z2100,Z3343,Z4052⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4166 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1381,(R u63 Z2402 63),Z3722⟩,⟨Z472,(R u98 Z1735 98),Z2768,(R Z3902 u72 72)⟩,⟨Z934,(R u98 Z1932 98),Z3113,Z3982⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),Z3489,Z4090⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1427 96),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R Z564 u79 79),Z1769,Z2897,(R Z3922 u76 76)⟩,⟨Z967,Z1991,(R Z3198 u61 61),(R Z4012 u57 57)⟩,⟨Z1212,Z2211,Z3547,Z4107⟩⟩,⟨⟨Z309,Z1500,(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R (R Z667 u78 78) u79 79),(R u34 Z1803 34),(R Z2962 u123 123),(R (R Z3940 u78 78) u79 79)⟩,⟨Z1037,(R u112 Z2042 112),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R Z4031 u57 57)⟩,⟨Z1271,(R u112 Z2261 112),Z3596,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1332 82),Z2348,Z3688⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2697,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R u63 Z3036 63),(R Z3968 u79 79)⟩,⟨(R u82 Z1113 82),Z2112,Z3432,Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),(R u112 (R u80 Z2476 80) 112),Z3735⟩,⟨Z512,(R u98 Z1740 98),Z2794,(R Z3908 u72 72)⟩,⟨Z941,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z3992⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3496,(R Z4094 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1444 u76 76),(R u98 (R u82 Z2587 82) 98),Z3805⟩,⟨(R Z588 u16 16),Z1779,(R (R Z2906 u119 119) u128 128),(R Z3927 u76 76)⟩,⟨(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),(R Z3202 u61 61),Z4017⟩,⟨(R u96 Z1223 96),(R (R Z2222 u111 111) u123 123),Z3561,(R Z4111 u57 57)⟩⟩,⟨⟨Z345,Z1509,Z2647,Z3858⟩,⟨(R Z694 u16 16),(R u34 Z1814 34),(R Z2989 u57 57),(R Z3945 u78 78)⟩,⟨Z1046,(R u112 Z2054 112),(R (R Z3290 u32 32) u48 48),Z4037⟩,⟨Z1282,Z2281,Z3633,(R Z4130 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4158 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1361,(R u112 Z2367 112),Z3694⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1692 65) 98),Z2719,Z3890⟩,⟨(R u82 Z909 82),(R Z1903 u117 117),Z3079,(R Z3974 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3458,Z4061⟩⟩,⟨⟨Z159,Z1404,(R Z2512 u57 57),Z3756⟩,⟨Z522,Z1751,(R Z2804 u117 117),(R Z3914 u72 72)⟩,⟨Z952,Z1958,(R u127 (R u125 Z3154 125) 127),Z3996⟩,⟨Z1186,Z2191,Z3521,(R Z4098 u57 57)⟩⟩,⟨⟨Z247,(R (R Z1469 u31 31) u61 61),(R Z2615 u55 55),Z3816⟩,⟨Z620,Z1790,(R u125 Z2943 125),(R Z3932 u76 76)⟩,⟨(R u82 Z1000 82),Z2015,(R u125 Z3211 125),Z4022⟩,⟨Z1236,Z2233,Z3577,Z4116⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u96 Z1527 96),Z2665,Z3864⟩,⟨(R Z746 u16 16),(R u98 Z1829 98),Z2997,(R Z3951 u78 78)⟩,⟨(R Z1071 u117 117),Z2077,Z3325,Z4043⟩,⟨(R u18 Z1293 18),(R Z2302 u61 61),Z3641,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4162 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1367 u31 31),(R u63 Z2396 63),Z3704⟩,⟨Z455,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),(R (R Z3897 u72 72) u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z3094,(R (R Z3978 u57 57) u79 79)⟩,⟨Z1156,(R u34 Z2134 34),Z3464,Z4079⟩⟩,⟨⟨(R u1 Z212 1),(R Z1416 u32 32),(R Z2539 u117 117),Z3769⟩,⟨(R (R Z559 u76 76) u79 79),Z1764,(R Z2880 u55 55),(R (R Z3918 u76 76) u78 78)⟩,⟨Z963,(R Z1982 u55 55),(R u125 (R Z3175 u117 117) 125),(R Z4008 u117 117)⟩,⟨Z1198,Z2196,Z3539,Z4102⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1478,Z2623,Z3827⟩,⟨Z628,Z1795,Z2948,(R Z3936 u76 76)⟩,⟨Z1021,Z2030,(R Z3229 u128 128),Z4027⟩,⟨(R Z1260 u57 57),Z2252,Z3589,Z4120⟩⟩,⟨⟨(R Z374 u16 16),(R u96 Z1541 96),Z2680,Z3874⟩,⟨(R Z750 u31 31),Z1852,Z3007,(R Z3957 u78 78)⟩,⟨(R u18 Z1077 18),Z2093,Z3335,(R Z4047 u57 57)⟩,⟨(R u18 Z1308 18),(R u125 Z2312 125),Z3661,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1325 82),Z2336,Z3683⟩,⟨(R u1 Z415 1),(R u96 (R u80 Z1649 80) 96),Z2692,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,(R u63 Z3024 63),(R Z3963 u79 79)⟩,⟨(R u82 Z1107 82),Z2102,Z3363,Z4053⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1388 u95 95),(R Z2404 u48 48),Z3724⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1736 98),Z2776,(R Z3905 u72 72)⟩,⟨Z935,(R u98 Z1936 98),Z3117,Z3984⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3491,Z4091⟩⟩,⟨⟨(R u65 Z231 65),Z1429,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z569,Z1770,Z2898,(R Z3923 u76 76)⟩,⟨(R u18 Z971 18),Z1997,(R Z3199 u61 61),Z4014⟩,⟨(R u96 Z1213 96),(R (R Z2217 u111 111) u123 123),Z3553,Z4108⟩⟩,⟨⟨Z310,Z1506,(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R (R Z668 u78 78) u79 79),(R u34 Z1810 34),Z2965,(R Z3942 u78 78)⟩,⟨Z1038,Z2043,(R u63 Z3265 63),Z4032⟩,⟨Z1273,(R u112 Z2266 112),Z3613,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4155 u57 57),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1337,(R u112 Z2356 112),Z3689⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),Z2699,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R u63 Z3037 63),(R Z3969 u79 79)⟩,⟨(R u82 Z1115 82),Z2114,Z3434,Z4058⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R u112 (R u80 Z2479 80) 112),Z3738⟩,⟨Z513,(R u98 Z1742 98),Z2795,(R Z3911 u72 72)⟩,⟨Z948,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),Z3993⟩,⟨(R (R Z1181 u95 95) u119 119),Z2166,Z3500,Z4095⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2594,Z3806⟩,⟨(R Z590 u16 16),Z1780,(R (R Z2907 u119 119) u128 128),(R Z3928 u76 76)⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),(R u125 Z3208 125),Z4018⟩,⟨(R u96 Z1226 96),Z2223,Z3572,Z4112⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1510,Z2652,Z3859⟩,⟨(R Z695 u16 16),(R u98 Z1826 98),Z2992,(R Z3948 u78 78)⟩,⟨Z1051,(R Z2060 u72 72),Z3317,Z4038⟩,⟨Z1286,(R Z2297 u61 61),Z3635,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4159 u57 57) u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1363 u31 31),(R u112 Z2369 112),Z3697⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3891⟩,⟨(R u82 Z910 82),(R Z1904 u117 117),Z3080,(R Z3975 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3460,(R Z4062 u57 57)⟩⟩,⟨⟨Z194,Z1410,(R Z2513 u57 57),Z3757⟩,⟨Z531,Z1754,Z2859,(R (R Z3915 u57 57) u72 72)⟩,⟨Z960,Z1959,(R u127 (R u125 Z3162 125) 127),Z3998⟩,⟨Z1188,Z2192,Z3524,Z4099⟩⟩,⟨⟨Z249,(R (R Z1470 u31 31) u61 61),(R Z2616 u55 55),Z3817⟩,⟨Z621,Z1791,(R u125 Z2944 125),(R Z3933 u76 76)⟩,⟨(R u82 Z1007 82),Z2018,(R u125 Z3212 125),Z4023⟩,⟨Z1241,Z2243,Z3578,Z4117⟩⟩,⟨⟨Z363,(R u96 Z1528 96),Z2673,Z3866⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1836 98),Z3001,(R Z3954 u78 78)⟩,⟨(R Z1072 u117 117),(R Z2088 u57 57),Z3327,Z4044⟩,⟨(R u18 Z1296 18),Z2307,Z3644,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1369,(R u63 Z2398 63),Z3706⟩,⟨Z459,(R u98 Z1730 98),Z2753,(R Z3899 u72 72)⟩,⟨Z917,(R u34 Z1916 34),Z3096,(R Z3979 u79 79)⟩,⟨Z1158,(R u98 Z2145 98),Z3465,Z4080⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1421 96),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R (R Z560 u76 76) u79 79),Z1765,(R Z2881 u55 55),(R (R Z3919 u76 76) u79 79)⟩,⟨Z964,(R Z1983 u55 55),Z3177,Z4009⟩,⟨Z1201,Z2198,Z3540,Z4103⟩⟩,⟨⟨Z300,(R u125 Z1480 125),Z2624,Z3828⟩,⟨Z633,Z1796,(R u125 Z2955 125),(R (R Z3937 u57 57) u76 76)⟩,⟨Z1023,(R Z2032 u48 48),(R u63 Z3233 63),Z4028⟩,⟨Z1262,(R u112 Z2254 112),Z3591,(R Z4121 u57 57)⟩⟩,⟨⟨(R Z377 u16 16),(R Z1551 u78 78),Z2681,Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z3015,(R (R Z3958 u57 57) u78 78)⟩,⟨(R u18 Z1082 18),Z2094,Z3337,Z4048⟩,⟨(R u82 Z1316 82),(R u125 Z2319 125),Z3665,(R Z4147 u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
