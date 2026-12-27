import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2533055 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 117661569302606) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 62126769446957) (lf 14832836821) (lf 3178773)) (node (lf 5570453523) (lf 66524816023607) (lf 123709890978005) (lf 3539287)) (node (lf 87971601760398) (lf 12953526433) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 12416524455) (lf 15906513101) (lf 66528306159669) (lf 102266258800686))) (node (node (node (lf 1269903) (lf 133055269191766) (lf 1269903) (lf 1269903)) (lf 63225610018867) (lf 118211661586583) (lf 3309861)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3260771)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 917528)) (node (lf 129205167038635) (lf 114363102445710) (lf 66528305946681) (lf 105565330604086))) (node (node (node (lf 25840603766799) (lf 133055940280416) (lf 25840603766799) (lf 25840603766799)) (lf 7852171315) (lf 53332287234073) (lf 3522871)) (node (lf 50031738707987) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 1008911880453079196) (lf 14027399367) (lf 925743) (lf 10469900316)) (node (lf 11879686315) (lf 123709085573265) (lf 1711436585662906428) (lf 113262180548666))) (node (node (node (lf 113811198828687) (lf 15435956326) (lf 113811198828687) (lf 113811198828687)) (lf 1396146674501828630) (lf 121510733439131) (lf 3260741)) (node (lf 121508719730843) (lf 9298023808194401697964) (lf 7047274535) (lf 3383707)) (node (lf 30239724199943) (lf 14698520779) (lf 64329148555315) (lf 10604118046)) (node (lf 3154436111) (lf 133055269994707) (lf 3162371) (lf 123158187999296)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 62126769446929) (lf 14832803989) (lf 3522841)) (node (lf 10182981059645553156114) (lf 66524816023605) (lf 139103053766869) (lf 3440987)) (node (lf 18144022470673) (lf 614467) (lf 1117020815994978472) (lf 11677319192)) (node (lf 11879653513) (lf 1695823) (lf 112434528969722038816768052) (lf 117659421818926))) (node (node (node (lf 1663131) (lf 14630559834) (lf 1663131) (lf 1663131)) (lf 63225878437907) (lf 118211594469526) (lf 3326247)) (node (lf 48930482233367) (lf 103916399648923) (lf 1585320401323098144) (lf 3244397)) (node (lf 53328528744465) (lf 127008023109831) (lf 68727060930637) (lf 86871887822876)) (node (lf 15772016811) (lf 53331750412361) (lf 1693419987324829752) (lf 119858981978166))) (node (node (node (lf 43432789794823) (lf 15436914790) (lf 43432789794823) (lf 43432789794823)) (lf 12416622771) (lf 136903762043093) (lf 3506491)) (node (lf 12550643867) (lf 68723839311901) (lf 133056343867619) (lf 3424633)) (node (lf 352291) (lf 14564335817) (lf 843855) (lf 95668115193886)) (node (lf 12685025453) (lf 1008921229187940496) (lf 16980549821) (lf 12483076154))) (node (node (node (lf 114910844690577) (lf 15704391786) (lf 114910844690577) (lf 114910844690577)) (lf 101717107957911) (lf 120960977551514) (lf 3211591)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 128108608643239) (lf 95667175669776)) (node (lf 127005875314855) (lf 15772377291) (lf 1666395641519685682) (lf 11677319203)) (node (lf 96218744414351) (lf 6241820755) (lf 3285391) (lf 128655746220096)))) (node (node (node (node (lf 4765048839) (lf 138552290541646) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 1540279456911474758) (lf 3359007)) (node (lf 47830836387863) (lf 106115288719541) (lf 139103053766813) (lf 3375457)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 7181459531) (lf 548888)) (node (lf 15637749897) (lf 5302214671) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 42333143965709) (lf 14630649946) (lf 42333143965709) (lf 42333143965709)) (lf 133602945179827) (lf 53332287348809) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 102816283967642) (lf 15101305049) (lf 3457393)) (node (lf 106113677910173) (lf 1646665) (lf 139104127639757) (lf 102265050841116)) (node (lf 3288703019) (lf 62128917192781) (lf 16712016089) (lf 126456051843126))) (node (node (node (lf 11745239183) (lf 1876080) (lf 11745239183) (lf 11745239183)) (lf 12685090997) (lf 1117015867454554312) (lf 3408193)) (node (lf 14698143899) (lf 139101174472891) (lf 893029) (lf 3187075)) (node (lf 434221) (lf 15638012041) (lf 7584194641) (lf 113260301500446)) (node (lf 8707709976289488486540) (lf 63228026200147) (lf 1139544861982818492) (lf 12483166266))) (node (node (node (lf 7674638256168252850316) (lf 16241279088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167352135830) (lf 53332555817037) (lf 3162443)) (node (lf 1302559) (lf 1441187618644951072) (lf 127558852821158) (lf 113259361976336)) (node (lf 126456052383911) (lf 7315529805) (lf 133605898215603) (lf 14362001443)) (node (lf 96768768655502) (lf 5973385237) (lf 3350935) (lf 138551351017536)))) (node (node (node (node (lf 1171597) (lf 15369683030) (lf 1171597) (lf 1171597)) (lf 797232803100295312) (lf 1540278906820018198) (lf 3522847)) (node (lf 47832446984211) (lf 136901614297257) (lf 139103053717661) (lf 3490145)) (node (lf 53330676293663) (lf 1876181) (lf 129758144512202) (lf 15033171992)) (node (lf 102816082665643) (lf 114912858267791) (lf 9298276040562678857908) (lf 133052584837166))) (node (node (node (lf 11611119757) (lf 15369764960) (lf 11611119757) (lf 11611119757)) (lf 133053122248883) (lf 66526426882073) (lf 3359031)) (node (lf 50031738724379) (lf 35738222026781) (lf 123709622460577) (lf 3506547)) (node (lf 123708011454623) (lf 4899528713) (lf 1135037413527748780) (lf 119857237147676)) (node (lf 4094042157) (lf 123709085573325) (lf 2072701) (lf 136351656640566))) (node (node (node (lf 113811198713999) (lf 16644874360) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 1558296054712647706) (lf 3522881)) (node (lf 33537319477261) (lf 139100906021037) (lf 1941733) (lf 3416479)) (node (lf 1876137) (lf 120410416455883) (lf 7583965233) (lf 10604027934)) (node (lf 26941189316623) (lf 133605092925651) (lf 2040033) (lf 12885450816))) (node (node (node (lf 5570207763) (lf 138554706460786) (lf 5570207763) (lf 5570207763)) (lf 35737953558581) (lf 68725718605853) (lf 3359063)) (node (lf 1288046537603203086) (lf 12953559217) (lf 1908841) (lf 126453501706256)) (node (lf 7046897705) (lf 14027432139) (lf 133605831098546) (lf 917539)) (node (lf 35737416622121) (lf 14564368595) (lf 3547567) (lf 15435874371))))) (node (node (node (node (node (lf 1006706695) (lf 119860592590926) (lf 1006706695) (lf 1006706695)) (lf 62125695672337) (lf 16443449557) (lf 3277077)) (node (lf 1220629) (lf 66524279136297) (lf 123709890977997) (lf 3342681)) (node (lf 87421510402190) (lf 12953460897) (lf 136904835915977) (lf 138548129792016)) (node (lf 11342766217) (lf 15906611405) (lf 68727329415221) (lf 105564793733166))) (node (node (node (lf 1400975) (lf 136353804124246) (lf 1400975) (lf 1400975)) (lf 63225878454323) (lf 118761685926086) (lf 3326245)) (node (lf 12215107735) (lf 1414163272303001626) (lf 1843297) (lf 3309923)) (node (lf 53328528777233) (lf 118211393167559) (lf 129207784521898) (lf 16241279000)) (node (lf 15772000427) (lf 113813011087502) (lf 1693419988130267224) (lf 12214362166))) (node (node (node (lf 43432789811215) (lf 136354475212896) (lf 43432789811215) (lf 43432789811215)) (lf 3825639445) (lf 66526963769369) (lf 3359035)) (node (lf 10671595675) (lf 68723839311925) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 1008911880453079184) (lf 14564270279) (lf 876647) (lf 133051376877596)) (node (lf 12684992683) (lf 123709085556881) (lf 1711436585126035516) (lf 117660227125306))) (node (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 120960977617098) (lf 3293509)) (node (lf 121506840682637) (lf 9298010295745849426076) (lf 6913024071) (lf 9663873040)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 64329148424243) (lf 133051511095326)) (node (lf 97318524510375) (lf 133055538430163) (lf 3187075) (lf 12885729344)))) (node (node (node (node (lf 4764852231) (lf 13825343566) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 16443416725) (lf 3391773)) (node (lf 14228553877) (lf 66524816023593) (lf 121510733455517) (lf 3490139)) (node (lf 35736342749213) (lf 680003) (lf 1925227) (lf 12214255640)) (node (lf 15637815465) (lf 5436465227) (lf 112434676543674628493180980) (lf 119858445107246))) (node (node (node (lf 1663147) (lf 15369715802) (lf 1663147) (lf 1663147)) (lf 92484965266054652776169490) (lf 1777753) (lf 3408169)) (node (lf 48932092846101) (lf 103366643826858) (lf 1585320401323032608) (lf 3309933)) (node (lf 53330676293657) (lf 117661570236615) (lf 68727060930605) (lf 10469269532)) (node (lf 15772115115) (lf 62128917192783) (lf 13872496542763149099064) (lf 123157516910646))) (node (node (node (lf 43433863667727) (lf 15704342629) (lf 43433863667727) (lf 43433863667727)) (lf 12685058227) (lf 123709622509769) (lf 3522875)) (node (lf 14698127515) (lf 106115557187765) (lf 133056612303075) (lf 3449251)) (node (lf 417827) (lf 15638077641) (lf 843823) (lf 100066161770526)) (node (lf 15906250925) (lf 1728595) (lf 16980484317) (lf 15369453626))) (node (node (node (lf 6493974569610265067656) (lf 133056611369066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107859607) (lf 120410617757850) (lf 3293511)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 128108608413863) (lf 100065222246416)) (node (lf 127005875364007) (lf 1679437) (lf 1666395090623021106) (lf 12214255651)) (node (lf 792729753094504590) (lf 7852433491) (lf 3293443) (lf 12885819456)))) (node (node (node (node (lf 22541666230281) (lf 119861129461846) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783057) (lf 12617969311018801217558) (lf 3408159)) (node (lf 47832447000599) (lf 136901614297269) (lf 139103322218709) (lf 3408225)) (node (lf 53328528793625) (lf 1679561) (lf 130307900334251) (lf 13825064984)) (node (lf 1400875) (lf 5302181903) (lf 139104664576213) (lf 126455514972206))) (node (node (node (lf 10537279629) (lf 133055537627226) (lf 10537279629) (lf 10537279629)) (lf 133603213615283) (lf 66526963769431) (lf 3277107)) (node (lf 1269787) (lf 1548349) (lf 15101305041) (lf 3359091)) (node (lf 123705863954589) (lf 5436416071) (lf 139104127639725) (lf 105563585773596)) (node (lf 4094009387) (lf 62128917192777) (lf 16712016057) (lf 128655075131446))) (node (node (node (lf 13892722831) (lf 16241279077) (lf 13892722831) (lf 13892722831)) (lf 12416622741) (lf 1794139) (lf 3440961)) (node (lf 14698373275) (lf 103916399665309) (lf 958565) (lf 3219847)) (node (lf 10773348927599370633250) (lf 1663051) (lf 7584194609) (lf 117658348077086)) (node (lf 1433647) (lf 63228026216531) (lf 2072825) (lf 133053390143546))) (node (node (node (lf 7674638256168252850312) (lf 16643981424) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352037526) (lf 68725987057755) (lf 3342667)) (node (lf 1288047087694594070) (lf 11806208974138999439392) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 1384489) (lf 7315628109) (lf 134156727894226) (lf 14630469667)) (node (lf 96218677297294) (lf 7852499029) (lf 3449251) (lf 13825065027)))) (node (node (node (node (lf 1269901) (lf 126458199326806) (lf 1269901) (lf 1269901)) (lf 864788446778294416) (lf 119311441748167) (lf 3178789)) (node (lf 30238650327047) (lf 864792845495992488) (lf 139103053652125) (lf 3514795)) (node (lf 18143888220177) (lf 125358554317000) (lf 129758144512170) (lf 1875992)) (node (lf 11745468587) (lf 114363102478534) (lf 2039929) (lf 136351119769646))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 133053390684339) (lf 66526963769429) (lf 3408183)) (node (lf 32437673615379) (lf 68723839311931) (lf 15101206689) (lf 3539315)) (node (lf 106113677893777) (lf 7047094345) (lf 925803) (lf 123155772080156)) (node (lf 3288702989) (lf 114912858316945) (lf 68727329366109) (lf 138550679928886))) (node (node (node (lf 11745353871) (lf 16912449637) (lf 11745353871) (lf 11745353871)) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3547567)) (node (lf 51131384569877) (lf 139100906021021) (lf 2007269) (lf 3441021)) (node (lf 1482925) (lf 129206509478091) (lf 62129722695729) (lf 15369224222)) (node (lf 3288719399) (lf 133605361361107) (lf 2040001) (lf 113262583201856))) (node (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 66524279136309) (lf 68725987057749) (lf 3408215)) (node (lf 88521357615255) (lf 12953559201) (lf 66528037642343) (lf 128652524994576)) (node (lf 7046766601) (lf 14832738507) (lf 2007157) (lf 16643981347)) (node (lf 35737416622097) (lf 14832804051) (lf 3383707) (lf 15704342595))))) (node (node (node (node (node (lf 2617319431) (lf 123159127523406) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 14564368533) (lf 3375385)) (node (lf 15944596496403) (lf 66524279136281) (lf 139103322218715) (lf 3359067)) (node (lf 1318945) (lf 869298094524989600) (lf 136904835915945) (lf 10469212184)) (node (lf 15637749927) (lf 15906480269) (lf 68727597867093) (lf 11677491246))) (node (node (node (lf 1663119) (lf 138552827412566) (lf 1663119) (lf 1663119)) (lf 63225878470707) (lf 118761685926038) (lf 3162407)) (node (lf 14362591383) (lf 1414163272302936090) (lf 53332555800657) (lf 3342691)) (node (lf 53330676293661) (lf 127007486189767) (lf 1941613) (lf 16643981336)) (node (lf 12550791339) (lf 1712209) (lf 1693419988130267192) (lf 113261912113206))) (node (node (node (lf 43433863553039) (lf 138553498501216) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 103971162662587912732344344) (lf 3391803)) (node (lf 102815008792731) (lf 35738221912093) (lf 133606435250403) (lf 3375481)) (node (lf 1008911880453062800) (lf 15638012103) (lf 876623) (lf 136349911810076)) (node (lf 11611234445) (lf 123709085524113) (lf 16980549869) (lf 119859250413626))) (node (node (node (lf 82209907429036952849072140) (lf 136354877866086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3342661)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 6912794663) (lf 85771570872336)) (node (lf 100617059377319) (lf 14698537163) (lf 1666395641519816786) (lf 136350046027806)) (node (lf 97318524510351) (lf 133055538446547) (lf 3195139) (lf 15369502784)))) (node (node (node (node (lf 2617434119) (lf 133054732320846) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 1761367) (lf 3490077)) (node (lf 1237015) (lf 66524816023577) (lf 139103053766861) (lf 3539291)) (node (lf 53328528793629) (lf 811075) (lf 7315742795) (lf 12482723864)) (node (lf 12416524425) (lf 5436465223) (lf 112434676557187076642734132) (lf 123156980039726))) (node (node (node (lf 909820593553129612) (lf 126458467762266) (lf 909820593553129612) (lf 909820593553129612)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3244331)) (node (lf 84628054144109948558278664) (lf 103366643826842) (lf 1585320401054597152) (lf 3285391)) (node (lf 53330676293649) (lf 126457663258823) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 1053944579064430763) (lf 53331750412305) (lf 16712114409) (lf 12214640694))) (node (node (node (lf 9961593105863934074886) (lf 15705350250) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170901) (lf 136903762043081) (lf 3350935)) (node (lf 120409073885339) (lf 106115557187757) (lf 827491) (lf 3506553)) (node (lf 811043) (lf 14027399305) (lf 647215) (lf 102265185058846)) (node (lf 15906349229) (lf 50033618231379) (lf 16980484285) (lf 126456320278586))) (node (node (node (lf 7674566190327676371080) (lf 136355146301546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617327796375) (lf 1810525) (lf 3342663)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 127008828350631) (lf 102264245534736)) (node (lf 100067236446375) (lf 6241755211) (lf 134706483716307) (lf 12482723875)) (node (lf 96768768688294) (lf 6241853525) (lf 3318163) (lf 133053792796736)))) (node (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766673) (lf 1540279456911474710) (lf 3440927)) (node (lf 30238650327059) (lf 106115288719529) (lf 123709890928797) (lf 3440993)) (node (lf 35736342749201) (lf 1745097) (lf 130307900137643) (lf 14362001432)) (node (lf 32438747504683) (lf 114912858300615) (lf 139104664576181) (lf 128654538260526))) (node (node (node (lf 11611021453) (lf 136354072559706) (lf 11611021453) (lf 11611021453)) (lf 133603213631667) (lf 53332287348761) (lf 3309875)) (node (lf 32437673631771) (lf 35738222026805) (lf 15101304993) (lf 3391859)) (node (lf 106113677910161) (lf 5973286983) (lf 130307900154029) (lf 113260167282716)) (node (lf 3020251149) (lf 62128917192721) (lf 136904835801273) (lf 12214730806))) (node (node (node (lf 96217938927759) (lf 16242221170) (lf 96217938927759) (lf 96217938927759)) (lf 16443187381) (lf 51133398278171) (lf 3473729)) (node (lf 1286173) (lf 139100906021045) (lf 1876195) (lf 3375485)) (node (lf 1417385) (lf 58829979639883) (lf 7584161873) (lf 119857371365406)) (node (lf 26941189349415) (lf 63227757748243) (lf 2072801) (lf 136351925076026))) (node (node (node (lf 1812111379) (lf 16912449648) (lf 1812111379) (lf 1812111379)) (lf 100617260679318) (lf 53332555816989) (lf 3375437)) (node (lf 1288047087694594062) (lf 12953559225) (lf 127558852591782) (lf 119856431841296)) (node (lf 3825541159) (lf 7315496973) (lf 134156727894194) (lf 15435874339)) (node (lf 1450033) (lf 6241820693) (lf 3482023) (lf 14362001475)))) (node (node (node (node (lf 1400973) (lf 128657222615126) (lf 1400973) (lf 1400973)) (lf 1466419) (lf 119311441748119) (lf 3227941)) (node (lf 47832447049751) (lf 1531963) (lf 9298167940976811344076) (lf 3539297)) (node (lf 35736342732825) (lf 1630279) (lf 1062978719843958954) (lf 15435874328)) (node (lf 129204361732267) (lf 936862535504150670) (lf 66528306077785) (lf 138550143057966))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 53332287332377) (lf 3424567)) (node (lf 50029859659795) (lf 68723570860085) (lf 1013430876934635680) (lf 3277173)) (node (lf 123705863938193) (lf 5436416009) (lf 925799) (lf 126454307012636)) (node (lf 7315267629) (lf 123709085573321) (lf 1711436585663037532) (lf 105565599039546))) (node (node (node (lf 13892837519) (lf 16913309820) (lf 13892837519) (lf 13892837519)) (lf 1499191) (lf 1558295504352788506) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 1892455) (lf 3506557)) (node (lf 125356406571176) (lf 13893214411) (lf 13577312604388730732592) (lf 126454441230366)) (node (lf 3288719375) (lf 133605361377491) (lf 1843393) (lf 117660629778496))) (node (node (lf 5570224147) (lf 35737953558569) (lf 68725987057741) (lf 3424599)) (node (lf 87971601793174) (lf 106115288670369) (lf 66528037642313) (lf 9664593936)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 68727597867123) (lf 16912449571)) (node (lf 62126769446959) (lf 16443416787) (lf 3244303) (lf 917571))))) (node (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 62126769446953) (lf 16443482325) (lf 3490073)) (node (lf 10182981059645284720658) (lf 35737953542169) (lf 123709890977949) (lf 3391835)) (node (lf 18144022470681) (lf 581699) (lf 1049465172316979368) (lf 10603446296)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 68727597867061) (lf 113261375242286))) (node (node (node (lf 1400987) (lf 123159932829786) (lf 1400987) (lf 1400987)) (lf 63225610002451) (lf 118761685827734) (lf 3309863)) (node (lf 14362787991) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3309929)) (node (lf 35736342700049) (lf 127008023060679) (lf 68727060930667) (lf 16912449560)) (node (lf 129205167055019) (lf 53331750412365) (lf 1693419988130136120) (lf 117659958689846))) (node (node (node (lf 25840603750407) (lf 15435874405) (lf 25840603750407) (lf 25840603750407)) (lf 7852236853) (lf 123709622509781) (lf 3440955)) (node (lf 120407194837147) (lf 68723839311917) (lf 128658297356515) (lf 3408249)) (node (lf 319523) (lf 13490512009) (lf 876591) (lf 138548935098396)) (node (lf 15906218155) (lf 1008921229322191048) (lf 16980549853) (lf 123157785346106))) (node (node (node (lf 114910844559501) (lf 138553901154406) (lf 114910844559501) (lf 114910844559501)) (lf 101717107957927) (lf 120960977617050) (lf 3162439)) (node (lf 8117288054694580748428) (lf 1581121) (lf 128108608643271) (lf 86871082516496)) (node (lf 127005338443943) (lf 15772278987) (lf 1666395641519816754) (lf 138549069316126)) (node (lf 97318524477583) (lf 1744981) (lf 3227907) (lf 126456722931776)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 48934106587159) (lf 3522845)) (node (lf 30238650343447) (lf 66524279021593) (lf 121510733389981) (lf 3318163)) (node (lf 18144022437905) (lf 630857) (lf 59930564976683) (lf 12885426200)) (node (lf 15637881001) (lf 5436465167) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 1155085) (lf 128657491050586) (lf 1155085) (lf 1155085)) (lf 102816619602099) (lf 66526426882133) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 103366643761306) (lf 12986944727638820388896) (lf 3375473)) (node (lf 88521357631633) (lf 126458200129735) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 1417261) (lf 62127843434513) (lf 16712114361) (lf 15369420854))) (node (node (node (lf 10671497359) (lf 917605) (lf 10671497359) (lf 10671497359)) (lf 16443154611) (lf 1008925627905638600) (lf 3375425)) (node (lf 12550660251) (lf 106115557187741) (lf 860261) (lf 3539321)) (node (lf 368681) (lf 15638143177) (lf 7584194665) (lf 105563719991326)) (node (lf 15906218125) (lf 63227757764691) (lf 139104664395965) (lf 128655343566906))) (node (node (node (lf 7674638247921714299016) (lf 138554169589866) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 53332555817045) (lf 3424585)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 127558852821190) (lf 105562780467216)) (node (lf 126455515512999) (lf 6241787981) (lf 134706483716275) (lf 12885426211)) (node (lf 96768768688270) (lf 7852466261) (lf 3326211) (lf 136352327729216)))) (node (node (node (node (lf 13423149193) (lf 14362124374) (lf 13423149193) (lf 13423149193)) (lf 106114751733905) (lf 1540279456911376406) (lf 3490079)) (node (lf 47830836371475) (lf 136902151184567) (lf 123709890863261) (lf 3473761)) (node (lf 53328528793617) (lf 1745101) (lf 129207851638955) (lf 14630469656)) (node (lf 10994736874783114616866) (lf 114912858300559) (lf 9298262528114529304756) (lf 11677859886))) (node (node (node (lf 13758505101) (lf 138553095848026) (lf 13758505101) (lf 13758505101)) (lf 102266796671155) (lf 66526426882121) (lf 3326259)) (node (lf 50029859676187) (lf 35738222026797) (lf 15101272273) (lf 3424627)) (node (lf 123705863954577) (lf 7047028807) (lf 1135037413930598604) (lf 117658213859356)) (node (lf 7315234859) (lf 101553901283135817486237712) (lf 1121530463204868280) (lf 133053121708086))) (node (node (node (lf 113810124972175) (lf 16643981413) (lf 113810124972175) (lf 113810124972175)) (lf 12685058197) (lf 1558296054712647754) (lf 3506497)) (node (lf 51129237069845) (lf 103916399599773) (lf 1908965) (lf 3391869)) (node (lf 1482921) (lf 12175328513094859710530) (lf 7584161841) (lf 123155906297886)) (node (lf 3288719403) (lf 120410953392339) (lf 2072769) (lf 138550948364346))) (node (node (node (lf 3422724115) (lf 136355683172466) (lf 3422724115) (lf 3422724115)) (lf 1515577) (lf 68725718605901) (lf 3244369)) (node (lf 1288047087694561294) (lf 106115557105825) (lf 127008761233574) (lf 123154966773776)) (node (lf 3825606697) (lf 100344827939109294114947084) (lf 134156727763122) (lf 15704342563)) (node (lf 35737416622125) (lf 7852433429) (lf 3514795) (lf 14630469699)))) (node (node (node (node (lf 1663117) (lf 14362214486) (lf 1663117) (lf 1663117)) (lf 32439284441139) (lf 119311441649815) (lf 3260709)) (node (lf 47832446984199) (lf 33539064487963) (lf 9298154428528259072156) (lf 3162467)) (node (lf 53328528777241) (lf 56629748359175) (lf 129758144315562) (lf 15704342552)) (node (lf 12550774955) (lf 114363102478478) (lf 66528306077753) (lf 102266795671606))) (node (node (node (lf 17043571204103) (lf 15033303136) (lf 17043571204103) (lf 17043571204103)) (lf 3825639475) (lf 66526963769417) (lf 3506487)) (node (lf 50031738740763) (lf 68723570860077) (lf 1859683) (lf 3309941)) (node (lf 123708011454621) (lf 99135754527527676485877768) (lf 925775) (lf 128653330300956)) (node (lf 7315365933) (lf 114912858284177) (lf 1711436585663037500) (lf 12482797626))) (node (node (node (lf 13892968591) (lf 128658296356966) (lf 13892968591) (lf 13892968591)) (lf 1396146674501828646) (lf 121510733439179) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 7047274567) (lf 3539325)) (node (lf 1368103) (lf 129207314784459) (lf 1990771) (lf 128653464518686)) (node (lf 3154468879) (lf 119861130461395) (lf 138555109933248) (lf 119859653066816))) (node (node (lf 3422773267) (lf 35737953558553) (lf 68725987057693) (lf 3490135)) (node (lf 87971601793166) (lf 12953526449) (lf 66528037642281) (lf 133050571571216)) (node (lf 11879653543) (lf 14832771277) (lf 66528306159701) (lf 100067235512366)) (node (lf 62125695688721) (lf 14295916693) (lf 3457297) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba43ec3dd0845 0x8243c1452f89a2 0x7f437741ff83fe 0x201a0ffc1ff0dd2) (w 0x1c8243fc53d0a7e 0xd2418d4881851a 0xe8c1a0839e9107 0x21842a08792910b)) (q (w 0x14f42a58796910f 0x1b843084887910e 0x3cc445c64f1113 0x3b41dd8144911b) (w 0x28c045839f01fe 0x223e0118027003a 0x193a448c4430e39 0x222c17748938dc2))) (q (q (w 0x20fc2218720912b 0x2fc079489790e6 0x1d943ea81191133 0x284447489b906a) (w 0x1641dd839e911f 0x19662fc8658913b 0x224441d489f85e2 0x17dc32b489190ca)) (q (w 0x2242450c61705e2 0xca4451c8970a7a 0xab2452c5d50ba6 0x1844079889b0166) (w 0x824178864f0bf6 0x1c94380811904fe 0x1b2244dc7b90eca 0x22a632988a78d96)))) (q (q (q (w 0x108c2b683670a31 0x22962e2842b114a 0x1142455c0bf0f8d 0x15b421188ad8692) (w 0x17542e985190736 0x13ba457c5930b8a 0x14f441d48b1898a 0x22be1b388ae9167)) (q (w 0x169c07b88890d89 0x22de3658694916b 0x169c25688b98d92 0x1d8414081191177) (w 0x12b245ec8730f6a 0x14f43ae48bf8232 0x230e34a88bf1183 0x1c1c27d828d0b55))) (q (q (w 0x13ec2d145ab8eba 0x20b405f87cc918b 0x2cc15688c5118f 0x1a442fd861101e6) (w 0x1b242d58119117e 0x22f444d88c30be6 0x226e44486908b57 0x4ac45f88bd81ee)) (q (w 0x169a461c71d0eba 0x14f443987b50502 0x3dc30885fb0d8a 0x14f43b048c98232) (w 0x1b12464c8c91197 0xa3445a48cd8dc2 0x219438e875d0256 0xeec2d548b59192))))) (q (q (q (q (w 0x22d401e839f074a 0x1144212808d111e 0x1b8434845ab88c6 0x232644d88be916b) (w 0x190a467c53d10e5 0x234634886438dc2 0x234e43083b50df1 0x23563b083b50dcd)) (q (w 0x17542e9857b0b55 0x147c19485c90bae 0xc6c1ad85c70b8a 0xbc22d5c4db0646) (w 0x9c246bc5a71152 0x6740b748d98302 0x9d4138818102ba 0x2fc46480f291b7))) (q (q (w 0x1c843e887610256 0x10437c48c99062 0x14f43c9875d1186 0xe7c1d283bb1192) (w 0x23444780230352 0x17542d581ab11b6 0x147c19485c90bae 0xd6c2e384630b8a)) (q (w 0x16ae26d83230636 0x16ac37cc8b3107d 0xd6c28c856d0ade 0x22bc19483230636) (w 0x17142ea84db114a 0x1e222d5c5950b26 0x5740ce888f8a82 0xc9427b84ef030a)))) (q (q (q (w 0x14f440d48a589b6 0x207c2ca88a5115f 0x164c1ad831b0a36 0x17142d5851909b6) (w 0x22ce4668638914b 0x118a461c4430e29 0x131445748c986c6 0x16ae2d5881f114a)) (q (w 0xd2c452c1850a11 0xca427b84ef0736 0x22b41cd48cd8ba6 0x237629e885e91b7) (w 0x21a426d881d119a 0xf7423148cd8b56 0x23861bc888291bf 0x108c01288e38742))) (q (q (w 0x239e1ae831a91cb 0x13bc46e48e98646 0xc6c01283a10696 0x136c46688e906ba) (w 0x16ac40e88690b26 0x108c47288da919b 0x2334263856d0652 0x174c26d85ab103a)) (q (w 0x1e52466c5930baa 0x13d40b588db8a82 0x217c14084f90f66 0x1b2446285a70b46) (w 0x4b425686950be6 0xeec1df831a91bb 0xe9446e86fb11cb 0x23762bd84db0736)))))) (q (q (q (q (q (w 0x18840ae81af02a5 0x198c13985ed02d2 0xa2427e83110f66 0x217c0bc82770502) (w 0x169c2d183cd011a 0x1b242088417118a 0x1a542fd85f30cf2 0x1bec09684ad0d22)) (q (w 0xd0418d836b0776 0x1ddc2bd84db074a 0xc74219884b0ff6 0xc941c3831a82f3) (w 0x2314032885f005e 0x17cc2fa86c90bfe 0x82425686950d2e 0xbe2bd84db025a))) (q (q (w 0x19637d805911b5 0xbe01e8433005e 0xe7c01783b500c9 0x118c41788dd02f2) (w 0x16542c985c70b8a 0x174c436843310d2 0xbe46685d5107a 0x14f442f832511cd)) (q (w 0xbc434859309b6 0x5e601480fe80cb 0x1e5427a816b0f65 0x169c2a0885f0502) (w 0x1a542f986c9118a 0xd2c37d812d095a 0xe8418d83a5077e 0x15ec26d802506ba)))) (q (q (q (w 0x21a42c9802f00ca 0x20f42e9886d0866 0x12b2017c8cd0baa 0x4641d285fb0d22) (w 0x10443af839f0cf2 0x11a418e80d10042 0xf2c1ef836511ba 0x21b441e8433005e)) (q (w 0x171c2ea85d310d2 0xbe466840d0b26 0x1961d18885065d 0x147c28c8023098a) (w 0x233c432438786ce 0xe1e20683868b8f 0x7ca2f6c5f90c31 0x14f443245ff834e))) (q (q (w 0x1a5e146871c8c33 0xaaa364c4390e31 0xe1c4664865846a 0x1d02017c02f0b8a) (w 0x12b21c3c83108ea 0x1c82462c2f10ab2 0xc741d148cd8a7a 0x236e04e8898919f)) (q (w 0xae43a048dd8232 0x1d240d3874c91cf 0x1f3429e87d091d3 0x23b629e87e691d7) (w 0x175c01788ef8fd6 0x6742a0878291e3 0x13bc27b818502ba 0x1fac2ca88f1064a))))) (q (q (q (q (w 0x14641ad831b0a36 0x175c01787e90b8a 0x12b2478c4db0b26 0x23b2479c3b50252) (w 0x1fa43f588f1098a 0x2182017c5d7005e 0x3d2476c53b0a86 0x238c1d148f1817e)) (q (w 0xe8c010846891c7 0x9ba47bc36511eb 0x45437b48f9831e 0xf041d048fb8232) (w 0x23fe09b810091fb 0x97a480c0a10205 0x100c2b949038502 0xbaa482c3d9084a))) (q (q (w 0x9542cc49078576 0x161c15e85be84ab 0xd041a484269213 0x7bc012851e9217) (w 0x44c04780f6921b 0x24461248236921f 0x2382489c6430c9d 0x5ac278491587f2)) (q (w 0xbbc44580f6922f 0x1b5c36c86929233 0x247603080fe9237 0x1b5248fc05b0efd) (w 0x1a6c34c49218bf6 0x12ac491c6570d33 0x17ce2f9863c924b 0x2484308463d84c6)))) (q (q (q (w 0x249e44d84aa8c23 0x24a636b86d90ca1 0x1b84342492b85de 0x1922497c691125b) (w 0x1b6432249318bee 0x1a2a499c6130c8b 0x24b436a49319262 0x24de49282ee926b)) (q (w 0x54c30186ad0c3d 0x17c43324087810e 0xc6a301c6230622 0xca41cd4939877a) (w 0x24e624189389277 0x24f6246835908d1 0x24fe40280610f19 0x18e24a0c3b90635))) (q (q (w 0x22a42d349438dc2 0x251e4a1864e928b 0x17dc31f494984c6 0x253630b82631297) (w 0x18544a7c6cb0cf9 0x19e24a9c41712a3 0x17cc30a49558dc2 0x1e9c140882292af)) (q (w 0x5ac13a49598fba 0x1236246831a92b7 0x1eac3d384330f71 0x257e4aa869092bb) (w 0x185a36bc6d90dad 0x224c33c45f78bee 0x1f8414088428c2f 0x17407f49618f56))))))) (q (q (q (q (q (q (w 0x7ba4b2c0cf12c7 0x17a4319496780c2 0x5722f4c61f045a 0x1974188461f9032) (w 0x217642e815c8c67 0x25a63b0853f0ea1 0x1fac4b5c53f0fb5 0x54c2f8862292db)) (q (w 0x188e02f81f28be3 0x3fa4b7c36508d1 0x136c2ba497180b6 0xab401382aa92e7) (w 0x25de49182ee92eb 0x40a4bcc1a703d9 0x69c28f497b80b6 0x25fe030810292fb))) (q (q (w 0x18ea4c0c5d70e4d 0x260e13282a30c8a 0x1a1a4c2c4c50a35 0x262633d89878db2) (w 0xe844c5c0250735 0x263e1b28462931b 0x26463b0853b0ebd 0x7ca4c9c16b09e9)) (q (w 0x265e015899582d6 0x17c1d0839f065e 0x1d742a487509333 0x1d442a2875e9337) (w 0xaec15c8746933b 0x1f3415c873c933f 0x1d0c15c87d29343 0x1cb4164879c9347)))) (q (q (q (w 0x269e45080f6934b 0x26a639d80b7104d 0x26ae26a84db0ae5 0x17c4d6c1a503dd) (w 0x67429a851c935f 0x14f4434451d86b6 0x8bc15549b18a86 0xde41e449b38596)) (q (w 0x26d61d083a30692 0x1e5a2fac5f50d61 0x1e52358c8690a8e 0x1ac635885410a76) (w 0x26de014851f0995 0x26e63c484330f35 0x1cec4228479104d 0x70c0e6851e9377))) (q (q (w 0x13641c08538937b 0xc5418b83c8937f 0x1ade36586b69383 0x1b8435946478c8e) (w 0xbb24e2c64f1387 0x1b6431d49c79252 0x248435949c98d6a 0x248645c84ae8d67)) (q (w 0xab24e5c3a50741 0x1b1a4e6c24904a2 0x244c15146c78dae 0x4ac38a49cf85da) (w 0x274e36885e093a3 0x169a4eac57f0b4d 0x15f43b249d78886 0x1ad636c86b493b3))))) (q (q (q (q (w 0x24ecc9d90ecd 0x15a22f0c5e30bc2 0x22cc2d445e38afa 0xa3438a48b384c6) (w 0x27761fd84a093b7 0x277e13f82810e49 0x1e0a4f0c9130549 0x192a4f1c77f0502)) (q (w 0xa144eb45f98bf2 0x248622189210c97 0x1b52264c4d50991 0xa429149d78c86) (w 0xd8c1d149e5804e 0x8c012852293cf 0x57c0c981f293d3 0x27b60d381ee93d7))) (q (q (w 0x1c524f7c2850e25 0xa043a749f1850a 0x27d6112856a93e7 0x118c246c4890919) (w 0x70c0e481ee93ef 0x27ee0bf81ee93f3 0x19c24fec2250545 0x15f440846718da2)) (q (w 0x24e6240893893ff 0x16a2500c36308d5 0x13e42794a0389f2 0x1e5c0fd86fc89e7) (w 0x281e0e981fd140b 0x170a502c1ff1409 0xa143f74a098a4e 0x10941a1832c9417)))) (q (q (q (w 0xc8c2134a0d8852 0xf742354a0f8896 0x236646c816e9423 0xe7a509c3290745) (w 0x120c18d4a158042 0x28661608732942f 0x286e0f7802701fd 0x109450ec4010635)) (q (w 0x119a50fc37f1216 0x56c10d4a2186f6 0x245648a84269447 0x2896223844b0635) (w 0x285a513c3fb0635 0x12d407f4a178902 0x28ae2bd85a49453 0x2502516c1a903e5))) (q (q (w 0x1841d14941877a 0x28c60c0816e945f 0x170a46cc8d904e9 0x19722fdc5fb0daa) (w 0x274e188800113a6 0x173e2e782590b31 0x9d2519c04f01fd 0x8d41584a35846a)) (q (w 0x180e3018152946f 0xcaa263c4d5098d 0x25dc2544a398686 0x28ee1da84ac92ef) (w 0x15ca51ec3dd0849 0xd8c1cd4a3f880e 0x17a62f481529483 0x290e0fa81ef1409)))))) (q (q (q (q (q (w 0x11aa522c89b0951 0x2440794a219442 0x292611a8578948f 0x184a525c4ed0991) (w 0xa3c0584a4d8db2 0xd0427a40138026 0xa42314a4f8696 0x255c07b4a5188ce)) (q (w 0xb241764a5384c2 0x25164a282ec94ab 0x17ee22b85fb0d09 0x6341a3c347002d) (w 0x105c4af84ac831b 0x2936526868694af 0x296605f845b1132 0x296e12782590555))) (q (q (w 0x3d452ec89b0959 0x10e02183ad14bf 0x254a530c0b501e5 0x298e5238091086a) (w 0x299637181090e09 0x116a533c3290851 0xbc2bb4a6988e6 0x27ee4fd81f294d7)) (q (w 0x29b62ee85d505c9 0x12a250ac0291429 0x19ca497c459125e 0x41ab85ef0c9a) (w 0xd6c298851894df 0x29ce02b83a094e3 0x3fa53ac2350ae9 0x163c2844a77818e)))) (q (q (q (w 0x252e4a5867e8b1f 0x98253cc2ad0f01 0x22dc2544a7b92ae 0x254407b467d8cfa) (w 0x297407948b7882a 0x254e4a980f294fb 0x6ac51b4a7f813a 0x2a0e1d484ac9503)) (q (w 0xc42542c4430e11 0x4ac38446658cca 0x1c22544c783150f 0x22d431c4a8b8872) (w 0x22d602e81028c73 0xe8a546c9290b85 0x10d43844a8f80ba 0x2a4e2ec878c9523))) (q (q (w 0x190233fc69b0cfd 0x9407f46418cb6 0x2a5e5488788952b 0xa8a54cc5d31371) (w 0x14fc3cb4a9b8582 0x13c4136816c953b 0x14e254fc4c50b1e 0xc5c2128a9f02aa)) (q (w 0x164c2bc84030f22 0x2a7e44384c50ae6 0x148c27783670655 0x5540e3858f1543) (w 0xc5c54f8539098a 0x13142b985930f22 0xcb4211458f910e 0x1ba402b8748953f))))) (q (q (q (q (w 0x12ac44d80f49547 0x2fc1da8117154b 0x17402987490dd2 0x2a9e3c0839f007a) (w 0x8da554c16f04dd 0x2aae27881690356 0x93c0ae85990a0a 0x13142b985790a46)) (q (w 0xdf42988535110e 0x163e3c8858f0636 0x2ab63498a870955 0x1c22557c09d01e5) (w 0x1b4432e4ab1851a 0x1afa32ec3110d3e 0x162c3318ab38d1e 0x61c1394ab58622))) (q (q (w 0x2ae60b484f0956f 0x8c42ba4abb8a0a 0x9c2344abd8b22 0x2b0629f8786957f) (w 0xf7c1be83811276 0x221c3c88ac38636 0x2acc3354ac58b1e 0x91c00783210b12)) (q (w 0x104420a83ab0766 0x1b5433d84a70b7a 0x1a1c37086d90d22 0xd4c22b85fb0d0a) (w 0x14e43c481c70a46 0x2b1418b83e707b2 0x1e3c3c2845308e6 0xf2c292855f0f22)))) (q (q (q (w 0x221c26284dd0b1e 0x19ae2dc859b0f2e 0xe0c343cabf0a45 0x2ace1ed831b06fa) (w 0x19ac55fc78b098a 0x163c2e9879d110e 0xc42335ca930f22 0x2b0c443465f8cbe)) (q (w 0x2b0e2c7879108a6 0x36408280ef0e59 0xc441d883770956 0x162435e86ad0cc2) (w 0x1a4436a85bd048e 0x17ec34286e10cea 0x10c4291835308ae 0x1e240e381cd039e))) (q (q (w 0xf641ff83fb0a72 0x11cc561831707ce 0x14942af878f0f0a 0x1e5c44384c50796) (w 0x174c3ce866b0b36 0x36654987910b1e 0x3641bbcab30f15 0x221c262858f0f22)) (q (w 0x19ae561879681b3 0x5540e385091541 0x13c4118816c8ceb 0x2aaa549c50902ba) (w 0x129a550c157098a 0x2a9c37083a50d22 0xc7420881ab0cf2 0x2a4c550818509ee)))))))) (q (q (q (q (q (q (q (w 0x131429187970f22 0x1e5c1e58ac106ce 0xff42ba89b90f12 0x163c33583d90cea) (w 0x1e4444384c501b2 0x1a4408284ac954f 0x7437083a501ce 0x8c33c839f004e)) (q (w 0x61427b831d0822 0xd9c26285231542 0x1cb456084c51526 0x15d433a8aa708ea) (w 0xff41fd87891372 0x1e4433583d907fe 0x221c262858f0796 0x13da33cc0d90f2e))) (q (q (w 0x2afa370c4ef114a 0x1e44443858f0cf2 0x22961948ac08cf3 0x14e212cc2590559) (w 0x19ac18b86750baa 0x1b8433c878d114a 0x221c3cb8791098a 0x163c3c8837701b2)) (q (w 0x141a06cc887098a 0x15ec2e04377830a 0x163e33183108a0f 0x15cc2bc824f0b31) (w 0xa3408e82ec8cc7 0x4640968aa28cd7 0x19e634d868a8ceb 0x1a12345c0d308d5)))) (q (q (q (w 0x27413046859126 0x146c01585189127 0x2a4e5588782914b 0x2322550c8a905d9) (w 0x2b043cb4aa38902 0x2aae1948422954f 0x131428c802b1309 0x2afe44380d91567)) (q (w 0x402561c9d70b81 0x165a562c0fd0042 0x136c12a459789b6 0x166626d859884ab) (w 0x14e2284c4d70a11 0x136429b453989b2 0x28161738a048a6f 0x65a2e7c4070b9d))) (q (q (w 0x133c28041978292 0x162e269858a8a03 0x16321abc30906ad 0x134c2c4458d89a6) (w 0x8b60a5822c8b13 0x14b2115c14b0455 0x51c0b1452d89a2 0xc86183832082c7)) (q (w 0x130a260c14d0981 0x16c516414d829a 0x290e1738a428987 0x2537c30914dd) (w 0x17bc00045eb8bd6 0x17962f280008bdf 0x54a000c5e70001 0x18740a945e78c36))))) (q (q (q (q (w 0x54e31081528c37 0xc420bec62b02f9 0x19bc19f43118cc2 0x182e36c860a867f) (w 0x181a19fc6cb067d 0x1a6c30646078d36 0x182632d86088c1b 0x1a7a307c65b0c1d)) (q (w 0x1b44333461d8da2 0x189636886248c43 0x22f2c6d30bc9 0x1b0c30d40018d86) (w 0x18ae361865e8c37 0xc4232dc6ad0d41 0x1a3c2f543118d5a 0x163e347858e8bd7))) (q (q (w 0x18c2314c64d0c51 0x193431b46318c9a 0x17be32685ee8c6f 0x532260c30d0981) (w 0x1334260414d861a 0x536266814c8983 0x173a265c4d50995 0x9c4db45cf89b6)) (q (w 0x10e08b80428c9b 0x163a32fc11314c5 0x1044217c437085e 0x199e18e839a8cc3) (w 0x2442337c0b91535 0x2fc523468f84d2 0x41409987090e92 0x1a7e15c82ec8d37)))) (q (q (q (w 0xbba350c28d14a9 0x17ac31a46ad8cb2 0x1b0e06280e88c6b 0x2aba365c8a70b51) (w 0xfec51f46d1816e 0x15d41fe85788da7 0x26de07a87488db3 0xbba51fc2c70be1)) (q (w 0x1ac2531c1ff134a 0x24d422d4a9b957e 0xb0423c80b90b86 0x2b2618e86e0958f) (w 0xbba565c3291319 0x16642bb4acd951a 0x2b462f786a4959f 0x22a617888a90b51))) (q (q (w 0x13d2569c3cb0aed 0x2b5618e84f902be 0x2b5e15d80cd0f01 0x2b6652a82ed0e5a) (w 0x105405983cb08cd 0x229c55885a495b7 0x1e0c4d285c10db6 0x12543ce846d0bba)) (q (w 0x124c3ce87990afa 0x13ec54d87910636 0x116256ec7930f2e 0x262420a4adf926a) (w 0xf4c21c809108b2 0x2b7656e879a95c3 0x1062571c54f0b49 0x1b8407e831d011a)))))) (q (q (q (q (q (w 0x2cc05b84bf0e92 0x1e441e984590aca 0x1e245558ac081fb 0x255449689c301fa) (w 0x1e0c4d285c10daa 0x1cb423685dd096a 0x2a6c3cc879b0afa 0xfec20087970f3a)) (q (w 0x124c240878b092a 0x176456e87910636 0x2e456f85c081fb 0x158c22c44938582) (w 0xbc2560c5c10cde 0xa3404884150c2e 0x1e0c38487490872 0x4f409f813303fe))) (q (q (w 0xc743304617820a 0x12fc26086e10d46 0x1c2405b8ae08cc3 0xbc256ec1370e92) (w 0x149428c4adf9562 0x15942de8353097e 0x24b44e186d708ae 0x1c22570c64f0ca2)) (q (w 0x1ba43c18adf024e 0x2b962ee84bd0782 0x159429e8661110d 0x2b844aa89c308ee) (w 0xf040ff8ae50c9e 0x1e143c784bd154e 0x142c3cb80fd0f22 0x1e742be85dd07a6)))) (q (q (q (w 0x1e6c54d87990baa 0x7fc55882f28cc3 0x269423c8add15c2 0x198408286170e5a) (w 0x17543c1879d0afa 0x1e643cd83d30bba 0x1702179c7971536 0x15f423c82c91256)) (q (w 0x14e2495c1210cc3 0x2b762918ab1838e 0xe542648ae18a32 0x1d22572c4231556) (w 0x45415987810d86 0x1b0e17882eb120e 0x221c25f83290dc1 0x1b0c32789c30aca))) (q (q (w 0x2b941e583ff1526 0x1ba40ff892b0e5a 0xc6c25e8aa70782 0x1e243cb80fd0f22) (w 0x15f42ee878305e6 0x2a6c3cc85d50f3a 0x1a8438446c38f36 0xb242e086df0cb2)) (q (w 0x4142be878308f2 0x2a9c56588868d43 0xbcc3c486c30976 0x24c20a42f38d62) (w 0x7fc09382f08d87 0x1e1c32c83c10dd2 0x15f42d3853f0d9e 0x28c2495c783051a))))) (q (q (q (q (w 0x1dfc13882750dc2 0x24c18e821d097e 0x10442b48565011a 0x1b144aa89c3082a) (w 0x1e74146857d0b4e 0x1e6c2ee85d50f06 0x1e241e987090856 0x1e4418d82f3088e)) (q (w 0x1aaa179ca9b0f32 0x6fe0df852d0b1e 0x1592568cad10981 0xd8c23444e389c6) (w 0x2a2c495870895cb 0x17543ce85dd0f2e 0x12f43cd8a9b0f32 0xa4233492b81fa))) (q (q (w 0x2ba61eb8a5095cf 0x1ac2575c8c90d61 0x2bb650a846906c6 0x24ac25d8a9d0f0e) (w 0x1e4418d8ae90f12 0x24ae179878b01fa 0x2a9a577c10f148d 0x1e2c49583f915d6)) (q (w 0x3f43c8831b05e6 0xbce23c849281fb 0x124e29585290c05 0x2b82495c5f90cdd) (w 0x2e45604aa786c6 0x176407e4ac188f2 0x2dc23c845881fb 0x2b7e0ff8ade95c3)))) (q (q (q (w 0x4f4082813f0f06 0x2bc6092897695d7 0x9dc10e827113c5 0x126424d831a95e7) (w 0x146425f856a8933 0x2bd61e584568937 0xbb257bc31708a1 0xf8c2114af98256)) (q (w 0x14b6354852c95f7 0x198a354c32709dd 0x131428c4afd898a 0x2a262eb8a8895ff) (w 0x2c062d482450b15 0x2c0e2c983d90ae5 0x15d2580cb010b45 0xda42344b058b2a))) (q (q (w 0x11a2584c0cb160f 0x246c2544b0b8196 0x248c2544b0d8b82 0xc5455f4b0f85da) (w 0x58a588c79115fa 0xc4c29c4b138c4e 0x2bfc29180d9038e 0xda43434b15898a)) (q (w 0x13dc1a284f0962f 0x2c6e16882ae9633 0x8e2578c2b915e1 0x2c7e1578b1d8496) (w 0xc4c57b4b218562 0x249e49380f295ef 0x8d43bf828504c1 0x8cc2ba4b23843a))))))) (q (q (q (q (q (q (w 0x32415745958b2a 0x241a593c1ab164b 0x1692594c2070516 0xd4c57a4b2b8ab6) (w 0x1e0a57acb151622 0x26943354a6394c6 0xacc2e0466b8e5a 0x1e0c0908a629623)) (q (w 0x1c22531c6e90e5a 0x19ae57587830cd6 0x1e4458a845f15f9 0xb340d082ae965b) (w 0x2cc625f8564965f 0x2cce18a832715f5 0xc6a59ac23504dd 0x2ac2245c48f0916))) (q (q (w 0x2ac628c85230706 0x18b630d862d032d 0x246e255891b0b85 0x13c259bc47f0582) (w 0x92411d4b3982da 0x109a59dc27504e6 0x269259ec327089a 0xc6a56bc2ef15ae)) (q (w 0x13ba59fc44d0892 0x140c3544b418a06 0x10041bf88828d53 0x2d0e1f084629107) (w 0x2c2a5a2c2bb05d9 0xaec1774b4786c2 0x8e611c82aa9693 0x2d2e3c181ff1691)))) (q (q (q (w 0x2d3618a831701f9 0x29e25a7c4c90a31 0x170253cc2b3053e 0x23c07949c7938e) (w 0xe0c1be846296a3 0xc4c18b844e96a7 0x2d561bf831a889f 0x15da5abc2350559)) (q (w 0x5325acc5910466 0xf7c2b9465d8cba 0x2d7611a8aa896b7 0x179a354c4c50d51) (w 0x199a5afc14d0c3a 0xb04560466786a6 0x15c09780fe9583 0x2fc05c87490e5a))) (q (q (w 0x199c22b4b618166 0x199e4aa892d0822 0x2a9c55883171685 0x23241fc8b4296c7) (w 0xca42774b659106 0x2da602b80fe96cf 0x1d2439686e9018e 0x414089811f0252)) (q (w 0xfe44644b6b8e12 0xf402e89b696db 0x2dc61ac8b4296df 0x2d2c28f81ab0f01) (w 0x19641cd83bb0702 0x1ac434e832906b6 0x2cfc54384a9110e 0x10ac54e87870f22))))) (q (q (q (q (w 0x12a25a5c7830f2e 0x10ac3338691150e 0x19b4187832096e7 0x3c03d85ef14de) (w 0x104422b845900f7 0x2554496830f882a 0x2dcc1d284a70d22 0x1e241e9853b0a7a)) (q (w 0x1e1c3b487851696 0x1e0c3cb842b153a 0x2d1c531466d8f32 0x196449d88830776) (w 0xd64254869d110e 0x1e1c3c88b3f150e 0x1e5c2e9842b153a 0x26da531c5db0f06))) (q (q (w 0xf2c23580b301a2 0xe7c18e803d0822 0xd8c5b289b78736 0x1a4435885ed12aa) (w 0x1e245b584a90d3a 0x1e74336878b14c6 0x1e4421585d30bb6 0x19b63c68a9d0f0e)) (q (w 0xe8a531c0530745 0x2d2e0298b4786ce 0x114c1948afb1382 0x18cc338835696cb) (w 0x15ac120858c8ce3 0x1af435184c10aca 0x1052188c3110b1e 0x12aa03dc41100f6)))) (q (q (q (w 0xff44644b6b917a 0x10d43614b73880e 0x2dd6029839e8d87 0x1e2c5658b650d61) (w 0x19b454e8787110e 0x10c4216867096cb 0x2dde496866708ae 0xe7c27380230a45)) (q (w 0x1e1c1b387870736 0x9dc2db4b79953a 0x15642bd8b7b85e2 0x1a4436a84ab0b7a) (w 0x14e41b58b770c9e 0x14642918525038e 0x87453c4b7d8a16 0x15ac29485c30166))) (q (q (w 0x270c5bb86d708b2 0x1e3c3488693125a 0x29e61e987870f0a 0x12ac1da80530dd1) (w 0x19d45be84bf14f2 0x1e1c3c2878f073e 0x1e7428583d3153a 0x1e1c5bc83670f2e)) (q (w 0x174c2ed8783153a 0x30c07f4a798d62 0x464396874916ef 0x19d60828675024a) (w 0x68410e85390935 0xaec3c082af055a 0xdac29485c30566 0x1ec218842d0ce2)))))) (q (q (q (q (q (w 0x1b5c22b84590166 0x1a4c4aa892d1386 0x1e3c33a84ab0d22 0x1e5c3c387690f0a) (w 0x142c26e83d30f3a 0x115c4c38aac80f7 0xe941e9807b06a6 0x1e0c54e8a790d62)) (q (w 0x1e2444385d30bb6 0x19b43c6878b16ca 0x3dc3a4407b8f32 0xd8c509803d00ba) (w 0x12ac34e85ed0d62 0x2b2c21383a5011a 0x1e1c54388870652 0x126e2ed8783153a))) (q (q (w 0x26da53cc36316c5 0x1a442f689551522 0x2a743c383630d3a 0xed45ba86e8936f) (w 0x19d44db84ab150f 0x1e5c54e878706c6 0x126c3c485db0f06 0x2ab656b879c936f)) (q (w 0x2ab42a982e90b85 0x2dea556c79d15b2 0x15ec1df850303fe 0xfec1bf85650636) (w 0x2ab423584690796 0x1a4c32c89c30dae 0xe94255869d0d22 0x12fc2648675136e)))) (q (q (q (w 0x126c358836314f2 0x176c3cb878300f6 0x2a743c387910ba6 0x1ee33687990f1a) (w 0x24ea24dc48b08d1 0x3c190466d86ce 0x16f2007c4150822 0x26de2be85a30a9e)) (q (w 0x2bea187c3d3061d 0xe7a556c3150646 0x2b5e1b385230046 0x2b661a984dd169d) (w 0x26da5a7c40116d9 0x1a4c34a86d7114e 0x2b2c3c34b63894e 0x14c4e04b65953a))) (q (q (w 0xbc25b6c32915f6 0x2a4c5bac5a90aae 0x229c2eb8a890f06 0x1a7434a879d0cb2) (w 0xe9454284a716c6 0x1ec3cd878d16ca 0x2de644387970f32 0x1e742eb86750f05)) (q (w 0x1b542548797136e 0xf4c33386910d8a 0x2d8a5bdca9d0f0e 0x2a743c38799150e) (w 0x2df650a8468950f 0x2a1c3cb4b7f86c6 0xc945bf848d0f3a 0x2dec3c583630736))))) (q (q (q (q (w 0x2a743c387990f22 0x2dbc4674a878f12 0x11a41e580b30822 0x2b7a467c3631192) (w 0x19d4467848d077e 0x2d8c3ce85d70f06 0x1a742f686590f22 0x2554496830f0f16)) (q (w 0x13741d284a70d22 0x1e1c3c287690a16 0x1e645438797153a 0x2de44dc88870f12) (w 0x1ee03d879b0f1a 0x170233ac3651275 0xd3c37047698afa 0x2a1e1a586e09373))) (q (q (w 0x1ac245cc8b90951 0x81c2f8407b80f6 0x1b1c2d14adf8402 0x2d8c2a885550b7a) (w 0x158c1304b638afa 0x2de604e80f696df 0x115a333c3d30ccd 0x142c1e9830f15b2)) (q (w 0x22c256cc92d12aa 0x221c55f8503064a 0x2dee03d8a9d0f0e 0x16262c786bf0b11) (w 0x2dee3cd8b7b0d61 0x36418d835b15fd 0x13143c886a91606 0x28761bd8a1c9703)))) (q (q (q (w 0x13144588a8716c9 0x1e1c543c3290f22 0x2dec2cd86b1153a 0xd9c58a4b6580f6) (w 0x1ec3588a9d0f0e 0x2a242544b15910e 0xc5456484109707 0xbc2b98b5b0796)) (q (w 0x1e1c3c8869112aa 0x114c2cd8789153a 0x2b5a564c4c50a16 0x2b242538b85874a) (w 0x1ac454e8787098a 0x22c41a5839a9593 0x1ac41b18abf064a 0x2d94564878b157f))) (q (q (w 0x2dec3c68a9d0f0e 0x2a4a03dc07b162a 0x1a5445385a90bae 0x1e5c3c984fb1706) (w 0x1e345bd8b1500f6 0x91c1f7858880f7 0x16261b3839e89f7 0x13ee2e184fb0b79)) (q (w 0x1e3403d8a8516f5 0x2a162bd8b1080f7 0x1a72549c35b0735 0x150c3ca489f913e) (w 0x2c460bc83a29593 0x289a58ac24b046d 0x24b41874a2786f6 0xc3e254869112aa))))))))) (q (q (q (q (q (q (q (q (w 0x2a161568a850aed 0x2bd64968af5110d 0x1a425b2c5510b85 0x15aa56cc4a915b2) (w 0x163c35f4b7b843a 0x2e1e10e85749707 0x24459188990f01 0x2e2621984ac9647)) (q (w 0x2c2a5c5c31d1395 0x2a743c386b106c6 0x1cb4239878b08da 0x1e743c6807b08fe) (w 0x17b44aa88ce9617 0x1e34256869d0d22 0x1ec2368b7f074a 0x2b24467ca9d0f0e))) (q (q (w 0x2e361fc83e29593 0x14c1a489c108a1 0xca41b383a316da 0x1e1c58585d31596) (w 0x221c3588789153a 0x26e64dc84ee88a3 0x1fc1158b610dd1 0x15ac51d82890502)) (q (w 0x1ad434a88c508ba 0x19ec4a78659130e 0x1884260800f0d02 0x199431986370c3a) (w 0x2a743c387850f1e 0x234579422b87a6 0x229c20a856b0b52 0x1a4434a89551386)))) (q (q (q (w 0x13f437084ad097e 0x1e0c11583310766 0x11bc23887910bae 0xd4c3cb84dd0a16) (w 0x1e1c1cd85d30f36 0x1e2c22883d3153a 0x1e3403d8b0b0f32 0x23162e98b0a8c6f)) (q (w 0x3e3198621001d 0x278c25f8b7b04e1 0x16a413b85d70dc2 0x1e6c007833109fa) (w 0x229c20a808d118a 0x1a4434a89551386 0x1e4431b83a5095a 0x11c458587850f1e))) (q (q (w 0xf4c3c6807b08de 0x2a743c5879908a2 0x1e0a007c79709ba 0xe7c1a985d70456) (w 0xecc374831100a6 0x1a542568a3b074a 0x104433d894f0d6a 0x1e143c7800f063a)) (q (w 0x1ec23784710b72 0x1e6422883d30f1a 0x2a743c3850b0f16 0x3e3cb84dd1616) (w 0x221a115c67f0d71 0x114454886b1001e 0x841d1400f8f1a 0x11b41b188f48623))))) (q (q (q (q (w 0x2a743c3832900f6 0xd64188893c88a3 0x2b2c1a58ae90636 0xca422884cb16ce) (w 0x3c03d846d0f22 0xc4654e87871616 0x3c3c68a99119d 0x3e18887891616)) (q (w 0x1ac2188c3251681 0xc6a007c887001e 0x2e0454344518702 0x1e1c585800f0d62) (w 0xd9c57f4621953a 0xbc5ad831501b2 0x1884358850b098a 0x2c2c0078a9d0f0e))) (q (q (w 0xf744c740d9910e 0x364007807b08da 0x3a03dca9d0f0e 0x2a743c380d9157e) (w 0x1e4c56480d8801f 0x2a5c03d8789001e 0x1052007c78d00f6 0x2a24585407b87a6)) (q (w 0x1042007c78d001e 0xd0c4c640d987a6 0x18de1ad86b08c43 0x23f41cf834301fa) (w 0x2a743c38b4d1282 0x251233dc00f0f22 0x14c33d478d8afa 0x1e445a68941097a)))) (q (q (q (w 0x3c54e8787027a 0x1e3e19288868cf7 0x3c54e878711fa 0x1b1436a89b68f27) (w 0x3c5a689410cce 0x2a2c3c88a9d0f0e 0x1e4a462caad0f12 0x3f454e878700a6)) (q (w 0x19ee007867b092e 0x24ea3c9c3231319 0x2d344a08a250c6e 0x3c3c88a9d0f0e) (w 0x49c14688d68c6f 0x17743c1842b0e12 0x3c2ec879b0afa 0x125c46280fc919f))) (q (q (w 0x157c46784bd08da 0x2a743c38b4d1282 0x28143cb86e90f22 0x17643cd85dd0f06) (w 0x1882462c78b001e 0x2a743c38b4d1282 0x18860078a9b0f22 0x1e445a689411319)) (q (w 0x1e3c0078a9d0f0e 0x1e1c46287991536 0x1e3e3ce867b153a 0x221c21c8acb0f11) (w 0x2d344a0857d0b4e 0xa343c88a9d0f0e 0x17743c185d90f36 0x115454248c5801e)))))) (q (q (q (q (q (w 0x2c8c1e587810166 0x1e2430b869b15de 0x23143cc8a9b0f26 0x22244a186d7114e) (w 0x1c2432786510ca6 0x4140998aeb0e92 0x2d344a0878b0f1e 0x1e743c88a9d0f0e)) (q (w 0x1e6c3cb867b0dd2 0x2bb230bc00f0bb2 0x2d344a08617090e 0x1e4454e8787001e) (w 0x18dc33387888c2f 0x1e1c5a689410856 0x3c4438791153a 0xf4c5988ab08c6f))) (q (q (w 0x2b2c24f878906f6 0x270c4438637097a 0x1a842e086b10daa 0x2d344a0878b08f2) (w 0x1cb43c88a9d0f0e 0x185c2ee8783134a 0x3c2ec879b0afa 0xc9426446378f3a)) (q (w 0x120c1cd8ab101fa 0x18dc3588b7f06c6 0x3c5a689410abe 0x3f63c88a9d0f0e) (w 0x1e6231bcb2d110d 0x1e52310c0fd0c42 0x1b5c2e1852715ea 0x12f4335864f0ca2)))) (q (q (q (w 0x25043c5849f08f2 0x1e4454e8787169a 0x2a6c189872d0f3a 0x1e6c3cb80fd0f32) (w 0x17743c189a50bb2 0x185e3108617001e 0x2dfa310c32310f9 0x1e445a689410c6e)) (q (w 0x1e6400786170bb2 0x1ac454e878701fa 0x185e10e826e81fb 0x3e00785d501f9) (w 0x98a07ec08f14a5 0x48c58646378c82 0x15c080466788fe 0xd3c0c585088cd7))) (q (q (w 0x161c2c284928cf7 0x1a8605c84588d37 0x14e2374c4c50dc1 0x17162e2859902b6) (w 0x1c2a3c0cb650955 0xeac3da47878256 0x1dfc48f81ee8f17 0x1ed23c7c1f503fa)) (q (w 0x1e563d287918a7e 0x10543d384210746 0x11b4254869112aa 0x23423584690796) (w 0x1ecc2a287a48f37 0x40a3cec36906ca 0x1e6e3ce80d10f36 0x247c02e854d0f49))))) (q (q (q (q (w 0x233e29d87b4918b 0x23d61b388d78f66 0x147a48fc7910f4a 0x14f43da49a58352) (w 0x1e9c19489b78f62 0xe8c1d2831d14ae 0x40c046891f073e 0x25da48fc7910f4a)) (q (w 0x7bc23a82b903ea 0x33c013872f0f3e 0x1e6c3d4891f0186 0x247e2a087b48f37) (w 0x23143cd89e38efe 0xa3444f84ac8f37 0x2a1e0d282ae950b 0xfc41218079010d))) (q (q (w 0x11640bb81bb0156 0xbb417780df01ba 0x1a4432c860f125a 0x1c2a03cc2b90d3a) (w 0x1e92043c7b90886 0x12ac1d28a150f16 0x1ea423a879b00f2 0x33c068872f0f3e)) (q (w 0x1eb43b580b30186 0x149c28f87b28157 0x193c5a441bb8a4a 0xb2423f89768487) (w 0x183e14687b887e3 0x2d223c5c1a70561 0x1ea24bbc473124a 0x1c2a544c72f018e)))) (q (q (q (w 0x1b7434c84a9023e 0xb040dd85c29517 0x2a2c2eb87bb1523 0x2a2e57887a10f6a) (w 0x2a5e3d087870155 0x11d454580870bb6 0x1ea4061872f0052 0x33c013879f01a2)) (q (w 0x2a6626285229517 0x19645a4811d0e15 0x11e40dd85c30dbe 0x1e843dd899f0f6a) (w 0x2a2c3d585dd0baa 0x3443cf872f0f52 0x33c06180270052 0x2a6e29f87a49517))) (q (q (w 0x1eea54ec21303e1 0x11d423c87ab0baa 0x1ed4013878e957f 0x1e823c7c5dd0f42) (w 0x129c3c380870bb6 0x6c03847878956 0x11d45bb872e9593 0xb042e14ae9918a)) (q (w 0x1eec54887b495d7 0xa43cf8a970bae 0x2ddc39780cf004e 0xe943c386930dae) (w 0x2ba446281f51592 0x1e1e07d878f0f56 0x2a2c3c380d10f51 0x2ac3d047878dd6))))))) (q (q (q (q (q (q (w 0x1bac47f87ab026a 0x23143c38101020a 0x1e3e2a487b08f0f 0x2a2623f84731511) (w 0x2a2e27e84ff0925 0x257457e8ad90f6d 0x27041e483810f4e 0x1ec41cf88851426)) (q (w 0x1ecc29f853d0f4a 0x1dac3d187af0a76 0x176c2518063118a 0x11641e5845b06a6) (w 0x24b405980d10f52 0x1ed41da84ab0d22 0x175c3dd8a890f0e 0x2d22031c0ab0f42))) (q (q (w 0x1e7c0dd80ab951a 0x82406780270052 0x1ea455f87870f6a 0x17743d082c901a2) (w 0x18c3d585d50f76 0x1eaa031c0c30e5e 0x4a43d081bb8bba 0x1e1c031870b024e)) (q (w 0x17ac18f87b080c7 0x2b418e80850dd2 0x54c1988015067e 0x1a6c3db8a8b0f66) (w 0x15f42c385270a56 0x1ebc33385c30b0a 0x1a543d6876b0f46 0x182400986930dae)))) (q (q (q (w 0x1ed41da84af0d3a 0x1eec098872f08fe 0x1bac046870b0bae 0x1eac04387b9026a) (w 0x4142ed81030bba 0x4e462806301fe 0xabc0d5853b0f65 0x1e7c1608012802b)) (q (w 0x1cbc3da82fb002a 0x3fc2eb87bb0262 0xac2009c8c500c6 0x162454d40858356) (w 0x1ed425d853b0f66 0x2b6462806301fe 0x231446785890f65 0x3fc082879a863f))) (q (q (w 0x4c3d088c500c6 0x170a19fc0ad0f56 0xbbc0bb82870926 0x1a4c32c86d705da) (w 0x1dac3d184ab0d3a 0x1eac38581050f5a 0x3fc00987a1015a 0x1ea2143c8c500c6)) (q (w 0x18c236847312de 0xa1a257c0ad0f56 0x1ed43858441087a 0x1e7a143c0ad0f56) (w 0xa1c15982bb002a 0x18c19f87b5095e 0xc7c1d280130f42 0x174c043879a802b))))) (q (q (q (q (w 0x3fc08280150f76 0x4c3d088c500c6 0x4e3ca80ad0f56 0x2c3a00ac5450f65) (w 0x1eca031c443051a 0x2ec2f740878a8e 0xbb412285c0815b 0x7e42f342878586)) (q (w 0x27845a4431f83ee 0x125418d433f8576 0x7e40a944af892e 0xd6c44e41f783ee) (w 0x161612582b083f3 0x262c471469b855e 0xd241a183150f5e 0x24ba3c3c7910f4a))) (q (q (w 0xfe42b9479b88ea 0xd9c1cd44038806 0x10a44ec79511ae 0x2443854043817e) (w 0x233e0d382ae918b 0x100a25bc4b71139 0xf44714403898a 0x25f42f6879f11e2)) (q (w 0x45c51d877f0d3a 0xeec3da86eb0a82 0x1ebc18d88e10702 0x1e9444e87870856) (w 0x2386009874b0f22 0xe8c4f180590791 0x1eac470831706ce 0x1e9444e8787096e)))) (q (q (q (w 0x8447144b78f22 0x220c5a7836308d2 0x1e443d287af113a 0x1e1c25b87a88f0f) (w 0x17c1d144b791ae 0x12dc27681f28f0f 0x1ec43d981a90a46 0x17c3da853d0a76)) (q (w 0x27ec0b881f2896f 0x12da44ec1a90f23 0x4c3a544b791ea 0x12de25b89e291c3) (w 0x2d8a47ac55f1495 0x59c278498b88e6 0x1e3615d878c93c7 0x104225bc4b70f29))) (q (q (w 0xaaa544c45d1312 0xa40814a8d8466 0x2e0c5804a9180b6 0x1c40c48346952f) (w 0x131456e4a9b80da 0x16442ba4abf95fe 0x16742de4ac98466 0x2b760b381ec95b3)) (q (w 0x119a574c1230e51 0x842324af1891a 0xd941cd83a31106 0x2bd61c08ad695e7) (w 0x13dc27c815f1165 0x27841774b0189de 0x72412582e493c3 0x25264a482f085cb)))))) (q (q (q (q (q (w 0x11ac23483fb16a9 0x8da587c3411617 0x2c8e2bc8573049e 0xe82596c02703e5) (w 0xca44da4915922a 0x2d061ee85789663 0xf742b9824f0af1 0x2d3411b8578969b)) (q (w 0x6945904b4d87ba 0x2d560b58272969f 0xe7c194802b0f21 0x9fc4a44b5b8742) (w 0x2c4602e8b109293 0x13bc27b818502d9 0xae409082ee96c3 0x2dee0fe883e96db))) (q (q (w 0x14e2250c3830941 0xca427b4b7f8706 0xe8c587839e9703 0x2e0e06880fe961f) (w 0x2d825c7c3270635 0x8ec1384b918652 0x2cec0b781570302 0x2e5611285689727)) (q (w 0x2e5e1a985250a3d 0xf225ccc5db0289 0x89412f4b9b86fe 0x135c5b38848973b) (w 0x24545334b9f89aa 0x238a48ac3291426 0x13d220dc3f90836 0x38c0164ba18652)))) (q (q (q (w 0x193c4a1825e81c7 0x71c0e7802c9747 0x2e9e5588468974b 0x109a5d4c1cd0a71) (w 0xed44384bab864e 0x2ebe1b28b0e975b 0x1a2c1f083fb08d1 0x1a1e55886869763)) (q (w 0xf82363c6c70b7d 0xaf415043e187f6 0xd0c19742bd843e 0x146c1be85229767) (w 0x11402586e6976b 0x1d4402086f0808b 0x27420a4045808a 0x2ee6164873a976f))) (q (q (w 0x1f843a781170ddd 0x1d8405a87409777 0x11fc2544bbd8fa2 0x146c5d482ae977f) (w 0xd2c2db4ba9976a 0x84c3f64bc18692 0x21540ae4bc38dfe 0x83c105815c978b)) (q (w 0x1f2e3e5815c978f 0x7ba5e4c6990d71 0x33c1574bcb8042 0x2f3e5e582ae979b) (w 0x118623083fb07c5 0x16923adc75b02b9 0x1f940ae46c78d8e 0x15d436c825497a3))))) (q (q (q (q (w 0xf4c2be82f297a7 0x22e645c85a685e7 0x13da5eacb190655 0x13142784bd7898a) (w 0x2f6e12882aa97b3 0x2f760c3818103d9 0xf7a5efc2d90471 0x14cc28d4be187f6)) (q (w 0x6644fc82ae97c7 0x2f6e1248bda97cb 0x2f9e1d683b51015 0x1d1e23984750e8d) (w 0x2fa63a284430e09 0x2fae41a84430e2d 0x24ba5f6c5dd0f8d 0x11fc41b4bef88e6))) (q (q (w 0x20323a3c7470e72 0x19f403d49ff93fe 0x2b4e2bd8ad28cfb 0x2fc61898315093d) (w 0x10924ddc7471375 0xf1418d4bf38146 0x110c3834bf58786 0x2fe601382ac97ef)) (q (w 0x1c1a5fdc3ab0955 0xd5422d4bfd8256 0x2ffe066846686ab 0x63c600c34f0a11) (w 0x11cc3aa45b58b6a 0x1ca408f87069807 0xd3c1a188b0980b 0x301e0b482368687)))) (q (q (q (w 0x13c2604c3670a45 0x15043b04c0b8a0a 0x6a43a4c749181b 0x303e26283670a46) (w 0x2afa608c5091671 0x2f4c1384c1386ce 0x303e6078968982b 0xe7a60bc273046d)) (q (w 0x1641cf4c1986c6 0xd2c2844c1b8782 0x1b2621986c8983b 0x1b2439284351085) (w 0x208c46188148d93 0x10d440048c38d92 0xd1454f4c1f8e26 0x10d438f4c218846))) (q (q (w 0x10d44204c23907a 0x8c0f64c258e46 0x30a611d826e984f 0x30ae16f82dd0eb5) (w 0x24325adc05f16b5 0x309c0f8490d8352 0x30b66078762984f 0x15aa617c0930e0d)) (q (w 0x8ae1e9807b0456 0x30c60c5818503e1 0x26b25a8c10716a1 0x18c433949ad80b6) (w 0x1b9c09687568ce7 0x15ec12d48fb91f6 0xa8c2e08083043a 0x182c32286d701ba)))))))) (q (q (q (q (q (q (q (w 0x23143d340838582 0xae4092893681bb 0xdde26b8376918b 0x193247dc8fb1775) (w 0x26ac331464d89aa 0x19c618486708cc7 0x124a1f8c12507e1 0x133c545449389a2)) (q (w 0x2a2e2268aac926f 0x1e2031c12b00c5 0x17f402640798172 0x16642ba40018002) (w 0x11b4233404d8db2 0x17f619588b08b33 0x572556c363161d 0x22925ddc2950522))) (q (q (w 0xcb42134c3389b2 0x30d60158064865b 0xe7c18e83531511 0x30e608f8732986f) (w 0x142261dc0271795 0x1d5a61ec4f11632 0x16c5bb4c3f8bba 0x286e02d8a1a9883)) (q (w 0x2012621c0590741 0x23fa1d7c6f7075e 0x4a438348ff80aa 0x311e1608768988b) (w 0x312628d8bb50a71 0x13da625c85902b9 0xd9c0324bd597aa 0x209c03d8814989b)))) (q (q (q (w 0x2102628c841189f 0x15f44124c538272 0x69c5e74c559042 0x2b8449a85c098af) (w 0xd461a88016926b 0x316616682cb02b9 0x2f4a62dc2cb12e9 0x5a42634c5d846a)) (q (w 0x317e11a8b35009a 0x2892630c3d30ac9 0x5fc59a4c63892e 0x13545dd4b5d96ba) (w 0x319626a815c9777 0x21c2633c22f02b9 0x20ca634c8750afa 0x96a635c74308f2))) (q (q (w 0x1ee212dc3ff07fa 0xa415743fd8afa 0x31be1818bce98db 0x31c64df84ed0739) (w 0x1a2a639c3dd0ae5 0xb5c6334c7586d2 0x1ea63bc2b1055e 0x844ca4c798872)) (q (w 0x13ce18e84f298f7 0x31f611a822f0b2d 0xaac158802113f1 0x32060e481ec98ff) (w 0x320e62481cb0a35 0x1662642c16b04dd 0xac1cf45998796 0x1acc3b44c878046))))) (q (q (q (q (w 0x116456985c08d67 0x2b4e1078adc8ed3 0x32263b18c0f0ebd 0x22ca645c1a715a5) (w 0x22ce14284390126 0x3192646c22504c1 0x3192647cbdb17ba 0xab2648c2930532)) (q (w 0x96453a42ad85aa 0x9c0158a1084b3 0x6360c683a09927 0x13238dc71b02b9) (w 0xa5c14a8c9598ca 0x152c2a3885e992f 0x57c0c981ec9933 0x27404787149937))) (q (q (w 0x48c08f86e2993b 0x37664e80dc8247 0x327e08781130ded 0x21f241cc83902b9) (w 0x30821a7c345069e 0x1b4c43e84e706ca 0x28441a7831b143a 0xd3e1ee84671442)) (q (w 0x2d4250ec09d04c5 0x172c2344c21816a 0xda401180210a3e 0x2f8e0d08be29943) (w 0x16be62e85af14e9 0x325c0d0c1a110c9 0x323a651c2f50522 0x7f41774c819902)))) (q (q (q (w 0x329e0888718994b 0x32a613f811105d9 0x15ec2f8852b0b7d 0x12fc0a685750d4a) (w 0x32ae0cb82a0829b 0x1f821c2c3850a71 0xf4c5ca4cad994e 0x15a422a85c0972b)) (q (w 0x191435a86d70546 0x16fc4eb8caa88ab 0xaec29d85530402 0x281c0ff87ea995f) (w 0x1c74088875c83ff 0xaac13381ec940f 0xb340cf88649963 0xb2423c89349967))) (q (q (w 0x208c4618a84926b 0x3d238ac715102a 0x2d7a542c0bf0082 0x6f42c3c57d0b0e) (w 0x163a5afc5c10b86 0xa3457c4cb588f6 0x32de1b1881295f3 0x2f3a51fc2c3147d)) (q (w 0xaec3e181a71906 0x197265cc5b90566 0x169421d843f0afa 0x14f440f465d8b52) (w 0x320c0e68bce9977 0x32f60d3851b1892 0x199265fc9d11691 0x169223dc47d08f6)))))) (q (q (q (q (q (w 0x153c29585f10516 0x115445385bf0446 0xaec32886530dae 0x55c61e42238afa) (w 0x9dc4ac816b1852 0x29e44098223120e 0x12fc3b888170abe 0x20742dc82e71036)) (q (w 0x208c65d84c10d4a 0x14fc40087c30bb2 0x15ec5c34223903e 0x153c29585a51956) (w 0x194c453864f0c86 0x6bc0c98c4888ab 0x11520d7ccab0542 0x8f42df814d0516))) (q (q (w 0x8742ba804d0af6 0x194432186d7035e 0xaec2dc84bf0c9e 0x208c4ed8906829b) (w 0x53441044558bb2 0x20743b888170446 0x32ec26086a50c62 0x74c2ec8823103e)) (q (w 0x207c44787c308aa 0x88e1b48522829b 0x5345c3ccbd111d 0x207c40e85b9097e) (w 0x1340d58a5a829b 0x204a53aca75046a 0x158453c85c108e6 0x15862dc84bf0abe)))) (q (q (q (w 0x13c428e81670c3d 0x1b642d685910636 0x8742b088210aea 0x20043c481af0622) (w 0x206440f853f0a82 0x20742dc881b097e 0x32ec26086a50c62 0x158621f8a828a3b)) (q (w 0x177a541c47d1969 0x194432186d70a3a 0x20542dc82e70c9e 0x205465f851d8576) (w 0x56c624414d829a 0x87415082370326 0x5343e14cb58aea 0x16e425f8cbc829b))) (q (q (w 0x207a0a6c14d103a 0x5343c48cbf8a82 0xa245958908829b 0x8041038adf0b0e) (w 0x14742ec881f1046 0x13043528771102e 0x194436b814d1976 0x1e2228ec653114e)) (q (w 0x1f0c40f8cbd03fa 0x16e425f851d1657 0x32ba28ec14d103a 0x27441768245047e) (w 0x205440f81fd15be 0x18c43b888170bb2 0x23e43d3423f8576 0x6bc15e84f1043a))))) (q (q (q (q (w 0x1b3c30f85f902ce 0x146c2d28193033a 0x206c25f85250ab6 0x1a94318881d0b72) (w 0x207c3c48cbb0982 0x87c3d34245847a 0x13e42fc8917035e 0x91448486c70dbe)) (q (w 0x80456f85870512 0x1dc440b881f1652 0x20742dc881b097e 0x8fc41182bb0c62) (w 0x1304352814d0a3a 0x207a0d7c7891976 0x2cac0a681af03fa 0x53440e85b9097e))) (q (q (w 0x6be2af8c28829b 0x534100c53b103d 0x8fe0b58c26829b 0xbc2054c0a90889) (w 0x62c11f424593b6 0xa2648b816b187a 0x174c65d881b097e 0x10fc1b9858e888b)) (q (w 0x154425684ab0876 0x32ac0a781628a3b 0x32341128b9d001a 0x30220a7c6431286) (w 0x15d410e82a10326 0x53c41085ab0ab7 0x207c25f853f1002 0x11144ac87a703a6)))) (q (q (q (w 0x53441285d305ce 0x1a943188629103a 0x193c3218cbb0982 0xb9c222895905e2) (w 0x175440a89d10ba6 0x162a2c3c14d104a 0x16940af843b173a 0x5cc27f8c3d0b52)) (q (w 0x161c15b82b50be2 0x193c3298943114e 0x12fc3b8881705e2 0x2744411881f1036) (w 0x25643d385d5102a 0x20942e982e7088a 0x196c35e86a5029a 0x58a0b9ccbb0982))) (q (q (w 0x240c1308587801a 0x87c176864f1286 0x5cc1038adf056a 0x205c26086a50c52) (w 0x208c40f8cbb0ee2 0x175440a89d103a6 0xb9c22289590f4e 0x14ec0a688250ba6)) (q (w 0x207c44787c3103e 0x146c2e68c6c82e7 0x209425f81a70a46 0x5cc40e888f029a) (w 0x53640f853b103e 0x5ce32e83b10ab9 0x18437981170ea5 0x30c461e421f80b2))))))) (q (q (q (q (q (q (w 0x1d4a222c5db09e2 0x27a422245ab81ba 0x18a625f8cbb1036 0x18c60ad81a91891) (w 0x97c410821d009a 0x57c0b587a7173a 0x20744a185db0c52 0x175c2a087890a76)) (q (w 0x206c0a687dd103e 0x1e9a32dc4bf1976 0x196c314816b13e2 0x14ec2a0881d0f12) (w 0x208c40f8cbb1036 0x18a60a687dd0bb6 0x5ce0b985290cb9 0x153c5418ad9094d))) (q (q (w 0x1a8c0b984fd0aaa 0x205c3fa853b0982 0x207c2ee88151976 0x175c41285db1046) (w 0x1abc348814d0fba 0x5ce31486d50d8a 0x1bcc28e83b50ab9 0x111427c8059043e)) (q (w 0x12fc40b87f509e2 0x177440a8cbb1036 0x1abc34885db1046 0x14fc40085410f12) (w 0xecc2ae421f903e 0x170c2df8a830b3e 0x17c2222c2bf0a56 0x1e2213dc28304f6)))) (q (q (q (w 0x206c2a0821f02d6 0x9ec3d3881f1976 0x130435186a5088a 0x32ec3b888170fea) (w 0x175c41285dd102a 0x1f742ed8823103e 0x18a436a86af029a 0x5ce40f853b02e6)) (q (w 0x175c25f8b871039 0x1f0c0a687dd103e 0x304a0b9c20102e6 0x169432e8c5506d6) (w 0x32ec40d88170fea 0x175c41285dd102a 0x80640e85db1046 0x11cc0fc8aa71025))) (q (q (w 0x6e41018b5f0de6 0x242410081770be2 0x1f0c31486c50daa 0x1e2440086a5197a) (w 0x150429f881d0982 0x205c29d85530aae 0x205465d84bf0ee2 0x207c2eb88250bba)) (q (w 0x5343ee85db1046 0x18c4614414d82e6 0x5ac2d685b30ab6 0x14fc40d8801122e) (w 0x174c65e87c30a7a 0x32e4177864f0c86 0x20544e885d3104a 0x69463f41738bb2))))) (q (q (q (q (w 0x80629d881c8373 0xa24457417382e6 0x32da0b9c7dd02e6 0x14942a8851912ee) (w 0x204a101c53f1002 0x15ec2398cb514f2 0x200410185bf0b86 0x190c41287c30a7e)) (q (w 0xbbc32886d70c9e 0x174c4128cbd1972 0x8042ec881513a2 0x15ec65a8c548407) (w 0x64c15e421f8f86 0x14941f684930a36 0x17042d384fd09fe 0x229c10f85a50b7e))) (q (q (w 0x194432986430dae 0x32e43e182eb0c9e 0x1e9c3b887f5197a 0x8042dc82031046) (w 0x5440a7858a843f 0xdcc2e8852f0566 0x1afc2bd83f308da 0x12ac313862f0d56)) (q (w 0x153c2a8851d0b4a 0x1f0c0a7c5250a7a 0x1fd4292851b034e 0x229c32781d3102e) (w 0xbc432b86990ca6 0x20942ea881513a2 0x87436c4151903a 0x1572141c31b1042)))) (q (q (q (w 0xaf629f8801170a 0xc945ce828304bd 0x13e427884ef02be 0x193c4a18819057a) (w 0x274417886550bea 0x206c29f8801103a 0x69c60442838a7a 0x200453882830f86)) (q (w 0x20742ea88150a7e 0x87c29d882502a2 0x1e9c101882312b2 0x2b920a8c7dd02e6) (w 0x54444740cd819a 0x5ce4e8824482a3 0x16ec46483cb0ac9 0x25dc255881308da))) (q (q (w 0x14fc400814d0aa2 0x80e5a486570d32 0x2cec3a9808d01e5 0xd8c23480b3018e) (w 0x11cc23f88130e6e 0x1b5c10185c308da 0x1f0c15d8b490ca2 0x14fc40089c31112)) (q (w 0x17c2ff40c79042 0x5ac4e880c6843f 0x16fa063c53d1036 0x194c36b88a715c6) (w 0x9dc122c2eb0ca2 0x31542b3821d04de 0x31c40a85d91046 0x270c0a688250576)))))) (q (q (q (w 0x208429e881b02d6 0x6a431140c78f86 0x265428b839e8507 0xe941da86f300b2) (w 0x174c40a89d10e2a 0x5ac10f80c70baa 0x14fc40d8801098a 0x24da063c81d0a7a)) (q (w 0xaf62df85a507d2 0x204a063c0c70f11 0x170c23684731192 0x80c5a486510dae) (w 0x208c2ec881513a2 0x15ac2b383cb18aa 0x20040a682bb044a 0x80e41288210a7e))) (q (q (w 0x1843a980dd01ed 0x14fc40085ff007a 0x1cda1b5c7dd13a2 0x11cc23f8813019a) (w 0x16437940cd88da 0xdce1d283b50742 0xacc1648b270e6d 0x12ac34e865905de)) (w 0xdac52580cd06e6 0x14fc40087dd13a2 0x54429e881b098a 0x19b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891078),(7,1425454),(9,12215115830),(10,128655074910262),(23,1139545412208287850),(33,29319808829436374502596625),(34,927828394320977935),(38,9298276039463032750258),(49,4464548965583463874585),(50,1035945575932575886),(60,58654213782778251633642296189116481565),(61,12618090910408166268950),(65,69289822828910869351608530264234631194),(66,129205167079578),(67,128655074705455),(84,851731764531920181103364939799),(85,309517654212968340240143351840),(86,123615100291544634567647238),(99,68625999919269960207676991956805091374),(102,3189326464375528364330251280466064612623302704),(108,12618090910408166268998),(110,117659958239255),(113,66800604784014498437742734),(126,16926990841650492131713038),(145,79171347030045),(166,14362107990),(167,169917229223377616931490032787347943714583823525091071222738173984),(168,8338892197197674889264),(169,14905419600110310195234),(177,10847144907794660253702),(185,96721961320622768662257712),(188,111611168940174),(190,125732122414916735919767560),(198,936862534362841225),(203,1342130966160048171),(208,8966176069101918019757),(215,6863017558368784269427),(220,102816284008621),(221,106115086680118),(223,2271899778577775247328590166507581),(251,122105197422654854925770786),(252,1058459725644292241),(255,864786795630829615),(256,128657222672470),(257,503659778633781171359659961134478430494768),(271,1058459724436332710),(273,129207784661162),(277,34760233285634986286137366),(278,11289920815357093109778),(284,8929070911221921120426),(287,127005875372207),(289,15200680102428179562528),(290,309521584107541978853979652144),(298,1135043461982617785),(300,73450582312183786861117594),(301,7859263338288086687922),(317,123617129618052973334986786),(321,129206509232294),(323,114859759342597481028821024),(324,1117019716348993711),(342,1139513522210095258),(350,34714856596867558451432918659371981353399330701346),(370,9298023808193931911324),(377,37783396492986990186684445),(391,1282437145588709876344517400990511179273355296),(392,1121523315976560841),(399,117269494144196338226946082),(400,12027736546106405347334),(406,8486475169637231820950),(415,37781330205425513064038426),(417,1094503917571219657),(419,13356040329),(423,8966167083895043580058),(424,15637741705),(426,12765628834750780792858),(427,1486246156383649867),(437,389322078170840864786407627032557641277526),(443,128108541313191),(450,138554371309709),(451,981870488190722141),(471,8265069165717538734161),(496,133055739773139),(504,4612122915974116933661),(510,9150404784419448447030),(513,1094503917571219669),(525,8412692696942356586638),(535,122408203798455938494070850),(551,123159866687693),(552,1067478470241165512),(554,792349635115766159610988683312),(560,133055739748507),(573,123315045737123898500644930),(581,1026942225773822109),(582,1139536064883155144),(588,1139536064882999453),(589,8412701696994047139994),(592,9298226489421435928732),(599,1026944424931295389),(603,14564114486),(608,194620672491619),(609,129204361674911),(611,15705358563),(612,16242229475),(613,16242262243),(625,13651113095330674655303),(633,1040455769877454919),(637,517249969341432039186687935647780430217282),(640,13282160193960348811304),(643,1711502556964552764),(644,136355079848104),(662,14610325769466728251436),(667,138554371817676),(668,138554371571884),(688,12987052816778052313120),(706,851283146058317978),(707,10847144907794660253719),(708,129206576603278),(709,13724936101522781667380),(710,13724936103172250435636),(711,14942313105852063088706),(714,1139544311555645621),(715,1135041812513849524),(716,120406858768467),(725,963870386419318807),(727,9298253512116429856951),(730,15638143161),(738,1117027413668823244),(739,16644882552),(743,136355885326525),(752,1751936541212688390),(753,13651153631026661179442),(754,1769950939722170374),(755,14315123789751604543522),(756,2312442300355490579888528234397714),(757,1823994135250616326),(758,3547423),(759,1842008533760098310),(760,15089887040847405711394),(761,3449143),(762,3481969),(763,3514655),(764,3547451),(765,37782916774058281973399612),(766,73450914556265487358607560),(767,1058448728514674830),(769,2028448957264014187371642338213922),(771,3514649),(772,3547417),(773,3416349),(774,3514653),(775,9150404751430072582169),(776,3121439),(779,101167352037427),(780,136354877866097),(781,14647165183078376472610),(782,3187043),(783,963869287847886934),(784,8966104026902922125513),(785,113811198918822),(786,3186983),(789,14647165200672710262850),(790,262473513392659557448776220706),(793,14315123807345938333762),(794,1382641371768307718),(795,1950089428668301334),(796,2892087),(798,1896046233139855382),(800,3547447),(801,3383611),(802,3416379),(803,3039547),(805,13872496542762679066649),(806,133056746512539),(812,3547457),(815,3579060201952221806617),(816,309521584070549411513952895005),(817,9298276039463033012434),(818,15052993570294320398402),(819,37783211944479808718872593),(821,932333094467453073),(822,1058472920455184591),(823,11585118278274758623261),(824,32040223946947669793529928),(825,2711851),(826,1040451924875935951),(828,3514715),(829,136355079987377),(830,284755528881373903497283764246),(831,3514711),(834,2842945),(835,1135036313882026186),(837,120410617757883),(839,102266997989527),(843,1035894441594331193),(844,3514721),(845,102816485294234),(847,11806208973589243494429),(848,12765561280206010277917),(852,9187573052624927908041),(854,1950094376806252576),(856,1917102),(857,13688047119174080364604),(858,3416435),(859,3449203),(865,12618009843415447429145),(868,136354474958935),(869,1896081970556502072),(872,86441553801710807428620317),(873,133605831188693),(875,3416445),(876,133605831123122),(880,9150625517433353994438),(884,74962366992199753001402566),(892,15436873824),(909,98967590600728),(931,1135026963334570077),(932,11678236702),(941,810742502202261534),(948,7708172377343631389729685710012442),(960,940940819941210074808477777952),(963,113813011087535),(965,1058448728716075162),(966,309521584070535900715809177632),(967,126456051654710),(968,1035927981598785678),(969,118211460325577),(970,13825916982),(973,29319808829438021958082586),(974,120410147831862),(997,837768498281513018),(1052,1008905284121591904),(1070,1135006073687965820),(1074,1094478076094898346),(1086,1094495120471548102),(1087,15436726385),(1088,66527970205753),(1089,125359158403281),(1090,113813011112078),(1091,1884334),(1092,3383583),(1093,2629919),(1094,1445673074652561430),(1095,117659422040150),(1096,1117019166458298457),(1097,11437373169657520209951),(1098,1292568831210160160),(1099,136354475147353),(1100,10551947470165694996502),(1101,2892063),(1102,1058472368484507790),(1103,1589806406348177440),(1104,1292568830941724704),(1105,136354878718041),(1106,15839617250),(1107,3449209),(1108,36573843362462369216593952),(1109,8264979067335235330075),(1110,1117015867454554321),(1111,126458199416918),(1112,1094503917638443206),(1113,4464580488031405129753),(1114,113810125045910),(1115,26599578134303431016497166),(1116,36574286124867380446691360),(1117,36574286124865180886564896),(1118,1589788262728384526),(1119,12986944725439260139551),(1120,126454441320478),(1121,136354475982937),(1122,29319845686888028321480733),(1123,8486484160886587252763),(1124,1058466873409683663),(1125,10604044318),(1126,843800),(1127,1058449279075868826),(1128,2892091),(1129,1035907085978312785),(1130,711647912471961630),(1131,15704965174),(1132,1035928531555958934),(1133,86441553801713007995387935),(1134,708131022280062442320593084447),(1135,1094495670428688586),(1136,12214255646),(1137,8412692695292820635790),(1138,1026937277300465809),(1139,702623118883528763),(1140,8670739917045080899614),(1141,15436562490),(1142,1884267),(1143,15436611648),(1144,10551947470165694996494),(1145,12987016787981636935697),(1146,124807925784691),(1147,120960977592518),(1149,1008911880251637793),(1150,1013423728900579470),(1151,1013406134097330321),(1152,968374535870169230),(1153,11437526296992653131814),(1154,1094498968695120022),(1155,11806479192865622130736),(1157,118211527385238),(1158,129758144102575),(1159,10551974489564368805902),(1160,102266998014131),(1161,2629947),(1162,8523422700980246069390),(1163,1044962122311065775),(1164,19647258394216945615552526),(1165,37782916796576829731733536),(1166,932341340871843994),(1167,12214255663),(1168,299616551934913576221182001177),(1169,2892097),(1170,1445708812874547232),(1171,29319845686869884500394006),(1172,3121473),(1173,15975443367817631907869),(1174,3383643),(1175,29319845736440270149648410),(1176,2842939),(1177,2580767),(1178,37783211917454912755327005),(1180,8412728729038447321295),(1181,1040449725382910154),(1182,1139531116141191322),(1183,8264857495984155508782),(1184,1026944424327389391),(1185,3383607),(1186,36574286084320138514333728),(1187,2629943),(1188,19647073926779507122053142),(1189,2810167),(1190,1292563883072208918),(1191,3449175),(1192,2810143),(1193,26599578080260235488083990),(1194,3383639),(1195,2547999),(1196,9150548936445525671993),(1197,1040432131183337622),(1198,9150593984536427307062),(1199,2892119),(1200,9150593972441799458873),(1201,113810192195738),(1202,113812004143263),(1203,932341891634380959),(1204,13825720350),(1205,113262583488576),(1206,13825998912),(1207,120960977592474),(1208,96218006151322),(1209,133606032556210),(1210,12617998514),(1211,309514329630138468605683433504),(1212,1058448728581857446),(1213,96217939001494),(1214,1062978718233223343),(1215,932341340804694166),(1216,12953026584),(1217,18136064257745605194104854),(1218,1094504467595583658),(1219,3416411),(1220,2842967),(1221,37783396492999085485940824),(1222,13960339654),(1223,120960977617103),(1224,15704768542),(1225,1044962120432017583),(1226,1040432130981970062),(1227,1040443126635159694),(1228,7896143326083057901743),(1229,126457662914590),(1230,128656686170142),(1231,1134992872366907451),(1232,8486340029205837258813),(1233,8929061886975671803965),(1234,129758144315567),(1235,19647110820264355939139598),(1236,8265123215508995563547),(1237,16309330130),(1238,102816149790879),(1239,113812004274351),(1240,1917031),(1241,869297544702107818),(1242,8265118739953760731278),(1243,15436529718),(1244,9150625517433354133702),(1245,1135030266030686301),(1246,129206173802669),(1247,138554371612844),(1248,123159598211216),(1249,3383667),(1250,3039553),(1251,37783211921949166198521888),(1252,3039543),(1253,113812742193233),(1254,102816753819802),(1255,19647258443769736931311642),(1256,963823652343128097),(1257,247613398103517356855681761286),(1258,13872496542212319518776),(1259,3121467),(1260,9298275992726473170974),(1262,9298167940976341516444),(1263,136343804387383),(1264,19647258443765338347929626),(1265,1044962122311000233),(1266,15772434587),(1267,1058466322848465038),(1268,15772434575),(1269,96216797241383),(1270,1058448728581857422),(1271,927808048926761015),(1273,7084261359569871495198),(1274,13651108582383788974135),(1275,9335079442422691348680),(1276,103915594293390),(1277,96218677321870),(1278,11585073225236054728730),(1279,9298248997517256466510),(1280,1058466323049865370),(1281,1693481561116835896),(1282,95667175825457),(1283,1035914782559445025),(1284,14020088508102268911676),(1285,9150449786876590481433),(1286,1035946125889749142),(1287,1013428127551529110),(1288,1094495120404332698),(1289,1040449725315760270),(1290,13960339611),(1291,1026944424931451080),(1292,7084252354570109820987),(1293,96768768606367),(1294,11437373169657520111647),(1295,8412710711340798976150),(1296,120410617782426),(1297,864790646137094288),(1298,1026944424662982860),(1299,1026942225236975816),(1300,1013431422864801934),(1301,1693488158186733624),(1302,129204361674894),(1303,932356186829086879),(1304,126456253759655),(1305,87971601793169),(1306,1094477526070509718),(1307,1094477526070542490),(1308,119311374598343),(1309,12987016787981636993041),(1310,1094495120471548054),(1311,123617277192009961460531234),(1312,1058466322915647686),(1313,765691111020175409),(1314,1292586425544015904),(1315,10551929440923711389721),(1316,1094498968359362743),(1317,133056142303399),(1318,2842911),(1319,127007620407462),(1320,14765744338),(1321,16926990841650492131688462),(1322,11806479192865420607517),(1323,29319698144468883111936022),(1324,27808651491856696322809878),(1325,134702725243050),(1326,1292586425275514912),(1327,29319698112917294823981070),(1328,10551803340134145040406),(1329,113813011087505),(1330,702640708921843736),(1331,1040449725517127830),(1332,12765709902292852490266),(1333,9335146991469098057834),(1334,1013413832088191132),(1335,32039412254177977467813894),(1337,936862535235395729),(1338,76171477315286115179520183),(1339,986376289995956366),(1340,76171255918323485374070991),(1341,1292563883072307222),(1342,29319698112917294823981078),(1343,26599578080272879938953242),(1344,1094503914618151066),(1346,86441553675605619815735313),(1347,103366643802266),(1348,27506309415048039130251290),(1349,9187568539678377894089),(1350,1094478076094881962),(1351,113813011087519),(1352,111612175573142),(1353,1058460275534569670),(1354,111611168940186),(1355,511805285337479959051515661745160391819330),(1356,1094503917571096746),(1357,7674741838959682371724),(1358,869290946491195534),(1359,8486475169637500305608),(1360,1697892797673570336),(1361,8670983144970466771151),(1362,29319845686869884500393998),(1364,8486331036855090659496),(1365,1040450275608510671),(1366,8670996655768945770638),(1367,10551929453568162258970),(1368,1135036313882042570),(1369,133606502392039),(1370,2515308503280075497729613917339700),(1371,824256049930616982),(1372,1044962122311065769),(1373,1121523315976364201),(1374,1121529913046130869),(1375,9298253517067185127626),(1376,940939013525403965817992208413),(1377,1418702609883824188),(1378,10738720918),(1379,4612172457219889520669),(1380,1121529913046163637),(1381,127008023118031),(1382,37782916774043986845630496),(1383,76171477315273469722001586),(1384,32040297801471359153487878),(1385,1040437628540108969),(1386,127000640020519),(1387,129207784571087),(1389,103371275130779929384542230),(1390,1040428282691272873),(1391,123616834470152191827386402),(1392,12765709898993713274909),(1394,1058466873409659034),(1395,120960977617099),(1396,5829873742162616893457),(1397,14020088505352482938909),(1398,990912328505090222),(1399,10551929440373620023313),(1400,9335079442422691332250),(1401,8412701705241055846598),(1402,1067482319471370445),(1403,136354476007629),(1404,11806461196059701379097),(1405,8929206035155875692742),(1406,623996742166823858302160109778),(1407,1094504467595583690),(1408,571996609764109550677930729494),(1409,1139544311555875029),(1410,1139544311555596466),(1411,129207382007962),(1412,129207382007965),(1413,8412701700842472407194),(1414,37783211944482009621430304),(1415,8412701699742960402574),(1416,113812742340767),(1417,14905428604010761609222),(1418,103916332564659),(1419,129207784669403),(1420,127008761258150),(1421,1139516821147566234),(1422,133053592027315),(1423,8929066404873313271962),(1424,1089973926376063130),(1425,1094498968359354550),(1426,103366643761309),(1427,129205234262173),(1430,96218408771726),(1431,1058452027854921882),(1432,69823731201489187250503822),(1433,8929264583050610270409),(1434,1094477526137757862),(1435,37782916796570231252451357),(1436,8560329705972183711912),(1437,1089973376687325334),(1438,1121523315238314134),(1439,1121521666105204940),(1440,1094498968963571890),(1441,8929215044004330766538),(1442,11806479192865622130720),(1443,129206509420686),(1444,11806479192865622065184),(1445,129206509420689),(1446,8966135553749580988598),(1447,1089973926376104090),(1448,10551785325185745502233),(1449,130306826453197),(1450,1040432681274695830),(1451,1094478076094898330),(1452,1121529911972421813),(1453,968388282986971311),(1454,73450729886136926427553966),(1456,1040455772025569454),(1457,37783396492999085485949016),(1458,14020088508101262188604),(1459,1044962122311327951),(1460,932333094467485841),(1461,29319845686869884500361230),(1462,11806208973588706598929),(1463,93696068076206599713513494),(1464,73148129640483477639520461),(1465,1103511116020621519),(1466,931027628072796158036596424736),(1467,87971601817742),(1468,10551929453568162258958),(1469,1008859097451601967),(1470,990912328505090250),(1471,138554371711148),(1472,1040455773166624934),(1473,120407261962382),(1476,12987052816778589241376),(1477,113808983597127),(1478,133055538471123),(1479,8523422700980582056135),(1480,8523413693780991590574),(1481,8929260061856581927062),(1482,111829918476942290041921591),(1483,129204025663563),(1484,1121519463323369616),(1485,1008927826593251472),(1486,11437499272096421175334),(1487,125908511481958),(1488,1044962121573064870),(1489,1445686270402904102),(1490,1067464173972308110),(1491,9298217483321558515866),(1492,9298217483319410770074),(1493,1040450275608436886),(1494,1089933788496666641),(1495,1026941125456511118),(1496,8929210537655118815386),(1497,126458401571015),(1498,129207784546474),(1499,12617969311018801094687),(1500,8264843975289668640829),(1501,1022423230701822124),(1502,837756402579406875),(1503,12987070831177165439005),(1504,1121530461661241528),(1505,8929021365024385925136),(1506,1089970077414260850),(1507,1026926829993599151),(1508,3039585),(1509,96768768688283),(1510,103366643761311),(1511,846779546095444138),(1512,864790096045736000),(1513,9298276039463032791218),(1514,1040455773099507878),(1515,1094503917571063974),(1516,1094503917638443174),(1517,102816753819818),(1518,101716571013289),(1519,76473487157030168680571050),(1520,121510666354899),(1521,1139539913509134509),(1522,842269349196808334),(1523,113256207884305),(1524,1116978476005138460),(1525,1117012560865607769),(1526,106115355115578),(1527,37782510941183411468107802),(1528,1135028616763613340),(1529,972895731106365598),(1530,1026944424327389329),(1531,711635268088307742),(1532,103366643826859),(1533,12987016787981905813536),(1534,711622071800832030),(1535,990912328639144093),(1536,136355079987368),(1537,8043492053604476100638),(1538,711654509541335070),(1539,8523233530552564129959),(1540,129207784562858),(1541,1121523315976249510),(1542,10603585566),(1543,1094503917570736158),(1544,74961924229792541808378024),(1546,76171477315281164491440278),(1547,6863017556719449718934),(1548,1058466322915647630),(1549,1013423729169260689),(1550,136355079921832),(1551,963883576465236046),(1552,10551803352778528759833),(1553,1053965465221275735),(1554,1089994262777110615),(1555,11812593830),(1556,8929061902373466046630),(1557,7121294485151041167390),(1558,1058472916629209118),(1559,711616573571579927),(1560,128104850071694),(1561,15772459234),(1562,1035945575932321934),(1563,4219253764885110406635521900691482),(1564,7084252339176946802713),(1565,11812593819),(1566,1117019716348870822),(1567,106113476067358),(1568,96218006151325),(1569,936862535235526801),(1570,711622069653323793),(1571,114852565094406981989916701),(1572,1135036313881641130),(1573,1116991675178483832),(1574,1058472370632253582),(1575,846818694760842776950768074774),(1576,846824135148410040490903928854),(1577,8929093414924862767200),(1578,9298249001915302977622),(1579,1058449279075877039),(1580,1026926830597660840),(1581,106115422920882),(1582,76171477315281164759933111),(1583,5111781311830583955540573393682601),(1584,13651113095330339184727),(1585,8412728729038313152669),(1586,124806650757288),(1587,8412557571359201657000),(1588,1135040155125457008),(1589,8929206002164486258781),(1590,111613048217770),(1591,7121289991997915218081),(1592,5111754073522684053995493568864398),(1593,1099011914909573335),(1594,129207314825403),(1595,68915671624569631903293594),(1596,103367622207080622914215958),(1597,1040432130981970075),(1598,9298262511619103187123),(1600,68613513974664914764382374),(1601,1135036313881682090),(1602,1040432681274720431),(1603,13960339627),(1604,1040418382992457758),(1605,8671010152272834715817),(1606,11437499272096421175318),(1607,8375664084311025746090),(1608,1121521114201645228),(1609,133605361377451),(1610,76171477315255875388407976),(1611,623995229164649726271867469996),(1612,15705358383),(1613,96768767647783),(1614,117651435413527),(1615,1008885483583037465),(1616,139103993290895),(1617,623995230714212259459847610546),(1618,11806425149670160719904),(1619,1008859097451470879),(1620,11806208974138932191257),(1622,1008911876089978911),(1624,56826413437437686773571754),(1625,1094480824873967789),(1630,1135036313881764015),(1631,14362001455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533055,get4 s2533055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87415582b30489 0x208c4ac8c550ace 0x69c06688150bb2 0x53441282030f86) (w 0x1e9c4e188890fba 0x14f440d84c51042 0x16742ae40cd82a2 0xecc4e94203895a)) (q (w 0x1f42bf82030762 0x53c2b58567001a 0x1fd41128c8d173a 0x250c0a68771102e) (w 0x175440a85b91386 0x187a006c5d31046 0x87415582d905aa 0xdac0af81671206))) (q (q (w 0x1a6400687c3034e 0x195432b88a70bea 0x25644e882f10ca6 0x17542e988151046) (w 0x206c2628821019a 0x20744a188890a7a 0x54406387a70f12 0xaf42e0400d8fba)) (q (w 0x194432986d7114e 0x88415582b305d6 0x31542b28567043a 0x5343b887f51042) (w 0x1504006407d904a 0x274440a400d8a76 0x193c22a87dc818f 0x2d240638825001a)))) (q (q (q (w 0x2094006864f0fba 0xabc0648736818f 0x274417782b30592 0x3362a08789034e) (w 0x9820a6c16b043d 0x87434183ed0152 0x190415585f10b7a 0xb1c27f854f09fa)) (q (w 0x169c35d82b30586 0x1f417582f10b4a 0x31540a687a712b2 0x33440a85d91046) (w 0x1e2440084c5034e 0x14f42a0853f1036 0x5443ee8771102e 0x3436a86c50c9e))) (q (q (w 0x207406387c3104a 0x193c0b987dc80fb 0x208c2ea8815001a 0x3629d807d0ba6) (w 0x16403ec1a903dd 0x1bcc0fa853f1002 0x340fe87890412 0x3fa006c81d0fba)) (q (w 0x18940b140a980aa 0x3364f4807c818f 0x2002006c53b0019 0x11cc255414d8a7e) (w 0x14ec066881c829f 0x78c6418200819b 0x206c066820f187a 0x342eb85db0a7a))))) (q (q (q (q (w 0x33602f81ee801b 0x8040a681518352 0x5ce5e48566829b 0x7f629f82831001) (w 0x7f427681e7168d 0x534006853f1002 0x3644788af0402 0x5360b582770c2d)) (q (w 0x207a0fec0c31465 0xd941cf400d801a 0x80e17d8c6e8403 0x14b210fc1671815) (w 0xd6c28f42218c36 0x15e436c83de848b 0xb0e0af8264857b 0xb1e2e1850f08b5))) (q (q (w 0xdae36b89870ed1 0xdce18b848316e1 0x3e6152893301f1 0x260a0a7c3b5029d) (w 0x17821f9c15f011a 0x11cc49344458136 0xfac2c64455817e 0x120e31285e687d7)) (q (w 0x27f2249c6a50981 0xe7a253c64f0c86 0x111227ec8851736 0xb043334445812a) (w 0x143e30e84c089ff 0x13042b383eb0ad5 0x179c2f8861d0d82 0x27a40138b0e87d7)))) (q (q (q (w 0x72c28f451d8a46 0x23444c45298382 0xf40c989948a5b 0x156e0c78ab88a5f) (w 0x162a2aec2311609 0xfbe2d285a907de 0x14a22bfc1651851 0x2914542458b804a)) (q (w 0x26c442f458d88e6 0x18d4116459d91da 0x15a61e98568845b 0x2c922cfc8bd0959) (w 0xdc42e145ad834a 0x7de13c81f70b1e 0xc1e183830b0831 0x7642ddc1f1001d))) (q (q (w 0x7660fa803d02be 0x1fe0a5807f0459 0x9f40a5c20505e1 0x1d8460788c0840b) (w 0x29ec557422d9322 0x17c4fd45f1813a 0x185e23985c08beb 0x266a29ac5350a3d)) (q (w 0x17fa30dc99d181e 0x14ec418461f82be 0x151429d880a8c4b 0x8b45b187628c53) (w 0xeac37e462f8ec2 0x201a318cbe70de2 0x21ca31ac54d0a96 0x12ac25483b50866)))))) (q (q (q (q (q (w 0x196e28284f48cab 0x7ba32ec4730cf9 0x1a0e0cc8667841a 0x183e4ef860f0e15) (w 0x1aae4ef8a0b0e1d 0x1abe20680dd185d 0x1c4c35ec5450e3d 0x1b1e02580f68d7f)) (q (w 0x14c412246f38122 0x1b4423a8a44848b 0xb6416a88388da3 0xc8633483208e2b) (w 0x362334c5410fd5 0x26ac42a4753863a 0x1dc62a0880a8ed3 0xa0437547898a9a))) (q (q (w 0xda428f47a78e02 0x205660187668fbb 0x20663a082c910e9 0x193c15281d705dd) (w 0x75e30988890c8a 0x30a240dcc890eb9 0x77c19f483982d2 0x2fc0eb88f103ba)) (q (w 0x133c2d1488f8576 0x2743d444cf89a6 0xdc40df45a39026 0x18f20dfc5bd0b82) (w 0x249a1b8c61503b6 0x319c15645bd874a 0x93c0ae42ad82ba 0x221c26286b0849f)))) (q (q (q (w 0x204e23988748c7b 0x39a457c0bf0f3d 0x19dc1db48f98076 0xfa419984710c56) (w 0xc1c20a84170952 0x229c4a78691099e 0x226453e86151112 0x16a21dbc0bf0866)) (q (w 0x1d6a1f4c2810866 0x203a315c2d705a6 0x15aa33bc7a50502 0x180a484c22507a6) (w 0x180e3bc884f0ffa 0x24de4378473105d 0x25660af808d04c5 0x1cca060c0c10bd5))) (q (q (w 0x7040ae49b1821a 0x43408b86e48383 0x55c0ad821893a3 0x274457486e693b7) (w 0x27c626c815c93a3 0x1b42505c1090e75 0x45c2c646d1821a 0x1c8409587ea8b1b)) (q (w 0x464089870e9467 0x29ee08c8bfc94e3 0x3014089810d0e09 0x2a16428815c9507) (w 0x1bce37983ab14b9 0x2a9e3898443101d 0x1f52415c82b02b9 0x4a43724ab98886))))) (q (q (q (q (w 0x2bfa091c1230e0a 0x21ea56cca99038e 0x1c32571c7270886 0x11fc3a04ab99572) (w 0x10d44124ae990ea 0x85454248258e4e 0x2c9608b8c44960b 0x2c9437381130dc5)) (q (w 0x99e1338c3c964b 0x2ca6390811f0e81 0x39407584090115 0x11cc52288988813) (w 0x2cae0528270948b 0x11b40e983a515d9 0x2b6c5234aed8f12 0x255434e85ed0122))) (q (q (w 0x2bb460684ad0d22 0x44c6064adb88da 0x279c3584adb95b6 0x25540e98417063a) (w 0x3dc01e84a90d22 0x12a434e85ed0122 0x2bb6606878915b6 0x44c2ed862f0ec9)) (q (w 0x21d2317cadb15da 0x1bce08988110de6 0x18bc56dc54110e9 0x1f0452288028c5f) (w 0x114318859e948b 0x1bcc2a68a44808b 0x24421a81130c5e 0x1f442c683b68b3f)))) (q (q (q (w 0x150443a88731062 0x44c317859f0712 0x175c2ed8091086a 0x1ec4a88898876f) (w 0x167e2628a748b1b 0x2aa2317c2cd0341 0x1ac411a859f1946 0x1bce1db81d30bb6)) (q (w 0x29d626a8c671655 0x29d4576c0d3165d 0xa445768c6494eb 0x1e243588a7914ea) (w 0x1bcc1db840d03a6 0x20c432e8870876f 0x1bcc1db854110ea 0x175c04884350226))) (q (q (w 0x5a40528272876f 0x11ac2b88ab08cbb 0x197444346f388d2 0xedc14a81d3081a) (w 0x24141368b40876f 0x26ac2628c3d15fa 0x16f450a465d87ba 0x2cc0b78273011a)) (q (w 0x9565b982548b7b 0x15dc1348a1f1429 0x197423685bd04aa 0xd8c4648a110bb6) (w 0x2aaa12ac3dd1356 0x263a2dec32915e6 0x197626386630da6 0x26ac12a85db0b7a))))))) (q (q (q (q (q (q (w 0x26fc28f425587ba 0x28446498a15120b 0x176c2de865d06c6 0xf744d5825502aa) (w 0x44c0e98789001a 0x11cc52c4255876e 0x16f6415885d0f96 0x2ae4571845517d5)) (q (w 0x20445538a4488ab 0x307431e8b668cbb 0x74c5548329131a 0x13d460e898c8f97) (w 0x15c4211485d8652 0xe8c4e089e9115a 0x1c024c7c367131a 0x110c5f58897029e))) (q (q (w 0x221a4d5c4a315c6 0x74c3e5826d10ba 0x176c1db8789001a 0x74417d806a8f97) (w 0x16f429b8017042a 0xde4015801f077e 0xe8c1d0835306ce 0x26e421341d180a6)) (q (w 0xca45cf8571042b 0x5bc1dfc4dd14ce 0x1f2c13882730bb6 0x1e241db81d3001a) (w 0x14de0e986b082df 0x3b44d589bb0951 0x222420584070d22 0x108407b831b0aee)))) (q (q (q (w 0x263450a803d0646 0x23408984a30b12 0xf44dd8b6a8817 0x22c24e888501de) (w 0x102c1d289c10792 0x68c29a851f039e 0x128c42e84c706ce 0x68e26a808d0226)) (q (w 0x14c01a834700d5 0x2f4c64b81a303a2 0x44c046826904d6 0xbd417f83010522) (w 0x131446c41a3852e 0xefc44341d1982a 0x68c14b853703a2 0x1e240b783b7001a))) (q (q (w 0x22f20b7c1d304aa 0x108456741a3807a 0xd9c2c483a31382 0x55c31e804c83a3) (w 0xca444342558bb6 0x128c0e98255131e 0x342ed816f0f12 0x284c443416f876e)) (q (w 0x74c1b3816f00a6 0x14dc1db800d0f12 0x9561488c9682df 0x249c03581d10c61) (w 0x34c00d80211376 0x60c17d82cf0166 0x2d744ba8a8102ae 0x342ed859f1552))))) (q (q (q (q (w 0x95459a8271011a 0x60e11a84a30c5e 0x176c0268cb318c9 0x317a0e8c23518b6) (w 0x316c0e882950bb6 0x74c0b782350306 0x29720b7c3b70226 0xf41d280f708aa)) (q (w 0x60e1b38a131276 0x8520e8c0cb08c9 0x12b210ac329173e 0x60c1d289e70346) (w 0x2d2c0228329131a 0x15043c488970652 0x2cca022c1130946 0x26e43708c1d0cea))) (q (q (w 0x13741948b9f16ce 0x74c02286b08307 0xd8c3434045811a 0x74c02288868347) (w 0x1162ed83b7001a 0x290441880bf17dd 0xf2c21383f9115a 0x1f4444b8a670652)) (q (w 0x128c2a0878910ea 0x176c1db800d0226 0x137410a4045808a 0x74c02286b0842b) (w 0x20e2022c1d3110e 0xb2c5fc434782ae 0x2ea21dfc22f1366 0x13ba205cb2f18ca)))) (q (q (q (w 0x84205445589ae 0xefc1b381ab1426 0x1e2400681830996 0x1140b783b70bb6) (w 0x24ea1dfc1d3110e 0x132c1b381ab120a 0x5540b487891702 0x11960e988868817)) (q (w 0xefc1db800d0816 0x109a022c16f008a 0x1504439416f8652 0xefe0d58522876f) (w 0x112205c32911c5 0x99c5e940458bae 0x1160228c0c84cf 0x6860d084c718b9))) (q (q (w 0x1c8220fc41f1471 0x151c38f44ef8a82 0x11602284ee8a6b 0x2292171c2e30609) (w 0xb7416f8c6513e2 0x55410b82e285bb 0x10d440f421782ae 0x282441842df8e42)) (q (w 0x16f6611881c85c7 0x1cda317c0c312c5 0x20c233ac705086a 0x1ff43bc8871061e) (w 0x1b8665f854d0a82 0x1cde07f805d0f11 0x11409887cb8186 0x5740148ad89073)))))) (q (q (q (q (q (w 0x22944f484d91202 0x9c4139823102d2 0x24aa42ec4c50142 0xaf4418869d043a) (w 0x1bf40d1847f0caa 0x1e2443a87d10e82 0x131442e800d0a82 0x20e409185db008a)) (q (w 0x195602e85888347 0x1ac40e981a3110d 0x162c07f41a383a6 0xb7418280c30432) (w 0x1140e986b10262 0x1bf210cc1a3068e 0x1f443a08c6909fe 0xb761db854110ea))) (q (q (w 0x149459b44ff8bb6 0x13b419488a50c62 0x230c0508273084e 0x10ac5718be91572) (w 0x68c2ed84a309fe 0x1ac410c8123008a 0x68e0e9888703a6 0xaf210cc13503f9)) (q (w 0x40407f826d01a2 0x131442e8c3d009e 0x20e60278b8289ff 0x86410b84ff0a6d) (w 0x176c0d18045026a 0x5e60278178842f 0x85e0e98217110d 0x86602282190345)))) (q (q (q (w 0x1b8227fc5411651 0x26ec46184ff0a8e 0x13fe09a88390946 0x1b8602780a10201) (w 0x176c370854b09fd 0x11409a8219042e 0x17448a41a38346 0x86618081a2842f)) (q (w 0xa5c0e9863d04cd 0x99e23281a3052a 0x1ac038834d002d 0xd360508ac48603) (w 0xd3446187cb05b9 0x68c14b80450946 0x2c1210cc21904ce 0x3fc00d83010a82))) (q (q (w 0xa5410c8135009e 0x68e0d180450522 0xe120c8c19106a1 0x74c0ff41cf839e) (w 0x86626b834e83ff 0x2f1a133c25d0d5d 0x4bc0fe42919092 0x7f61178258825f)) (q (w 0x2a5a110c4d10441 0x13142b94259899e 0xa5e0d586b0852b 0x74c0d182fb055e) (w 0xb7602281a3019e 0x11416e80cf0e6d 0x11d437240458346 0x71c0ae41a38dea))))) (q (q (q (q (w 0xb7605c879a838f 0x20fa022c5d70089 0x6dc150434d8a82 0x1774022834c836f) (w 0x1f1423c8730808b 0xd4608786e4869f 0x312a1c2ca650e0d 0x2f12268c2cd0596)) (q (w 0xd4227fc2cd0596 0x31221a8c385020e 0x10e438f46af839a 0x5944bc4737903a) (w 0x21260b58c3c8f37 0x1f0e3e184330f8d 0x21fc43085491015 0xb340d38c4890bb))) (q (q (w 0x21bc2a1886690ff 0x21ac2a18862915b 0x24ae29e8a84917b 0x274437b8a0b0ead) (w 0x25e602f8c4c92c7 0x1cea4c7c4730951 0x55c2bf49ab820e 0x2e040c281828aff)) (q (w 0x2d4151418396ce 0x14fc32e49b38582 0x27c629f88048cbb 0x2fc53e465d8cba) (w 0x20fc44b88310c62 0x19764b4865d0fa2 0x311a504c1070e49 0x15144034a0b88f2)))) (q (q (q (w 0x23064608760900f 0xe14394811b0dcd 0x64c150435186a2 0x207c219883e870b) (w 0x1f0c3ea4a1f90e6 0x116022800e948b 0x80a52cc1171475 0x320c1824203834a)) (q (w 0x80c2ce887f034e 0x80e2eb80450992 0xbfc17a8c570b39 0x3252101c0450406) (w 0x5944ba82cb059a 0x21fe2eb8235166a 0x21fc17a81a104a9 0x11410185d7046a))) (q (q (w 0x8fc1178bc68343 0x32c2101c16b04de 0xbfc17a8bbb0332 0x68414484d50406) (w 0x6a464141a1808a 0x1142eb84c90b3a 0x8c449582908407 0x217212ac20f0416)) (q (w 0x24142c44291989a 0x78c42e887f86ce 0x167412a826f03ce 0x1142eb820b0406) (w 0x16740a8885c83c7 0x78e02281e302a3 0x1f20a8c1510089 0x14ec436420380a2)))))))) (q (q (q (q (q (q (q (w 0xe0c234865c84ab 0x39428f89630a72 0xa0c00c8021004a 0x175c51684c30352) (w 0xc0c04681a10bba 0x93417c82130416 0x13545e382310996 0xa24137823f16aa)) (q (w 0x3960f1804502d6 0x5420d0c53f10e5 0x1b2a0a8c0e505fe 0x32c20441e389be) (w 0x714180424d8072 0xbfc11f41c583de 0x116072804502a2 0x20f2072c25510e5))) (q (q (w 0x29ec3a741518a76 0x4a437742f994e2 0x1ef4095870c85ff 0x131c0fe804c8813) (w 0x177a32ec2351502 0x26fa365c0450946 0x7bc28f839f0396 0x24160d4836700be)) (q (w 0x24ae15782d90559 0xab6495819f0559 0x24ae191893d0635 0x24f606780c90e51) (w 0x1c3a2c4c0530b11 0x47c38742ff85fe 0x1d3a52ec0c30e66 0xa442ce49b19362)))) (q (q (q (w 0x1674604885c8523 0x14c403383c894cb 0x7bc1cf8885005a 0x6a41b3851f00be) (w 0x88a033c59d10ba 0x128c03342238352 0x29d61ec857680cf 0x1a5432c88a716e9)) (q (w 0x15544544a858d3a 0x22a654284ad0ab2 0x228c29e87e70d2e 0x1ca234bc4a3008a) (w 0x228e4d881250232 0x114082897105f1 0x1c124d8c697110e 0x297406181250256))) (q (q (w 0x11434b89b105f2 0x221c03386ca8d2f 0x8c41ec8a6a80cf 0x14cc264831b02ba) (w 0x148c2fa88850a62 0x23b442e82910a3e 0xa401080270b3a 0x1a5c42888870d96)) (q (w 0x16c480406780ce 0x19e03385c68523 0x1fa234bc1f51795 0x326400746cb8a86) (w 0xc541fc832c9363 0x150c3af432d87c6 0x1b2e36587e694bb 0x7ba31ac635001d))))) (q (q (q (q (w 0x2832535c9e91906 0xa2c0a5432d865a 0x1f362a587cc8297 0x29aa480c05d1201) (w 0x15f45864a0d8352 0x2a162a587e694d7 0x29aa403c80710bd 0x2344152485f8582)) (q (w 0x150c2a4880891a3 0x29743ae4807900e 0xa4010806494bb 0x4b409586e2952f) (w 0x2b3e369849c9553 0x30ca56cc1110e25 0x34445a4ae389aa 0x2bce0d282b095db))) (q (q (w 0x2ec22c9c59314e9 0x3444b74a7581a6 0xc5c1be8b4292df 0x2c161b28b7c86fb) (w 0x11a222ac4551371 0xf5c4a049b9952a 0xd1e2ad8346952b 0x27f22adc9c50ac9)) (q (w 0xd9453a4b0d8166 0x27f4323856a94eb 0x99e13385aa8c8f 0x1b4c3318a271561) (w 0x289e09086e28b57 0x2cae08e81270dc9 0x1c82513ca270e09 0x271a597c6fd024e)))) (q (q (q (w 0x2c1a5a1c2c90afa 0x2e3c43e4b0781a2 0x2d1e0af8b9c90fb 0x108a5a5c1a50f21) (w 0x214418d43418682 0x2d7e4f480fe96bb 0x289a568c30d15a1 0x1aac3d04a279656)) (q (w 0x20441aa88369657 0x8741c2435590de 0x21a629f8868870b 0xb8c4174b6b8c52) (w 0x1b5c4c3835508b2 0x45408586e485c7 0x1b9605f845886ab 0x1d5a5b8c899149a))) (q (q (w 0x2c965928719193e 0x1c5a5b9c1130e41 0x1d3a5bac7550226 0x41e399870f020e) (w 0x127a5bec1110e09 0x2acc26283830da6 0x2e0e1468712893f 0x2e16654808f1119)) (q (w 0x2e1e18983150939 0x2aa438c81270ded 0x15162a287e89553 0x2b3a3f3c5490fcd) (w 0x2b3e55984c50706 0x1b8a3f3c7e70fb5 0x2dac40446e38222 0x20fa5cdc629171f)))))) (q (q (q (q (q (w 0xd4c2fd4a339466 0x1b4c3318ab10796 0x217455984c50a4a 0x1f6c15d85fb88da) (w 0x14fc15d87ea8cc7 0x17ee5cd86630bf6 0x17ea331cacf10b9 0x17ee5cd86630bba)) (q (w 0x198e418853f1005 0x136425745fb8bf6 0x2acc354849f159e 0x17ee42e85fb1736) (w 0x1aa643a853f1021 0x14fc43a45fb8bf6 0x2df60858b7c9763 0x13540ac84d71671))) (q (q (w 0x1cec085875682b3 0x1d5a451c8a30fc2 0xbe617c87e1194e 0x2aca4a6c94d01e5) (w 0x17ec5cd885d0b96 0x2aa417f87e08bf7 0x13141938b6085ff 0x239e47387ea9553)) (q (w 0x3a4f8c9f1107d 0x47439449939326 0x41e0838b7d0e0e 0x127e5cd849f10b9) (w 0x2b8639a8ae10ea1 0x2d5a5ddc54d001d 0x1f1a432c865004e 0x59c32d44098812)))) (q (q (q (w 0x21940708af28cb7 0x14fc3e84af3846a 0x17ee2fd8b578f82 0x2f3a062c0c512e1) (w 0x2f2617681f50566 0xac4579857117e5 0x3142d680e11752 0x125c5718a25096a)) (q (w 0x3165cd81a7093e 0x3861c1837b12f9 0xdee1fd8401153d 0x2e1c56780e1093a) (w 0x3162fd8b9b018a 0x13140ac8aa90b55 0x16ae047872082b3 0x2e6c062815910b9))) (q (q (w 0x167c064865c818b 0x17ec5cd849f018a 0x38431a40c58bb2 0x2b3c1bd849d0bf6) (w 0x3160628b871736 0x1b9a070c1130e19 0xbc20acc7290242 0x2acc5cd437b9792)) (q (w 0x31642e80c50b96 0x203a0acc35502b1 0x275c337435593fe 0x318c599449d9416) (w 0xe2c552449f895e 0xe3c25543918722 0x24b42f6869101ea 0xe461c8845b0d1a))))) (q (q (q (q (w 0x9d413b821d139d 0x1c8a2cfc16b16aa 0x17b407945fb8122 0x19760f7800e8c6b) (w 0x99e06e82670e95 0x260a4e7c1330e65 0x254420c49d78582 0x27fe49886a092a3)) (q (w 0x282e309898708b1 0x204440183d315c1 0x31b429148019002 0xd6449d4aa5834e) (w 0x127e243849e9553 0x7d4559c23f001d 0x3d2567c2ef194a 0x2b8605a8b6d1116))) (q (q (w 0x1c8a579cc251041 0x2db643b8b338886 0x3d25c3c2090dfd 0x61c2bf4bc9816a) (w 0xe761ce880c8aff 0x1d61fa807513a5 0x4bc37f81290e45 0x274e29f887087eb)) (q (w 0x47c3914be7901a 0x1c8a1fac3f50e86 0xfd61fa87630226 0xfd45f4c5dd1081) (w 0x216067808487eb 0x147a5f5c0bf1065 0x7340774bef8702 0x1d0a077c539039e)))) (q (q (q (w 0x49c37f811d025e 0x1fb439181110ec6 0x69c4fd41cf87ea 0x2fe62ea884087eb) (w 0x2ff630a85f31439 0x319c0f6858b03e5 0x273a2c5c1a504da 0x273e23987e108f2)) (q (w 0x6945f289fb02b9 0x301603483c89807 0x17c2604c2e503dd 0x252c20b4c0b844a) (w 0x304e1e9845c981f 0x30d2526ca4d08b9 0x1c820d6c1ad00be 0x8943e84c1d84fe))) (q (q (w 0x30960f9800e9847 0x30a638780930f41 0x3a595c60f1655 0x17fc0074c2f922e) (w 0x2fc52688f09867 0x311606782ac986b 0x802623c3d308b1 0x26a45c2420180ba)) (q (w 0x26a63f087ab0e32 0x312604781111291 0xdea5c2c1111709 0x824177437b834e) (w 0x19de33b87da98ab 0x65e1ab8673032d 0x1b9422e81b306da 0x17e433c82a70546))))))) (q (q (q (q (q (q (w 0x2fc2b586bb0d72 0x2e6c262885c8367 0xdae23c836a86af 0x291a333c19d0ccd) (w 0x2dc5a846738222 0x2d461bd800e948f 0x3d224bc49711f1 0x82c5e748a19142)) (q (w 0x29020ccc199059a 0x12aa166c31b064a 0x11d422d48f9876a 0x170c286845a9483) (w 0x32342d08b948a1b 0x1a34320809d176e 0xf4c34486b7129e 0x316e31e8b608d13))) (q (q (w 0x317621684310cc9 0x10d4256895f00f5 0x290605c8a4098bf 0x86a022c5db0089) (w 0x31be61381f300a2 0x22341764c7f834a 0x325608887209907 0x325e3ea82810f79)) (q (w 0x1edc3b181cf16f1 0x20c405f87d0993f 0x329e53887e09947 0x2c7e04281ab163d) (w 0x32324d9c9331365 0x32ae20b8ca99296 0x2d12657c4390126 0x317a658cc8d128e)))) (q (q (q (w 0x1f1c38687d30126 0xd241e44cb38f8a 0x32de1c98416996b 0xf465cc9151041) (w 0x27465c4cbb811a 0x148a65cc855011a 0x1c8a65fc3670352 0x243c3914c219842)) (q (w 0xd8c28e4cc18ec6 0x330e29d886a8a3b 0x3316431853d10e1 0x331e13f808f134d) (w 0x3f264fc061193d 0x2f32664c27f0222 0x25445bc4bcd8356 0x27742354ccb813a))) (q (q (w 0x17c42e49dd88d2 0x31f418b8538999b 0x132c20f85b70a3e 0x333410f865b0a0a) (w 0x694134823502aa 0x31fa134c05f004a 0x9b45438c270392 0x9a6022802104d2)) (q (w 0x1d7441d81130e39 0x31f60888ca69077 0x26d25f7c37917dd 0x20fa25cc3a10972) (w 0xd45cc4c7f85be 0xb9415740398072 0x64407f814500de 0x135c63b406f819e))))) (q (q (q (q (w 0x1ba5ccc19f019e 0xb41ca8b99008a 0x5740cf85d90072 0x13c455d84d7188a) (w 0x17407f859d09ee 0x132c067826d045e 0x3a01ccb9b046a 0x26f44df406f8a82)) (q (w 0x19541b385d30a3e 0x6ac03787970f12 0x9b401c84c3179a 0x1fac40c82ee8073) (w 0xf1e5f783c6833f 0x7ca27bc8150ead 0x174c13681a504d2 0x1e5e5dc87e084d3))) (q (q (w 0xebe31883af107d 0x9a4318c789001d 0x2e661348296937b 0x2ee606980c91375) (w 0x57401081cd055d 0x132427385050746 0x1ac41b3851f077e 0x8bc11a84d71732)) (q (w 0x2920e6c269137a 0xefc26484f50652 0x26f4136823506ce 0x9a435881cd0072) (w 0x284c1b384ca8073 0x27945d441cd9702 0xd601a8300845f 0x572134c67d1061)))) (q (q (q (w 0x2f52180c181139a 0x24c20b44d782d6 0x26524e6c435137b 0x2844bc8b998352) (w 0x30ec48e4ba980c2 0x2a5a622c1350426 0xe82653c027132a 0x29821bcc3a306f2)) (q (w 0x4d433549b39366 0x1b942b186168cd7 0xdde27583768ac7 0xac2139c03904e5) (w 0x3a275cc87142a 0x1dc400746178a8e 0x1a5c007477182d6 0x22243278ca505de))) (q (q (w 0x1cd43a8810b01e6 0xac405980c9019e 0x23402287db046a 0x2b6656c87508d2f) (w 0x25123b8c77110b9 0x6ac5cd49458872 0x28d44ba82b30d2e 0x1a5e11a880b0ee2)) (q (w 0x249a14bc1a5052d 0x1fc42ea87e108ea 0x1ccc079861306d6 0x1ba3b8c74f0fbe) (w 0x8d4158802103e6 0xbb44468760946b 0x34c0838771146a 0xac405980c9019e)))))) (q (q (q (q (q (w 0xacc59a8277052e 0x8d427583a510ca 0xe1c2554297811a 0xf040078b7b194a) (w 0xbbc0fa8a431876 0x193c0108027074a 0x11d4255488d8d22 0x1a643b385d50eae)) (q (w 0xdae328865706d6 0x7d451acc3b001d 0x1d541b582ef194a 0x22240798761127a) (w 0xacc11a8107111a 0x32405983a510ca 0x1bba1b5c0d3019e 0x1dc408488a30782))) (q (q (w 0x34c1b5874f0e66 0xacc05980c9019e 0x8d427583a510ca 0x1084524436b811a) (w 0x13ae1d18065098e 0x15d40fe84db02b9 0xe8c275816909da 0x2a040e180230056)) (q (w 0x8d414b836b146e 0x31944b9416990ca 0x8d451b81c30602 0x16ba0e1c2510302) (w 0x7f611a85750b92 0x13b463281b91461 0xa401083a303fa 0x9c40c082510386)))) (q (q (q (w 0x8d4432816904ea 0x6065388cac82d3 0x5a602281690d2d 0x1bfa0e1c15b17bd) (w 0x10cc25441fd98aa 0x946139826e846b 0x9be18a83d715e1 0x1bba0e3c4d9038d)) (q (w 0x564399874f0212 0x5661c48b6a8213 0xdf2139c13d092d 0x44466342758706) (w 0xd60aa8034852f 0x18b2137c31904dd 0x42c57041498292 0xc661428cae8603))) (q (q (w 0x9321b5c021194d 0x33c601424d82b6 0x7160aa81c486fb 0x19a0fbc2e903ed) (w 0x16c1be44978b36 0x71610681c486fb 0x1040fd889501e9 0x1366142872683f7)) (q (w 0x3a275c5db10d9 0xb5463245af92ce 0x27cc3a545c985b2 0x1a5e49182348c5b) (w 0x28723b8c9471205 0xa1445c41d983b2 0x2214228839e90cb 0x223605c873a88a3))))) (q (q (q (q (w 0xdda44ac3d30d41 0x149c59b4345868a 0x149e010803486ef 0x1c62347c68f0aed) (w 0xe4245cca831356 0x14e445240b7816e 0x25ce0478712927b 0x26ae38b808f0f51)) (q (w 0x27ce386828d0fa9 0x2b72518c2db0b59 0x3a4f1c9e30316 0x25dc3a746838d06) (w 0x290e3aa874d0ece 0x1d4440180bf0f81 0x18e23a80628ea3 0x1d92524c17f156d))) (q (q (w 0x325c3cf4a718c5a 0x1fac14088729503 0xa045a24ab78f6a 0x1d8410486e695c3) (w 0x290e5218af18e9e 0x1f5a59ac4731021 0x267e4cf87310592 0x12aa401cb351005)) (q (w 0xf8423546398c72 0xaec05543e188d2 0x14640e385228157 0x1fa429d87ea838f) (w 0x234646884aa966b 0x89422e8931054d 0x13b4291493187a6 0xa401384c30f22)))) (q (q (q (w 0x40407f8ba91622 0x252c20c4b6b80c2 0x72c10d494b84ca 0x2f7e03089fb0a3e) (w 0x2f7c0ce8a490435 0x114030810100d2 0x300e2eb887497bf 0x21d462ac53d10cd)) (q (w 0x1e440508bde992f 0x9c32a836712f2 0x2174030859d1876 0x31ac43c4bdf910e) (w 0x1fac1d587da98d7 0x31be0d48c6e994f 0x12a425683a908f5 0xa840d881488753))) (q (q (w 0x1c1c14687648363 0x834108875a995b 0xbe41678a828eb7 0x2b744cd42cf8eae) (w 0x74c4f688e900b2 0x59c52e48e9853a 0x18ac169875b11d2 0x7c402c899c9337)) (q (w 0x18ac3ad88e91336 0xb3c2ee810705a6 0xb3c5938990859f 0x41c5418c3e859f) (w 0x89424e42cf859e 0x1f4429d87ce85a7 0x18ae01082ae893b 0x1ea23adca0b01e5))))))))) (q (q (q (q (q (q (q (q (w 0x42c3a048af915e 0x2b643ed48e98ec2 0x26760d0880e9337 0x253c20b838d117d) (w 0x22fe44486910c2a 0xf4c03d89890d41 0x1c64092870e8d43 0x47439d41258e0a)) (q (w 0x1eac2f887569417 0x2b6623688f894bb 0x1ef261fc0610f21 0x98c30fc03d0c3e) (w 0x17b4320890f1132 0x12b42aa85a8995f 0x2cac657869d0d9e 0x3c38787ef0f42))) (q (q (w 0x1fbc22187eb0a82 0x1e8404784a318fa 0x323430f4caf8e1e 0x17b4320890f04c6) (w 0x14c377461f811e 0x1fac65388f31832 0x187c34e84ad074a 0x1fbc2218caf0fbe)) (q (w 0x128c63e8b2b0f42 0x15543f5461f8e1e 0x23ce22186cf0b52 0x24653c33d00e9) (w 0x3cc05880af04c6 0x17b43048641121e 0x12b4254836f11e6 0x110c3b787d90fc6)))) (q (q (q (w 0x1f6604784a318fa 0x190448781e104c5 0x3c3ec869d0bda 0x1fbc387808f0c3e) (w 0xa9230fcb2b0f42 0x14fc3f547d99586 0x23ce1658a8c8fc7 0x2a361e986890dc9)) (q (w 0xca4561c3670f0d 0x32be2be8b9498fb 0xd0e20183430635 0xcc045825701d5) (w 0x331e29d87e88807 0x20743af86730e3d 0x33362d982508ce7 0x20a44298c61102d))) (q (q (w 0x1d8240bc4d3099a 0x2102020c6fd0082 0x22a2630c76314fa 0x222c44c4ccf851a) (w 0x223c4164cd1968a 0xd9c4d24cd38eba 0xd8c6508a12934b 0x2d2e02f8b4a9943)) (q (w 0xd7401b8c870059 0x1ca2016c053142a 0x14ec39f4b7d96fa 0x335e29f874099ab) (w 0x336639f853b0e81 0x1ba511c1571445 0x13b465f4cdb80be 0x1cb439f873d0506))))) (q (q (q (q (w 0x1cd42a0853b0a7a 0x14fc39a83a30a7e 0x1cb629f873519b6 0x1cd4396836719a9) (w 0x1cf2396c7410a7e 0x63c61e4cd58a96 0x7645bc418f89e2 0x19642f6864105e2)) (q (w 0x103c4e185e283b3 0x1cd2207ccb10c9e 0x250416644f199ae 0x12fc2b283cb1546) (w 0xb362af837314f2 0x11621b9c6af0a35 0x156448d44599312 0x14ec3b0451b8aa6))) (q (q (w 0x31cc2e782ae8bc7 0x173e1ee84671646 0x2c8a02bc0571229 0x2d12357cb610842) (w 0x6942c2491b9246 0x1fa22c2ca8706fa 0xc6a491c6fb0412 0x23c392498986f2)) (q (w 0xd061a08a9e98e7 0x102e26a805d0815 0x26261948b9f1311 0x26225cfc13116ed) (w 0x16da66bcaab07b2 0x4dc054468f8d1e 0x336e26289e48153 0x1fb266ec44309d5)))) (q (q (q (w 0x4fe09f813d170e 0x2b325c3c53f1019 0xb243b185250216 0x1d0c63580cf0c9a) (w 0xabc43c80c901a6 0x14fc1ce4acd834e 0x193451689bf1496 0x13fc15780210052)) (q (w 0x69c43881991916 0x1c8a1ceccbd0992 0x26540af87b71892 0x2f3c31581f503e6) (w 0x13fe3f68763034e 0xf44ad8cb90f6d 0x222407980f5011a 0xbbc29f864f101a))) (q (q (w 0x1645c34cdf8fda 0x7d410489ed0dfe 0x13fc15982a919be 0x2cc3f687630216) (w 0xaa606480cf0e86 0x2efa27fc54110e1 0x13fc3cc4ce18866 0x1e662ec884089ff)) (q (w 0xacc0978bcd1345 0x14cc4d28b86979b 0x175c3f68bcd0436 0x6a402d81ef13f6) (w 0x1fa5e6c87109fe 0x9841238003053e 0x243c32580f30162 0x110c3ff808f050a)))))) (q (q (q (q (q (w 0x11466787ec848f 0x190445382470f6e 0x1a7434a85ed0c12 0x73c3918443095a) (w 0x91e43885d310ee 0x1b144aa85fb082d 0x20841f3843304b2 0xc7419283290636)) (q (w 0x1bfc02c81f90742 0xed41d983b10aaa 0x21543ff8247074a 0x21dc29f880d0b72) (w 0x21c429e88630ba6 0x1d8c5fc824789fe 0x14ec438429f979a 0x21542c243e790d6))) (q (q (w 0x246234ac0cf09fe 0x1e6c3f6803d03ea 0xacc2c5804507ea 0x2154467878b1642) (w 0x162e27f81a5011a 0x11d43c380b71019 0x20cc2ff87431496 0xa406980210192)) (q (w 0x73c27f858b13ca 0x1e6e1f386950ec6 0x21542c2858b0ec5 0xaa4438458b89fe) (w 0x162c4f284c90bba 0x1e6c42081cf09fe 0xa1413142a987ce 0x1e6e1b38a128b17)))) (q (q (q (w 0x16c0d48b870f22 0x2c8627f80a3014e 0x1edc32485f71841 0x7c40c9816b054a) (w 0x2d416084ff03de 0x7bc0d488bc979b 0x1d0c3b18bcd09fe 0x21c245ec7d310f2)) (q (w 0x190c151821d19be 0x13fc17382ef0c9e 0x2f360fa80b50582 0x3064420825b1281) (w 0x11b4635847f1192 0x26cc309821d0106 0x21ac4068cb914c2 0x1edc438853b0a7e))) (q (q (w 0x1145e382fd05ee 0x22f46628bcd0fda 0x21e408284ff10aa 0x1f4c3a18763016a) (w 0x2f9c02f84fe8107 0x314c3f640838106 0x1a4412dc2ef0956 0x1544346892d0cb2)) (q (w 0x31ac05c8ac708b6 0xe7c1a98c191066 0x13fc03082c1020a 0x1d0c29d886b03ea) (w 0x2ab441942f790f2 0xbf642a80b30172 0x116c0da8031032d 0x19144c380df054a))))) (q (q (q (q (w 0x1a4c12d40318c16 0x2ab20cbc1050ca2 0xc441981b581a2 0x4140e98855032e) (w 0x18443582fd0712 0x6d4635403189fe 0xe9403486ff0062 0x7d429d886b05ee)) (q (w 0x21e43a182c110aa 0x21aa018c4ff00c2 0xcfc0dac53b05fa 0x4dc3f686ff0412) (w 0x13fc03081050272 0x1b545b28196826f 0xa9428d86430c8a 0x210423f81b5020a))) (q (q (w 0xc40f78193026e 0xb0427f806110e2 0x20c43c87d30e86 0x20e21c89bc8063) (w 0x402018c03117cd 0x3d43b141379642 0x65e27f803d00c2 0x218c56785d91655)) (q (w 0x21c43f682ed0a7a 0xaec15286430c9e 0x20ca0dac5dd0fda 0x96e23684731612) (w 0xbde0cb8cb901e5 0xbdc3b18131026d 0x12ac34e85ed032e 0x21c402287b704b6)))) (q (q (q (w 0xb0423f88d0917b 0x14f443188bd0e86 0x21c41da853b10d6 0x6d442084ff1786) (w 0x1e0245ec2e717ce 0x192432186990daa 0x6341824781854a 0x1bfc09d805900e6)) (q (w 0x1ce27f83a5076a 0x21ac2f6819700f9 0x1cc255853b0d3a 0x1e0415982c10e86) (w 0x2f9c45e81b51082 0x2b94435407389fe 0x1d0c41980cb0a76 0x636236847f08e6))) (q (q (w 0x2f9c0da884100e6 0x96c3a1407390e2 0x21c40c6851a84b7 0x1cc3f6833f0576) (w 0x1ce0da884117ce 0x31820c6c5d316d9 0xa7c4f0433f8bf6 0x330c3f6807310f2)) (q (w 0x21e42eb81f510e2 0x2eb45e1429f80e6 0x6d43e9478189fe 0x6d627f8193034e) (w 0x256a19fc0f1067d 0xac1d1486b8492 0x23460c68878917b 0x13fc1bd8b450fa5))))))) (q (q (q (q (q (q (w 0x1bfa4adc281039e 0xeac1da880d1886 0x315a1d5c3a509fe 0xb4627f839d05a2) (w 0x26f627f803d193d 0x2b1e5178a4b0a45 0x12ac3c089a305dd 0x1a3449686590d22)) (q (w 0xd8c4198a4108ea 0x1840f98ac706a6 0xa740fa81cf09fe 0x1e061f38be701aa) (w 0x1a165a4868514d1 0x21c443b860f1151 0x33140c689950ba6 0x1840e7868510f2))) (q (q (w 0x4dc438418d89fe 0x6343f680450262 0x2b1c1a983631066 0x7d427f806103e6) (w 0x64c3c0874307ce 0x4de5f381cf053e 0x1fb44a4815f0985 0xbf43db87430262)) (q (w 0x1c8c4e9880d1752 0x16c08180ff011a 0x1f4c09b80b307ce 0x73c27f81f50d2a) (w 0x40c0d489668207 0x40e5f383e709fe 0x330209bc1d90d01 0xbda0c6c7b70206)))) (q (q (q (w 0x73c42a8aad17d6 0xf44f687d317ce 0x40c3b184ff031a 0x21e20c6c7b707ce) (w 0x1cc15281d9848e 0x20345568833017e 0x27b40c987d313a6 0x13fc42a803d03de)) (q (w 0xf9c0818763039e 0x762123c6130c8a 0x32e40c980f900e6 0x1d8c0e784ff03de) (w 0x53c46840738206 0x1cc02c86ff1476 0x1d8c0e784ff017e 0x1bfa039c8710206))) (q (q (w 0xd8c02c846915b2 0x73c27f8855155a 0x1640fe87ec81f3 0x315c4f682d10566) (w 0x3e441980730fa6 0xf9c0e784ff10e2 0x2224348864f0f6e 0x8fc5f3818d048e)) (q (w 0x13fa039ccc509fe 0x32ea039c0731876 0x215452f8c61067e 0x40c3b184a3039e) (w 0x14f4431853f101a 0x17ec4a940f990e2 0xeac18e83291042 0x40c3b181cf01f2))))) (q (q (q (q (w 0x14f4431853f101a 0x17ec31a40f990e2 0x19b427d88210dbe 0x15441d883b3094a) (w 0x73c42987ff074a 0x174c43c81030ec6 0x203407c8b3310ee 0x21c429e88630a7e)) (q (w 0x249c23f825a829f 0x21e40818763039e 0x3e459988770ba6 0x5bc579414f829e) (w 0x3e4215814f011a 0x14fc29e880d10c6 0x14a207cc4a310e2 0x1f4c05f883306c6))) (q (q (w 0x1d8c27f81c9119e 0x3e405980730206 0x13d42d8867a829f 0x24540b7832903ce) (w 0x14f443185fb1042 0x40c3b184ff10aa 0x636438808d00e6 0xfd43f6803d1231)) (q (w 0xacc1258bc5041e 0x13fc0d388cf0562 0x7d40818763039e 0x53c07c80b300e6) (w 0x14e428f418d831a 0x11a40f2848f0922 0x1d0c4198363155a 0x6343e980b5017e)))) (q (q (q (w 0x1d8c27f8855029e 0x3e405980730206 0x2e2c256407397ce 0x22244a78691082e) (w 0x1cc1f340f98c2a 0x62c0bf84f480e7 0x53e1dc8a928207 0x13fc29f8c7d1019)) (q (w 0x21c466188711042 0x6360398bf882ff 0x2fa20ecc0730f31 0x222457741e580e6) (w 0x1c8c3b1864f017e 0x4f40998b490dfe 0x21040e78031027e 0xc643c87d300e6))) (q (q (w 0x292c05981b503e5 0x13fc42a89e7155a 0x17c0398841039e 0x5fc20684ff14f2) (w 0x21c429f880d10f2 0x2fc48e8762827b 0x7ca09fc4ff0166 0x2b3c3278889032e)) (q (w 0x79e27f81cf02d6 0x1d8c0f989590201 0x22244a188db032e 0x1edc4ad82810c9e) (w 0xc409f81b503ce 0x14fc406813d1066 0x21e40f287ed0576 0x13fc0398841039e)))))) (q (q (q (q (q (w 0x76443b87d302fe 0x1cc42085d510e2 0x4f64de8b868063 0x86c50e88ff0ec5) (w 0x17fc1fa89f902be 0x22244a1813d13da 0x21dc4ad82810c9e 0x1cc42087b70bb2)) (q (w 0x21e4154887102fe 0x13fc0c6839d0fda 0x72464740738062 0x5ac6408b54827b) (w 0x32f40d382a900e6 0x1ce27f8031031a 0x1cc62b81f51599 0x6341ce8cbd0fda))) (q (q (w 0x33141f384ff0062 0x321409e82aa8063 0x25aa039c16b03da 0x69c3f5816b0c46) (w 0x14a410d413d808a 0x2f740b581ed008a 0x26540128051190a 0x56c637413f8352)) (q (w 0x5ac11d815702ff 0x4f6022813d027e 0x1e0a0c6c3d30365 0x261209ec045027a) (w 0x62c0e08bd10396 0x1f945ec8231047e 0x4f409f816b008a 0x2cd409ec0450f06)))) (q (q (q (w 0x114334813f808a 0x150409f88ee832f 0x1c4c29f8720836b 0x76629d8720839f) (w 0xfec2bb41e58e3e 0x31f438941e7880e 0x14fc38f871d001e 0x1c8429d853d0a82)) (q (w 0x83e277870883fb 0x2f5c01842479882 0x18ca14fc31d04b7 0x29ca154c46f08e2) (w 0xb46472831b0646 0x29ec17382470249 0xa82092c1050e32 0x7561128b9d03aa))) (q (q (w 0x83a123cb410061 0x1ae0c8806b0426 0xc9c54d83c70d79 0x26020c8c71309ea) (w 0x6440af89830582 0x1c2c01882251426 0x148c29a4191808a 0x15243898c450e12)) (q (w 0x5e40c8871d0992 0x40404680270166 0x6c03580cf0e1a 0x1c22035c04f01fe) (w 0x11438e854b0f22 0x1afa0c8c0ff004e 0x1ac0c88a131532 0x13c07f802702f2))))) (q (q (q (q (w 0x1c3c08287051506 0x210a035c719024a 0x6463b28701022e 0x83e39080930f69) (w 0x68e51d81a30951 0xbde38c809318a1 0x20fc107838704d1 0xbf61e9800c84d3)) (q (w 0x93a19fc08f03f9 0x15e4018424f89b6 0xcfe19f8c9c873b 0xaac10e82c30c45) (w 0x1143dc8c8b09a2 0xb0e30a85f301ca 0xeae19480290f0d 0xb0e16181a701c9))) (q (q (w 0x17a21d9ca090e89 0x9e41e98081058a 0x99420c82ef04fa 0x17cc4a7864f0fde) (w 0x253430a88890586 0x57c18e809d155e 0x1d140f983a30f72 0xdac41183b3106a)) (q (w 0x34c064805f0052 0x215c06783ab0eca 0x7d414e80b30ef6 0x332040c5c71796) (w 0x1a6c1578c4b0392 0x1c92040c0810bea 0x2044ce429d8126 0x2de2161c0e5034e)))) (q (q (q (w 0x1a442f68955196e 0x1432162c09d0d3a 0x3a1d5c9870dae 0x49438743b38f16) (w 0x1d9c483874c878f 0x1b8c37343e78e9e 0x49c08a8706880f 0xaec1514115880e)) (q (w 0x9e40d84127817e 0x295a0d8c177044a 0x22fc07b8393071e 0x101e04884350727) (w 0x7461b2848b03a1 0xd945828a9508c5 0x285c49c8792891f 0x2614018448f891e))) (q (q (w 0x136e049871289a3 0xc2277cbf70ec9 0x157c11d43dd87ba 0x8c611880308477) (w 0xc2119c2330061 0x15d401844fb8b22 0x14362b9803089ff 0xc229ac5770061)) (q (w 0x157c2cb44c5898a 0x132e2af84ca8a93 0xc22b7c56f0061 0x15b401845718ae2) (w 0xf8e2af83e28adb 0xc2017c02f0061 0xf6c01843d987b2 0xf962af83e487b7)))))))) (q (q (q (q (q (q (q (w 0xc22b9c55f0c99 0x157c26445759422 0x15de57e80308993 0xc22bcc55f15f5) (w 0x22c401845919606 0x16c636980308b2f 0xc22f4c6d90061 0x1ba401845fb95fe)) (q (w 0x188631080308c6b 0x29e2326c55f1515 0x2d34018466d8abe 0x1a162af8b928cf7) (w 0xc234ac55f1675 0x2b2401846bd957e 0x1b4e2af8b4e8d7f 0xc2230c55f08c1))) (q (q (w 0x13401846d997a6 0x17f62fe8030809b 0xc236fc55f18d1 0x2c8c01846e396b2) (w 0x1ba664980308dcf 0xc237fca3d0061 0x165401842198432 0x1c1e55e80308b2b)) (q (w 0xc22aec55d0061 0x2a6401842bd857a 0x1c7660a80308e13 0xc230dc61b0061) (w 0x18f4018422d845a 0x60e2af81828c7b 0xc214ac2950061 0x164c01846f38de6)))) (q (q (q (w 0x9d62af82748b27 0xd1a196c55f0659 0x157c53a43478abe 0x31606280308e47) (w 0x2c72392c8df0061 0x21f401847438abe 0xd562af83548ec7 0x15fa3c0ca370061)) (q (w 0x157c11c457f8abe 0x1e0e2af8cb28473 0xc23c9cbd90061 0x157c58f479998b6) (w 0x5a60b480308f6f 0x7323e9c55f1719 0x157c0e141cd8abe 0xf862af83e08387))) (q (q (w 0xc23f6c8f30061 0x336c01843438686 0x20362af88168fff 0xc2357c6af0061) (w 0x335c018468f8d1e 0x173e2e78030902f 0x127a410c55f158d 0x79c018449f8abe)) (q (w 0xbde2af82f683cf 0x1bba018c3570061 0x239c3e843578f4e 0x1e9e0988c408abf) (w 0x33c34d84d506f9 0x33c58d8cbd034e 0xbec543437d834e 0xbec48e8b9a85f7))))) (q (q (q (q (w 0x2d0a17dc0cf06fa 0x1da42c2437d8502 0x33c14886d307ba 0x26b44fd821a8523) (w 0xabc16b812f05f6 0x30240d2805b019e 0xabc158805b05f6 0x1c6a26ac0cf034a)) (q (w 0x1c545e8882b00c6 0x1cb44fd858510b2 0x28c416c85d314da 0x1a6c14882b309aa) (w 0x16c0d282fb055e 0xb1c1524063819e 0xa4605c84790582 0x25b2163c9ff0cdd))) (q (q (w 0x128210bc7e5042e 0x11ac28f83fb096a 0x19bc3ef836908d2 0x18c3de87f10e66) (w 0x38c23442d98352 0x31f43ed40e386d2 0x1f7c4e784ab075a 0x4cc37787e101c6)) (q (w 0x1fc407d82d9025e 0x1cca071c1a900b6 0x25c462080b313ae 0x18ec34c864501c6) (w 0x85c04682650c7e 0x18c3de87f1044a 0x2832071c4c302be 0x2cd407180fb898a)))) (q (q (q (w 0x85e02d889c81c7 0x23ba16ccb6b0fcd 0x30c4bd42fb81c6 0xb6616c86ca875b) (w 0x25c40148a1312d9 0xbec08282d900b6 0xbee08e872c85b3 0x259a250c27f0e19)) (q (w 0x12d60308a130056 0x135632789431919 0x1b2e41384331069 0x11d416e80790955) (w 0x1dec42187ef0e8a 0x36203cc7d510ae 0x1894417471592be 0x49609581248c4b))) (q (q (w 0x2caa38dc5dd0f41 0x44c47041398272 0x1f960e482e08ed3 0x4c3a581110e35) (w 0x1da43d5471b8e16 0x17aa385c70b0e36 0x23c444c8229000e 0x130465e86a30f3e)) (q (w 0x15a41e98565097e 0x31f4166800d0f52 0x17542ec87bb07fa 0x1e8c3b588891386) (w 0x4c3a5870b0f5e 0x235c3ca89b709ba 0x1ed42a0877f0a76 0x8a62a985be800f)))))) (q (q (q (q (q (w 0xdea166c2bb1692 0xff4166879f1656 0x17742ec87bb0f42 0x1dfc46b870b0baa) (w 0x1b5432787b50a82 0x9dc4d34007800e 0x1314506877e859b 0x14f446b85410f62)) (q (w 0xff600387b50baa 0x2ce22a9c3530d79 0x131465e471b997a 0x1dfe09583c68ed3) (w 0x1f1c3e186d10e99 0x1f0e00687310f8a 0x209a066c19b0199 0x2e441a4823911a))) (q (q (w 0xa0455085a49057 0x20ae41587449067 0x97e130858704bd 0x161e45c8a830ead) (w 0x20fa420c5d7020d 0x31045dd48538a7e 0x4ae0958a0a90ab 0xf1c0958c390fc1)) (q (w 0x5b402d807c8257 0x116403d416d82ae 0x150c3d8445987a6 0x2cfc3b18c750f66) (w 0x1ebc33d83dd1442 0x1d8e069867a8a87 0x16c42a186e90b9d 0x34c23345438ec6)))) (q (q (q (w 0x150e1ee867b0a86 0x173e1ee8ae70e49 0x220c3ce8a150ae9 0x1ba63ca85cf0f5e) (w 0x3441d289270e95 0x1eac50080b3142a 0x18845558a17098e 0x150c1ee87af0e16)) (q (w 0x1bfc04685cf08da 0x10f40df45cf8dd2 0x1b5425584a917f6 0x13143c741bf8d22) (w 0x542e787a50a86 0x5606e85cf0f4a 0x9a221ecc3102b9 0x24c64642df85be))) (q (q (w 0x2e744e489088a87 0x18863598cae8b9f 0x1ace3e882dd0e81 0x19fc34c84a905ed) (w 0x1b0e1e986c285ef 0x31fa374c28105d9 0x255420b85bd0a76 0x1c7a37fc2ef0c9e)) (q (w 0x18dc46b47638a76 0x80a31bc4170d02 0x28643f8478f8426 0x11e4623479d933e) (w 0x1a5e34b86e88f5f 0x22a242cc48717fd 0x2132431c2810866 0x21364288ae30a76))))) (q (q (q (q (w 0xe240b4872307c9 0x26540d4899090a3 0x23042a0800f00be 0x1c2435848718ec2) (w 0x17c011888710ef 0x213424788fa90f3 0x50c159824c90fb 0x250448c89dd137e)) (q (w 0x1fac650851f17de 0x150444386b10736 0x21e4010857910fa 0x17c007802303fe) (w 0x298c20e8045011a 0x936426803d10e2 0x269c14685d910e5 0xe6c1e481fd0fd6))) (q (q (w 0x3c022808d0a82 0xc5401e887114c6 0xf263c3824d062e 0x21c608280e70211) (w 0x3c43881ff0791 0x1143c380210032 0x9341fd83ff14c6 0x2fc526424d8746)) (q (w 0x73452788168793 0xd9c29b41cd89ba 0xf2444c4871849a 0xac4ca859c8793) (w 0x934438800f06ce 0x1f42126c24d004a 0x93405248718a82 0x7c01480e6849b)))) (q (q (q (w 0x93421080a490f3 0x1e744cf87bc849b 0x20c429e882c8f3b 0x21f612680a2905b) (w 0x1d3230fc61f0e9d 0xf41d140e181c2 0x29c2108b10911b 0x22c643e84bb113b)) (q (w 0xe8445fc421014d 0x22c6458887d00ba 0xf7c18a89990d61 0x22c405086550402) (w 0xdac358420190fa 0xcbc07f83e50d7a 0x2c4402e896f072a 0xee41de85d50976))) (q (q (w 0xcbe426894107f6 0xe5643e80a10019 0x7c4066816b0359 0x2841978200819b) (w 0x259a0d6c87d1162 0xf7a066c061019a 0x2662100c84d175e 0x80418a8317180a)) (q (w 0x21441b580ff019a 0x2840d680611752 0x1acc41840cd90fa 0xbbc6528b7b18fe) (w 0x1ef41bb87f0865f 0xdde3f087e90fd6 0x1f1a1dcc0cd0d61 0x1a4419784ad0572))))))) (q (q (q (q (q (q (w 0x104c34089550cb2 0xc742e986c9032e 0xf9439683a30d7a 0xee45568367189a) (w 0x3c1ca83cb011a 0x28442883a5019a 0x6b4097812b0776 0x65e426887d008a)) (q (w 0x9c1f287090771 0x65c0688a970052 0x8020cbc87d0142 0x65c4e083df01a2) (w 0x17443e80a1035a 0x257c209419790fa 0x19543584201895a 0x336066887d032e))) (q (q (w 0x20fa0cbc45f17c1 0xd9c197c83d0a76 0x3340534395835a 0x12d460289708773) (w 0xd2e5b38b910696 0x1aac236863904c5 0x22c4fc8bc101da 0x86c0a280130536)) (q (w 0x12d44fd89711446 0x18f41ec83a500ba 0x15b41ec881705a2 0x7340af834b0996) (w 0x2342ce84dd1596 0x17420e80cd035a 0x7c015884d10fa 0xe541b3802906ba)))) (q (q (q (w 0x18f200fc0cd014e 0x2b2c1a5830312ce 0xd7401580ff0b3a 0x3340d6805d0052) (w 0xd9420e84210af2 0x73643e801f0772 0x3fc09a89c11319 0x6b40e6805d0052)) (q (w 0xee4210887d003e 0x33445f401f86ce 0x7e43e801f151e 0x7c08280cd1139) (w 0x1745cf401f90fa 0x6b61f180c481ff 0x12320e6c84d0635 0x21344a0429b909a))) (q (q (w 0xc0e4268a2485a3 0x15da18dc84d11c5 0x213459f434b909a 0xe56426888286bb) (w 0x18d21dcc84d0915 0x213424c43bd909a 0xfee426891487cb 0x2c3a209c84d1615)) (q (w 0x21340ae441d909a 0x117e42689f682bb 0x2fd220dc84d0835 0x213449c448b909a) (w 0x12664268c66891b 0x31622b6c84d18ed 0x213424d4577909a 0xab642682ac8937))))) (q (q (q (q (w 0x285a2bcc84d1255 0x21346314635909a 0x12be42684ae8c73 0x23920e0c84d0381) (w 0x213428e46ab909a 0x114642684508a3b 0x15a1a1c84d0685 0x21342c24057909a)) (q (w 0x127e426849e8b0b 0x123a0e8c84d03a1 0x213421e448f909a 0x162e049858a887b) (w 0xdbc0578ca70161 0x185c2a5881a902f 0xaec114481b801e 0x194c2dc874f07ce))) (q (q (w 0x452114c74d0db6 0x1d3c114837b059e 0x16e422984f70bba 0x150400789910afa) (w 0x28b2114c6530ec2 0xe8c509866d09da 0x8a43aa836300be 0x1d744c889690b72)) (q (w 0x1d842a0800f0a7a 0x1d3c57882ee8453 0x2aac00f816e86c7 0x1c421aec35d02df) (w 0x1ae433f83070126 0xc2c18682250ad6 0xc2c18689f4860f 0xf9e27c8a2a86f7)))) (q (q (q (w 0x1e1227cc4c50a39 0x1fe2336c7fd0a82 0x1c463fe86db8a7a 0x16545f189e302b9) (w 0x16562628769034e 0x32fa3b4c3650839 0x213633687f9898a 0x1fec388853f0fe6)) (q (w 0x1ae41bd87fd0a76 0x17fc2e48c7086f7 0x269465f83670bea 0x874155805f0372) (w 0x1efc0d385950ad6 0x14fc3fd87f306f6 0xc2c18686b90a76 0x69e33687110ffa))) (q (q (w 0x2cc22e80d30fed 0xc2c184878b061b 0x17d629d87fa86f7 0x69c33c87fd06f6) (w 0xc34467437b8cda 0xdec3a1853b0ff6 0x1ff412e830b0612 0x69e0d386790cda)) (q (w 0xd9c50983070fe9 0x1efc29d87fb00be 0x1c4433687fd034e 0x53e0a78302834f) (w 0x69c183c53f0fe5 0xc1c388884d0ffa 0x69e3fe85f50ffa 0x1fec141c16b0505)))))) (q (q (q (q (w 0x1e8c2a0853b0f0a 0x14fc3f986db034e 0x22f44ca41a78ffa 0x3cc0598a00860f) (w 0x24ea066c08d019a 0xc6a184c16f072a 0xc2e194816f088e 0x13145b085d51419)) (q (w 0xef418a834a861b 0xe7412785330bb2 0x165c0c284c50a1a 0xef2127c4d104b6) (w 0x13fa1bdc3150bb2 0x109c281826d0b8a 0x93c1bd83df039a 0x13142688bb50686))) (q (q (w 0x93e186859704b6 0x14241bdc3130d79 0xac0e387070aba 0x165c0c284c5049e) (w 0xd2a0c2c30d04b6 0xc9c1ef85d50bb2 0x6142628bb5039a 0x14241b385fc849f)) (q (w 0xf64186c53902aa 0xc545da870909a2 0xe562ec84c5049e 0x1424136871b0dcd) (w 0xc340aa8425187a 0xd0c38484d10a72 0x93c2f48315176a 0x17541ca85d9098a)))) (q (q (q (w 0x55401585fa82ab 0x175418b86bc849f 0xc360aa824f0a2a 0x13140ab82311671) (w 0xe5460381c6872b 0x305a1cac4c50f26 0xd14284818f02ae 0x30420c7c4c5072a)) (q (w 0x63c026871d02ae 0xcac2108a0d0356 0x61426285d90696 0x55412785150baa) (w 0x17541bd404d861a 0x5560aa824f0a2a 0x1342628af50399 0x136186824f02aa))) (q (w 0x1c9a0aac89b131d 0x121c25e4185851a 0x93e1eb81cc831f 0x14c428985910399) (w 0x61b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138595101796551330933891078),(3,123707272880182),(6,1753174),(7,1425454),(9,12215115830),(10,8080493622092751953943),(15,14161666199),(22,114363102503057),(23,1139545409791606890),(24,15235399794),(26,792728652911616142),(28,1121499123834839191),(32,711647913478316047),(33,29319808829436374502596625),(34,1581239),(38,1058472921126355058),(43,8523364149783822516369),(49,118210050777247),(50,1035945575932575886),(51,136354878382177),(53,8265109704713401802776),(55,1425521),(57,69823841746828046554751146),(58,2028471240184721324206693776793606),(60,41210611604508805926315721856813498400),(61,12618090910408166268950),(62,129204428857486),(63,34456821090472030252523526),(64,9150517408498885935224),(65,12618117929805699014681),(66,129205167079583),(67,128655074705455),(84,1013406134097363089),(85,37782916774043986778521632),(86,123615100291544634567647238),(91,29319845736435318991872029),(96,122407096840672632358789126),(98,995415378846400626),(99,14352026281799475060742),(102,708172734943746126729409986591),(108,12618090910408166268998),(110,117659958239255),(112,837756398619541537),(113,5111739213405217934749683587407904),(114,16644915320),(119,76171071383316655280201876),(124,710640149700285549333606301718),(125,1135036314217209970),(126,16926990841650492131713038),(127,113812406788253),(129,127006882013353),(131,105563720744993),(132,864778000343892001),(138,86871082803233),(145,85771571437601),(146,123151812403233),(147,94905288935630121780789279),(149,123158188490785),(151,10671595665),(155,103668599058188042988945439),(156,9150598470542459920441),(158,1058472918306521134),(159,127005874454574),(164,32040223802814887383883816),(165,11806461178465904492561),(166,1040432130981044275),(167,8670983143871089336518),(168,128657893761120),(169,14905419600110310195234),(170,10588994101595125514272),(172,1917007),(174,12081004712),(177,10847144907794660253702),(180,102816619053134),(182,8670789469293285531807),(183,127008090284239),(185,1589834447854518322),(188,111611168940177),(190,125732122414916735919767560),(191,8670834505289492136102),(192,123158187483167),(193,9150625516333104226419),(194,1134975283938992185),(198,19109802617489906722472713629464903711),(199,8302021240248908120221),(200,9150593953747551846433),(203,121510397894859),(204,106115422871725),(207,96723363592960381469196320),(208,16643981391),(209,871575679870109442291643645984),(211,67),(214,8154442783510117376206),(215,6863017558368784269427),(216,427413762655321143917864083924467887513646),(217,19109802617489906538005272892369387551),(218,105565398114368),(219,11585046203638290464813),(220,102816284008621),(221,106115086680118),(223,4594123671356724958304684588397862394318290969),(224,98967926169768),(225,9334894774494520754291),(226,788225053284245646),(227,1058470170803470504),(230,14228750536),(231,1687576),(232,986403781008228509),(234,6369444173129812637842476311650351),(235,86742825904327641916506138),(236,876568),(241,15532703502249109282872),(242,1916952),(243,121510330515570),(251,284361177655804617240852458975203837999482091549876258),(252,1058459725644292241),(253,19647258389713345988214801),(254,1761304),(255,105562780344367),(256,240186967199498103152342990870),(257,129204428857489),(258,11806208971389213605905),(263,100063075033111),(266,9150625516333104226454),(267,1058472368484507807),(268,1049459124130234482),(271,1121523315976298665),(272,277331515939561726010775109666),(273,129207784661167),(276,1039917390181825225978125156382),(277,34760233285634986286137366),(278,10604134430),(279,1135036313881764010),(280,100617462112370),(281,102816485367922),(282,12987052816778924843040),(284,6936818044912748806259),(285,102266662445171),(287,127005875372207),(289,15200680102428179562528),(290,1139539912234213546),(291,1017933926738837618),(294,950373333110866071),(295,986406530055766216),(296,1121499123901980838),(298,136355146301553),(300,62476231120297846563851675032787419202),(301,1058472919313989746),(303,767611684168065468537604784168),(307,117659959279639),(308,4543799548086983295356200840519712),(311,1139531116678127770),(313,8301958157414907936913),(314,1067473522573025395),(317,123617129618052973334986786),(321,1058472919918108847),(323,114859759342597481028821024),(324,1117019716348993711),(328,940939013525403961419945697309),(330,1099007517198532722),(331,2398324453952106733582),(333,139103053766856),(334,1116958684124471319),(335,1058472917166080071),(340,117269494288334069109948482),(342,1139513522344231066),(350,1017933376915914866),(353,136351992635512),(354,106690950599804599530684447),(355,37782326473739374294351901),(358,55915217450096557952253966),(359,6899870500373311791134),(360,123709286916303),(361,37783396492986988307603485),(364,76170259600460679507083319),(366,29319808829438023770046493),(367,37222805977164589200296368006593437728),(369,8458388797232750554108603306311706),(370,9298023808193931911324),(377,37783396492986990186684445),(379,71284395073523870561582316811951988768),(380,123158188507169),(381,85766269313049),(382,117655462436947),(383,123158188392481),(384,19647221500728248306376718),(385,123709622509772),(387,8523328116040612044942),(388,1040453024387555530),(389,1040455223410811022),(390,76473302905780356982857842),(391,1282437145588709876344517400990511179273355296),(392,1121523315976560841),(396,36574249186331140179812377),(397,977397681265098894),(399,117269494144196338226946082),(400,14462706763836066160646),(406,8486484176836486152307),(407,15705309280),(415,3691241495),(416,8486475169637500330190),(417,1058472920589369458),(419,8523413677836462268531),(421,76171477279255118197964914),(422,15033172015),(423,8043618171438351753274),(424,86871888756769),(426,9298276019114752237646),(427,9150449851753615007760),(430,1121523315238363340),(433,96721149830542548432846878),(437,963884131993116827),(440,10588683330128273858582),(441,1135036313881780394),(443,5111746643765536790660413816832029),(444,113813212414094),(446,309521584070553915114050027549),(450,1414228700761129019),(451,981870488190722141),(456,29319845736435318991872026),(457,240186967199484584104573526038),(468,8276094665860160089353458796740640),(469,126035128862779262621941786),(470,96217939026070),(471,123159127916625),(473,1058448728715903022),(475,16643981359),(476,121510733349021),(479,129207784521915),(483,123158187483160),(484,27506087995559712257204246),(492,118211795902578),(493,120410819158130),(494,120410953375858),(496,986405979695562867),(497,119860996235379),(498,139103053611165),(499,1693488165703065656),(500,113643491624268673533354039),(501,4125806661722910743014263376384913609589063714),(503,931043344219167655751412285492),(504,4612122915974116933661),(505,50478224155869445255217178),(506,1058448728514699406),(509,1040449725315334286),(510,15100985398),(513,66498742218954119836770449),(515,29319661214943689786515481),(516,1008911882129981473),(517,69823841881953629843873951),(519,3579439765654531617179110517549393493321203744),(521,986403230916870298),(525,977399330801049742),(526,986402131404865678),(527,119310837670039),(535,122408203798455938494070850),(542,1049437680969285774),(546,14351864157160289329175),(551,123159866687693),(552,1067469673812541582),(554,1117019716349272262),(556,34760011924706101771321366),(559,1139531116342493384),(560,121510196109427),(562,1884207),(573,123315045737123898500644930),(577,10884029392041627942946),(581,123709286916241),(582,1013431426891784399),(583,123709756727503),(585,224307486441571),(587,126456119107681),(588,842273747646120104),(589,986399382491603098),(590,15704997946),(591,8523409193480435769459),(592,837705268711596087),(595,11843327642267988451354),(599,123709890822301),(602,8523364149784963571871),(603,14564114486),(604,8006819281975267950734),(608,194620672491619),(609,129204361674911),(610,129208120270962),(611,15705358563),(612,15436898419),(613,15705333875),(615,206716307021912),(616,1062978720179241074),(618,11843327641718031310870),(619,8523413693231168676015),(620,1134975283938926647),(621,927789357229072407),(625,13651113095330674655303),(629,128655813443690),(631,1116979575516766238),(632,13825703964),(633,1040455769877454919),(635,9298167939323516395550),(636,1058472920723611762),(637,136905640812658),(638,8265136754352538648718),(639,134155586650226),(640,13282160193960348811304),(643,1711502556964552764),(644,136355079848104),(647,213862125977699),(653,37783101264017565484982304),(654,129207784661199),(659,792728652911698065),(660,129206173704365),(662,10552217703737335218207),(663,1040432130980929551),(666,134154512908402),(667,1916975),(668,138554371571884),(673,93695994163116321169399833),(674,128655745998912),(676,1135041810500321395),(681,9298217486069330231371),(685,1445719259778662482),(687,864793393506418749),(688,12987052816778052313120),(689,517286689366230118061172669833153459150879),(692,13651113095329869389874),(694,6899906535768945041562),(695,134705409581170),(696,124808731189362),(697,129757607059571),(698,986406529451376754),(699,106115557187752),(700,76472638732920062094139546),(703,6863013051470286495859),(706,102816082550938),(707,123155906789409),(708,129206576603281),(709,11437526309087280939033),(710,284753715345052498618726211606),(711,14942313105852063088706),(713,1139528917520367730),(714,1058472918575865970),(715,1058473471284658290),(716,120406858768467),(718,1917158),(719,4685689757393953241241532473016346),(721,8043744286519219970071),(725,61576342396951),(726,103366643802269),(727,932341891298746414),(728,124259646742642),(730,15638143161),(733,96768164479022),(734,1053965472469172313),(739,16644882552),(740,1139535512979595432),(743,284755831075917288663650066470),(752,1751936541212688390),(753,10604077086),(754,1769950939722170374),(755,14315123789751604543522),(756,124259109585010),(757,1823994135250616326),(758,3547423),(759,1842008533760098310),(760,26296202859679909463449626),(761,3449143),(763,3514655),(764,3547451),(765,1062978720179503218),(769,33853022344527157685223464),(771,3514649),(772,3547417),(773,3416349),(774,3514653),(775,136351656190009),(776,3121439),(779,1425515),(780,136354877866097),(781,113260301795358),(782,3187043),(783,614089290961820442119765762112),(784,2535600816705977789725482202652727),(785,113811198918822),(786,15705260122),(788,1687659),(789,103366643761295),(790,7084369466306188484638),(791,113810192195741),(792,1687726),(793,14315123807345938333762),(794,123709890977992),(795,579410947757369242907366965270),(796,1013431426757615773),(798,15235137650),(800,3547447),(801,3383611),(802,3416379),(803,284755830743754298146871984154),(805,13872496542762679066649),(806,9187460451637516640371),(810,129206576603295),(812,3547457),(813,1121523314097250473),(814,96768432914478),(815,3579060201952221806617),(816,309521584070549411513952895005),(817,14631419994),(818,15052993570294320398402),(819,1058442131310518414),(820,12885426223),(821,932351236409311377),(823,11585118278274758623261),(824,32040223946947669793529928),(825,86446830142529670851600410),(826,963856088674541596),(827,9150512907648506642489),(828,3514715),(829,8338914727845095194738),(830,284755528881373903497283764246),(831,3514711),(833,842268247806033966),(834,8486340044054076768371),(835,1135036313882026186),(836,859166961513258265664530341919),(837,120410617757883),(839,616567892599378012461369319538),(842,837770147146154099),(843,299610809352780439751368302624),(844,3514721),(845,102816485294234),(847,11806208973589243494429),(848,284754017687192385712879280150),(852,16913121404),(853,116562259992721),(854,1950094376806252576),(855,571996610391591634844800704626),(856,1917102),(857,460560846853634004508767567904),(858,3416435),(859,3449203),(862,9298217486069330952306),(863,1121520564580032626),(865,103367400765086945107173401),(867,10551893420373096783894),(868,136354474958935),(869,9150593986729276547159),(872,29319808829440772280672285),(873,842273197621723251),(875,3416445),(876,9298276030114432434290),(879,1134973634403524720),(880,968374535937319057),(881,1121511768487010418),(882,12765561280206010277919),(883,1017928976990388338),(884,11806461178467179749408),(889,76170997591835662578040946),(892,15436873824),(895,38884462666324640790167633822549803030),(899,1121520564311597170),(900,1058472919582457970),(901,12214255649),(906,13023919280029776404550),(913,986405980031377523),(914,990912328974811250),(918,1277980),(923,1053959968669909081),(931,1135026963334570077),(932,11678236702),(936,8043708259925788049435),(937,12618469225971206258775),(941,27808651527870649867649046),(945,15704399896),(948,120410416038030),(952,11843354666614263267366),(959,1008911876157349921),(960,842273747041992818),(961,4543799549294396355838402066047008),(963,113813011087535),(964,1687599),(966,309521584070535900715809177632),(967,129205569708177),(968,1035927981598785678),(969,1058473471284396146),(970,13825916982),(971,8265006121920630620221),(972,1040440377788973170),(973,1058472920455176334),(974,1135012671697158205),(979,106114617434269),(983,104576695600647841765367834),(987,8670811987840037240947),(993,4543799557759496850596632258363447),(997,87971601817647),(998,126456319918127),(1001,119861331779699),(1004,37783211921946417352228890),(1006,129758144454826),(1009,12885549120),(1010,9298023808194401697969),(1011,126457663193152),(1014,869297544567799922),(1020,1058472919918043250),(1023,129208119681138),(1024,7018337710537631101633530939990094),(1025,9298140911124588765262),(1027,15705358542),(1030,1666451723256750181),(1033,1134968685258842203),(1034,9298140884736309698590),(1035,25577393817150391245302906748612852972202871668742),(1036,1134992875521056829),(1037,95668115750942),(1040,581894387828566615445524963443),(1041,8265123215508995792923),(1042,1135024762163830873),(1045,9150566931048664883227),(1046,15436824666),(1049,36574286156377732552253472),(1052,120407261962385),(1053,1035951070201561121),(1056,139098825392161),(1060,9150625516330956480680),(1065,15033172047),(1066,87971601817679),(1068,1013430326775996573),(1070,1884366),(1071,2535600816706162261670368614023197),(1073,36574175444400187866800160),(1074,299616551934913580619228512281),(1076,15704342607),(1077,8523229028602338467990),(1080,12482723887),(1083,1040442576275325042),(1084,990903529190432916),(1087,9298217472873043673230),(1088,66527970205753),(1090,113813011112078),(1091,1884334),(1092,3383583),(1093,2629919),(1094,113813011087375),(1095,37782289463144991374442527),(1096,1117019166458298457),(1097,11437373169657520209951),(1098,104576326562183576145059869),(1099,136354475147353),(1100,10551947470165694996502),(1103,1589806406348177440),(1104,19647110820264355939172366),(1105,1008911880251736097),(1106,15839617250),(1107,3449209),(1108,36574175444400737622622240),(1109,8264979067335235330075),(1110,138554170458236),(1111,8043618185727237677083),(1113,4464580488031405129753),(1114,113810125045910),(1115,26599578134303431016497166),(1116,1008893188418838559),(1117,36574286124865180886564896),(1120,15436333086),(1121,136354475982937),(1122,29319845686888028321480733),(1123,8486484160886587252763),(1124,1058466873409683663),(1125,10604044318),(1126,843800),(1127,1058449279075868826),(1129,1035907085978312785),(1130,711647912471961630),(1131,15704965174),(1132,1035928531555958934),(1133,86441553801713007995387935),(1134,708131022280062442320593084447),(1136,12214255646),(1139,864776897878794299),(1140,711654510548230177),(1141,15436562490),(1142,1884267),(1143,15436611648),(1144,10551947470165694996494),(1146,124807925784691),(1147,120960977592518),(1148,12987016787981905428497),(1149,1008911880251637793),(1150,1013423728900579470),(1152,968387731620356250),(1153,11437526296992653131814),(1154,138554237378735),(1155,11806479192865622130736),(1156,111829881506892948957519927),(1157,118211527385238),(1158,129758144102575),(1159,10551974489564368805902),(1160,102266998014131),(1161,2629947),(1163,1044962122311065775),(1164,19647258394216945615552526),(1165,13023964301730452537376),(1166,932341340871843994),(1167,12214255663),(1168,299616551934913576221182001177),(1169,8633940996796946661425),(1170,1445708812874547232),(1171,29319845686869884500394006),(1172,3121473),(1174,3383643),(1175,29319845736440270149648410),(1176,284753715308100463677694885914),(1177,2580767),(1178,37783211917454912755327005),(1179,9298212975316300472413),(1181,1040449725382910154),(1182,1135036313881903276),(1183,8264857495984155508782),(1185,3383607),(1186,299616551565857086562002796569),(1187,2629943),(1188,19647073926779507122053142),(1189,26297162157928486757777430),(1190,16926990787607296603275286),(1191,3449175),(1192,1292580927314640918),(1193,26599578080260235488083990),(1194,3383639),(1195,2547999),(1198,9150593984536427307062),(1200,9150593972441799458873),(1201,1008893188419747873),(1202,113812004143263),(1204,13825720350),(1205,113262583488576),(1206,13825998912),(1208,96218006151322),(1209,927784407883046935),(1210,12617998514),(1211,309514329630138468605683433504),(1212,1058472370632253615),(1213,96217939001494),(1214,1062978718233223343),(1215,932341340804694166),(1217,18136064257745605194104854),(1219,3416411),(1220,69823399137573463825432678),(1221,37783396492999085485940824),(1222,13960339654),(1223,12987070831177367224352),(1224,15704768542),(1225,1044962120432017454),(1226,1040432130981970062),(1227,1040443126635159694),(1228,7896143326083057901743),(1229,927847086958428193),(1230,16644685944),(1232,8486340029205837258813),(1234,129758144356527),(1235,19647110820264355939139598),(1236,4543799551110257259723393423638559),(1237,981884780364947479),(1239,113812004274351),(1240,15705358510),(1241,37781108803955435071840278),(1242,8265118739953760731278),(1243,15436529718),(1244,990912325283471514),(1245,1135030266030686301),(1247,138554371612844),(1248,123159598211216),(1249,3383667),(1250,3039553),(1251,37783211921949166198521888),(1253,113812742193233),(1254,12618009843414642122777),(1256,711654512695975969),(1258,13872496542212319518776),(1259,309502843506551433487194472470),(1260,9298275992726473170974),(1261,99517682008208),(1263,136343804387383),(1264,19647258443765338347929626),(1266,15772434587),(1267,1058466322848465038),(1268,15772434575),(1269,96216797241383),(1270,1058448728581857422),(1271,927808048926761015),(1272,15034073184),(1273,1116994966531817529),(1276,103915594293390),(1277,96218677321870),(1278,11585073225236054728730),(1281,1693481561116835896),(1282,95667175825457),(1283,1035914782559445025),(1286,138554237534383),(1287,1013428127551529110),(1289,1040449725315760270),(1290,13960339611),(1293,96768768606367),(1294,11437373169657520111647),(1295,1117015867252408409),(1297,105565264421008),(1299,85771571175457),(1300,1013431422864801934),(1303,932356186829086879),(1305,123158188130337),(1306,11812429870),(1308,119311374598343),(1311,123617277192009961460531234),(1312,12765583798203610259485),(1313,41875103907943642026640147687741325342),(1314,9150593984536695742522),(1315,10551947467966604615705),(1316,100617193595030),(1320,14765744338),(1321,16926990841650492131688462),(1322,11806479192865420607517),(1323,29319698144468883111936022),(1324,12987016787981636984849),(1325,134702725243050),(1326,4543710409148386094868209466605594),(1327,29319698112917294823981070),(1328,10551803340134145040406),(1330,15436890282),(1331,1040449725517127830),(1332,12765709902292852490266),(1333,309521584070576447957808676896),(1334,1013413832088191132),(1335,32039412254177977467813894),(1336,9150449851754554531870),(1339,986376289995956366),(1342,29319698112917294823981078),(1343,26599578080272879938953242),(1344,9150449853955188408377),(1346,126456722620463),(1348,27506309415048039130251290),(1350,299616249518986732075724759071),(1352,111612175573142),(1353,1058460275534569670),(1355,126458200187035),(1357,7674741838959682371724),(1358,869290946491195534),(1359,8486475169637500305608),(1361,8670983144970466771151),(1362,1058470169864003759),(1363,1117005963795832910),(1364,8523382168583667310797),(1367,10551929453568162258970),(1368,1135036313882042570),(1369,127005875372078),(1370,2515308503280075497729613917339700),(1371,1116998272918880313),(1372,1116994968679555130),(1373,1121523315976364201),(1376,940939013525403965817992208413),(1377,129206509420719),(1378,10738720918),(1383,96722588789153246367678496),(1384,3911169165216524156934),(1385,1040437628540108969),(1386,127000640020519),(1387,129207784571087),(1389,16912449583),(1390,1040428282691272873),(1391,123616834470152191827386402),(1392,96718677800160054364004384),(1396,1134992875521319005),(1397,14020088505352482938909),(1398,120410416078998),(1403,136354476007629),(1404,11806461196059701379097),(1408,571996609764109550677930729494),(1411,129207382007967),(1412,129207382007965),(1414,11585253399457786454071),(1416,113812742340767),(1417,14905428604010761609222),(1418,103916332564659),(1419,129207784669403),(1420,127008761258150),(1426,123155906691105),(1427,129205234262173),(1428,85769423953953),(1429,136352328237113),(1430,96218408771726),(1431,79172353925153),(1432,69823731201489187250503822),(1434,15705047104),(1435,37782916796570231252451357),(1436,8560329705972183711912),(1438,1121523315238314134),(1442,11806479192865622130720),(1443,11437733490063571353655),(1444,11806479192865622065184),(1445,1035941726299537583),(1448,96722736381093845670412320),(1449,130306826453197),(1450,1040432681274695830),(1451,13825949754),(1453,968388282986971311),(1454,116561924391024),(1455,1058470167984726170),(1457,37783396492999085485949016),(1459,1044962122311327951),(1460,932333094467485841),(1461,1058459723630903455),(1463,93696068076206599713513494),(1464,27808651527885493341773846),(1465,61579160985631),(1466,981871586695659553),(1467,87971601817742),(1468,10551929453568162258958),(1470,711654507393851420),(1471,138554371711148),(1472,1040455773166624934),(1473,927808048926826553),(1474,2398346975798534291481),(1476,12987052816778589241376),(1479,15705161834),(1482,111829918476942290041921591),(1483,129204025663563),(1484,1058472918307430542),(1485,1917134),(1488,1044962121573064870),(1489,1445686270402904102),(1490,1067464173972308110),(1491,9298217483321558515866),(1492,8670902060383414247575),(1493,1040450275608436886),(1496,16912449615),(1497,126458401571015),(1498,129207784546474),(1499,12617969311018801094687),(1500,1135030263950303325),(1502,837756402579406875),(1503,12987070831177165439005),(1508,10551803340134145040398),(1509,96768768688283),(1511,846779546095444138),(1514,1040455773099507878),(1517,102816753819818),(1519,15436341403),(1520,121510666354899),(1522,842269349196808334),(1526,106115355115578),(1527,129206643695786),(1528,1135028616763613340),(1529,972895731106365598),(1534,10588822942266880737311),(1536,136355079987368),(1537,12953026672),(1541,284752505349182113926925770778),(1542,10603585566),(1543,1400667868462891030),(1545,12765664862997775466522),(1548,1058466322915647630),(1549,1013423729169260689),(1550,61577013698615),(1551,963883576465236046),(1553,837732760126152755),(1554,93469629595694),(1555,11812593830),(1556,864791189852258327),(1557,7121294485151041167390),(1558,1058472916629209118),(1559,1044962122311065646),(1561,1058448727910498350),(1562,27506087995559712257204238),(1563,4219253764885110406635521900691482),(1565,11812593819),(1567,8486434619096563007647),(1568,96218006151325),(1569,936862535235526801),(1572,2398324453952576544793),(1574,1058472370632253582),(1575,846818694760842776950768074774),(1578,138553901154417),(1579,1058449279075877039),(1582,123314123386405015691821122),(1583,284755528844462396549617623062),(1586,124806650757288),(1590,111613048217770),(1593,1116958681976791063),(1596,103367622207080622914215958),(1597,1040432130981970075),(1598,1058472920455176367),(1599,123159664525401),(1601,19647258430245742634549270),(1602,1040432681274720431),(1603,13960339627),(1604,1040418382992457758),(1606,11437499272096421175318),(1607,8375664084311025746090),(1608,1121521114201645228),(1610,61577013501983),(1611,16913318012),(1612,15705358383),(1613,96768767647783),(1617,981886980864598043),(1620,12654984380961251581974),(1621,284752808613717738307371589654),(1622,1116979573369020446),(1623,916113412467674390415538610231),(1624,309519768837001462063827255318),(1626,1008925627570028688),(1631,129207784562863),(1635,128655746277440),(1636,2398324455051618361358),(1637,26297162157928485549760526),(1638,1121524412870746278),(1640,309512515282083774287235506198),(1641,4665493998454194643506903682244640),(1642,126454306562076),(1644,15704752156),(1646,8633945479504779223065),(1648,106390084357094681826557981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a195c5ab0f69 0x45438786ef021e 0x9ce2018272821f 0xacc42285ad0f2d) (w 0xdee46a8a42868b 0x4b6096889f11f1 0x69c238846f1569 0xe761f384fe872b)) (q (w 0xef60e683431755 0x1ed44398ae10fa1 0x10921ebc8750fd6 0xd0e1a183bd07b2) (w 0x17ec1c08ad70c61 0xd0c5da802b0352 0x2341fd402b898a 0x28741318343801a))) (q (q (w 0x774178864f1286 0x269a1c0c03d03c2 0xe0419580f706e2 0x11941738ab70f6a) (w 0xdc62d6800e8657 0x27321c0c47f10bd 0xe3630a894f071a 0xb1625682c512d1)) (q (w 0xef6130895701e5 0x1c821f3c6ab0b11 0xc0c65a4425970a 0xe8c1cd842300a6) (w 0x115619484548a1b 0x170a117c1ab045d 0x23a440c80f50c22 0x882289c8750ec2)))) (q (q (q (w 0x144c06f828706ea 0x1b5c30588190ef2 0x21d452a81770c26 0x2224327819f0e82) (w 0x6f4173876101ea 0x2224327819f0a26 0x5de3b082e701ea 0x87436b85070a69)) (q (w 0x27453089b30c26 0x101c390419f8582 0x6f641f8119103e 0x20fa110cc490e41) (w 0xa1e1d282d10956 0x5da173c6df10e5 0x4446584407977a 0x243a283c27f011e))) (q (q (w 0x1ed4162838d071e 0x31fc08987eb008a 0x1d844058721037a 0x1a7a0dec83f103e) (w 0x13444342c589aa 0xf4c163438d8d62 0x21743ff8b9a89ab 0x29041c584aa8a27)) (q (w 0x27f432486790d32 0x145613f82c48717 0x300a298c5d510e9 0x2e41c5855f0582) (w 0x1f444188741070e 0x11cc4928b448717 0x1ba44458b788a67 0x21740268b9a8a6b))))) (q (q (q (q (w 0x328c15d84248abb 0xaec5c244258fa2 0x1d822c4c7d11946 0x1044504591992a) (w 0x1063b0800f140a 0xef22d5c6b51729 0x1f4465185ad844a 0x2adc04e8c828b8b)) (q (w 0x223a2fac7eb0f6a 0x9041ca45fb8232 0x1a442d384a9131e 0x18544448333114e) (w 0x2abc53f8a7d0be2 0x2adc08c85fd813a 0x21cc3da884f0fd6 0x90419d83948bff))) (q (q (w 0x169c2d484a9131e 0x185444488a70d22 0xe560798a7d077a 0x17aa217c1a7085d) (w 0x69c2f745eb834e 0x163e0d3858e8bdf 0x1992305c1a70c65 0x69c2f04611834e)) (q (w 0x17960d385e48bc3 0x2b2187c1a7061d 0x69c12c40ad834e 0x11ee0d3847a84b3) (w 0x7da222c1a70889 0x69c03f41f7834e 0x3060d380c080ff 0x317203ac1a700e9)))) (q (q (q (w 0x69c0004633834e 0xea60d383a88003 0x6fa154c1a70551 0x69c40b41bf834e) (w 0x1ac431e8518834f 0x161606785848ccb 0x19b642e85951735 0x17c3b0832b001d)) (q (w 0xfec53383d90816 0x2d2c0074215842a 0x6d602281b48817 0x49234fc0f11171) (w 0x6b45f041258946 0x2de08680b6835b 0xbda34fc69f1351 0x1f4c53342f7881a))) (q (q (w 0x25e42ce440d82de 0x844f346db910e 0x1ac428e83e109da 0x1a5436d836502d6) (w 0x1c4641887230db7 0x344576801f08d5 0xf9c358471b86ca 0x1d842af81fb0dfa)) (q (w 0x3c05980450fd6 0x114083854106d6 0x5a438d83db0196 0xf741b5800f0712) (w 0xae40eb8bc883f7 0x206c66a87cd016a 0xdae0078107150a 0x23621eec1b50fd5)))))) (q (q (q (q (q (w 0x17c35886bd0de6 0x11ac12684910ed2 0xc4c38d836508d2 0x17c43b836a849b) (w 0x5a4022803d0046 0xd9412687690712 0xe0c332424d8e36 0x93420981cd1332)) (q (w 0x11a423583db0aea 0xc944c6424d86ca 0x841b2888486d7 0xdfc50a43e7849a) (w 0x104e12681fb14a2 0x21fc27e85290a4d 0x7342d884c70282 0x8401380450826))) (q (q (w 0xf9c31a836508be 0x9340fd80cb14a2 0x265431e41418e36 0xdfc0e685b1004e) (w 0xd940108141073e 0x9340fd8a5107ce 0x2654482859c8283 0x1c420fdc021004e)) (q (w 0x1ac40eb8a13019a 0x1f443b0854b10c2 0x5041b284530a82 0x3c06880210166) (w 0xf74022879d03f6 0x1140688107008a 0x1d0418086fc819b 0x30342a087eb0fa2)))) (q (q (q (w 0x17402f800f03fe 0x75e022803d00a6 0x7ee022857f0435 0x33606681d70ed1) (w 0x10720ebc01f0d09 0x32c1b2824d80be 0xc8c2864301819a 0x7461b281d10626)) (q (w 0x742189c90b0735 0xd941f0814103ae 0xf821f3c0cb0282 0x334065814106ca) (w 0x3ac125823a8827 0x2d9c2da814304e2 0x2c24168801f0996 0x14c00c805d07f2))) (q (q (w 0x5bc184893b03a2 0xc041f384131426 0x1141b280cd0196 0xc2444340198282) (w 0xd9423481410e46 0x34c126801901a6 0x221a00cc3650032 0x7c5248309135e)) (q (w 0x34c34582ad08d2 0x640a083650e46 0xa6c2bc8312819b 0x11ac234826f003e) (w 0x640a0836507c2 0xe841a484228287 0x746230829b0646 0x284c0e881d708c5))))) (q (q (q (q (w 0x33400c814106ca 0x1b6a0e8c1430042 0x3340e88463003e 0xa6a066c3650282) (w 0x50c01080cd110a 0x299200cc01906ca 0x107401389950992 0xd940a0801900be)) (q (w 0x284c01387908033 0x107400c805f06ca 0x802066c05f06ca 0x176c19782670d92) (w 0x3cc2f14141801a 0x193c44482670ce6 0x1cb43ce837705de 0x1b244a9414392c6))) (q (q (w 0x50c2e9899101ba 0x258c23183cb0282 0x22140e686ab06fe 0x341cf83a5063a) (w 0x34406980cb0166 0x147461d81f50032 0x1e1c01381f309da 0xd9402f80cd00ca)) (q (w 0x1b2459586368283 0x1bfa0a1c00d04ce 0x1e741bb800d04ce 0x84c45181430ba6) (w 0xe9418e81411382 0x6406880d3073e 0x30ec0fa80cb0e5a 0x7cc276851d02be)))) (q (q (q (w 0x3340328787004e 0x320a0a0c36500be 0x264459a80dd1656 0x17542ee879d0212) (w 0x14740a08c1b0bb2 0x1943c381f309da 0x9c059836500be 0x6406880d30196)) (q (w 0x25445574065819a 0x27446b40cd813a 0x19420e40dd9322 0x3a032c36500be) (w 0x63c5924141869a 0x14c1cc8bb306a2 0x50e3b4805d020a 0x1da402e80531649))) (q (q (w 0x50c24388f6831f 0x1740298351031e 0x12341b541438ed2 0x2c941b284690c6a) (w 0x1da402e80530286 0x50c247818e8287 0x132428e8c988287 0xd942ba84690612)) (q (w 0x26c20c7c065001e 0x332c04341d180ca 0x3c0e88799063a 0x50c3b4803d00ca) (w 0x63c1f08019001a 0x206c1b2846b0796 0xf843b4805d00ca 0x221a043c365031e))))))) (q (q (q (q (q (q (w 0xf8404380230e12 0xd940328769031e 0x8dc0ad89be810f 0x1144392848903ce) (w 0x147c60c8c4d0992 0x9c00c83650a3a 0x326404380d30042 0x161a0a1c065001e)) (q (w 0x63e04380d10196 0x32c0c783c106a1 0x21c010839f01a2 0x1943a4418f86ca) (w 0x19920e8c08701a2 0x841b2806508a2 0x67c39f41d7810e 0x67e2a387b310de))) (q (q (w 0x11b40cf85470f9d 0x75c1ed845f14a2 0x34c0658065001e 0x84509800d110a) (w 0x1c240e8818f0032 0x50c043802706ca 0x75e03286b0833f 0x1f1c42282251365)) (q (w 0x2a8c23689270e76 0x3341e5845f1192 0x34c06580b3013a 0xe941d1831d110a) (w 0x67c0e8818f073e 0x147c2288a13001a 0x841b281d7004e 0x3c48f8143010e)))) (q (q (q (w 0x182a00cc01900ca 0x9844ea82270bc2 0x17c4ca84c880cb 0x126a043c1a9197e) (w 0x2dbc2d341438196 0x21fc289418f8502 0x148c264851f0396 0x9c02d89950052)) (q (w 0x16c4ca88ad1876 0x2084354419f804e 0x9c10b84c30ffe 0x21d20cfc19f0052) (w 0x67c0e5c86f0a76 0x74629f8c94833f 0xbba0ebc5910fd5 0x23c2e241e7894e))) (q (q (w 0x12a2100c72104fe 0x255434c84150b32 0x1d2113c64f0cae 0x12b419e800308e2) (w 0x1a6405880af0952 0x9841de863f0c0e 0x1d6047811301fa 0x12a42568003034d)) (q (w 0x1a6405880f3121e 0x23c08986070bee 0x2242f086008007 0x2bc002807707ee) (w 0x1de12081130162 0x11c419d806500fd 0x243c25484ad0012 0x1824444869d01e6))))) (q (q (q (q (w 0x98c12080770c0a 0x1b3431f864b0b52 0x44c04780750006 0x27bc40740658886) (w 0x16c1018b2480eb 0x131436c407780fa 0x8a406180e880fb 0x1cb45b188a708da)) (q (w 0x1fe221857d0c96 0x1d92044c78f0e05 0x1f4044807f02da 0x175c022815702e2) (w 0xbd4124825304ee 0x1bc203ec541001e 0x14fc37e407f8c5e 0x4a4082812300fe))) (q (q (w 0x41402a8b7680ff 0x1fe08f872d00fe 0x25a2044cb6b0fb5 0x30e10981f100b2) (w 0x176c4c8807d0ec1 0x7140ae8c2b060a 0x84c4b4805902ce 0x1f4465883a80fb)) (q (w 0x161c022870b0186 0x41403f82f9164a 0x44c094811f0946 0x1fe2eb881280fb) (w 0x2ca4061c7cb001d 0x1d240078541020a 0x1c8403ec11300fa 0x73c082862e81d3)))) (q (q (q (w 0x128c59280fd80fa 0x2243f4411f8246 0x150429d853f001e 0x131437340898fd6) (w 0x128c03e83c68253 0x5c6046826482db 0x2dfa0d3c1a90fb9 0x34402d8ba50b96)) (q (w 0x71658381a706d2 0x8ee1aa853f05cd 0x1f6a120cc230f69 0x92615d80bf0722) (w 0x200a125c08f0779 0x93633184731762 0x1c64129c2850495 0x21ac5aa426f844a))) (q (q (w 0x240c4f582a684e3 0x89412987128537 0x94a156c80f0f4a 0x244c3744253844a) (w 0x326c15342d193fa 0xa9e31f86491206 0x1ef2173c667001d 0x23ea17ac7df017e)) (q (w 0x1c7a105c20d0416 0x3c109853b00ee 0x1f42518b250a82 0x48a03bc07d0e42) (w 0x1dc07e84a300d6 0x2154402406b80fa 0x1de035810501fe 0x3f61098203065d)))))) (q (q (q (q (q (w 0x1cec08d86f70282 0x177403581fd00ee 0x177407e8b2480ef 0x1ac0a0807700d6) (w 0x108412d406b8bba 0x131459c40778056 0x3fe2ee8b2481fb 0x211438181170ecd)) (q (w 0x48e1b0849a822f 0x289c377811b0e65 0x80e03582f88283 0x702180c06b021d) (w 0x7ce0f881f3030e 0x39c20183ff14a1 0x121c065810f0066 0x41c101806b020a))) (q (q (w 0x20e4513430980d6 0x20e43774313820a 0xc4c39981fd0236 0x26e208dc10500d6) (w 0x414068811b090e 0x41441c82fe8237 0x46e184811b00d6 0x5ba184c06b0255)) (q (w 0x4bc18443138856 0x1c40c480168613 0xc2417f401780da 0x5040fe406d80d6) (w 0x3104061407180d6 0xb62038c071020a 0x1754385806b05f6 0x414370812f03fa)))) (q (q (q (w 0x30e03680710c62 0x28a45f8801b002d 0x5a00dc04f097a 0x6c2258303006e) (w 0x41402785d5025e 0x6c1e080c28037 0x6e08d806d00e2 0x39c2b988a51735)) (q (w 0x2fcc1ec83ff01de 0x6c0358107020a 0x2cd40888990806f 0xffc07785730a42) (w 0x1ac083810507b2 0x13e013801b0052 0x13c54f89950c61 0x1f9401a404f804e))) (q (q (w 0x3ac073825705c2 0x41c0198105009e 0x18c201ac01b00d6 0xcc01b803500a2) (w 0x41c0fe85d5092a 0x122c1e2801b00d6 0x266a01ac3c30606 0xd408740378a7e)) (q (w 0x3a01ac01b00d6 0xd417c404f83d6 0x80a01ac01b00d6 0xf04087406d8036) (w 0x1ac01a806d00e3 0x7c21140358036 0x3a036ca0f0646 0x1b425740c380b2))))) (q (q (q (q (w 0x41c0168303097a 0x1ac082830105f2 0x39a016c0350036 0xb442e40eb8806) (w 0x3be2ec82f8805b 0x12f4062849f020d 0x6c08d806b020a 0xb6016816f006a)) (q (w 0xec00b802101d5 0xc0c223844b0c72 0xbe4083810f005a 0x1ac082801b006a) (w 0x6e19181cc802f 0xcc223863901d5 0x39c1ff848a805b 0x1b40d64035897a))) (q (q (w 0xd42578487092a 0x13242918544806b 0x94011899b018a 0x12bc54d806d064e) (w 0xd442c84230966 0x4140648033005a 0x1ac083810f002e 0x153409f403b8406)) (q (w 0x12f41e083411336 0xb401a8bf30076 0x41c08780c90066 0x1ac1018017020a) (w 0x12bc03884bc805b 0x1ac0368107020a 0x9cc08740338406 0x111c2588303020e)))) (q (q (q (w 0x80c03581050066 0x28541e081088067 0x5c03580330192 0x4444b440338406) (w 0xb6019802d03fa 0x5c01680630c61 0x41400b802d12ca 0x109c20d8428802f)) (q (w 0xce03e871e805b 0xd6030801f0201 0x12941d0831d1955 0xccc256403b874a) (w 0x11f423d8633082e 0x2de4004826480d7 0x1b604e88891286 0x2e3a038ccdd0e3d))) (q (q (w 0x243c3af407d8032 0x28bc0538a90818b 0xaa427080c681cf 0x16a419e800502f6) (w 0x1b14058858b046a 0x255430486410d22 0x24c0418a570d02 0x2fc2fe4005850a)) (q (w 0xc032863f191a 0xc74073875f0da2 0x1ddc2758285000a 0x20bc0e980331096) (w 0x1c7c40e809300fa 0x21a440480450f66 0x1f42eb89368007 0xf403080c48163)))))))) (q (q (q (q (q (q (q (w 0x31638f80450f66 0x3141d083290b39 0x2c4254869d0bda 0x20240018033074a) (w 0x101409d88788163 0x284c18d89b50802 0x3142ce816f0652 0x2c4256869d0bda)) (q (w 0x202400180330946 0xd4c509859c8163 0x1d7c03187cf1482 0x17b44968a47018a) (w 0x11d4254869d0d22 0xcc40480b10e7e 0x20bc38f80450f66 0x1c4434800300fa))) (q (q (w 0x18e32082608007 0x27f2001c0030d61 0x191405780d701b6 0x323431f863b0c0e) (w 0x1f6112826480e3 0x1f7c41b83f1104d 0x66400740af8e72 0x3165f2800e8163)) (q (w 0x3a063c3f5001d 0x163c35140d78cb6 0x39e30f87e081b7 0x263a03dcca900f5) (w 0x280c2cb40eb9236 0x254c30a831d114e 0x46e04880bf1132 0x1f0c3a680d500c9)))) (q (q (q (w 0x1963cf876d0f92 0x1a9c2aa84df0a01 0xf34238858f04b2 0xccc20a84a9131e) (w 0x29f4453894f0d22 0x2fc30a88890cbe 0x1ea43cf874b1132 0x356142828f0f5a)) (q (w 0x185432f81e30f61 0x1d2c44c80bf0236 0x4ee06a87a90f3e 0x18541ca88a7099d) (w 0x22ca0a0c899017e 0x74c00284df09ca 0x1d64616881b0eba 0x4ec06a80650282))) (q (q (w 0x17fc1164005801a 0x3560af829e80cb 0x15f418784e301b1 0x270c4aa847307a6) (w 0x105206cc98f0d22 0x229c2f9894f031e 0x5ee2ca800e8277 0x6261e9847316e1)) (q (w 0x189a0c7c4d7001d 0x209a0b1c1630bd6 0xba40d841999156 0x2b20d8cc8d035b) (w 0x2d240f3864f00da 0x78e15d822515be 0x7ae50f843304a9 0x1d6a0fec3471091))))) (q (q (q (q (w 0xf4c05f88570552 0x1b2c2198431013a 0x20c2101c00d12ba 0x6c45a4423590c6) (w 0x6c632c86410bf2 0x287a03ec09d00f9 0x1d8212bc4330c32 0x1d3c3b28a711152)) (q (w 0x98604e858c84b3 0x1ecc3f488dd0f9d 0x17941904273905e 0xa7e25784bc851f) (w 0x2d5216cc5ed01ed 0x27400a42e183e6 0xba65fe8b78802b 0xb8217dc4cf10ad))) (q (q (w 0xb42138c16b04e2 0xf413842e18572 0xaec4fe4301811a 0xc0e3f787b910f6) (w 0x49a184c08d0b3d 0x184c3228cd1029a 0x2fc15d83091132 0xc261a7837c829b)) (q (w 0x89418dc33f0779 0x1e84129870e8643 0x274015800c8677 0xc4c006433d811a) (w 0x1e9457088108627 0xd063ed87c1101e 0xe6a1a3c6ad0d75 0xd4c1d2894f0ea6)))) (q (q (q (w 0x23c461a8a5f0c2a 0x29f21a4c3d3017e 0xd3e215884318e6 0x10cc112828114b9) (w 0x30dc1d0435192ba 0xd96219826086c3 0x536447814d001d 0xd0a1b5c7ef10f6)) (q (w 0x226446d8343807a 0xc0c32485f711e2 0xc1a181c0bf0f72 0xdde194830780be) (w 0x14fc37e88970085 0x29f41808a5e8087 0x10c3c4800f154e 0x10e4f883af017e))) (q (q (w 0x132c028c0511731 0x198c021863103fa 0x8043da404396ae 0x2fc156853f0603) (w 0x198c02182ad96ae 0x53429f85308087 0x5342ea881086fb 0xab40218b5706fa)) (q (w 0x5bc52240438cc6 0x27cc45442ad8856 0x1f543e887c7055a 0x8fc51181ae86fb) (w 0x132c28b8994847f 0xe5660d81fd00b2 0x270c2b28c7d05f9 0x15f44f982f10c9e)))))) (q (q (q (q (q (w 0x12fc37687d70412 0x3c0fe83950baa 0x1f441be8541093a 0xbf602187c50faa) (w 0x9c21bec0591731 0x193c01e88890a5a 0xe6605f82f11142 0x14ec007828310d9)) (q (w 0x132a141c8730a82 0xd22043c1fd010e 0xe6e41f800d143e 0x3c404388810081) (w 0x2e642654041817e 0x5f2043c1fd00b2 0xce419b89870516 0xad46098a8902a6))) (q (q (w 0x17ac2f0860b056e 0x11c404b89e114de 0x77c0f0804708de 0xf4c187858d03ba) (w 0x1e6c0068a1f0736 0x3c358861700a6 0x1de44278041010e 0x2fc1c484dd107e)) (q (w 0x11e0b7800c8083 0x22a4043c42b0866 0xe6410486f702fb 0x77c13b823e83bf) (w 0x7f4265837d02d6 0xa0c0208541001e 0x7ea020c2fd0086 0x17c4ca81f1033a)))) (q (q (q (w 0x1894007837d02d6 0x10c02088310a82 0x77e0a685308083 0x1c0c10481850731) (w 0x3c1ca85d506d6 0xbf40ef814d0a82 0x16920c2c0430082 0x8742a78c8504ee)) (q (w 0x1b5c45385670b7e 0x193c32886531386 0x82415d857d1692 0x175425f86f5106e) (w 0x150400781fd072a 0x1040c288351062 0xc04020c04305fa 0x2a0445487c6830b))) (q (q (w 0x22620efc2ad0faa 0xfac35d85ed088a 0x22820f8c2250bce 0x9f42f883bd0686) (w 0x79c15b82b503e2 0x89405f84dd0412 0x6cc287820283e3 0x210c00683d304c2)) (q (w 0xd3a101c7b9044a 0x80c0b783291396 0x16e40f8870100b2 0x215c3bd87b90606) (w 0x3c29d838909ba 0x6140ef80bf0a82 0x304a11fc0430082 0x25c238892d14de))))) (q (q (q (q (w 0x16341878691007e 0x344ae8b890692 0x1dac25b83b502de 0x1374140896106ae) (w 0xfe0ef80bf0712 0x218c04bc3131151 0x1eaa141c6eb0dee 0x341a8809d14b2)) (q (w 0x1a6444c808d07f6 0x193c32b803d1112 0xa0c10482f11142 0x77c05f80f1007e) (w 0x12dc04685ac807f 0x1eaa141c16f07f6 0x341a882611152 0xfc02c860f0506))) (q (q (w 0x3c0ef80bf047e 0x3c40c285410a76 0x25a01fc0410086 0x209c3d488630502) (w 0x10c01f88351062 0x2cac18d403f8082 0x1f543dc80bf044a 0x5bc194814e812f)) (q (w 0x4421b828e829f 0x28745db80bd0832 0x341e98aaf013a 0x22244a18955029e) (w 0x824178849d0c9e 0x2f63b6838909ba 0xf4c04e81370831 0xe84185831d001a)))) (q (q (q (w 0x2f437683c100b2 0x1e7c5408541001e 0x10401f8185012e 0xa0400340bd8086) (w 0xc8425b4097812e 0x302c003413782de 0x2fc04b8137001a 0xfc0208043017a)) (q (w 0x250c2d18c8c812f 0xbc4312864f029e 0x2f63d488310412 0x3418e83190e2d) (w 0x1bd402c830b11fa 0xa042a0800f017a 0x1f1441a88310f52 0x10c020803f012e))) (q (q (w 0x10607881d6807f 0x3c401b4043807e 0xfa01bc043007e 0xc9414f40438302) (w 0x1641b083a10856 0x1504007810f0782 0x1c845be870d017e 0x3408280f107a6)) (q (w 0xfc00b81110216 0x44438b8043006e 0x6d419d4037807e 0x16aa01fc7bd05ea) (w 0x236c2f886130b42 0xf72021c00d04c2 0x306c0874097806e 0x304c007835305f2))))))) (q (q (q (q (q (q (w 0x25c38586890a82 0xfc00b800d12d6 0xbd43de87ef0fd6 0xde07880370fbe) (w 0xfe00780310511 0x57c03b40978a9a 0x4a40a0894d143e 0x1ed455b8b9b067a)) (q (w 0x1f44405883f012e 0xdc65188731062 0x3a03bc0370aba 0x1314144409784e2) (w 0xfa085c00f017b 0x14fc03b410f8a82 0x10840af825a826f 0xcf401586e7129a))) (q (q (w 0x218c0068b9b0062 0x203c40287a50cee 0x43c07881370ea2 0x9c203bc03700ee) (w 0x157403b410f811a 0x11540b74077806e 0x6060528270826f 0x3418e865f0e41)) (q (w 0xd9c4f48a130746 0x254a0c2c83f098a 0x287c18e805f021e 0x328c1bb8307001a) (w 0x43e65181850d62 0x254a037c0bd00dd 0x2d540468307063a 0x20f40f588a904ee)))) (q (q (q (w 0x1ac41bb853b001a 0x1bc24e80bf04aa 0x43e03b8037021e 0xdc087804d0939) (w 0x5342ea81ca830b 0xdc087804d030a 0x18940378830821f 0xfea037c10f006e)) (q (w 0x1f42087c0590146 0x1bc03b818583be 0x287a0dac037009a 0xcf400f81410056) (w 0x20fc3da8ab70dce 0x134037807710e6 0x75e0da8037098a 0x7320efc06f0c1d))) (q (q (w 0x2c642f4870103f2 0xbc40af821d0412 0x3c0ef894d077a 0x226444485410c9e) (w 0x131403b87b9067a 0x6d405f803700de 0x1641ab41cd83ae 0x226453e80f9076a)) (q (w 0x2574454423f817e 0x229c1ce425b8f56 0x57c30a821d0f26 0xcf44a688db0be2) (w 0x3405f84c504b6 0x75c0e6813703be 0xdc02684c5036a 0x12740dac06f00ee))))) (q (q (q (q (w 0x5040468214839b 0x20fc439816f0856 0x287c2ff41d78f6a 0x20fc55b81d7001a) (w 0x2fc0378077006e 0x22a40a841d7839a 0x77e0b7842b0c1e 0x54210ac28111ad)) (q (w 0x85412d815190c6 0x75c12a81df001a 0x75e0da806f00ee 0x342fa82bb0a61) (w 0xcac007805f0616 0x73405f806f00ee 0x43c49141df83ae 0x1504450800f0a76))) (q (q (w 0x3c4185860f007a 0x1754437425b817e 0x235c04e853b19a2 0x95412d800d042a) (w 0x6d40e681d703be 0x320dac06f00ee 0x209c09b81cd90c6 0x20d4418804d098a)) (q (w 0x1bc0da87a90c4a 0x25b4037c03700ee 0x6d603783dc80ef 0x10cc007823f0281) (w 0x1f8409b800d0a82 0xdc02684c5067a 0x1fac3f787bd0fbe 0x1bc0da87a100ee)))) (q (q (q (w 0x1be03787eb198e 0xdc078804d05f1 0x1640c0403780de 0xdc3b18c9480ef) (w 0x331a037c06f0222 0xde03787eb006e 0x12aa037c16b0d29 0x2c220a0c3a708fa)) (q (w 0x2c220c0c3270772 0x6d60788bbd0922 0x220417841d7806e 0x23407988890c9e) (w 0x1534007816b0d2a 0x153455941d783ae 0x68429f81d703ea 0x77e129872083af))) (q (q (w 0x68401b87b5036a 0x6d65ab81d70a7e 0x202c5538b831151 0x6d62ef81b5101e) (w 0x27c20ebc1fd001d 0x10cc1c941b5836a 0x6d405e863083fb 0x540fe81a0817b)) (q (w 0xdc05e867b001a 0x68642981b5098a 0x9b43c989e50431 0x7f6262802b048e) (w 0x2f43d2867b0399 0x68440788051016 0x2f601b81b5098a 0xcaa09dc09d0275)))))) (q (q (q (q (q (w 0x6405e41a18a82 0xdc00c896d006e 0x21d429787d8817b 0x3c29f823b02ee) (w 0x1cb405a80f10a9a 0x2b3c49485c0816b 0x2d440583551022 0x11b424384850f3a)) (q (w 0x9c63d40b5806e 0x2d5c05a84690c62 0xda401b80bd0a16 0x32c45d840b5806e) (w 0x2f40038281067e 0x20cc2a785be800f 0x204432882bb0dae 0x202c3d2834106aa))) (q (q (w 0x2f45ab85d5000e 0xd2a003c0b5133a 0x13142408ab1032e 0x7f42ea8b17016b) (w 0x1c2628037017a 0x6d61ed8128832f 0x1e7429f8bbd0be9 0x175405a8b0901e2)) (q (w 0x65c262867b001a 0x2d605e8037000e 0x255450e80d50831 0x19dc1a0864f1286) (w 0xd2c1e580b50f4a 0x3400a81b50baa 0x1c26281970cf6 0xdc00c8037017a)))) (q (q (q (w 0x1c3ed87e3000f 0x744003c0370032 0x6400380f11336 0xdc00c896d006e) (w 0x119c091824e800f 0x1c5cd40158196 0x184421d83a8816b 0x1f205ec1410ac2)) (q (w 0x250c03685eb1626 0x1b611282ef0c9e 0xde01b80190169 0x2d655b828104a9) (w 0x77a065c03711d5 0xa9a06ac82d017e 0x22842fb812383ea 0x50614080bf11e2))) (q (q (w 0x65e4a186430535 0x2b7c25584710c21 0x193c34882f10ab2 0x10fc0a0803d032e) (w 0x22a442387750876 0xb4415a80d50a7a 0x125c4db82250502 0x1be441680bf110e)) (q (w 0x35601b80cb0b8e 0x2172096c2090259 0xdc06a81418032 0x1b5c2b1812681ab) (w 0x193c3288643125a 0x175464b41978576 0x241206ac0d5006e 0x221c0dac85d0b72))))) (q (q (q (q (w 0x35601b80d50b3a 0x3540e6c03711dd 0x74636083ee81ab 0x7f62ea84970df1) (w 0x856473853d1341 0xb42c982450035 0xa9401e821d0326 0x222432180f50546)) (q (w 0xbb4641864f011a 0x2b7c2ab81d08037 0x746423877510c2 0xe841ad832316b9) (w 0x8143014219873e 0x11bc23886fd087e 0xe9414386ab095a 0x74429e805f0432))) (q (q (w 0x229c327869105e2 0x221c42e86151112 0x48a0e8c2810b3a 0x193c2c982f1043a) (w 0x221c44485f703a2 0xf942e841238502 0xb43c88323061a 0x3cc07a808d007a)) (q (w 0xadc10a802f0246 0x217400d82b3056a 0x2fc2ce88ed110e 0x19200dc9b70502) (w 0x6c006825710c6 0x3542e380f10df2 0x32c05f8037136e 0x171c0fe882d0baa)))) (q (q (q (w 0x6e01b8c97006e 0x502016c0b3044d 0x334a00dc01b006e 0x6d42ce40658a96) (w 0xdc0788065001e 0x320a00dc01b0196 0x50400d402d805a 0x281a00dc1cd006e)) (q (w 0x170a032c8cd01e2 0x192065c45b172e 0x23bc00d8111006e 0x1962e9801b806e) (w 0x288c01e82cd035d 0x2346138b9903ea 0x245a06ac16b00de 0xbc206ac0d50996))) (q (q (w 0x101a088c27d040e 0x5da091c46d0772 0x540bbcbbd15d2 0x140c28580f10246) (w 0x48e5cc800e802b 0x5600a803d0096 0x14142d9817f035d 0x22242bd81be82ff)) (q (w 0x23413586c70b6e 0x11341938b3d09ea 0x6be285846d0772 0x6ba028c05101a9) (w 0x5dc58481430662 0x144007804b0e42 0x3c4427887506d2 0x71a025c01b0a16))))))))) (q (q (q (q (q (q (q (q (w 0x131455d870706d2 0x5d40a3816280a3 0x89464680bb04ca 0x5bc224898881ab) (w 0x163c589414389ba 0xf3c199801106de 0xbec20b84ad0952 0x1140dd4011916e)) (q (w 0x58e2ee832e828f 0x1a4403e81750021 0x222445385f3129e 0x2745bc8a530c2a) (w 0x1a6452c4011844a 0x354000863f02ef 0x303c13240018176 0x3a004c0090016))) (q (q (w 0x2e6c3c480310446 0x2a743208b468017 0x22ec2d383af0d9e 0x25cc3ca40bb8946) (w 0x5ca06ac0450032 0x2f635280bd0982 0x1de442788750bde 0x25404d80d50a7e)) (q (w 0x175c11d862909ba 0x2c0228795044a 0x294a04ac019133a 0x1d405d409b80ea) (w 0x175c11d809b007a 0x1e541128789001e 0x644ce800b008a 0x6dc2df4075812a)))) (q (q (q (w 0x9ec32286d7057e 0x26e07b8a530c26 0x1241c780ad14f9 0x213c43a80bd0136) (w 0x25403a853f0ef2 0x8ec31484dd133a 0x1143ca82250bae 0x225a024c0190016)) (q (w 0x12403acaa70a7e 0x645ab80190946 0x2562ee89f08093 0x1632024c0190092) (w 0x1144ae87a904ce 0x21ca04dc4a301e2 0x2aba056c83106ca 0x243b980f90002))) (q (q (w 0xe240088261007a 0x80a000c225013a 0x150400086cb0866 0x3404d80ad0a76) (w 0x61c484a3008a 0x328c004c1df10e5 0x1bd40bb86b88023 0x1641e581b30ad6)) (q (w 0x10ac1c483fb14ce 0x26e2a0800f02de 0x284c49d80591969 0x15f441a40ad82de) (w 0x1ad444c8567106e 0x99431f863b0bee 0x2b4c6008ba102be 0x23457b80ad0a2e))))) (q (q (q (q (w 0x150400785d70136 0x132c112850b0022 0x5bc0c184b7097e 0x12426e80450002) (w 0x262c3eb40018946 0x1f1415687d10bae 0x128c02480010faa 0x29a418b85528003)) (q (w 0x1a441e5892d0696 0x1eec239898f125e 0x25743d488af0bae 0x128c024804511ae) (w 0x287c00287208023 0x1ac42a0883110e6 0x27425180f1001e 0x55446d409b801a))) (q (q (w 0x128c31281cb03d6 0x11404d85d70ff2 0x4024800d0022 0x43c02f89b48023) (w 0x5bc19481370c7a 0x128c07880450022 0x1438640118002 0xab4262833d026e)) (q (w 0x1f543e2879f093a 0x3c402280010022 0x2042000c4a30092 0x9341c8880b16c6) (w 0x198c05f899d0bae 0x2a9a002c0490002 0x142eb824d0722 0x1240008663017e)))) (q (q (q (w 0x2832002c00116ae 0x1e240078b9b0062 0x600080050bae 0x1ed465180090fa1) (w 0x3c2a08049008a 0x6641378842800b 0x20fa004c00d029e 0x460078541071a)) (q (w 0x160008049000a 0x2fc0c182250085 0x1894265849d01ca 0x26e2ee88268087) (w 0x13041b683ed01b5 0xf245b88335099a 0xf4c13080cd0366 0xe2404e809b017e))) (q (q (w 0x74c26e8009044a 0x51c021850b000a 0x45f680490002 0x1eac02688d6800b) (w 0x1c64142811a8013 0x209c19788431186 0x40028009001a 0x262ee80450092)) (q (w 0x2409b84c502c5 0x1f1a004c0050002 0x124004849d009a 0x252002c0050002) (w 0xb62000c0050002 0x12b405f869d1356 0x176c000400594be 0x2607087c68003)))))) (q (q (q (q (q (w 0x2a342ee807f107d 0x15043e888731062 0x34022870b0032 0x176c0078001002e) (w 0x126320807c8087 0x8aa03ec479058d 0x7ac344845d0a22 0x39405f83d30066)) (q (w 0x3404e8625065e 0x1143858225002e 0x2565ba882680ff 0x64c28c83531261) (w 0x7e433381ef0a72 0x5c006821300b2 0x1662eb80450e16 0x1ae4217867f189d))) (q (q (w 0x45c5468caf08ee 0x175c02c8191023e 0x133405f809d01e2 0x1fc28583d30366) (w 0x5c006838903a6 0x1a8c022870b044a 0x2541e981b30982 0x5c00684dd01e2)) (q (w 0x1c2c11281d30712 0x16603f850b008a 0x12fc0c680f10129 0x89403f80590a16) (w 0x5c00680f10012 0xe2402280010e16 0x176c00c804303a6 0x10e3c480098bba)))) (q (q (q (w 0x27c45cd878f023d 0x10c00780090002 0xcc41e40098bba 0x442a08b728067) (w 0x460048001001e 0xcbc019811303b1 0x6400885d701f6 0x3a004c0090002)) (q (w 0x2e6c3c4811f0f1e 0x1774000800913e2 0xe001883c8003 0x2412004c0010b39) (w 0x24000885d0bae 0x2422000c001110e 0x30fa004c09f15a2 0x1c92008c91d004e))) (q (q (w 0x9e554835906fe 0x10ac21980470eb9 0x1d9c27b8b630a7a 0x175c11687650ec2) (w 0x6400087570bb6 0xb4c317872c8087 0x20c443a87d110e6 0x1661948b10808f)) (q (w 0x1fe34982c10755 0x11404ac217110d 0x130c47a8ac28137 0xd601a8129141a) (w 0x2c5433589db0609 0xaf400f8911046e 0x11c02c84c50252 0x26c01a800f0a82))))) (q (q (q (q (w 0x176c0218019008a 0x23452b40478bae 0xc741d2800d143e 0x2c4450a80590202) (w 0x167429d897100b6 0x11c19780030d62 0x11447080430bb6 0x27945af40438002)) (q (w 0x1660008968808f 0xf8204dc1c5001d 0x67a056c0d106d2 0x57c39680b313ae) (w 0x130c3d38971011a 0x1e24112800f158a 0x10c2eb896916ae 0x10c5cd40bb8002))) (q (q (w 0x186a05dc0bb017b 0x33600080bb0086 0x3340218031008d 0x2382018c0bd0176) (w 0x11401880438002 0x10e02280428063 0x176c3b284ef16c5 0x642eb8767102a)) (q (w 0x11e00087570ec2 0x1f5c3ea847f16c5 0xa142a140bb8fa2 0x2ea05ec8350e2e) (w 0x5bc44840bb9572 0x2b0443340cd8856 0x24b434e85f9105a 0x35634986d70d22)))) (q (q (q (w 0x68c06a8b3102dd 0x33629e872d019a 0x1a4405e892d1129 0x230c17b81a30c7e) (w 0x3c03080cd001a 0x1cb405d87470a82 0x21d41698830817b 0x1cb405d80bd10e6)) (q (w 0x2f632681428177 0x1bb41da8783001a 0x35425540cd91d6 0x3563a388d30e7a) (w 0x10d441284d50e2d 0xc3a06dc7470cea 0x522070c7390e56 0x3234132858302ea))) (q (q (w 0x24c15085c10a56 0x20dc38b82c115d6 0x20340708895044a 0x192435c86dd125a) (w 0x68c17b86910c7e 0x35405e800d01b6 0x3c03080cd044a 0x1d1c1c485410a7a)) (q (w 0xdd42208670819b 0x37c5208bbf15d6 0x183433c86990daa 0x19bc1e886490c86) (w 0x20c416082c70172 0x904390874110ea 0x2ec06687d1109e 0x11400c85d70e8e))))))) (q (q (q (q (q (q (w 0x4c409a850b0712 0x2f205dc031008e 0x1be42a0800d127e 0xb4c163884307a6) (w 0x209c2eb88451376 0x20fc39d82250032 0x11c09880bb0f8e 0x2642023c3890062)) (q (w 0x3205dc0470002 0x33644b818304d2 0x33405e82df0019 0x23b429d80610032) (w 0xc02284cb0d62 0xc405d8131008e 0x164023c047065e 0x22ec1c084d880b3))) (q (q (w 0x8ec3968075133a 0x4c42eb8b570bb6 0xc402c8135075e 0x11e02389f1008e) (w 0x150402cca0d001d 0xe1427f40bb898a 0x1a742bd84d10bf2 0x2cdc5df89210a4a)) (q (w 0x2ba444b88730582 0x2ec3e8872110ea 0xeba05dc72d098a 0x25405d83a50caa) (w 0x11411681350262 0x175c02380310002 0x1fe400740bb8bb6 0x1be44f88541019b)))) (q (q (q (w 0x2ee02380bb107e 0x72c05c807f0951 0x1d1c312889719b2 0x127400c81310bae) (w 0x429d8b9b045a 0x2ec00180470062 0xc605d832f0bb6 0x11e39386c3106d)) (q (w 0x1fe43680830e3d 0x3a041c213001d 0x6a400740bb82ca 0x36e0ce800e81ab) (w 0x3a06fc1ed001d 0x5ac00740e1834a 0x16e02d800e81e3 0x3a02ac055001d))) (q (q (w 0x17c00740f783d2 0x186030800e80bf 0x3a07cc167001d 0x83400740fb8422) (w 0x44e0cd800e821f 0x3a08bc9af001d 0x27e4007411b945e 0x4d6261800e8263)) (q (w 0x3a0a3c9fb001d 0x7e4007414992fa 0x58e5ad800e82ab 0x3a0b2c6d3001d) (w 0x2f3c007416795ba 0x5ce5e5800e82d7 0x3a0bacc1b001d 0x25fc0074177984e))))) (q (q (q (q (w 0x66e50d800e8323 0x3a0cec995001d 0x6e4007419f921a 0x696647800e8347) (w 0x3a0d4c289001d 0x25c400741af920a 0x6d64bd800e8367 0x3a0dbc21f001d)) (q (w 0x233c00741b9954a 0x6fe48e800e8377 0x3a0e2ccbf001d 0x27b400741cd98ae) (w 0x766642800e83a3 0x3a0efcba9001d 0x188c00741e9859e 0x7b65b5800e83d7))) (q (q (w 0x1aba0f7c9a5001d 0x161400741f983a6 0x80e620800e83fb 0x3a054c0a9001d) (w 0x2084007407380e6 0x81e161800e840b 0x3a040c081001d 0x2b0c007420d887a)) (q (w 0x38e071800e8423 0x3a109c217001d 0x2cb40074215875a 0x86625a800e842f) (w 0x3a10fc345001d 0x19b400741fb83f6 0x7ce0f9800e8447 0x3a115cad3001d)))) (q (q (q (w 0x82c00741a7834e 0x3f60e980fc8417 0x3a0bfc17f001d 0x265c007406f80de) (w 0x8ee621800e83a7 0x3a008c011001d 0xddc007423f872a 0xd601a800e8483)) (q (w 0x32007c077001d 0x44604077802e 0x93e4ec8b94848f 0x119412380450425) (w 0x114008880684a7 0x94c1238031020a 0x4612980030a8e 0x3a62a080e9107d))) (q (q (w 0x13dc29d8b631911 0x1d9c21989690032 0x43ab87610eca 0x176c008803100ee) (w 0x2b400540018bae 0x40188003002e 0x2e00c86290032 0x7c23984590251)) (q (w 0x287c43a80b3011a 0x15045b4866b1062 0x2c03b8017023e 0xc408285d7006a) (w 0x11400885db0002 0x1140018035069a 0x40088031020a 0x20c0cd400b8bae)))))) (q (q (q (q (q (w 0x4142a38011823e 0xcbc00580010062 0x1312005c00b0a16 0x4201ac4bf1212) (w 0x401881050f12 0x10c00589f10016 0x2e56a858a8003 0x260a000c5dd0001)) (q (w 0xf4c4a5401182be 0x2340af8625063a 0x400d88c08063 0x30606081528087) (w 0x25208fc00111dd 0x1be204ac04304ba 0x9741094125824a 0x66e2e9809482a7))) (q (q (w 0x11cc109c51b03cd 0xaec29e882d118e 0x80462a800111de 0x23bc42e88c10032) (w 0x23ac0cd80010df2 0x2ac2a88976848f 0x219c15d84730a36 0x2c340c842538a7a)) (q (w 0x32c4327808d0c86 0x307412ac2bb168a 0x1474416825310ea 0x91c37c88ef10ba) (w 0x13240cd800111d6 0x4204424788ca 0x496092811e84af 0x91e04a85d9048e)))) (q (q (q (w 0x50441682530849 0x47c37c822d192e 0x1764123819b11d6 0x9fc075411f812a) (w 0x47a075cc7f0e42 0xc74446411f82a6 0x47e232811e8283 0x29da0a9c00105f1)) (q (w 0x41417f812b00aa 0x1764092811e8337 0x9fc1254095812a 0x1f840c487de823f) (w 0x236c4998126824b 0x1d3c04e8124824f 0x9fc0498062824b 0x211402387270d02))) (q (q (w 0x11e11280010fe2 0x1c3c61484350cf9 0x11e02387d680c7 0x62613f80931961) (w 0x8b617689471125 0x61600081850f79 0x1d943ab843304b1 0x92e12c8756848f)) (q (w 0x317a108c3290421 0x2cac3878c290076 0x1f843ef8433061e 0xe2412e876f0fde) (w 0x8d441a403b80c2 0x8560538214846b 0x8d4413425384ba 0xae42ac81e6846b))))) (q (q (q (q (w 0x287c3a2882b00f2 0x8d41e98001010e 0x218c3a24079801a 0xf4c03c86b305ba) (w 0xb8203cc00d046a 0x1e4421873b1046 0x91c01d825300f3 0x6426e850b001a)) (q (w 0x97404a8007030a 0xee04a82110002 0x9743ab84ef0495 0x6160008095000e) (w 0x120a03ac07513e1 0x52c57c825f056e 0x1bf439086590c82 0x134c2c0869d0ef2))) (q (q (w 0x267445d84ad1152 0x4bc1d78b2b00ea 0x27c411284dd04ba 0x2e605c82d08297) (w 0x1d4454838b1015 0x27c40a5899d0502 0x2d5c0c2809b12da 0xee04a80010076)) (q (w 0x53c000800712d1 0x4cc101414b812a 0x267416986a8830b 0x2d5c0c2872d0cc6) (w 0x53c0a5809b0baa 0x2b820a5c03b012a 0x17543b3824f138a 0x1d9400680190eaa)))) (q (q (q (w 0x1c3a6874f12d2 0x52c01d8001012a 0x92e2ea803a846b 0x6412583090fad) (w 0xec5ab81850e62 0x43de87d5046a 0x1f7c03886a08497 0x30a439980190872)) (q (w 0x4cc09c87db0e1e 0x1fbc3f580890a7e 0xb12038c25d001a 0x4e6140873509b6) (w 0x1c5c39c80930a29 0x1c1405982e084a7 0x96604680930322 0x18fc382867f18f1))) (q (q (w 0x94c12c8c8d058a 0x1d1414e82c484a7 0x2e43a0425384a6 0x198c09c853f11ce) (w 0x277c0c28253133a 0x8d41258071015a 0x52c006803b0002 0xa8448982ea8077)) (q (w 0x30942dd819303ea 0x417c803a80e3 0x188435b82288173 0x1d943b3824f0576) (w 0x1dc00c87550baa 0x1d3c12e87650c5a 0x1c3a680b912d2 0x2e601d8001012a)))))))) (q (q (q (q (q (q (w 0xa406a82050269 0x5b44f84139837e 0x73a102c0010297 0x41409c872d023a) (w 0x405c80890406 0x1e3201dc03b020a 0x21c401d4089881e 0x4334803a8173)) (q (w 0xca402e89b48273 0x15a114c78902de 0x1d041628789011a 0x1c6068229025e) (w 0x15041408001012a 0x15e01d81390172 0xd41f4815f09e5 0x270c45389030822))) (q (q (w 0x193c329894312aa 0x13040ed85ce8453 0xbc415a831f0c3a 0x142c1e982290dd2) (w 0x8a6140822509ba 0x287c11480ad1061 0x213c41f8057001a 0xec60685410ef2)) (q (w 0x2e40008095000e 0x15e01d83b70272 0xf5a056c14f0f11 0x342ea88750112) (w 0x9741408541015a 0x89400080950076 0xedc09c80570172 0x5b41a640578076)))) (q (q (q (w 0x15c000803b0113 0x17e40ea8906815b 0x75615d86590c82 0x159c41884bf0a39) (w 0x1b7c0ea86bb0ad2 0x15043c485d510ea 0xa0405680b9044a 0x4e402b80770076)) (q (w 0x2201dc03b076e 0x32c40ea80990d76 0x15e0fb84aa8013 0x26604f816104c9) (w 0x13144f280a70369 0x4dc03a8b00813f 0x1084595808d098a 0xac12e80010252))) (q (q (w 0x4dc4ce80950076 0x1c61685d5013e 0x97404a84c50002 0x7e401540078076) (w 0x142407e402b898a 0xf7c11b831502ae 0x1e2428e8129057a 0x1c03ac02b098a)) (q (w 0x1e12e80950076 0x97403a84c500b1 0x1e00380950076 0x1a4436a805705dd) (w 0x654060403b8c9e 0x190c04c82a10546 0x47c38c40579286 0x89400087e10332))))) (q (q (q (q (w 0x174c00340758f8e 0x1a1a04fc93d0133 0x27e04c809f06be 0x25a44b68507039d) (w 0x6240e7409b8136 0x69c00c8788814f 0x2e604c8539015b 0x25b411282bb0c8d)) (q (w 0x11a405986a916ae 0x2d4c1c18aa90796 0x40568275137e 0x27c25f8099012a) (w 0xbba04fc0b906be 0xec42ac8611147e 0xc3c2558431085a 0x1a440b684730222))) (q (q (w 0x115c346892d0cb2 0x1f5c3e2847307a6 0x1f243de87d10f8e 0x137428580010eda) (w 0x1fc2056c099012a 0x63441b40b9824a 0x146c03640c18ece 0x78c2b5806b07aa)) (q (w 0x9f4340869d0d76 0x168c11681b104f2 0x20c441487550ee6 0xaec112825d001a) (w 0x1d8428d834680d7 0x1ac0938473006a 0x89400684dd0a16 0x209a01ac2bb097e)))) (q (q (q (w 0x30401a8757024e 0x894006850b0172 0x50420c4035897e 0x1a442f6895516f2) (w 0x19c41d884ab0d3a 0x7ba036c389013a 0x84a07ec0990a72 0x9341248201017e)) (q (w 0x27c4354896d12d2 0x2645ab80010cc6 0x2344a481ce8223 0x67c0da815f03ea) (w 0x25b44528573026a 0x14e404f80010222 0x3f40a580fd0132 0x128409640fd8002))) (q (q (w 0x1f5c3e286ed08e6 0x43de87d10f8e 0x41bd8756823f 0xf41d28004824b) (w 0x2f449d80750856 0x1c04a825d02de 0x1ac0f18492800b 0x20a441b88270ee6)) (q (w 0x1c0a035c00d1062 0x1df442d887503e2 0x57411e806b024e 0x3401a80b9036e) (w 0x142c0008125000a 0x1c2cd809509ba 0x47c112835b0712 0x26404f80fd02aa)))))) (q (q (q (q (w 0x152422785b6806b 0x16ec10d8a23030e 0x428c84e709da 0x114405e811b02aa) (w 0xd41ad831700c2 0x3f404f8099000e 0x40aa82ff012a 0x57c5d1403581fa)) (q (w 0x73c13f807105da 0x213c0d6407180aa 0x25dc34e851b0bf2 0x1c41d784ab0a66) (w 0x27c4354824d0576 0x1c611280e30cc6 0x344b680a70d51 0x45ab811100e2))) (q (q (w 0x1c604c80950a16 0x1c203ac00112d9 0x27c00080350296 0x20c44478760806b) (w 0x21c42a087eb10ea 0xea053c0990002 0x10c413c827d00ae 0x894187842d0012)) (q (w 0x2f2004c4730576 0x20c4004800d00ba 0x1de442787eb10ea 0xd3405388710a82) (w 0x25426e850b0002 0x2241c48099000e 0xee3c480098002 0x49201ac09f006a)))) (q (q (q (w 0x5541ad8005800a 0x1c04a835d01c6 0x43de80190132 0x15c031800c80af) (w 0x1f843f887df08e6 0x6404c825d0002 0x10b41a9806c80af 0xf4c18780ad0862)) (q (w 0x16bc1ae874d001a 0x47c239810f02aa 0x1f443e387d70f8a 0x1374285876d0f92) (w 0xe2404c8007012a 0x18e00c803501b6 0x18406183970009 0xca405e835d1526))) (q (q (w 0x6404c8007012a 0x10c4154400580c6 0x98404e861d0eb6 0x1d9c1e984c1017e) (w 0x89442d88370182 0x8b413c806a80db 0xaec0068225024e 0xdec06182e680d7)) (w 0xd426e806d00d6 0x18c2858057001a 0x26400c80050712 0x36c001012a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,128657894416490),(2,4766920918983142994056349055565856),(3,136355213951031),(4,581899526353739911958901481519),(5,767592644287603506904402681881),(6,1753174),(7,69823362221554121311395886),(8,50474866843942231130456086),(9,12215115830),(10,1544941850581959660947014195962460986667405846546177327135),(11,1761313),(12,1794255),(13,136352328269855),(15,14161666199),(19,8523382168583600185458),(21,71032915266497704507621423),(22,436958948710481234456654919306464085663766),(23,1139545409791606890),(24,4746623649261840723458704741425202),(25,128657893703713),(26,8670978623226145300535),(27,1117019714067316767),(28,1121499123834839191),(29,71032657025591466959233071),(31,9150625505335839703086),(32,105560632729631),(33,136354878406814),(34,1581239),(35,623989487689348231628436725815),(36,130870463116266168224366623),(37,12656077817972075716247019450080362876453195411997772627574815),(38,1058472921126355058),(39,792727004046802990),(40,9187537021628080119922),(42,87420906364974),(43,4766920916564516271792383815172128),(44,138554237534254),(45,10671480878),(47,13892706350),(48,113810124955694),(49,4766920916564516271789085280288800),(50,139101107339295),(51,136354878382177),(53,1544923141807944379268119198981783147413392751896551489567),(54,39050616148496518885172905224255684640),(55,8523233532199884972078),(56,4766920919889800465279173517492256),(57,69823841746828046554710062),(58,13825949760),(59,704545),(60,22655851419628652084124183081811287031147103969312),(61,284753715345052498620337020950),(62,4612095891077415190557),(63,103372308216011947134992439),(64,9150517408498549981230),(65,106114751537198),(66,129205167079583),(67,1040445321497026649),(68,123158187597857),(74,129208052826167),(75,1040432129304018990),(76,139103993020471),(77,4766908536862113369078896133595182),(84,1013397337668722734),(85,37782916774043986778521632),(87,623989487689375270816709279792),(88,106115422855214),(90,74962034757124693277745207),(91,3579082731498452017181),(93,100616656707630),(94,75264155648675650097758323),(97,113809185431598),(98,842268248410013742),(99,1058448728111824942),(101,7708172374925484602595248007774234),(102,1058472919917543470),(106,15771983918),(107,1121523314097201198),(108,170161290366645055612344402610657182367776),(109,129204227498030),(110,1053942378966736919),(111,96768433111086),(112,12550758446),(114,16644915320),(115,614089292142457112030476132416),(116,15032770593),(117,37222724627151689222149814345129189408),(119,136902083854369),(120,127005875298350),(123,94019452526638),(124,127004935774254),(125,97318121644078),(127,106113476460577),(129,127006882013353),(131,105563720744993),(132,864778000343892001),(133,9150643533478244532270),(135,97318390079534),(137,11611234350),(138,86871082803233),(139,113812004274222),(145,1058472918307160110),(147,2535526531840143661293822783258655),(148,8671010161618616500338),(149,123158188490785),(151,10671595665),(152,103915459821614),(154,129203757637678),(157,1042382087327481035551121268767),(158,1058472918306521134),(159,127005874454574),(161,9187518998432672448654),(163,93469830922286),(164,1062978718233223214),(166,571983611118188938019704406047),(167,1058472921126330575),(168,579423642696077408315296374816),(169,123157785853985),(172,1917007),(174,12081004712),(177,968388282986971182),(178,842273196212117550),(179,1040428282355720238),(180,102816619053134),(181,846779546095403054),(183,127008090284239),(184,1396198901304148006),(185,96768433020974),(186,1013423729169014830),(187,11812519982),(188,111611168940177),(189,1058472918575366190),(190,571990864525631769989467275296),(191,41376988312012245544138069744722796590),(192,8671010166568365121693),(193,9150625516333104226419),(194,123705729720366),(199,8523413693231168675886),(200,932332544376094766),(203,6510963002542203947807878729392159),(204,8265123232001669980187),(205,8265127738904060215329),(206,1040432130646196270),(208,74961038587844394049863711),(209,102816283992110),(210,8375664084310824402990),(212,1117019716348993582),(215,138554237378606),(217,87971601793070),(218,87421510402094),(220,1058470169864003630),(221,1058449279075696686),(222,1008923978100883568),(223,932333094467485742),(224,98967926169768),(225,9334894774494520754291),(226,129207784562734),(227,1058470170803470504),(229,16913350780),(230,1058449279075876910),(232,1058448728581586990),(233,1040443126634889262),(235,74961924229784845293609006),(236,1040432681274720302),(239,8670902060382340440110),(242,1916952),(243,284745856294081232413839851546),(244,6899793932026177134622),(245,113810863341614),(246,1058459722624262190),(249,833264898251276334),(253,56221802917642936028913710),(254,12550660142),(255,105562780344367),(257,87971601817646),(258,123159128260641),(259,136351992184878),(261,8264938577274283081761),(262,1049437680767713326),(263,100063075033111),(264,1058472920455176238),(266,963870386487009326),(267,91269868142638),(268,8523364149784963440686),(271,76170591641860599120896046),(272,4132363436726509944863),(273,113262247952430),(275,794823699591872109683300106262),(277,1040437628204556334),(279,138554237534395),(280,100617462112370),(281,102816485367922),(284,6936818044912748806259),(285,936862535235280942),(287,5030609578013479253965474282496046),(288,1040449725315604526),(289,15200680102428179562528),(290,1139539912234213546),(291,614085966415816501887655739422),(296,1121499123901980838),(298,34396999603581447663984877361535762464),(299,123157785034785),(307,117659959279639),(313,47524647472957889377966116950988480543),(328,940939013525403961419945697309),(330,1099007517198532722),(331,2398324453952106733582),(350,1017933376915914866),(369,8458388797232750554108603306311706),(370,9298023808193931911324),(372,26296202859673312393682958),(377,37783396492986990186684445),(380,123158188507169),(383,123158188392481),(389,1040455223410811022),(391,156547503123621811077211596800599508926496),(392,1121523315976560841),(405,614080828111832955135581224991),(406,8486484176836486152307),(407,15705309280),(422,15033172015),(430,1121523315238363340),(433,96721149830542548432846878),(440,103366643654702),(441,1135036313881780394),(444,113813212414094),(451,981870488190722141),(471,123159127916625),(473,1058448728715903022),(475,16643981359),(478,16926990841650492131721238),(479,129207784521915),(494,12886401088),(497,119860996235379),(505,50478224155869445255217178),(510,15100985398),(517,1035941726299537454),(518,8523377664983972364403),(527,119310837670039),(562,1884207),(588,842273747646120104),(590,15704997946),(604,8006819281975267950734),(610,129208120270962),(612,15436898419),(613,15705333875),(632,13825703964),(636,1058472920723611762),(637,136905640812658),(638,8265136754352538648718),(639,134155586650226),(650,284745856257169717222252421142),(653,37783101264017565484982304),(666,299607786041985620508739362830),(667,1916975),(668,138554371571884),(685,1445719259778662482),(687,864793393506418749),(694,6899906535768945041562),(695,134705409581170),(696,124808731189362),(697,129757607059571),(699,106115557187752),(708,539798076791228337436114542617),(710,284753715345052498618726211606),(718,1917158),(727,932341891298746414),(733,96768164479022),(734,1053965472469172313),(740,1139535512979595432),(758,3547423),(761,3449143),(762,5030513005690957106148773049131034),(765,37782510941170765541007391),(786,15705260122),(789,103366643761295),(791,113810192195741),(801,3383611),(810,129206576603295),(812,3547457),(814,96768432914478),(816,309521584070549411513952895005),(817,14631419994),(820,12885426223),(833,842268247806033966),(839,616567892599378012461369319538),(842,837770147146154099),(843,299610809352780439751368302624),(844,3514721),(845,102816485294234),(847,554663031141388825649828298783),(852,16913121404),(863,1121520564580032626),(875,3416445),(879,1134973634403524720),(881,1121511768487010418),(882,12765561280206010277919),(884,11806461178467179749408),(892,15436873824),(899,1121520564311597170),(901,12214255649),(906,13023919280029776404550),(918,1277980),(923,1053959968669909081),(941,27808651527870649867649046),(945,15704399896),(952,11843354666614263267366),(959,1008911876157349921),(960,842273747041992818),(964,1687599),(970,13825916982),(973,1058472920455176334),(983,104576695600647841765367834),(987,8670811987840037240947),(1010,9298023808194401697969),(1011,126457663193152),(1014,869297544567799922),(1024,7018337710537631101633530939990094),(1056,139098825392161),(1070,1884366),(1074,299616551934913580619228512281),(1080,12482723887),(1087,9298217472873043673230),(1092,3383583),(1105,1008911880251736097),(1107,3449209),(1114,113810125045910),(1121,136354475982937),(1122,29319845686888028321480733),(1131,15704965174),(1136,12214255646),(1146,124807925784691),(1149,1008911880251637793),(1150,1013423728900579470),(1152,968387731620356250),(1164,19647258394216945615552526),(1167,12214255663),(1171,29319845686869884500394006),(1174,3383643),(1175,29319845736440270149648410),(1178,37783211917454912755327005),(1179,9298212975316300472413),(1182,1135036313881903276),(1185,3383607),(1186,299616551565857086562002796569),(1194,3383639),(1198,9150593984536427307062),(1202,113812004143263),(1204,13825720350),(1206,13825998912),(1210,12617998514),(1219,3416411),(1222,13960339654),(1224,15704768542),(1225,1044962120432017454),(1230,16644685944),(1245,1135030266030686301),(1247,138554371612844),(1248,123159598211216),(1249,3383667),(1251,37783211921949166198521888),(1256,711654512695975969),(1260,9298275992726473170974),(1266,15772434587),(1272,15034073184),(1289,1040449725315760270),(1290,13960339611),(1295,1117015867252408409),(1297,105565264421008),(1299,85771571175457),(1305,123158188130337),(1306,11812429870),(1308,119311374598343),(1316,100617193595030),(1325,134702725243050),(1333,309521584070576447957808676896),(1334,1013413832088191132),(1336,9150449851754554531870),(1339,986376289995956366),(1353,1058460275534569670),(1355,126458200187035),(1367,10551929453568162258970),(1373,1121523315976364201),(1383,96722588789153246367678496),(1389,16912449583),(1392,96718677800160054364004384),(1416,113812742340767),(1427,129205234262173),(1429,136352328237113),(1431,79172353925153),(1434,15705047104),(1442,11806479192865622130720),(1444,11806479192865622065184),(1448,96722736381093845670412320),(1451,13825949754),(1468,10551929453568162258958),(1471,138554371711148),(1472,1040455773166624934),(1476,12987052816778589241376),(1485,1917134),(1488,1044962121573064870),(1491,9298217483321558515866),(1500,1135030263950303325),(1514,1040455773099507878),(1517,102816753819818),(1519,15436341403),(1527,129206643695786),(1542,10603585566),(1551,963883576465236046),(1554,93469629595694),(1559,1044962122311065646),(1561,1058448727910498350),(1586,124806650757288),(1590,111613048217770),(1599,123159664525401),(1603,13960339627),(1604,1040418382992457758),(1608,1121521114201645228),(1622,1116979573369020446),(1626,1008925627570028688),(1636,2398324455051618361358),(1638,1121524412870746278),(1640,309512515282083774287235506198),(1644,15704752156),(1648,106390084357094681826557981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2533055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4422806b0ead 0x26404a84dd0a16 0x1403180570032 0x250c0b8819080d7) (w 0x2d240f3864f0166 0x309415d81f502be 0x1ac03080470b5e 0x18c1128005001a)) (q (w 0x26406d801900ae 0x640044005806a 0x1e2404d4005800a 0x2640028b570d52) (w 0xec03840478002 0x1d2002c005008e 0x66c4b4403b8032 0xec4f887890232))) (q (q (w 0xee00c80050002 0x13c346815f0091 0x82c3a780c30dca 0x7b423983d311f6) (w 0x1ef43f087f10fbe 0x1dc08280990002 0xd406d803b000a 0x664008804e808f)) (q (w 0x82c3ab80c3013a 0x36c03b800111f6 0x1f439d820304ae 0x211441382bb07a6) (w 0x11c12b82250efe 0x41401a80990002 0x2401d800500ee 0x81400240098076)))) (q (q (q (w 0x1600385d90012 0x150443a80eb1061 0xac1a688710cd2 0x174c0008019019a) (w 0x1412e8095000e 0x13142e980588013 0x1e240028095000e 0x2600385d90012)) (q (w 0xf7c0ad83171279 0x4609482bd046e 0x2e9a015c1530011 0x13142e9836901a2) (w 0x462628010806b 0x4401a85d90055 0x1c2e98009002e 0x16002825d012a))) (q (q (w 0x1e000801b13b1 0x263b382bb06c5 0x4008c5d90035 0xd6002859c8057) (w 0xee00280011669 0x127400c821500f1 0x60c00080371322 0xd40028b9b0996)) (q (w 0x4cc53b404784ba 0x145403d8cd90c4a 0xa0438f87370126 0x85466c4049801a) (w 0x1c841078515009f 0x18402380490a76 0x3940c18991001a 0x132c12e8001006e))))) (q (q (q (q (w 0x12745cd803b006a 0x33240f24037800a 0x50c01e80611322 0x11e2658b9b0622) (w 0xbfa01bc5d3006d 0x1944c8404980aa 0xc458840578002 0x6fc08082170032)) (q (w 0x1274112805700c2 0xdc08280771736 0x643124031800a 0x11c0068127006f) (w 0x2e6c01a89910036 0x127411280310396 0x11e0008005166a 0x2e6c12a827f0ec5))) (q (q (w 0x11c12a827f0e42 0x2cd40188b9b0396 0x11e002849d0002 0x15e019853b1465) (w 0x402b80111321 0x2cc1f982168023 0x4403081bf0202 0x127459a82bb044a)) (q (w 0x11c0828b9b0396 0x14dc00280010062 0xde41ae4031800a 0x18e03080478652) (w 0x20f2032c0050939 0x39429d828102fa 0xd4002803b1736 0x2c4403484b880d7)))) (q (q (q (w 0xca40b7821902c6 0xe1c34b406d80c2 0x1b400682150abe 0x1412e8b9b0032) (w 0x1d84439883f0fd6 0x1ac29b80010036 0xca035c035000a 0x28cc002806b0a76)) (q (w 0x174c019c00100d6 0x1b600085de80d7 0x1c6002806b0395 0x9fc0478cd10c49) (w 0x18c38f80270ebe 0x2d12013cb9b06ba 0x90a016c2bb005a 0x9cc49b88890a36))) (q (q (w 0xaec002825d0002 0x9fc01640758a76 0x27403a85bd0e3e 0x14ec013800d00d6) (w 0xcc01d803500e2 0xb6002803100ca 0x146c05585511189 0x13c035c2bb08fe)) (q (w 0x14ec013802d1912 0xcc032803104ba 0x1403880350076 0x1c8400c8588804f) (w 0x145cd80710076 0x3ac312402d804e 0xb43b080630032 0x1940388b9b004e)))))) (q (q (q (q (q (w 0xd401d8033000a 0x1429b8005065e 0x140008056804f 0xb62ea8027804e) (w 0x1c7c03f800b0b51 0xda005c00d0e6e 0x61466c800b0522 0x255449686d7114e)) (q (w 0x194432989430c86 0x184570830b0c9e 0x26445cd81cb01ca 0x400d8035016a) (w 0xec013806504ba 0x9c2ec8005005a 0x1cfa005c0050a6e 0x2a016c6fb0242))) (q (q (w 0x5d2018c0050022 0x614016803382f2 0x9c0028b9b0a76 0xec018800b020a) (w 0x2cbc0198b9a805b 0x9c002803b005a 0x14dc018800b020a 0x19c37c4005800a)) (q (w 0x2e00280430026 0x5f2009c0050025 0x1d943a78757195a 0x2c000801b0ec2) (w 0xb60ef8096804f 0x1f1a018c013004d 0x190c34c82a1095a 0xacc177864f0cae)))) (q (q (q (w 0x22c0ec80ed043a 0x13f451189c103e6 0x230c1d28069028a 0x7464381bf03ea) (w 0x74c2dd80a10326 0x4fc04b819d042e 0x9c030803101e2 0x6ba005c0010016)) (q (w 0x2a013c00b0ba6 0x9c2ce40318ba6 0x146c0cb8b48804f 0xc43dd82bb08e6) (w 0x1eac3a580190f52 0x43d0879f0f6a 0x17c0914031800a 0x25a019c0270062))) (q (q (w 0x132c5c08035814a 0xc4019805f01e2 0xce0098031804e 0x6fc643806903f5) (w 0x67410b85bb0226 0xc4030803301e2 0x33446b4031804e 0xc600280270062)) (q (w 0x9c01882410069 0x1f94076403380be 0x288c27e81450116 0x321c00e80691382) (w 0x30942dd81d3037e 0x174c0198061042e 0x2c013803101e2 0x77c080400b8002))))) (q (q (q (q (w 0x41454b81b2803b 0x2c00082f9002e 0x5c00788fa804f 0x3e00080050e16) (w 0x12400bc217037d 0x1c2c01380f1001e 0x14000800b020a 0x14470802b0017)) (q (w 0x10c2ec800a801f 0x77c5ef8190804f 0x72013c027001e 0x9c2ce401d80c2) (w 0x241e9855a804f 0x1d3411f84bf0eaa 0x42c0eb8019000e 0x175409f80010036))) (q (q (w 0x3c005814f001a 0x1e00585d9004e 0x9c00380610059 0x6c4c84007801e) (w 0x2c2ec80070002 0x321c25d81be800f 0x1c0308c25042e 0x9c005800f01e2)) (q (w 0x42c11f8114800f 0x414005801d0bb2 0x14003870b027e 0x440034009804e) (w 0x18400b40098012 0x41438580f10012 0x1e0028027000e 0x1448f400988ca)))) (q (q (q (w 0x1504003400b800e 0x400d8761001f 0x5e43880068023 0x2c00ec00107b9) (w 0xc7438a8b88804f 0xe8c1d28831001a 0x195402e80191426 0x1c043854106ce)) (q (w 0x1c1a680110012 0x7c4f288b48057 0x13142ef802f052a 0x44004850b0002) (w 0x1c01583b6803f 0x14dc003401f803e 0xff400fc01f0057 0xa344a2402d800a))) (q (q (w 0x21d436f87210576 0x34438801d0a82 0x7c2ea8007029e 0x1c12016c02d0012) (w 0xbe393871705e6 0x2401684f90099 0x1a00fc02b003e 0x4aa00fc01f076e)) (q (w 0x18bc095402d825e 0x4740174031820a 0x1dc0038871003a 0x18bc00c804d0e5a) (w 0x4401885d5020a 0x24002801f0e16 0xac00383b70002 0x2f401182448023))))))) (q (q (q (q (q (q (w 0x163200ec01906ba 0x20c463f87210122 0x3400b800f0ec2 0x240088019003a) (w 0x21d42fd8830803b 0x74003800f107e 0x303400b80270032 0xd9c0e3400f800e)) (q (w 0x5e2628abb0e0e 0x440058009001e 0x417c80110bb2 0x1c29b80110bb2) (w 0x11cc63f830e801f 0x1de44188875003b 0x64509800d0a82 0x13741c4836700ba))) (q (q (w 0x174c003834d0a16 0x5c0048011001e 0x14dc00480110016 0x1e00885d9000e) (w 0x3c00385d90061 0x25a2003c0010022 0x2600380010036 0x3e036800b8ba6)) (q (w 0x4600380050f29 0x1c000813d0fcd 0x6044c940178022 0x6e078800102fe) (w 0x3cc0598c1f044d 0x6c006806f011a 0x2b3c278864f1112 0x198c15d853f00d6)))) (q (q (q (w 0x21745ab8969029a 0x54025401b800e 0x6f4003880b0002 0x21740a686630036) (w 0x1aa45ab896913e2 0x1c0078011002e 0x144331400f8016 0x2d5c4b4885d029a)) (q (w 0x442ef80170d52 0x1c000800b001e 0x1c5cd80070f12 0x6d2007c0130017) (w 0x3c419680a101a2 0x4600380a10d2a 0x132a00ac00710b9 0x54078818f026a))) (q (q (w 0x2c003800f0022 0x25a008c0070f12 0x28400a801780b6 0x3a00dc00b001e) (w 0xfc007401f80ce 0x7e0038011003e 0x8343478a3901ad 0x8c42b8856f0382)) (q (w 0x6740898c9103b2 0x5c5ea805b02ee 0x3c00f801501e2 0x4400580070036) (w 0x2c00387888017 0x2e6a005c00713e2 0x2400980f1026a 0x2c2ec8015000e))))) (q (q (q (q (w 0xbe4005c0070f12 0x417f400f8002 0x61451340118016 0x4bc000812a8027) (w 0x85a00bc00b0012 0x1e2405480f100aa 0x540048007002e 0x5e002800b0e16)) (q (w 0x4c09f40118022 0x5400b80110f12 0x2c38580070012 0x17640074005800a) (w 0xb417f4007800a 0x1400385d90002 0x1620580018016 0x44e8810d03d1))) (q (q (w 0x261198000800f 0x2005c2cb0001 0x6ac000400f85aa 0x4e06980008023) (w 0x200ac0cf0001 0xaac00040178192 0x7e15780008037 0x2013c2db0001)) (q (w 0x384000402b8562 0xbe16b8000805b 0x2018c1170001 0x296c000403392ea) (w 0xde0a48000806b 0x201dc6bf0001 0x5ac000403f82ca 0x12661980008087)))) (q (q (q (w 0x2025c0c50001 0x1264000404d97b6 0x1462b68000809f 0x202acc6d0001) (w 0x1b8c000405b8aee 0x1860d1800080bb 0x2031c1a50001 0xdc400040658d06)) (q (w 0x1a61df800080cf 0x2035c7810001 0x6e4000406d8472 0x1c60dd800080df) (w 0x203ac0850001 0x73400040778766 0x1ee063800080f3 0x203ecb510001))) (q (q (w 0x1edc000407f8162 0x21e0b48000810b 0x2045c5c90001 0x944000409183a2) (w 0xe601c80008127 0x204acbb90001 0x18ac00040978386 0x26e3f680008133)) (q (w 0x204ec1fd0001 0x1cc000409f999a 0x28634d800080e7 0x2052c2070001) (w 0x259400040818102 0x2a60bd8000814f 0x2055c21f0001 0x8bc00040ad964e)))))) (q (q (q (q (q (w 0x611180008163 0x12c05ac14702b9 0x2ec049404b8142 0x2abc3a740a18532) (w 0x19642f682ef0f42 0x16002885c8173 0x24a032c0c300c9 0x44c07b815d0526)) (q (w 0xa0403e40bb8142 0x2f600b810680fb 0xe2404384c90389 0x162ce885d000a) (w 0x13e07d810f009d 0x2462015c02d0055 0x3412380e704ce 0x1bac1048660817f))) (q (q (w 0x3063d087bb0f52 0x7c0e480310001 0x2018c03f005a 0xc40ae80f903d6) (w 0xb401f802b0012 0x8ac02d402b800a 0x1f843488ce08063 0x14d444487f10e66)) (q (w 0x11fc535405b96f2 0x1eec397895d0f56 0x11e44e340c58f72 0x1d543b389d90e52) (w 0xba2063c74f14e2 0x54450f40c98502 0x2abc30a8b350276 0x1d6a066c00d11ae)))) (q (q (q (w 0x72c31283d308f2 0x1eba067c00d04ce 0x184c0e58625130e 0x33c4c840d1955e) (w 0x33412340cf8e5a 0x3407285d70baa 0x1774003832e819b 0x34e08380078e5a)) (q (w 0xf40b381f5017d 0xacc00780b502ba 0xb400280970bae 0x35e1088004817f) (w 0x1540f588f50745 0x2fa037c06f0132 0x59c0c58ba10baa 0x25c007815d01f2))) (q (q (w 0x25e016800500de 0x21fa05fc0310bbd 0x36e0b981c90042 0x30c0e48a2314d9) (w 0x86a070cc2501be 0x38e048813111fa 0x261c3f887af0fbd 0x3d406086130a6a)) (q (w 0x23d4071803d0186 0x31c2fa80e101f2 0x35c00680bf0062 0xacc04b83730e5a) (w 0x204009801700de 0xb401580b3000a 0x2fe009802a812f 0x1f203dc02100f5))))) (q (q (q (q (w 0x1e544ce896d0ee2 0x874024815f00fb 0x175c045801b0132 0xb404b807b13ca) (w 0x2c632408b8056 0x1ba44b6400b80fe 0x3d4444864f07fa 0x306612803d014a)) (q (w 0xc5c1f180a30851 0x5cc0e485730a72 0x2cc2ef80c111ea 0x279403d800b018e) (w 0xac0168017012e 0x35e04580bf0566 0xf4052805b0189 0x16e0068c250182))) (q (q (w 0x2943ca80c912d9 0x2002052c00d007a 0x7d405c868d0a7e 0x16c0af80a50122) (w 0x31c06b800d0bea 0x279405982b30016 0x25c03d8017017e 0x16e045802b005a)) (q (w 0x99a03dc92713e1 0x25a403d808d0852 0x20c2ee83af1376 0x14e418b83e300fa) (w 0x12401b815f11ea 0x26402a815b043a 0x16c03c806d0036 0xb405980170116)))) (q (q (q (w 0xac04b80bf13ca 0x132c0c180cc80ab 0x1401580b300aa 0x264406888d680b7) (w 0x3400b805b0e5a 0xac05980050306 0x2e6c05f80550996 0x23d411d405580aa)) (q (w 0x228c08480e10782 0x210403780590062 0x1a018c005002e 0x1540168031002e) (w 0x15401580bd0056 0xc1404180fe800f 0x1fc02c80630016 0x41400285d70456))) (q (q (w 0x154016802b017a 0x572003c0071736 0x14115809b00fe 0x13b447e85de8017) (w 0xd400d84ff001e 0x30c61280b50012 0x1ba459a400f80ca 0x3d4444864f11ae)) (q (w 0x1974021803d0566 0xac05989910102 0xb4003800b0152 0x2cac1de401b800a) (w 0x18410e88d701ba 0x8450980b5001a 0x288c4c880b30052 0x2c015800f0036)))))))) (q (q (q (q (q (q (w 0x1400380a9005a 0x34a005c0070002 0xac054800b002e 0x25a2003c007000a) (w 0x2dfc25e81051232 0xdc2e685df137e 0x40c046841f004a 0xacc0e48c651492)) (q (w 0x7d401e813f003e 0x11406f804f1446 0x12406a807303d6 0x1c07881a90996) (w 0x132c0248021000a 0x1400381a901e2 0x13140ac80868017 0x1400381a90016))) (q (q (w 0x2e051840c800f 0x1c2e980db00dd 0x33a007c03f005a 0x5c009800f0016) (w 0x2cc00280070ba6 0x1b5c065400b807e 0xbbc3278651125a 0x2dc164880b0a36)) (q (w 0x25a433186a913e2 0x1cb44dd80b312da 0x2e6c2e985db0bb2 0xfc0058013002e) (w 0x3ba005c02d000e 0x2e00580070bb6 0xb4025805f0001 0x8405a400f8016)))) (q (q (q (w 0x7e01780668037 0x1a7a012c021008d 0xe9413389270156 0x4c50a80951322) (w 0x174c00d801f004a 0x2a400385db0bb2 0x3c05980050016 0x15c0058001005a)) (q (w 0x2a400385db0bb2 0x1f82000c0050016 0x1944057892f05de 0xe8c2db82e30856) (w 0x7d415984ed09d2 0xcc04a804d184a 0x4c0148021146a 0x17642e98017005a))) (q (q (w 0x2401d80050bb6 0x17405983cb09f6 0x2a40038001001e 0x176c17c80050016) (w 0xb92000c0070bb2 0x11403b807100a2 0x132c04f8c2e8013 0x174c05080df0012)) (q (w 0xa4c0f980bb00d6 0x1400380f10126 0xa4c0f980210002 0x407880070126) (w 0x1194000c09d000a 0x1e15985be800b 0x9fc14b81db04c5 0x14dc0004009811e))))) (q (q (q (q (w 0x3e2a080008017 0x3c3b040138f6a 0x5e3c48000801f 0x2004c0090e41) (w 0x200dc5d70cd2 0x3c2e980170342 0x2b6c000401b8036 0xa5c1dd81fe803f)) (q (w 0xca41ae87211526 0x22010c7eb0002 0x345bc86150be6 0x15043f5832b0042) (w 0x2600085370002 0x7840ee82210fd5 0x5c00480010a82 0x21943904009800a))) (q (q (w 0x362010c16f0856 0x11cc010800d143e 0x20c42ee86df107e 0x15043bc88730032) (w 0xe24000850b0bb6 0x6c00b8009003e 0x3c0008537000a 0x8c5f740098026)) (q (w 0xca4023835d131a 0x74418400d802e 0x176440f883f0032 0x14dc3bc8875001a) (w 0x151c2a580170712 0x11942e980010a82 0xd9c034400d8002 0x26341228cb48027)))) (q (q (q (w 0x5bc2ef801100a6 0x1143cd814f0652 0x2429b800d002e 0x2b200dc00108ca) (w 0x177c1878387004e 0x1de4022883f143e 0x1a00ec831103e 0x1d044e180ad0daa)) (q (w 0x12fc49a85250aca 0x2c443a86df0a3e 0x742ea83670022 0x207c00c883107a6) (w 0x14dc3f588730036 0x2400b8389008a 0x15042a3854b001a 0x2003c00f0002))) (q (q (w 0x102004c00701d2 0x1e00380010a82 0x303400385dd0011 0x5404240078002) (w 0x22d401c80748013 0x1e2429b8009002a 0x1a004c0070002 0x240400e400d810a)) (q (w 0x5400680070032 0x15043c4854d0a6e 0x1c000854b0a8e 0x2600080890012) (w 0xe00085470005 0xc00480450019 0xe00380150012 0x5c05384bb0ca9)))))) (q (w 0x429b8003000e 0x426280128003 0x58017000a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h55 h59 h67 h69 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2533055 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4103,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1197,(R u98 Z2154 98),Z3412⟩,⟨(R u1 Z426 1),Z1401,Z2356,Z3724⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1651 128),Z2670,Z3916⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2969,Z4018⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4121,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1239,Z2211,Z3495⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),Z2381,Z3771⟩,⟨Z791,Z1769,(R Z2751 u125 125),(R (R Z3936 u76 76) u120 120)⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),Z3087,Z4035⟩⟩,⟨⟨⟨Z308,Z4138,Z308,Z308⟩,(R u18 Z1297 18),Z2241,Z3579⟩,⟨Z637,Z1510,Z2511,Z3849⟩,⟨(R Z826 u76 76),(R u98 Z1826 98),(R u63 (R u55 Z2815 55) 63),(R Z3957 u120 120)⟩,⟨(R u82 Z1103 82),Z2046,(R (R Z3200 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨Z346,(R Z4154 u120 120),Z346,Z346⟩,(R (R Z1364 u31 31) u59 59),Z2309,Z3637⟩,⟨Z707,Z1548,(R u55 Z2601 55),Z3881⟩,⟨Z934,(R u69 Z1887 69),Z2921,(R Z3977 u120 120)⟩,⟨(R u55 Z1148 55),(R (R Z2114 u73 73) u97 97),Z3317,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1202,(R u98 Z2161 98),Z3439⟩,⟨(R Z484 u2 2),Z1407,Z2361,Z3737⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),(R Z2699 u120 120),(R Z3922 u76 76)⟩,⟨(R u82 Z1008 82),Z1958,Z2989,Z4023⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4125,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1254,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z572,Z1479,(R (R Z2458 u47 47) u64 64),Z3813⟩,⟨Z795,Z1789,Z2767,Z3940⟩,⟨(R u69 Z1065 69),Z2016,(R (R Z3096 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨Z318,Z4142,Z318,Z318⟩,(R u82 Z1316 82),Z2252,Z3595⟩,⟨(R u69 Z652 69),Z1516,(R (R Z2538 u81 81) u97 97),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R u63 (R u55 Z2823 55) 63),Z3963⟩,⟨(R u82 Z1113 82),(R Z2063 u120 120),(R u128 Z3216 128),Z4057⟩⟩,⟨⟨⟨Z399,(R Z4158 u120 120),Z399,Z399⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z720,Z1617,Z2624,Z3900⟩,⟨Z952,(R u69 Z1898 69),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨Z1167,(R u34 Z2122 34),Z3324,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3460⟩,⟨Z519,Z1421,Z2365,Z3758⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),(R u55 Z2712 55),(R Z3926 u76 76)⟩,⟨(R u82 Z1012 82),(R u55 Z1974 55),Z2995,Z4027⟩⟩,⟨⟨⟨Z262,(R Z4129 u120 120),Z262,Z262⟩,Z1265,Z2228,Z3525⟩,⟨Z590,(R (R Z1499 u95 95) u125 125),(R u128 Z2473 128),Z3829⟩,⟨Z806,Z1799,Z2787,Z3945⟩,⟨(R u18 Z1077 18),Z2025,(R u128 Z3114 128),Z4044⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4146 u120 120),(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1325 82),(R Z2275 u76 76),Z3615⟩,⟨(R u69 Z659 69),Z1530,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R u55 Z2862 55),Z3969⟩,⟨Z1126,Z2070,(R Z3228 u125 125),(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z403,(R Z4162 u120 120),Z403,Z403⟩,(R (R Z1390 u95 95) u123 123),Z2331,Z3661⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1917 34),Z2958,Z3995⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3328,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4117,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1231 u120 120),(R (R Z2196 u47 47) u59 59),Z3467⟩,⟨Z528,Z1429,Z2374,Z3762⟩,⟨Z787,(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),(R Z3931 u76 76)⟩,⟨Z1051,Z1991,Z3017,Z4031⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4134,(R u69 Z281 69),(R u69 Z281 69)⟩,(R (R Z1285 u73 73) u81 81),Z2233,Z3572⟩,⟨Z628,Z1503,Z2479,Z3840⟩,⟨Z813,(R u34 Z1803 34),(R Z2805 u120 120),Z3951⟩,⟨(R u18 Z1087 18),Z2039,Z3177,Z4048⟩⟩,⟨⟨⟨Z336,Z4150,Z336,Z336⟩,(R u82 Z1332 82),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z685,Z1535,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R u82 Z909 82),Z1880,(R u55 Z2869 55),Z3973⟩,⟨Z1135,Z2093,(R u128 (R u127 Z3296 127) 128),Z4065⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1395,Z2339,Z3716⟩,⟨(R (R Z750 u31 31) u47 47),(R u128 Z1647 128),Z2647,Z3912⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨Z1187,(R u98 Z2145 98),Z3339,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1198,(R u98 Z2157 98),Z3417⟩,⟨Z459,Z1403,Z2357,Z3732⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1652 128),Z2681,Z3917⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2972,Z4019⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4122,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1242,(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z1470 u31 31) u61 61),Z2435,Z3773⟩,⟨Z792,Z1777,(R (R Z2752 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R u69 Z1059 69),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨Z309,Z4139,Z309,Z309⟩,(R u18 Z1302 18),Z2242,Z3589⟩,⟨(R u69 Z646 69),Z1513,Z2513,Z3854⟩,⟨(R Z828 u76 76),(R u98 Z1827 98),(R u63 (R u55 Z2817 55) 63),Z3958⟩,⟨(R u82 Z1107 82),Z2052,(R (R Z3201 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨Z353,Z4155,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z712,Z1551,(R u55 Z2606 55),(R Z3895 u76 76)⟩,⟨Z940,Z1892,Z2922,Z3978⟩,⟨Z1156,(R (R Z2115 u73 73) u97 97),Z3318,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4110 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,(R u98 Z2163 98),Z3452⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1412,Z2362,Z3739⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z2700,(R Z3923 u76 76)⟩,⟨(R u82 Z1009 82),(R u55 Z1961 55),Z2990,Z4024⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4126,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1256,Z2223,Z3509⟩,⟨Z581,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3816⟩,⟨Z796,(R (R Z1794 u67 67) u97 97),Z2768,Z3941⟩,⟨(R u69 Z1069 69),Z2019,(R Z3097 u64 64),Z4041⟩⟩,⟨⟨⟨Z320,Z4143,Z320,Z320⟩,(R u82 Z1319 82),Z2254,Z3596⟩,⟨(R u69 Z653 69),Z1527,(R (R Z2539 u81 81) u97 97),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R u63 (R u55 Z2824 55) 63),Z3964⟩,⟨(R u82 Z1115 82),Z2064,(R u128 Z3217 128),Z4058⟩⟩,⟨⟨⟨Z400,Z4159,Z400,Z400⟩,Z1375,(R (R Z2328 u111 111) u125 125),Z3649⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),Z2630,Z3901⟩,⟨Z961,Z1905,(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3325,(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4114,Z158,Z158⟩,Z1216,(R Z2192 u47 47),Z3462⟩,⟨Z522,Z1424,Z2367,Z3759⟩,⟨Z784,(R u98 Z1735 98),Z2733,(R Z3928 u76 76)⟩,⟨Z1023,(R u55 Z1977 55),Z2997,Z4028⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4130,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1268,Z2229,Z3559⟩,⟨Z618,Z1500,(R u128 Z2475 128),Z3833⟩,⟨Z807,(R u34 Z1800 34),Z2788,Z3946⟩,⟨(R u18 Z1081 18),Z2028,(R u128 Z3115 128),Z4045⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4147,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1328 82),Z2276,Z3616⟩,⟨(R u69 Z664 69),Z1532,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u55 Z2863 55),Z3970⟩,⟨Z1129,Z2076,(R u128 (R u127 Z3291 127) 128),Z4062⟩⟩,⟨⟨⟨Z404,(R Z4163 u120 120),Z404,Z404⟩,(R (R Z1392 u95 95) u123 123),Z2332,Z3670⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1632 u64 64),(R Z2643 u119 119),Z3907⟩,⟨Z970,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3333,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4118,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R Z1234 u120 120),Z2198,Z3488⟩,⟨Z529,(R Z1441 u76 76),Z2375,Z3763⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),(R Z3933 u76 76)⟩,⟨(R u69 Z1052 69),(R (R Z2005 u111 111) u119 119),Z3071,Z4032⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R (R Z1286 u73 73) u81 81),Z2235,Z3574⟩,⟨Z630,Z1504,(R u128 Z2481 128),Z3841⟩,⟨Z817,(R u34 Z1811 34),(R u63 (R u55 Z2808 55) 63),Z3952⟩,⟨(R u18 Z1088 18),Z2041,Z3194,Z4049⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4151,(R u69 Z340 69),(R u69 Z340 69)⟩,Z1337,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z690,Z1536,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨(R u82 Z910 82),Z1881,Z2872,Z3974⟩,⟨(R u55 Z1136 55),Z2096,(R u128 (R u127 Z3297 127) 128),Z4067⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1398,Z2341,Z3718⟩,⟨Z751,(R u128 Z1648 128),Z2652,Z3913⟩,⟨(R u18 Z986 18),(R u98 Z1936 98),Z2965,Z4013⟩,⟨Z1190,(R u98 Z2148 98),Z3341,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4105,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R u98 Z2158 98),Z3432⟩,⟨Z460,Z1404,Z2358,Z3733⟩,⟨Z777,(R Z1653 u95 95),Z2682,(R Z3918 u76 76)⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2977,Z4020⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4123,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1248,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z1471 u31 31) u61 61),Z2446,Z3774⟩,⟨Z793,Z1778,Z2753,(R Z3938 u76 76)⟩,⟨(R u69 Z1063 69),Z2011,(R (R Z3093 u59 59) u64 64),Z4038⟩⟩,⟨⟨⟨Z310,Z4140,Z310,Z310⟩,(R u18 Z1303 18),Z2245,Z3591⟩,⟨Z647,Z1514,Z2525,Z3858⟩,⟨(R Z829 u76 76),(R u98 Z1828 98),(R u63 (R u55 Z2820 55) 63),Z3959⟩,⟨(R u82 Z1108 82),Z2055,(R u128 Z3214 128),Z4055⟩⟩,⟨⟨⟨Z377,Z4156,Z377,Z377⟩,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3641⟩,⟨Z718,Z1552,(R u55 Z2613 55),Z3896⟩,⟨Z948,(R u69 Z1893 69),(R (R Z2933 u59 59) u61 61),Z3979⟩,⟨Z1158,(R (R Z2116 u73 73) u97 97),Z3319,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1211,Z2170,Z3456⟩,⟨Z512,Z1413,Z2363,Z3741⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),(R u55 Z2703 55),(R Z3924 u76 76)⟩,⟨(R u82 Z1010 82),(R u55 Z1964 55),Z2991,Z4025⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4127,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1260,Z2224,Z3521⟩,⟨Z587,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3823⟩,⟨Z797,(R (R Z1795 u67 67) u97 97),Z2776,Z3943⟩,⟨(R Z1071 u81 81),Z2020,(R u128 Z3108 128),Z4042⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4144,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u82 Z1322 82),Z2257,Z3613⟩,⟨Z654,Z1528,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R u63 (R u55 Z2826 55) 63),Z3965⟩,⟨(R u82 Z1120 82),Z2065,(R u128 Z3218 128),Z4059⟩⟩,⟨⟨⟨Z401,Z4160,Z401,Z401⟩,Z1381,Z2329,Z3651⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),Z2636,Z3902⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1910 34),Z2946,Z3985⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3326,Z4076⟩⟩⟩,⟨⟨⟨⟨Z159,Z4115,Z159,Z159⟩,Z1222,(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z524,Z1425,Z2368,Z3760⟩,⟨Z785,(R u98 Z1736 98),Z2736,(R Z3929 u76 76)⟩,⟨Z1025,Z1985,Z2998,Z4029⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4131,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1274,Z2230,Z3560⟩,⟨Z621,Z1501,(R u128 Z2477 128),Z3835⟩,⟨Z811,(R u34 Z1801 34),Z2789,Z3949⟩,⟨(R u18 Z1082 18),Z2031,Z3117,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,(R u82 Z1329 82),Z2283,Z3617⟩,⟨Z671,Z1533,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R u82 Z906 82),Z1866,(R u55 Z2865 55),Z3971⟩,⟨Z1130,Z2080,(R u128 (R u127 Z3293 127) 128),Z4063⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4164 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1393 u95 95) u123 123),Z2333,Z3671⟩,⟨(R (R Z748 u31 31) u47 47),(R u128 Z1645 128),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R u18 Z972 18),(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨Z1182,(R u34 Z2135 34),Z3335,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4119,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1235,Z2200,Z3491⟩,⟨Z531,Z1447,Z2376,Z3764⟩,⟨Z789,Z1746,(R Z2749 u119 119),(R Z3934 u76 76)⟩,⟨Z1053,(R Z2006 u111 111),Z3085,Z4033⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1288,Z2236,Z3575⟩,⟨Z631,Z1507,(R Z2483 u111 111),Z3847⟩,⟨Z818,(R u34 Z1812 34),(R u63 (R u55 Z2811 55) 63),Z3955⟩,⟨(R u18 Z1089 18),Z2042,(R (R Z3198 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4152,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1341,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z694,Z1538,Z2594,Z3878⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1882 69),(R Z2885 u64 64),Z3975⟩,⟨(R u55 Z1139 55),Z2102,(R u128 (R u127 Z3300 127) 128),Z4068⟩⟩,⟨⟨(R u1 Z421 1),Z1399,Z2343,Z3719⟩,⟨(R (R Z773 u95 95) u111 111),Z1649,Z2664,(R Z3914 u120 120)⟩,⟨Z995,(R u98 Z1937 98),Z2966,Z4015⟩,⟨Z1191,(R u98 Z2151 98),Z3385,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1200,(R u98 Z2160 98),Z3437⟩,⟨(R Z483 u2 2),Z1406,Z2359,Z3735⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),(R Z2696 u120 120),(R Z3919 u76 76)⟩,⟨(R u82 Z1007 82),Z1955,Z2978,Z4022⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4124,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1251,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z794,Z1780,Z2755,(R Z3939 u76 76)⟩,⟨Z1064,Z2013,(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z317,Z4141,Z317,Z317⟩,(R u18 Z1306 18),Z2250,Z3593⟩,⟨Z648,Z1515,(R (R Z2537 u81 81) u97 97),Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R u63 (R u55 Z2821 55) 63),Z3960⟩,⟨(R u82 Z1109 82),(R Z2058 u120 120),(R u128 Z3215 128),Z4056⟩⟩,⟨⟨⟨Z395,Z4157,Z395,Z395⟩,Z1369,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z719,Z1606,Z2623,Z3897⟩,⟨Z950,(R u69 Z1894 69),(R (R Z2934 u59 59) u61 61),Z3980⟩,⟨Z1161,Z2117,Z3321,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,Z2174,Z3458⟩,⟨Z518,Z1414,Z2364,Z3756⟩,⟨Z782,(R u34 Z1719 34),Z2710,(R Z3925 u76 76)⟩,⟨(R u82 Z1011 82),(R u55 Z1968 55),Z2994,Z4026⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,Z1262,Z2226,Z3524⟩,⟨Z588,(R (R Z1497 u95 95) u125 125),(R Z2461 u64 64),Z3826⟩,⟨Z805,(R (R Z1796 u67 67) u97 97),Z2778,Z3944⟩,⟨Z1076,Z2021,(R u128 Z3110 128),Z4043⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4145 u120 120),(R u69 Z328 69),(R u69 Z328 69)⟩,(R u82 Z1323 82),(R Z2271 u76 76),Z3614⟩,⟨(R u69 Z658 69),Z1529,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u18 Z890 18),(R u98 Z1839 98),(R u55 Z2860 55),Z3966⟩,⟨(R u82 Z1121 82),Z2067,Z3222,Z4060⟩⟩,⟨⟨⟨Z402,Z4161,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),Z2330,Z3654⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3903⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1916 34),Z2947,Z3987⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3327,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4116,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1225,(R (R Z2195 u47 47) u59 59),Z3465⟩,⟨Z525,Z1427,Z2370,Z3761⟩,⟨Z786,(R u98 Z1739 98),Z2745,(R Z3930 u76 76)⟩,⟨(R Z1046 u5 5),Z1988,Z3016,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4132,(R u69 Z277 69),(R u69 Z277 69)⟩,(R (R Z1282 u73 73) u81 81),Z2231,Z3561⟩,⟨Z622,Z1502,(R u128 Z2478 128),Z3837⟩,⟨Z812,(R u34 Z1802 34),(R Z2800 u120 120),Z3950⟩,⟨(R u18 Z1083 18),Z2034,(R Z3121 u123 123),Z4047⟩⟩,⟨⟨⟨Z335,Z4149,Z335,Z335⟩,(R u82 Z1331 82),(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z678,Z1534,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u82 Z907 82),(R Z1875 u5 5),(R u55 Z2866 55),Z3972⟩,⟨(R u55 Z1133 55),Z2091,(R u128 (R u127 Z3294 127) 128),Z4064⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1394,Z2337,Z3691⟩,⟨(R (R Z749 u31 31) u47 47),Z1646,(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨(R u18 Z981 18),Z1929,(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨Z1184,(R u34 Z2137 34),Z3337,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4120 u120 120),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1236,Z2205,Z3493⟩,⟨Z532,Z1453,Z2380,Z3765⟩,⟨Z790,Z1756,(R (R Z2750 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨(R u69 Z1057 69),(R (R Z2008 u111 111) u119 119),Z3086,Z4034⟩⟩,⟨⟨⟨Z305,(R Z4137 u120 120),Z305,Z305⟩,(R u18 Z1290 18),Z2240,Z3578⟩,⟨Z634,Z1509,Z2488,Z3848⟩,⟨Z819,Z1824,(R u63 (R u55 Z2814 55) 63),Z3956⟩,⟨(R u18 Z1094 18),Z2044,(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4153,(R u69 Z342 69),(R u69 Z342 69)⟩,(R (R Z1363 u31 31) u59 59),Z2307,Z3635⟩,⟨Z695,Z1540,(R u55 Z2600 55),Z3879⟩,⟨Z917,Z1886,Z2912,Z3976⟩,⟨(R u55 Z1145 55),(R (R Z2112 u73 73) u97 97),(R u128 (R Z3316 u120 120) 128),Z4069⟩⟩,⟨⟨(R u1 Z423 1),Z1400,Z2345,Z3722⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1650 128),Z2665,Z3915⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2968,Z4017⟩,⟨Z1192,(R u98 Z2152 98),Z3395,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
