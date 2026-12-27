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
private def s2546581 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 138552827412566) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 62126769446953) (lf 48934106587159) (lf 3162407)) (node (lf 10182981059645553156114) (lf 66524816023577) (lf 139103322218709) (lf 3309929)) (node (lf 18144022470681) (lf 1876173) (lf 68727060930667) (lf 95667980976156)) (node (lf 11879653543) (lf 5436465227) (lf 1693419987324829752) (lf 123157516910646))) (node (node (node (lf 2885787659) (lf 138553498501216) (lf 2885787659) (lf 2885787659)) (lf 102816619602099) (lf 66526963769431) (lf 3440955)) (node (lf 117659959279767) (lf 102816351084699) (lf 15101206689) (lf 3449251)) (node (lf 35736342700049) (lf 1646665) (lf 876591) (lf 100066161770526)) (node (lf 102266259734699) (lf 62128917192783) (lf 16980549853) (lf 15369453626))) (node (node (node (lf 43432789811215) (lf 15704391786) (lf 43432789811215) (lf 43432789811215)) (lf 12148170901) (lf 51133398278171) (lf 3342661)) (node (lf 120407194837147) (lf 106115557187765) (lf 1892455) (lf 100065222246416)) (node (lf 417827) (lf 15638012041) (lf 134706483716307) (lf 12214255651)) (node (lf 11879686285) (lf 50033618231379) (lf 3293443) (lf 12885819456))) (node (node (lf 82209907429036952849055752) (lf 101167352135830) (lf 68725987057755) (lf 3440987)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 66528037642313) (lf 12482723864)) (node (lf 12282306727) (lf 6241787981) (lf 112434528969722038816768052) (lf 119858445107246)) (node (lf 97318524477583) (lf 6241820755) (lf 3424537) (lf 13825253454)))) (node (node (node (node (lf 1630345) (lf 126458467762266) (lf 1630345) (lf 1630345)) (lf 106114751783081) (lf 1540278906820018198) (lf 3326251)) (node (lf 30238247673875) (lf 106115288719529) (lf 9298154428528259072156) (lf 3359091)) (node (lf 18144022437905) (lf 47834058006599) (lf 139104127639757) (lf 113260167282716)) (node (lf 11879653513) (lf 5302214671) (lf 136905641107641) (lf 128655075131446))) (node (node (node (lf 2885902347) (lf 917605) (lf 2885902347) (lf 2885902347)) (lf 102266796671155) (lf 66526963769429) (lf 3350935)) (node (lf 1269787) (lf 102816283967642) (lf 133606435250403) (lf 3219847)) (node (lf 88521357631633) (lf 4899528713) (lf 7584194665) (lf 113260301500446)) (node (lf 3288703019) (lf 62128917192777) (lf 1139544861982818492) (lf 133053390143546))) (node (node (node (lf 10671497359) (lf 16241279088) (lf 10671497359) (lf 10671497359)) (lf 12685058197) (lf 1558296054712582170) (lf 3342663)) (node (lf 119857371906203) (lf 139100906021045) (lf 6912794663) (lf 119856431841296)) (node (lf 1482921) (lf 58829979639883) (lf 134156727894226) (lf 15435874339)) (node (lf 15906218125) (lf 50033618214931) (lf 3449251) (lf 13825065027))) (node (node (lf 114910844559497) (lf 1515577) (lf 68725987057749) (lf 3318163)) (node (lf 8117414157133615890572) (lf 12953526433) (lf 1117020815994978472) (lf 14362001432)) (node (lf 127005875364007) (lf 100344827939109294114947084) (lf 136905641320661) (lf 126455514972206)) (node (lf 96768768688270) (lf 6241820693) (lf 3490077) (lf 13825343566)))) (node (node (node (node (lf 1368215) (lf 136354072559706) (lf 1368215) (lf 1368215)) (lf 797232803100295312) (lf 118761685926086) (lf 3326259)) (node (lf 30238650327059) (lf 1531963) (lf 1585320401323098144) (lf 3539315)) (node (lf 53328528793617) (lf 127007486189767) (lf 1135037413930598572) (lf 15369207836)) (node (lf 15637749897) (lf 114363102478534) (lf 136904835801273) (lf 138550679928886))) (node (node (node (lf 15944059559947) (lf 16643981413) (lf 15944059559947) (lf 15944059559947)) (lf 7852171315) (lf 123709622509781) (lf 3506497)) (node (lf 32437673615379) (lf 35738222026781) (lf 827491) (lf 3441021)) (node (lf 123705863954577) (lf 7047159881) (lf 7584161841) (lf 10604027934)) (node (lf 4094042157) (lf 114912858316945) (lf 2040033) (lf 113262583201856))) (node (node (node (lf 113810124972175) (lf 138554706460786) (lf 113810124972175) (lf 113810124972175)) (lf 1396146674501730326) (lf 120410684874907) (lf 3244369)) (node (lf 33537319477261) (lf 106115557138589) (lf 127558852821190) (lf 9664593936)) (node (lf 1368103) (lf 129206509478091) (lf 133605831098546) (lf 16643981347)) (node (lf 26941189316623) (lf 133605361361107) (lf 3383707) (lf 15435874371))) (node (node (lf 7674638256168252850316) (lf 35737953558553) (lf 123709890978005) (lf 3473761)) (node (lf 1288047087694561294) (lf 614467) (lf 130307900334283) (lf 15435874328)) (node (lf 3288670247) (lf 13758980237) (lf 9150688575524852891828) (lf 136351119769646)) (node (lf 35737416622125) (lf 16443416787) (lf 3440927) (lf 119861129461846)))) (node (node (node (node (lf 40133852274697) (lf 128657893703776) (lf 40133852274697) (lf 40133852274697)) (lf 63225610002451) (lf 1777753) (lf 3506487)) (node (lf 12282224791) (lf 1414163272302936090) (lf 15101304993) (lf 3252619)) (node (lf 53328528777241) (lf 127008023109831) (lf 925775) (lf 133051376877596)) (node (lf 102816082665643) (lf 113813011087502) (lf 1711436585663037500) (lf 117660227125306))) (node (node (node (lf 112161729937549) (lf 15435956326) (lf 112161729937549) (lf 112161729937549)) (lf 7852236853) (lf 136903762043081) (lf 3195205)) (node (lf 50031738740763) (lf 68723839311925) (lf 1876195) (lf 9663873040)) (node (lf 1008911880453079184) (lf 15638012103) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 11879686315) (lf 123709085556881) (lf 3162371) (lf 12885729344))) (node (node (lf 13892968591) (lf 101717107859607) (lf 120410617757850) (lf 3490135)) (node (lf 103914654638235) (lf 35738222010417) (lf 127008761233574) (lf 10469212184)) (node (lf 10847144907794660253730) (lf 128657491853515) (lf 66528306159669) (lf 105564793733166)) (node (lf 3154468879) (lf 133055538430163) (lf 3522833) (lf 16643981379))) (node (node (lf 1812127763) (lf 35737953542169) (lf 121510733455517) (lf 3162467)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 129758144512170) (lf 16643981336)) (node (lf 7046832169) (lf 15906611405) (lf 66528305946681) (lf 12214362166)) (node (lf 62125695688721) (lf 16443482325) (lf 3195173) (lf 128657222615126))))) (node (node (node (node (node (lf 1171593) (lf 123159932829786) (lf 1171593) (lf 1171593)) (lf 62126769446929) (lf 1540279456911474758) (lf 3309863)) (node (lf 14228553877) (lf 66524279021593) (lf 123709890928797) (lf 3244397)) (node (lf 18144022470673) (lf 1876181) (lf 68727060930637) (lf 100066027552796)) (node (lf 12416524455) (lf 5436465223) (lf 13872496542763149099064) (lf 12214640694))) (node (node (node (lf 5033271307) (lf 15435874405) (lf 5033271307) (lf 5033271307)) (lf 133602945179827) (lf 53332287348761) (lf 3506491)) (node (lf 84628054144109948558278664) (lf 103366643826858) (lf 1013430876934635680) (lf 3506553)) (node (lf 53328528744465) (lf 5436416071) (lf 843855) (lf 102265185058846)) (node (lf 128654538801323) (lf 53331750412305) (lf 16980549821) (lf 126456320278586))) (node (node (node (lf 25840603750411) (lf 133056611369066) (lf 25840603750411) (lf 25840603750411)) (lf 16443154611) (lf 1558296054712647754) (lf 3162439)) (node (lf 120409073885339) (lf 106115557187757) (lf 7047274567) (lf 102264245534736)) (node (lf 811043) (lf 8560262142083443769480) (lf 134706483716275) (lf 12482723875)) (node (lf 15906250925) (lf 63227757764691) (lf 3318163) (lf 133053792796736))) (node (node (lf 114910844559501) (lf 828762948696850582) (lf 53332555816989) (lf 3490139)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 108807456308923179341512744) (lf 12885426200)) (node (lf 127005875314855) (lf 7315529805) (lf 112434676543674628493180980) (lf 123156980039726)) (node (lf 96218744414351) (lf 7852433491) (lf 3490073) (lf 15369617486)))) (node (node (node (node (lf 1237135) (lf 128657491050586) (lf 1237135) (lf 1237135)) (lf 97318524493969) (lf 119311441748167) (lf 3162419)) (node (lf 30238650343447) (lf 136902151184567) (lf 1843297) (lf 3391859)) (node (lf 35736342749209) (lf 56630687948871) (lf 139104127639725) (lf 117658213859356)) (node (lf 15637815465) (lf 5302181903) (lf 16712016089) (lf 12214730806))) (node (node (node (lf 5033385995) (lf 1876080) (lf 5033385995) (lf 5033385995)) (lf 133053122248883) (lf 66526963769417) (lf 3375425)) (node (lf 32437673631771) (lf 1548349) (lf 128658297356515) (lf 3375485)) (node (lf 106113677910173) (lf 5973352521) (lf 7584194641) (lf 117658348077086)) (node (lf 4094009387) (lf 62128917192721) (lf 2072825) (lf 136351925076026))) (node (node (node (lf 11745239183) (lf 16643981424) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 1558295504352788506) (lf 3162443)) (node (lf 119859250954395) (lf 103916399599773) (lf 128108608643271) (lf 123154966773776)) (node (lf 1876137) (lf 50033081278475) (lf 134156727894194) (lf 15704342563)) (node (lf 1433647) (lf 63227757748243) (lf 3482023) (lf 14362001475))) (node (node (lf 114910844690577) (lf 35737953558581) (lf 68725987057741) (lf 3375457)) (node (lf 1302559) (lf 12953460897) (lf 1925227) (lf 14630469656)) (node (lf 15503581351) (lf 14027432139) (lf 136905641320629) (lf 128654538260526)) (node (lf 96768768655502) (lf 7852433429) (lf 3522845) (lf 133054732320846)))) (node (node (node (node (lf 1630359) (lf 138553095848026) (lf 1630359) (lf 1630359)) (lf 864788446778294416) (lf 118761685926038) (lf 3359031)) (node (lf 47830836371475) (lf 33539064487963) (lf 1585320401323032608) (lf 3277173)) (node (lf 53330676293663) (lf 13893181639) (lf 1135037413527748780) (lf 126454307012636)) (node (lf 1400875) (lf 936862535504150670) (lf 1121530463204868280) (lf 105565599039546))) (node (node (node (lf 24740957921293) (lf 16912449637) (lf 24740957921293) (lf 24740957921293)) (lf 4094107701) (lf 136903762043093) (lf 3522881)) (node (lf 50029859659795) (lf 68723839311931) (lf 860261) (lf 3506557)) (node (lf 123705863938193) (lf 7047028745) (lf 7583965233) (lf 126454441230366)) (node (lf 7315267629) (lf 123709085573321) (lf 2040001) (lf 117660629778496))) (node (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 1396146124410372118) (lf 120960977617098) (lf 3359063)) (node (lf 51131384569877) (lf 9298023808194401697964) (lf 127558852821158) (lf 133050571571216)) (node (lf 30239724216359) (lf 129207314784459) (lf 2007157) (lf 16912449571)) (node (lf 3288719399) (lf 133605361377491) (lf 3211529) (lf 15704342595))) (node (node (lf 7674638256168252833928) (lf 66524816023607) (lf 123709890977997) (lf 3490145)) (node (lf 88521357615255) (lf 680003) (lf 130307900137643) (lf 15704342552)) (node (lf 3825541159) (lf 14832771277) (lf 9298262528114529304756) (lf 138550143057966)) (node (lf 35737416622121) (lf 14295916693) (lf 3490079) (lf 123159664394326)))) (node (node (node (node (lf 1188989886728896521) (lf 15033303136) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 92484965266054652776169490) (lf 53332287348821) (lf 3522871)) (node (lf 14429708439) (lf 1414162721943142426) (lf 15101272273) (lf 3375481)) (node (lf 35736342732817) (lf 14430101703) (lf 925743) (lf 136349911810076)) (node (lf 129204361732267) (lf 1712209) (lf 1711436585662906428) (lf 119859250413626))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 7852171285) (lf 1008925627905638600) (lf 3227973)) (node (lf 50031738707987) (lf 68723839311917) (lf 1908965) (lf 85771570872336)) (node (lf 1008911880453062800) (lf 14564335817) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 12684992683) (lf 123709085524113) (lf 3187075) (lf 15369502784))) (node (node (lf 113811198828687) (lf 100617327796375) (lf 1810525) (lf 3539287)) (node (lf 121506840682651) (lf 1441187618913452080) (lf 1908841) (lf 10603446296)) (node (lf 100617059377319) (lf 128657491869899) (lf 68727329415221) (lf 11677491246)) (node (lf 3154436111) (lf 133055538446547) (lf 3178773) (lf 117661569302606))) (node (node (lf 3422773267) (lf 66524816023605) (lf 139103053766861) (lf 3309923)) (node (lf 87971601760398) (lf 1679561) (lf 129758144315562) (lf 16912449560)) (node (lf 7046897705) (lf 15906480269) (lf 1693419988130267224) (lf 113261912113206)) (node (lf 35737416605713) (lf 14832803989) (lf 3227941) (lf 14362214486))))) (node (node (node (node (node (lf 1237129) (lf 14630559834) (lf 1237129) (lf 1237129)) (lf 106114751783085) (lf 1540279456911474710) (lf 3408169)) (node (lf 1237015) (lf 106115288719541) (lf 123709890863261) (lf 3309933)) (node (lf 35736342749213) (lf 125358554317000) (lf 68727060930605) (lf 102265050841116)) (node (lf 15637749927) (lf 5436465167) (lf 16712114393) (lf 15369420854))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 133603213615283) (lf 66526426882121) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 103366643826842) (lf 1859683) (lf 3539321)) (node (lf 53330676293657) (lf 5973286983) (lf 843823) (lf 105563719991326)) (node (lf 128655344107691) (lf 62127843434513) (lf 16980484317) (lf 128655343566906))) (node (node (node (lf 43433863667727) (lf 136355146301546) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 12765561280206010400794) (lf 3211591)) (node (lf 120409073901723) (lf 106115557187741) (lf 7047274535) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 1663051) (lf 134706483585203) (lf 12885426211)) (node (lf 12684992653) (lf 63228026200147) (lf 3326211) (lf 136352327729216))) (node (node (lf 97317584773257) (lf 101167352037526) (lf 68725718605901) (lf 3539291)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 136904835915977) (lf 548888)) (node (lf 15503532199) (lf 7315628109) (lf 112434676557187076642734132) (lf 11677769774)) (node (lf 792729753094504590) (lf 6241853525) (lf 3522841) (lf 126457662455886)))) (node (node (node (node (lf 1368207) (lf 14630649946) (lf 1368207) (lf 1368207)) (lf 106114751783057) (lf 119311441748119) (lf 3195187)) (node (lf 47830836387863) (lf 136901614297257) (lf 53332555800657) (lf 3424627)) (node (lf 53328528793625) (lf 12027736546106405347394) (lf 130307900154029) (lf 119857237147676)) (node (lf 12416524425) (lf 114912858300615) (lf 16712016057) (lf 133053121708086))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 133053390684339) (lf 53332287234073) (lf 3408193)) (node (lf 50029859676187) (lf 35738222026805) (lf 133056343867619) (lf 3391869)) (node (lf 123705863954589) (lf 7047094345) (lf 7584194609) (lf 119857371365406)) (node (lf 3020251149) (lf 101553901283135817486237712) (lf 2072801) (lf 138550948364346))) (node (node (node (lf 13892722831) (lf 16912449648) (lf 13892722831) (lf 13892722831)) (lf 1396146674501828646) (lf 121510733439179) (lf 3342667)) (node (lf 119859250970779) (lf 139100906021037) (lf 128108608643239) (lf 126453501706256)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 134156727763122) (lf 917539)) (node (lf 26941189349415) (lf 120410953392339) (lf 3514795) (lf 14630469699))) (node (node (lf 6493974569610265067656) (lf 66524279136309) (lf 68725987057693) (lf 3408225)) (node (lf 1288047087694594070) (lf 869298094524989600) (lf 7315742763) (lf 15033171992)) (node (lf 15503646887) (lf 14832738507) (lf 139104664576213) (lf 11677859886)) (node (lf 96218677297294) (lf 14564368595) (lf 3359007) (lf 136353267253326)))) (node (node (node (node (lf 1630375) (lf 15369764960) (lf 1630375) (lf 1630375)) (lf 1466419) (lf 118761685827734) (lf 3408183)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3309941)) (node (lf 18143888220177) (lf 127008023060679) (lf 925803) (lf 128653330300956)) (node (lf 32438747504683) (lf 114363102478478) (lf 2072701) (lf 12482797626))) (node (node (node (lf 42333143965709) (lf 16913309820) (lf 42333143965709) (lf 42333143965709)) (lf 7852204085) (lf 123709622509769) (lf 3547567)) (node (lf 32437673615371) (lf 68723570860077) (lf 893029) (lf 3539325)) (node (lf 123708011454621) (lf 14027399367) (lf 1990771) (lf 128653464518686)) (node (lf 4094009357) (lf 114912858284177) (lf 1843393) (lf 119859653066816))) (node (node (lf 11745353871) (lf 101717107957927) (lf 120960977617050) (lf 3408215)) (node (lf 85837127663781805736280084) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 56628540153895) (lf 129207314800843) (lf 68727597867123) (lf 100067235512366)) (node (lf 3288719375) (lf 119861130461395) (lf 3244303) (lf 917571))) (node (node (lf 1812111379) (lf 66524279136297) (lf 123709890977949) (lf 3514795)) (node (lf 88521357615247) (lf 811075) (lf 129207851638955) (lf 917528)) (node (lf 3825606697) (lf 15906513101) (lf 9298276040562678857908) (lf 102266795671606)) (node (lf 35737416622097) (lf 14832836821) (lf 3522847) (lf 14362124374)))) (node (node (node (node (lf 11342585993) (lf 133055940280416) (lf 11342585993) (lf 11342585993)) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3359035)) (node (lf 118209782210711) (lf 103916399648923) (lf 123709622460577) (lf 3408249)) (node (lf 53328528777233) (lf 15503843527) (lf 876647) (lf 138548935098396)) (node (lf 129205167038635) (lf 53331750412365) (lf 1711436585126035516) (lf 123157785346106))) (node (node (node (lf 17043571204107) (lf 136354877866086) (lf 17043571204107) (lf 17043571204107)) (lf 12416622771) (lf 1117015867454554312) (lf 3260741)) (node (lf 50031738707979) (lf 68723839311901) (lf 1941733) (lf 86871082516496)) (node (lf 319523) (lf 15638077641) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 15906218155) (lf 1008921229187940496) (lf 3195139) (lf 126456722931776))) (node (node (lf 1187857) (lf 828762948696850582) (lf 53332555817045) (lf 3359067)) (node (lf 103914386186381) (lf 1441187618913452064) (lf 66528037642343) (lf 11677319192)) (node (lf 11745435815) (lf 1679437) (lf 68727597867093) (lf 113261375242286)) (node (lf 97318524510375) (lf 1744981) (lf 3277077) (lf 119860592590926))) (node (node (lf 15944596496403) (lf 35737953443865) (lf 121510733389981) (lf 3342691)) (node (lf 87421510402190) (lf 1745097) (lf 129207784521898) (lf 86871887822876)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 62126769446957) (lf 16443416725) (lf 3309861) (lf 133055269191766))))) (node (node (node (node (node (lf 1368201) (lf 15369715802) (lf 1368201) (lf 1368201)) (lf 97318524526737) (lf 1540279456911376406) (lf 3244331)) (node (lf 17044108140563) (lf 136901614297269) (lf 9298167940976811344076) (lf 3285391)) (node (lf 53328528793629) (lf 1630279) (lf 110016382146554406048989228) (lf 105563585773596)) (node (lf 12416589993) (lf 5302214727) (lf 16712114361) (lf 126456051843126))) (node (node (node (lf 2885804043) (lf 15704342629) (lf 2885804043) (lf 2885804043)) (lf 133603213631667) (lf 66526426882073) (lf 3326269)) (node (lf 84628054252200188107210760) (lf 103366643761306) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 53330676293649) (lf 7047028807) (lf 647215) (lf 10603749406)) (node (lf 1417261) (lf 62128917192781) (lf 16980484285) (lf 12483166266))) (node (node (node (lf 9961593105863934074890) (lf 138554169589866) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 16443187381) (lf 1558296054712647706) (lf 3293511)) (node (lf 102265185861787) (lf 103916399665309) (lf 6913024071) (lf 113259361976336)) (node (lf 1417385) (lf 50033081294923) (lf 133605898215603) (lf 14630469667)) (node (lf 15906349229) (lf 63228026216531) (lf 3350935) (lf 138551351017536))) (node (node (lf 114909770817673) (lf 100617260679318) (lf 68725718605853) (lf 3244381)) (node (lf 8117414157133615939724) (lf 12953526449) (lf 136904835915945) (lf 13825064984)) (node (lf 12282355879) (lf 7315496973) (lf 139104933028083) (lf 15369355310)) (node (lf 96768768688294) (lf 7852466261) (lf 3391773) (lf 128656685744206)))) (node (node (node (node (lf 1630351) (lf 133055537627226) (lf 1630351) (lf 1630351)) (lf 864788446912544936) (lf 118211661586583) (lf 3309875)) (node (lf 47832447000599) (lf 1116998273120764072) (lf 1585320401323098192) (lf 3506547)) (node (lf 35736342749201) (lf 118211393167559) (lf 1135037413930598604) (lf 123155772080156)) (node (lf 15637881001) (lf 114912858300559) (lf 16711884985) (lf 136351656640566))) (node (node (node (lf 1155085) (lf 16242221170) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 66526963769369) (lf 3440961)) (node (lf 50031738724379) (lf 35738222026797) (lf 133056612303075) (lf 3416479)) (node (lf 106113677910161) (lf 5436416009) (lf 7584161873) (lf 123155906297886)) (node (lf 7315234859) (lf 123709085573325) (lf 2072769) (lf 12885450816))) (node (node (node (lf 96217938927759) (lf 136355683172466) (lf 96217938927759) (lf 96217938927759)) (lf 1396146674501828630) (lf 121510733439131) (lf 3375437)) (node (lf 1286173) (lf 139100906021021) (lf 127008828350631) (lf 128652524994576)) (node (lf 125356406571176) (lf 120410416455883) (lf 1099011914909499570) (lf 16241279011)) (node (lf 3288719403) (lf 133605092925651) (lf 3547567) (lf 15033172035))) (node (node (lf 7674566190327676371080) (lf 35737953558569) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 1288047087694594062) (lf 581699) (lf 7181459531) (lf 1875992)) (node (lf 1384489) (lf 15906480331) (lf 139104664576181) (lf 133052584837166)) (node (lf 1450033) (lf 14832804051) (lf 3408159) (lf 138552290541646)))) (node (node (node (node (lf 891803995751956616) (lf 126458870415456) (lf 891803995751956616) (lf 891803995751956616)) (lf 63225878470707) (lf 118211594469526) (lf 3424567)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 3342709)) (node (lf 35736342732825) (lf 14430052551) (lf 925799) (lf 10469900316)) (node (lf 90068884478223274941366282) (lf 114363102445710) (lf 1711436585663037532) (lf 113262180548666))) (node (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (lf 4094074901) (lf 136904298930391) (lf 3178821)) (node (lf 50029859659787) (lf 68723570860061) (lf 958565) (lf 3383707)) (node (lf 1008894837821505680) (lf 14564270279) (lf 64329148424243) (lf 10604118046)) (node (lf 7315365933) (lf 123709085573265) (lf 138555109933248) (lf 123158187999296))) (node (node (lf 13892837519) (lf 101717107957911) (lf 120960977551514) (lf 3424599)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 127558852591782) (lf 138548129792016)) (node (lf 56628540203047) (lf 119860593524939) (lf 66528306159701) (lf 102266258800686)) (node (lf 3154468903) (lf 133055269994707) (lf 3457297) (lf 16241279043))) (node (node (lf 3422724115) (lf 66524279136281) (lf 139103053766869) (lf 3539297)) (node (lf 87971601793174) (lf 630857) (lf 129758144512202) (lf 16241279000)) (node (lf 3288670217) (lf 14027432077) (lf 2039929) (lf 105565330604086)) (node (lf 62126769446959) (lf 16443449557) (lf 3178789) (lf 126458199326806)))) (node (node (node (node (lf 13490069641) (lf 136354475212896) (lf 13490069641) (lf 13490069641)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3391803)) (node (lf 14429905047) (lf 103916399583387) (lf 15101272225) (lf 3424633)) (node (lf 53330676293661) (lf 15503909063) (lf 876623) (lf 95668115193886)) (node (lf 129205167055019) (lf 53331750412361) (lf 16980549869) (lf 12483076154))) (node (node (node (lf 25840603766799) (lf 138553901154406) (lf 25840603766799) (lf 25840603766799)) (lf 12685058227) (lf 1794139) (lf 3293509)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 2007269) (lf 95667175669776)) (node (lf 352291) (lf 15638143177) (lf 1666395090623021106) (lf 11677319203)) (node (lf 12685025453) (lf 1728595) (lf 3227907) (lf 128655746220096))) (node (node (lf 82209907429036952849072140) (lf 101167352135846) (lf 53332555817037) (lf 3391835)) (node (lf 121508719730843) (lf 1441187618913386528) (lf 66527500754985) (lf 12214255640)) (node (lf 127005338443943) (lf 6241755211) (lf 68727597867061) (lf 117659421818926)) (node (lf 97318524510351) (lf 5973385299) (lf 3375385) (lf 123159127523406))) (node (node (lf 29139004497941) (lf 66524816023593) (lf 139103053766813) (lf 3211625)) (node (lf 1318945) (lf 1745101) (lf 1941613) (lf 10469269532)) (node (lf 89464347826477860678582280) (lf 1695823) (lf 1693419988130136120) (lf 119858981978166)) (node (lf 35737416572945) (lf 1761367) (lf 3326245) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6242ac3d30821 0x1b1242bc1f90406 0x215e42b86bf03ee 0x216628b85190fc9) (w 0x146c3b480530d99 0xa0437a485b8a2e 0x217e19d830490bb 0x21861cc839706a2)) (q (w 0x218e1cc83350729 0x219641c851b0ed1 0x219428b85250ed9 0x219e35b85ec90cb) (w 0x21ae07688698c56 0x21b640b84dd103d 0x18aa437c42f0de1 0x10bc37a48718d6e))) (q (q (w 0x3b2439c84b1036 0x1eac08988758172 0xe5243bc8110e76 0x18ca43cc0530762) (w 0x21ee17086338b9e 0x21be41e886f102d 0x17cc17085cd0c61 0x21fe28b886e90fb)) (q (w 0x16b42d5831910e6 0x21dc05482a49103 0x18ac2e885ed01da 0x44c138820305c2) (w 0x1e3c39d86f90daa 0x2216350869e9107 0x136443f48878c5e 0x10542a088730022)))) (q (q (q (w 0x16ac20c88810822 0x80c170487f8b5a 0xed408586cb1103 0x2c04d83970e5e) (w 0x222e05c879c9113 0x22261a888890609 0x1044446c33b0879 0x16ac27b83910a82)) (q (w 0x223e2b6859f0b5a 0x21b4448c4a909a1 0x16b440d85ab09b6 0x224e005841490db) (w 0xcf419f8895872e 0x226628b8816912f 0x225c2d6881b09a2 0x12fc2b68351060a))) (q (q (w 0x222420b489b911e 0x1724317889b0a82 0xa0444785830d3e 0x15b42a984bf0dda) (w 0x16b440f881b10fe 0x1a6a436c86d0b56 0x164432488990ce 0x19ba44dc4bf10c2)) (q (w 0x227e34f889d8d42 0x228e2bf88a1892a 0x1e2c39b82730226 0x44c24a48a59096) (w 0x22a628b8732914f 0x160a455c66f114e 0x1ccc36d84dd0502 0x22b626e857a8b07))))) (q (q (q (q (w 0x22be40480b90f45 0x3b405482a5115a 0x229c33585d10bda 0x172434f85830226) (w 0xed445288831156 0x27c04d83430736 0x226c20a8085000a 0x168c2d585530a8a)) (q (w 0x13441aa886d10fe 0x15b41a88305112e 0x2182002c88f097e 0x160e20884170016) (w 0x162b684bf000a 0x3c4430c8670cd5 0x21fe28b873690db 0x160a441c6b70d35))) (q (q (w 0x15b425f80050a82 0x1bc4140857e800b 0x172434f857e8b07 0x22ac44288ac911f) (w 0x226e28b884a912f 0x1b3230ec6b70c39 0x1af2452c8390756 0xb82455c7370756)) (q (w 0x206a458c57f110e 0xc6c00248999132 0x22ce0068396800b 0xc4426c84d1067a) (w 0x22de28d875e916b 0x13440c2814f0336 0x22e625f831109b2 0x22e445dc5170fed)))) (q (q (q (w 0xc1427c87fb0ade 0x13dc25f856d06a2 0x184a45cc59f000a 0x10bc37448839106) (w 0x22fe1aa8452917b 0x1fec45c84a91175 0x6142744005800a 0x13441c8833d1173)) (q (w 0x23062d5831909b2 0x20da461c88d0721 0x1fe446088c58a2e 0x23060028841097e) (w 0x217a463c3d308a5 0x232e1cb88c986d6 0x233620884170016 0x12fc46683191189))) (q (q (w 0x143fc88410ada 0x225c41b48c59182 0x1b3c26c84190756 0x13402b800d082a) (w 0xd641b583970016 0x230446283d30636 0x16ac42288410aa6 0x143fc85ad1032)) (q (w 0x104446688c2912f 0x225c25585410632 0x16ac25f80050ff2 0x1daa002c56d0b5a) (w 0x135c0b485418a36 0x20dc13984db0f12 0x1a7c456857f0af6 0x49c24a866f0b92)))))) (q (q (q (q (q (w 0x23061da8304912f 0x225c36788c38762 0x154c25f83910736 0x53c0d38144918b) (w 0x9942e181630bfa 0x138417c87890c7e 0x5ec134827304f6 0x15ec1e08085106e)) (q (w 0x100c20388ad0afe 0x17442e486530d3e 0x49c24a866b0cde 0xc141ae83b10d9e) (w 0x154c25f839b066a 0x108441387d30e96 0xdf4182417b860e 0x17c41b802f0622))) (q (q (w 0x172c34f85d7115a 0x125433786710b92 0x154c25f81270406 0x1b3c0298540805f) (w 0xec210802f034f 0xbc1d581a6805f 0x202c462817b072a 0x15b42d0859f08a6)) (q (w 0x211421088410ade 0x142d688190b56 0x145c18e8836805f 0x4c07d417b9082) (w 0x1b3c1d58896834f 0x5b43c44541809a 0x15fc41b827309ae 0x19bc2e4869f115a)))) (q (q (q (w 0xcf43678127092a 0xe6c1b58305076a 0x154c25f8541072e 0x15b4017817b0a83) (w 0x16ac42284211082 0xbe00285ad1032 0x1a8a0bdc5411189 0x20dc32c88ad0b9a)) (q (w 0x5ec183831d0806 0xbc1df84210aa6 0x16ac42088451032 0xbe002856d0b5a) (w 0x5ee09382731145 0x1b422a0c6cd0f0e 0x150428b878b02f6 0x226c41e417b8842))) (q (q (w 0x99c44c817b0a83 0xe542a1839b0762 0x3c182835109ee 0xc7418980150026) (w 0x16b42d58553097e 0x17d20bdc59f0ada 0xd4446045a18b9e 0x170e0268399072e)) (q (w 0x59c2e5c19f03d9 0x17d628b883c8baf 0x15fa338c5ab0a81 0x19bc2e4869f10ba) (w 0x9cc132878a912f 0x1db40fa88b104d2 0xe5c0058059001a 0xe6c44b84949137))))) (q (q (q (q (w 0x10842a985171136 0x1a7c2c14897824e 0x229424a866f0b92 0x49c2108553112e) (w 0x175e02c85d68b07 0x15b40bd85c30b05 0x109c3764583897e 0x16b42c188988d3f)) (q (w 0x225e05482a68b07 0x1b3244dc2270545 0x19c42c186d10a2e 0xbc002817b0b86) (w 0x13a22c1c4bf0ada 0x134426c8185116a 0x12fc0bd85830952 0x16002802f0b56))) (q (q (w 0x1c5a017c1f705c1 0x12520bdc80d08c6 0x1bd22c1c2e10a66 0xc1c1cc45c38a2e) (w 0x22d604b88748ce3 0xac438b48c18226 0x1e8c28b87a6918b 0x233e28b87bc919b)) (q (w 0x16bc00288d18f82 0x66c28d875891a7 0x134426c8185029e 0x1f042b788d30622) (w 0x13dc1a8830509f2 0x16bc00287bf0b3e 0x12522cfc4bf0ada 0x233a469c3ab0246)))) (q (q (q (w 0x1efc3e0859f0952 0x20e2002c5af000a 0x3ba2cfc5150a3a 0x235608988cf8172) (w 0x97a465c8cb0731 0x235e0b184d7031e 0x2366089810f0d95 0x3fc24a84211179)) (q (w 0x23760b584d691b7 0x3ea46fc3b7072d 0x1a9c30548e18262 0x51410e85f70c17) (w 0x238e139824c843b 0x15d2472c2b305b5 0xcec20a4247848e 0x22c07848e7866a))) (q (q (w 0x8f411448e9821a 0x23b630e862a91d7 0xba407d48ef852a 0x1c241aa871491e3) (w 0xfb446448f38e1a 0x23de0b484d291eb 0x23e616f886901e1 0x23ee35686af0cd9)) (q (w 0x1dea47ec05b01f1 0x1aaa47fc75500b6 0x19d433949018ba2 0x124c482c6311207) (w 0x17262e48616920f 0x24042f6461784a2 0x242643084928bdb 0x242e35686af0c59))))))) (q (q (q (q (q (q (w 0x1adc32e490d85be 0x188a488c66b121f 0x1abc30f49138b9a 0x198a48ac5ef0c3f) (w 0x241c16f49139226 0xbe42e38640922f 0xecc18249198bfe 0x247618c83909237)) (q (w 0x115a48dc4731235 0x1d8a48fc47b069e 0xc12490c7df00b6 0x1adc3094923875e) (w 0x2496443857e8c27 0x944493c6130c55 0x24ae10a82969253 0x944496c5cd0c31))) (q (q (w 0x1a8432b492f8be6 0x101c499c5f11263 0x24de35b8652926b 0x17242f849398d36) (w 0x24f60b482669277 0x1e3a23dc47b0609 0x24fe3c0877d0842 0x1ab24a0c9370cd5)) (q (w 0x17342f946ad8d5e 0x194e43886528be7 0x1e043db8273103d 0x173433984929287) (w 0x19ce02d81e88b9b 0x53a4a2c63705f1 0x14643944835906a 0x14643d849478e6e)))) (q (q (q (w 0x17fa4a5c7c11293 0x152a2e3c1450b8e 0x241416f45ff897e 0x253e0cf81e6929b) (w 0x3f24a8c19f09f5 0x187c30a495380b6 0x152a4aac253052e 0x12a427c45678ace)) (q (w 0x2566357865e92af 0x24d4078495b8caa 0x1cdc28a873492bb 0x25860b484d692bf) (w 0x1ca24b1c16903d9 0x1cd24b2c7330a46 0x1c724b3c7290a3e 0x1c4a4b4c2b30562))) (q (q (w 0x1ea24b5c7a30562 0x1dca4b6c7190562 0x1ec24b7c701057a 0x21f407849718a4e) (w 0x25d623e80e292e7 0x25de25c84bf0a91 0x25e628e85171081 0xe6419d836b0779)) (q (w 0x14843b6497b872e 0x14543b5497d9082 0x1dc24bec97d0a36 0x20624bfc75f0842) (w 0x119c40149818a42 0x144a4c1c70f1042 0xef24c2c4bd06ea 0xe5a4c3c2fd05fe))))) (q (q (q (q (w 0x1a843464989863a 0xd624c5c6210d1b 0x1adc344498d86d6 0x5a4c8c62b131f) (w 0x242c16e49938636 0x1a2c3578614932b 0x1a264808688932f 0x125a480c31b0731)) (q (w 0x1a6c2c04497913e 0x266e1cd83969333 0x267611e82450549 0xa5a34ec6ad0d39) (w 0x16e24cfc2dd11da 0x42fb89a18d4e 0x155c2bf49a3828a 0x2696217857e8aaf))) (q (q (w 0x1a2a4d3c5550e75 0x9dc376468b8d5e 0x269c39e49a9903e 0x26ae14086de934f) (w 0x212ec21504b9 0xe5a2dcc5bb0b72 0x155429e45bb8026 0x9444418580935b)) (q (w 0x26c60dc81a4935f 0x26ce13882730df1 0x1d624dac8ed0531 0x18924dbc75504e6) (w 0x9dc4d245cf8b9e 0x125e21784970c4b 0x9444d2c08501f9 0x12b625c84ac9373)))) (q (q (q (w 0x3ea4ddc61d0d55 0xd541cc49bd80ae 0x270644f8580937f 0x5444e1c19303d9) (w 0x271e0cf81e8938b 0x1c924e4c2770dcd 0x85c29f49cb84e6 0x11de23b847a939b)) (q (w 0x6fc0f4447b88a6 0x6040f449cf8376 0x274e10b829693a3 0x1fba325c6a70c95) (w 0x11c448d49d58aaa 0x275e1aa84589237 0x13524ecc4db0b01 0x7d436844d589b6))) (q (q (w 0x72c0fb89db8eda 0x276e42b89da93bb 0xe624efc5010b39 0x12841cb49e180ae) (w 0x279613b87c493c7 0x279e02b801101f9 0x11624f4c0c10275 0xc641cc49eb87a6)) (q (w 0x27be239845693db 0x114a4f8c4730609 0xadc38349f388e6 0x4400a841693eb) (w 0x27e61fa830493ef 0x11524fdc05b0729 0x53410949fd86da 0x23d647a841493ff)))))) (q (q (q (q (q (w 0x280621884350609 0xa3a501c31b082d 0xfbc1824a05828e 0x282623889f0940f) (w 0x1554505c4270afd 0x283e2d887b6941b 0x248a508c5530af9 0x16c1cc49238766)) (q (w 0x1744355859c9427 0x44d086368ba3 0x89c133463785f2 0x285611382a89343) (w 0x1b7248cc9190289 0x12aa50bc75504e2 0x253424844ab8972 0x28661d58494929b))) (q (q (w 0x11541fcc3f90a91 0xd541c84a1b87a2 0x287e23a8454943b 0x1162510c8610921) (w 0x23407649fd93fa 0x289611385509447 0x17ba513c4cf0959 0xd2c31b4a298d5e)) (q (w 0xcd426b4347868e 0x245414c4a2b867a 0x28be0558a23145b 0x28c6127893b01e1) (w 0x15c2519c2bd05b9 0xb722a2c2430a8a 0x174432e4571924a 0x250424a45d18886)))) (q (q (q (w 0x1e4251ac407124b 0x16cc2d587770566 0x28a6514865e946f 0x28e605c844910ea) (w 0x28ee1e483c10c6d 0x3bc51ec8610929 0x290602083a3147f 0x1602521c0ab01d9)) (q (w 0x137421788a19142 0x2342118934948b 0xf341ab4a479446 0xc0384a49860a) (w 0xc6420b4a4b80e6 0x293e2308448949b 0x12424e8c9d103d9 0x1932528c4471222))) (q (q (w 0x41a685c50c52 0x295628484f694a7 0x89c2a54a5786a2 0x4a405f80f894b3) (w 0x30407c4a5b80a2 0x13a252fc12914bb 0x43436e4a618ad2 0x24b6496865894c7)) (q (w 0x93a532c2ab054d 0x22742484a679276 0x24cc07846578cae 0x28f4076489d880a) (w 0x24d649a80ec94d3 0xe7c24a4a6b812e 0x29be167870094db 0x29c623084630ee6))))) (q (q (q (q (w 0x1b72531ca630e3d 0x190417c4a73885e 0x29d609286dc8c83 0x109c36e4a778eb2) (w 0x134400a84d294f3 0x144c0a38a6114f7 0xbfc25485490ada 0x29f6485859c94c3)) (q (w 0x165a53fc39b0925 0x108c36e4a8191f6 0x2a162d887629507 0x28ca32cc6750cb1) (w 0x186a543c6770c66 0x4c209461b8c6a 0x3c1c84a898822 0x2a0c3af4a8b872a))) (q (q (w 0xc6c0058398951b 0x16ac4bf4a8f9406 0x2a1e54384909523 0x682549c2b7052d) (w 0x14643b64a958542 0x21943b38a60952f 0x1afc028871e94c3 0x124c43080ee9533)) (q (w 0x5400982649537 0x2a7e0088260953b 0x139c53d4aa184be 0x90c0a785751547) (w 0x219425485490aa2 0x298418285090a1a 0x24442494a618ece 0x19b453a8492954b)))) (q (q (q (w 0x2aa604b80ec954f 0x1a52555c2810db9 0x158c31f8aad8cd2 0x61c1324aaf85f2) (w 0x19bc49884049563 0x2ad600982669567 0x15ac182850d029d 0x58c2694ab787e2)) (q (w 0x2a8e5518ab69573 0x21942548a610ece 0x2aee28c875c956f 0xf541b78375123a) (w 0x21943b38abd860a 0x2ab43234abf94c2 0xea411c830d0ac2 0x123c2cb84030742))) (q (q (w 0x1abc33586ab0caa 0x174432e865f0d6e 0x6f427e83450886 0xf741e785130ebe) (w 0x10fc2308abf05fe 0x14d43b387650eb6 0x130453083bf09fe 0x15dc3b688650952)) (q (w 0x2a5422b46478b2a 0xdbc1bc850d09fa 0x197e25483d1060a 0x2adc323854b0ec2) (w 0x16ac3b988650952 0x191e542876714c2 0x219231dc63b05f1 0x29843b3843f157a)))))))) (q (q (q (q (q (q (q (w 0x3fc0748700952b 0xe9c1b4849301a2 0x1a4c343863d05f2 0x1aac2cb82390ac2) (w 0x197435b864f0cd6 0x13f41a284430ba2 0x6f40e381c9083e 0xfcc1f785130ebe)) (q (w 0x2a5417f83dd079e 0x14d43b2875b08c2 0x219425483bf09fe 0x1dcc32385770eda) (w 0x2a143b38a610b56 0x197c551854a81a3 0x29843b380d10ec2 0x1342068c8650952))) (q (q (w 0x191e2748369863a 0x13621b4c4a906d1 0xda40c2864f863a 0x2aec25487670c8e) (w 0x34643280d10eda 0xda626888b909b1 0x298a323c28b04c9 0xd44545465f8136)) (q (w 0x27ca35bc3051246 0x2e422448b986a6 0x18fe31f82f893e7 0x15d2530c35308a5) (w 0x298e2a485510486 0x2a16140811705b9 0x2a6254ac89f0af5 0x1d5a54cc113024e)))) (q (q (q (w 0x29be05c80ad14de 0x1972331c6750cc5 0x25c127465d90e2 0x2a8e1ab84f690e3) (w 0xb72556caab0eb1 0x2aec3b64ab7910e 0x1d9c1b4831d157b 0x2b0618c8410957f)) (q (w 0x12a42a48569157d 0x26ec2cd456990ca 0xc141a88abc957f 0x12a427b87670ad2) (w 0x3ba2b4c0d110ca 0x12fc2b94ac38082 0x91e25f82468ae7 0x21622bac4bf0ae9))) (q (q (w 0x12ec274485b90b6 0x144e25e851289d3 0x1442287c4bd0a1d 0xb5c4ed4511897a) (w 0x151625f854493b7 0x138a0cbc13f032d 0x12dc2b144e38966 0xd36178834c8ac7)) (q (w 0x15822b2c4b70ac9 0x50410f4561896e 0x86e0a0821a843f 0x562283c4b50a0d) (w 0xbbc1864159827a 0x50e0a184a6861b 0x294a10ec1410439 0xbc41a344a785e2))))) (q (q (q (q (w 0x28ee1798a3a868f 0x22e0c5c10001 0x16f400045c58b8a 0x62df80008b7b) (w 0x5122dfc5f70289 0x17ec0a245f78bf2 0x5162fe81448bf3 0xbe20bfc60502fd)) (q (w 0x18f417c45fb8c72 0x179e35785e685f3 0x178a2f0c6a10bc1 0x19d42f445e38cea) (w 0x176631a85d88bd3 0x17aa2f2c6350bc9 0x1a9c33c45eb8c6a 0x181635386428bfb))) (q (q (w 0x1832300c6a70c01 0x1aa42de460d8d52 0x17de35485f68b7b 0x22fdc6a90bf5) (w 0x1a642fc40018d32 0x18d634c863a8bf3 0x170217cc68705f1 0x19a431f45c18cd2)) (q (w 0x182631486088c73 0x189a308c6290c21 0x18a42e246278c52 0x12c417a81428b8b) (w 0x12be25c84ae8287 0x28ba2a2c3f10a89 0x44452046298202 0x18f60868a468c77)))) (q (q (q (w 0x1076212841d0c71 0xc1c1c8463f8806 0xc742d883688c87 0x19a618283d106ae) (w 0xda433ac31f07a9 0x19a417f83530b62 0x12a427b85690ece 0x2a4a334c86501a2)) (q (w 0x2e45114679815e 0x3fc09686dd0e3e 0x1a6615882dc8d0f 0x68a350c2811465) (w 0x1a9e15482a50376 0x183a354c63305bd 0x24e4202460f8b82 0xd3c54546af8afe))) (q (q (w 0x290605f80e4945f 0x2aa2523c8850b01 0xfbc1fc4a53815a 0x152c1f8855087f3) (w 0x2b16077871e9527 0x171a563c3590721 0x19a44be42bb8576 0x136c45984d68cd3)) (q (w 0x63c2744ac98632 0x2b362e2867c9597 0x221e17088870b01 0x135a567c3bf0a99) (w 0x1aa2568c4db02a2 0x30c3ab4ad383de 0xb743808ad58566 0xefc22a4ad79466)))))) (q (q (q (q (q (w 0x105a56cc4050152 0x2aac2be4adb863e 0x25bc2cd86b1110a 0x1dcc22d85b50eb2) (w 0x1dcc3b785550906 0x19a43b383050902 0x2b763b4876d09ba 0x234223895b0809)) (q (w 0x1dc256fc3c7084e 0x2142044add95ba 0x1c7c1b480f7060e 0x14e405480ad094a) (w 0x2b863b383c7088e 0x2b843af8ac11575 0x1aac49b890f131e 0x12643ac896f0b36))) (q (q (w 0x1554380845b0b6a 0x1dcc334876f0ee2 0x120c1f783f50eda 0xc1424084710ec2) (w 0x1aba240cadd0ece 0x16c42404499811e 0x19e429b84468903 0x194c17046af8b36)) (q (w 0x109c140808d080a 0x215c3ac86dd0e3e 0x3fc0998135025a 0x19ec183863e8ca7) (w 0x18fe252814306d2 0x1c7c36e80ad15bd 0x2aac1704abb8262 0x129427f84f695bb)))) (q (q (q (w 0x110c29c8597068a 0x18b4487898f0d5a 0x48436e4adf8c56 0xedc35f875915ba) (w 0x2192570c5b50946 0x119429c85170c7e 0x18ac56f8937131e 0x2af41db885715c2)) (q (w 0x1d9c3ad87650946 0xf1c275876d0902 0x16b43b985550b6a 0x18fe3b886690ede) (w 0x2b7c42b8aab05c5 0x1c044b784671576 0x155431f80ff0ca6 0x16d42d687590ee6))) (q (q (w 0x19a43b78771078e 0x24342cd463f8eda 0x46c2aa8467057a 0x2aae0de8512921b) (w 0x2b7e27b8abb89fa 0x1044560838d095a 0x1d5c520871e871b 0xb6c472810f0556)) (q (w 0xc641b44a4185c2 0x263c29c8865094a 0xfcc5568a410c56 0x2434380838d077e) (w 0x2af41db86bf10ae 0x12043b383050946 0x1d6431f875f0eda 0x16b43b985550b6a))))) (q (q (q (q (w 0xe363b886690ede 0x1ad431986a10db9 0x1d6423382bd0b36 0x15f2350c0ff0aaa) (w 0x18bc44288651592 0x215c36e828105c2 0x2af435087010266 0x15541c680ff0942)) (q (w 0x16d42d687590ee6 0x1dbc3b8863f0ebe 0xe364be876d0cd2 0xb8231fc08f0809) (w 0xedc35f88570242 0x1464352875d0c66 0x1d6414085550afe 0x99c00680fa9483))) (q (q (w 0x23c10a871f0eaa 0x101429e8085011a 0x15fc34d8937131e 0x1d643b982810aaa) (w 0x10643b885b50b5a 0x10c43af83c70dba 0x1dbc3b38305071a 0x9dc24c4ac98cd2)) (q (w 0xe3424f8ac88933 0x141c31c8684871b 0x138a564c1b70d0b 0x50a2fbc5f70cfe) (w 0x131c29c4acd959a 0x223e213888e898f 0x1b72570c04901f5 0x16d43b68a791482)))) (q (q (q (w 0x19a43b785ad0ee6 0x290624084a30ee2 0x25f2571c3cd1511 0x11445454ae5917e) (w 0x115c1aa897c95cf 0x1d74574cae515ce 0x1d7c52084a1152e 0x12043b3830515c6)) (q (w 0x288a520c38d0ec2 0x2b9455e4ae38212 0xe343b08a4107da 0xe362408767060a) (w 0x2462240c09901f5 0x1662520c5050a06 0xd5456f4abd8d5a 0x2b961df841295bf))) (q (q (w 0x1abe23380af0d5d 0x111a1c6c5b10719 0x2b72575c0ad08ce 0x4d43ac8add90ae) (w 0x3a209ac13301fe 0x3c20b4aed8106 0x2bc63b3814e95df 0x26da579c11f1299)) (q (w 0x2bd6134821504c2 0x14fa57bc383091d 0x110a57cc4f7094a 0xbfc21e4afb877e) (w 0x10461ec841095fb 0x1dc2283c6830a0d 0xc54268468394e6 0x2c062548a6295ff))))))) (q (q (q (q (q (q (w 0x29da581c4a909ed 0x8d42b14a778b5e 0xf3c2a44b058b02 0x2c142bd4b078ada) (w 0x2c2618a84d6960b 0x1d9c18283d10ad1 0x2c3604f8ada9617 0x1242587c3d31511)) (q (w 0x2c4e2cd8b1191f6 0x1d9c58082fd0ad1 0x2c5e3018158962b 0x3440de82fb0a25) (w 0x2c662548b0309fa 0x2c6e26c833909a5 0x124258ec9d909ad 0xac45794ab39566))) (q (q (w 0x2c0c1b68aa295e7 0xc7c20a4b1f8952 0xa9c11f822a9643 0xbec57e4b238552) (w 0x242648480ec95fb 0x89c3aa8277049d 0x8942a54b25842a 0xd1457d456f8ade)) (q (w 0x100a57dcb19162a 0x25bc5424b27877e 0xaac2cd4a858e02 0x1d6454286dc9653) (w 0x9fc10082da950b 0x166c2af855d1482 0x674289455d8b3a 0x2a1609a8a849483)))) (q (q (q (w 0x1d9c58c844d1601 0x2cae49b8b26889b 0x290627e8a4109ed 0x2cb6161819d054d) (w 0x97a597c4a50a71 0x11e41824b31844e 0xde4555447988fa 0x65a555c4f709fa)) (q (w 0x2c82303c5f90c0e 0x26c20a4b338136 0x124c47d859c966b 0x2cde23682b711f7) (w 0x99c132823d0459 0x2cee04c816d1673 0x25ba59ec4190929 0xc1256ac2df15aa))) (q (q (w 0x68259fc4390866 0x143627b84fd0a1a 0x2bfa5a0c4e509a1 0x27c5904aff89ca) (w 0xfd41b9885e9687 0x2d161eb845290bf 0xb7a5a3c2b305b9 0xd4c52a4b498566)) (q (w 0x2d2e11582a294ab 0x2d36086808d1469 0x2d3e3ac88571691 0x2d4617e82ff0719) (w 0x9925a9c4ad09ed 0xacc4a64b55899a 0x58c1108af096af 0x67404f826504c2))))) (q (q (q (q (w 0x2d562c88b5495e3 0x2d5a4cac9950b35 0x22c0764b59824a 0xde41b7845296b7) (w 0xbec17f843a88a7 0x2d761b983048877 0x15325afc2270549 0x12425b0c56b044a)) (q (w 0xf542a44b639506 0x2bfe2548afe96cb 0x1aba321c3450c85 0x4a407c46af856e) (w 0x1c7c3808b6780a2 0x2da605480b9015e 0x243c20186430885 0xbfc5a24643926e))) (q (q (w 0x2d125b5cadf1556 0x2db642f88bf07da 0x3ea5b7c31909a1 0x1c7c35f80510cbe) (w 0x2dc607f810d0246 0x1afc060805101f1 0x464091871f0e02 0x2dce36e80ff021a)) (q (w 0x2b125bac3ed117d 0x285a562c03b00ae 0x13ec170875715e2 0xec41ba8857169e) (w 0xc641a886330722 0x1244432897d0cee 0x1d743b38b3f14ea 0x1d643b68419152e)))) (q (q (q (w 0x19ac53a8490942f 0xc32578c4190c86 0x1714253864905ee 0x111c015807980f2) (w 0xbde20284030886 0x123c3358937121e 0x145428b8af10736 0x1d6c50b875f078e)) (q (w 0x106454b875d0e7e 0x285e3b787590eda 0xc644f6800d09ad 0x1d9c59f834f10ca) (w 0x2bc62c58a970eba 0x25f41aa8b6d1515 0x1dcc50b876115e2 0x1d9c2d585b30b1e))) (q (q (w 0x163e3b18a970eba 0x68250bcb710db9 0xc6c44a4af1837a 0x285e50b8492912b) (w 0xd14221865f1549 0x10544c3804d0732 0x2b0418c83bf0822 0x197e1cd843f0ec6)) (q (w 0x192e4a2864b0699 0x14e429f82310ac9 0x18e4349867b0286 0x1e4202469385f2) (w 0x18fa03cc02b0806 0x1341ca463f8846 0x1d8432f8894954b 0x163c54b875d10ca)))))) (q (q (q (q (q (w 0x2d3e545875c8cbf 0x110c4ac866d16c5 0x2a644c44b63878e 0x2d3c1a28b6316db) (w 0x16cc3ac8a970eba 0xb841348592969f 0x2dde18e839896c7 0x144c57c4a999532)) (q (w 0xa9c152819d042a 0x167415582b30eae 0x106c325835d0a06 0x2a403c802b083e) (w 0x263c3568443088e 0x19ac3368937121e 0x1d6c3b28a990926 0x1dcc3b6875d0e7e))) (q (q (w 0xae27584c1078e 0xd142218959154d 0x25f41cd83c70056 0x16cc3ac8a97169e) (w 0x197c3af88650b56 0xae3b787630ec2 0xec02b80f10e3d 0x16844be835513da)) (q (w 0xe6c04284930cee 0x219418c8895082a 0x1d6454b875d14ea 0xd545b540798b66) (w 0x197e1aa8a8a86bb 0x1afa53aca970eba 0x1dca552c3ab154a 0xb642ce4aa795aa)))) (q (q (q (w 0x1dcc56b8aa70a5a 0x139442b8b62954f 0x14e41828553076a 0x115c1df83ef06e6) (w 0x263c3568aa708b2 0x19dc335866d0c66 0x2a6453a839b0926 0xd541ae84a5095a)) (q (w 0x1d64015807912fa 0x1d9c2d585b30eda 0x1dbc3b18a970eba 0x2a4562402b8b1e) (w 0x163e23c845680f3 0x110c1df800b082d 0x2dc4248866b121e 0x24741cb83450dba))) (q (q (w 0x106454b875d0632 0x2a9e186840294eb 0x15542bd85290b2d 0xbde1e382f695ab) (w 0x2b5e17e830f0821 0x2be61a284c116a5 0xe425a7c3f516e9 0x221456a4b638622)) (q (w 0x123c336866f0d5a 0x1d7453a889496d7 0x14c41704a75952e 0x1d645568b718b02) (w 0x18cc44285af14ee 0x2dac33b866f0ee6 0x29d41cd8a73091e 0x1d8401587710ec6))))) (q (q (q (q (w 0x2dd6432876d0ede 0x1dbc3b18a7316d5 0x24741cd802b0ee2 0x2a5c3ae8b7506aa) (w 0x1e422b4b798eda 0x2c4734b7b86aa 0x19dc2d08b7b08ee 0x27b43b38a770926)) (q (w 0x1d741aa891d0736 0x2de43b948e7952e 0x21945ba876311ce 0x16bc5b6875891cf) (w 0x12443b68ad50ee6 0x190c335869b0d56 0x2db654b875d078e 0x1d743b78aa516d5))) (q (q (w 0x2b9c22b4aa5952e 0x1db2573c355117e 0x2b9c23b8773154a 0x1d841aa83910622) (w 0x1d743b7876716da 0x19c2552c75f152e 0xefc0548403158a 0x19c61aa88bf08ae)) (q (w 0x19c423b83b515b9 0x1dcc2d787591532 0x1684319876716d6 0xbdc3b083550cee) (w 0x123c3358937121e 0x1cfc27584c10736 0x1db454b875d0eb6 0x21943af876f154a)))) (q (q (q (w 0x1dc43b188e712fe 0xc64459402b8056 0x25fe2aa859a91cf 0xda254cc33f06d1) (w 0x227c2484aa5867a 0xae015897c913f 0x7f60fe82010b8d 0x14bc2cb869d0af5)) (q (w 0x1a762aa8b6b0a56 0x3c2562c537049d 0xf1c3214add812e 0x2dae5b987608c87) (w 0xf1c17b8af90885 0x2be6487893709d6 0x15a427283111121 0xd543b08443077e))) (q (q (w 0x21942b4cb19068a 0x243c0158a970eba 0xd141ca4b6d8cd6 0x2dd6026839696e7) (w 0x1afc4328b79863a 0x123c1cd876d0756 0x2a5c3ae876316da 0x18e434a856096db)) (q (w 0x1dc45b6897c8ac3 0xc141a88b0296db 0x1d9c57f8b0701a2 0xdb44fc40d18952) (w 0x1dc42d58b6c93f3 0x22445528a7496db 0x1d7418c87670952 0x2db42bb897d152e))))))))) (q (q (q (q (q (q (q (q (w 0x25f253ac7630056 0x29d43b083d3162a 0x29d65b685770056 0xbf42cb855316c9) (w 0xc7424783690a56 0x2564487866d0d56 0x1db43b38afb0952 0x1dcc21f8a970eba)) (q (w 0xd5458c4aa592fa 0x29d4552876112fa 0x2db42bb8a970eba 0x29d643287630056) (w 0xda419e833f1129 0xc643b384a91122 0x2c5653b8490954b 0x2db42bb8aa512f9))) (q (q (w 0x2c6654b875d0056 0x1d9c17e831d06d1 0x145b24b7d8952 0x2d9627584a916fa) (w 0x10fc54b875d0aee 0xcf41c84b7d92fa 0x295458583111122 0x135a585c4a906aa)) (q (w 0x2b442c04b7f89b6 0x2e064db82e095a3 0x1d84585cb0b12f9 0x2a5c3ae8b1916fa) (w 0x2c660158a7516da 0x22142c085af1559 0x1da426e8b150cde 0x2db453a8b190eda)))) (q (q (q (w 0xe6c50b4a758ec6 0x25f250bca8d112a 0x1dc4335890f0ad2 0x1d7450b8a970eba) (w 0x15822b4c419152e 0x16742cb823907ce 0x1d8c2b488648ac3 0x1dc42d58a750056)) (q (w 0xae3b18a7514e6 0xe422b4c5531651 0x21ec33b4a1786a2 0x29ce28e876a90f7) (w 0x1d5413b8ad104a1 0x21443a871f013a 0x8a253ac319149a 0xdb45034aad847e))) (q (q (w 0x24dc48782f6940f 0x153217bc4910cd6 0x21922b4c2a50ad2 0x19aa568c90f15f6) (w 0x14fa57cc49115f2 0x18e434a4afb842a 0x2c9443a87568d2b 0x108424a4b15811a)) (q (w 0x2c96183899a9633 0x19dc1cc85a116f5 0xd541cd84950636 0x11843b0845b15ce) (w 0x2a5c3ae87630056 0x143456f4b2992fa 0xe640058b21095a 0xd5422b80c30636))))) (q (q (q (q (w 0x116c594841912fa 0x11843b0846d0e02 0x1d743b1802b0ee6 0x1345bb4b29952e) (w 0xd745a284ad130e 0x2ca44be8ae706aa 0x1d8422d8a970eba 0x1dcc3b1802b08c2)) (q (w 0x168449b86709653 0x1d8c24a86770cd6 0xac22d8ae70736 0x29a2338ca970eba) (w 0x2c0428b6d9336 0x30438f831b1406 0xf4c20c84550152 0x11b4380845b161e))) (q (q (w 0x1d845948a970eba 0x1d8c015877308c2 0x2df60b6864e9653 0x5b45c1c31d09ad) (w 0x1d7c338897c970b 0x1dcc23087611652 0x29ca5c3c02b0ec6 0x2a0c5c34a738ce2)) (q (w 0x2ca63b18b290ebe 0x29345c3c3ed07b1 0xc6444a83970016 0x16a453887569713) (w 0xfb41fb84f114ea 0x1d9c19d88cb06d2 0x19dc30d85a108b6 0xe643b8866f110a)))) (q (q (q (w 0x29bc2d44a718632 0x2141f884f101da 0x1054544841106d2 0xe6436e8a7115ae) (w 0x16842d58b890ece 0xac22d83190cee 0x1d7459487630ec2 0xf645474a6f952e)) (q (w 0x29bc026838f130e 0x29be54b875d1712 0x293459083ed1119 0x16ac537871f0136) (w 0x2ca454b875d1712 0xe6c5c44a6f8ebe 0x1d743af8a6f092a 0x21944be8763152e))) (q (q (w 0x1d8c2d5868294df 0x1342341cb2914de 0x2da435f4a6f9532 0x9ec139807b0436) (w 0x160c225853f1432 0x18cc4ac868b0cde 0x2a9c32d86551262 0x18442fe86050286)) (q (w 0x1d6c3b28641128a 0x86e1e38a970eba 0x14fc2c0808515e9 0x24dc4c78885080a) (w 0x1254252866b0cde 0xc841d484e106d2 0x1d9c2d787590436 0x1304275845d08be)))))) (q (q (q (q (q (w 0x16ac3b883450eda 0xf1c54b875d0722 0x2ca43b787610d06 0x12522c1c7630056) (w 0x16ac5944611952a 0x25143028aa694e3 0x129457d82608c0b 0x9a42d78369136e)) (q (w 0x181419084e10b02 0x10140428a710ee2 0x19bc49b898f110a 0x160c1cd84950cd6) (w 0x2ca43ad87650ece 0x1d8c015845d08be 0x1d843b78683078e 0x13863b684c1152e))) (q (q (w 0xd142d7821b0eb1 0x1afc349804d072a 0x125450c839b0752 0x1954498868b0cde) (w 0x1d9427083070806 0x117422f85950eb6 0x1a0c1e387630056 0x1d7427587610ede)) (q (w 0x1db42608b29152e 0x138632c868e8437 0x2a0c4be821b10c9 0x2c8210dc7630d06) (w 0x219c005866b167a 0xd541cd839916f6 0xac22d876315ce 0x160e54b875d0632)))) (q (q (q (w 0xd3c48f80790731 0x1d9c4fb83cd060a 0x4420a40798632 0x19ac24a84190c0b) (w 0xe6c19e807910ce 0x12bc5b784d911ce 0x86c3b183190b06 0x1e654b875d1652)) (q (w 0x86c3b18a910ce1 0x1e603c875f1652 0x25f210dc3111681 0xc1203cc86500f2) (w 0x344552458386ea 0x1d74594807912fa 0x16ac5b240d1952e 0x2a5c3ae80d112fa))) (q (q (w 0x3464328b2900f2 0x26c0058b6d0e3d 0x2a418c8a4d010a 0x3b444486248ce3) (w 0x21404f871f0eaa 0x154c18784170136 0x12ac5838549087a 0x1dc405486dd0ce2)) (q (w 0x10642d58455117e 0x116c3b18b0f07a6 0x34459480790056 0x2ca221eca970eba) (w 0x1d7406880791616 0xc4c1cb4079952e 0x1da453980d08ce3 0x2a3421e875f00f2))))) (q (q (q (q (w 0x2daa03cc763087a 0x2a5c3ae877308c2 0xae3b1802b00f2 0xaa068c3c70809) (w 0xae3b1807914ee 0x25f203cc3c70805 0xcdc1c6843d86a2 0x2d4449188df072a)) (q (w 0xac3b38a970eba 0x1a4e2aa85708d07 0x248c251804d0d05 0x1d74099876716a2) (w 0x2192341c02b152e 0x1d7446f87638622 0x2b523b4c02b152e 0x248c321869b0d56))) (q (q (w 0x2a5c3ae802b16a2 0x2b5c3af8a790ece 0x1d7402687689113 0x1a0c242838d152e) (w 0xf1c44e46838056 0x10f448e4769811a 0x1d745a889231402 0x10f60158767152e)) (q (w 0x1b7409082811161 0x15542da87590832 0x22c601585b10ee2 0x116c24288890719) (w 0x248c29a88b10946 0x1d9c54b875d16a2 0x1d644ed876d0d7e 0xac2d887710b6a)))) (q (q (q (w 0x224443248898ec2 0x248c19f8337158e 0x1d9c54b875d16a2 0x22c6015866905f6) (w 0x2c08789a11701 0x1d5c02b871f1166 0x18ac355855d0566 0x1d94563839715a2)) (q (w 0x1dc43b6873f0eb6 0x128c22d832105f6 0x1d644ed87611162 0x1dbc33486bf0b6a) (w 0x248c34187731112 0x2a5c3ae876716a2 0x19a43b1802b0b62 0x2a5c3ae88890ede))) (q (q (w 0x15763b9802b0d06 0x15fc21388950ebd 0x1d745a889230aaa 0x1dc41408767152e) (w 0xac2da87590b62 0x2a422085688e7f 0x2b8c58a83bf0eae 0x22543af86530d0e)) (q (w 0x1ab4442873f0ede 0x18b431788670c26 0x4d438f86dd0c56 0x157407f849f025a) (w 0x1d745a889230ec2 0x1afc3b98767152e 0x16c43b8876d0d06 0x11d457441358056))))))) (q (q (q (q (q (q (w 0xac5a88923026a 0x4d63b38a970eba 0x106421e86430ebd 0x2a5c3ae8b511246) (w 0x10f601588650ece 0xdb41e38b2f1555 0x128c44a84890ebe 0x25f4355898f087a)) (q (w 0x1d8423386a10b36 0x2a5c3ae8b511246 0x1d644b787010ece 0x1dc42aa81350b6a) (w 0x10f63b9802b0b62 0x2aac1c683110959 0x2b9c1aa84730722 0x248c29a843d12fa))) (q (q (w 0x2a5c3ae802b16a2 0x1134432438d8ece 0x2194448897c887b 0x1dbc334833f066e) (w 0x1daa220c02b071a 0x1ab42ce850115a2 0x128c542862b0c5a 0x248c3b0848908ce)) (q (w 0x1d9c54b875d16a2 0x19a417d87010ee6 0x1dc43b6838d0ede 0x16d43ac896f0b62) (w 0x4d622081350056 0x2b9a220c30f10a9 0x1d9c5a88923087a 0x1dbc01581350b62)))) (q (q (q (w 0x25f454b875d071a 0xe3610a825e826b 0xae01585ad0269 0x28c209ac1090ed1) (w 0x14407d443d8116 0xcfc0c584e8889b 0xdc61b880388abb 0xda22b4c0af088d)) (q (w 0x26c07e46438952 0x19a61aa8b768ca7 0x146428b877b0f0e 0x1a1e18d84148d07) (w 0x1454341c6830f11 0x1afe28b87868d43 0x1e2c1cb873f863a 0x7dc0f587548eaf))) (q (q (w 0x49436f475d83de 0x1d861d0878a8ebf 0x1d8e15582a70ee9 0x1dec3b2c5190f15) (w 0x1dae2308b568ecf 0x1db63c485150f15 0x1dc63c385170f15 0x1d543b9c51b0f15)) (q (w 0x1e44230894c9113 0x1dea458c5ab146e 0x13ec3c448e78ec2 0x1d8a48fc4ff0a02) (w 0x1e2a3b1c2df1692 0x115c3bf41f983f2 0x2d224b7c45b08c2 0x11b454349b78c56))))) (q (q (q (q (w 0xaf4236894c946f 0x1dcc3b288fe94e3 0x16ac2d6893e94e7 0x29de0cf878894eb) (w 0x23fe28c851b11fd 0x1e2a53cc2810f1d 0xaf4236894d03ee 0x4a409787030eee)) (q (w 0x2a160cf82a89507 0x2a1e3c785ab0f21 0x2a3623089071691 0x2a3e38180c10efd) (w 0x1d54548c01103d5 0x6a0fcc1ef03f2 0x5f41b085fb0ba6 0x1254248832d07c6))) (q (q (w 0x10142c0857f014e 0x24dc44285e11206 0xb84315862f0c62 0x1e0c3bc878f0502) (w 0x6e3be8423024a 0x13622e9c5190ef5 0x1e241cc85fb89ea 0x145c28a877b0f0e)) (q (w 0x1d540f6878b0a32 0x4c0088a730ee6 0x2a5e10681ea952b 0x1d5254cc3990ef5) (w 0xd2454c4aa58a36 0xec41ac4a99868a 0x2b461cb8ac78732 0x119c3c085ad0f21)))) (q (q (q (w 0x1d743c54ad588c6 0x1672573ca730ebb 0x64c0f44ae9856e 0x1e2c0fb87550532) (w 0xac40f780a90b9e 0x1ddc09487030eea 0x29cc54a80fb025e 0x11b45434af58d82)) (q (w 0x2a1e24a8493085e 0xe6c3b087570ef5 0x1e0436f8757950e 0x4a438180ff11c2) (w 0x1b045398a9501f6 0x1d860628af50cee 0xc6c20a83ed1195 0x271c3aa4af59406))) (q (q (w 0x7bc568878b03ee 0x2b4400a875c95a3 0x29cc07d812f0eee 0x4bc57387768ebb) (w 0x1e2454c844895a3 0x7a4335819f121e 0x7dc1d08755150e 0x1d743bd80150f16)) (q (w 0x1ddc07f80a90196 0x2b540f786df025e 0x1dfc56881290e06 0x3ec47087810ec2) (w 0x1d763608a73152a 0xe842238911150d 0x104c3c5877b077e 0x1064211877d15ea)))))) (q (q (q (q (q (w 0x1e0436f80a90f0a 0x1c0c56a80ff11c2 0x29cc54a80fb0252 0xa0417047618d82) (w 0x140453b891e950f 0xaf4541859d0eaa 0x1e3c2d5878b0f22 0x1ab42248345150e)) (q (w 0x19ac3368633121e 0x32c3b084910cee 0x1b7c054843f15aa 0x1ddc3ae81290e06) (w 0x1b044708781025e 0x29cc54a80fb01fe 0x18c448187568ec3 0x3143ba82b105be))) (q (q (w 0x1c0c36f87610efe 0x4bc3bb875d0252 0x3fc36088e10f02 0x1d5e5398a9501f6) (w 0x124c3aec3ab0f15 0x1dec29187868ec3 0x29cc3c28af51642 0x8c2818a3a94ef)) (q (w 0x293c2ce844701ae 0x17ac48786ad057a 0x1d8433b866b0cda 0x1dd2011c7830e82) (w 0x8c5468703017e 0x107c3c8878b0406 0x1d7453b877d14ea 0x3cc3ab80a90832)))) (q (q (q (w 0x7fc118821c8047 0x2d642cd829703f6 0xa0444041fb8566 0x1e442d5878f0f16) (w 0x29441e483c703f6 0x1e0c05f87750dbe 0x173c31987570152 0x124433686ad0cee)) (q (w 0x1743be813b0046 0x7ee16b848b0eae 0x29443c383bf15b5 0x7ec57a877b0a46) (w 0x2a453987850046 0x21ec50c402381e6 0x10bc140820303f7 0x16ac36f878f0f16))) (q (q (w 0x1d5c01184610f22 0x8c4f4877e8047 0xb5c245875700ba 0x1c0c57987748047) (w 0x3ec0fc8a5d018a 0x51210eca730eae 0x9e413e80810066 0x176c03080a70146)) (q (w 0xd1c2e085b90032 0xe643bd83a30696 0x11241e483c1068a 0x243c10e877f14a2) (w 0x19dc33585d90bca 0x1e0c3a087790922 0x1d5c0fc80850152 0x26c3be84230026))))) (q (q (q (q (w 0x29cc01180fb0dbe 0x1e2c14081fa8033 0x11843c885ab0f1e 0x1df4211875703f2) (w 0x8c07d86df0136 0x286200cc01914e6 0xb7c318878b1206 0x31438187750562)) (q (w 0x108c00c877f14ba 0x7e404d877d0dbe 0x1d5c539802301f6 0x11b42308a8e8033) (w 0x2cdc28086828047 0x31406087750e06 0xeac2d7879114e6 0x1d5c00c87770f16))) (q (q (w 0x2c0457c878c80c3 0xef41ba877d127e 0xe5443189ed130e 0x146428b877b0f0e) (w 0x1de43c285150f12 0x122c02e8a730e82 0xefc22483450b66 0x2a4030877f088e)) (q (w 0xeac249866b121e 0x1e4401187570f16 0x6600c87770b5e 0x8e3c58a730d41) (w 0x154c48f82a10a99 0x166c2ce8345077e 0x243c3568449088e 0x2434315862d0f1a)))) (q (q (q (w 0x2b5410180a905be 0x1e3c06780cb057a 0x1e2c2d687910b62 0x1e042da87770eae) (w 0x8e011877f0032 0x146c14c89c30ea9 0x2d24159862b0c3a 0x2fc07d87750022)) (q (w 0x29cc0118703025a 0x80c2d687910152 0x16d43bb87570f16 0x2d2200cc0190f02) (w 0x16d43c0402394fa 0x484091877700c3 0x1d5c00c80a38dbe 0x440f58aa48033))) (q (q (w 0x3e407e82eb0f16 0x1afa0fcca730032 0x6e4109818b09ae 0x7e455281ed03d6) (w 0x6407e80130022 0x1763c5805d14e6 0x4c1cd839711cd 0x7ee539801901fa)) (q (w 0x7e43bb82bd05bd 0x4a4381801115a2 0x19dc319805d0d82 0x1b7c21181fb092a) (w 0x26c3be80f901fe 0x7ee539801901fa 0x7ec3c885ab0035 0x21402e86c115a2)))))))) (q (q (q (q (q (q (q (w 0x440fc877701f2 0x6407e86df0136 0xe5c2e9401b94e6 0x6c3c084a10f16) (w 0x6407c80fd0026 0xd543bf401994e6 0x2c405a85c48037 0x9ec15c82dc80bb)) (q (w 0xb7411a859a83f3 0x7cc2df41fb8572 0x26d45a4421d83e2 0x6c4b742358566) (w 0xf7c31b401b88c2 0x112422180b70166 0x1e0c3a087790cc6 0xe9c1d480190e42))) (q (q (w 0x9ee0cf8aa484f3 0x18c45a487630eea 0xa9a13cc75f04f2 0xaac3ba827d84f6) (w 0x16dc3af894d1162 0xd1e16b85950916 0x1dd4319827b0ec5 0x9e42498a8d0cee)) (q (w 0x1e2c13cc75f068e 0xd543bf83450036 0x5d40d989a28037 0xa9c15582dd0b3a) (w 0x7ec3c187410ef2 0x19dc319866d0d5a 0x1d542dc821c84f7 0x6c0fd827b033e)))) (q (q (q (w 0x18cc3c187410ef2 0x2a433686ad0cee 0x2e43ba80b3016e 0x19ac4878345149e) (w 0x6439083550efe 0xb1413e878a8037 0x1c0c3ba801b0eee 0x293c05480ad0172)) (q (w 0x1dfc1a280190e42 0x6e335890f06aa 0x1d540fb89ab05c1 0x1e2c33b8633033e) (w 0x7a213dc5af0eee 0x80c3aa86c100a6 0xaac16f81ef03ee 0x19dc319827b054e))) (q (q (w 0x9ee2d787770f16 0x1e4413d80a90891 0x243c4f987750036 0xd141aa877f0cd6) (w 0x271a00dc0190e42 0x80c3aa86c100a6 0x2a413c81ef03ee 0x1e2c3bb8791149e)) (q (w 0x6c3c785b30b56 0x19ac48789f30eea 0x1dfc1a280190e42 0x13d40f6401b86aa) (w 0x170213cc16b09b2 0xc1213dc0b3016e 0x51213ec4850906 0x21e20f8c1f103e6))))) (q (q (q (q (w 0x8fc15441f386a2 0x1643aa4347854e 0xe441aa87890a42 0x1e14230877f1196) (w 0x1dec19d833705fa 0x6d415f434b8eca 0xb7c46a805f0466 0x16842ec862705c2)) (q (w 0x118c33b86410c66 0xeac101845d08be 0x1d7c360877f1432 0x1ddc01d805306aa) (w 0x16bc46583910e42 0x14543aa87890032 0xd2c3c8878b0a36 0x10643c187790f0a))) (q (q (w 0xcec19b832105fa 0x123a02fc7650ef6 0x1b041d581110036 0x23fc3aa872100a6) (w 0xe443bd41b58a36 0xe5c3bd878b036a 0x1d943bd833b0832 0x17e3b6833700be)) (q (w 0x14c3c681350d81 0x1e1c3aa87211122 0x1e2c28b851b11fe 0x1dec1c883550efe) (w 0x1df4465876d0076 0x17c3c084350dbe 0xcdc19d87650ef6 0x10643c282fd067e)))) (q (q (q (w 0x4d62318a5080bf 0xa620dac10d0dbd 0xfb42a442338152 0x285c18242bf87ee) (w 0x6a1a5c4a9057e 0x1b7a1efca1908c2 0x1e14500877d0ed2 0xb3c15345018832)) (q (w 0x29bc3ba80a909ea 0x16ac46780ef0e06 0x6c3c885a115aa 0x1e0450c83df0cee) (w 0x1e1c1a5878d0a02 0x17c20c87850a2e 0x1dfc1c880190e42 0xe5c01d876d143a))) (q (q (w 0x2222051c0a30f16 0xe5c05186c100a6 0x7aa051c2ff0ece 0x285c3b3434b8096) (w 0x1e143b680a3060a 0x23436f40a380be 0x14060cf82a687bf 0xafa24dc49b0145)) (q (w 0xec46545038952 0x25442d08775119e 0x44450c87550cee 0xec43c586c10a36) (w 0x1e1418288c906ea 0x1dec051805f0832 0x174e00c87210eca 0xe6444480530779)))))) (q (q (q (q (q (w 0x123c0da801a8bb3 0x2b4a00dc41908c2 0x16a40f486770556 0x13c427a875f114e) (w 0x16ac2d78a6f0eee 0x1e1c3aa801b0f22 0xe3c3c585170a36 0x174c17f83f70bb2)) (q (w 0x17c20c849b0f02 0x1e14051885f0736 0x6439087650ef6 0x1e2c02c8aa48037) (w 0x1dec3c28b4f1196 0x6c3bf405f8eca 0x15542bd401b80be 0x6e00d876c80bf))) (q (q (w 0x123a051c0190e41 0x540f641b588c2 0x126e230869c87ef 0x6e00d873f0f15) (w 0x27c2276c4ed0b31 0x26c40f644f187ea 0x2344ae45d383d6 0x189e0af84d28bb3)) (q (w 0x1d9a341c2b30d25 0x4b407c401b8036 0x1afe02d83968d43 0x110a39fc9371331) (w 0x256c20147579222 0x894151475d8896 0x13e41b783568ebf 0x1a54582476189fa)))) (q (q (q (w 0x1d8e004806e8d2b 0x1d960fb84dd110d 0x1da658184a91575 0x15ae112856b0a95) (w 0xe23c2c15f03cd 0x71607180e5038a 0x2dd242fc0ad01dd 0xfd422a48798636)) (q (w 0x5444d74881860a 0x222626884d909b6 0x104c19b89fd1101 0x26d416f4413882e) (w 0x22c611f82d49103 0x24a417048c9837e 0x239e5c3841491ab 0x116422b83ef16b9))) (q (q (w 0x8a219ac33511ff 0x24362a885490486 0x284c48fc98d072d 0x23d647a83969253) (w 0x257618d8a031426 0x15424b7c31912f5 0x90c2a8498d87a6 0x1542121c3d30a92)) (q (w 0x90e1e982430452 0x25722a4c16904c9 0x23524aec05b0136 0xfb420a48d584e2) (w 0x12024ccc31b1406 0x15c4c449ab80ae 0x13f457884f69363 0x270e19f84d6936b))))) (q (q (q (q (w 0xe524f4c31909b1 0xc1219ac399066a 0x85c29e49f1862a 0x29ce27f84fa9477) (w 0x85c1264a75868a 0x12ec5b7882494ef 0x23d45264a7d8972 0x232a47ac31913da)) (q (w 0x135a205c3ed0816 0xce420a4a838632 0x184c1264a87867e 0x2aac22b424d8c56) (w 0x2a560e38512951f 0x2a66006800f09b1 0x29ca552c01309b1 0x4c1cc4a738326))) (q (q (w 0x2b461cd8b729577 0xf5a569c09904c9 0xa8413343d787de 0xcc4d14ad583da) (w 0xdbc27e40338062 0x25c2024adb89f2 0x2bc615e870e95cf 0x1edc39281110d89)) (q (w 0x27be1a989ee95e7 0x1e9c39b80ab0e2d 0x2bee236849095f3 0xa9a582c0971461) (w 0x2a5656d84f9152a 0x53a583c82f029d 0x53a585c209040a 0x15407d47a18f42)))) (q (q (q (w 0x2ca6481868e962b 0x2cbe0f4800d03cd 0x91a59ec7bb029d 0x15fa123c54b1526) (w 0x12a426c489f913e 0x2d4625484d29683 0x79a5abc2450545 0x2d2a5acc1870306)) (q (w 0xfbc1ea4b5d859a 0x7b40cd85d296cb 0x2dae28584f896d3 0x273c1534b6d8336) (w 0x8f45ab49cf8332 0xe8c1d587e896af 0x1184231871c8747 0x2dd6250813a96e7))) (q (q (w 0x99a522c3ab1489 0x48c5224b7b847a 0x2e062da879c948b 0x2e2604d805501f9) (w 0x7b25c5c16704cd 0x239c5774b8d82ce 0x3c07e48e7801e 0x11b44094b8f8136)) (q (w 0x1faa5b9cb730e1a 0x195c06849d593aa 0x1d860cf87608caf 0x172c5c8c01101f5) (w 0x2b3e2a98ace9727 0x2e5625c84bb14f5 0x7aa4c1cb731305 0x7925cbca9902d6))))))) (q (q (q (q (q (q (w 0x82c0ae8b998096 0xee41dd83049737 0x2a460058a90973b 0x124a5cfc42f0db5) (w 0x49436d4ba18742 0xd261a484489747 0x13a25d2c0c308a9 0x16440c78ba7867e)) (q (w 0x2eae230872c9753 0x2eb637e81190db5 0x2ebe19f83371121 0x134a5d8c51b0e3d) (w 0x146c39b4bb389ce 0x98238fc71f176b 0xc744a34bb7848e 0x126621384989773))) (q (q (w 0x2ec25ddc58d04c9 0x2ee426c873702d6 0xd541ca4bb18952 0xedc02983949773) (w 0x2efe19e84e8977b 0x15404c8167002d 0x1a7e210869e9783 0x1a7c37c8423103d)) (q (w 0x1ffc45e87f29787 0x108c3ed47ff9786 0x108c37948bd8dce 0x108c40e4bc59032) (w 0x8b412f4bc78dee 0x2f2e5d887389793 0x14fa5e6c08f0db5 0x13861e380d109c2)))) (q (q (q (w 0x2f3e0c5818503d5 0x19325adc10116b5 0x49c39746098c12 0x1df2326c8d90d7a) (w 0x47c48b43df87be 0x10d427842b18562 0x13c63268af2886b 0x298a326c09f1715)) (q (w 0x108c5a6477d92ee 0x192e178864a91b3 0x2b5a48bc11f14e1 0x16c49449778872) (w 0x42ea80469253 0x2a4c2ba854a8003 0x15d60058aee808f 0x2ef22eac1671671))) (q (q (w 0x116c22a4a6386aa 0xcd61aa833494e3 0x69627981bd0349 0x6f61448285029d) (w 0x99256bc4bd1545 0xd143ae4aef8016 0x1c1a579c395060e 0x2c6c2744b4d8232)) (q (w 0x14c1cb4b8b89a6 0x2f4e0d084f897a3 0x1f7a5eac16715a5 0x16ea1d2c6cb074a) (w 0x48c36d4bd780b2 0x2f6e15b897e97b3 0x2f7627c8adb0a25 0x2f7e40180d10fe5))))) (q (q (q (q (w 0x67c5974be1903a 0x91e113824697c7 0x1b6a5f2c3c70a71 0x12145004be7884e) (w 0x6f625c81bc97d3 0x53a5f5c4b9029d 0x15544244bed8442 0x1645bb4bef909a)) (q (w 0x2fc61758b2e96ef 0x35403e807f0065 0x30c22b403381ae 0xa9c1658bec80fb) (w 0x12c0f6407f8552 0x89c54f8b3081ab 0x5845f68260953f 0x109c0684bf38022))) (q (q (w 0x2fde18f84d697eb 0x2bba26ac30709a9 0xc4c1c94aef801a 0x2f740e184f88627) (w 0x2fee0b4825e97f3 0x2fb2538c3bf14e1 0x2ff6130826502c6 0x166a344c68912fd)) (q (w 0x1e124bfc447159e 0x2ec439a4acf8412 0x23c4d74bff8e72 0x93a4d7c277084e) (w 0x2d645f54c01842e 0xa345f54c0396ae 0x1bbc0a74c05850e 0xa245f580468ddf)))) (q (q (q (w 0x1f8c0a74c078516 0x149429088368fc7 0x2e4055870c9813 0x5440c981e69817) (w 0x25c04586e8981b 0x1c3c08a86ec8dd3 0x46435c4c0f8d96 0xe40744c11823a)) (q (w 0x2bc05c86fc9827 0x305e0568704982b 0x1b84391808d0f31 0xf7e37483de9833) (w 0x1ba6084810d0d95 0x53a247c42f091d 0xf4c2094c1b902a 0xce419f88548827))) (q (q (w 0xcfe04b82508673 0x2daa60ec0ab16b5 0x161c52c4b6b833a 0x67444d4c1f848e) (w 0xb941428c071843 0x309600580f69847 0x7dc16f4c2781f2 0x30ae08586ec9853)) (q (w 0x30b6138810b05b9 0x144a617c4f503d1 0x1143ef437b86f6 0x30ce61587b69863) (w 0x25ca575ca2915d5 0x28ea61ac1f5007e 0x215c3e04a3b878e 0x14843f3485793ba)))))) (q (q (q (q (w 0x62410749dd8a4e 0x1cca0c4c07100de 0x79a61bc6f10216 0x153212ac2a304aa) (w 0x5345024c39844e 0x7240e18070940b 0x2e401f80ee80e3 0xae615c82ba9877)) (q (w 0x2cba15dcb57051d 0x190261ec19f17f2 0x2cc2234c46b08d2 0x10ac5364c3f8022) (w 0x310629a8bc894db 0x193a0b8c17102b1 0x2a442a4464f82d6 0x2e2c0c5818f1887))) (q (q (w 0x2e2a622c8f702d2 0x1caa623c4d3179e 0x9b42e34c4987be 0x14543fc4c4b84ea) (w 0x313e0c9829a989b 0x562628c04f01f1 0x314e2df86018c02 0x124a1a5c16b0695)) (q (w 0x1640f54c5588c2 0x14ea62cc16b18af 0x9e41cc4b299652 0x1f6c02c831d18b7) (w 0x22dc45d8c4d0a32 0x22ee55e862c916f 0x174a55ec39b1515 0x9a41c64c4d80b2)))) (q (q (q (w 0x59c0f5438d82d2 0x317262fc05918bb 0x22dc3fd4c5d95de 0x2fc0958c26916f) (w 0x2ece0af8bb298c3 0x13ea283c5f90a0d 0x2a44a945f986a2 0x154454983d498c7)) (q (w 0x1ab44ac897e98cb 0x319e01d81ea92ff 0x3152517c3af145d 0x5444714c558756) (w 0x2e4230890898d3 0xf8e1f1856498d7 0x274a2b2c67d0285 0x16e2636c62b0c3a))) (q (w 0x243c52740918122 0x31c62fe814298df 0x50c29d83e30a7d 0x16fc2e385fd0d2e) (w 0x118405c897e87c7 0x13ea2e3c0b91256 0x495c1b90386 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891082),(2,1139545412208287850),(12,12215115830),(13,14564114486),(17,309517654212968340240143351840),(21,1425454),(23,11806425149669892284448),(25,3166841946425577600608726120165309177573613585),(35,9298276039463032750258),(46,15089733922307694649371),(47,13872514559911175979096),(48,106115086680118),(56,8744693534779314937998),(60,12618090910408166268998),(62,990912328102273181),(63,68915671624569631903293594),(72,117570471175457090184601610),(81,12214255646),(104,12618090910408166268950),(106,96218677297297),(154,29319808829438021958082586),(161,194620672491619),(162,14905419600110310195234),(172,1324114368627277863),(184,1324114368828653607),(189,981870488190722141),(191,125732122414916735919767560),(196,515041091202301341315915432076),(203,10994736874783114616842),(210,130305752514731),(211,109412145684622),(218,12987070831177367224400),(222,1022423230701822124),(226,66498447071048940483936400),(248,122105197422654854925770786),(249,1058459725644292241),(252,11806479223652350337056),(253,114859759342597481028821024),(254,123616834470152191827386402),(269,1121523315976560841),(270,117269494144196338226946082),(271,11289920815357093109778),(281,1414215499172503594),(282,37781330205425513064038426),(289,8966135553749580988598),(291,76171477315281164759933111),(294,1445686270402904102),(298,56826413437437686773571754),(302,828762947891413043),(316,8671010157771131052174),(317,14942272563556993196059),(318,1026944424931295389),(344,29319845686888028321480733),(348,123617277192009961460531234),(349,9150449854505146466472),(351,133605831155925),(379,1282437145588709876344517400990511179273355296),(380,14794739153262386675778),(390,1468229558850879559),(393,936862535504175246),(410,8670996655768945770638),(412,1094502817254269129),(415,11437373169657520111647),(419,102816485294234),(420,12765628834750780792858),(421,127005405601937),(422,12175328513094859710474),(430,76171255918323485374070991),(436,9150625517433353994438),(440,111611974123661),(445,138554371309709),(454,1040432130981044275),(465,113256207884305),(466,8265069165717538734161),(491,133055739773139),(495,117659958239255),(497,4125806661722910743014263376384913609589063714),(507,109413152407694),(508,133605831188693),(517,8412692696942356586638),(520,8929206035155875692742),(521,8966144560948835467414),(526,122408203798455938494070850),(538,8412728729038447386839),(541,123159866687693),(542,16926990841650492131713038),(544,8966104026902922125513),(550,932333094467453073),(553,130306826453197),(564,123315045737123898500644930),(571,1139536064883155144),(572,1026942225773822109),(573,9335079442422691348680),(576,100616052662414),(583,12987052816778924785689),(587,299616551934913576221182001177),(588,4464634531228745654297),(589,37783396492999085485940824),(595,32039412254177977467813898),(597,15705358563),(598,16242229475),(599,16242262243),(611,13651113095330674655303),(618,1040455769877454919),(624,34760233285634986286137366),(625,13282160193960348811304),(628,136355079848104),(630,14020088509751536091179),(632,1008911880251637793),(640,1058449279075868826),(641,1094503917571219669),(643,2271899778577775211286597128749090),(646,8670987640872774353070),(647,138554371817676),(648,138554371817644),(649,138554371571884),(672,16644882552),(674,136355885244595),(676,1040432681274695830),(683,13872496542212319518776),(686,136355079987377),(688,517249969341432039186687935647780430217282),(689,13724936101522781667380),(690,224307486441571),(691,1139547611231699122),(692,12765561280206010277917),(693,1121529913046163637),(695,1139544311555645621),(696,36574286084320138514333728),(697,1135041812513849524),(698,14430126223),(705,1067478470241165512),(711,8412701696994047139994),(719,1884267),(720,3547423),(732,1751936541212688394),(733,114363102060686),(734,1769950939722170378),(735,14315123789751604543522),(736,1823994135250616330),(737,843800),(738,1842008533760098314),(739,8458542304514273450104985848602655),(740,3449143),(741,1058448728514674830),(742,1932097572630560800),(743,3547451),(744,37782916774058281973399612),(745,1053944579131490446),(746,1089973376687399062),(747,1058459724436398255),(748,26599578080260235488075790),(752,3449113),(753,3514649),(754,3547417),(755,3416349),(756,3514653),(757,3547421),(758,3121439),(761,3514655),(762,136354877866097),(763,2271889873848535090615370251567138),(764,1062978718568915114),(765,8671010157771131019430),(766,3187043),(767,133606032556210),(768,1751956333227474983),(770,118761685827751),(771,2150183021712667094620374800023562),(772,2711851),(773,3186995),(774,3219763),(775,1382641371768307722),(776,36574286156395326617550880),(777,3383607),(779,1896046233139855382),(781,3547447),(782,3383611),(783,3416379),(786,13872496542762679066649),(787,1044962122311000233),(788,26296350451642499535708185),(793,3547457),(794,14647165200672710262850),(795,247613398103517356855681761290),(796,14942313105852063088706),(797,3579064710499651502097),(798,3579060201952221806617),(799,12618009843415447429145),(800,15052993570294320398402),(801,74962366992199753001402566),(803,1121502422369616022),(805,262473514573395310948597170186),(806,118209782366383),(807,127008761307311),(809,118208171557006),(811,284755528881373903497283764246),(812,3514711),(814,2842945),(815,129207314809039),(817,3514715),(820,1058472920723611790),(824,114363102470286),(825,932341891634380959),(826,1040451374918820039),(828,11585118278274758623261),(833,309521584070535900715809177632),(834,2271899778577775247328590166507564),(835,118761685901462),(836,13688047119174080364604),(837,3416435),(838,3449203),(841,309521584070535900715876286496),(842,511805285337479959051515661745160391819330),(844,11806208973589243494429),(846,37783396492999085485949016),(847,123153423212631),(848,1013397337870123150),(851,1053945129088696474),(852,1950094376806252576),(854,3416445),(855,940939013525403965817992208413),(859,8670996659067816632520),(863,936862535235526815),(884,1008885483583037465),(887,98967590600728),(911,11678236702),(927,1544801199621603384),(939,1589821252104241226),(942,27506309415048039130251290),(943,1094478076094881962),(944,8670987648019868377263),(945,7674741838959682371724),(946,299615645461891771489036132384),(947,13825916982),(948,9298253517067185127626),(949,309514329630174497402702397472),(950,15704965174),(952,15436529718),(953,12214255663),(958,9298276039463033012434),(962,1040428282691272873),(976,837768498281513018),(1009,927840490828922958),(1023,136354475982937),(1050,1135006073687965820),(1066,1094495120471548102),(1067,864786795630829615),(1068,15436726385),(1069,126453434687504),(1070,66527970205753),(1071,10551947455322220896270),(1072,2892063),(1073,113813011112078),(1074,1884334),(1075,3383583),(1076,2629919),(1077,1445673074652561430),(1078,1589788262728384526),(1079,1117019166458298457),(1080,11437373169657520209951),(1081,136354475147353),(1082,10551947470165694996502),(1083,5801383230797183359292692140400662),(1084,118211460325521),(1085,1589806406348177440),(1086,1292568830941724704),(1087,10604044318),(1088,19647258443765338347929626),(1089,3088695),(1090,3449209),(1091,36573843362462369216593952),(1092,571996609764109550677930729494),(1093,8264979067335235330075),(1094,1117015867454554321),(1095,15532703509395867631641),(1096,1094503917638443206),(1097,118761685827727),(1098,118761685909711),(1099,103366643761179),(1100,15436873824),(1101,1094478076094898346),(1102,26599578134303431016497166),(1103,36574286124867380446691360),(1104,36573843403007411857326112),(1105,36574286124865180886564896),(1106,1035907085978312785),(1107,12986944725439260139551),(1108,126454441320478),(1109,711647912471961630),(1110,13872496542763753201752),(1111,8486484160886587252763),(1112,9298023808193931870364),(1113,114363102445735),(1114,86441553801713007995387935),(1115,1753174),(1116,1058469622188753101),(1117,1445724207648178236),(1118,963883576465236046),(1119,1058466873409683663),(1120,708131022280062442320593084447),(1121,1026937277300465809),(1122,702623118883528763),(1123,1094495670428688586),(1124,9298023808193931911324),(1125,8412692695292820635790),(1126,15436562490),(1127,10551947470165694996494),(1128,15436611648),(1129,12987016787981636935697),(1130,19647073926779507122053142),(1131,1040440377856114857),(1132,3579060207452397232153),(1133,12987471686730588627024),(1134,127558852591791),(1135,1013423728900579470),(1136,1013397337400287374),(1137,11437526296992653131814),(1138,11806479192865622130736),(1139,1089990971020722319),(1140,10551974489564368805902),(1141,102266998014131),(1142,2629947),(1143,1445688469694595114),(1144,869296443579613326),(1145,7490080713748104462364),(1146,8523422700980246069390),(1147,1044962122311065775),(1148,19647258394216945615552526),(1149,37782916796576829731733536),(1150,932341340871843994),(1151,8412701700842472407194),(1152,118211393175694),(1153,3514721),(1154,2892097),(1155,1445708812874547232),(1156,29319845686869884500394006),(1157,3121473),(1158,1094498968359354550),(1159,3383643),(1160,2892123),(1161,2842939),(1162,2580767),(1163,4612122915974116933661),(1164,2028448957264014187371642338213922),(1165,8412728729038447321295),(1166,1040449725382910154),(1167,8634058125027915120782),(1168,8264857495984155508782),(1169,1026944424327389391),(1170,1544788004408262688),(1171,2629943),(1172,8634058125027579388063),(1173,129206173704365),(1174,2810167),(1175,1292563883072208918),(1176,3449175),(1177,2810143),(1178,26599578080260235488083990),(1179,3383639),(1180,3088727),(1181,2547999),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,2892119),(1185,9150593972441799458873),(1186,14315123807345938333762),(1187,13825720350),(1188,113262583488576),(1189,13825998912),(1190,29319845722916825407553568),(1191,1058448728581857446),(1192,1062978718233223343),(1193,932341340804694166),(1194,18136064257745605194104854),(1195,1094504467595583658),(1196,3416411),(1197,2842967),(1198,1026938926433427615),(1199,15704768542),(1200,1044962120432017583),(1201,1040432130981970062),(1202,126457662914590),(1203,128656686170142),(1204,1134992872366907451),(1205,8486340029205837258813),(1206,8929061886975671803965),(1207,69823731201489187250503822),(1208,113262583087151),(1209,19647110820264355939139598),(1210,66196252509633430609363084),(1211,9187568539678377894089),(1212,1917031),(1213,8265118739953760731278),(1214,1917102),(1215,1032515441575152628765896966170),(1216,128657893621807),(1217,1135030266030686301),(1218,138554371612844),(1219,123159598211216),(1220,127007553347726),(1221,3039547),(1222,1094498968963571890),(1223,3383667),(1224,3039553),(1225,7933032288087505485960),(1226,37783211921949166198521888),(1227,3039543),(1228,118211795869846),(1229,113812742193233),(1230,102816753819802),(1231,19647258443769736931311642),(1232,1094477526070509718),(1233,247607957051759260403119570954),(1234,87421510336535),(1235,9298275992726473170974),(1236,1117015859333111863),(1237,113811735707807),(1238,13651153631026661179442),(1239,4464580488031405129753),(1240,127007553347743),(1241,136343804387383),(1242,1058470170803519662),(1243,15200680102428179562528),(1244,93697617778381612376317990),(1245,3121467),(1246,113810192195734),(1247,1058466322848465038),(1248,1589837195895308344),(1249,1040450824424702118),(1250,96216797241383),(1251,1058448728581857422),(1252,927808048926761015),(1253,7084261359569871495198),(1254,13651108582383788974135),(1255,842269349196808334),(1256,96218677321870),(1257,11585073225236054728730),(1258,9298248997517256466510),(1259,1058466323049865370),(1260,1693481561116835896),(1261,95667175825457),(1262,15705161775),(1263,14020088508102268911676),(1264,113813011087519),(1265,1013423728900710542),(1266,9150449786876590481433),(1267,113810661957786),(1268,1040455773166624934),(1269,1094495120404332698),(1270,1040449725315760270),(1271,1058469622188712090),(1272,8523422700980582056135),(1273,12765561280205473407007),(1274,7084252354570109820987),(1275,14430126247),(1276,1026942225639629000),(1277,936862535503962271),(1278,120410617782426),(1279,864790646137094288),(1280,1026944424662982860),(1281,118211594543254),(1282,136352328261805),(1283,1026942225236975816),(1284,1026944424931451080),(1285,13872496542762007986201),(1286,113643639274792352479641625),(1287,136902083346496),(1288,1693488158186733624),(1289,932356186829086879),(1290,1094477526070542490),(1291,1058460275534569670),(1292,12987016787981636993041),(1293,1094498968963555482),(1294,1058466322915647686),(1295,1013430326775750810),(1296,1292586425544015904),(1297,10551929440923711389721),(1298,1094498968359362743),(1299,133056142303399),(1300,2842911),(1301,127007620407462),(1302,1292566082363932698),(1303,123709756661965),(1304,16926990841650492131688462),(1305,11806479192865420607517),(1306,29319698144468883111936022),(1307,37782510927659966457446429),(1308,27808651491856696322809878),(1309,111829918476942290041921591),(1310,1292586425275514912),(1311,29319698112917294823981070),(1312,9298217483320551882939),(1313,10551803340134145040406),(1314,36574175471427282584936465),(1315,1896081970556502072),(1316,68916704768358342830153928),(1317,936845490254913676),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1321,86441553801710807428620317),(1322,1139539913509396685),(1323,1139539913509298381),(1324,1099011914909311159),(1325,932347937874485393),(1326,986376289995956366),(1327,986375740105826446),(1328,1058466873409683661),(1329,8670983144970063831185),(1330,102815746965565),(1331,1292563883072307222),(1332,29319698112917294823981078),(1333,26599578080272879938953242),(1334,12987052816778052313120),(1335,9150625517433354133702),(1336,120406858768467),(1337,129206173147179),(1338,129204025663563),(1339,11437499272096421175334),(1340,9150404751430072582169),(1341,15571149026),(1342,125908511481958),(1343,1585381974309830688),(1344,1589839395724034140),(1345,1044962121573064870),(1346,1058448728716075162),(1347,128107534688406),(1348,14497276114),(1349,13960339658),(1350,309514329630138468605683433504),(1351,9298217483321558515866),(1352,11812593815),(1353,133605831123122),(1354,9298217483319410770074),(1355,869290946491195534),(1356,15503999119),(1357,29319845686869884500393998),(1358,13356171447),(1359,133603213639863),(1360,12349530290),(1361,8707921672962785788108),(1362,127008760971415),(1363,846849518089030855946956030024),(1364,10551929453568162258970),(1365,1135036313882042570),(1366,103916332564659),(1367,2515308503280075497729613917339700),(1368,824256049930616982),(1369,29319845722928921511723030),(1370,109413689344166),(1371,1697892797673570336),(1372,1044962122311065769),(1373,113813010702478),(1374,13893189713),(1375,1418702609883824188),(1376,1040450275608510671),(1377,10551893412126692425745),(1378,93696068076206599713513494),(1379,70730204169238078947467406),(1380,2271899778577775247328590166507581),(1381,136355079848121),(1382,32040297801471359153487882),(1383,1040437628540108969),(1384,113808983597131),(1385,101167352037535),(1386,56524034363536096271450254),(1387,8671001163217602461900),(1388,103371275130779929384542230),(1389,129207784546474),(1390,10551929453568162258958),(1391,9298217483321558556876),(1392,87971601760401),(1393,10551929440373620023313),(1394,118761685434451),(1395,12617969311018801094687),(1396,14020088505352482938909),(1397,10588994098295986184221),(1398,66498742345067554189582476),(1399,12349530255),(1400,8264843975289668640829),(1401,4219253764885110406635521900691482),(1402,1026938926433222798),(1403,12986944727638820380743),(1404,837756402579406875),(1405,12987070831177165439005),(1406,136354476007629),(1407,9187573052624927908041),(1408,623996742166823858302160109778),(1409,1094504467595583690),(1410,26296202859679909463449614),(1411,1089970077414260850),(1412,1044962121573015718),(1413,1026926829993599151),(1414,127008023134391),(1415,133605361385687),(1416,1715924790516842528),(1417,37783211944482009621430304),(1418,96218006151318),(1419,1819510327638032423),(1420,12987052816778589241376),(1421,127008761258150),(1422,113647550331341190040584248),(1423,73450951463264434129682638),(1424,127008090284182),(1425,1089973926376063130),(1426,113808983597127),(1427,1540347076943732806),(1428,1589834447854518322),(1429,1860102650487038022),(1430,1058452027854921882),(1431,11812593834),(1432,1094477526137757862),(1433,127008090284191),(1434,118761685827743),(1435,37782916796570231252451357),(1436,1089973376687325334),(1437,1089998115900416159),(1438,864790096045736000),(1439,1121521666105204940),(1440,1094503917571063974),(1441,127008090284215),(1442,8929215044004330766538),(1443,11806479192865622130720),(1444,11806479192865622065184),(1445,8929070911221921120426),(1446,7084252339176946802713),(1447,1058466323519676623),(1448,1094503917638443174),(1449,1090000867968205002),(1450,75264229494205337832972438),(1451,102816753819818),(1452,101716571013289),(1453,10551785325185745502233),(1454,76473487157030168680571050),(1455,1094478076094898330),(1456,1121529911972421813),(1457,1040445877025063113),(1458,121510666354899),(1459,932332544577454225),(1460,837765749569536142),(1461,1139539913509134509),(1462,1139539913509036205),(1463,1044962122311327951),(1464,931027628072796158036596424736),(1465,1135026963334570077),(1466,941357886042505360),(1467,127007486197935),(1468,127007553347729),(1469,833266548525547670),(1470,127008761307319),(1471,127006881923177),(1472,106115355115578),(1473,127558852665510),(1474,127558852665527),(1475,133055538471123),(1476,118209245339802),(1477,1117019716348870822),(1478,100617059385486),(1479,118210855952538),(1480,91819959640206),(1481,8670811983991813693582),(1482,1892581),(1483,127008761053359),(1484,792729753094504593),(1485,96218677321873),(1486,1026944424327389329),(1487,711635268088307742),(1488,12987016787981905813536),(1489,711622071800832030),(1490,990912328639144093),(1491,136355079987368),(1492,15638143161),(1493,8043492053604476100638),(1494,711654509541335070),(1495,1094503917571219657),(1496,1094503917570736158),(1497,1121523315976298665),(1498,10603585566),(1499,76171477315281164491440278),(1500,1058466322915647630),(1501,1121524412602171542),(1502,1013423729169260689),(1503,136355079921832),(1504,891813343278653576),(1505,136354474958935),(1506,1053965465221275735),(1507,1089994262777110615),(1508,8929061902373466046630),(1509,1058472916629209118),(1510,711616573571579927),(1511,128104850071694),(1512,936862535235526801),(1513,8707921672960638042284),(1514,101167352111263),(1515,114363102257303),(1516,711622069653323793),(1517,114852565094406981989916701),(1518,1135036313881641130),(1519,846818694760842776950768074774),(1520,846824135148410040490903928854),(1521,129205167063215),(1522,13651113095330339184727),(1523,711635267551420446),(1524,8412728729038313152669),(1525,124806650757288),(1526,8412557571359201657000),(1527,1135040155125457008),(1528,106114617524385),(1529,8412557571909225906343),(1530,103367622207080622914215958),(1531,127558852731046),(1532,1135036313881682090),(1533,1040432681274720431),(1534,69823878640316744065187990),(1535,1040418382992457758),(1536,11437499272096421175318),(1537,8375664084311025746090),(1538,1121521114201645228),(1539,623995229164649726271867469996),(1540,15705358383),(1541,981870484633411611),(1542,96768767647783),(1543,1008892088102420513),(1544,79171347030045),(1545,544755279439118145865691332752),(1546,711654509138894875),(1547,6862891406993494630427),(1548,963872585442344983),(1549,1008905284121591904),(1550,10551803352778528759833),(1551,9298253512116429856951),(1552,8966176069101918019757),(1553,623995230714212259459847610546),(1554,87971601793167),(1555,10738720922),(1556,11806425149670160719904),(1557,1008859097451470879),(1558,11806208974138932191257),(1559,8670992143371145175182),(1560,8265069139324829949967),(1561,1008911876089978911),(1562,19647110815760756311769105),(1563,1035914782559445025),(1564,1099011913835569335),(1565,86441553675605619815735313),(1566,1135036313881764015),(1567,1094477526137757847),(1568,6863017558368784269427),(1569,1040432681274704047),(1570,1117019716348993711),(1571,9150625516330419536014),(1572,963870386419318807),(1573,123617129618052973334986786),(1574,1053956124741853350),(1575,1414224295198343194),(1576,788217906391629969),(1577,252569993078376515249381892130),(1578,106390084321065885076029457),(1579,113811266068646),(1580,127007485984943),(1581,8671010159970154307726),(1582,101167352119471),(1583,113811735838895),(1584,106115422740637),(1585,932341340804661275),(1586,1094498968896454834),(1587,96768768655375),(1588,11437733493362508881970),(1589,309514329630138465305336471574),(1590,11843327642267988451354),(1591,15237573608169932406810),(1592,213862125977699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae2639c08510e9 0xf9c2b14ab9831e 0x97a1f3c57d0b02 0x30ea2b1c23f048a) (w 0x20da61dc4611442 0x1faa4bcc59f12f2 0x87a63ac8430a3e 0x1184408460f8c1e)) (q (w 0xf1c29e4c7790a6 0x18e41b1859c8a7b 0x10220f8c26b03e2 0xaa63cc2ef05e6) (w 0x5440e88c7b83d6 0x183a0e8c1ef0076 0xb8203dc14100f6 0x22a20a0c26f03fe))) (q (q (w 0x7fe4af87371762 0x183e04b8a671551 0x23e2533c4610b35 0xaf43844c7d807e) (w 0x259c5d8896498ff 0x3560cf80d492cb 0x7b24b3c1510b95 0x7d463e4bb180b2)) (q (w 0x31f628a880c83eb 0x320628f85150fd1 0x1cdc0ff869d0e71 0x1b1c1d086d09907) (w 0x14943f243a38746 0x139c26b4c858a4e 0x321e230865689cf 0x664644c20703d1)))) (q (q (q (w 0x26cc53c86de9917 0x26cc4f286e294f3 0xffc1ef8bcc93cb 0x323602280f0979b) (w 0x56c0f54c8f811a 0x14242fc4c918416 0x294c2318a208a13 0xb341648c1a8bf3)) (q (w 0xc36322830c94a7 0x1e2322c51b0f81 0xc1c5bf4c93860e 0x149c28d87e896ff) (w 0x1b5413986c0992b 0x2eae5d5873c992f 0x326638b82bd1099 0x18ac14c81cf05bd))) (q (q (w 0x73e2f788670c3e 0x2f2264dcbff0e65 0x76411a4bc982c6 0x2e40e788cf03aa) (w 0x12cc2bd41cf8566 0x25c3bf457b896e 0xd8c56447f18fe2 0x185a1b1c5970b36)) (q (w 0x32622cbc5f103a6 0x25f230bc2dd005e 0x2132564c8650952 0x2e43ba4c9d88c2) (w 0x328601b80e2993f 0x117c31a86510759 0x101c24883e10646 0x19ac2bd8c79080a))))) (q (q (q (q (w 0x17c443388851262 0x2e4210887514d2 0xf860b684aa875b 0x194613984210b01) (w 0x17a152c2250549 0x17e3f587ed0842 0x328e3bd82730fd9 0x329610b83c70a7d)) (q (w 0x1d3441487d51231 0x211c230880a9233 0x2ec05e85c0994f 0x32a608387068177) (w 0x8420dcc1b9029d 0x17e2108c149029a 0x44461d45f9820e 0x1bd409287c09877))) (q (q (w 0x44c08686e29957 0x2e8e0898ba2995b 0x2eb408681070db1 0x2eb6415814e820f) (w 0x323c51ec3a11479 0x1b9c21787ec991f 0x201e403814e995f 0x1aea658c42f0f55)) (q (w 0x304660886d90246 0x1c5a658ccb10dc1 0xc4a659c84d08da 0x108c400431386b2) (w 0x4445ec48018df6 0x1af408686b897b3 0x4643844cb597b2 0x46438b4cb78dce)))) (q (q (q (w 0x4643884cb98dea 0x20a65dc14f0dde 0xfee07080e707f6 0x28862308a2110e9) (w 0x26d265ec51b0e2d 0x197c4be4cbf86aa 0x330664a81cb0736 0x16840468ad91445)) (q (w 0x125433589370cee 0x2b6622d8cc1176a 0x2b6656c810d1769 0xc1c660c9bf12f9) (w 0x19ac49b81cb080e 0x234078803b0922 0x2b6424886770b42 0x1cea661cbb5192a))) (q (q (w 0x330c08685b31906 0x323c4264ad995b2 0x2132641c10d0fde 0x2b6656c8c8f8a36) (w 0x149c3cb8a210fb9 0x108c0868ad91906 0x30ec1d64a21811a 0x2134425880d0f4e)) (q (w 0x2b64510837f0a36 0x16cc0468423021a 0x24cc43a43ad8b5e 0x2c4d04a2181a2) (w 0x89c6118aa095b3 0x308e1d681cb12fa 0x2a8625c8bed1541 0x29a409b839b16f1)))))) (q (q (q (q (q (w 0x24ac05480c305da 0x122c55082c3165a 0x2af4534413786aa 0xa145f58b2d0152) (w 0xd541ae84ad026e 0x4340e58c9512fa 0xeb4046842307fe 0x321c42441379846)) (q (w 0x146c1d6c84d101a 0x43461181371543 0x4de2d7808d0846 0x58c2548aa504c9) (w 0xa240e5897d10ca 0x2bbc4df4abd826e 0x25f41ae84ad063a 0x3254550828907fe))) (q (q (w 0x108c08681cb157a 0x4de2d78137011a 0x2a863d680b91025 0x4dc55ec09f116d) (w 0x308e5378414965b 0x293418c8a7d0a8e 0x22341cb4c3b8982 0xc6c57789990c0a)) (q (w 0x22dc59682650b66 0x2cb664a81370916 0x2bd2641c1cb12f9 0x99c5db84b9001a) (w 0x2edc61d8864976f 0x4dc45b809f0516 0x2cb60e58c95165a 0x301a436c03b10d9)))) (q (q (q (w 0x29f46114bb7850a 0x2efc1cb4c078632 0x30ee0088b8a9847 0x2f22603c4c1180d) (w 0x12ec2684bc98292 0x223450e83d8990f 0x293420a84af07da 0x2af445b8319180e)) (q (w 0x4dc24585b3192a 0x4de0e58865165a 0x1052446c1cb10c9 0x146c4254abd8632) (w 0x330e18c88ca965b 0x4de5da85af026d 0x331661084ab048d 0x1bca663c51b0de9))) (q (q (w 0x4dc6634cc98a42 0x290c43a870c826f 0x58c0c584d29997 0xd4c5558b4482c7) (w 0x108c3fd44d385fe 0xeac38b4ccd8dea 0x277c4064ccf8d76 0xe6c1cb83a293bf)) (q (w 0x1fe65e287f899a3 0x2f1637084230f31 0x334e36c84230e15 0x1c2569c16d15a5) (w 0x1c6288850f06ea 0x32e2287c09915c1 0xf4c2ba45118a36 0x7260e4837a8aeb))))) (q (q (q (q (w 0x2f321bdc1cb10ad 0x209458548578496 0x1a1625a8684979b 0x7d2283c4b50a0d) (w 0x43c61a41f5821e 0x1a562bd8694986b 0x2972019c1150065 0x47c51b4cd58256)) (q (w 0x17e02f87ee946f 0xba409b8ad31119 0x1fec5f78a0a95a7 0x325266bc6f51096) (w 0x4dc5698099137a 0x1b2423186ba826f 0x4d6057813495a7 0xa5266cc51b1035))) (q (q (w 0x4dc66c4cdb835e 0x23452141378b6a 0x1cdc080871699bb 0x31e663c87ca99bf) (w 0x338638980af1011 0x2e2a4a7c15b129d 0x10843ce4ce382d2 0x148c3f44ce58f32)) (q (w 0x1bc242cc8591072 0x1e5a673c7f7084e 0x101c3cd830b06ba 0x22b434d893701a2) (w 0x1e8c60c84270aaa 0x1e643d687a90f4e 0xc2e25687ab0dc2 0x1e66161819f17b9)))) (q (q (q (w 0x22b6423851d107d 0x3066421851d1075 0x33a640b85230fbd 0x2eb2675c5230fdd) (w 0x11842484ced8a2e 0x1e9428e87a299df 0x202428e880a99e3 0x337e66f86f499e7)) (q (w 0x2a2267ac1010e1d 0x22e61e988b91402 0x27a460381851875 0x2ac14b4b6f96de) (w 0x8246214c07856e 0x14643ef4c3b8512 0x2b9620c8ae499ef 0x1f925edc46717b5))) (q (q (w 0x33ac41f4cf98a3e 0x33ee454873699d7 0x26fa67ec1930529 0x168440480f10076) (w 0x236433b80b9060e 0x229404688d314d2 0x1bc439988170d9a 0x1fde42c85170fee)) (q (w 0x23661df845b117d 0x212c3fd84211035 0x340667287aa99ff 0x340e60a8c0b0e59) (w 0x286209bc1370055 0xba462e4d058222 0x2fe417642e985d6 0xba44bc8799033e))))))) (q (q (q (q (q (q (w 0xba62d78137095a 0x25e23ccc199029d 0xba41738d0797c6 0x33145db42e9826e) (w 0x16bc1138a9f05ca 0x88458542e985d2 0x2ede0b4825f1886 0xb940de819904a9)) (q (w 0x311425c8bb705ce 0x1ae212ac13705d2 0xeb2172c10d17b2 0xb9442c87f706ba) (w 0x26467d830b0ffe 0x8342da808512f2 0x12b412a85af026e 0x2f744bc42e5916e))) (q (q (w 0x4dc102826503ba 0xb9617284ad0b5e 0x2fe40ee809f04c9 0x16bc17284ad12f2) (w 0x33b45e642e5826e 0xba610482050446 0xb94174816704bd 0xb9609b8c5d026e)) (q (w 0x2112174c5170de1 0x145c38b430b8a2a 0xb9444c435d8e26 0x14645f742e58b6a) (w 0x146442543ad8c22 0x221402f83ad0c23 0x136c5df83950cde 0x258413c8cd1092a)))) (q (q (q (w 0x4c65a87ff116e 0x16bc59d8aef013e 0x83461d82550b6a 0x12e45858223095e) (w 0x311412f8c430a92 0x17e172813702d2 0x1f7c577801318b5 0x12bc02f881b0a32)) (q (w 0x310c25c8b0b0446 0x5a42a4825f188a 0x17e09b85b505ca 0x216212ac4c3148d) (w 0xb9c0b381eb00b2 0x2282172c05f026e 0x151c26d8b0d0ffe 0x99c65a83a312c2))) (q (q (w 0x12c02a8059001e 0x7ac13485b51522 0x79c0de819b095e 0xb9467182e702d2) (w 0xeb602f8289026e 0xeb43fbc30b1095 0x338c0f381bd0336 0xb9c09b82e502d2)) (q (w 0x20620dec05f0512 0x79c0cd83ad8a2a 0x206c60d82e502d2 0xa141738289037a) (w 0x17e2da813700be 0x1c9209bc2810ec9 0x1b120deccad1746 0x49437042898246))))) (q (q (q (q (w 0x2c4453342e58f26 0x116c55942e788c2 0x1d9622c8457077e 0x1c92144c2890dc5) (w 0xf3c2a648a19952 0x18cc4428b7092c3 0x221a523c6770cde 0x291c24a85330a5e)) (q (w 0x47c08986fc910f 0x44c39448a19142 0x11fc22a4a478f62 0x1ef408987329567) (w 0x2dc628e87be9623 0x1ef25dbcc090055 0x32140154b7196e2 0x2f665fc81e8979b))) (q (q (w 0x2c4a5eec5230dcd 0x33e441b4b138aaa 0x1f1c23687069877 0x2c4e15b8b1298bb) (w 0x30ec28e85230fcd 0x49c09286b89877 0x33161fc84869953 0x20f2422c51d1089)) (q (w 0x3ea676c7ed0a46 0xc742564cf9825a 0x34261aa89bf136a 0x3132685c22711ad) (w 0x42c3734d0d82ce 0x7b40c387989a1f 0xf64501479983d6 0x2ea41314a039332)))) (q (q (q (w 0x2ea64f4854709ae 0x2d122b6c56d12c1 0x29ba1b7c2ff06de 0xf344914961990e) (w 0x2ae655c8bc894df 0x28025e4c0a913a5 0x262c29f4c87869e 0x215c624498b93a6)) (q (w 0x220e4418c0090af 0xfe43be8a071555 0x312608d86b8940f 0x1b9a688c09b15c1) (w 0x48435d4d13884e 0x312436c4d15822e 0x1b4409086f49893 0x21564f888549a2f))) (q (q (w 0x29da4f8c31b1669 0x20ac1824d1982a2 0x347602b80fc9a37 0xdd427b4d1f8136) (w 0x2b3617a8acc9a43 0x1dda624cd151891 0xd2440949e593ca 0x33f21a4c8470fde)) (q (w 0x14644204cfd842a 0x277c4054d159902 0x1ab44ac8349088e 0x224e00788928693) (w 0x277e08781050d75 0x28a4691c0b9088d 0x1ba43974d2590ea 0x1f7a374ccb50dda)))))) (q (q (q (q (q (w 0x44c3da4a47948e 0x43437a4cb58e5a 0x1cb408686ea9a4f 0x1b8c08087249a53) (w 0x42c36c4d2b8e0e 0x1efc09286f29a5b 0x222613b88889a5f 0x12a41bc83f90911)) (q (w 0xa043734489963e 0x30b4045886a9a63 0x2b5e25c8ad6985b 0x32a437681210d95) (w 0x34ce29187bc9953 0x331265accb51005 0x331658f84a906f2 0x1ae2699cd330f61))) (q (q (w 0x34543f346b98216 0x32ac40d4d359902 0xefc1a285d09957 0x13fc1fc877d1556) (w 0x116c42c8b1f0952 0x17463d882b307f3 0xfe428c82b30f81 0x2e821fccd350ba2)) (q (w 0x331442c45d18cda 0x2aac2da83f89557 0x14643ee43f99a6a 0xfe61fc8aab901a) (w 0x122466284bd04f9 0xfe469a8b1f15fe 0x187c2e343f990b2 0x213428c87ee8b8f)))) (q (q (q (w 0x21321fcc3f915ff 0x4146964d378a32 0x1f741d0880c9a5b 0x34be69788189a73) (w 0x1edc38781050e5d 0x30ac39748a19142 0x34ee0de8c2b8f6e 0x2c7a497c92f01d9)) (q (w 0xfe469a88590b4a 0x32a414487b687f3 0x34f63028b1a8513 0xa5a69fc4a9062a) (w 0x23143e04d41982a 0x33de67b881a918b 0x34b436d81170df9 0x31fc3f74d2b9a56))) (q (q (w 0x34d4244885898ff 0x350e293802a8913 0x2372172c2e50f39 0xb2c5f54d45863e) (w 0x139e0af84e69a8f 0x352618f816b09b1 0x1e9a6a5c0bf1711 0xfe46a6c7970a32)) (q (w 0x353e0f78b2e87f3 0xa8c54485470ec1 0x151c5444d51833e 0x354406f8a950552) (w 0x12242428ad71402 0x254206fcd35033e 0x2a224a8c37906da 0x254424383ef07ea))))) (q (q (q (q (w 0x37e1fc8d3501be 0x2e545038be91a7d 0x22c37a43f98952 0x34d41fc8858890f) (w 0x37c5e643f98912 0x34d41fc80df998a 0x37c69a43f98b62 0x43437040df87f2)) (q (w 0x1bf408d86bc87f3 0x12266a782e08237 0x37c2d28b1f1a69 0xb3461040df90b2) (w 0x46e4ef811a8b4b 0x19e24a8c9d50fd9 0x2a6a4ddcbdb1376 0x124a1c4c3890702))) (q (q (w 0x168433580ef070a 0xe242248665121e 0x9a410a899e8713 0x267e0b4854904ce) (w 0x275612d800b03d9 0x1bda4efc00b1719 0x16840764a07811a 0x2b5e0f4802a9537)) (q (w 0x215e1ef88570e41 0x102258fc12d0e0d 0x18a43894b8d9266 0x18a637887a30e66) (w 0x111a3d1c9130ad1 0x305a5e6c5ef12b2 0x24725edc0ed10ea 0x2c4734c17869e)))) (q (q (q (w 0x1c6452f880e91cf 0xaa52fc46d08c2 0xb7413481ef1886 0x1ff2662c2df1852) (w 0x27c3434d3f978e 0x353e21786f68d0f 0x2ac0774d51909e 0x3556061807e9aa7)) (q (w 0x32326abc1250ded 0x1d431b4a3d947a 0x1d407643e987d2 0x214203ac087014a) (w 0x48c3698a5f0b5e 0x31bc33540878dee 0xe6c1cc848f068a 0x1fac28b883b16f2))) (q (q (w 0x16cc427448f8a32 0x21242d78851091e 0x2974054880f0dee 0x124009808701f2) (w 0x1b4c6ab87c301fe 0x2122043c6f70246 0x18de3f5848f8a32 0x21c38c81190ded)) (q (w 0x1ce408686f6810f 0x2b843694087810e 0x1bdc08681230e72 0x3a2043c0ff010e) (w 0x16d440e4a5f80c6 0x71c0744ae1810e 0x26c20e4c5130392 0x145c3f5883b076e)))))))) (q (q (q (q (q (q (q (w 0x48436988490a32 0x1f0c37b810b0e72 0x21e043881d15c2 0x1f0a570c19f13a1) (w 0x16b440e4c6f8b5e 0x30a615e8c28991b 0x355e19d83371439 0x1f12488c9110891)) (q (w 0x1b8c2138423141e 0x47428786c4941f 0x24dc202411d81fe 0x356e48f83989ab3) (w 0x282a6aec16704c9 0x24e65fa85551272 0x11843db8467163d 0x357e10b860e963f))) (q (q (w 0x112a6b0c3c70895 0x42c37d4a299452 0xdb61b683569ac7 0x2d2a6b2c2710de9) (w 0x85c3d34d6796ae 0x35ae0f6802a9ad3 0x1dda6b6c9330809 0xa626b7c6e3011e)) (q (w 0x27920d7c1b7035e 0x23dc01549e594f2 0x35c62e5802a91ef 0x35ce05c8a29119d) (w 0x2f6e6658bdb0f35 0xe62665c51d1031 0x26459c4d75834e 0x13dc1b58aa29aef)))) (q (q (q (w 0x22c08588d49af3 0x30b60858c2c9af7 0x1ec26bec19f0911 0x2342024ca39946) (w 0x18240cb4d7f884e 0xb41af8197869a 0xa5c691844b0356 0x1a3c2e786630536)) (q (w 0xb605c853f0d22 0x6ae69a84a910b1 0x32221a6c46712fd 0x42c51146098336) (w 0x32260568b5a92ff 0x32826c0cd7d0055 0x21f40774485890a 0x5240a6820e90fb))) (q (q (w 0x6641028b2e9943 0x36161d584929b07 0x2ec2231c4630891 0x5e42fb4d8782d6) (w 0xfbc22783d482f3 0x17de4e08afa889f 0x2b9c60085791475 0x24c4332861b012e)) (q (w 0x27061e386610d1a 0x1ed26c4c0991341 0x362e1a283550892 0x278c6c6c0151341) (w 0x26407e80fb0196 0x12846ba4d8f86aa 0x3f26bacd8f072a 0x29cc14c4d8f8132))))) (q (q (q (q (w 0x1e4a539c2b715d2 0x173c3568a731b1a 0x3fc24986770cda 0xe641cd809901f6) (w 0xe5a539c0a9072a 0x362400a811d14fe 0x29cc6c5890f0cd6 0x31746c780a90e0e)) (q (w 0x32c3e38d750f6e 0x31746c78a7306aa 0x1f1c3838d750f6e 0x29ce5d8802a823b) (w 0x85414d81930a4a 0x5418e82670f7a 0x173c4878d8b0732 0x108c24886770cd6))) (q (q (w 0x4b458f87b70dc6 0x2bd407d87b301fe 0x3043c987b50132 0x363c3dd80a9017e) (w 0x190208ec7c7023a 0x125253fc41b083e 0x25040684b1f8846 0x118a62ec423092a)) (q (w 0x8dc4d14463815e 0x1d405281770362 0x2eb203ac0a705c2 0x9140f38b59037e) (w 0x6c62d9805e82ef 0x17e0b3864700bd 0x18ac43388971585 0x79c0bb81ef05c2)))) (q (q (q (w 0x43c02c87e904d2 0x12c36880550e6e 0x357411081670f32 0x17e02f87c11056) (w 0x16402f819f1a69 0x3574110882b0f32 0x17e0b3826702ce 0x17a03ac07505b9)) (q (w 0x61c54841778132 0x25e211bcbad00be 0x172c203858116fe 0x18bc01d8937110a) (w 0x7bc17089730c56 0x2143fd84271522 0x1bd439b810b1096 0x96413480990c9a))) (q (q (w 0xa143e0805f04ae 0xa345d64237846e 0xb7211bc237050e 0x2a4085825990d6) (w 0xa8c15487370556 0x95c134808502ee 0x1f0411b819900be 0x28120bbc6f50516)) (q (w 0x66415181770586 0x5de02f8257046e 0x17c4ea816704be 0xa1608586f4846f) (w 0x25e2145c00b00bd 0x7ac12f8bed02c6 0x30fc25781991056 0xa2c0cf805f02ee)))))) (q (q (q (q (q (w 0x5a44bc405f846e 0x17e11b819f00be 0x5de3d582730f25 0x1bf438689f30e09) (w 0x203405c87a6846f 0xb0e65687b68517 0x187c35684ed0529 0x191e5758c8889db)) (q (w 0x3074435c915180d 0x24b46004897842e 0x109c0478407125b 0x30044938b469347) (w 0x1ea40478c5c93e7 0x28163cd879d0dc2 0x101a19dc33b0779 0x23d43fe4ac38716))) (q (q (w 0x210a575c0850076 0x145c4244b7f8a2a 0xd544314bad9076 0x9c40458972980f) (w 0x4de2138136983b 0x297a61fc0ff01f5 0x124c4014a5f80d6 0x12fc25e85a89913)) (q (w 0x205c08686f0897b 0x42c16144bf8e66 0x1fcc27088028587 0x242c5334d75903a) (w 0x330464a490b85be 0x72c009825715de 0x12bc26c89789983 0x89c660802b0b96)))) (q (q (q (w 0x4c12b8aef04b6 0x172c6ad8d349983 0x20341cd8c5c9b13 0x32544c488490dea) (w 0x33640de88650a36 0x21445b8d890056 0x27c12b8aef04b6 0x2641138cc10026)) (q (w 0x25ea12bc5b10362 0x206a12dc397093a 0x146c015449d999a 0x1f0464c82de9983) (w 0x362e5d5872e9b13 0x206a578caf10f6d 0xaa1d1c3a3074a 0xddc1c943a5992a))) (q (q (w 0x1ccc0fa86cc86ef 0x67c27c41f58f7a 0x337448a8d408727 0x1fcc387872f1006) (w 0x53a3f9c79d0dda 0x101a6a0c183133a 0x363e2118d8d811e 0x1ada5f8c19f17e1)) (q (w 0xe5a35bc9230ce2 0x290a6c8c39906d6 0x4bc226486b90d6 0x22ce00a88b2889b) (w 0x299e691853714cd 0x187c4ac86ad052e 0x118446780b90bde 0x95e12b82649b27))))) (q (q (q (q (w 0xaa6cac525102d 0x4c4d04d978a42 0x16342744d99802a 0x366e46b84d71456) (w 0x307c22885a316bd 0xd642558a250a96 0x16da6ceca9f044e 0x32416782cb180a)) (q (w 0x319427a889b0552 0xe646cd8d9d137e 0x26400583971b22 0x2a7c1138011013e) (w 0x11146444d9f9b32 0x18ac318890f1206 0x30e407f8617077e 0x260c2c389bd023a))) (q (q (w 0x169416585b70192 0xaa45ab80a917d6 0x2a7c13484f51136 0xd140b3802b02c2) (w 0x89c133800d137e 0x1460f44459b32 0xe6c27584450a96 0x22cc6c883991b3a)) (q (w 0x367c133800d02da 0x11166cc8a9f044e 0x26f40b08d470191 0x21922c3c22704ce) (w 0xaa45ab858713be 0x26fc25484f51136 0x161e54f8d99044e 0x161c6ce816d1b35)))) (q (q (q (w 0xe5c6c883990942 0x16b460f8d99044e 0x2b62222ca9f088a 0x4dc3f64587801a) (w 0x1f8c46b828d0fca 0x28545af899d0376 0x18ac433897f0152 0x34d42e5802b005e)) (q (w 0x1b9c3ed87290216 0x89c4d0809f0132 0x161c54f82691b32 0xbe0d887b10fd2) (w 0x1114017816d10b1 0x1ca2017c1b10b0e 0x7b466041379a1e 0x16965f585fe888b))) (q (q (w 0x89c50a81bb1a82 0x30ca0c1c2450306 0x60c5af41bb995a 0x60e113826104ce) (w 0x2d72122c29f165d 0x5ac58d4261829a 0x17fe2108490853f 0xa3412bc25704bd)) (q (w 0x16940a747db82c2 0x1f8e6ac862a8b4b 0x1c1c39281030d89 0x45c37d41038236) (w 0x1f961bf8d148237 0x1212080c10119b9 0xde41b744858266 0x22ce0858c1c86df))))))) (q (q (q (q (q (q (w 0x181a269ca5509a5 0x12cc0bc4607827e 0x12ce13b89a282f3 0x29324cec2a113a9) (w 0xb640f849a39752 0x268e18c89a283e3 0x1bea4eac19f1529 0xc1c2044a9584ee)) (q (w 0x19ce339802a95b3 0xb2616682c917d5 0x31640c580591845 0x1c82166c31d11ba) (w 0x74419f49cb9396 0x2d760f78c6696af 0x21e258ec4191639 0x9dc44f4b5f9186))) (q (q (w 0xc6466186049753 0xe5260ec9e91532 0x15a22c1c8630b06 0x2c7c3714569878e) (w 0x200423086ea90c7 0xffc24a84930846 0x41c67a86ec963f 0x308e04586e6983f)) (q (w 0x30ce375808b0efd 0x30e637082810f55 0x189e313818b0f09 0x1c8c39e8a8d0e49) (w 0x2e43cb47858e5a 0x188a394c7290fba 0x16cc0de45cd8b9a 0x6f42d98c2a837b)))) (q (q (q (w 0x30ae0cd8b2e837b 0x1cea558c1811561 0x5dc3ba4c679396 0x1f04139884a82ef) (w 0x9cc5a34c898f16 0x1cdc10186bc995b 0x2cc23c2c7850e4a 0x253e0ad894f030e)) (q (w 0x1fba598cc310e5d 0xaf43d64c3188c2 0x174a15ec9690e0a 0x334072496982d6) (w 0x30c661887dc81cb 0x116266ec1290a1d 0x8a1ebc45707ae 0x14843df40238566))) (q (q (w 0x343e28a87c099eb 0x244c14d4d158f7e 0x35061e382170896 0x7b427a84d911a1) (w 0x16c07d8a130022 0x351e02d80fb0026 0x172a6acc2151279 0x70c1094d9b802a)) (q (w 0x367602d89d109f6 0x36740cd8ab10425 0x6c402d80fb00d6 0x367e2d7884c9b3b) (w 0x368602d801503d5 0x26f403582eb16e9 0x2dd642c80131b42 0x4b46d1c98707a9))))) (q (q (q (q (w 0x1ac5ba8da58182 0x4c4de831b1b42 0x145c41f4b7590b2 0x8d46d4c84d1b4f) (w 0x3641f888d10b52 0x32c1ea81a50256 0x64c5ba8bb9072a 0x5407f844f03da)) (q (w 0x233400989bd0636 0x2a402d89791b36 0x69642c8da103de 0x4a412d84151b49) (w 0x2ab4632425b81f6 0x8fc63243f19826 0xfc41058a5f029e 0x2da418183f309ea))) (q (q (w 0x113c1ed83d503da 0x4404c8a9101e6 0x3644065825b0136 0x6944df86bf1426) (w 0x219442c805b12f2 0x1f041d087b081e7 0x10144998bda834b 0x12541cf846884b7)) (q (w 0x6a430343038922 0xe7e14b82950052 0xfc636d82810e75 0x1cdc06a816b1151) (w 0x85c4dd444f92be 0x12661e384989153 0x24ce3d385150f49 0x1e6c0568c150e09)))) (q (q (q (w 0x2f3407640ad9816 0x2dd664f877e9377 0x1c5a5e6c5170e25 0x1cea605c737020a) (w 0x6c43834be797ce 0x304e13b82810e06 0x1fb209bc1370f61 0xe0c4534c158c22)) (q (w 0x19ac2f88931080e 0x304c36c48a790ce 0x184c56284049827 0x2ebc69e4ac5926e) (w 0x1b8a18ac4a9062a 0x47e36c86ed023e 0x1cba64fc1170e1d 0x361269ec7810c1e))) (q (q (w 0x546ad4da188b6 0x36ae02d81ed1b4b 0x2d3e5a78d570609 0x259e01d89670f25) (w 0x186c474887504a2 0x14bc2c04dad8b42 0x36b433b86a5092a 0x1b8c3e2877713ca)) (q (w 0x10bc3e0851b0056 0x22c24582c30f8a 0x259a6d6c6e30eee 0x186c47482511802) (w 0x1b124b3c08b0b42 0x6944698bb9009a 0x19dc24a839b0f82 0x10bc6d687b512ce)))))) (q (q (q (q (q (w 0xb0c4f287770f8a 0x1f020d2c6e30916 0x10bc35285810a5e 0x259e19783e891a7) (w 0x3b405380a50086 0x234c2d085e511d2 0x1ee424a849106c2 0xb0c21787450f5e)) (q (w 0x942161c08b0916 0x168430d88e903b6 0x69401582c30cee 0x1ddc3e286e30116) (w 0x2afc14c41a593ca 0x1d1628c87c08587 0xaa3dcc6450055 0x11d469548d380b2))) (q (q (w 0xa9616082a4957f 0x348a3afc2c10ebd 0x1ed26d6c3c71382 0x155451d4daf866a) (w 0x13442c589609b63 0x140c5d7830489a3 0x237646e802a8a07 0x2972073c24901cd)) (q (w 0x1efa124c0c1184a 0x2a419a8baf8a2a 0x108c62e8a690f6a 0x1eec04286e31a76) (w 0x30960d887b701d6 0x1efc0b680d51671 0x146c28a88d10056 0xe6c1db87c1184a)))) (q (q (q (w 0x6c43e1804d072e 0x36ce18e88d0984b 0x30960d887b3184a 0x19c3e08bc11981) (w 0x1c944d58db3072e 0x19e0d8804d184a 0x6c407f89ab1a75 0x30964c488d09783)) (q (w 0x6c402687b7076e 0x26ac07f88629b67 0x6c468748638362 0x122c0d88d3a9a1f) (w 0x283e0d88a0e9b6b 0x283c4318db50929 0x283e2458bc090c7 0x32c1aa83d108f5))) (q (q (w 0x26466e811d1a3a 0xbc0d8804d0f76 0x404371411d86fe 0x6c439287930e0e) (w 0x2e451186e28203 0x33760d887930f6a 0xf446dac479117d 0x474392810119ba)) (q (w 0x218c33b85a1141e 0xed44618d0f0f7e 0x6c401787bb0736 0x19c6d98c2506fe) (w 0x19e0d8804d0f66 0xcd41e88db5018d 0x2e4225410185fa 0x218e686802a823b))))) (q (q (q (q (w 0x218e43181b119e9 0x2e439280991a39 0x16a2507c1b10152 0xf1c3e387c3000a) (w 0x1f02002c44b149e 0x14487866b1432 0x36c37187b70846 0x3fc06580d9025a)) (q (w 0x1b1404c89ab12a6 0x2ec4279834509d6 0xd543da8a0f02ce 0x1b8a002c1b10f26) (w 0x6c42d080db95c6 0x53c0b188d09357 0xf1c3e185510446 0x26ac332844b077e))) (q (q (w 0x1ed450780050e4a 0x1eec1a2835509ea 0x1640f587930d8a 0x6c40b38bb10336) (w 0x17cc06d400590c6 0x1b1410a829b0c46 0x59c5d881930f26 0x6c410940db8362)) (q (w 0x61c5fd88d082c7 0x1640f580db02c6 0x6c40b38bb10336 0x36744fd40db90c6) (w 0x1640b381eb0132 0x58c06d872482c7 0x1600288630362 0x1eec0548a0f1b5d)))) (q (q (q (w 0x1e4c02c80050362 0x1912002c8630362 0x1406dc02b0362 0x142eb80da800b) (w 0x36e0d887b300ce 0x6c42578b7d16e1 0x1406d837f005e 0x160d887b300ce)) (q (w 0x12bc033cb7d12f1 0x58e1bf802f0bae 0xbc2578b7d1811 0x15461bf81630056) (w 0x2c5778bbb1595 0xc745c28a2b137e 0x21941aa8a8b02da 0xa3a0b1c1630aa2))) (q (q (w 0x99c132818d0442 0x95a147c1b1002e 0x109c27045518b1a 0x2124406884b010a) (w 0x146c5fe86f5042a 0x2efc0a3818f11ae 0x16360b685510976 0x2bbc27a818f0575)) (q (w 0x15442c689891516 0x12bc2eb802b116e 0xc745c28b7d094a 0xdfc01781b102da) (w 0xcf418942bb82c6 0x2f943fa431385f6 0x12dc2588805105a 0xd642eb8864896f))))))))) (q (q (q (q (q (q (q (q (w 0x2a741cc81631b22 0x2ad22c6c2bb15de 0x175c3cc8d5b0442 0x84a110c05902ce) (w 0x8840f581990296 0x6c402c81671762 0xaec0b1858d10ca 0x1b4401f87368297)) (q (w 0x99c0c78bec807f 0x2072110c4bb04ca 0x221a15dc73914d2 0x317440644bb8502) (w 0x35d442486f50ff6 0x342c12f82150a36 0x2efc5e087ff031e 0xac0b1839b076e))) (q (q (w 0x2145be84a5170a 0xc74026816d051e 0x21944c4814b10ca 0x13a2147c14b009a) (w 0x2e144bc43138626 0x59c06a8c910626 0x58c0a5804d051e 0x5b42a88b8482c7)) (q (w 0x19a147c16310ca 0x3546458257180a 0x1340b1828f02ce 0x1dac40340678296) (w 0x108c2d58adf106a 0x1bbc3d08beb0602 0x22dc002814f1836 0x7bc03385d316d2)))) (q (q (q (w 0x2f0402c816703d6 0xaf44a687f28297 0x145c24e41639306 0x22dc15e81630c52) (w 0xdc41bb8038851f 0xb4c066828f07f6 0x16ac09c8215137e 0x2e145ea825f153a)) (q (w 0x52c0c581871922 0x174c5b480050362 0x7bc5d8819300ce 0x2f0402c816703d6) (w 0x1ac03180e08297 0x7ac0d8821317ae 0x9942b1814900b2 0x59c143825f0482))) (q (q (w 0x2a744df80cd16d2 0x2f5402c81670ba6 0x18e033814b050e 0x108c5e2886b0db5) (w 0x58c3f9880119a6 0x22dc0028063057a 0x2f545e081eb03de 0x97c10a8265010a)) (q (w 0x52c1438a9d137e 0x1640b380670ba6 0x25fc37a40638b56 0x2b22070c7370516) (w 0xdfc0178b41189a 0x52e5be831d02da 0x26fc0b6800b1775 0x52c2578b85063a))))) (q (q (q (q (w 0x268c501416396fa 0x9060b6809f1642 0x58c12080631981 0xf1c0468d6c851f) (w 0x203439b86f501c2 0x14147849d1092 0x22dc0a5816d1aee 0x16c40b1824100ce)) (q (w 0x2d1c434887481c3 0x1cf45508a228297 0x2c2dd41638df6 0x1ccc0e788088483) (w 0x5c0348396851f 0x1a1c04f831b12f6 0x1640b381eb00c6 0x18e07088650b62))) (q (q (w 0x1bf2070c22718c9 0x49408f43019a5a 0xdde28a87148627 0x18c2b1c5190e11) (w 0x1464479458d8e2e 0x124c386845b08ae 0x1c5c2d8870f151a 0x1c745a486311206)) (q (w 0x31c2d987070b56 0x16ee27580eb0522 0x2ee41a28983046d 0x333c384804d072a) (w 0x1c3c2dd839b0742 0x3ac14887170b62 0x1c745a4862b121e 0xddc2d987070b56)))) (q (q (q (w 0xd2c5e642378e2e 0x7dc101802b0d76 0x1c1c38b823703de 0x2a44dc42378b66) (w 0x18ac309861d0532 0x64c36c827105ba 0x13c0f581e902a2 0x7dc101802b0d76)) (q (w 0x1634381871703de 0x1c1c2d5871d0566 0xdde11b86fd0b66 0x1daa2ddc5190e2d) (w 0x1c24479895d19a6 0x16c438787110b76 0x16cc38385ab0e3a 0x1c2c1838d8e8b77))) (q (q (w 0x158c388895d1426 0x2d2431589370db2 0x16c438785bb0e3a 0x16cc38385ab0e2e) (w 0xddc66087170a2a 0x1c0c38b82370dfa 0x16c438783130b1a 0x140211bc5b30e0e)) (q (w 0x361a189ca851162 0x1c2438a8377833e 0x146c28c85150056 0x8de11b87050e2e) (w 0x16c41cb89bf1b45 0x1c5c11b8bcc8ac7 0x1c5428a8716846f 0x7bc0fb8ad68b1b)))))) (q (q (q (q (q (w 0x16ee0a489fe83ef 0x311a2ebc0111549 0x13a2314ca9902d6 0x2b720c8c3410322) (w 0x168430d82e116ae 0x148c38943418c66 0x263c4d646ef8e12 0x10064f9862b0802)) (q (w 0x1540b38ad501f9 0x146416687088dfb 0x32f4380871706ba 0x256c2234237846e) (w 0x14b429988fa8e03 0x1c4602888f48e17 0x1efa38ac905168d 0xc12367c6cf0406))) (q (q (w 0x22c37c476b9b22 0x12e402b8cc28df3 0xc6453e876a8973 0x2ac411e81b88ed7) (w 0x110a3cccbd504ce 0x88c63247a18cc6 0x1e660ee87988f67 0x3ec07e812b0195)) (q (w 0x1d7c25647f38136 0x67c4e38b0b17b2 0x201e167889a8feb 0x3e2431c5190fd5) (w 0x2122435c051025e 0x2f1c24a48b18a36 0x23ce02b87f291af 0x20723b7c8b10edd)))) (q (q (q (w 0x4c4df48b18b62 0xed427a836891f7 0x20ec35f8a130b56 0x7b428c85170fd6) (w 0x13c07d80130022 0xda6424876f105e 0x84c0b7851718a5 0x443c68b6911aa)) (q (w 0x1d3c02a8a910132 0xb5c3b781cb105a 0x21436988490406 0x1ea415782ad162a) (w 0x2e4a0b7c0870ede 0x31ba1dac76f00aa 0x1bdc1b483b502de 0x7b40b58bac82df))) (q (q (w 0x10bc44343698ede 0x20742d5884f0502 0xed6043896d025a 0x67c28080f506d1) (w 0x2124155876f076a 0x3d6637816f0dee 0x9411c829300f5 0x23a431280ed049e)) (q (w 0x5be3eb808b04ee 0x1e340d884bb0f85 0x168430d888502de 0x10bc24a86770cde) (w 0x16ac42780870dee 0x281c203416f9092 0x108434a869b126e 0xc6418287fd07ba))))) (q (q (q (q (w 0x7cc1cb83070622 0xe9c29786d300a6 0x5bc1cd83ab0752 0x1fac2ca882f0fae) (w 0x20ec2d5884f0a32 0x32343b788490a2e 0x212207ac0f50e72 0x172a0b7c8430a2a)) (q (w 0x5bc11cc0110016 0x9dc12842938ede 0x145c166883a86d3 0x203a1dac76f10c6) (w 0x20bc05480af066a 0x8401a819687bb 0x35c14c8449035a 0x862f3861f12b2))) (q (q (w 0x2d4a01ac4271b19 0x3344df8355063a 0x3bc39c419780b2 0x6b63b7803b00b6) (w 0x20ec66285b113c9 0x21243e182dd0a2e 0xacc14c861d0c56 0x65a25dc5b50f86)) (q (w 0x115c32f80c1130a 0x116c230880f06aa 0xed20cbc5950ede 0x65a1dac8490b66) (w 0x11b442187190336 0x1dbc424870b0a2a 0x188c2f981ad03d2 0x8d415981ef0532)))) (q (q (q (w 0x207431b83b50f86 0x6b6148876f0976 0xaea11ac5ab1aa1 0x3d444044bb940e) (w 0x2dfc3e181ad10a2 0x21442d781ef1092 0x3ac25d40f5835a 0x8f611e893c835b)) (q (w 0xeac3f58bd10da5 0xe861cd876f0742 0xd5418d80590731 0x284c51384fc8977) (w 0x2d2432e8a4e8e9f 0x213c53c88868cbb 0x8d44b185ab1092 0x21c32e8851175a))) (q (q (w 0x1f0a11ac76f00b6 0xd544078235076a 0x16c0f6874f068a 0x64c0b781ef0ede) (w 0x3d631b808701ea 0x145c3f58d871075 0x1dbc0cf88490a32 0x31418e8d5a846b)) (q (w 0x31d460c805b12a6 0x8d63b78293046a 0x2e241cd88d70ff9 0xb84318890317ae) (w 0x1c6409587c304e2 0x1fac04c83dd0f1a 0x3f407c86f7091e 0x3d4054816f00aa))))))) (q (q (q (q (q (q (w 0x1dbc0f782350f52 0x2eb207ac48b010e 0x3d411ac76f18b2 0xd0432d40f58c6e) (w 0x115c6d086d28527 0x20bc19a835500a6 0x18da1a0c0870ede 0x6b45754235846a)) (q (w 0x21c4178a3f0576 0x1fac07a87390916 0x212428b883b0a32 0x1ff45038934835b) (w 0x6b41d083070632 0x1fac07a8739010e 0x212428b883b0a32 0x1ad45038a9a835b))) (q (q (w 0x123444a85610ffa 0xe6c29583a70752 0x1ce4043882d0fae 0x16ac428841901ea) (w 0x1fac0d68d4f109e 0x65a15dc8490a32 0xd041aa80c31256 0x11b4335880f0e32)) (q (w 0x3b4484886708c2 0x8d407a8739010e 0x353c42785ab10a2 0x212428c87eb035a) (w 0x2af469f41978576 0x6b420c8197010a 0x146428b87eb1076 0x24aa0cbc48b1092)))) (q (q (q (w 0x1ea405c880f06aa 0x1ce43b781bf0a02 0x65c054823501ea 0x135c2c5855c835b) (w 0x23d455e831903c2 0x145c41d8a070ffa 0x3d439c876f105e 0x7864248085046a)) (q (w 0x2b843e1803b11f1 0xaac11f8b070412 0x1dbc0cf85010552 0x7bc07a8739010e) (w 0x6b40cb80a9046a 0x144c27d408783c2 0x115c0ef847d08fe 0x1c644078355066a))) (q (q (w 0x21c3d480ab0172 0x1ce43b7882f035a 0x65c054823501ea 0x2c9424a40878c6e) (w 0x219c498866b080e 0x21c0b740f58be2 0x62c0c084d6810f 0x6061d78a1682df)) (q (w 0x22c206ac16b01a9 0xb343b74087810e 0x212404385190fd6 0x65e0df8c02810f) (w 0xa8a043c0871759 0x5a40f38bfb032e 0x5a45d88948832f 0x6b60d8819f0f82))))) (q (q (q (q (w 0x193406dc0db1295 0x6c406d41df8362 0x7861e3802c81b7 0x6e459e81c312ad) (w 0x12a41118b970316 0x5a40d887bb16a2 0x27c59c418b83be 0x36c0c581ad02d2)) (q (w 0x345406dc1b10eb2 0x146c468818b8362 0x1b9c28c86f4835b 0x82628a86f483bf) (w 0x129437582170059 0x352425d83bf0dbe 0xac3738a891686 0x146c28c86f30de2))) (q (q (w 0x1b9a11ac5150a2e 0x1464378802b059a 0x1bd42d885170a36 0xaa611c802a847f) (w 0x1b7215dc3d91511 0x316c3784341998e 0x1bd428c85170dce 0x2fc00880130ba6)) (q (w 0xd04628804f01f6 0xea65a080868743 0x117c4a243b5860e 0xdc3b143d988ba) (w 0x47a1eec3b11b22 0x1bb45d182d70742 0xa5208fc0ff1952 0x73610b8a77039a)))) (q (q (q (w 0x1bc21d0c98d010d 0x149c373447d97ba 0x12362e3808688ff 0x10636080410ef5) (w 0x1cec36a8111103d 0x1bd4047878a891f 0x286456984908ac3 0x1bb40478be08b8f)) (q (w 0x19761e388b68c6f 0x282235ac08b047d 0x20f206fc0df0672 0x361c2a04339908a) (w 0x1fdc0cf8c150da7 0x24dc5618adc8dbb 0x25c33b866b0b42 0x1c66542802a8def))) (q (q (w 0x1c8a39cc11f0dc5 0x1d3e392873d11ca 0x20343c586470e2d 0x191e39b884d0dea) (w 0x7060e081bf15d9 0x1b6a35cc6b90d79 0x43e35c8121021e 0xa5a090c18b1a65)) (q (w 0xe7a35cc0b90566 0xe7e0ba821704d6 0x3c41c583851469 0x234211838b914e) (w 0x1d664ab80868d7b 0x1cea3b1c08f0dcd 0xf4c043476f973e 0x8b629a822c87a7)))))) (q (q (q (q (q (w 0x21a111c223010d 0x152c0434225844a 0x15362a680868a97 0x21a2a7c54f010d) (w 0x14d42b944a98952 0x12be29a84ae8ae7 0x21a2a1c543010d 0x14d411545478a8e)) (q (w 0xf3e1e780868457 0xf6a1e8c3d1010d 0x89c04343db8a6a 0x1e364f58086844f) (w 0x21a256c5350959 0x286c04347a9944a 0x1df63be80868f87 0x21a3ebc9a1010d))) (q (q (w 0x14d420847eb9602 0x1ff644880868823 0x21a407ca93010d 0x14d459d481d9606) (w 0x20be29a8b44905b 0x21a321c643010d 0x110404342bf857e 0x20ee29a89768883)) (q (w 0x2ce2121c243010d 0x1da404348438a6a 0x15ae2b580868ed3 0x21a2b3c567010d) (w 0x11c0434247848e 0x21165878086808f 0x21a424c53517dd 0x2964043484f953e)))) (q (q (q (w 0x218e44d808690a3 0x21a448cb61010d 0x3084043489b921a 0x104e2098086914f) (w 0x21a2b7c56f010d 0x259404348b198ca 0x7fe0ff808691af 0x335a47ccac9010d)) (q (w 0x22e404349058a6a 0x134e29a84d29173 0xdba2b6c56d010d 0x14d4473436f8a6a) (w 0x243629a8a0291cf 0x2ae24a6c5351a11 0x231c04349578a6a 0x215642a8086918f))) (q (q (w 0x21a4a8c53512a1 0x14d46b3495b942a 0x25b629a8b4a92cb 0x21a4bbc5351409) (w 0xbc043497f96a2 0xd361a68086805f 0x21a2d2c5a5010d 0x14d459141838306)) (q (w 0x268629a8b86931b 0x21a2c3c587010d 0x14d413049a39b32 0xf5e29a83d684c3) (w 0x21a4a7c94f010d 0xc540434807900e 0xa961528086862b 0x21a3afc75f010d))))) (q (q (q (q (w 0x140c04347b38f66 0x12de29a84b68a07 0x21a2eac5350ba9 0x40404340e181c2) (w 0x15d62ba80868203 0x18da15dc5350575 0x37c04345358a6a 0x21e0d5808681bf)) (q (w 0x23d20d5cc970d89 0x2574674463780b6 0x26c37e4815902a 0x1944c98d348dfb) (w 0x82c09d40658426 0x7ac2e5819900ca 0x352c04d80fb03da 0x2162032c0550b62))) (q (q (w 0x152a4c9c06b0d7e 0x271c59784ab0542 0x16144d0813b1326 0x5ac00a860513ee) (w 0x3146a585b100ca 0x15404d80fb1712 0xa842b785a480cb 0x271c59784ab0332)) (q (w 0xb242d1854a8277 0x9cc6be45858546 0x1ed44088cf30c66 0x20542488a510cee) (w 0x6403280ff0152 0x127c20c816b0dfa 0xefc02a809b01f6 0x18145c480c513ee)))) (q (q (q (w 0x70c2d445a3802a 0x8942a284bd029e 0x4ec0ee8585053a 0x26842d1845b1306) (w 0x57430289f7093e 0x3146a5816b002a 0x15404d80fb1712 0xc6c494406580ca)) (q (w 0x2ccc2ae8d448277 0x4ee09d8d3482bb 0x2e2406280650b96 0x31409d406580aa) (w 0x3ec0328bf11712 0x25a2032c0550136 0x18dc4a5413b80aa 0x1e8c33c41dd8f76))) (q (q (w 0x77604d81dc893f 0x300225ec2710dc1 0x20422a2c62b0c26 0x1e22aec8030842) (w 0x31f440545859282 0x47e092811e8b47 0x28a2d2c5b50eed 0x42c2d24637821a)) (q (w 0x169636f80190e42 0x1b7c2d286370f01 0x1dc42d882cc8b4b 0x1e2c28d87550ece) (w 0x14b629685988c6f 0x1f236fc3450ed1 0x12a461e407d86a6 0x1d5609287388dfb)))))))) (q (q (q (q (q (q (q (w 0x1e7467285f90e45 0x17e645b87050f36 0x1c161398ab70af9 0x1e8e60f81070e5d) (w 0x206a19bc3371385 0x49464f47bb8a32 0x20545a687b6902b 0x304460748158e72)) (q (w 0xf1c38080d09283 0x1e2428e878681a3 0x10dc2d6877c8e03 0x21124b4c2bf07a6) (w 0x53a1efc3df0036 0x254424c4993979e 0x1f7629387dd0fda 0x1e24d5c08f1801))) (q (q (w 0x243c498866b15ee 0x16140da46618cc2 0x19842218381070e 0x265c65241b5878e) (w 0x1a246d8438194ee 0x16160cf84ae870f 0x1c5a0dac4610369 0x7b209ac7a7026a)) (q (w 0x14d2330c05502d6 0x14d632c89030922 0x207a344c3c70c7d 0x67c330499798ee) (w 0x26e613982dc935b 0x193a4e1c5150de5 0xbb22c2cd870b0a 0x34d24b2c1b112ca)))) (q (q (q (w 0x161601589ad0b0a 0x26b615e89f50f8d 0x20aa1c9c3930055 0x2e54412482b8a2e) (w 0x11d45d248259056 0x9cc21088869057 0x27ae04f85d4938f 0x2f9a4fac09f1219)) (q (w 0x1cfc20249ff80c6 0x2e1439d83f109b6 0xefc04289ff00c6 0x33ec39581b10e4a) (w 0x1cfe20686868e57 0x1d5c249472b8e56 0x21d405c8a288eaf 0x280e665881693ff))) (q (q (w 0x2eda502c51b0f4d 0x2c4df8a079a1a 0x96a507c73f00ce 0x22dc09c87ff01c6) (w 0x2b444088cc8273 0x278c2d680e3057a 0x1f8a056c0390272 0x9a45de82e10ffe)) (q (w 0x88c3d9825f09ea 0x64c0568c91029e 0x34344ef8b6903de 0x33445b886503d6) (w 0x21403180670016 0x4439581b1077e 0xfcc17f8b65000a 0x1cfc50783db07aa))))) (q (q (q (q (w 0xd641cc40ad904a 0xf6c17f83a901c7 0xf44182413987aa 0x9046c884af1456) (w 0x209400584d9137e 0x2b4005813904b7 0x237a056c0110e7e 0x2b469d810f0016)) (q (w 0x2b639f81b1000a 0x4e640189ff0f39 0x2b2395c1130f81 0xaf43c940ad8026) (w 0xfbc0e2473f935a 0x145c40441c585fe 0x1f8e4ff87b3901a 0x1d5a43bc8770f89))) (q (q (w 0x9041cc839b068a 0x2823abc00b0026 0xf3c5af40a1815a 0x1d5a4d6c8250142) (w 0xea443249df88c2 0x283e050840f0022 0x8e40ff87e31199 0xea41cc8345141e)) (q (w 0x26b437480110016 0x28420783bf010a 0x1cb45d587568fc7 0x261c44a47578e5e) (w 0x103420787e30822 0x27fc40649ad8142 0x283e04288cd0a2e 0x283e507823910c9)))) (q (q (q (w 0x202441f89df102d 0x2c1cc8345141e 0xefc0508757081e 0x285611c8cc0941f) (w 0x27fc4ef884d0f5a 0x285409c4a19810a 0x21450c81399036 0x2864222880c9433)) (q (w 0x1d5c50789e909ea 0xe641a28011077e 0x1116050840f0016 0x20243abc2790055) (w 0x20341cc85170a36 0x6960d28724941f 0x16bc4f28877110e 0x21428d802b0472))) (q (q (w 0x9dc03a87c090ef 0x1bd442580b70b5e 0x1e2c41487d50e9a 0x243c22588770e6e) (w 0x19ac31985a10bca 0x21de04284950cee 0x145c28d875710dd 0xd1443b88730732)) (q (w 0x21de0058a0f0732 0x16ac43b81390e5d 0xe6c1cc8345088a 0xefc04288790016) (w 0x28420787e3015a 0xfe43914139935a 0x43411a86f487f3 0x146c3ab84be846b)))))) (q (q (q (q (q (w 0x8d611a87370a2e 0x259427a89e910c9 0xfe411c82c514be 0x3fc1f98107046a) (w 0x21e400583991a76 0x4409c83ef135a 0x1f8c206840f0822 0x244c22541078142)) (q (w 0x1e7415580b913a6 0x206c60f8a1501ca 0xd14083872f1006 0x3fc2d2800b0732) (w 0xfcc05683bf0272 0x103c3f1841107de 0x26fa072c0a1081a 0x28420780e50016))) (q (q (w 0x444f4897881cb 0x28407283d3095e 0x4e60058d5a820f 0x4e211ac03b0731) (w 0x2840728107081e 0x2094537839681cb 0xe5c1d780e2820f 0x284207800b020e)) (q (w 0x225c41f40e381ca 0x145c46687330f0e 0x12840e28647046e 0xfcc1db83bf0b5a) (w 0x172c11f8923079e 0x172c0668279104a 0x41e1cb8399137e 0x1cdc3688c350f81)))) (q (q (q (w 0x16c41db89e50a36 0xe5c083802b0b6a 0x21400880e30016 0x394050840f015a) (w 0x2aea056c09b0143 0xf6c25088fd08a2 0x38e050805b015a 0x13d40cf8229008d)) (q (w 0x7b45098d5b0b76 0x16c008801318ae 0x16d42d685b10142 0x248c07183d1076e) (w 0x190c43240e3904a 0xecc2d8897d0026 0xf6a072c82501c6 0x284613809b018a))) (q (q (w 0xf6a083c4a101ca 0x25f402b809b129a 0x28407180e5020e 0x38e05080990482) (w 0x206a072c0990141 0xd54083c8190a2a 0xea444c413981c6 0xf6c1ea82ff06b2)) (q (w 0xffc00880130272 0x26c45b413981c6 0x249209cc0a10272 0x1ffc12084050736) (w 0x38c1df8085116e 0x364412d8358838b 0x4c05080570022 0x277c375427992f2))))) (q (q (q (q (w 0x24dc202863f1002 0x16ac58f80190cd6 0xd541cb839b038a 0x22dc02b801304f2) (w 0xefc0428139015a 0x282056c0e50142 0x2b600980ad13c2 0x13641ed84a906b1)) (q (w 0xe6404d801104b6 0x28402b80131b22 0x205452d80f28273 0x1ffc2d98563184e) (w 0x15c05680ff01c6 0x38e050809b0026 0x3e4054844b0f65 0x38c202865512b2))) (q (q (w 0x15c07f83bf010a 0x28404d80ad116e 0x3e2071c34506b2 0x364409c80e308a2) (w 0x28402b80130732 0x2a22050c0ad01fe 0x1dea056c825167e 0x1e043c8877f036a)) (q (w 0x20ba071c47f0fba 0xc12079c2ff06a6 0x209423b4139904a 0x96e4128922838b) (w 0x292213cc8251401 0x20944654305904a 0xebe41287ea86b3 0x2cfa0a7c825029d)))) (q (q (q (w 0x209423c43db904a 0x1036412864287df 0x2572208c82515e9 0x209447a4445904a) (w 0x11de41288fe88a3 0x2c2a23cc82508f5 0x2094205447b904a 0x11fe4128b9c8817)) (q (w 0x27e22b1c8251235 0x20945f64643904a 0x1fe412807e8c8f 0x104a32ac82517e5) (w 0x20946614413904a 0x1f8e41288b88fbb 0x321a2c7c8250b1d 0x209442a47eb904a))) (q (q (w 0x21564128a08905f 0x9f243bc82517d1 0x20946aa427d904a 0x6e641281b8912f) (w 0x307245cc8251185 0x209435b48c3904a 0x160e41285828d6f 0x140a19ac8250669)) (q (w 0x20943884503904a 0x1e6641287988e23 0x4023fac8250fe9 0x20945a74101904a) (w 0x37e41280de9197 0x264a21ac8250869 0x23c1b44825904a 0x2944b380a686d3))))))) (q (q (q (q (q (q (w 0x149464d48f586c2 0x14b247fc02b1b2e 0x1654392874f0566 0x14b639186b10c5e) (w 0x14b46be844f021d 0x10fc6c585b50e4a 0xac4af85550b2a 0x10fe31787370a36)) (q (w 0x1cb4227c35516ed 0x1ccc4af8947087e 0x1cdc28d802b0a2e 0xa1c32a8256887f) (w 0x108c372452d829a 0x2b040508abc8cab 0xb82372c3db0d63 0x27323a7c27103aa))) (q (q (w 0x47248dc2f305ea 0x1c9a08ec2f305e2 0x47608e844b18c6 0x11dc27e80a9189d) (w 0xbc408e492386aa 0x136c508411d85e6 0x5960b283a8924b 0x11e24aec4a9197d)) (q (w 0xafc4614965980e 0x110215fc4a90d62 0xf4c1aa84791aae 0x1f5428d875a8883) (w 0x16418d835892cf 0x26b602c84109327 0x1f424e6c5ab1879 0x53a4efc7d50a2e)))) (q (q (q (w 0x67c2b78b6b0c4e 0x193a313c4a90dfa 0x27864b386fd8952 0x1f4c4ef85190f92) (w 0x246c4fcc7d50a2a 0xddc3ca491b8d1e 0x14643e987c91236 0x259c4ef87d50a2a)) (q (w 0x280628a87d29237 0x259c4ef87d506ee 0x21404d8c7886ef 0x1f34016811d0e4e) (w 0xbd402c831d137e 0x1f4c1bf81cb05e6 0xddc3ca82170a2a 0x19644ef89670faa))) (q (q (w 0x9e208ec91b0cc6 0x14643e441818302 0x27843ea811d06ef 0x28043ea837713be) (w 0x145c3ea411d8faa 0x195632a840286ef 0x91a48dc0c50305 0x146c3ea49e19806)) (q (w 0x282604f84509403 0x1f52507c05b12cd 0x28563e48a118a32 0x114250cc12918a1) (w 0x26449e4a0f941e 0x1f4408e877912ce 0x19543e5437786ee 0x283a177c2f305de))))) (q (q (q (q (w 0x285408e8779013a 0x248c3ca409d85de 0x1f340628c071772 0x16c4a980a90896) (w 0x1f4c3e4875b0132 0x12b428e85230a4a 0x1964331809d0fa2 0x14fc348868f0b9e)) (q (w 0xbd41788377042a 0x27e408e877905e6 0x2a44eb409d8f9e 0x39604280e501da) (w 0xbc61a9830508a9 0x27c2c082690a91 0x1ac4541841909b6 0x27c5aa430582d2))) (q (q (w 0x1ac454183050fb2 0xbbc50887c913d2 0x1a3c4c786590d36 0xbcc17a82150a7e) (w 0x1d6c0b487cf13f2 0x4743bc89df1402 0xb845ae80f085e7 0xbba17ac6330b42)) (q (w 0x9a417a865b0c9a 0xbcc49e8bfb010a 0x1ebc04e87270226 0x1de40b487cf0362) (w 0x277c500875b023a 0x1ac42188358813b 0x2146ac411d8632 0x1f2416687d085df)))) (q (q (q (w 0x16c43ea85190a2e 0x1eda04ec967013a 0x53a179c8210b5e 0xdde29683598fb6) (w 0x12a440e83751481 0xbf41ea83ae8a3b 0x16c4268840d0c0a 0x13462d683a90952)) (q (w 0x144c0a380151715 0x2b6c3ac852d8952 0x16b42d884a909a2 0x16c433a83ae8c0b) (w 0x2a8a32ac5ad09a2 0x12a432a82ff063a 0xbfc3b444d189a2 0x181426884f30b5a))) (q (q (w 0x218467744d18caa 0x292c0df820e89e7 0x13404380468c0b 0x624061829d11ce) (w 0x18140a4814705a6 0x4cc21b80370396 0x328452540478b5a 0x72c099804715da)) (q (w 0x7d2023c03705fe 0x1f5c03680850a4a 0x61c0c6802b0952 0x53c4f0824702c2) (w 0x6c42c3884f06b2 0x2772036c8630556 0x63c01584ab170a 0x53c03689e1048e)))))) (q (q (q (q (w 0xb1c165884f06b2 0x218c40380d901ba 0x81c5cc406d817e 0xb7c4ce8a6481b3) (w 0x9a4315825f04ca 0x7bc077887d10ce 0x67c2e581e70076 0x3760b481cb0316)) (q (w 0x197a099c2810df5 0x58656f83551a42 0xf342c783530271 0x2d0c586816d066e) (w 0x63623f84a28313 0x53a0fac0c50ca5 0x67c57089cf068e 0x97e1aa878c848f))) (q (q (w 0x2f6a14ec4870f15 0xcde1488d03145a 0x1c921acca2d01d9 0x43c37186c50212) (w 0x43e45587848213 0x33ba21bc0b906b1 0x3612243c4611502 0x2aba093c12710f6)) (q (w 0x181604e845f08ba 0x1032329c9250a95 0xc7c18a87fd0b16 0x32b43d343159642) (w 0x21343e0878b1096 0x22dc04284508cab 0x184c19f82510ceb 0x76c0ea82e10c56)))) (q (q (q (w 0x165c4b947278076 0x1c9c14e859781e2 0x223416b8c890f16 0x1c9e2d5884c853b) (w 0x363a3adc46d1625 0x1da62f889310706 0x1bde24a86f7128d 0x2aa401d80a9048d)) (q (w 0x24ec076477995ba 0x2a1c5844785849e 0x1e5661686f48f1b 0xc54008831f0751) (w 0x34d448f89ec8f5f 0x1f263d7831f0016 0x365a3e5c7af0fc9 0x1f2c3f4845100b2))) (q (w 0x1f263d788410f92 0x1f023e5c31912c1 0x17b42ce47cd841a 0x1cdc6058c9901de) (w 0x5ed909a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138595101796551330933891082),(2,117661637206080),(12,12215115830),(13,14564114486),(16,4649849668905177246855952763819621033412083729),(17,37782916774043986778521632),(21,1425454),(22,19109802617489906538005272892369387551),(23,102816619053134),(25,386577386038278515699307387713842374189073),(26,12618117929805699014681),(31,711647913478316047),(32,7600878292668978028559),(35,306290688400543963384553846705897774129199),(46,15089733922307694649371),(47,102816619552880),(48,106115086680118),(49,16711803063),(50,118210050777247),(51,117661637238967),(54,6899906535768206827634),(56,9298226494914899878030),(58,239478555724302879372056982676053456799775627191435274),(60,12618090910408166268998),(61,34456821090472030252523530),(62,8670960626971792859293),(63,6899906535768945041562),(67,15235399794),(72,117570471175457090184601610),(78,67),(80,14161666199),(81,12214255646),(86,136903627784396),(93,14942272563558670942235),(104,34760011924706101771321366),(106,1058472918575866001),(108,788225053955506321),(109,1058472918306521134),(110,581901640830118012546023940122),(111,8597196169775274377330),(112,8338910223695779127410),(113,41875712459469587268632698490320511023),(114,708172734943746126729409986591),(115,66497598520821549844570252),(121,8670960626972396986483),(122,710640149700285549333606301718),(128,581898015011997952938223976562),(129,864778000343892001),(131,15705309280),(132,105563720646689),(135,5111707020012651614580096152895518),(141,1134975280180633629),(142,1040455223410811022),(143,123151812403233),(144,927847088636035118),(147,34155733486830477442940945),(153,1134975283938992185),(154,460560846853634004508767567904),(155,927847086958428193),(156,14228750536),(157,1053969318881386655),(160,11806208971389213605905),(161,194620672491619),(162,14905419600110310195234),(165,309512515282083774287235506198),(167,12081004712),(172,1324114368627277863),(174,9150625510283239874719),(176,1135036313882026191),(177,708177872841491411418101768224),(178,1058472919314014322),(183,127006882013353),(184,1324114368828653607),(187,9150449853955188408377),(188,277330306866150144393750085666),(189,981870488190722141),(191,125732122414916735919767560),(192,8670983143871089336518),(193,842273745968218226),(196,71032915284528046003167386),(197,127005874454574),(198,8302025743848803926161),(200,16644907145),(203,69823841746828046554751146),(210,614089290961820442119765762112),(211,109412145684622),(213,9150449851753615007760),(214,105565398114368),(215,1414190210337841178),(216,1581239),(218,37783175050993312446734415),(220,98967926169768),(221,123158187483167),(222,136904231338017),(224,66498742309037108775616669),(226,139103053766856),(228,76171071383316655280201876),(230,6369444173129812637842476311650351),(231,37782289463144991374442527),(232,3288653839),(238,8523364141538559123520),(239,1687576),(240,19109802617489906722472713629464903711),(248,284361177655804617240852458975203837999482091549876258),(249,1058459725644292241),(250,986406528444784782),(251,765690009562390577),(252,11806479223652350337056),(253,114859759342597481028821024),(254,123616834470152191827386402),(255,10604134430),(260,876568),(264,99517682008208),(269,1121523315976560841),(270,117269494144196338226946082),(271,11289920815357093109778),(272,8597025012095827361942),(273,100617462112370),(274,102816485367922),(275,102816619585650),(277,100067639189619),(278,102266662445171),(281,1414215499172503594),(282,113813011087375),(283,1277980),(284,129205167054999),(286,8523229028602338467990),(287,1843224),(288,13960339607),(289,8338914727845095194738),(290,851283145722814619),(291,1058448728514576526),(292,120407261962397),(294,1445686270402904102),(298,15532703502249109282872),(299,1121499123901980838),(300,19647258430245742634549270),(301,123709286916303),(302,828762947891413043),(303,8670956121173276180594),(304,9334894774494520754291),(316,123709622509772),(317,14942272563556993196059),(318,123709890822301),(322,61577013501983),(324,123158188392481),(325,981886980864598043),(327,4665493998454194643506903682244640),(329,103668599058188042988945439),(334,614080828111832955135581224991),(335,127008761258159),(338,869297544567668850),(340,129205166858286),(344,29319845686888028321480733),(348,123617277192009961460531234),(349,981903480452710515),(350,1135009371148263485),(351,1058472920455176306),(353,37783211921946417352228890),(356,1139535512979595432),(358,136354945687727),(370,1008911882129981473),(371,37783211944481459865616416),(372,15435964440),(375,1040432130980995095),(376,581898317464849825275187888282),(377,123153624596544),(378,1072108970650359255324858507286),(379,1282437145588709876344517400990511179273355296),(380,14794739153262386675778),(384,711654507393851420),(385,8276094665860160089353458796740640),(386,113647550407924927855714425),(389,136355146301553),(390,1765467134257332295),(393,623992811276126011666770133146),(394,1058472920454709362),(410,1058466322848104590),(411,4421956529798799172582221770121238),(412,136355147202680),(413,1008925627570028688),(415,11437373169657520111647),(416,1425432),(419,102816485294234),(420,8458388797232750554108603306311706),(421,127005405601937),(422,1032495794575179479080858001434),(428,18136064199188913963876374),(430,15436316700),(433,517249969260297448407461202620828797698114),(436,11437526309087280939033),(438,121510666289355),(439,1067473522573025395),(440,111611974123661),(443,136901748514988),(445,105562780344367),(448,284755831075917288663650066470),(451,2535600816705977789725482202652727),(452,29319845736435318991872026),(453,240186967199484584104573526038),(454,1040432130981044275),(457,1062978719843835950),(463,427413762655321143917864083924467887513646),(464,1017933926738837618),(465,123159127916625),(466,1687726),(468,1058472919313989746),(470,128657893761120),(471,76171477279255118197964914),(474,1058472917166080071),(487,118211795902578),(488,120410819158130),(489,120410953375858),(491,986405979695562867),(492,117269494288334069109948482),(493,136903762043084),(494,7637875372410832822414),(495,8080493622092751953943),(496,128658095661223),(497,4125806661722910743014263376384913609589063714),(499,931043344219167655751412285492),(500,2028471240184721324206693776793610),(503,121510733349021),(504,1116979573369020446),(507,109413152407694),(508,837756398619541537),(509,6936786507619185672332),(512,3579439765654531617179110517549393493321203744),(517,977399330801049742),(518,9150643533479386071154),(520,118211392749710),(521,986406526230118514),(526,122408203798455938494070850),(538,1013431426891849943),(539,27505276271257128777539606),(541,123159866687693),(542,16926990841650492131713038),(543,1039917390181825225978125156382),(544,9335110967620418527346),(546,118211392954527),(550,932351236409311377),(551,1058472920723611823),(552,1040449725315334286),(553,130306826453197),(561,12765583798203610259485),(564,123315045737123898500644930),(571,986403230916870298),(572,1139531116342493384),(573,106114953126063),(574,15436726296),(575,123709286916241),(576,100616052662414),(578,8301958157414907936913),(579,37783211994024354503131168),(580,11806704430571753766944),(582,1032479775902164654429017956383),(583,9150593953747551846433),(587,299616551934913576221182001177),(588,36574286205931623916429337),(589,37783396492999085485940824),(590,123159664525401),(591,37782326473739374294351901),(595,32039412254177977467813898),(596,129208120270962),(597,15705358563),(598,15436898419),(599,15705333875),(601,36574249186331140179812377),(603,1666451723256750181),(604,69823841881953629843873951),(605,1058466323385409711),(606,837705268711596087),(607,1035951070201561121),(611,13651113095330674655303),(616,1058472921126355058),(617,8670987648570161209459),(618,1040455769877454919),(624,34760233285634986286137366),(625,13282160193960348811304),(627,1121523314097250473),(628,136355079848104),(630,126035128903319903525101618),(632,1008911880251637793),(633,10588994101595125514272),(640,1058449279075868826),(641,1058472920589369458),(643,277331515939561726010775109666),(644,1139539912234213546),(646,8670987640872774353070),(647,100616052662417),(648,85768416911393),(649,138554371571884),(654,76170997645882707940958322),(662,623996741945462929416034771058),(666,71284395073523870561582316811951988768),(670,13651113095329869389874),(672,16644882552),(673,134705409581170),(674,11843327641718031310870),(675,124808731189362),(676,1040432681274695830),(677,134155586650226),(678,134154512908402),(679,1099002567986659442),(680,1121524412870746278),(683,13872496542212319518776),(686,9150593986729276547159),(688,100063075033111),(689,1013431426891784399),(690,224307486441571),(691,1139547610090455154),(692,104576326562183576145059869),(693,1121520564580032626),(694,1139528917520367730),(695,1139534963089514610),(696,36574286084320138514333728),(697,1135041810500321395),(698,120410952818802),(701,206716307021912),(705,1067469673812541582),(706,1040434328931033134),(707,102816619290738),(710,15704752156),(711,986399382491603098),(715,160949132097927575430135726094),(719,1884267),(720,3547423),(721,15705260122),(722,12214255649),(732,1751936541212688394),(733,105565264421008),(734,1769950939722170378),(735,14315123789751604543522),(736,1823994135250616330),(737,843800),(738,1842008533760098314),(739,871575679870109442291643645984),(740,3449143),(741,1058448728514674830),(742,1418687215110324256),(743,3547451),(744,15348200029416728420384),(745,1053944579131490446),(746,837770147750133875),(747,15503999127),(748,26599578080260235488075790),(752,3449113),(753,3514649),(754,3547417),(755,3416349),(756,3514653),(757,3547421),(758,5111558456324874649083965853614094),(761,3514655),(762,136354877866097),(763,309521583664748076135027572765),(764,4543799557759496850596632258363447),(765,8671010157771131019430),(766,3187043),(767,12987052816778924843040),(768,1751956333227474983),(770,2515308503280075556285756197109812),(771,262473513392659557448776220682),(772,1058442131310518414),(773,3186995),(774,3219763),(775,26296202859679909463449626),(776,16643981391),(777,3383607),(779,96723363430780763346690080),(781,3547447),(782,3383611),(783,3416379),(786,13872496542762679066649),(787,1058472918575865970),(788,136354945843375),(793,3547457),(794,14647165200672710262850),(795,15100985398),(796,14942313105852063088706),(797,3579064710499651502097),(798,3579060201952221806617),(799,12618009843415447429145),(800,15052993570294320398402),(801,121510599155912),(802,12885426223),(803,842273747646120104),(805,262473514573395310948597170186),(806,118209782366383),(807,127008761307311),(808,113643491624268673533354039),(809,113647624244424871515144248),(810,792357796619728951528634843168),(811,284755528881373903497283764246),(812,3514711),(814,117655462436947),(815,129207314809039),(816,127005338452127),(817,3514715),(820,1058472920723611790),(824,114363102470286),(825,932341891298746414),(826,1040445322906222615),(828,11585118278274758623261),(833,309521584070535900715809177632),(834,277331515939597768003812868140),(835,118761685901495),(836,103367400765086945107173401),(837,3416435),(838,3449203),(841,309521584070535900715876286496),(842,62476231120297846563851675032787419202),(844,11806208973589243494429),(846,37783396492999085485949016),(847,123153423212631),(848,1013397337870123150),(851,1053945129088696474),(852,1950094376806252576),(854,3416445),(855,940939013525403965817992208413),(856,127008090284239),(858,123698749366295),(859,1058469621718966414),(860,94905288935630121780789279),(862,29319661214943689786515481),(863,936862535235526815),(871,8633940996796946661425),(873,1117006518786801784),(878,136351992635512),(879,9298217486069330231371),(882,1121523315238363340),(884,123155906691105),(887,126457662898204),(891,4178567596724356431968885604278304),(892,1116958681976791063),(894,1058472919918043250),(896,128658296979510),(898,36574286156377732552253472),(901,37783101264017565484982304),(904,8523364149783822516369),(906,13023964301730452537376),(908,1058448728715903022),(911,11678236702),(915,16711123056),(916,8043708259925788049435),(917,864752707616120863),(924,123158187483160),(927,1135012671697158205),(930,12885549120),(935,96716463893623736394522639),(938,1008911876157349921),(939,8671010157771130781742),(940,1062978720179241074),(941,309521584070576445756839034909),(942,27506309415048039130251290),(943,869297544567799922),(944,8670987648019868377263),(945,927789357229072407),(946,542278793642921171429886263318),(947,13825916982),(948,86744006617557646042390553),(949,69823399137573463825432678),(950,15704965174),(951,1116979575516766238),(952,15436529718),(953,12214255663),(956,708172733763010338040922243103),(958,9298276030116244635762),(962,16926990841650492131721238),(966,1040449724912812182),(970,4132363439475758719002),(972,6752305564330484818070),(976,1932094823784398922),(977,123155906789409),(980,1017928977057505394),(983,129208120172658),(985,15436824666),(988,12886327360),(989,15033172047),(993,1017933926604423282),(996,1040451375119351920),(997,9150625516333238509775),(998,797233351043711040),(1003,842273746773524594),(1006,8523373161384681005198),(1009,1058469622188793970),(1010,1917007),(1013,8302021240799134081227),(1016,8043744286519219970071),(1017,8043748796172604792974),(1018,76170997641370311213834382),(1019,16644915320),(1020,1053965472469172313),(1022,1058473471284658290),(1023,136354475982937),(1024,1135024762163830873),(1031,124259109585010),(1034,123158188490785),(1042,1049437680969285774),(1045,1013430326775996573),(1046,1040433780786192499),(1047,69823546729544850863652978),(1050,1135006073687965820),(1053,9187460451637516640371),(1057,837770147146154099),(1058,120411020517490),(1060,1134973634403524720),(1063,102816686727282),(1064,1099002566443196530),(1066,123709890977992),(1067,117659959279639),(1068,1884366),(1069,126453434687504),(1070,66527970205753),(1071,10551947455322220896270),(1072,2892063),(1073,846779546565165170),(1074,1884334),(1075,3383583),(1076,2629919),(1077,932351236409344145),(1078,1589849285690908694),(1079,1117019166458298457),(1080,11437373169657520209951),(1081,136354475147353),(1082,10551947470165694996502),(1083,1013431426757615773),(1084,118211460325521),(1086,19647110820264355939172366),(1087,10604044318),(1088,19647258443765338347929626),(1089,13909362977973501091862),(1090,3449209),(1091,36574175444400737622622240),(1092,571996609764109550677863374870),(1093,8264979067335235330075),(1094,1884207),(1095,15532703509395867631641),(1096,1121511768487010418),(1097,14497276047),(1098,118761685909711),(1099,8080516178031825715357),(1100,15436873824),(1101,1017928976990388338),(1102,26599578134303431016497166),(1103,36574286124867380446691360),(1104,1008911880251736097),(1105,36574286124865180886564896),(1106,1035907085978312785),(1107,8670816494190054449266),(1108,37783396492986988307603485),(1110,138554170458236),(1111,8486484160886587252763),(1112,1017933376915914866),(1113,2398324453952106733582),(1114,86441553801713007995387935),(1115,1753174),(1116,116562259992721),(1117,1445724207648178236),(1118,963883576465236046),(1119,1058466873409683663),(1120,708131022280062442320593084447),(1121,1040455773166665935),(1122,864776897878794299),(1123,990912328974811250),(1124,9298023808193931911324),(1125,1058466323519627468),(1126,15436562490),(1127,10551947470165694996494),(1128,15436611648),(1129,13892706350),(1130,19647073926779507122053142),(1131,113260301795358),(1132,1058466322847604819),(1133,12987471686730588627024),(1134,127558852591662),(1135,1013423728900579470),(1136,1013397337400287374),(1137,11437526296992653131814),(1138,11806479192865622130736),(1139,119861197004915),(1140,10551974489564368805902),(1141,102266998014131),(1142,2629947),(1143,1445688469694595114),(1144,869296443579613326),(1145,8043748803869656170655),(1146,25577393817150391245302906748612852972202871668746),(1147,1044962122311065646),(1148,15235137650),(1149,1058466322848080014),(1150,932341340871843994),(1151,95668115750942),(1152,118211393175694),(1153,3514721),(1154,113648325319798655086886968),(1155,1445708812874547232),(1156,29319845686869884500394006),(1157,309520072249192106574746091552),(1158,981902930159517811),(1159,3383643),(1160,1589821252104175642),(1161,2842939),(1162,2580767),(1163,4612122915974116933661),(1164,33853022344527157685223464),(1165,8080516178031087370354),(1166,1040449725382910154),(1168,8264857495984155508782),(1169,6369258515677478065345607642865714),(1171,2629943),(1172,8634058125027579388063),(1173,129206173704365),(1174,12654984380961251581974),(1175,16926990787607296603275286),(1176,3449175),(1177,15704997946),(1178,26599578080260235488083990),(1179,3383639),(1180,309521584070549423609117614102),(1183,9150593984536427307062),(1184,123155772473377),(1185,9150593972441799458873),(1186,14315123807345938333762),(1187,13825720350),(1188,113262583488576),(1189,13825998912),(1190,71032472508611137922777203),(1191,8670811988390866919538),(1192,9298276019114752237646),(1193,932341340804694166),(1194,18136064257745605194104854),(1195,8523413677836462268531),(1196,3416411),(1197,842273747041992818),(1198,71032915284523648158122098),(1199,15704768542),(1201,1040432130981970062),(1202,76473229046743719797670030),(1204,8338941751643963318386),(1205,8486340029205837258813),(1206,6936818044912748806259),(1207,69823731201489187250503822),(1208,113262583087151),(1210,66196252509633430609363084),(1211,4543799549294396355838402066047008),(1212,1917158),(1213,8265118739953760731278),(1214,1917102),(1215,1058473471284396146),(1216,128657893621807),(1217,1135030266030686301),(1218,138554371612844),(1219,123159598211216),(1220,127007553347726),(1221,284755830743754298146871984154),(1222,842273197286178931),(1223,3383667),(1224,3039553),(1225,977399330868158639),(1226,37783211921949166198521888),(1227,9298276029017134923869),(1228,118211795869846),(1229,113812742193233),(1230,6899906540717217112215),(1231,4685689757393953241241532473016346),(1232,119861331779699),(1233,109413957820530),(1234,87421510336535),(1235,9298275992726473170974),(1236,1117015859333111863),(1237,93695994163116321169399833),(1238,118211392954518),(1239,4464580488031405129753),(1240,127007553347743),(1241,136343804387383),(1242,1058470170803519662),(1243,15200680102428179562528),(1244,11806461178467179749408),(1245,27808651527870649867649046),(1246,113810192195734),(1247,1058466322848465038),(1248,859166961513258265664530341919),(1249,15704399896),(1250,96216797241383),(1251,36574175444400187866800160),(1252,927808048926761015),(1253,7084369466306188484638),(1254,1121525514999652527),(1255,842269349196808334),(1256,96218677321870),(1257,11585073225236054728730),(1258,9298217483319410811034),(1259,1058466323049865370),(1260,1693481561116835896),(1261,95667175825457),(1262,15705161775),(1264,5111781294903814681997194361651314),(1265,1013423728900710542),(1266,136352328237113),(1267,113810661957786),(1269,968376186748395635),(1270,1040449725315760270),(1271,1058469622188712090),(1272,118761685901471),(1273,309519768837001462063827255318),(1274,981902930159788147),(1275,14430126247),(1277,936862535503962271),(1278,120410617782426),(1279,27506087995559712257204246),(1281,128658297323616),(1282,12482723887),(1283,1053968770534949047),(1284,1040449725315604622),(1285,13872496542762007986201),(1286,113643639274792352479641625),(1289,932356186829086879),(1291,1058460275534569670),(1292,788217356501598353),(1294,1058466322915647686),(1295,1013430326775750810),(1296,284753715345052498618726211606),(1301,127007620407462),(1303,123709756661965),(1304,16926990841650492131688462),(1305,11806479192865420607517),(1306,29319698144468883111936022),(1307,4612122915974116999197),(1308,27808651491856696322809878),(1309,111829918476942290041921591),(1310,279803768576604364068803043350),(1311,29319698112917294823981070),(1313,10551803340134145040406),(1314,36574175471427282584936465),(1315,8265069192108837552161),(1317,936845490254913676),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1321,9335061411529963667552),(1322,1139539913509396685),(1323,1139539913509298381),(1325,932347937874485393),(1326,986376289995956366),(1327,66498631664601462463430801),(1328,1058466873409683661),(1329,8670983144970063831185),(1331,517286689366230118061172669833153459150879),(1332,29319698112917294823981078),(1333,26599578080272879938953242),(1334,12987052816778052313120),(1336,120406858768467),(1337,113810863341614),(1338,129204025663563),(1340,136351656190009),(1341,15571149026),(1343,123314123386405015691821122),(1345,1044962121573064870),(1346,1058448728716075162),(1348,14497276114),(1350,309514329630138468605683433504),(1351,9298217483321558515866),(1352,11812593815),(1354,1134975283938926647),(1355,869290946491195534),(1356,15503999119),(1363,846849518089030855946956030024),(1364,10551929453568162258970),(1365,14631419994),(1366,103916332564659),(1368,100617193595030),(1369,1139531116342124698),(1375,8302030249096356544545),(1378,1022573837773095336522956595222),(1379,70730204169238078947467406),(1382,3911169165216524156938),(1383,1040437628540108969),(1384,113808983597131),(1388,1540340479806816278),(1389,129207784546474),(1390,10551929453568162258958),(1391,9298217483321558556876),(1392,1058448728514699406),(1394,118207567044691),(1395,12617969311018801094687),(1396,14020088505352482938909),(1399,12349530255),(1400,8265006121920630620221),(1401,4219253764885110406635521900691482),(1404,837756402579406875),(1405,12987070831177165439005),(1406,136354476007629),(1407,16913121404),(1410,26296202859679909463449614),(1416,8486367051903113371681),(1418,96218006151318),(1419,1819510327638032423),(1420,12987052816778589241376),(1421,127008761258150),(1422,113647550416927178166837304),(1424,127008090284182),(1427,1540347076943732806),(1428,1589834447854518322),(1429,1860102650487038022),(1430,16643981359),(1431,11812593834),(1432,8265069173412978876431),(1433,127008090284191),(1434,118761685827743),(1435,37782916796570231252451357),(1441,127008090284215),(1443,11806479192865622130720),(1444,11806479192865622065184),(1452,101716571013289),(1453,10551785325185745502233),(1457,1040445877025063113),(1459,932332544577454225),(1460,837765749569536142),(1461,1139539913509134509),(1462,1139539913509036205),(1463,1117019716349255887),(1464,128658297061440),(1465,1135026963334570077),(1466,8043618185727237677083),(1467,127007486197935),(1468,127007553347729),(1469,833266548525547670),(1470,127008761307319),(1472,106115355115578),(1473,127558852665510),(1474,127558852665527),(1477,1117019716348870822),(1478,1292580927314640918),(1479,118210855952538),(1480,91819959640206),(1483,127008761053359),(1485,96218677321873),(1488,12987016787981905813536),(1491,136355079987368),(1492,299616551934913580619228512281),(1495,128655746277440),(1497,1121523315976298665),(1498,10603585566),(1500,1058466322915647630),(1501,1121524412602171542),(1502,1013423729169260689),(1503,136355079921832),(1505,136354474958935),(1508,11585253399457786454071),(1509,1058472916629209118),(1511,128104850071694),(1513,8707921672960638042284),(1514,101167352111263),(1515,114363102257303),(1519,846818694760842776950768074774),(1521,129205167063215),(1525,124806650757288),(1530,103367622207080622914215958),(1531,127558852731046),(1532,1135036313881682090),(1533,1040432681274720431),(1535,1040418382992457758),(1536,11437499272096421175318),(1537,8375664084311025746090),(1539,1058466322848489614),(1542,96768767647783),(1544,85771571437601),(1545,85770027606044),(1546,16644685944),(1547,8523382168583667310797),(1553,927784407883046935),(1555,10738720922),(1556,96718677764131256539545629),(1557,129204428857517),(1558,2398346975798534291481),(1559,8670992143371145175182),(1560,9298140911124588765262),(1561,981884780364947479),(1563,1035914782559445025),(1564,1116994966531817529),(1565,15705358542),(1566,1135036313881764015),(1567,87421241901089),(1568,6863017558368784269427),(1569,1040432681274704047),(1570,1117019716348993711),(1572,85771571175457),(1573,123617129618052973334986786),(1578,106390084321065885076029457),(1579,113811266068646),(1580,127007485984943),(1583,113811735838895),(1584,106115422740637),(1587,9150449851754554531870),(1588,11437733493362508881970),(1589,309514329630138465305336471574),(1590,11843327642267988451354),(1592,213862125977699),(1593,10552217703737335218207),(1597,96768164479022),(1599,9298086840439994327101),(1600,1687659),(1601,1916975),(1602,15436726319),(1604,1116998272918880313),(1607,16912449583),(1609,12618469225971206258775),(1610,1687599),(1612,1134992875521056829),(1614,1134968685258842203),(1616,105565264421038),(1617,9150512907648506642489),(1618,111829881506892948957519927),(1619,9298212975316300472413),(1621,123158188130337),(1622,96718677800160054364004384),(1623,1117005963795832910),(1624,1116994968679555130),(1625,1134992875521319005),(1626,8265123235304366096417),(1627,927827291655487521),(1628,85769423953953),(1629,6641602578040792817697),(1631,8670987648569691291822),(1632,1425521),(1634,96722588789153246367678496),(1636,15703859224),(1638,117655261159513),(1640,891791900586811473),(1641,963856088674541596),(1642,986394431937814670),(1644,15033172015),(1645,11585046203638290464813),(1647,86871888494625),(1648,8486484144393913065499),(1649,9150625516330956480680),(1651,1035945570160394329),(1652,126458871267424),(1653,138553901826172),(1654,136354878570616),(1655,12987070831177367224352),(1656,128658297012282),(1658,128655745876015),(1659,15034073184),(1660,1013397337870090382),(1661,15436333086),(1662,1414228700761129019),(1663,1117015867252408409),(1664,9150593984536695742522),(1666,12987016787981636984849),(1667,126456387993775),(1670,1053956124741918895),(1672,118208238706833),(1673,927808049665204302),(1674,15705047104),(1675,79172353925153),(1676,11437733490063571353655),(1677,116561924391024),(1678,113810125045910),(1679,118211392823450),(1681,12765561280206010277919),(1682,27808651527885493341773846),(1683,61579160985631),(1684,981871586695659553),(1685,105563720744993),(1687,1053965470992777249),(1688,927808048926826553),(1689,126457663193152),(1690,1917134),(1691,16912449615),(1692,981897974974726225),(1693,123158188507169),(1694,4543710409148386094868209466605594),(1696,284753715308100463677694885914),(1697,1425487),(1698,127558852731055),(1699,71032029719193326229643328),(1700,127008761372847),(1702,13825949754),(1705,10551803340134145040398),(1707,1058466323519627465),(1709,1053962173465280654),(1710,101167352111254),(1711,284752505349182113926925770778),(1712,12765664862997775466522),(1713,1134975280180633631),(1714,61577013698615),(1716,837732760126152755),(1717,93469629595694),(1719,864791189852258327),(1720,1058448727910498350),(1721,27506087995559712257204238),(1724,8707921672962785812686),(1725,2398324453952576544793),(1726,96722736381154319414001696),(1727,12618117929806504124441),(1728,96722736381093845670412320),(1729,106115422871725),(1731,127007485976746),(1732,96723363592960381469196320),(1733,9298167939323516395550),(1735,12618009843414642122777),(1736,113813212414094),(1737,2535585955985303143781221217329166),(1738,126458870366255),(1739,1425515),(1741,1058455326389821582),(1743,12953026672),(1746,1053962173465026702),(1747,138553901154417),(1748,16913318012),(1749,8634058125026035843231),(1750,299616249518986732075724759071),(1752,916113412467674390415538610231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c0fd83670a0d 0x179c64c874d0bda 0x28cc0ba85ef0d5a 0x18ac6c48717109a) (w 0xb5c39b80ef10ce 0x18ac6c485ed0366 0x1cdc16b80ef10ce 0x9dc086889e82eb)) (q (w 0x10e421a884b1036 0x206a0d9c45b0832 0x1cdc66f810d08ea 0x10e643085fe83f7) (w 0x44c3fd86bd0de9 0x35ec37a45079036 0x96c249881a8bcf 0x212442545ed8736))) (q (q (w 0x1f3e57c81748d7b 0x9c4045810b13e5 0x1da41c288e88fa3 0x1f040d8878b0dee) (w 0x1bd4283849d021a 0x206c3fd87370fd2 0x15162a286988def 0x1a664be84d110c9)) (q (w 0x21323b4c3c7093d 0x241c5a347d38b5a 0x21a456e47d588c2 0x134469a47d99372) (w 0xacc3ca47db90b2 0x30b23cac7a70516 0x201e3d3828b0566 0x21f240ec2850e6d)))) (q (q (q (w 0x1cdc01589db007e 0x21ee3458a3a807f 0xa2c455c2170f09 0x1f2c4bc49078f4e) (w 0x25c12c47cb9a6a 0x247e3e0878b1912 0x1c9e40684610e4d 0x19ac393849d0921)) (q (w 0x1fec40d8aa910ce 0x33bc11886048e4f 0x2214335857f0922 0x183c2f888670646) (w 0x25c5548a6b14d2 0x20a43e08c890226 0x1812492c84b0f16 0x12446778231065a))) (q (q (w 0x2214335857f0b02 0x29a43c285f110ce 0x27420e493b81da 0x170604e85c0883b) (w 0x18d22e2c09d0b89 0x27417c4635813a 0x18e604e863885f3 0x190249ec09d1289)) (q (w 0x2742dc4641813a 0x16f604e85bc8b73 0xbda13dc09d04f5 0x27402e42f7813a) (w 0x1a5604e869480bb 0x1a12019c09d0065 0x2742344685813a 0x24604e809088d3))))) (q (q (q (q (w 0xd8a0f8c09d03e1 0x27403d4363813a 0x2ee04e80ba80f7 0x1d21f4c09d07d1) (w 0x27453f4075813a 0x604e8000928b 0xf62181c09d0605 0x27447a43d9813a)) (q (w 0x21643138d34813b 0x23d603288648c4f 0x367a036c06d12b5 0x211420c896195f6) (w 0x1f8c255896892cf 0x219c33589671036 0x105c18f86f516b6 0x21141e981b10f16))) (q (q (w 0x16d44b0881a92cf 0x21407688670cd6 0x211466f841912ce 0x3ac05487170192) (w 0x21cc13b893a92c3 0x122c2d9810d1096 0x1bd40d8878b1052 0x16d440d86f50116)) (q (w 0x1e2c4b080c3101a 0x23d24b0c0a90362 0x258439b80c50f92 0x219423d8d0691eb) (w 0xa963e488f5054a 0x153430d8215049d 0x6cc24885530cee 0x206c42581fb04ee)))) (q (q (q (w 0x10d405686f50e6e 0x21404d845b0c86 0x104c22a89fd0832 0xa941e9884508b2) (w 0x6ce0d8878b11ea 0x1d4474802501d9 0x19dc31985a10bca 0x1e2c37a84911366)) (q (w 0x21404f845b015a 0x20a4209845513fa 0x211420c83d30e9a 0x34c24840758226) (w 0x219c2f0866b014a 0x22c6168b5b0be2 0x99a056c11304e2 0x1bd2069c227013e))) (q (q (w 0x2a40618717015a 0x206c0d987c100ea 0x34c3c588450832 0x1cda03ac3d313ee) (w 0x1d62ba807503ea 0x231c3f1834f1a69 0x1d4422843504f2 0x2b618d885880eb)) (q (w 0x2b2069c3151a69 0x2b603a84150f92 0xaa069c0d310b1 0x1f244cc888d1326) (w 0x2b603a80ad01a6 0x1f2443282391ab5 0x2b403a80130016 0x1fa46a1862700eb)))))) (q (q (q (q (q (w 0x6c40d6407580ea 0x34e245811e815b 0x275208fc14d0381 0xffc29a41ad96da) (w 0x7062ea802a8367 0x98a0fac16d1085 0x2efc0a4818f045a 0x7ee05687c0831f)) (q (w 0x8b604b8b8d1551 0x115211cccd90055 0x16e449e426387a6 0x86612785570432) (w 0xba152c5d30055 0x1f1a18dc7ad0a4e 0xaa1ffc1b11ac6 0x147c01744138636))) (q (q (w 0x91222cc7ad108e 0xa8c54289e1037e 0x89c18d802b033e 0x33aa122c4590f5a) (w 0x229c0e3875900c6 0xa44209419d833a 0x2140b387d6838f 0x256c15580a904b2)) (q (w 0xa3441a81990546 0x213c1348245050e 0x6c43e382270522 0x162420a41c7838e) (w 0xf844d1885101c2 0xa1c41a819d0fae 0x246c1488245051a 0x213c0e3873d0132)))) (q (q (q (w 0x1cf404c8182833b 0x1c720c1c19d07fe 0x1cf40c180bf0236 0x6c43e3819d07fe) (w 0x211c28a884c8237 0x13a417d83568307 0x2ac411085b11256 0x161c0f384ad09ae)) (q (w 0x3c0b38761033e 0x13420cec0590016 0x2c0ce885903ea 0xea442c419d80b2) (w 0x1640078167038f 0x2e00581671086 0x12b405480dd128d 0x6fc0818c3d054e))) (q (q (w 0x2d640a788970b5a 0x16ec2c3805900aa 0x79c02581b1033a 0x2bbc0b3800b033e) (w 0x9940c3814e8017 0x59c5b48b7b03d6 0x59c00585cb04ca 0xbd43528a0c81bb)) (q (w 0x1eb42d88c390f56 0x22dc0b387230dc2 0xf5c2fd8cec8207 0x3b4054881101ca) (w 0xefc50f419d810a 0x28346bf81630e3a 0x148c26c8ce682c7 0xacc37384f50d26))))) (q (q (q (q (w 0x1bac37d80e507ae 0x290c054819d02c6 0x22dc042887501da 0x1cec506873c82c7) (w 0x16c445b81630db6 0x18bc4338937110a 0x40c00982e10c56 0x26404f81eb03de)) (q (w 0x172c0f680dd010a 0x11f20b1c1670016 0x8543758bfb01ca 0x18740ce82950502) (w 0x2d2421b862b10ce 0x9a404281930566 0x1bec1408852833b 0x58c2d883f1033a))) (q (q (w 0x27c00981ed0206 0x7bc06e80850132 0x59c00585cb03d6 0x1600281208207) (w 0x27c0e581b10206 0x6c4002410381ba 0x48628c8284800b 0x6c409b8005128e)) (q (w 0x6c4081810911be 0x27c00980990396 0x162d6800b01ba 0x16ec01c82d307f5) (w 0x237c6c889e3019a 0x6c442c85ad137e 0x172c04c8b6903d6 0x4c00283a90016)))) (q (q (q (w 0x71a01cc0dd02ce 0x1406e81670026 0x7fc19b88cc8207 0x34ac39f8103137e) (w 0x141d485ad0072 0x37404280990026 0x2c2e581ed0326 0x1042002c1b102ce)) (q (w 0x22437a400b813e 0x1e9c15685bf0b72 0xa5a01cc74d1052 0x1f02014c2950052) (w 0x31b416f4089903a 0x9c4045890681bb 0xf404841038dea 0x101453884908123))) (q (q (w 0x18ac31889371206 0xcbc22f83e882c7 0x29c0528491092a 0x9430c85e31206) (w 0x43421e824f0f0a 0x2dc04e40258116 0x240c0768491092a 0x22c08685e30be6)) (q (w 0x117c29b8a50813b 0x16e417c821f016e 0x2042ed85dd0c16 0x294199807707d6) (w 0x1de118810d014e 0x117c196821900f5 0x3b42488495016e 0x177c2f288670cee))))))) (q (q (q (q (q (q (w 0x18942c0823100ee 0x9404e86a30c32 0x96217810d0116 0x1de36681230de1) (w 0x1b1a03dc9c90fd9 0x2065c8804f00b6 0x2040cec5190da1 0x23c2040c12301fe)) (q (w 0x13c16882ed0022 0x71c1a58d32838f 0x57c41c41c786fe 0x53c0cd87e483eb) (w 0x3fc0f481c703ea 0x148c040804f024a 0x14643e682370a32 0x71e04081250232))) (q (q (w 0x32dc0fac0110899 0x46609281190e0e 0x7d60fa816b10b1 0x351c52d813b16e1) (w 0x71c08c81f50f62 0x20609280ff0102 0x34bc08ccd470f61 0x8343e685150a32)) (q (w 0x4ee07f804f03d6 0x16cc28b82cd00ed 0xa2409186c70da2 0x122c09280810276) (w 0x122c040813b033a 0x251a03bc1250246 0x20610681eb00a6 0x2040b5887f097d)))) (q (q (q (w 0x122c03b8d3b0dd2 0x16bc64e4077821a 0x22dc66683a901a2 0x4c0548011101a) (w 0x2d9c66a80850136 0x1fa44be8051089a 0x2194015851b0a4e 0x1c7c015851b1972)) (q (w 0x4943e0810d00ee 0x1b4403b802b0a36 0x48c03b802b0a36 0x146c040c6f500ef) (w 0xb3437841238056 0x48c37a85b30a2e 0x48e03b81df00ee 0x146401581190f7d))) (q (q (w 0x4663e0851b0a2a 0x1dc24581230e71 0x4ee254889a824b 0x67624580770e71) (w 0x1f1a0e3c72b0e6d 0x94a0fac73d0226 0x1dc4514219810a 0x1bd440d82771092)) (q (w 0xd2a110c78b1096 0xe0c2594231841a 0x15dc3f482210f4e 0x1e5c441857e8443) (w 0x15dc110851912a2 0x232a110c08f04ee 0x7aa122c6b115fa 0xc7c59a858b02ba))))) (q (q (q (q (w 0x5760b58d4500aa 0xa064a885190d79 0x1ec2168cd690f15 0xbd615980b90712) (w 0x30c217cc08b0f09 0xbee55584611a6e 0x1bb418dc27705f1 0x8f42a4432d842e)) (q (w 0x238c4e2829a847b 0x85c18d86e68667 0xc6a19bc7ed0ef6 0x23b44dc434b842e) (w 0x303414d435793a6 0xe0e30c862311c6 0x1e4a1f0c6090055 0x13621f4c7b50172))) (q (q (w 0x13c21f5c16d063e 0xaa1fdc207040a 0x8fc37643ff859a 0x104e47387ae847f) (w 0x15401589811b2a 0x48c05f80c10fe6 0x10bc04d80f6885f 0x350c3ef40f781fe)) (q (w 0x26c07d844d009e 0x3dc38781150d96 0x16d4091823f01fe 0x27b46178b6e81ef) (w 0x205c02983dd0dca 0x206c28c85170fbe 0x1ba43d18107041a 0x3dc09180ff0b6a)))) (q (q (q (w 0x3de2da81230472 0x8fe18a840f0751 0x1ba21eec4a914f5 0x44439e442f8b6a) (w 0x105a088c8210dae 0xe9221bc4151342 0x26c61f805500ae 0x1b1408a8706887b)) (q (w 0x3dc69d41159892 0x10f407b8abf087a 0x20c023897488b3 0x1cc0258ca10056) (w 0x9e401b843100de 0x11642518d2b0212 0x116621e80f701fe 0x39e01b80e70909))) (q (q (w 0x64400484d710b1 0x42443c8459000e 0x34ec21e80f70b62 0x37a004c43d01ee) (w 0x7c1a188950576 0x128c241827d062e 0x3dc07f8d3b0212 0x3dc6958009087a)) (q (w 0x2c4440b401f887a 0x11c041848481bf 0x1cc025802b1942 0xdc43b843100de) (w 0x34ec00f82790212 0x10f407b8d2b01fe 0xd6c038837c808f 0x53c07380cd0b96)))))) (q (q (q (q (q (w 0xc525811f041e 0x21e4023801d000e 0x10c413c8877006e 0x34ec69581090b5a) (w 0x3dc07f8009003e 0x2c8442c4003887a 0x2efc5e78d42800f 0x34d46bc84ad09ae)) (q (w 0x72400380130022 0x224c1e683cf07e6 0x10c42d681371512 0x11fc1dc83b704fa) (w 0x34ac08485b10776 0xc21e80f701fe 0x7b40c381b88007 0xc69d400783d6))) (q (q (w 0x2082001c0f7087a 0x1064358400983ea 0x7e28c8136803b 0xaa01bc1e50055) (w 0x16c469d404780a6 0x1c6187813880df 0x105a039c1291a21 0x2b1a041c4150816)) (q (w 0x1bca066cb79063a 0x28407d407780ee 0xc8c24a40e780b6 0x11ac2348945080e) (w 0x1f9c166883681ef 0x16cc42085190a2e 0xf642628600823f 0x17fc2c0832f02fa)))) (q (q (q (w 0x19ac34d80a706d2 0x196c49b85e50c36 0x9dc0478035146a 0x64630d824e82fb) (w 0x94a08fc11f12f9 0x245c40141b9842e 0x72638687b51026 0xaa0f2cd830055)) (q (w 0x273c01541998332 0x7d6570802a83d7 0x19ea107c4e70055 0x6943db42bb8c72) (w 0xc5e38a8cee834b 0x1ff21a1c6290055 0x17c4183888513b2 0x23405c8875126a))) (q (q (w 0x1c8c0678024811b 0x1dd43a1879f0bf2 0x14bc26184e2804b 0x117c31c86950d02) (w 0x10142488cef0782 0x2214498866b0646 0x17c4433863d14d2 0x1dd439088750172)) (q (w 0x9dc14187830efe 0x18f412a8786819f 0x21d405c808d0be2 0x33c3bf87750e42) (w 0x24ec442857a84ab 0xa0e43a80b90be2 0x5f426184c9135d 0x2f2c47f87330396))))) (q (q (q (q (w 0x33c01282830e62 0x1812012c8b704aa 0x15ec505823b065e 0x294053849119de) (w 0x24dc2f2866b0d36 0x23c6c78a350cb6 0x29e244802a814b 0x1de2067c92503fd)) (q (w 0x5f60158d7d10d2 0xaa11dc1510769 0x131c03c4247848e 0x11841e3855505ee) (w 0x33bc335898f126e 0xf1c2308d2484ab 0x8161028c2a865f 0x5660ac85c10c05))) (q (q (w 0xe7a1adc88b1005 0xdf660082d985b2 0x3721cfc0a9147d 0xed615981fd00ba) (w 0xee667f84210615 0x26ea1ddc95719c5 0xf1c05c883107b2 0x1574210841f012e)) (q (w 0x20321e0c8b7127e 0xdf45a443cd938e 0xdf6319861b0b9e 0x1eb20dcc0970371) (w 0x1e6c3cb8d01036a 0x17d467f41b5916e 0x221c39b43cf8842 0x1016392873b18ce)))) (q (q (q (w 0x1e92205c0971441 0x202c3c487bf1182 0xc362de830c8863 0x3c213ec27d0945) (w 0x1c2a4443d8b42 0x10e621c88b488b3 0x11f6159848d0bdd 0xf7a23fc2071855)) (q (w 0x17fc3f643df812e 0x15ec41844859742 0x5a411e84588913 0x214c15989d2847b) (w 0x267a22cc7c50f1e 0xe3435c448d810a 0x21d42f7861f0296 0x128e1598356871b))) (q (q (w 0x2e4159848d0719 0x123635a8784871b 0xd2c37144c7842e 0xc5445b44d78eee) (w 0x52a273c085012e 0x7445b45238d6a 0x1dec65687ee803b 0x14be3d887970fda)) (q (w 0xe4229ac6a90d21 0xd141cd89311926 0x233c6b98a3f0be2 0x29a21c8c3c70172) (w 0x153620c881f0df2 0x108410b82731a79 0x2bcc1cb4557927e 0x15ee210840a8aeb)))))))) (q (q (q (q (q (q (q (w 0xe360e7838d0055 0x19d22c3c7c510a6 0x21d445a85898076 0x116431185f3119e) (w 0x8f222cc0b90f1e 0x27c421458b813e 0x3ac28c86f702d2 0x27c2a445bd9a86)) (q (w 0x1fb4657888704d2 0xb41778a208a93 0x152445b83c70842 0x72c1dd84a51902) (w 0x16f41d287ed0fd2 0xbbe6a68aab19ee 0x14642a4c1030f15 0xcde6a680b9066e))) (q (q (w 0x1f4a177caab05de 0x1fba2dec38d0a32 0x35342de838d0b5a 0xbbe555833705de) (w 0xcde20c86b11a01 0x1e7419b8c39110d 0x31022dec7ab0f4e 0x258a2e5cc430b76)) (q (w 0xeec02984af09ea 0xc1432e45db977a 0x18bc4c788850a72 0x155461c82e10c56) (w 0x129436187ad0406 0xac1dd85db0b5a 0x1eac3d385bd0a36 0x162a182c2ef0f36)))) (q (q (q (w 0x31cc11e453980a6 0x21f4315803b10ce 0xffa2dec0b905c2 0x177e42585dd8a36) (w 0x206c45b8cff0721 0xb3442e803e8bc3 0x21d201fc0b901d6 0x22dc67f85e381ea)) (q (w 0x14c11e858b010a 0xd1448e45e59036 0xefc1f6844b1172 0x1ac418c841712b2) (w 0x233c2f0809f0bde 0x5fa1f6c0b90076 0xca4193895904fe 0xab46b0875d028a))) (q (q (w 0x17042dc893d055e 0x117c0498881094e 0x7640ed804308ba 0xf1c17b8a2103aa) (w 0x282445b8cff0bc2 0x17940158d9707da 0x206c3a68829007e 0xfe05c837f0982)) (q (w 0x1084021c6b1116d 0x766443817f8832 0xca62de82030d96 0x5a419482690b95) (w 0x21434f8a208653 0x14c29c823d116e 0xfc28d802b0652 0xfe18282ef0bbe))))) (q (q (q (q (w 0xbbc01f85dd1019 0xca61c687d2807f 0x1b5c10181330b79 0xac2ed85ad0b0e) (w 0xc14194838d0a36 0x15f2099c2ef007e 0x8542948bfb04d2 0x1ab4442853b0b32)) (q (w 0x18ac316862f131e 0x80c15985551692 0x16b425286c91026 0x146c01583bb0bb6) (w 0xfc0998811101a 0x152401fc2ef060a 0x5dc443879c8267 0x21d2182c3370f56))) (q (q (w 0x1a442d088cf0122 0x24610b85bf07c6 0x183c3c2858910f9 0xabc156809104de) (w 0x2e4260820301ba 0x31c41e04091842e 0x22dc1e3840b005a 0xca63c78217103e)) (q (w 0x1ac418c899b0a99 0x24436a80530652 0x1d443c784590b2a 0x14541bf84c11062) (w 0xc1405c851b0056 0xeee177803f0266 0x117c48784a71ac1 0xbdc335803d0126)))) (q (q (q (w 0x24fc58c83911442 0x6c1d586b1116e 0x9cc4a181ab0e82 0xc1405c837f0982) (w 0x7600e8886807b 0x24e36086cb138e 0x155c04b8d050f01 0x21d40428451116e)) (q (w 0x18c401d88671206 0x80c170887d0c56 0x2e4075803d0126 0x214455403d860a) (w 0x24e35884510036 0x155c20588870f01 0x14c53c8093116e 0xc1405c83bb007a))) (q (q (w 0x4cc28d85150056 0xf601f82ef01d6 0x1dfc4e382730039 0xf4408880d1006) (w 0x123200ec03f05de 0x1e3c05c821713ca 0xc640c0403d8f56 0x109418640938d62)) (q (w 0x2b9c05b80b30812 0x22dc1e38aa9012e 0x18ac43389370126 0x130410182e11266) (w 0x1022059c74306fe 0x22dc1e380970526 0x14c1cb811d060e 0xac05986c3076e)))))) (q (q (q (q (q (w 0xf43ba81770a36 0xbbc01f801d0266 0xf413986368167 0x1ac4263801a807b) (w 0x22dc6af86368267 0x2cc05c803d0266 0xf600e803f05de 0x24c30987f11801)) (q (w 0x80c17085a30c56 0x1baa059c77f101a 0x237c45b83070966 0x2cc3648053023a) (w 0x1dfc139851b0056 0xf43cd8811101a 0x76177803f003a 0x7401ec0eb0111))) (q (q (w 0x74075801e807f 0x6ec00e401f807e 0x1064188827c807f 0xedc0298575072e) (w 0x2e428d802b0212 0xf1c37a83010dc2 0x41445b80ff01d6 0x7c00e80030216)) (q (w 0x7408586eb007e 0xfa405684d6803b 0x15e443d401f8f26 0x102c45a860f0bde) (w 0x740fd403f916e 0x34ec5de81088113 0x146c6b0802b068a 0x252404485a51382)))) (q (q (q (w 0x1f0400f8003116e 0x1ed41f487930f8a 0x311200ec0eb003a 0x149c00fc02b010e) (w 0x33fc0a8823e8113 0x139c09d8283125e 0x2243c58c891a6a 0x20343d387e91036)) (q (w 0x1f6c00e828b1096 0x8f40154089803a 0x2ce2548c44815b 0x22200fc51b003d) (w 0x5441d441058a32 0xc5444d892f081e 0x22dc69a808709ce 0x1f7c3bd8ca3138e))) (q (q (w 0x3ac08287290fda 0x1f6c00e8089003e 0x12a45be401f803a 0x224686897c8113) (w 0x332082c01f003a 0xc143d340cd80a6 0x742688105003e 0xa0c18a8cfe8267)) (q (w 0x322444d84e70142 0x7c425881b0f16 0x7425484d1020a 0x41453c41778266) (w 0x1b540f981388303 0x8541018b1b101e 0x24bc3c282e102a2 0x146c315802b0302))))) (q (q (q (q (w 0x1e3c273887510ce 0x7408284a9003e 0x6ee0bb81330172 0x3d41d580530355) (w 0x6ae05c887514d2 0x8f63c0893f110d 0x8544bf88850ca5 0x22d430781510be2)) (q (w 0x12a411e84e7125e 0x2dbc0c088b70172 0x12a409981770376 0x41400f801d09a2) (w 0x25ea0bbc9330267 0xc640c0c0cd00b2 0x6ee14e802b0d62 0x6ec45b8cff1249))) (q (q (w 0x41400f801d1036 0x6ee0bb80b90266 0x106453c88870759 0x9cc3b6423f8d62) (w 0x8f44e383ac84fb 0xc2c11f88b704fa 0x4cc082801f0376 0x247c15987d28377)) (q (w 0xac02c811d116e 0x2e4082801f053a 0x1b3a11ec1bb02ee 0x21f40158515019a) (w 0x47453c803b0a36 0x16b442340cd8172 0x1db404b85150296 0xc2c06688b704fa)))) (q (q (q (w 0x4cc0bb81bb047a 0x22da066c105003e 0x200c5b7811d938e 0x204440684d10952) (w 0x414066877f0b46 0x252c00fc01d003e 0x41600f81fa819b 0x108401581ab0505)) (q (w 0x1edc5b788b70a36 0x7426884a909ce 0x1f043e287930f6a 0x7c0828777019a) (w 0x7e00f87c1175e 0x7407584d11a75 0x270c142401d803e 0x7e00f810b003a))) (q (q (w 0x7c3e0801d175d 0x7e0b48842803b 0x3361ce846b0925 0x11a2082c2f10b1d) (w 0x62428341338b8a 0x7407580a915f2 0x18ac42e82e082ef 0x210c04280ed10ce)) (q (w 0x5dc293802b02d2 0x5a4548884282ef 0x5dc0f785270056 0x2c720bbc6110a32) (w 0x21445b8b21063e 0x22140b58c0110e2 0x18ac317802b0c26 0x5c20c4c2e1192a))))))) (q (q (q (q (q (q (w 0x1a4430d88e3192a 0x19f430181430a7e 0x2acc1df805d0b82 0x2a405a80b115f2) (w 0x5c63a684eb01d6 0x5c40d5c34b0de9 0xb443c58c890312 0x14642608611003a)) (q (w 0x221a0b8cd4d02ee 0x1fb43f48caf1a62 0x5c667b85b702e2 0xe920bbc4210715) (w 0x18420c4c1710166 0x90c45b83df02ee 0x5c4254801d0312 0x2a444041778f76))) (q (q (w 0x1dec121811c8377 0x1fb43ef87e90312 0x740b884a902ee 0xec1cd839e823b) (w 0x5de2ef811c82e3 0xf5c32f81711299 0x91445b842106aa 0x7408e82cd02ee)) (q (w 0x474166802b19b2 0x5de5bb8cc082e3 0xaa0c4c51b0539 0x193c65f423d96ee) (w 0x4740b8823f8952 0x5c64a5811d803a 0x3ac0d2811d03f5 0x2ddc65f411d823a)))) (q (q (q (w 0x5c41aa811d0952 0x141d2411d803a 0x27cc69b4171823a 0x47431b82730d6a) (w 0x1c142948598834b 0x1fbc31682b30d5a 0x1fa43bd852f12a2 0x4746a685ad034a)) (q (w 0x2f4a0b8c171182a 0xea45c5852d028e 0x12a44da835302da 0x7408e85ad0166) (w 0xf4409d40b382e2 0xea449b8ad8828f 0xac32a816b0c56 0xebc1df8c950a32))) (q (q (w 0x22dc1ef81470b5a 0x5c405984a90486 0x10220d2c11d003a 0x184c49b833f0476) (w 0x1dec651852f0c56 0x16b41d783bf034a 0x90c45b83df028e 0x4740b884a90166)) (q (w 0x158c5b140b3803a 0x63c32f417190aa 0x5b45c288bf0142 0xac0c4835502e2) (w 0xecc18e8b77081a 0x47405983550cbe 0x1ec43a280b3803a 0x2ddc3dc411d8166))))) (q (q (q (q (w 0x74059811d06aa 0x3ac09b81210167 0x2ddc1a0411d8166 0x2cc085811d06aa) (w 0x4764a580b3803a 0x474090c35502ed 0x76059801d0f82 0x2ce2ff84851095)) (q (w 0x476413874b0265 0xc0a099c01d1a69 0x33453686410852 0x170458b81b8819b) (w 0x37431580b50c26 0x2a41ac413785be 0xe6c12041718326 0x1ac420c80a914d2))) (q (q (w 0xb344be4177810a 0x20ba099c133003a 0x63e2388473086a 0x1ac40c787eb118d) (w 0x69609988cc831f 0x108451080850ba9 0x6aa0fdc9eb116e 0xe0a11dc7b30172)) (q (w 0x21f42f9827d83de 0xa0e13980b9119e 0xa16309861d0665 0x7f4249845f0c81) (w 0x18ac33582e10a66 0x10ac141803b050a 0x221c41187490852 0xd5c156823b0a2e)))) (q (q (q (w 0x7ec3b8821704e6 0x22643d980b910ca 0x7ee09981a50a82 0x2c9a093c203024d) (w 0x11e418388b719fe 0x16460389bf1202 0xaac52f420386aa 0x11e41de83f31102)) (q (w 0x7bc05480c7038a 0x317c1eb8c070b06 0x232c343865f00b2 0x13f40c984f714aa) (w 0x248a0e2c4ad06aa 0x301c5dc865b0b9e 0x221a11dc0590406 0x8ec28b828390de))) (q (q (w 0x7143b8821704e6 0x12b42a088cd10ca 0x3ac0fd889910b2 0x71609989790266) (w 0x243c3568a670d71 0xacc315862d0c3a 0x7e413f860683f7 0x26543c180270352)) (q (w 0x242c25182c303f6 0x155405c84611b26 0x1eca013c1cf0566 0x27ac43241a985ce) (w 0x9c3d941f98266 0x6a421088b703f2 0x4cc2a085550566 0x9c0b08858804f)))))) (q (q (q (q (q (w 0x4cc25688cd1b52 0x4cc44c84eb038a 0x4cc0e288ad004f 0x4cc01383388353) (w 0x7e65038c3a838b 0x2c419884ed0239 0x1a0c4ca862d016a 0x9cc65684a30e0a)) (q (w 0x15540fc8701042e 0x33c40d482b3038a 0x9c5018133004e 0x16b46d440278266) (w 0xb7208ec0270266 0x143b841a99176 0x25e4432854104e6 0x2e4055846e838b))) (q (q (w 0x1a1431a81af0cce 0x22142be85290662 0x18bc25a83650c3a 0x26540d483e50c56) (w 0x167c0e28683168e 0x15042aa88cd0566 0x4cc013848b023a 0x12441958362804f)) (q (w 0x4cc46840ab8926 0xf9a013c027023b 0x106451f41a98d2e 0x1a0d7c03b1126) (w 0x99a0e2cd5d02ce 0x7160b381c50446 0x197a0fcc9ad0055 0xaa11dcb190736)))) (q (q (q (w 0x317c015404b8096 0xe843f184aa84ff 0xa4e30f8297042a 0x19ac2238ae519dd) (w 0x11842f7886712b2 0x21421085e28587 0x16400581c5116e 0x216443287b31132)) (q (w 0x145c4b541c58b5a 0x142403842ef918a 0x8540c980830ada 0x3bc14b82990076) (w 0x18ac04288670c3a 0x6a2038c2dd04b2 0x1d2441c81fd0a62 0xc3c68d40839046))) (q (q (w 0x6a61ca839706a2 0x1b4421581411231 0x22e424a845d08be 0x1640d4839b0bda) (w 0x19ac17080830a2e 0x17c443388850c56 0x9cc4bc886510b2 0xb8410a827c8107)) (q (w 0x17cc041862b0ada 0x20e139886510ce 0x3b40a0c0851359 0x1c415682af0106) (w 0x2e44bc886510b2 0x33a038c77104e6 0x1c445b83cf138e 0x9c2a080eb1132))))) (q (q (q (q (w 0x69405c81330ee2 0x15040e287b30b5a 0x36a40998027034a 0x2a40b140718266) (w 0x9a40728d5c8107 0x80c4e388870ee2 0x19dc33585a1126e 0x16b444c823b0842)) (q (w 0x21944bc8441116e 0x1c4099854110b2 0x1c60998da9004e 0x16da067c525051d) (w 0x25e2072c0710b2a 0x9cc29141a9800a 0x150407281a90ee2 0x3ac067802b0f66))) (q (q (w 0x33e03881a50266 0x9620d4c03b01dd 0xec19a40838106 0x3b40548764838b) (w 0x71605481c483fb 0x80e12f80a90525 0x22dc3ec81c51551 0x18ac31688670406)) (q (w 0x3940028771195a 0x216443289790a82 0x69403882b3019e 0x28e2013c0270266) (w 0x1c62308c6b15a2 0x30da013c0270239 0x1672067c5c301d6 0x33a072c44914ea)))) (q (q (q (w 0x2344013810b0266 0x97414b40278266 0x9bc10082e0819f 0x4ce0b68bf6823b) (w 0x69622d83ef0f9d 0x5d657c8cb302e9 0x17bc30f8591019d 0x27c0548b4301de)) (q (w 0x3ac0d28175020a 0x213415984e509d6 0x1142c5802a813f 0xfac266809f0076) (w 0xea40098bba808b 0x56204fc16d12fe 0x34e2067c173027a 0x18a2082c49519de))) (q (q (w 0x94a09ec1070952 0x85c60080b1019e 0x56643081fc819f 0x130435884330ed5) (w 0x124443687dc82db 0x5dc131845b07ea 0x293404286b10832 0x6c43b6417587a6)) (q (w 0xc841df8aa682ef 0x1c0c2c789d70c92 0x3bc6a980a900ba 0x19dc33585a1126e) (w 0x13040bb83550476 0x1e3c3a088b706fe 0x69624581b1127e 0x69401d866902ed))))))))) (q (q (q (q (q (q (q (q (w 0xd8431c8b1682ef 0x125424883c30646 0x69644e8489080e 0x22dc08f85210772) (w 0x236424841c58916 0xefc4eb41fd913a 0x129414d853f0152 0x75e0158cbf03ae)) (q (w 0x5cc0e28bc303f9 0x1724498866b0372 0x2c142f88867110a 0x25c24584c115ba) (w 0x5de0bb8217116e 0x12bc08f864f1b2d 0x5de0bb803b0cd2 0x41a030c1b100c1))) (q (q (w 0x7f60bb81c58b6a 0x17240dc8b7703ad 0x17bc2f8861f0d16 0x75e1aa821715ba) (w 0x7f40eb803b0cd1 0x5de45b817700c2 0x47c0ebc2cd1b2d 0x5620bbc177047e)) (q (w 0x5661aa823b0842 0x25c0eb87a51702 0x22dc0bb87ab0eea 0x12bc3e541778362) (w 0x8e20fec1770d62 0x2a451f8b770126 0x287423b803b0736 0x7f41aa8d57137e)))) (q (q (q (w 0x5dc35884190632 0x12a40ba810683fb 0x5dc0fe8243031e 0x5cc0d241778362) (w 0x1724498866b0372 0x28c42f88867110a 0x63e10b809715ba 0x18640d2c9031a09)) (q (w 0x2c405a80cf0002 0x2d668987ec8003 0x28c42f88537111d 0x9dc04b8add113a) (w 0x32540438342819f 0x2a5c30d8d1883fb 0x228c2bf83a30d4a 0x308c3b342018916))) (q (q (w 0x2ca2101c1b102ee 0x33633e80cd0286 0x17431d82310da1 0x1d34414884d019a) (w 0x320426082030a32 0x325401585af0502 0x7f40d88767042e 0x28c2101c177182a)) (q (w 0x1ec100423180f6 0x16bc14082310076 0x1d9c10b8c950056 0x5dc60a81fd0362) (w 0x336c2cc407b8406 0x312c30f86ad056a 0x8060788a310bde 0x8041c2805d14d1))))) (q (q (q (q (w 0x1d34414884d019a 0x3054101807b0a32 0x16bc1408c810982 0x7f40d88767042e) (w 0x1464439405d82ee 0x122c02e807b995e 0x1760bb8d4d02ee 0x174066c5b519ed)) (q (w 0x215c510405d82ee 0x3ac0d8893f0efe 0x15ec42541778916 0x45544201901a) (w 0x102c01d874701ea 0x604b837f031e 0x42ae84210651 0x5dc10085150a36))) (q (q (w 0xdfc24581b1116e 0x5de0d5884a8003 0x694347418f8516 0xefc016853f0d92) (w 0xdfc2288a4d00a6 0x146c01586b10832 0x2474029833a834b 0x20420d5c6b113da)) (q (w 0x21d429d88130aaa 0x186430a85f30d16 0x2e9c541815104a6 0x2bf40d584f5159e) (w 0xac2d781a5010a 0x85c275818f0a36 0x2dbc00d84a5095e 0x13040d880010d62)))) (q (q (q (w 0x1eb2000c48b00ba 0xcdc3d385af0936 0x17400087ab0f36 0xbfc36f40018916) (w 0xefc48783af149e 0x11846778a510cd6 0x1dfc5ba85af0f22 0x1740d8876d127e)) (q (w 0x9437a401b8916 0x146c406884b19fe 0x122c075802b12fa 0x22d20c7c8b7012e) (w 0x168c0c183b909e6 0x63c2d786fd0916 0x17445b801b0362 0x60447c401b8002))) (q (q (w 0x1ac418c8b6f0952 0x4245805d0036 0x2dbc01286e08037 0x24cc19b84a909ce) (w 0x6c3d5879b0eea 0x17407581b10002 0x1a743f740018916 0x16bc17d83890fd2)) (q (w 0x455580b9182a 0xe24657401b80ba 0x2e400d85af05f6 0x353402e80011556) (w 0x600081fd0002 0x1e2c14581770f4d 0xac28d805d0362 0xd6c196881e8037)))))) (q (q (q (q (q (w 0x206a012c8b70126 0x5de015851b0d32 0x6e000805d0036 0x2e45b78217007d) (w 0x168c25789330fee 0x6062da8802807f 0x50c1af83e50575 0x27fc69283250962)) (q (w 0xf1c205822d005a 0xdfc04b81810172 0x72c2608025042e 0x18401f84eb0036) (w 0x45c0805d0002 0x1e04268876c8037 0x1bb413b808c804b 0x200c083881f0ffe))) (q (q (w 0x400d8025116e 0x962da81b100ba 0x945b784a90389 0x1e72012c01b0002) (w 0x174012893309a2 0x33200dc01b0002 0x33da000c01b0002 0x6bc079401b8fb6)) (q (w 0x346c23b83730152 0x341cd89871456 0x206c4a6865f009a 0xac4be851b06aa) (w 0x19dc619843c804b 0xfe51f84950172 0x1e72000c5b30001 0x48c40d404d87f2)))) (q (q (q (w 0xac00085b50a36 0x18630d81b880bb 0x174327844f095d 0x112c27784e0811b) (w 0xf1c03b83b91382 0x168c08387f70172 0x85c00188b7012e 0x200a079c1b10b4a)) (q (w 0xd146a041819a52 0x7a4289819309ee 0x83402981f30c12 0x6c42d28003116e) (w 0x19645ef418f8b5e 0x36c4232868f083a 0x123c09281111b5a 0x25c07585af031e))) (q (q (w 0xf1c01684b10172 0xdfc0e580f309d6 0x169410b8003116e 0xb40a1867b0362) (w 0x13040758181078e 0x72c1bf8003116e 0x13ac0d885a5042e 0x3ac0c0411181e6)) (q (w 0x44427584a503c2 0x3ac026821701e6 0x42d28003116e 0x1740e5837f0362) (w 0x1362da85b3011a 0x402ec12319ed 0x2062026c5b5009a 0x25744be407780ee))))) (q (q (q (q (w 0x234091813c811b 0x23602680010b66 0xac0bb851b1a4d 0x822079c04d0002) (w 0x1bf40838077021a 0x134000808d01e6 0x62da800100ba 0x25e2026c3f70731)) (q (w 0x16419a405d8002 0x2a405c88590f66 0x2162046c05d0002 0x25c0ac40f38976) (w 0x16cc2a080f3116e 0x6c4000877110b2 0x15041a582e881e7 0x1bd40d887710b66))) (q (q (w 0x1dc42d985410696 0x446000808d0362 0x216a091c14110b1 0x145c41f807118aa) (w 0x213402c8070827b 0x3b4433866b027a 0x16642c85af0246 0x221434a84c31149)) (q (w 0x1174230832300a6 0x29a407a85f108be 0x25c554843914d6 0x150402c88b7079e) (w 0x3cc3d981110b66 0x23442c88990ee2 0x219402e80010362 0x170c25f40538002)))) (q (q (q (w 0x14c00080eb021a 0x4e2029c0011132 0x233202ccc070202 0x62da800100a6) (w 0x1bd41b484c90069 0x2b3465240358a2e 0x39c02d896480a7 0x2e442e9405d86aa)) (q (w 0x15c47d407180b6 0xdcc463408d937a 0x47a075cc17069e 0x1cca079c0711b2e) (w 0x1cdc28b851b07fe 0x3ca07ac0010b66 0x1cca046c0f5011a 0x145c20c84210086))) (q (q (w 0x1cdc39e8d8b0d3a 0x16cc2d781ff0e76 0x3d604680010e5e 0x23cc45b8cff05ed) (w 0x2134230874d06fe 0x1df2080c80d1036 0x261c0c984f51a82 0x284c54b81ed068a)) (q (w 0x2f5c0098011116e 0x16c05480fb11e6 0x1ecc46688fd01ce 0x4362d785b310ca) (w 0x2ab4226821105d9 0x22c405088eb0452 0x40447984a90276 0x1304166802b0a36))))))) (q (q (q (q (q (q (w 0x2340d884eb021a 0x3cc2d785b301ea 0x40d880a301ea 0x251a079c859011b) (w 0x146467f40f58002 0x5740154101917a 0x1bea091cc950223 0x88412482370eb6)) (q (w 0x48c45b8101182a 0x6c407a85af1a9a 0x33dc07985b3011a 0x239c3f940f3811a) (w 0x404680f3128e 0x10840828d368203 0x2ce0598c31132e 0x263c55582811475))) (q (q (w 0x22dc0da80b30cd6 0x23407985af0202 0x2ce0468cf70b66 0x235a055c4290155) (w 0x3ce00080b3011a 0x4062eb8a9901f5 0x3cc0468859010e 0x4051408d8166)) (q (w 0x2360d8808d0167 0x1cca059c1b10165 0x145c175802b18b2 0x439b808d0a36) (w 0x27ec60383bc81e7 0x15c4a6410580b6 0x2b7c1ba89fa8247 0x4f61aa8cbf09ee)))) (q (q (q (w 0x1a72082c3550209 0x1e9c3d687ab08da 0x12b422781228283 0x48e07985af027a) (w 0x204437582771355 0x506658814082b3 0x57620c86b110dd 0x173c3d986af107d)) (q (w 0x1ab4335890f0cee 0x25bc35841818cda 0x8dc0ae85c70302 0x243c2b4418f8a2e) (w 0x171c30c866b02b2 0x63c45b87ff0366 0x2dcc28d802b00b6 0x20320acc2370282))) (q (q (w 0x564425884d1152 0x5b20a0c2370282 0x25dc45b81599076 0x5b646686c30756) (w 0x229438981810925 0x1da4375418196e6 0x2dcc66984231002 0x1c3437f82f6831f)) (q (w 0x156c0b98606834b 0x166c2828c0104a6 0x2ba404782950052 0x85c40986eb056e) (w 0x243c25b81a50ad2 0x1864311868f0d66 0x63c2e381b30cd6 0x85c0c08159116e))))) (q (q (q (q (w 0x145c015805b02da 0x5b65b9837f0a36 0xd9c018842d0c95 0x35c2318afb15d2) (w 0x17a433189030d56 0x19e41e286230c3a 0x203415b849f015e 0x1bd43688717109a)) (q (w 0x5b43d3882905a2 0x48c2d78b730282 0x4bc275837f0362 0xc604680f30256) (w 0x16bc09e81210959 0x24840ac40af9036 0xf1c44c851b116e 0x260c454849f103e))) (q (q (w 0x2bc40185af1042 0x1e7440d870f042e 0x234079812b0062 0x27ec015403186fe) (w 0x25f4327859e815f 0xc6018811f095e 0x1d6c54a40d781ea 0x8dc03d8c151146)) (q (w 0x16bc6a685b30502 0x35c09783a30256 0xc467b8031011a 0x1c6c6098a448063) (w 0x1ee35d86d90e26 0x2cdc13b85290bed 0x1ec41f886f0de2 0x2a44d2407b8a2e)))) (q (q (q (w 0x186c128803301af 0x19dc26284df0bd6 0x9dc15b8afb0bee 0x213465988731072) (w 0x20a437a86d10e2e 0x219402d85410e9a 0x229403d403390b2 0x150446680330a2e)) (q (w 0x12a428d83428067 0x173c67e854a80f7 0x13fc33b85530eb2 0xadc59b8afb092e) (w 0x213465988731096 0x12a403d87a70dea 0x26c41d1407b846e 0x4ac019807b0736))) (q (q (w 0x23400081ff025e 0xce2d985af0062 0x146c03dc6fd0055 0xcc40d889919ee) (w 0xce4bc80318062 0x47c01981d71a69 0x1732018c5b30062 0x1a2440940338736)) (q (w 0x5743ff408d8df6 0x32e06588fc81e7 0xaa07ac4dd135d 0x56c0154121841a) (w 0x4ae0cd802a8247 0xaa097c19f0055 0x5ac015414182ce 0x15602a802a82b7)))))) (q (q (q (q (q (w 0x6820aec1e70055 0x72c0d141678396 0x5a60b4802a82d7 0xaa027c04f0055) (w 0x16c015416d83c6 0x57e0af802a80b7 0xaa0b9c20b0055 0x284c0154181840e)) (q (w 0x66e4e8802a831f 0xaa0cfc1cb0a19 0x111401541a183e6 0x696494802a8347) (w 0xaa0d5c47b0055 0x2e6c01541af96d2 0x6d6597802a8367 0xaa0e2c7610055))) (q (q (w 0x254c01541d78c9a 0x79e5ea802a83c7 0xaa0f4ca910055 0x300c01541ed8d7e) (w 0x7f6622802a83e7 0x2f4a100ca630055 0x72c47c42038396 0x8260e58cbe840f)) (q (w 0xaa105c1cb1299 0x72c353420d9766 0x8866a4802a8423 0xaa118c5010055) (w 0x17c01541ad835a 0x8e65f1802a80bf 0xaa11fc99d0055 0xa7c01542439b0e)))) (q (q (q (w 0x9666a3802a84a7 0xaa12ecd9b0055 0x2e5c015425f929e 0x9f66d5802a84c7) (w 0xaa145c7990055 0x1fd4015428f987a 0xa66189802a8527 0xaa14dcc570055)) (q (w 0x65c01540d581aa 0xa7e36e802a832f 0xaa15ac6d30055 0x209401542b78976) (w 0xb36327802a8577 0xaa0eec1dd0055 0x19401542d18cc2 0xba60e588fe80cb))) (q (q (w 0xaa175c9cd0055 0x286401540d981b2 0xc06313802a85e3 0xaa003c0070055) (w 0xfec0154303959e 0xc2e58a802a860b 0xaa002c0050055 0x39c0154205840a)) (q (w 0xc364f5802a81cf 0x5da02ec05d0055 0x7c01541778396 0x960e58024803f) (w 0xaa038c0710055 0x11fc015404d809a 0x416082802a8397 0xaa142c2850055))))) (q (q (q (q (w 0xc45b402b8196 0x60008cfa8197 0x432187c9a71475 0x16c07d8013137e) (w 0x2234000803101fe 0x1c461d410d90b2 0x434000803101fe 0x6086811f0a42)) (q (w 0x20628d80811035 0x33601881250199 0xffc66c81250061 0x12a2000c0010b66) (w 0x332018c4a5194a 0x10a000c0b30002 0x2021c4190846 0x5444aa40018b6a))) (q (q (w 0x40138cfa8167 0x2ee05d8144819b 0x17403580150535 0x82408280af031e) (w 0x1762568a5706aa 0x22da057c00111a1 0x347c3098937006a 0xd5c16e80a90c56)) (q (w 0x21cc24a410584e6 0x3ec00a812919a2 0xb840f781e918f6 0xe2086c62b0cd6) (w 0x238c60080bd02aa 0xabc0868613050a 0x428b810505de 0x16c44c821704e6)))) (q (q (q (w 0xa0c41c4039911a 0x233444c87b30072 0x226201cc273019a 0x2bc01c80bd81a6) (w 0x21642a080cd00ba 0x10644f888b68073 0x1761398887138e 0x19ac23c83071655)) (q (w 0xd5411d8c07137e 0x24dc01a40d38842 0x1944352869b0c36 0x130c05286f4820b) (w 0x33fc069880d020a 0x17441c81a3116e 0x2bc13980391132 0x2bc05e80cd00b6))) (q (q (w 0x17602b80d28073 0x21642a0888d0071 0xcd201cc0010b6e 0x8ca052c05b0182) (w 0xd5419a804d0326 0xce5dc803301a7 0x153a082c5ad0071 0x8a46a080e907fa)) (q (w 0xd141b884f505a6 0x237c24185bb0326 0x22dc6b581af0732 0x4400986b703d2) (w 0x39c3d980a90136 0x4b405286a119f2 0x16c12588cd0002 0x82073c88d10b2)))))))) (q (q (q (q (q (q (w 0x1b343898ce108ce 0x26c2084021907e 0x8401a88b701d3 0x34c3d9802b0262) (w 0x18b4309861d126e 0x39c15e89b90c56 0x234442c837f00b6 0x13ac000888d119a)) (q (w 0x860668039020a 0x3fc01c80e70055 0x216406681050042 0x2941008c488057) (w 0x334010803910b2 0x2382010c02b015e 0x2234010402b80a2 0xd62d580218a82))) (q (q (w 0x118401cc70b01b9 0xacc28b87b3115e 0x40c6d3800111a2 0x234442c8cfb02c2) (w 0x12b401a80011132 0x14ac5464051919a 0xacc230870b0046 0x78a069c517107e)) (q (w 0x18ac042861d1792 0x35941598b4713e6 0x4f43d980d3109a 0x14444c88d110b2) (w 0x12b401a8001119a 0x41724051911a 0x2f605e80ae81cf 0x14601085b100a2)))) (q (q (q (w 0xc1c53083bf0459 0x22dc05480c707de 0xcd460389bf00b2 0x7fc42c88d3056e) (w 0x34c3ca405980a2 0x7fc6d480590f66 0xd446680af1132 0x73c406405180a2)) (q (w 0x223402840598a36 0x8da028c0210b62 0x16c052803308da 0x1bd413883168067) (w 0x34c0d180a5893a 0x36a415980330f66 0x226446688d110b2 0xce02880350002))) (q (q (w 0xca01ac3070469 0xce01085b1111a 0x2972028c0011a75 0x3fc1448815009e) (w 0x16c405e8032815f 0x9c417c40218042 0x1edc19787b48067 0x22d448a86b8817b)) (q (w 0x1c9404b80bc818f 0x9c40478190817b 0x208404686fb0cb6 0x23610b80010f8e) (w 0x1b8c6b784230cad 0x23604687ac81a7 0x2b740dc81d11691 0x18742f985c90c56))))) (q (q (q (q (w 0x27ca082c6230c42 0x21c2092c271011e 0x1012098c2dd124e 0x4f639d872f0842) (w 0x1cba0aac3550479 0xf344084191880a 0xffc01041a39006 0x1cbc3b78190835f)) (q (w 0x4010801d0496 0x2b120c8c0210222 0x271c451866b0ac2 0x305413984211632) (w 0x30417883a319ee 0x6bc125894b027a 0x3060008021003a 0xd5c2a2805501ad))) (q (q (w 0x9cc4e388c50e2e 0x4f40608cf7182a 0x92c6a688b71296 0x4010801d035e) (w 0x2a4142810c8183 0x9cc67b804f05e2 0xc240bc40d7982a 0xb8403c8651055e)) (q (w 0x18cc49b88851372 0x19dc335866f0ab2 0x35c1d18b191146 0x10844e3874d0fd2) (w 0x130467b8c1504e6 0x3040d1813d042e 0x6bc6a688b71296 0x92c0108001003a)))) (q (q (q (w 0x10844e3813480f3 0xf1c03c8cf7182a 0x22dc4a580c10346 0x1e60c88001035e) (w 0x24c000801d128d 0x1e401081110042 0xc3c4c88cac8183 0x55439685ad0e7a)) (q (w 0x1c944a3873b116e 0x4010801d0e46 0x353206bc0c100f2 0x1ec2086c02107fe) (w 0x4d63e0851907fe 0x151209ec12d0491 0x5e613987090ec6 0xb444dc819311dd))) (q (q (w 0x30540bc8519118a 0x85c45b83ff027a 0x1a0c2d68afe82f3 0x2fd20c8cc15016a) (w 0x146437a8561125a 0xffc60a8aab0322 0x4d40bc89b30496 0x401080d7021a)) (q (w 0x1e606088b700f2 0x7bc14a88ed05b5 0x3066b58c7b0326 0x35e0008d3b00f1) (w 0xacc1c3868d087d 0x16b439d873d061e 0x272c06581550e5a 0x251c392824b0e76)))))) (q (q (q (q (w 0x8400e872301ae 0x33da06bc0790002 0x4d6000810d833a 0x5e6010807907fe) (w 0x16b4140849903bd 0x4f660a813d1556 0xffc11b811703bd 0xffc0bc8119027a)) (q (w 0x3fc010800101ae 0x1a0a03cc0790196 0x281403c40d78802 0x43228078822f) (w 0x12541cd89b08233 0x3254318817f1206 0x206c000837b05c2 0x32540428710827b))) (q (q (w 0x4f403987170a8a 0x4010801d176a 0x46408b851b04e6 0x54426a407380f2) (w 0x238c20180310ca2 0x184c49b898f110a 0xe0209ec62b0c5e 0x8742fe814303a6)) (q (w 0x4f44dc82e1055a 0x85c26084eb078e 0x17464a413d84e6 0x1a0c426813d101a) (w 0x206c03988b719fe 0x9cc28d874d1052 0x8400e8079176a 0x2cb408c81170002)))) (q (q (q (w 0x24c64a401d80f2 0x213406b865480bb 0x146c02e88b70b5a 0x8403c824b04e6) (w 0x7408b82170002 0x7603c8b2d0232 0x1e402ec19d19b1 0x2392039c01d0002)) (q (w 0x18cc30d85cf039a 0x129410440d78566 0x1a4429e853b101a 0x16b4426884901ae) (w 0x45c10b851b192a 0x32c03c827300e6 0x1e45968119003a 0x1ce02b820a803b))) (q (q (w 0x1a4430e802900a5 0x27cc06b862b012a 0xa61598217168e 0xd0a029c1f10925) (w 0x1e600e80210952 0xbf40a484e907b9 0x4ec45883d50452 0x1ebc2548c950412)) (q (w 0x92c010801d00f2 0x1aac02982de803b 0x2ea029c62b0cd6 0x187414a8297032a) (w 0x54426d897e80f3 0xd6c01986ec812b 0x1e7410b80010f6e 0x67))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,1761313),(2,129207717257262),(3,833264898251276334),(4,9298167925029865488417),(5,118211393020046),(12,12215115830),(13,119860592787552),(14,136355213951031),(15,8523233532199884972078),(16,129208052826167),(17,37782916774043986778521632),(18,4685791281777462131975188688142367),(19,136352328269855),(20,11419263978793267636635787391606196980209850531872),(21,1013423726283374737),(22,19109802617489906538005272892369387551),(23,102816619053134),(24,916146661986501892092209881143),(25,554663030919726122602179330079),(26,113813010046991),(27,792727004046802990),(28,170160293405061113285312615736215647551514),(30,105560632729631),(31,4422015933090062143772702359674894),(32,7600878292668978028559),(33,1040445319886348313),(34,103679292538613051739979286886237274472051872540436482546269945887),(35,113809185431598),(37,9731956782),(38,932356184949768238),(39,87420906364974),(40,123157785853985),(41,308306420481840937629328893057121098478408033208909856),(42,10671480878),(44,65891069147782131935871007),(45,113810124955694),(46,123158187597857),(47,102816619036718),(48,130870463116266168224366623),(49,16711803063),(50,118210050646062),(51,117661637238967),(54,842273747042017394),(55,136902083854369),(56,8634008573884255952942),(57,71032472508611136915922991),(58,118210050277488),(59,128657893703713),(60,68623423748679870319884879050658086946),(61,1058472919917543470),(62,8670960626971792859293),(63,6899906535768945041562),(64,15032770593),(65,436958948710481234456654919306464085663766),(67,15235399794),(68,1058472919918108786),(70,623989487689348231628436725815),(72,11601353006101201503134279967886823547722038141069315061047313),(73,1058472921126330575),(74,1058472913676345383),(78,71281879755114352782148243267682295833),(79,1121525515335164018),(80,14161666199),(81,12214255646),(82,37222724627151689222149814345129189408),(83,11806681854848652394528),(85,4237620726065084971185638217811325865203277856),(86,1040432129304018990),(87,8265127738904060215329),(89,50474866843942231130456086),(90,1117005963258945614),(94,304929226118659872957430184508468146659360),(96,411039012307689548601446776878),(99,2535526531840143661293822783258655),(101,704545),(102,136354878406814),(103,2454456314850465771467085281697806),(104,34760011924706101771321366),(105,3894673288835616996470023290093600),(106,1058472918575620142),(108,779216205164716078),(109,1058472918306521134),(110,284745856294081232413839851546),(111,8486511185786645037089),(112,8338910223695779127410),(113,41875712459469587268632698490320511023),(114,7708172374925484602595248007774234),(115,123157785034785),(116,118211392823438),(117,8523382168583600185458),(121,1117015866782564441),(122,36574175471421784959795225),(123,67797768039999964398932169738355474454),(128,127008760922271),(129,539798076422293455961923518495),(130,6389268544919924868767938234286111),(131,15705309280),(132,105563720646689),(134,123159128309793),(135,5111707020012651614580096152895518),(136,127008022716462),(138,864776900026048537),(141,1135009922716500082),(142,11806425149669825126432),(143,15705055338),(144,106114751537198),(145,100616656707630),(146,309519769648685224554079191065),(147,4169401060404111015953),(149,129204227498030),(151,129205167022126),(152,215421214094086426220741001247),(153,127558852731063),(154,123159128260641),(155,86062534449152447851824828839845156601116689093091346),(156,14228750536),(160,12282290222),(161,194620672491619),(162,14905419600110310195234),(163,71032915284526946693070962),(165,309512515282083774287235506198),(167,12081004712),(170,1058472920723611694),(172,75264155648675650097758323),(173,15503515694),(174,96768433111086),(175,127004935774254),(176,1135036313882026191),(177,794823699591872109683300106262),(178,1058472919314014322),(179,102266125508655),(180,127005875298350),(181,128654404575279),(182,94019452526638),(183,127006882013353),(184,51687297549436662562676758),(185,97318121644078),(186,571994494771501847447356047391),(187,119854418624559),(189,981870488190722141),(190,4766829272729370187430001906024479),(192,97318390079534),(193,16913350780),(196,74961038587844394049863711),(197,127005874454574),(198,8302025743848803926161),(199,932356186828955694),(203,69823841746828046554710062),(204,102815948431406),(205,93469830922286),(206,12885696545),(207,8670987640872774352943),(208,1058459725644046382),(210,8634058125027579256878),(211,109412145684622),(212,1288108110657085466),(213,106114953125934),(214,8670987630975223283758),(216,1581239),(217,93469830946862),(218,11812552750),(221,46848273857044879218393120),(222,136904231338017),(224,837770146072125486),(226,8670987648019868377134),(227,864777997390716961),(228,623989487689375270816709279792),(229,129204227285038),(231,37782289463144991374442527),(235,118209782366254),(236,571990864525631769989467275296),(238,8523364141537484603438),(239,1687576),(240,19109802617489906722472713629464903711),(241,932332544376094766),(242,106115422855214),(243,101167351980078),(245,842268248410013742),(246,936862535235395630),(249,8375664084310824402990),(250,1058448728111824942),(251,765690009562390577),(252,118211392749614),(253,6510963002542203947807878729392159),(254,1117019716348993582),(255,10604134430),(257,8707921672960638025775),(258,129205569691694),(259,15234646063),(262,1121523315976249390),(263,1121523314097201198),(264,1053945129088532527),(268,1396198901304148006),(269,1121523315976560841),(271,11289920815357093109778),(272,127008761372718),(273,100617462112370),(274,102816485367922),(275,102816619585650),(277,100067639189619),(280,1058449279075696686),(283,1277980),(284,129205167063086),(286,127007486197806),(287,6899906540715874902062),(288,13960339607),(289,127007485935662),(290,74962071826276326244540623),(291,1058448727105191982),(294,1445686270402904102),(297,127008761258030),(298,170161290366645055612344402610657182367776),(299,1121499123901980838),(300,71032029719185079824547886),(301,123709286916303),(302,1058455326389551150),(303,8670811988390463815726),(304,9334894774494520754291),(305,127008761053230),(316,123709622509772),(317,1824007879146070043),(318,8634058125025700208686),(319,113811735838766),(320,1135043459364593779),(324,123158188392481),(325,6752305562130656182318),(327,1135036313881763886),(329,76170997641370311213563950),(332,623992811276126010016428933166),(333,113811265994798),(334,614080828111832955135581224991),(335,136351992184878),(338,1053944578527313966),(340,129205166858286),(344,29319845686888028321480733),(346,1117006518450847790),(348,123617277192009961460531234),(349,1049437680767713326),(351,1058472920455176306),(353,710642567847198789508945674266),(356,1139535512979595432),(358,127008761307182),(360,127005002817582),(364,52174531574135881825906638357912756270),(371,37783211944481459865616416),(372,86869069389854),(373,1121525514999652398),(377,123153624596544),(378,34231515423619814515075923824446013471),(379,156547503123621811077211596800599508926496),(381,1135026966690013277),(384,113262247952430),(385,1040437628204556334),(386,8264938577274283081761),(389,87971601760302),(390,968376186747904046),(397,36572035410388216220696601),(410,1058466322848104590),(419,102816485294234),(420,8458388797232750554108603306311706),(422,1032495794575179479080858001434),(429,8265123232001669980187),(430,15436316700),(436,11437526309087280939033),(438,121510666289355),(439,1067473522573025395),(443,136901748514988),(445,105562780344367),(446,589389831027239135962893374267281216110614),(454,571983611118188938019704406047),(457,1062978719843835950),(465,123159127916625),(468,1058472919313989746),(474,4560672553392917500976819464418758313734570015),(488,120410819158130),(492,14315123814493904920648),(493,136903762043084),(496,1058441029919817774),(504,1116979573369020446),(511,136354945687598),(517,284753715345052498620269723679),(518,9150643533479386071154),(520,118211392749710),(521,1058472920656568463),(535,106113476460577),(536,47524647472957889377966116950988480543),(539,981902929555538035),(541,123159866687693),(553,130306826453197),(574,710615365687965782955581202463),(576,100616052662414),(579,37783211994024354503131168),(590,123159664525401),(596,129208120270962),(597,15705358563),(598,15436898419),(599,15705333875),(604,69823841881953629843873951),(606,837705268711596087),(616,1058472921126355058),(617,8670987648570161209459),(625,13282160193960348811304),(627,8671010108833265868823),(628,136355079848104),(632,1008911880251637793),(641,1058472920589369458),(647,100616052662417),(648,85768416911393),(649,138554371571884),(654,76170997645882707940958322),(666,1670871199909281824),(670,13651113095329869389874),(673,134705409581170),(675,124808731189362),(680,1121524412870746278),(690,224307486441571),(691,1139547610090455154),(693,1121520564580032626),(695,1139534963089514610),(696,36574286084320138514333728),(697,1135041810500321395),(705,1067469673812541582),(706,1040434328931033134),(710,15704752156),(715,160949132097927575430135726094),(720,3547423),(721,15705260122),(722,12214255649),(733,105565264421008),(740,3449143),(743,3547451),(744,15348200029416728420384),(747,15503999127),(748,26599578080260235488075790),(755,4132363436726509944863),(763,309521583664748076135027572765),(766,3187043),(774,3219763),(777,3383607),(779,96723363430780763346690080),(781,3547447),(786,13872496542762679066649),(793,3547457),(795,15100985398),(799,12618009843415447429145),(800,1837523629186318408),(802,12885426223),(803,842273747646120104),(805,262473514573395310948597170186),(820,1058472920723611790),(824,114363102470286),(825,932341891298746414),(837,3416435),(854,3416445),(856,127008090284239),(871,8633940996796946661425),(882,1121523315238363340),(887,126457662898204),(891,1008923978100883568),(901,37783101264017565484982304),(908,1058448728715903022),(915,5050874654341218665820255070445594),(935,96716463893623736394522639),(938,1008911876157349921),(939,8671010157771130781742),(943,869297544567799922),(947,13825916982),(950,15704965174),(952,15436529718),(953,12214255663),(966,1040449724912812182),(976,1932094823784398922),(980,1017928977057505394),(983,129208120172658),(985,15436824666),(993,1017933926604423282),(1000,37783174906860529969782809),(1002,309514329630138468605683499040),(1004,299607786041985620508739362830),(1010,1917007),(1016,8043744286519219970071),(1020,1053965472469172313),(1022,1058473471284658290),(1023,136354475982937),(1027,539798076791228337436114542617),(1045,1013430326775996573),(1046,1040433780786192499),(1060,1134973634403524720),(1067,117659959279639),(1068,1884366),(1069,126453434687504),(1071,10551947455322220896270),(1073,846779546565165170),(1075,3383583),(1077,932351236409344145),(1082,10551947470165694996502),(1086,19647110820264355939172366),(1090,3449209),(1091,36574175444400737622622240),(1092,571996609764109550677863374870),(1094,1884207),(1096,1121511768487010418),(1100,15436873824),(1103,36574286124867380446691360),(1104,1008911880251736097),(1112,1017933376915914866),(1113,2398324453952106733582),(1115,1753174),(1118,963883576465236046),(1121,1040455773166665935),(1124,9298023808193931911324),(1128,15436611648),(1129,13892706350),(1130,19647073926779507122053142),(1133,12987471686730588627024),(1134,127558852591662),(1135,1013423728900579470),(1147,1044962122311065646),(1154,113648325319798655086886968),(1156,29319845686869884500394006),(1158,981902930159517811),(1159,3383643),(1160,1589821252104175642),(1161,2842939),(1163,4612122915974116933661),(1166,1040449725382910154),(1173,129206173704365),(1177,15704997946),(1179,3383639),(1180,309521584070549423609117614102),(1184,123155772473377),(1187,13825720350),(1189,13825998912),(1192,9298276019114752237646),(1196,3416411),(1197,842273747041992818),(1199,15704768542),(1206,6936818044912748806259),(1208,113262583087151),(1212,1917158),(1217,1135030266030686301),(1218,138554371612844),(1220,127007553347726),(1221,284755830743754298146871984154),(1222,842273197286178931),(1236,1117015859333111863),(1240,127007553347743),(1243,15200680102428179562528),(1245,27808651527870649867649046),(1246,113810192195734),(1257,11585073225236054728730),(1262,15705161775),(1266,136352328237113),(1267,113810661957786),(1271,1058469622188712090),(1274,981902930159788147),(1282,12482723887),(1291,1058460275534569670),(1303,123709756661965),(1307,4612122915974116999197),(1310,279803768576604364068803043350),(1315,8265069192108837552161),(1319,12765709902292852490266),(1321,9335061411529963667552),(1337,113810863341614),(1350,309514329630138468605683433504),(1351,9298217483321558515866),(1356,15503999119),(1364,10551929453568162258970),(1365,14631419994),(1389,129207784546474),(1390,10551929453568162258958),(1399,12349530255),(1400,8265006121920630620221),(1407,16913121404),(1432,8265069173412978876431),(1433,127008090284191),(1443,11806479192865622130720),(1444,11806479192865622065184),(1461,1139539913509134509),(1473,127558852665510),(1479,118210855952538),(1488,12987016787981905813536),(1492,299616551934913580619228512281),(1498,10603585566),(1503,136355079921832),(1509,1058472916629209118),(1525,124806650757288),(1532,1135036313881682090),(1535,1040418382992457758),(1544,85771571437601),(1547,8523382168583667310797),(1555,10738720922),(1556,96718677764131256539545629),(1563,1035914782559445025),(1565,15705358542),(1572,85771571175457),(1584,106115422740637),(1588,11437733493362508881970),(1597,96768164479022),(1599,9298086840439994327101),(1601,1916975),(1602,15436726319),(1604,1116998272918880313),(1607,16912449583),(1610,1687599),(1619,9298212975316300472413),(1621,123158188130337),(1626,8265123235304366096417),(1629,6641602578040792817697),(1634,96722588789153246367678496),(1636,15703859224),(1644,15033172015),(1652,126458871267424),(1653,138553901826172),(1654,136354878570616),(1655,12987070831177367224352),(1658,128655745876015),(1659,15034073184),(1661,15436333086),(1663,1117015867252408409),(1674,15705047104),(1675,79172353925153),(1678,113810125045910),(1681,12765561280206010277919),(1685,105563720744993),(1689,126457663193152),(1690,1917134),(1693,123158188507169),(1696,284753715308100463677694885914),(1702,13825949754),(1717,93469629595694),(1719,864791189852258327),(1720,1058448727910498350),(1728,96722736381093845670412320),(1733,9298167939323516395550),(1735,12618009843414642122777),(1736,113813212414094),(1738,126458870366255),(1746,1053962173465026702),(1748,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7205dc0731929 0x4944a540d78b56 0x88445b800103be 0x840b08d4d15fe) (w 0x14640e3411781ae 0x33dc08b80af148e 0x40b085130406 0x67c110411781ae)) (q (w 0x8408b835309a6 0x252c3e881de822f 0x3534088c111128e 0x35c08cc00115fe) (w 0x3254010801d0dca 0x4ee010801d0dca 0x4f61aa816709f5 0x1f820a4c1550041))) (q (q (w 0x4dc16c88290a32 0x274c137813f0162 0x44c0828131052a 0x2c6159821709d6) (w 0x2bc082c12503bd 0x35344a580b1128e 0x40a48cf715fe 0x22dc01080d70982)) (q (w 0x49609e8c948163 0x144c09d80b18162 0xd4c11e413b81ae 0x8209ec0210276) (w 0x4f405880d70232 0x85c159898a8163 0x2a457f8d4d1296 0xde460b83bf08ae)))) (q (q (q (w 0x2c41b7898508a6 0x129406b80210002 0x2c609d8353022e 0x305c64a4117824a) (w 0x2c408b836f130a 0x2c609d80d70042 0x14cc32082b905bd 0x124c20f841b074e)) (q (w 0x674230811d05ee 0x199448786330cd6 0x1e6c23083c70886 0x1e4c3d3879d0f5a) (w 0x13ac00087430f3e 0x45e06b80210982 0x8205ec0bd0f8d 0x7844094119859a))) (q (q (w 0x1c2c09b411d8e7a 0xed429f80f70796 0x9bc32d86770d22 0x1fc4098837d04d6) (w 0x2034402872d0e8e 0xacc10b824b116e 0x1cdc385853481ef 0x3dc06384610062)) (q (w 0x85c45b84c109d6 0x200a092c2b3094a 0x474092872f018e 0x85c45b84eb017a) (w 0x13d41688125894a 0x8406b80010232 0xdfc45b8345022e 0x244c14a41198162))))) (q (q (q (q (w 0x1c946c582b30886 0xf1c10b8d410172 0x1a3c6c587a0826f 0x13e42528031005a) (w 0x241e381370326 0x2610b84eb196a 0x16c07d80130ead 0x45c08c80ff0012)) (q (w 0x2c406b8001068a 0x2645b802106fe 0x24dc56e80350811 0x124c33b866b0b42) (w 0x26ec05b864b074e 0x8f2016c37f012e 0x8400e86e50012 0xe2004c0d70a26))) (q (q (w 0xbec17a81030172 0x33dc57f894b128e 0x35c6a680011556 0xd61ed8b328063) (w 0xd401cc105116d 0x35340188aff1296 0x2c4010801d0002 0x24086800901ae)) (q (w 0x12f409340098002 0x1eb43cd86c308c2 0x43c987a70f3a 0x4087872e806b) (w 0xec1cd803e816f 0x56448e80330832 0x74010824b0d62 0x3dc1da85648067)))) (q (q (q (w 0x201440988030e8e 0x24436b403f901a 0x31c3a98833109a 0x8340a7822f007e) (w 0xcc45b8125017a 0x13042758001016e 0xdfc00e85770042 0x68401a821706a2)) (q (w 0x24606b80b10012 0x61c2b9843b0b25 0x133c63d82130b76 0x68400084f70996) (w 0x16c2c18159031e 0x74048835105fe 0x8400480b101ae 0x2400081a10512))) (q (q (w 0xb740a8824c8013 0x13c0ef82710182 0x173c41482d88123 0x1f5454686770e16) (w 0xacc04883a30926 0x2aac67b8aff05f6 0x2bfa048c21703ba 0x24445b894b020a)) (q (w 0x13ac0008d4d0062 0x252a018c0d70042 0x43401840918002 0x2605880010012) (w 0x213440681cf0e6d 0x4502851b0f82 0x1e4029403181ae 0xa420f826b04de)))))) (q (q (q (q (q (w 0xacc10b82f70836 0x15c0ac402988c2 0x21344068029116e 0x146c3a688290f82) (w 0x466c8031140a 0x7401084c109d6 0x402e837f01ae 0x2c40048c950053)) (q (w 0xc601980b68013 0x1b940ee81a106a2 0x52406b801d0042 0x22da019c0010f26) (w 0x1ed4230803301a6 0x92c00087b70f8e 0xb2019c14901ae 0x45c20f841b068a))) (q (q (w 0x1c8c45b83c705ee 0x6040d086730dca 0x1eb43cd803508c2 0x1d0c3cf87a70f3a) (w 0x7401084c109d6 0x24095837f01ae 0xe3c018402d8292 0x1b9450b805b008e)) (q (w 0x74010831902b2 0xc6016814901ae 0x17f44dd841f07b1 0x50c05c840b012e) (w 0x204c08e873d078e 0xfa01ac2171066 0x85c063813104d6 0xf8201fc2b3116e)))) (q (q (q (w 0xd401f810f008e 0xcc45b80090982 0xc41bf802d09d6 0x401080d70292) (w 0x208401f872e806b 0x8426084eb006a 0xb4019814901ae 0x8640f140358062)) (q (w 0x37431580a90c26 0xacc0f781511692 0x16c04686731ad6 0x85c01888b7006a) (w 0x4ac0a48033005a 0x1912016c00901ae 0x9401440318002 0x2ed2012c021005a))) (q (q (w 0xb401480250176 0x2bfc64a8110804b 0x8406b80251a9a 0x252c57f80390002) (w 0x406b80251a9a 0xd54018823c804b 0x1cc5da402d8042 0x940aa802d0226)) (q (w 0x840aa8cd90042 0x251a019c091005b 0x33dc64a8113015e 0xb401280010066) (w 0x19940a88060805b 0x1c940238d23006e 0x11841e384f1060a 0x1edc3e387b504b2))))) (q (q (q (q (w 0x3fc06b80010f26 0x4ac01680250196 0x2cc01b40338012 0x1cbc023809706b6) (w 0x32c00084f1060a 0xacc16880e70256 0x39c10b87551042 0x84000812b0066)) (q (w 0xb4012800901ae 0x92004c02d0052 0x742d88009026a 0x146c010807b0013) (w 0xc403d40258f4e 0x323a014c0210012 0x9403d802900b2 0x7425485ab02c2))) (q (q (w 0x8400484eb17fe 0x2b6c0b88a8e804b 0x94c09c402986a6 0x51c57f82b30052) (w 0x946a6894b0952 0x16ac2758bff09ce 0x92c0108009003a 0x11f443a40298002)) (q (w 0xa400d8aab15fe 0x742d580011296 0x2ffc0128d4d09ce 0x3254010800909d6) (w 0x294406401b804a 0x2814322851b109a 0x58403d87af19b2 0x7425485ab0002)))) (q (q (q (w 0x3534012c0090042 0x7bc0dd80fc8053 0xb4413185d70326 0x252c57f82b300aa) (w 0x12a42d580010052 0x6c0048021003a 0x16c40128c95004a 0x404028801b803a)) (q (w 0x3fc00480210952 0x2600e85b10036 0x6e00085b1004d 0x345200ec00912f1) (w 0xb32010c0090002 0x740048d35095e 0xa60278288804b 0xb603b85151955))) (q (q (w 0x960048c830049 0x16c18c8d910dc9 0xbfc25c88c28063 0x24ca019c6e50d62) (w 0xffc69a40358012 0x740048c830012 0x16da01cc5ab006f 0xe40c1403f8002)) (q (w 0x52c2d140518012 0x3ac39a82710116 0x34d437280310de6 0xacc0418b468063) (w 0x219c38589b680a7 0x92c0008431194e 0x16628a82b30012 0x1fe4379827100a5))))))) (q (q (q (q (q (q (w 0x22dc01c809700b2 0x7402885150062 0x9401a80370042 0x14ac15840398012) (w 0xacc236870b0046 0x4a436788d48047 0xa94038808f02a2 0x16c011858d0de6)) (q (w 0xc445b803917fe 0xd401280010a2a 0x14400e8021006e 0x22da011c0091a6a) (w 0x201c021805302ea 0x9437a82710116 0x14400e8021006a 0x8601180091a6a))) (q (q (w 0x9602d815b0549 0x34d401180210e6e 0x24083801d0012 0xb2010c0091906) (w 0x8601080090002 0x744af80251a69 0x16c40048001004e 0x260048c830042)) (q (w 0x70200ec15b1705 0x2406680190132 0x8e00487708043 0x84000802703fd) (w 0x9fc1458a728043 0x8400c80990282 0x2400c40218012 0x1cbc1f881d8804b)))) (q (q (q (w 0x9c39b873b0e4a 0x2b2016c0210002 0xb402d80250132 0xb603180218042) (w 0x16ac01040238046 0xd60aa876c8063 0x118438581fb1691 0x1dfc01887910566)) (q (w 0x1e2c3c08721006a 0x2400087770eea 0x9401080630046 0x1db2010c02100c6) (w 0x24011802100f6 0xa42404021805a 0x169407f80011a76 0x6c010c0090042))) (q (q (w 0x8400280090146 0x842d883ff12f2 0x1dca010c88d0037 0x6a011c01b0012) (w 0x401387370a36 0xa441680208053 0x22401040298046 0x6a010c0230052)) (q (w 0x8a00dc0211906 0x3a200dc01b00c6 0x9c4a3402180ae 0x16ac011c01b0002) (w 0x1d9a014c03f004f 0x34ca016c01b0012 0xb400d800101b6 0x2a445e81628063))))) (q (q (q (q (w 0x22dc00f808501da 0x33143158867061a 0xe3455582b30a32 0x6c42c8d4d128e) (w 0x1fa40228132803f 0x2aac00f86f70036 0x251c67b8859071a 0xb40188aff1a9a)) (q (w 0x7e013801b0052 0xb42db809f10b1 0x6c0008027003e 0x6c69a801b192a) (w 0xb44168858803f 0x7a013c01f0036 0x6c42c4029804a 0xc602a80ac805b))) (q (q (w 0x79c1338223000d 0x7c0a0809900aa 0xc200fc0270052 0x6c64a40278132) (w 0x264185401f803e 0x9c0124029825a 0x7c2d8802d0046 0x34ec00fc01b192a)) (q (w 0x414440258002 0xa46244027803e 0xc607f850e8053 0x2400f85a50046) (w 0x62a013c027006b 0xd40138c950052 0x169400d8023005a 0x9200dc009003e)))) (q (q (q (w 0xa22011c01b0b62 0x242d280010062 0x7c00d80230b62 0x2668b87c08003) (w 0x6e62481150dc5 0x13200fc2910001 0x4097835511a6 0x32240be87fa8047)) (q (w 0xb5c3c580750e6e 0x8c42c40258002 0xa61128000804f 0x2016c2c10001) (w 0x4bc0004031858e 0xde0618000806b 0x201cc0c50001 0x2fc000403f8542))) (q (q (w 0x11616280008087 0x2028c2a30001 0xb3c0004053854e 0x7e00f821e80b3) (w 0x2030c2270001 0xb2c00040718332 0x1e63d4800080e7 0x203dc56b0001)) (q (w 0x35c40004083838a 0x2360f580008113 0x2048c6470001 0x218c000407f80fe) (w 0x28e4488000813f 0x2052c56f0001 0x294c00040ad83e6 0x2c66308000815f)))))) (q (q (q (q (q (w 0x2059c2110001 0x25b400040b792b6 0x2ee11880008173 0x205ec7190001) (w 0x17c00040bf835a 0x3061c9800080bf 0x2061c2390001 0x360400040c583ea)) (q (w 0x3360f28000818f 0x2069c23f0001 0xb24000402f805e 0x36e5b5800081af) (w 0x206ec2570001 0x98400040e7931a 0x3ae12e800081d3 0x207bc25f0001))) (q (q (w 0xa3c00040fd8ebe 0x41614980008207 0x2083c2990001 0x384000410d8aa2) (w 0x19e033800081c3 0x2087c2a90001 0x65c00040d581aa 0x44e1a380008223)) (q (w 0x208ac29f0001 0x19400041179056 0x4662c2800080cb 0x203ec07d0001) (w 0xddc000411d85d6 0x49e28e8000824b 0x2036c06d0001 0x46c000412b848e)))) (q (q (q (w 0x1d603a80008237 0x2097c3010001 0x66c0a7400182fa 0x25e2046c08d0263) (w 0x234c0054027804e 0x48c06e400b80ce 0x40c4bc4123851a 0x4d601a89788267)) (q (w 0x23608988d30119 0x104209bc859026a 0x3bc076803b010a 0x431588b710ce) (w 0x1dc44688273018e 0x2a408185af19f6 0x4d44bc84ad056a 0x234c0984001826e))) (q (q (w 0x3ca07ec0fd040a 0x9cc01288870a2e 0x3f415a877111a2 0x3692000c1350002) (w 0x25e2012ca7311a6 0x7e442b40018002 0x3f6014813081e7 0x37e06f8517038d)) (q (w 0x12b406f85af0265 0x72c07e80508263 0x22842788059008e 0x41406f40478b5e) (w 0x92023c04711a6 0x40988047004e 0x644c8859026a 0x6a420840258b56))))) (q (q (q (q (w 0x216c1ca40478586 0x293c39383450756 0x17bc48489590736 0x11c45b8aa9012e) (w 0x1dc46d487b308c2 0x23408780a919f6 0x40128027006a 0x4aa012c85912f2)) (q (w 0x3b407880a90076 0x40de8024808f 0x12b404140019132 0x29cc3098c68804b) (w 0x29c028862b042a 0x2c041408d84e6 0x25e0008027095a 0xdfc04180d70b6d))) (q (q (w 0x25c01780f7013e 0x40d88027006a 0x30ec0058000812f 0x4744bc4097812e) (w 0xa1c06e40a7895a 0x48c038816d029e 0x29e053809681bf 0x7da076c0710249)) (q (w 0x3bc16f80f18076 0x16841a6872d0f6a 0x2e8433b866d0c66 0x8dc05482ab1306) (w 0x2f404f806d0236 0xbc0d880350b56 0x174207bc05f00c2 0x2a415589830692)))) (q (q (q (w 0x3b405b809f00da 0x12ac2b38079077e 0xdfc030802701ee 0x25c053805f005e) (w 0x3c442f40798002 0xd3431685ef05be 0x46c11b80a90556 0x16ac05e809f00da)) (q (w 0x17e02f8061006a 0x17c25581d701c1 0x1e439788030f6e 0x29c03081b1004e) (w 0x6c469d8001012e 0x169c28940018002 0x2fc56d80c10176 0x12b44bc8039006a))) (q (q (w 0x1ac07d40278002 0x16bc0f6810f0426 0x2fe40e180eb018a 0x304012867300b6) (w 0x9c4bc84ad006a 0x69c0d240278002 0x154095405f80b6 0x401c897900c3)) (q (w 0x1b613980c680d7 0x72203cc5af11a1 0x1e44c181050892 0x16c01a804d068a) (w 0x19ac319806d121e 0x22dc21088db0cee 0x2a400c806b00ca 0x1840da81ef0086)))))))) (q (q (q (q (q (q (q (w 0xd408789bd056a 0x16c07581ed0736 0x23417940798002 0x112204bc595015e) (w 0x1edc17186330cca 0x20844c1810515e2 0x1e440189a9012e 0xad4026819b068a)) (q (w 0x2a400c806b00b6 0x1840da81ef0086 0x16a203cc0350002 0x2fac285892b06da) (w 0x35c02880290a86 0x1bbc2108916812f 0x33a46758d3319da 0x1540628097020a))) (q (q (w 0x6d40f780790106 0x22dc01a80610086 0x1ac013800100ca 0x25e01f88b080f3) (w 0x19400981e30956 0x1ac03c827d034a 0x1e461d8001004e 0x3fc02a80f8804f)) (q (w 0x17a03cc001004e 0x43c61d405f821e 0x304402780fb00be 0x3fc03580790086) (w 0x3ea03cc001004e 0x33a402fc05b00be 0x1ac01380ff00f2 0x22461d40278002)))) (q (q (q (w 0x400580550282 0x4c0d2400b804e 0x4e02d81e30256 0x400980611875) (w 0x24443d9402780d6 0xe6c2d589830926 0x3ac02681ed068a 0x2c4bc805b006a)) (q (w 0x9c02180a900d6 0x21c041404d8002 0x30ec026806b004a 0x30ea026c899009a) (w 0x9607f805f004a 0x6cc00880d91975 0x12ac03d88b1007e 0x304402780fb021e))) (q (q (w 0x1ac01280ff00ca 0x9c021800b009a 0x147c03b400b8002 0x2c3ef830b021e) (w 0x13407f806b00be 0x6fc0da40018002 0x96c33881388017 0x11c41e884548023)) (q (w 0x28bc4698010804b 0x45a008c001004a 0x6fc08381030a8e 0x16b4006815d0356) (w 0x4ac05e80bb0226 0x4461d8001006a 0x12b42d68102801b 0x962d680008023))))) (q (q (q (q (w 0x46000801112f1 0x9e3b8806d11a1 0xfe08780f3008d 0x394022846706b9) (w 0xd43d98da9004e 0x16ec16a40278556 0x1ab43158026808f 0xfc2f7886712b2)) (q (w 0xad401181370152 0x1b8a011c025006a 0x18dc18d81ab011a 0x30c02882150052) (w 0x4405480010046 0x33ec09b8035056a 0x2aa4020402392f2 0x8c42c402581de))) (q (q (w 0x5446f81088047 0x42da88d314e6 0x42200ac0350046 0xc40398beb02e6) (w 0x25e400a88588047 0x3200ac0010b62 0x3600880150072 0x16c07584a103d9)) (q (w 0x12ac04b827c804f 0x402f8013004e 0x34008801500ca 0x14000400d90b2) (w 0x242000c979001a 0x2006c1730302 0x4e69a801187fe 0xb340004015817a)))) (q (q (q (w 0xd469a8035095e 0xc601a8012804f 0x2c029403f81ce 0x29cc097400b8062) (w 0xa4005814f02be 0x4018803f002a 0x56008812e8017 0x84a014c2430001)) (q (w 0x6d42d780e902de 0x56c6b5800f01aa 0x13a201fc0010062 0x56c3c688dd02de) (w 0xb40d54041821e 0x14ea023c1bf008e 0x942f7868b0502 0x14410a8947116e))) (q (q (w 0x40c2528041008e 0x56c6b5800f007e 0x401b81b501aa 0x44018800b0152) (w 0x3340168bea804b 0x1642dd80b8805b 0x1f644a5403f8b5e 0xaac0228767128e)) (q (w 0xa04345853c8083 0x251c07785ef1556 0xfc0208051042a 0xec08a8413116e) (w 0x56c06481b51ad6 0x4008802501aa 0x4c018800b0152 0xbb4090842e8027)))))) (q (q (q (q (q (w 0x33408180ad005a 0x3fc00085af0606 0x16ec01180b8804b 0xdc04181b501aa) (w 0x9469580250002 0x4400980310016 0x2e00a80111a6a 0x14c0df80ad15dd)) (q (w 0x12bc044803502ba 0x4005816903fa 0x13c443e89468023 0x34c132800504d2) (w 0x3453980110152 0x574088803b03de 0x6c425780350112 0x2c0fe81690316))) (q (q (w 0x1f9401740058002 0x2c0fe80050952 0x6fc05c40058002 0x83c2d982130b76) (w 0x35ac0ae804b001e 0x14000802702b6 0x83c18e812e8017 0x2c0028071029e)) (q (w 0x2c09780290002 0x5c03485ba801b 0x234c14d89890142 0x3e097815b063a) (w 0x3405180010b66 0x2322005c00b000a 0x6c405e80bb00fe 0x12bc08688f6801b)))) (q (q (q (w 0x16ac091815d001a 0xa1c00380df016e 0x4002816901ba 0x234c4a3400d8016) (w 0x6c4037803b10fa 0x5740f782690316 0x1c00680a901be 0x5a400280dd050e)) (q (w 0xb42002c0010016 0x1e002800100e2 0x408c83ff025d 0x464002400b800a) (w 0x74097400d8002 0x400680070576 0x28a002c00500aa 0x342d98005001e))) (q (q (w 0x2234000c0010016 0x11840558cee800b 0x219c33585ef0d5a 0x22cc0e98250800f) (w 0x2005c08b04e2 0x146c000400d9906 0x1cda008c78b001f 0x3254000400f801e)) (q (w 0x2e00586f48027 0x16bc00ac6450001 0x4c0c48000802f 0x5e00b800f0b56) (w 0x200ec427019d 0xec41bd4023991e 0x1b9437a8a171166 0x963e080010632))))) (q (q (q (q (w 0x2b742f885c90015 0x1f0414e8025116e 0x464180010a36 0x7542f387c08017) (w 0x2c000851b03b6 0x512005c0050026 0x3bc13a826d04f6 0xb9c003889f036e)) (q (w 0x9144068461090e 0x24c358881b0832 0x212c3a6882909d6 0x22dc00e86f4800f) (w 0x146c4258849000e 0x320c01180010b66 0x2ea437a40078002 0x95200ec6b10832))) (q (q (w 0x118400e88b719fe 0x20342da88491036 0x146c3a6884b0cd2 0xdfc00084eb0b66) (w 0x2c003803b0046 0x320c00280170026 0x1e008800f0002 0x2e00380630025)) (q (w 0x4c049824513e9 0x22340038c830016 0x1c00980670002 0x2e0408000800f) (w 0x146c01e400f800e 0x3a003c0070002 0x45da80070b6a 0x8ac0a6816a800f)))) (q (q (q (w 0x39a007c0b301ce 0xe6426c84af09ea 0x4618e89e700ae 0x1bec37a8c290db1) (w 0x243200bc61704e2 0x27d4033401d8136 0x4600880068047 0x1c008802100cd)) (q (w 0xd1448884928023 0xc744d883990736 0x10c406817b00ae 0x206c00880a90072) (w 0x428d8c95111a 0x402e8011800e 0x26c5c784368043 0x22dc3ff80e2804b))) (q (q (w 0xa602480f8804f 0x47a013c5b3004d 0x6c4013402d8a42 0x2c44a040278b5e) (w 0x1c009886b0022 0xe401340318042 0x146c24e40278006 0x214288880301a2)) (q (w 0x2a406580ff137a 0x16bc01c80431306 0x4401880270006 0xe00080070042) (w 0x24e43e240118b5a 0x1b8c3e38d6f0f6a 0x16c4001402193ca 0x5e00b8636804f))))))) (q (q (q (q (q (w 0x944f782790829 0x26c000800f171e 0x15c2007c003000e 0x1fb405a895118fe) (w 0x4b4008852712e2 0x22dc0018001184e 0x1c01389e5001e 0x3e42508240801f)) (q (w 0x1c00780571a3a 0x347464a400f8006 0x4003800f0132 0x962da8002801f) (w 0x9400780ff0051 0x146c0044029800e 0xa4012800f0002 0xedc120802a8013))) (q (q (w 0x18bc4428904801f 0x22dc01080170a36 0x6c01c89e5003a 0x4011800f0086) (w 0x1c00480390006 0x16d401380110026 0x140c0c640038006 0xdc23a807d0f86)) (q (w 0x12a407f8d2b0212 0x30da003c00309a2 0x2542c040098a4a 0x24dc30d869b04a2) (w 0x22241838d8f0cb6 0x1d2007c4230952 0xc740b240118a36 0x12a405280db029e)))) (q (q (q (w 0x5e00980050006 0x1ef43e2815701e9 0x6e37187770f82 0x320a006c0170019) (w 0xc0098001057e 0x320c2548160802f 0x40018013001a 0x165c318874e801b)) (q (w 0x12744068271013a 0x5dc37a88290e9a 0x134400a87730a36 0x3442b80011796) (w 0x4c1bf802f002e 0x140008c830006 0x40038cf4801b 0x400d800d1a76))) (q (q (w 0x4c1bf802f0196 0x3469d85b10006 0x40038cc8802b 0x3400a810b1a76) (w 0x5400680010012 0x1e001800105d2 0x49c1b581290779 0x28dc4d881010e2e)) (q (w 0x206c426821b04e2 0x81c3e086f5093a 0x16ac2d8851b1906 0x1c00c80010066) (w 0xc009837f005e 0xea40c28bbe8013 0xc4d8831d0ffa 0x40048c83001b))))) (q (q (q (q (w 0x1e00280070026 0x2601c80570669 0x1fb44258a3d103d 0x1bb451e86f48027) (w 0x2cc42ec40158dce 0x222413b8307001e 0xc2548bcb0002 0x1e2c51e8780801f)) (q (w 0x4c00a800f0ef6 0x16d445b88570ffe 0x42d98bcb0f5e 0x3e00381b10006) (w 0x3212009c5b3000d 0x44ee8001001e 0x103419e8396801f 0x12a418e8a990ffa))) (q (q (w 0x464180030b66 0x16002800f000e 0x3e00180110001 0x14000800d1929) (w 0x2442c400d8026 0x183433f4009800a 0x157c19384e3003e 0x17dc1e4824f02a6)) (q (w 0x363c13b83690c4a 0x24dc442808f0c7e 0x1c4c41f88090c36 0x19ac33786f1107a) (w 0x1244292851b0cee 0x346ca80091306 0x3c2d788b70ffe 0x1405880010026)))) (q (w 0x401680070006 0x6400385b5000e 0x2c00381b1000a 0x70b6a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h67 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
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
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4123,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1200,Z2174,Z3498⟩,⟨(R Z484 u2 2),Z1413,Z2367,Z3799⟩,⟨Z778,(R u98 Z1740 98),Z2755,Z3943⟩,⟨(R u82 Z997 82),(R u55 Z1961 55),(R (R Z3096 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1262,Z2229,Z3593⟩,⟨(R (R Z561 u73 73) u76 76),Z1490,(R u128 Z2481 128),Z3861⟩,⟨Z794,Z1799,(R u63 (R u55 Z2821 55) 63),Z3964⟩,⟨(R (R Z1070 u69 69) u81 81),Z2019,(R u128 Z3215 128),Z4058⟩⟩,⟨⟨⟨Z309,(R Z4158 u120 120),Z309,Z309⟩,(R u82 Z1322 82),Z2283,Z3641⟩,⟨Z648,Z1527,Z2594,Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2946,Z3983⟩,⟨(R u82 Z1114 82),Z2065,Z3325,(R Z4075 u120 120)⟩⟩,⟨⟨Z379,(R (R Z1390 u95 95) u123 123),Z2332,Z3737⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2664,(R Z3924 u76 76)⟩,⟨(R u67 Z951 67),(R u34 Z1916 34),Z2989,Z4024⟩,⟨Z1161,(R u34 Z2122 34),Z3434,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4127,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1213,(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨Z515,Z1425,Z2380,Z3833⟩,⟨Z782,Z1751,Z2787,Z3949⟩,⟨(R u82 Z1008 82),(R u55 Z1974 55),Z3113,Z4045⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4145 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1282 u73 73) u81 81),Z2235,Z3613⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2525,Z3868⟩,⟨Z805,(R u34 Z1803 34),(R u55 Z2860 55),Z3969⟩,⟨(R u18 Z1077 18),Z2028,(R Z3228 u125 125),Z4062⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4162 u120 120),(R u67 Z331 67),(R u67 Z331 67)⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨(R (R Z666 u69 69) u73 73),Z1533,(R u55 Z2613 55),Z3908⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u82 Z1121 82),Z2077,Z3333,Z4079⟩⟩,⟨⟨Z398,Z1394,Z2341,Z3756⟩,⟨Z723,(R u128 Z1651 128),(R Z2699 u120 120),(R Z3929 u76 76)⟩,⟨Z961,Z1929,Z2994,Z4028⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2135 34),Z3456,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4131,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R Z1231 u120 120),(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨Z524,Z1447,(R (R Z2458 u47 47) u64 64),Z3841⟩,⟨Z786,Z1778,(R Z2801 u120 120),Z3954⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z3117,Z4049⟩⟩,⟨⟨⟨Z249,Z4149,Z249,Z249⟩,(R u18 Z1297 18),Z2250,Z3618⟩,⟨Z630,Z1503,(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨Z812,(R u34 Z1813 34),(R u55 Z2866 55),Z3973⟩,⟨(R u18 Z1087 18),Z2041,(R u128 (R u127 Z3296 127) 128),Z4067⟩⟩,⟨⟨⟨Z335,Z4166,Z335,Z335⟩,(R (R Z1366 u31 31) u59 59),Z2320,Z3691⟩,⟨Z685,Z1538,(R (R Z2641 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨Z917,Z1881,(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨Z1135,Z2096,Z3341,Z4091⟩⟩,⟨⟨Z403,Z1400,Z2356,Z3761⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2732,(R Z3934 u76 76)⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3015,Z4032⟩,⟨Z1184,(R u98 Z2151 98),Z3463,Z4114⟩⟩⟩,⟨⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1251,Z2223,Z3578⟩,⟨(R u67 Z555 67),(R (R Z1471 u31 31) u61 61),(R u128 Z2477 128),Z3854⟩,⟨Z790,Z1789,(R u63 (R u55 Z2814 55) 63),Z3958⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4154 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1306 18),Z2257,Z3633⟩,⟨Z634,Z1513,(R u98 (R u82 Z2577 82) 98),(R Z3895 u76 76)⟩,⟨(R Z828 u76 76),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1103 82),Z2052,Z3317,Z4071⟩⟩,⟨⟨(R u67 Z345 67),Z1375,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z700,Z1617,(R (R Z2646 u119 119) u123 123),(R Z3918 u76 76)⟩,⟨(R Z940 u3 3),(R (R Z1903 u69 69) u97 97),Z2969,Z4019⟩,⟨(R u55 Z1145 55),(R (R Z2115 u73 73) u97 97),Z3399,Z4099⟩⟩,⟨⟨(R u1 Z417 1),Z1406,Z2362,Z3765⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z3938 u76 76)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3087,Z4036⟩,⟨Z1192,(R u98 Z2160 98),Z3489,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4124,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1202,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1414,Z2368,Z3813⟩,⟨Z779,(R u98 Z1742 98),Z2767,Z3944⟩,⟨(R u82 Z998 82),(R u55 Z1964 55),(R Z3097 u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4141,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1265,Z2230,Z3595⟩,⟨Z587,(R (R Z1495 u95 95) u125 125),(R Z2483 u111 111),Z3863⟩,⟨Z795,(R u34 Z1800 34),(R u63 (R u55 Z2823 55) 63),Z3965⟩,⟨(R (R Z1072 u69 69) u81 81),Z2020,(R u128 Z3216 128),Z4059⟩⟩,⟨⟨⟨Z314,Z4159,Z314,Z314⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨Z654,Z1528,(R u55 Z2600 55),Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2947,Z3985⟩,⟨(R u82 Z1115 82),Z2067,Z3326,Z4076⟩⟩,⟨⟨Z395,(R Z1391 u123 123),Z2333,Z3739⟩,⟨Z719,(R Z1632 u64 64),Z2670,(R Z3925 u76 76)⟩,⟨Z952,(R u34 Z1917 34),Z2990,Z4025⟩,⟨Z1167,(R u34 Z2125 34),Z3437,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4128,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1214,Z2198,Z3553⟩,⟨Z518,Z1427,Z2435,Z3835⟩,⟨Z783,Z1763,Z2788,Z3950⟩,⟨(R u82 Z1009 82),(R u55 Z1977 55),(R u128 Z3114 128),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4146 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1285 u73 73) u81 81),Z2240,Z3614⟩,⟨Z621,Z1500,(R (R Z2537 u81 81) u97 97),Z3873⟩,⟨Z806,(R u34 Z1810 34),(R u55 Z2862 55),Z3970⟩,⟨(R u18 Z1081 18),Z2031,(R u128 (R u127 Z3291 127) 128),Z4063⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4163 u120 120),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1341,(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨(R (R Z669 u69 69) u73 73),Z1534,Z2623,Z3909⟩,⟨(R u82 Z909 82),Z1867,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨Z1129,Z2080,Z3335,Z4081⟩⟩,⟨⟨Z399,Z1395,Z2343,Z3758⟩,⟨Z724,(R u128 Z1652 128),Z2700,(R Z3930 u76 76)⟩,⟨(R u67 Z962 67),(R u98 Z1932 98),Z2995,Z4029⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),Z3458,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4132,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1234 u120 120),(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z525,Z1453,(R (R Z2459 u47 47) u64 64),Z3847⟩,⟨Z787,(R u67 Z1779 67),(R Z2805 u120 120),Z3955⟩,⟨Z1023,(R Z2006 u111 111),(R Z3121 u123 123),Z4050⟩⟩,⟨⟨⟨Z261,Z4151,Z261,Z261⟩,(R u18 Z1299 18),Z2252,Z3619⟩,⟨Z631,Z1504,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z818,(R u34 Z1815 34),(R u55 Z2869 55),Z3975⟩,⟨(R u18 Z1089 18),Z2042,(R u128 (R u127 Z3297 127) 128),Z4068⟩⟩,⟨⟨⟨Z336,Z4167,Z336,Z336⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨Z690,Z1548,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨Z922,Z1886,Z2965,Z4015⟩,⟨(R u55 Z1136 55),Z2102,Z3352,Z4093⟩⟩,⟨⟨Z405,Z1401,Z2357,Z3762⟩,⟨Z751,(R u34 (R u1 Z1668 1) 34),Z2736,(R Z3935 u76 76)⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3016,Z4033⟩,⟨Z1187,(R u98 Z2152 98),Z3465,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4137 u120 120),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1256,Z2224,Z3579⟩,⟨(R u67 Z556 67),(R (R Z1473 u31 31) u61 61),(R u128 Z2478 128),Z3858⟩,⟨Z791,(R u67 Z1790 67),(R u63 (R u55 Z2815 55) 63),Z3959⟩,⟨Z1053,Z2011,(R (R Z3200 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,(R u18 Z1308 18),(R Z2271 u76 76),Z3635⟩,⟨Z637,Z1515,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R Z829 u76 76),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨(R u82 Z1107 82),Z2055,Z3318,Z4072⟩⟩,⟨⟨Z346,Z1381,Z2329,Z3724⟩,⟨Z701,(R (R Z1628 u31 31) u64 64),Z2647,(R Z3919 u76 76)⟩,⟨Z948,(R (R Z1904 u69 69) u97 97),Z2972,Z4020⟩,⟨(R u55 Z1148 55),(R (R Z2116 u73 73) u97 97),Z3412,Z4103⟩⟩,⟨⟨(R u1 Z423 1),Z1407,Z2363,Z3773⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),(R Z3939 u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4038⟩,⟨Z1196,(R u98 Z2161 98),Z3491,(R Z4120 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4125,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1210,(R (R Z2193 u47 47) u59 59),Z3509⟩,⟨Z512,Z1421,Z2370,Z3816⟩,⟨Z780,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768,Z3945⟩,⟨(R u82 Z1000 82),(R u55 Z1968 55),(R u128 Z3109 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1268,Z2231,Z3596⟩,⟨Z588,(R (R Z1496 u95 95) u125 125),Z2488,Z3864⟩,⟨Z796,(R u34 Z1801 34),(R u63 (R u55 Z2824 55) 63),Z3966⟩,⟨(R (R Z1074 u69 69) u81 81),Z2021,(R u128 Z3217 128),Z4060⟩⟩,⟨⟨⟨Z320,Z4160,Z320,Z320⟩,(R u82 Z1325 82),(R Z2298 u47 47),Z3644⟩,⟨Z660,Z1529,(R u55 Z2601 55),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2948,Z3987⟩,⟨(R u82 Z1119 82),Z2070,Z3327,Z4077⟩⟩,⟨⟨Z396,(R (R Z1392 u95 95) u123 123),Z2337,Z3741⟩,⟨Z720,(R u128 Z1645 128),Z2681,(R Z3926 u76 76)⟩,⟨(R u67 Z953 67),(R u34 Z1922 34),Z2991,Z4026⟩,⟨(R Z1176 u95 95),(R u34 Z2128 34),Z3439,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4129 u120 120),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1216,Z2200,Z3555⟩,⟨Z519,Z1429,Z2446,Z3837⟩,⟨Z784,(R Z1769 u3 3),Z2789,Z3951⟩,⟨(R u82 Z1010 82),Z1985,(R u128 Z3115 128),Z4047⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1286 u73 73) u81 81),Z2241,Z3615⟩,⟨Z622,Z1501,(R (R Z2538 u81 81) u97 97),Z3874⟩,⟨Z807,(R u34 Z1811 34),(R u55 Z2863 55),Z3971⟩,⟨(R u18 Z1082 18),Z2034,(R u128 (R u127 Z3293 127) 128),Z4064⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4164 u120 120),(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1363 u31 31) u59 59),Z2307,Z3670⟩,⟨(R (R Z670 u69 69) u73 73),Z1535,Z2624,Z3912⟩,⟨(R u82 Z910 82),Z1875,(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨Z1130,Z2091,Z3337,Z4083⟩⟩,⟨⟨Z400,Z1398,Z2345,Z3759⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1653 u95 95),(R u55 Z2704 55),(R Z3931 u76 76)⟩,⟨(R u67 Z963 67),(R u98 Z1936 98),Z2997,(R Z4030 u120 120)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3460,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4134,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨Z788,Z1780,(R u63 (R u55 Z2808 55) 63),Z3956⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),Z3177,Z4051⟩⟩,⟨⟨⟨Z262,Z4152,Z262,Z262⟩,(R u18 Z1303 18),Z2254,Z3620⟩,⟨Z632,Z1509,(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨Z819,(R u98 Z1826 98),Z2912,Z3976⟩,⟨(R u18 Z1093 18),Z2044,(R u128 (R u127 Z3300 127) 128),Z4069⟩⟩,⟨⟨(R u67 Z343 67),Z1369,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z694,Z1552,(R Z2643 u119 119),Z3916⟩,⟨Z926,Z1892,Z2966,Z4017⟩,⟨(R u55 Z1139 55),(R (R Z2112 u73 73) u97 97),Z3385,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1403,Z2359,Z3763⟩,⟨Z752,(R u34 (R u1 Z1669 1) 34),Z2745,(R (R Z3936 u76 76) u120 120)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3017,Z4034⟩,⟨Z1190,(R u98 Z2154 98),Z3467,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4138,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1259,Z2226,Z3589⟩,⟨Z557,Z1479,Z2479,Z3859⟩,⟨Z792,(R u67 Z1791 67),(R u63 (R u55 Z2817 55) 63),Z3960⟩,⟨Z1058,Z2013,(R (R Z3201 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨Z302,Z4156,Z302,Z302⟩,(R u82 Z1316 82),(R Z2275 u76 76),Z3637⟩,⟨Z638,Z1516,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨(R u82 Z1109 82),(R Z2063 u120 120),Z3319,Z4073⟩⟩,⟨⟨Z353,(R Z1388 u95 95),Z2330,Z3733⟩,⟨Z705,(R (R Z1629 u31 31) u64 64),Z2652,(R Z3922 u76 76)⟩,⟨(R u67 Z949 67),Z1905,Z2977,Z4022⟩,⟨Z1156,Z2117,Z3417,Z4104⟩⟩,⟨⟨Z460,Z1411,Z2364,Z3774⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨(R u18 Z986 18),Z1955,(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨Z1197,(R u98 Z2163 98),Z3495,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4126,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1211,(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨Z513,Z1424,Z2376,Z3823⟩,⟨Z781,Z1746,Z2776,Z3946⟩,⟨(R u82 Z1007 82),(R u55 Z1970 55),(R u128 Z3110 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4143,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1274,Z2233,Z3604⟩,⟨Z590,(R (R Z1497 u95 95) u125 125),Z2511,Z3866⟩,⟨Z797,(R u34 Z1802 34),(R u63 (R u55 Z2826 55) 63),Z3967⟩,⟨Z1076,Z2025,(R u128 Z3218 128),(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4161,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3649⟩,⟨(R (R Z665 u69 69) u73 73),Z1532,(R u55 Z2606 55),Z3906⟩,⟨(R u82 Z906 82),Z1854,Z2958,Z3997⟩,⟨(R u82 Z1120 82),Z2076,Z3328,Z4078⟩⟩,⟨⟨Z397,(R (R Z1393 u95 95) u123 123),Z2339,Z3745⟩,⟨Z721,(R u128 Z1650 128),Z2682,(R Z3928 u76 76)⟩,⟨(R u67 Z960 67),(R u34 Z1924 34),Z2992,Z4027⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3452,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4130,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R Z1230 u120 120),Z2211,Z3560⟩,⟨Z522,(R Z1446 u76 76),(R (R Z2456 u47 47) u64 64),Z3840⟩,⟨Z785,Z1777,(R Z2800 u120 120),Z3952⟩,⟨(R u82 Z1011 82),Z1988,(R u128 Z3116 128),Z4048⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,Z1288,Z2242,Z3616⟩,⟨Z628,Z1502,(R (R Z2539 u81 81) u97 97),Z3875⟩,⟨Z811,(R u34 Z1812 34),(R u55 Z2865 55),Z3972⟩,⟨(R u18 Z1083 18),Z2039,(R u128 (R u127 Z3294 127) 128),Z4065⟩⟩,⟨⟨⟨Z334,Z4165,Z334,Z334⟩,(R (R Z1364 u31 31) u59 59),Z2309,Z3671⟩,⟨Z671,Z1536,Z2636,Z3913⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R Z2963 u125 125),Z4011⟩,⟨(R u55 Z1133 55),Z2093,Z3339,Z4085⟩⟩,⟨⟨Z401,Z1399,Z2351,Z3760⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u55 Z2712 55),(R Z3933 u76 76)⟩,⟨Z970,(R u98 Z1937 98),Z2998,Z4031⟩,⟨Z1182,(R u98 Z2148 98),Z3462,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4135,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3849⟩,⟨Z789,(R u67 Z1781 67),(R u63 (R u55 Z2811 55) 63),(R Z3957 u120 120)⟩,⟨Z1046,(R (R Z2009 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R u18 Z1305 18),Z2255,Z3632⟩,⟨Z633,Z1510,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R Z825 u76 76),(R u98 Z1827 98),Z2922,(R Z3977 u120 120)⟩,⟨(R u18 Z1094 18),Z2046,(R u128 (R Z3316 u120 120) 128),Z4070⟩⟩,⟨⟨(R u67 Z344 67),Z1370,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z695,Z1606,(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨Z935,(R (R Z1900 u69 69) u97 97),Z2968,Z4018⟩,⟨(R u55 Z1142 55),(R (R Z2114 u73 73) u97 97),Z3395,Z4097⟩⟩,⟨⟨(R u1 Z414 1),Z1404,Z2361,Z3764⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),Z3071,Z4035⟩,⟨Z1191,(R u98 Z2157 98),Z3488,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4139,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1260,Z2228,Z3591⟩,⟨(R u67 Z558 67),Z1481,(R u128 Z2480 128),Z3860⟩,⟨Z793,(R u67 Z1792 67),(R u63 (R u55 Z2820 55) 63),Z3963⟩,⟨Z1064,Z2016,(R u128 Z3214 128),Z4057⟩⟩,⟨⟨⟨Z308,Z4157,Z308,Z308⟩,(R u82 Z1319 82),Z2276,Z3639⟩,⟨Z647,Z1525,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1113 82),Z2064,Z3321,Z4074⟩⟩,⟨⟨Z377,(R (R Z1389 u95 95) u123 123),Z2331,Z3735⟩,⟨Z707,(R (R Z1630 u31 31) u64 64),Z2656,(R Z3923 u76 76)⟩,⟨Z950,(R u34 Z1910 34),Z2978,Z4023⟩,⟨Z1158,(R u34 Z2119 34),Z3432,Z4105⟩⟩,⟨⟨Z471,Z1412,Z2365,Z3794⟩,⟨Z777,(R u98 Z1739 98),Z2753,Z3941⟩,⟨Z995,Z1958,(R (R Z3094 u59 59) u64 64),Z4040⟩,⟨Z1199,Z2170,Z3496,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
