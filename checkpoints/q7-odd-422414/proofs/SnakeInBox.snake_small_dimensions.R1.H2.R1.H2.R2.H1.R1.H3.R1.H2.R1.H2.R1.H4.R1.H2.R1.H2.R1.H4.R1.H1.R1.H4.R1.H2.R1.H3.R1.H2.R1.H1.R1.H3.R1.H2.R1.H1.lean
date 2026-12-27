import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2049199 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1876131) (lf 286727) (lf 286727)) (lf 3825606697) (lf 1504246261309063238) (lf 942167)) (node (node (lf 43432789811215) (lf 133053792796736) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607889) (lf 14564384967) (lf 3359007)) (node (node (lf 118209782210711) (lf 131957099724906) (lf 118209782210711) (lf 118209782210711)) (lf 864792845495992488) (lf 1843359) (lf 3375457)) (node (lf 10671546511) (lf 1745101) (lf 129207784521898) (lf 12482723864))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 132505178595533) (lf 136905574121688)) (node (node (lf 7600842271574581174410) (lf 13825261646) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133603213598867) (lf 123709622509769) (lf 3457327)) (node (lf 50029725442067) (lf 1548349) (lf 15101305041) (lf 3244397)) (node (lf 53330676293661) (lf 4899528713) (lf 1135037413930598604) (lf 100066027552796))) (node (node (node (lf 1006739467) (lf 123157516910646) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417102) (lf 63228026200147) (lf 139104597409980)) (node (node (lf 3422740499) (lf 123159932829786) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 990912328639266970) (lf 3408193)) (node (lf 120409073868939) (lf 103916399665309) (lf 1876195) (lf 3187075)) (node (lf 352291) (lf 50033081278475) (lf 64329148424243) (lf 95668115193886))) (node (node (node (lf 13624369291) (lf 12483084346) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 14832804051) (lf 3293449)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 139103053766861) (lf 3359055)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 132506789159081) (lf 113259361976336)) (node (lf 1876149) (lf 7315529805) (lf 136905641320661) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 936862535504150670) (lf 712759)) (node (node (lf 25840603750407) (lf 14362001475) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 14430036119) (lf 3490079)) (node (node (lf 48929945346069) (lf 133057014022256) (lf 48929945346069) (lf 48929945346069)) (lf 33539064422427) (lf 1761487) (lf 3514795)) (node (lf 35736342749213) (lf 1630279) (lf 68726792478797) (lf 14630469656))) (node (node (node (lf 11208417415) (lf 11677777966) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 132506252353743) (lf 136904768684216)) (node (node (lf 82209907429036952849072140) (lf 136353267253326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825639475) (lf 136904298930377) (lf 3195187)) (node (lf 50029859659795) (lf 68723839311931) (lf 15101206689) (lf 3375473)) (node (lf 53330676293649) (lf 14027399367) (lf 1657386792527921200) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 128655075131446) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 102158438002440724053245970) (lf 3187075)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3547567)) (node (lf 8043618172539944263818) (lf 139101174472885) (lf 7047274595) (lf 3416479)) (node (lf 1400995) (lf 129207314784459) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 24740957921293) (lf 136351925076026) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446953) (lf 14564368533) (lf 3457297)) (node (node (lf 99516339626131) (lf 16107044965) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136281) (lf 139103322218701) (lf 3539279)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 1925227) (lf 15369109520)) (node (lf 88859811120682653817520134) (lf 14027432139) (lf 139104933028053) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 62127843434569) (lf 8121131097)) (node (node (lf 113809185431691) (lf 15704342595) (lf 113809185431691) (lf 113809185431691)) (lf 102816619602099) (lf 53332287348761) (lf 3227941)) (node (node (lf 84628054144109948558278664) (lf 138554706460786) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1414162721943142426) (lf 1843297) (lf 3211625)) (node (lf 53328528793625) (lf 56630151012359) (lf 110016824868412175078228012) (lf 15704342552))) (node (node (node (lf 13745036271623) (lf 136351119769646) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 132506252353737) (lf 1711436585662906428)) (node (node (lf 7674638247921714299016) (lf 14362124374) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074901) (lf 51133398212635) (lf 3359035)) (node (lf 85231410240267290920763402) (lf 35738221977629) (lf 1859683) (lf 3506545)) (node (lf 106113677893777) (lf 15638143177) (lf 132507057856689) (lf 10469818396))) (node (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (lf 96768768655502) (lf 133605092909203) (lf 3293443)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (lf 3825655831) (lf 68725718605853) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 1135012671898730676) (lf 6912794663) (lf 9663873040)) (node (lf 434211) (lf 129207314768011) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 112710479093899) (lf 117660629778496) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 1761367) (lf 3424537)) (node (node (lf 17044108140551) (lf 16643981413) (lf 17044108140551) (lf 17044108140551)) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3424599)) (node (lf 17044242358287) (lf 581699) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 100617059360903) (lf 14832771277) (lf 9150688575524852891828) (lf 13825064995)))) (node (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 62128917192781) (lf 8120901689)) (node (node (lf 113811198697611) (lf 119860592590926) (lf 113811198697611) (lf 113811198697611)) (lf 133602810945683) (lf 53332287234073) (lf 3162407)) (node (lf 17044376608779) (lf 103366643826858) (lf 1585320401323032608) (lf 3457387)) (node (lf 18143888220177) (lf 113263121064070) (lf 139104127639757) (lf 16912449560))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 8265082710607389065360) (lf 139104664527037)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 1558295504352788506) (lf 3277117)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 827491) (lf 3342709)) (node (lf 1008894837821505680) (lf 1663051) (lf 132506722107568) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 7852433491) (lf 3514795)) (node (node (lf 12013756563) (lf 128657893703776) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 53332555702301) (lf 3211591)) (node (lf 121508719730843) (lf 1581121) (lf 62129454243881) (lf 95667175669776)) (node (lf 1384611) (lf 6241755211) (lf 68727597867123) (lf 128653464518686))) (node (node (node (lf 1171471) (lf 15369502784) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 5839052823) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 16107044966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136902151184567) (lf 9298167940976811278492) (lf 3473755)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 129758144512202) (lf 10603446296)) (node (lf 1384489) (lf 14832738445) (lf 991335) (lf 14630469667))))) (node (node (node (node (node (lf 155659) (lf 835619) (lf 155659) (lf 155659)) (lf 7046897705) (lf 1504246261309063182) (lf 942135)) (node (node (lf 43433863553039) (lf 136352327729216) (lf 43433863553039) (lf 43433863553039)) (lf 864788446912512144) (lf 14564384919) (lf 3408159)) (node (node (lf 118209782145159) (lf 133056611369066) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424628740264) (lf 1794263) (lf 3408225)) (node (lf 1318945) (lf 1876173) (lf 1941613) (lf 12885426200))) (node (node (node (lf 10134610055) (lf 119858445107246) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 7600842271574581174406) (lf 128656685744206) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 6863008549520194945170) (lf 136904298930391) (lf 3506479)) (node (lf 32437539397643) (lf 35738222026805) (lf 15101304993) (lf 3309933)) (node (lf 35736342700049) (lf 5973352521) (lf 1135039063399366860) (lf 102265050841116))) (node (node (node (lf 2885787659) (lf 12214640694) (lf 2885787659) (lf 2885787659)) (lf 1360113478899384334) (lf 63228026216531) (lf 139104597278908)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 1810525) (lf 3473729)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 1908965) (lf 3219847)) (node (lf 417827) (lf 99739700883462732043010058) (lf 7718199347) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 16443416787) (lf 3244301)) (node (node (lf 29138736029715) (lf 835685) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 139103053766813) (lf 3408207)) (node (lf 8117288054694580748428) (lf 106115557171377) (lf 136904835670185) (lf 117657408552976)) (node (lf 125356406538402) (lf 5436448781) (lf 136905641320629) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 1712209) (lf 13798705061769037660214)) (node (node (lf 43432789794823) (lf 14630469699) (lf 43432789794823) (lf 43432789794823)) (lf 32439150206995) (lf 972895731106496662) (lf 3522847)) (node (node (lf 48932092846103) (lf 136355548954736) (lf 48932092846103) (lf 48932092846103)) (lf 1414163272303001642) (lf 1761439) (lf 3539297)) (node (lf 53328528793629) (lf 47834058006599) (lf 68726792478765) (lf 15033171992))) (node (node (node (lf 13355901063) (lf 128654538260526) (lf 13355901063) (lf 13355901063)) (lf 837765199679471754) (lf 132505178595473) (lf 2072701)) (node (node (lf 82209907429036952849072136) (lf 138552290541646) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 1008925627905638600) (lf 3277107)) (node (lf 32437673615371) (lf 68723570860085) (lf 123709890961569) (lf 3408241)) (node (lf 106113677910173) (lf 15638012103) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 133605092925651) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 131956025983066) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 53332555816989) (lf 3178821)) (node (lf 8043618172539877081226) (lf 139101174472861) (lf 7047274567) (lf 3506557)) (node (lf 1466531) (lf 129206375243915) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 9887797121270329483274) (lf 138550948364346) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62125695639569) (lf 16443482325) (lf 3522833)) (node (node (lf 116560313360530) (lf 16108003440) (lf 116560313360530) (lf 116560313360530)) (lf 35737953542169) (lf 123709890863261) (lf 3211601)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 59930564976683) (lf 9664512016)) (node (lf 100617059377319) (lf 14832738507) (lf 139104933028021) (lf 12483584058)))) (node (node (node (node (lf 89070240874630) (lf 16643981347) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 62128917192783) (lf 8121131065)) (node (node (lf 96216999387271) (lf 16241279043) (lf 96216999387271) (lf 96216999387271)) (lf 100617462112403) (lf 48934106505241) (lf 3260709)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399648939) (lf 53332555800657) (lf 3342697)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 16107044888))) (node (node (node (lf 9740205152083120300038) (lf 138550143057966) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4094009387) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 7674638256168252850316) (lf 15369683030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852236853) (lf 1558296054712647754) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 123705863938193) (lf 14564270217) (lf 132506990739664) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (lf 96218677297294) (lf 981902380739747986) (lf 3326211)) (node (node (lf 10403111059) (lf 15033213024) (lf 10403111059) (lf 10403111059)) (lf 3691307031) (lf 68725987057749) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 1135012671898730652) (lf 1908841) (lf 85771570872336)) (node (lf 368681) (lf 981897982156300426) (lf 1099011914909499570) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 119859653066816) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 5973401683) (lf 3522841)) (node (node (lf 30238650343447) (lf 16644874360) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719541) (lf 9298167940976811344076) (lf 3277145)) (node (lf 10551681742394114621454) (lf 614467) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 819750800968704162) (lf 15906513101) (lf 9298262528114529304756) (lf 13825761358)))) (node (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 62128917192777) (lf 136905641238745)) (node (node (lf 96217938911367) (lf 123159127523406) (lf 96217938911367) (lf 96217938911367)) (lf 102816619585683) (lf 66526963769369) (lf 3244331)) (node (lf 32437673631771) (lf 103366643826842) (lf 1585320401054597152) (lf 3506539)) (node (lf 35736342732825) (lf 117661167575174) (lf 139104396091597) (lf 86871887822876))) (node (node (node (lf 92368641532038) (lf 113261912113206) (lf 92368641532038) (lf 92368641532038)) (lf 7315234829) (lf 8855378520966094717072) (lf 139104664395965)) (node (node (lf 1543675923) (lf 133055269191766) (lf 1543675923) (lf 1543675923)) (lf 16443154611) (lf 14832853203) (lf 3326269)) (node (lf 102815008776339) (lf 106115557187765) (lf 860261) (lf 3252619)) (node (lf 1008911880453079196) (lf 50033081294923) (lf 1085497268139327664) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 7852466261) (lf 3547567)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 68725987057693) (lf 3375433)) (node (lf 121506840682645) (lf 1441187618913452080) (lf 108807751456828358694338600) (lf 100065222246416)) (node (lf 1482915) (lf 7315497035) (lf 68727597867061) (lf 131951999451166))) (node (node (node (lf 17043571204107) (lf 12885737536) (lf 17043571204107) (lf 17043571204107)) (lf 106114751733905) (lf 12617969311018801217558) (lf 3391773)) (node (node (lf 100615985488019) (lf 16241279078) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 1843419) (lf 3490139)) (node (lf 1288046537603203086) (lf 1679561) (lf 129758144512170) (lf 1335320)) (node (lf 3825541159) (lf 15906480269) (lf 991319) (lf 14631067738))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 1504246261309030414) (lf 843863)) (node (node (lf 25840603750411) (lf 138551351017536) (lf 25840603750411) (lf 25840603750411)) (lf 1080969475564880040) (lf 14430134471) (lf 3440927)) (node (node (lf 819742003734659206) (lf 136355146301546) (lf 819742003734659206) (lf 819742003734659206)) (lf 1116998273120764072) (lf 1794255) (lf 3473761)) (node (lf 18144022470681) (lf 1876181) (lf 68727060930667) (lf 13825064984))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 132505178595529) (lf 136905573990584)) (node (node (lf 7600842271574514024582) (lf 131955220676686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8929061900174174208146) (lf 136903762043081) (lf 3522863)) (node (lf 50031738724379) (lf 35738222026797) (lf 15101272273) (lf 3342701)) (node (lf 53328528744465) (lf 7047159881) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 1812062219) (lf 15369420854) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 50033618214931) (lf 139104060407996)) (node (node (lf 3422773267) (lf 15369715802) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 53332555817045) (lf 3506497)) (node (lf 8043492070650799079562) (lf 139100906021021) (lf 1941733) (lf 3375485)) (node (lf 811043) (lf 99740291179273090748661770) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 14832836821) (lf 3293453)) (node (node (lf 29139004497941) (lf 1876070) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 139103322218709) (lf 3457359)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 1080992018976014504) (lf 119856431841296)) (node (lf 1368103) (lf 7315628109) (lf 139104664576213) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 53331750412365) (lf 2039929)) (node (node (lf 43433863667727) (lf 15033172035) (lf 43433863667727) (lf 43433863667727)) (lf 63225475784723) (lf 1777753) (lf 3178789)) (node (node (lf 31337759285257) (lf 138554572243056) (lf 31337759285257) (lf 31337759285257)) (lf 1414163272303001626) (lf 1695903) (lf 3342691)) (node (lf 18144022437905) (lf 56630151028807) (lf 68727060930605) (lf 1875992))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (lf 1053937981793255562) (lf 132506252353741) (lf 1711436585663037532)) (node (node (lf 6493974569610265067656) (lf 119861129461846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094107701) (lf 1117015867454554312) (lf 3326259)) (node (lf 50029859659787) (lf 68723570860077) (lf 123709622460577) (lf 3457393)) (node (lf 106113677910161) (lf 14564335817) (lf 1657386792259289136) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 133605361361107) (lf 3227907)) (node (node (lf 10134659219) (lf 133055537627226) (lf 10134659219) (lf 10134659219)) (lf 3825655859) (lf 68725718605909) (lf 3195205)) (node (lf 1286173) (lf 139100905971869) (lf 7047274535) (lf 3539325)) (node (lf 1859747) (lf 129207314800843) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 9887797121271134789642) (lf 12885450816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446929) (lf 14832803989) (lf 3424531)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 139103322218653) (lf 3162451)) (node (lf 1302559) (lf 106115489988768) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 96218610196615) (lf 15906480331) (lf 136905641074869) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 53331750412305) (lf 8121032793)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 133602945179827) (lf 66526426882073) (lf 3309861)) (node (lf 84628054252200188107194376) (lf 103916399648923) (lf 1585320401323098192) (lf 3359083)) (node (lf 53328528793617) (lf 113812943986823) (lf 139104396091627) (lf 16241279000))) (node (node (node (lf 92918464454791) (lf 102266795671606) (lf 92918464454791) (lf 92918464454791)) (lf 3020251149) (lf 132506252353681) (lf 14020088509751603462204)) (node (node (lf 7674638256168252850312) (lf 14362132566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622771) (lf 1558296054712647706) (lf 3506491)) (node (lf 102814874558611) (lf 68723839311917) (lf 128658163130530) (lf 3178869)) (node (lf 123708011454621) (lf 15638012041) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 12482797626) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 1744981) (lf 3350935)) (node (node (lf 12013723795) (lf 15369764960) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 53332555767837) (lf 3342661)) (node (lf 103914654638235) (lf 1135011022429913244) (lf 66528037642343) (lf 86871082516496)) (node (lf 434221) (lf 1053962173263995018) (lf 133605831098546) (lf 15369224222))) (node (node (node (lf 112159850864778) (lf 123158187999296) (lf 112159850864778) (lf 112159850864778)) (lf 106114751783057) (lf 5973401623) (lf 3244315)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 8265136760400524181660) (lf 3359067)) (node (lf 1288047087694594070) (lf 680003) (lf 130307900334283) (lf 138548129792016)) (node (lf 783718705347707014) (lf 14027432077) (lf 9298276040562678857908) (lf 14362001443)))) (node (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 62128917192721) (lf 136905641238713)) (node (node (lf 113811198697607) (lf 13825253454) (lf 113811198697607) (lf 113811198697607)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3359023)) (node (lf 50029859676187) (lf 103366643761306) (lf 12986944727638820388896) (lf 3539307)) (node (lf 53328528777241) (lf 117661570228358) (lf 1135039063399416036) (lf 10940022812))) (node (node (node (lf 109962438189190) (lf 117659958689846) (lf 109962438189190) (lf 109962438189190)) (lf 1433647) (lf 1728595) (lf 139104127525053)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 121510733373595) (lf 3350935)) (node (lf 102815008776331) (lf 106115557187741) (lf 893029) (lf 3277175)) (node (lf 1008911880453079184) (lf 58829174317131) (lf 1990771) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 7852433429) (lf 3383707)) (node (node (lf 14161436819) (lf 133055940280416) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 139103322218715) (lf 3162443)) (node (lf 103914654638221) (lf 1441187618913452064) (lf 136905372803273) (lf 102264245534736)) (node (lf 1482921) (lf 5167996941) (lf 112434528969722038816768052) (lf 133051511095326))) (node (node (node (lf 43431850270727) (lf 128655746220096) (lf 43431850270727) (lf 43431850270727)) (lf 132504104607913) (lf 14564384979) (lf 3490077)) (node (node (lf 118209782145171) (lf 16643981414) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184565) (lf 1843415) (lf 3539291)) (node (lf 10805829783) (lf 1745097) (lf 129758144315562) (lf 11677319192)) (node (lf 2751782921) (lf 8707854109071898132620) (lf 991287) (lf 15033172003))))) (node (node (node (node (node (lf 1138823) (lf 15704342563) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 1504245711217672206) (lf 843831)) (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 1080961229026295952) (lf 14430134423) (lf 3473695)) (node (node (lf 963857191810515078) (lf 138554169589866) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531963) (lf 1794207) (lf 3490145)) (node (lf 18144022470673) (lf 125358554317000) (lf 62129722712141) (lf 14362001432))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 114912858284177) (lf 1121530463204868280)) (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 136904298930389) (lf 3162419)) (node (lf 32437673615379) (lf 35738222026781) (lf 15101272225) (lf 3285391)) (node (lf 53330676293657) (lf 99135754527527676485877768) (lf 1657386792527921232) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 12214648886) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 63228026183699) (lf 3162371)) (node (node (lf 5570256915) (lf 14630568026) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 53332555817037) (lf 3522881)) (node (lf 8043618172539944263826) (lf 106115557138589) (lf 2007269) (lf 3391869)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 134706483716275) (lf 105563719991326))) (node (node (node (lf 15944059559947) (lf 133053390143546) (lf 15944059559947) (lf 15944059559947)) (lf 35737416572945) (lf 16443449557) (lf 3375377)) (node (node (lf 46731190542357) (lf 15705350250) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023607) (lf 123709890928797) (lf 3490127)) (node (lf 8117414157133615939724) (lf 106115288670369) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 56628540203047) (lf 7315496973) (lf 139104664576181) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16241279011) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 53331750412361) (lf 8121131113)) (node (node (lf 96216999387275) (lf 835651) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3195173)) (node (node (lf 48932092846089) (lf 136355683172466) (lf 48932092846089) (lf 48932092846089)) (lf 1414163272302936090) (lf 1008926177661403294) (lf 3178857)) (node (lf 35736342749209) (lf 56630687948871) (lf 110016382146554406048989228) (lf 835608))) (node (node (node (lf 7305658333200028598407) (lf 133052584837166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944578863022218) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 1794139) (lf 3211577)) (node (lf 50031738740763) (lf 68723570860061) (lf 1013430876934635680) (lf 3482023)) (node (lf 123708011454623) (lf 15638077641) (lf 132507057856721) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 133605361377491) (lf 3260675)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 3825655847) (lf 68725718605901) (lf 3227973)) (node (lf 51131384569883) (lf 864795044787683484) (lf 6913024071) (lf 3383707)) (node (lf 368675) (lf 129206509461643) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 86321394720907) (lf 113262583201856) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783081) (lf 16443416725) (lf 3277079)) (node (node (lf 17044108140563) (lf 16242221170) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023577) (lf 139103053717661) (lf 3277139)) (node (lf 18144022454287) (lf 106115221553312) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 100616656707719) (lf 13758980237) (lf 9298276040563618513076) (lf 12886237248)))) (node (node (node (node (lf 1543626759) (lf 16912769148) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 62127843434513) (lf 8121032761)) (node (node (lf 96217938911371) (lf 117661569302606) (lf 96217938911371) (lf 96217938911371)) (lf 133603213615283) (lf 53332287332377) (lf 3326245)) (node (lf 1269787) (lf 102816351084699) (lf 1585320401323098144) (lf 3391851)) (node (lf 53330676293663) (lf 118210990497927) (lf 132507057873101) (lf 16643981336))) (node (node (node (lf 110512261111943) (lf 105565330604086) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 8855446076609906966728) (lf 139104664527069)) (node (node (lf 7674638256168252833928) (lf 128657222615126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 1558296054712582170) (lf 3522875)) (node (lf 102814874558603) (lf 68723839311901) (lf 133056209641634) (lf 3309941)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 132506990543024) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 5973385299) (lf 3482023)) (node (node (lf 14161207443) (lf 15033221216) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 68725987057741) (lf 3162439)) (node (lf 121506840682651) (lf 1135012671898681500) (lf 62129454243913) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 1679437) (lf 2007157) (lf 10604036126))) (node (node (node (lf 112160656171146) (lf 12885729344) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607919) (lf 5839151127) (lf 3277083)) (node (node (lf 47830836371475) (lf 15704342630) (lf 47830836371475) (lf 47830836371475)) (lf 106115288719529) (lf 9298167940976811344028) (lf 3391835)) (node (lf 1288047087694594062) (lf 811075) (lf 130307900334251) (lf 10469212184)) (node (lf 819747502366670982) (lf 15906611405) (lf 991347) (lf 14362632278)))) (node (node (node (node (lf 10134560903) (lf 113261375242286) (lf 10134560903) (lf 10134560903)) (lf 90068884478223274941366282) (lf 101553901283135817486237712) (lf 136905641107641)) (node (node (lf 7600770206283894702214) (lf 15369617486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133602945163411) (lf 136903762043093) (lf 3408175)) (node (lf 32437539397651) (lf 102816283967642) (lf 15101305049) (lf 3178861)) (node (lf 53328528777233) (lf 1646665) (lf 1080994218402152652) (lf 95667980976156))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 50033618231379) (lf 139104597410012)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 14698569931) (lf 3375425)) (node (lf 120409073868947) (lf 139101174472891) (lf 958565) (lf 3449251)) (node (lf 319523) (lf 58829979639883) (lf 7852679251) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 14564368595) (lf 3178761)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 101167352037526) (lf 139103053766869) (lf 3342667)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 136905372803241) (lf 105562780467216)) (node (lf 1876137) (lf 6241787981) (lf 139104933028083) (lf 136350046027806))) (node (node (node (lf 25840603766799) (lf 131954281152576) (lf 25840603766799) (lf 25840603766799)) (lf 132503030800529) (lf 119311441748119) (lf 3522845)) (node (node (lf 100615985488007) (lf 16912449638) (lf 100615985488007) (lf 100615985488007)) (lf 136902151184553) (lf 1843407) (lf 3318163)) (node (lf 10671579287) (lf 1876169) (lf 1062978719843958954) (lf 12214255640)) (node (lf 7046766631) (lf 1695823) (lf 942183) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24563b3825f1049 0x207248bc53d0b21 0x1d7a48cc25f04da 0x246648c875904ba) (w 0xe1a48dc4130801 0x181445e491d875a 0x2486303884e923f 0x1afc491c74f0d01)) (q (w 0x237a493c175124b 0x1e3a494c8d70aaa 0x1d3c35f492b8936 0x236c24d8792925b) (w 0x4bc0ba492f9216 0x1f7c43481971263 0x17e446f4933919e 0x1b1a49bc8d7126b))) (q (q (w 0x24ac46b46c78cb6 0x1964362492b91fa 0xc6a49cc68906c2 0x1d3c34e493b822e) (w 0x242c2fc88f8927b 0x25060cb851a927f 0x5e44a1c9230e01 0x24862fc8920928b)) (q (w 0x211a4a3c5f90fbd 0x248649088fd0bfa 0x1c044a4c74f0d61 0x23e420e876a9297) (w 0x253e10382dc929b 0x24b434e495185c2 0x254e24d8786925b 0x1e424aac2e305b9)))) (q (q (q (w 0xfa448e49578936 0x256e2fc88f692b3 0xe1a4aec74f0e51 0x1e42211c423084e) (w 0x196c345442785de 0x1b3c39d872092bf 0x94a2c8c3790b22 0x86c18e46cf844a)) (q (w 0x258e49e872892c3 0xd8224ac4950f15 0x132c3da496584ba 0x1cbc34349679196) (w 0x17e443449698d42 0x17ec485496b90c2 0x25be2fd88de92db 0x21824b8c0ed05b9))) (q (q (w 0x69428d49738c0a 0x17ec45a4975883a 0x247c47e49778bf2 0x4bc0bb491f92ee) (w 0x213a4bdc19712f3 0x20f24bec5fb0c12 0x25f64be88bd0bfa 0x1f144bfc21d0481)) (q (w 0x64c3b349818f82 0xa840094983832e 0x17e446349858396 0x1a343a086a6930f) (w 0x17d2353c1d7051e 0x8401e49898582 0xe6421083869317 0x1742be498d8752))))) (q (q (q (q (w 0x25a40bb498f849e 0x5dc190893a9323 0x195c35f868706ba 0x1a7634e86a10cba) (w 0x264e0c880f302f1 0x1afa4cac2b50545 0xd7418589979292 0x266e2ca85b29333)) (q (w 0x267632b86a10485 0x17424cfc1790d0e 0x16542bc49a18bbe 0x249649281789347) (w 0xcf443549a586be 0xd1442949a7910a 0x14624d3c9a70696 0x1d2438149a9928a))) (q (q (w 0x26b628c89ab8e8e 0x4a4d7c55d0c41 0x17ec3c349b18fee 0x1c2438349b38f2e) (w 0x14644dbc6c5136b 0x1b9639786e49373 0x1b9a4ddc27d06dd 0x26f635186e78e12)) (q (w 0x5cc4dfc9430a31 0x1d1c3a486c082e7 0x270e3a786f49383 0x196435a49c58e02) (w 0x27263a486b2938f 0x271c37d49cb8d06 0x1fee3fd8012938f 0x4a4e6c9c30e89)))) (q (q (q (w 0x1ffc00947ef8fde 0x1fae3f580128fff 0x1a5c1bc86550da9 0x13a42728386939f) (w 0x27464db835e89d3 0x1b0a350c6570d41 0xd3c320499d933a 0x274e0f085450a8e)) (q (w 0x51e0a4800d028d 0xe1c0a4c8010025 0x2756144830c9003 0x275e2a285470c7d) (w 0x244a378c73f0de1 0x1a024ecc8bf0bf6 0x18243e6468192ba 0x4a4edc7c312bb))) (q (q (w 0x196c35247e78fce 0x138627083868d4b 0x1a224eec7490e8d 0x82c0f146598cb2) (w 0x25be4b788ae8d13 0x1fde45987f703c5 0x19024efc6cb06f1 0x78a4f0c5450a8e)) (q (w 0x21a240bc8f5102e 0x1f7a4f1c8590bf6 0x1f7a4f2c7cd0bf6 0x1a5a4f3c7c30bfa) (w 0x189232ac1d70caa 0x178c34446978bbe 0x71c31286290a8e 0x27a62a385ce8d13)))))) (q (q (q (q (q (w 0x17c18c49eb8a82 0x89412649ed8636 0x27c6112857c93df 0x27ce44185f71101) (w 0x27d6457860111b9 0x173a4fbc27706d1 0x16b43c949f98bbe 0x1b863a786e093f7)) (q (w 0x27fe20289fd8e02 0x2432500c7490ded 0x1882501c83304ee 0x1b943434a058bbe) (w 0x16da504c405140f 0x17ec4594a0b8b36 0xc9c3dd4a0d91e6 0xc9c3d84a0f8652))) (q (q (w 0xc9c4334a1190c2 0x24e40bc4a138f6e 0x28563f180129273 0x23023f9c7f30025) (w 0x173250bc7ad023a 0x16e250cc5410a8e 0x71c0fa498d931a 0x16d41d7856683eb)) (q (w 0x17fc45d4a1b8b6e 0x46c3d84a1d8c0a 0xc6250fc8610fae 0x188a510c33b0522) (w 0x16e2511c5430a8e 0x1cb2512c3ad0762 0x28a62d68a278cae 0x1eb447084d11181)))) (q (q (q (w 0x15141f985a29457 0x28be3a78714945b 0xd82518c21d061d 0x26741b04a3384b6) (w 0x15402d80ac946b 0x7ce10381f2946f 0x231a51cc9c106b9 0xd5251dc83f03ce)) (q (w 0x15142d04a3d857a 0xad415e831a947f 0x290e0d387869483 0x1a34522c7410c8d) (w 0x16da523c1d7000a 0x24b41af4a4984aa 0x191c0024a4b8482 0x126c28e46478c92))) (q (q (w 0x197438a85708c93 0x1acc3a4869e8e2b 0xb9417387968d67 0x21a410e883085cf) (w 0x10962128386949b 0x18ca32dc65b0d6d 0x150429b46b78b06 0x25243a24537839a)) (q (w 0x1602528c30d149f 0x1602529c05f00c2 0x15ea02ec05b00ba 0x195c3614a558b2a) (w 0x165431f46578e5a 0x295e03c82408e5b 0x138252cc2e50f15 0x1cbc38c44df89be))))) (q (q (q (q (w 0x296e102824e89c3 0x15c252ec3490c85 0x1d2438b4a5f843a 0x298617b83688e2f) (w 0x902531c5830c89 0x11ac322496392c6 0x1b2c3a086ec94cb 0x1b763a086dc8ddb)) (q (w 0xf0e1bc83c30d96 0x21fa533c33f0c85 0x96c3b74a698b72 0x29ae11e825d105a) (w 0x220a536c5850c65 0x16142d542e985d2 0x29c64a781f494df 0xe1a539c32f0f49))) (q (q (w 0x8442b34a7588ca 0xe1a2b3c5b30b6e 0x160c5244a778952 0x29ee29b857e94f3) (w 0x188431482c10be5 0x154c2eb862094fb 0x2a062a9862894ff 0xad41804a8385c6)) (q (w 0x189410a8564950b 0x8443144a878c42 0x94a545c20d1513 0x29c41704a8d844e) (w 0x1dee3bd8012951f 0x2a461b782bd06d9 0x197632e87450c65 0xde40028a450d95)))) (q (q (q (w 0x18ec16285f48d97 0x7660ec8012948b 0xdb41b5820d0605 0x10c621883868607) (w 0x2a4e310854714f9 0xc7a54ac29d05c1 0x273c0eb4a97853a 0x2a66233863e939f)) (q (w 0x2a6e45681250f51 0xe1a29ac5410a69 0x145a01cc1df0072 0xe0427c49d193a2) (w 0x107428d44f789ee 0x2a76384873089f3 0x145a54fc46b0b99 0x12943104aa18922))) (q (q (w 0x8543124aa38ac6 0xfe40584aa58c42 0x9d41274aa787e2 0x3f408180129553) (w 0x2ab64a185169557 0xc540a14aaf82ea 0x3d40ba414381b2 0x2ac614e85d4862b)) (q (w 0x1a0a559c29305b9 0x272c0bb4ab58e92 0xeec1e086ca956f 0x2ae64e5830e8783) (w 0xd7255dc11b062a 0xfdc2d04abd866e 0x12cc32e86f48b43 0x2afe13e85b48cbb))))))) (q (q (q (q (q (q (w 0x1bda560c5850ad9 0x12dc4988ab5956a 0x129c53b4ac3825e 0x10b6216843094ef) (w 0x10c61df811d096d 0x1be22d0c5a10b65 0xc6238cc7190e5e 0x146a562c2bb058a)) (q (w 0x2b260bb8ac79286 0x5d2565c081082a 0x7401e4acd8236 0x94a00ec0b70166) (w 0x271428b4a5b94b6 0x1c1a568c4b5159f 0xa742e74707953a 0x2b4e0c8877c953b))) (q (q (w 0x189455282b503c5 0x2b5e303882895ab 0x206256ccac702e9 0x2b542e84ad795ae) (w 0x169a56ac5e1093e 0x8a454b4adb8826 0x20c42fc882895bb 0x2b8624d851695bf)) (q (w 0x7d2571c27b06dd 0xd2c1b54ae5840a 0x2ba6302882095cf 0x145a575c5f91061) (w 0xe642454aed8e06 0x2bc62848aab15df 0x209c3f18ad515d1 0x1b541bc4af39052)))) (q (q (q (w 0x20a45798aea8dab 0x2bd64e0863295e7 0x2bde19481a706ba 0x20a257cc40b0a31) (w 0x8a44c24afb8c0a 0x2bfe4a1817495fb 0x145c38586c71579 0x2c0e15a86249603)) (q (w 0x2082582c32f0619 0x1c1c28a4afb95f6 0x9f41b44b078b4e 0x154c24686289613) (w 0x207c20985a70a2a 0xb401582de9617 0x2c3617d86288057 0x1022587c4130b55))) (q (q (w 0x1cac58585090736 0x16c3a387490e06 0x8ac31682fb000e 0x17342c085d70bea) (w 0x209c3f181e31066 0x2c2e2848ae88737 0x188c2468553160d 0x104c5758a8705f6)) (q (w 0xe6c2e38b0b103e 0x2b5c14a829d03c6 0xfcc1f685830fc6 0x13242cb8829105a) (w 0x2bcc1c385991066 0x2dc48c439b904e 0x18a40f1821305fe 0x155412a88310bc6))))) (q (q (q (q (w 0x16ac0c1848d0aa6 0x104c28c85150b4e 0x1c0c3958b0b103e 0x175c31687470e92) (w 0x1f8c264839b0ba2 0x20b41fd83f30b06 0x166441985971052 0x84e4138af3070e)) (q (w 0xb741cdc02903e9 0x7741cd474785b6 0x2ba21cdc2db05ba 0x84c4128af389fa) (w 0x140c57442139052 0x20a41098b119046 0x2c4e4e285188427 0x165c1c3844b15d1))) (q (q (w 0xb7417d81e2962b 0x11f454385c90bc6 0x20844188819090e 0x1f8c30285f90c0e) (w 0x20c64148213104e 0x20c258bc20d05bd 0x20a41098827162a 0x20c606b82dc8427)) (q (w 0x173a58ac2070c51 0x206a58cc5e3052a 0x177c31f4b1b825e 0x86c1dc857c963b) (w 0x2c8630f82dc963f 0x4bc1884b238ba2 0xa2457e881b164b 0x14241cc848b1646)))) (q (q (q (w 0x140c411850b0f82 0x86c41486071032 0x2c8c016848a964f 0x2072594c29d152a) (w 0xa2419482dd05f2 0x206c0978311061e 0x142c3e08b271652 0x181c40c85031046)) (q (w 0x1462593c21b1052 0x1d3c3808ad395a6 0x142c3e08b270d62 0x208c27e88250992) (w 0x1a2416d46b18a06 0x178c2e381e305f6 0x15f43588483150e 0x84c41387e30af2))) (q (q (w 0x2094284881f0826 0x181c40c882d09fa 0xa7c5914b279052 0x2bc65558af10026) (w 0x246c24683890915 0x1d2438086e30a2a 0x12dc37a86f70e9e 0x2bc4594881b025e)) (q (w 0x2c9c1dc83cb1556 0x142c3e087e30992 0x207c20985031046 0x20b427e88250a12) (w 0xe2641486071032 0x145410d894b0615 0xa74246857d1036 0x130c1f583210512)))))) (q (q (q (q (q (w 0x2c7432085d1150e 0x20641c488330bbe 0x20a410988270c0e 0x2094284881f0826) (w 0x209c1c3882d09fa 0x15921c4c82915d2 0xa542e846f58416 0x4bc25b46f78bc6)) (q (w 0x1b4e36983788e9f 0x17342ea82bb0be9 0x20a41c48aea9297 0x2bc621785b68713) (w 0x2c8e2d9855f03c5 0x174432083f1056e 0x20a2593c5df163a 0x1a2c0bc4b0b9616))) (q (q (w 0x1462345c6c901da 0x2ca6040840313fa 0x2c8a595c415032a 0x2c6a591c8270fc6) (w 0x3b455581730452 0x1d6435881950102 0x102c1f4842f0afa 0x181c40c86f71646)) (q (w 0xe2459388330992 0x1f8c4138213070e 0x1f044148b0b103e 0x2c0c2e841738a16) (w 0x20940b98ae88713 0x2bac4148af31052 0x1bb41bc41739052 0x20a40b98b108d63)))) (q (q (q (w 0x1bb64ff851a82e7 0x5ca37dc7090df5 0x2ba441387e315aa 0x18c1e941739052) (w 0x18fa3f1c57b0af2 0x2b562f28aab89ca 0x5ce414817315d5 0x18fa575c2890615)) (q (w 0xc4c1154b0389d2 0x293e52786309623 0xb6a58dc08102ed 0x5da591c2dd0052) (w 0x2c9e0408a099412 0x262a596c2f90c49 0x73429a498b8412 0xa960e582a48a6b))) (q (q (w 0x17ca2f8c5470be1 0x72411545f38a8e 0x8be0e4822e8457 0x7da116c1c90459) (w 0x151c2f741f7838e 0xa8e0e582a28bdf 0x17d24c4c5471311 0x15142cf45f58a8e)) (q (w 0x15962a185648b3f 0x16722d1c5450b45 0x72c4ca459d8a8a 0x7ce0e381f2932b) (w 0x2c42522c46b1489 0x70410f4b118396 0xe4e1b88392843f 0xf121e3c373078d))))) (q (q (q (q (w 0x70411043c586e6 0x156e29d855a8443 0xa3a2eec53f0bb9 0x14f42c9428f8386) (w 0x163e29e858e8b27 0x7a2224c3750891 0x71429941bf837e 0x70e0e186a6838b)) (q (w 0x120f4c3730781 0x194c00243c18ca2 0x192e32580048a67 0x12326c64d0009) (w 0x19b406540058c9e 0x193e34681d68197 0x75a328c68f03ad 0x1a4c0eb46538d22))) (q (q (w 0x75e34a81d68cdb 0xde2346c6cd06f1 0x1b6c1d343798da2 0x182e39e860a874f) (w 0x19c233dc7490cf5 0x1cfc06546718e7e 0x19a639786688197 0x19aa33ec7090cf9)) (q (w 0x1b24339466b8d92 0x19fe364867e8ce7 0x1a62347c7410dad 0x1d0c35446918e82) (w 0x192e3a1864a8d27 0x1a32328c7430ca1 0x1cec326468d8e86 0x194e39d86528c9b)))) (q (q (q (w 0x19b2002c7270009 0x1c9c1bc466d8e4e 0x198637f866086f3 0xf02332c6ff0cc9) (w 0x1bfc36943c18dfe 0x1a6635e86ac8d2b 0x14ca353c6bd0d75 0x71c00945338d7a)) (q (w 0x76e0ed8012838f 0x4a0e6c1cd0025 0x72c00941c98392 0x1aa63df80128397) (w 0x4a356c8050025 0x203400946bb9022 0x1b263ce80128d7b 0x4a366c8150025))) (q (q (w 0x1d5c00946d19012 0x2e00581e28027 0x78a007c00f03c5 0xddc0e240118022) (w 0x151c52241c58a72 0xdde0c28aba83c7 0x3aa29cc1951595 0x280437146d38572)) (q (w 0x1b6e51f85668daf 0x2652371c1251609 0x2c0e546ff85ae 0x4bc18a4709801e) (w 0x1cbe193835c8e4f 0x8b239dc3f70b6d 0x8b418f473d80be 0x1d0618485708e7f)))))))) (q (q (q (q (q (q (q (w 0x1d0e1af86570b55 0xc3c25b856b0c69 0x18d64e48a0113ba 0xb7a3a4cab502ed) (w 0x118454f475783ca 0x173c23185d48f3b 0x1efe503817688c7 0x2bcc4144805880e)) (q (w 0x203651f85b29013 0x1952408cab50971 0x195c1af4335866a 0x35c22948158652) (w 0x2a7e06e8452948b 0xc3a55dc5310ba9 0x2c50a4ab7956e 0x1742565c00f0022))) (q (q (w 0x2c161448af3887a 0x105c3dfc7bf0805 0x10f455d4b2f8102 0x47418a4abb8512) (w 0xa7c07d82dc9663 0x255259ac2f91667 0x40c50a49558512 0x81416d4b3781fa)) (q (w 0x1f41c884049673 0x2cf622381e89677 0x197259fc6c706b9 0x12d232ec585077e) (w 0x160c2db4b41956a 0x17fc4144b438c66 0x160c2bc4b45905e 0x2d2601281c6968f)))) (q (q (q (w 0x1f8a5a5c28912e1 0x1a543914b4d8b2a 0x2d3e11c87238b1e 0x257c5a8c18d0629) (w 0x2d562c285a696a7 0x170c2df8a4f0dc5 0x45c0ba45c389a2 0x17a42cf863e949f)) (q (w 0x2d662f4863e96af 0x2d6e17185d70c49 0x2d761b086570b59 0x2d7e08e84d10969) (w 0x3aa5b0c2c50c89 0x2d8e0b58167019e 0x2b2a5b2c50b0f81 0x6844e84acb904e))) (q (q (w 0x1ac6358844896cf 0x14525b4c5350b99 0x13c41c34b6b936a 0x119454c4b6d89de) (w 0x2dbe0d3835c9533 0x18b25b8c9dd0c59 0x1c842c74b738b0a 0x2dde140836c96eb)) (q (w 0x20743ac879f0696 0x60c0d381a5033a 0xeac1d485b296f3 0x16dc1d785b496f7) (w 0x179422585cc96fb 0x2e062f385ce96ff 0x2e0e1ef83d90801 0x15e25c2c1b106d9))))) (q (q (q (q (w 0xf1a1e4c5970792 0x12620284010092 0xf1e1f283d90ad9 0x145a389c6550e25) (w 0x2e263188b879356 0x2e2e1ae89b70a2d 0x100a5c6cb3f0e15 0x257c0ba4b8f8772)) (q (w 0x17d44c4839a9723 0x2d9e1938b669727 0x266a5cac9bf02e9 0x19025cbc3ad0762) (w 0x4dc18e4b998b8a 0x1f8a5cec2291737 0x28045af4b999732 0xa7416d4b9f8d06))) (q (q (w 0x2d065a081749743 0x168a5d1c6550e71 0x188a5d2c57907ee 0x1a6c10f4ba78bae) (w 0x1b744ef4ba98ca6 0xbe41b44bab8092 0x2ebe14085b6975b 0xa925d8c59b0c7d)) (q (w 0x2ece17082df056a 0x18923acc27f0eb1 0x15741c34bb5891a 0x129424f8386976f) (w 0x11941f8891c9773 0x2eee2cb85b2923b 0xd725dec599070d 0xca41af4bbf8652)))) (q (q (q (w 0x17ac17a86229783 0x17ac1a186429787 0xdf41d78a7c978b 0x2d1e1dc8b46978f) (w 0x289c3168a7f0b4d 0x29fe38189dd0e0a 0x17b45e4c2f50c49 0xd04148831a9797)) (q (w 0x205640a85ac979b 0x2f3e2b281dd0be5 0x266a5e8c5631595 0x28bc5604bd3885a) (w 0x2f5e1a68aca97ab 0x2742220c4411679 0x271425b4b3d8652 0x2eee2168bba97b3))) (q (q (w 0x20a4302847d1041 0x173a5edc3b102e6 0x11f40b94b219642 0x20a43028821094a) (w 0x2f425eecb4515be 0x2f4624381730dee 0x2f7e0b983ab0915 0xb7455282f51595)) (q (w 0x2f445ef85cb0b8a 0x206c56e8b3697a3 0x10f408b812f17be 0x2b4a59bc4b3096e) (w 0x1f0459b8a010e06 0x2f22569c4130a16 0x2f442bc4b378bc6 0x2b2a569cad30772)))))) (q (q (q (q (q (w 0x2cdc569882d0abe 0xdec2ae85a295a7 0x20cc2648ad30426 0x2f7441486071032) (w 0x20a45748adf168a 0x28e651c86308427 0x2b5c569c2fb1595 0x2ba631086290bc6)) (q (w 0x2f745a28adf0426 0x208c2818afa8427 0x84e412821317a3 0x181c40c8bc315a5) (w 0x177c5ed86231052 0x2f6e59b8aca95a7 0x20642ef8ad3154a 0x2c72569c8290c0e))) (q (q (w 0x2b4c1094bdd89be 0x2c1a109cadf168a 0x1732569c4130b0a 0x2d14583c53508fa) (w 0x2f7e57d8adf0c36 0x14542a48bd50e01 0x15ca2a4c41315a6 0x12dc318854f0612)) (q (w 0x270c51789dd0802 0x145438087030dc2 0x16e2184c4c9077e 0xc2420584150eb2) (w 0x173440d85d71596 0x2d1423e86f71562 0x152441686071032 0x12342648adf1052)))) (q (q (q (w 0x2f7c4158535077e 0x2094109883315f6 0x190c5eb879e8613 0x2c1a2a4c4c30996) (w 0x2d1456f87598bbe 0xc26109830915f6 0x100c25b816f16c9 0x146439486e11386)) (q (w 0x104c2c28a7f0b4e 0x20620b7c4c9077e 0x157c414860717b6 0x2b7c5a2816f105a) (w 0x2d120b7c5531056 0x20cc0b78adf15d2 0x1e7e14e893a82df 0x19020b7c16f15f5))) (q (q (w 0xd742d383210b06 0x1c2c38286c7144e 0x1df440e81a70a32 0x104c56b82e305f2) (w 0x177c31085530c4a 0x2cfa40dcadf168a 0x190437e8b790642 0x166c259877d103a)) (q (w 0x20641c3843d05f2 0x14d43038b7f0b9a 0x206c416855d1052 0x188441583bf104e) (w 0x5bc2ef862505c6 0x152457d8adf168a 0xc240b785df154a 0x84c4128adf168a))))) (q (q (q (q (w 0x84e30d8b6882df 0x2f42184c0f302e9 0xe04255416f82de 0x69c28d454986f6) (w 0x206607581688efb 0x2d5240dc29d0635 0xa5c2e8481d8826 0xd1427a48258bc6)) (q (w 0x209e2ef8b1d0c82 0x20a61c3859b1639 0x173a415c44d09be 0x5ba416c5cd153e) (w 0xa743a3416f9012 0x5c60b884b49013 0xe1a419c2110ac9 0x99c32a4a9f8b2e))) (q (q (w 0x2b4e5ab838684cf 0x2b5e26f8b59070d 0x18c256fc7070b55 0xdf427a4ae98bb2) (w 0x98c134865495f7 0x2d1615481c2967f 0x17725aac2f906d5 0x29d239bc6950e6e)) (q (w 0x2e8c2ee4a7587d6 0xacc22d873696af 0x112c2f085cc8567 0x18cc159862c96b3) (w 0xa745388a948567 0x1086210842494e3 0x16545cb8a99070d 0x2d9610685b8884b)))) (q (q (q (w 0x17425b4c2a1063d 0x2c2c40f4b798532 0xa242e7416f82de 0x169c383851a903f) (w 0x2e8e1c0859e9617 0x13e45e8c7070b59 0x261418d4bd5883a 0x271e4e3830e97af)) (q (w 0xb6a5edc0f502f1 0x17ac3124bdf8512 0x2f8e2f5864297c3 0x18a25f2c5990c7d) (w 0x186c2d94be785fe 0xda25f4c59b0c7e 0x119c2f94beb84aa 0x13e25f7c62317db))) (q (q (w 0x41a5f8c41d15be 0x2f4428d4bf381a6 0x2fde1f7807497eb 0x16b25fcc1250969) (w 0x35c0e34bfb8aa6 0x89429a4bfd8052 0x211c302883c97ff 0x2cf62648b3c9803)) (q (w 0x2c02601c2230639 0xbbc4274b0189b6 0x3016112831e909f 0x26e626489b91781) (w 0x93a603c19d0efd 0x2bd45e04c098436 0x302e302884695eb 0x2e2a606c229063d))))))) (q (q (q (q (q (q (w 0x902607c49b05de 0x4ac2994c11925a 0xabc3184c13824e 0x193a60ac33306ba) (w 0x127260bc25704b2 0x4b41e04c1981e2 0x139c1c34c1b8252 0xf842c944e789d6)) (q (w 0x30762658b668b27 0x307e19182eb06b9 0x75a505c42f1415 0x1f9a610c25704b2) (w 0x308e4228011001e 0x98636a826104cd 0x308a133c4cb15a1 0x117c2e64c238016))) (q (q (w 0x24c1284c2588ce 0x30a613c824e984f 0x1452615c2250639 0x114a5ecc12f17b2) (w 0xadc3214c2d88be 0x129c5dd8a76985f 0x30c613c82509777 0x30ce28d89ab0c5d)) (q (w 0xf4a61ac45f1489 0xf4e2c0857b07da 0x308a61bc9fd0805 0xa8418d4c23908a) (w 0x30ee1a3836a9873 0x5aa61ec3471845 0x72067c167019e 0x7605b8217076a)))) (q (q (q (w 0x173a0fbc20b03ed 0xdba61fc2970bc6 0x36418c4c41835a 0x4740bb40d9863a) (w 0x3116190835e9887 0x2946319828914a1 0xff2623c1e50485 0x2a1a032c0650b06)) (q (w 0x16aa1feca7d179e 0x1a941204a7d8b06 0x29bc10e8962979f 0x312615b835692c7) (w 0xa8a625c0d50395 0x31362ea85cd0576 0x94a627c233148d 0x1e22628c1c9038e))) (q (q (w 0x1acc1874c53834e 0x296652c884098ab 0xb72359c6b30615 0x7d40ee8207054a) (w 0x1c1c28e4bb39766 0xfdc27a451d94de 0x3166321864118af 0x23ca62dc2bb0c45)) (q (w 0x12343104c5d9446 0x24b6496823e98bf 0x1ae326866300d5 0x292a331c6b30489) (w 0x96c5e046b38642 0x2f7e0f28bde98c3 0xb7c16d80ff1895 0x318e2e888dc81ff))))) (q (q (q (q (w 0x20b254fca25153d 0x291a555c5df1556 0x542033c06700d2 0x2a72034c12101c2) (w 0x15742d941218bbe 0x15fc18982a2948f 0x18fc32083eb056e 0x12ec321457f8b32)) (q (w 0x265425f85810626 0x2ee41d8882d0c46 0x173406e857f070e 0x12fe61285df0b9e) (w 0xa8c320833f0601 0x7840ef854518ba 0x173406e860d097e 0x1c2225fc5df0b9e))) (q (q (w 0x2a9431082b50a86 0x37425f857f8c4a 0x12fe2ef85cf0b9a 0x31962bd83ed0b01) (w 0x21ea633c47d1059 0x31ae4388c698c0a 0x31b6041808d0ea9 0x31b43e5807f0ec1)) (q (w 0x21ec303883698df 0x20ec30388a098e3 0x210430388d698e7 0x31de1c7840498eb) (w 0x23e263cc4170b59 0x2c2a63dc84b0c0e 0x30dc28d4b0b8826 0x6543af4c378826)))) (q (q (q (w 0x239263ec8750f8e 0x32064228c7f8c0e 0x320e30286071079 0x321645a8609108d) (w 0x3212643c6071075 0x17342278c839906 0x319e61285cd18ce 0x215c3e5811b0f4d)) (q (w 0x1f6c08d87b4990b 0x136c28b4c8990ca 0x323607989389917 0x23e2647c20d0c45) (w 0x319c2bf4c918c0a 0x15fe2e785cd01ba 0x319e47f860710a1 0x324e3e186070fad))) (q (q (w 0x21ba64ac4130805 0x169c2d4841304ba 0x326630288ae992f 0x15ea648cc911171) (w 0x1f1a64dcc650b46 0x1de264ec86f011a 0x9d44404c9f8922 0x2c35d4ca18ee2)) (q (w 0x2a651c8ef001e 0x9bc6514ca584de 0x32a61378708994f 0x217c007800b0fd5) (w 0x7240e3824c9957 0x2d22656c00f0016 0x2d26127824d00b2 0x2d22655c0111955)))))) (q (q (q (q (q (w 0x446564caf81b2 0x32be657831c995b 0x1f54005800f0d51 0x1fba658c7d50022) (w 0x21e4005800f0022 0x173c23189888fdf 0x16e41f98a3e9967 0x26c0ed4a3f8b6a)) (q (w 0xaf418c409b812e 0x834103824c996b 0x299653285f0996f 0x17ba65ac2b51969) (w 0x107445245ef94ca 0x132c3dd4a65882a 0x126c3bb4cb98992 0x126c3c44cbb8f72))) (q (q (w 0xad41704cbd919e 0x217426587a2997f 0x330e37084029983 0x1002662c5950b69) (w 0xefc2014cc7877e 0x332e0f882e09993 0x333617e82ff0015 0x1234667c4150a35)) (q (w 0x1eac26d88d099a3 0x177c3204cd39972 0x2d41fa807699ab 0x277435b40ad815a) (w 0x335e19d836a8d6f 0x94266cc3f70b3d 0x8941e94cdb840e 0x2bce2eb8af299bb)))) (q (q (q (w 0xdba515ccd31455 0x36c2e84cd385fe 0x16143ec4cdf9872 0x190466c864299c3) (w 0x126c0d28bf099b3 0x7b60f68c2699c7 0xfcc1d785af086d 0x8c0148250984f)) (q (w 0x339616f82db1896 0xfc427484df09e9 0x42673c46b16da 0xec437a4ce98526) (w 0x18a2675c6230c4a 0x17cc233837d0dea 0x327c3e64ced99d6 0x33be1c08438993f))) (q (q (w 0x327e3e78503193d 0xb14562805f0635 0x104c28c4ac58576 0x1f7466a87de99e3) (w 0x8ba679c5ff0bf2 0x32dc117c25100b6 0x32c267ac20d040e 0x171c29b4cf784fe)) (q (w 0x33ee19f836899f3 0x2d862ca8b610e59 0x339e3208ce70c89 0x1f5a67ec5ff0fad) (w 0xd0c3204cf399e6 0x17fc3ee4cff8bd6 0x1f5c29a8c3f1a03 0x1f0a67fccff0b2a))))) (q (q (q (q (w 0x177c17d87dd0c06 0x157c681caa50c52 0x341e17d8c929a0b 0x188c31b863b19e5) (w 0x1de231dc55f1a0e 0x2ee44ed4cf3834e 0x18fc311859b05f6 0xb7a4edc55f0faa)) (q (w 0x33f43ee4d078906 0x18ec4ed85df1a13 0x276e658855f1a06 0x181c3e14cff99fe) (w 0x17ac31287d705ea 0x2ec2681cd051962 0x2ec63ea8a7709d2 0x1f32680cb1d1a01))) (q (q (w 0x166c5dc8d058c0a 0x34063eb87d51a02 0xd243e38a491839 0x1e6c1c3859b0c82) (w 0x2db448e84650f9e 0x2ec43e88d0109be 0x157c2ae861b1962 0x123467f87c50faa)) (q (w 0xaf43114a499a06 0x166c5dc895c9763 0x16cc5e187c30faa 0x32c24aec7d5123a) (w 0x2924681895d0c76 0x17ac5d886428c77 0x18ee524863b13b6 0x12da4aec42b0371)))) (q (q (q (w 0x10cc1c349db877e 0x10a6214895c9493 0x30b24aec34d0c85 0x1141874bb19772) (w 0x87449e89490482 0x15be10e856e983b 0x1de267fc4c90f9d 0xb7a680c79b033a)) (q (w 0x1840a54d03842a 0x26b64d686309a17 0x18a2686c2f905b5 0x123c62e4d0f85f2) (w 0x123c24a4d1191aa 0x1e5c24888de892b 0x254c4574d13892a 0x345617b836e92a7))) (q (q (w 0x3741524d1784de 0x22f268cc2bb0b92 0x225a68dcd1312a6 0xb6a68ec7850922) (w 0x124446e4d1f8576 0x16c1264d218f2a 0xb6c06a82a49a47 0x1bec5fc4d2585be)) (q (w 0xd1c6584d27887a 0x263e113898e9a53 0x1d2691cd2304a1 0x19140298d2b87f6) (w 0x1f62696c16502d6 0x26041208403163e 0x1d543e58c6f082a 0x9f465847c18f82))))))))) (q (q (q (q (q (q (q (q (w 0xbfc17e8cb09303 0x188c2338a9e963f 0x94254fc629147e 0x28fa697c2110416) (w 0x6141844d318abe 0x3c00886d08613 0xbfc17e88e7199a 0x12343148d1a9a67)) (q (w 0x150c25586209a6b 0x34de1bf8547070a 0x260c3aa81a90fa1 0x34e653185aa9307) (w 0x1da69dc27d1845 0x9ec6114d3d80ae 0xa242eb82c89a7f 0x544186863101be))) (q (q (w 0xcbc33d89c913ba 0x2342098ac881bf 0x350e209851a9a83 0x2fda23fc47f1869) (w 0x150c37a4bf780ae 0x260e4c18c7c8deb 0x1c2224ac49512a5 0x40c66547098022)) (q (w 0x2cc60c28b3092a7 0x1ac24a5ca191295 0x14fc39b46b186ea 0x31f65118cea8e6f) (w 0x28a665c20b1a05 0x337a050c0a1000e 0xcbc2e140a38542 0x303e0d38c0e8b87)))) (q (q (q (w 0xe3c20a80830809 0x32ae42f8caa871f 0x337e23185f50b9d 0x28e2675c97310b1) (w 0x8e44e74d03866e 0x351e4da85169a8b 0x3526179834906d1 0x352e45584150ee9)) (q (w 0xda2117c22f0499 0x353e6568d4d85e6 0x354617b82f31959 0x1f8a07dc0fb1565) (w 0x354e1c18ab38a8a 0xbcc5654d558a82 0x240fa4acb85ee 0x15142da4d57854a))) (q (q (w 0x8c16f4d598a86 0x357663e82de9ab7 0x357e3e881b70ea9 0x426b0c413082e) (w 0x18c1154d6381f6 0x2b9a031c57b0af2 0x1c4c2ad4ae78356 0x35960d58c3a8e27)) (q (w 0x359e07f81f1038d 0xb143114d639ac6 0x1d9c20b889a9ad3 0x35b627686429ad7) (w 0xb726b7c1a50ef1 0xb6a6b8c6230576 0x31f416d4d73852a 0x31426bac2950bc6))))) (q (q (q (q (w 0x9bc652800f0022 0x3c00886ac9aef 0x1b326bcc26f194a 0x23cc005800f0022) (w 0x35ee2c28bf08d9b 0xf26bec0d30289 0xfec03b403d876a 0x35fe19d8cac876b)) (q (w 0xc6a6c0c0d30635 0xcec510873d8e7a 0x36160b481b89b07 0x32ca530c27d14c1) (w 0x1c642b94cb3853a 0xa7429a8cde8e33 0x20241028ba09b0f 0x35462a08d509b13))) (q (q (w 0x2c00780110399 0xa443844d8b8a82 0x363e00881c69b1b 0x364648685d91211) (w 0xda235cc66d0d71 0x365617f8d9384de 0x36418e80610289 0x32be1128cae81b3)) (q (w 0x54407080e500cd 0x113c2e6406782a6 0x113e078853281c3 0x36326cbcd8d063d) (w 0xa7418c4d9984f6 0x2e8401482dc9b37 0x363416e4d9d853a 0x1b526cfc02903de)))) (q (q (q (w 0x128c0834da1967e 0x36962f786409b47 0x33646d28ba30be1 0x36625e80d88be3) (w 0x12f62f484650c49 0x18a25d1c0251ab5 0x10221d7c3af075a 0xa442f94395872a)) (q (w 0x34c16e45f3853a 0x36962c185a89ab7 0xb726d3c25f0ea9 0xc4c1b44da981fa) (w 0x36b624181069b57 0x82c68784831a09 0x32c417b82dd0fae 0x251c3eb4d058676))) (q (q (w 0x1f5c68289469b5f 0x12d45798630928f 0x145c4d58ae895e7 0xbdc4a382da9a0b) (w 0x343a4a3c33b1962 0xa746844db197de 0x75a4a3cc93128e 0x2fb43144db38bb6)) (q (w 0x32dc6c54bed8c46 0xbec6c54db5996a 0xd0c18d4db785ea 0x36ee18086249b73) (w 0x1e3400780110ef5 0x5e26dec78d0016 0x2c368447988f2 0x1b464738011001e)))))) (q (q (q (q (q (w 0x2c9c513854b18f1 0x105c4bc812f0d0e 0x2c0e44dbf8102 0xaf41038dc18022) (w 0x337a6e1c2e105ba 0xbe417b8dc59b16 0x140c28488989b8f 0x3c00587f29b93)) (q (w 0x20ea6e5c89f0022 0xb6a6e6c8a103ce 0x46c3d54dcf8526 0x374e0bb89791ba3) (w 0xda432085b10c45 0x180c16d8d3a9bab 0x3c0058ca3038e 0x177c2f587090022))) (q (q (w 0xda45848dd50a8e 0x2e9e2a98ba69613 0x1c244fc86031945 0x183462e80111b16) (w 0x308a69dcb090692 0x2c0e38d3b05b6 0x317400787090022 0x34ee58483490c1a)) (q (w 0x157c3118639157d 0x188a584cd3b1612 0xefc4604d3b8bbe 0x15442024dd59136) (w 0x240c2ff88f69baf 0x37460978dd09bb3 0xc626edc3bf1585 0x181c3564ddd867e)))) (q (q (q (w 0xbf417f82f91846 0x181c6114ddf9612 0xbfc6f1c2f91bc3 0x19026f2cb0905fa) (w 0x37944724de7867e 0xbfc17e8ddf0016 0x31fc0074ddf9612 0xbfc17c8c231bbe)) (q (w 0x239263fcb0905fa 0xbfc63f80111bc6 0x32b263fcb0905fa 0x181447d4ddf9ab2) (w 0x181c47d4de38c02 0x181c45a4de58c06 0x37ae303878e9bd3 0x211a6f6c607118d))) (q (q (w 0x1fea6f7c5ff0c06 0x2c36487ff0996 0x1ffa364c00f0022 0x37c600780110016) (w 0x67e0cf819d0ea1 0x5ac0b2805300e9 0x23742fb88de9be7 0x494097879a9beb)) (q (w 0x37e608e87a29bef 0x1e043e280f510b1 0x2124664883a9bf7 0x6340c887669bfb) (w 0x9044b489789bff 0x4e00780129c03 0x1ab26f8c8d51be1 0x380e00780110016))))) (q (q (q (q (w 0xd241b54e0591ca 0x38260088ca29c0f 0x3cc03f81e7133d 0x1e043ae88610f8a) (w 0x9044de84029c17 0x380603f8e00937b 0x16e2706c21d032a 0x2344a24e0f8856)) (q (w 0xdb2709ccf11c23 0xa5c5c04e15835a 0x386612e835e9c2f 0xd7270dc18f0f15) (w 0x22ba70ec2e5031e 0x181c30288410206 0xc34025821e9c3f 0xfec2d14e218616))) (q (q (w 0x15340ff855a9c47 0x2b146c081c683ff 0xb6c16e8029058a 0xe6a014c2bb0582) (w 0x267a1cdc2c10576 0x386c43a4ac5811a 0x23742f188de9c4b 0xe6c42086030bfa)) (q (w 0x96c03f89388737 0x177434c87389c4f 0x2ed234cc2ab051e 0x2ed631885170bae) (w 0x38a62a385430c41 0x2466535891910fd 0xa12535c00d0545 0xa1605980af041e)))) (q (q (q (w 0x38ae3c7818f0fad 0x1742716c27506d9 0x348c07f4e2f853a 0x38ce2ca8bae9c63) (w 0x1ea24e3c9c7096d 0xca419388bf1ada 0x4bc03f81769adb 0x38de10e8e009c6b)) (q (w 0xcd271cc2ef16dd 0x24c4c243358666 0x1ce271dcd2304a2 0x11c1104e3d967e) (w 0x88613887f6808f 0x38fe26b84d30da9 0x134c1578e3d0bb9 0x26d44ee85190c5e))) (q (q (w 0x1cae2d387310e56 0x90a398c5d7103d 0x146a023c23f008e 0x106e20d85a7074a) (w 0xf0a40fc1eb0fed 0x132426b84d30826 0x26d45368a6f0836 0x1b0c36289dd144e)) (q (w 0xf0e2c2835f0d82 0xe1a20dc18f0f0d 0x3b40ba4e3d889a 0x390e52188ae9c83) (w 0x93a2c8c3e50b21 0x132428c4e45844e 0x2b6c5a38c949c8f 0x392626d87a8968f))))))) (q (q (q (q (q (q (w 0x392e456812f0f99 0x1f34726c08d02ed 0x1d2c30c8d469c9f 0x2e2a728c6311472) (w 0x184e72886130c22 0x191a41ecde91079 0x165c2db4b8b8256 0x2dd63298b749bd3)) (q (w 0xd7a728c11b0f51 0x1fda53cc63314f2 0x1a6c7104e5384e6 0x9b463c4e218ca6) (w 0x175423184529cab 0x18cc2b584b69caf 0x2aa610d8aa89cb3 0x396e22b83a30e6d))) (q (q (w 0x2bce4ee8a0115e5 0x5dc18780791811 0x39763808cf09813 0x397e4af865b1811) (w 0x1fda730c2fd12f9 0x272c0bd4e63868e 0x6343c34e65861e 0x178c17e86249ccf)) (q (w 0x391e20e8e469cd3 0x1b2a735c2fd1ac9 0x117405d80170746 0x146431883e30082) (w 0x5440bb81750a2e 0x19644da874502a6 0xc3435a89490cfa 0x5e197811b09b6)))) (q (q (q (w 0x2e52020c2751709 0x1e1a05dc12f0992 0x27da1f1c7a9030a 0x1e1a33ec2b7056a) (w 0x1fda365c763034a 0x25246044b85869a 0x2ad42184e6d9246 0x7de01281f69cdf)) (q (w 0x190a738c4cb17f1 0x2be42db4e738bbe 0x39d6286889695f3 0xe1a73bc08d1495) (w 0x39e62db8a2507ee 0x2e2a73dc01d0b75 0xbf41b54b8b824e 0x39fe26486309cfb))) (q (q (w 0x1fda6a3cd470e35 0x325444b4e818692 0x2b4a1e6c3b9079a 0x3a0e1be83810f3a) (w 0x16da742c0dd0545 0x119473c4e878b2a 0x39cc27687a89cf3 0x20b2744c321064e)) (q (w 0x25a41204e8b8a6a 0x13240978af29d1b 0x5e40458c129d1f 0x17dc45e4e9182ea) (w 0x27547474e939176 0x39641874e95825e 0x1b044a489c313ba 0x252474a4e598d7e))))) (q (q (q (q (w 0x396a74bc6bf0d82 0x18c43198c1507b6 0x1d3c25a85170a32 0x397c37e870b0e9a) (w 0x4bc74b8bc104aa 0x222428288ad0992 0x183442c88bf0652 0x22bc0cb85bd123e)) (q (w 0x396e1df874e87b7 0x146c2eb855318bd 0x289c4da862f15b6 0x1b0436186c513ba) (w 0x9e42db4c5f8826 0x102c20a85830ec6 0x33c428c86331172 0x1b144da86c113ba))) (q (q (w 0xbd417d87f69d33 0x1d8c6688b369d37 0x334613982790fee 0x18bc3fb82a70e6d) (w 0x16dc2dc85830abe 0x1834444840b081e 0x18a42af87f69d3b 0x146c2468e9f966e)) (q (w 0x16f474d8cd11d3a 0x1b144da86c113ba 0x3a7674c84d309ae 0x2eae2ab854b1755) (w 0x263c74d868919c9 0x2eac1bc860a9d43 0x3a8412a85ad074a 0x317c28d8583091a)))) (q (q (q (w 0x15a474e88b90826 0x183416588b11112 0x1afc37084af0b7a 0x1b144da86c3144e) (w 0x182e74c84d309ae 0x3a4460980f10f0d 0x22c4444840f1c7e 0x3c46094bab8fea)) (q (w 0x1e1c24c8e3f1d22 0x33446048bab0a36 0x20f43fa88b11112 0x26d435f89491246) (w 0x2eae42c8e990d8a 0x2eac45c858518bd 0xd74305c60b116e 0x247c42c88bf0652))) (q (q (w 0x225c4578197107a 0x182c41e4bab87b6 0x1fdc22686f68c17 0x165c2af855d070e) (w 0x302645985b70b72 0x305411b81c31c41 0x33465e083290c66 0xe34710c6dd0091)) (q (w 0x8dc2c787230e3e 0xe3471087348b1f 0x18bc15787370bba 0x334426b84d30b1e) (w 0x397c37089dd024e 0x1c2c38087030cb6 0x102c74f848d0a36 0x22c444485691812)))))) (q (q (q (q (q (w 0x16f430682cb0fea 0x804257883d047a 0x2eac17185a5116a 0x225c3058bc104aa) (w 0x65c45f832907b6 0x134e48f8859115e 0x135e2468b370fed 0x34c429a8b190fed)) (q (w 0x95441e84d30b1f 0xf6c44b860b1782 0x65c45f8329123e 0x3a82269c859115e) (w 0x18a42a9872b0b06 0x1fd4458851b091a 0xb8c41e85bd0c1a 0x182c5e082551756))) (q (q (w 0x65c45f8329123e 0x134c45c841310b2 0x1cd61ed8897115e 0x33464c7881f19c9) (w 0x160c56d8ba70c5d 0x1c0c51389dd19a2 0x2f0412a87350e0a 0xca41ed88970c16)) (q (w 0x21644578197117e 0x247c2698d751172 0x1cd641e8bab05c6 0x188c24685d71865) (w 0x161439585530c52 0x22e42098735116e 0xb8c3058bc109a6 0xf6c44b850f1756)))) (q (q (q (w 0x22fc19487f51162 0x16f448f860d10b2 0xf6e45787cd032e 0x161460e83c30ae1) (w 0xd7c35f8a2f043a 0x1d1a1e1c32904ba 0x16dc2af858314a2 0x1d8c45c842b1c1e)) (q (w 0x3184171825504ba 0x4bc74b835d1782 0xca428288ad0992 0x20f448f8859117e) (w 0x208445787cd032e 0x32434c44d387b6 0xc3425a863108b2 0x1a0c4e48a0113ba))) (q (q (w 0x182e264812f12f2 0xb7a395c42f1491 0x24f412181e51d36 0xd7c4d286bf01da) (w 0x134c44b808d04aa 0x1f340cb83db1042 0x22bc45f8329123e 0x247a39ac859107a)) (q (w 0xb7a524c83d1d36 0x1afc076893d188e 0xf02528c35f134a 0x75c095812701e2) (w 0x257c60f817702f2 0x146c3c3870b0d8e 0xe1c2f08625091a 0x96412b8763085e))))) (q (q (q (q (w 0x29241d78a5104b6 0x22c44448c090816 0x182c45687f51166 0x20842698897011a) (w 0x16f43e6819707b6 0x22fc194891f0c1a 0x216441e82cb115e 0x20f448f858f0e6a)) (q (w 0xf342be458f8e6a 0x86c45b86e10b06 0x292c4b186bf18be 0x22e412e841306be) (w 0x23430588ad0b1e 0xf6c41084d3112e 0x22bc16587cd032e 0x183442c88bf0652))) (q (q (w 0xf362de883d123e 0x2ccc6b380971c89 0xd745e082e304aa 0xca428688971d32) (w 0x141c45684c910b2 0x22fc457883d079a 0xf6e2c18af8812f 0x2cf2269ce9b1079)) (q (w 0x216412a827309ae 0x11fc2e944d7907a 0xa5416e458f85b2 0x1a242f1858f0ba7) (w 0x135c7188d310fee 0x22b404b85351492 0x22bc41e83cd0a0e 0xc2a04bc91f117e)))) (q (q (q (w 0xaac39184d7843a 0xf8422d873703aa 0x25244ee86330c62 0x2cf435f86c10746) (w 0x1324194835f1372 0x26d41ed863283ab 0xaae36086c513ba 0x1fdc1edc2950e8d)) (q (w 0x2d5a2c7c5b90abe 0x11544ee8631182a 0x10cc28c83870e06 0x163a22ac40b085e) (w 0xaac1ae845505c6 0x96c12c82570ec6 0x25c41081d504aa 0x222428388ad0992))) (q (q (w 0x22bc3fa88b31162 0x183442c88bf0652 0x20f41e685bd123e 0x3145a240978b4a) (w 0x25a062c30f0616 0x39d204bc8af1486 0x207c71842ab9d32 0x2f0417182551aea)) (q (w 0x216419482ab06ba 0x141c45684c9012e 0x22bc41e891f079a 0x104c73a42ab917e) (w 0xaac410825d1372 0x22bc42c8507115a 0x25c45c83cd117e 0x22d204bc8af1486)))))))) (q (q (q (q (q (q (q (w 0x25c155c8bb0bfe 0xf360768930812f 0x33b204bc09710e1 0xc3222acc7d0576) (w 0x248c4a489311696 0x182e097835f0d7e 0x1cd616082bd0c81 0x29124b1c9771179)) (q (w 0x174416e84bb08c2 0x3392522c2950bce 0x29460f58a499a46 0x2d9c3d44af98fee) (w 0x18942618b6d091a 0x2f0c2f58b610aba 0x216445982551ca6 0xf2456b4b45907a))) (q (q (w 0x132c34b88ad0a6e 0x3b456c8b95091a 0x1ea4674811b05ba 0x339c0f88b851362) (w 0x2df4205855f19ca 0x2d147438cc5131e 0x20f442c88b30b2a 0x2c6450e43c989a6)) (q (w 0x22e472988b50a6a 0x20ac22949b1907a 0x1734612829f144a 0x22cc2ef85cf0d2e) (w 0x22d429a8a1d08a7 0xf24415c9b1107a 0x358a1e4c8b909a6 0x2d142da898f0abe)))) (q (q (q (w 0x20f445788b30b2a 0x134c1e487cd1056 0x21c445788b912c6 0xec441943c9812e) (w 0x2874415c6971a76 0x2db2419c8b50b4a 0x1a5c69d8e730762 0x177c63e8a4892c7)) (q (w 0x15941d886249363 0xaaa5a2cbc30bd6 0x169441e88331362 0x20841e4891f09a6) (w 0xa545c043c9812e 0x20ce20985ac89a7 0x27442468e9b0d2d 0x335458e83210986))) (q (q (w 0x22d450e8595107a 0x14641718b8c9697 0x17a43d484cb0c4a 0xe1c5c28321115a) (w 0x157c673842515ae 0x2df43b1840b085e 0x95412d8e87198a 0x10be45985951696)) (q (w 0x28744a48aeb13f1 0x258a56bc35f0d7e 0x1ea450e88b31d36 0x2b5c575c321064e) (w 0x2b5e42c821d107a 0x114c14482e31331 0x287441e885913f2 0x2b5c12a8859043a))))) (q (q (q (q (w 0x10bc45b853515d6 0x22bc41e8859116a 0x114e74d882a885f 0x16a426185831639) (w 0x34ec246855313a2 0x22ec74d89998d2e 0x22e441e88b50bfe 0xc841af86c3144e)) (q (w 0x10bc45c825d115e 0x25c1e48871123e 0x289c4cc88ba95af 0x26661af86c30bfe) (w 0xc9c3d489631439 0x21644598e9b1332 0x97445a883d115e 0x247c56b842f1172))) (q (q (w 0x290c1e48871012e 0xb6a1e4c871115e 0x16d2217c2b7057a 0x13ec7254999842a) (w 0x3a6c3054a438a02 0x2b5e41e88590652 0x3a7c53b85251bd1 0x22cc56b82551d36)) (q (w 0x1f3448f8871117e 0x20f427d88ad0a02 0x8847364ad78792 0x36fc35f82f50ec6) (w 0x21641948bc10c16 0x35d457c4221907a 0x39b435f835d05c6 0x20f442c832904aa)))) (q (q (q (w 0x2bac11088b495d7 0x1f344568ad71172 0x140427d8a43112e 0x216445f83c909fe) (w 0x886155891f10e2 0x163a56bc08d12f1 0x9543b182e3086a 0x1afc5e08c6106ba)) (q (w 0x287404689791246 0x13fc3e688ad112e 0x20f445a850109f6 0x216445f83290792) (w 0x884410891f10e2 0x290c7278896886b 0x248c42c84ff0a02 0xf2412e8bc10d7e))) (q (q (w 0x88441084351172 0x88642c8871117e 0x18bc72985851171 0x304305869905ea) (w 0x1334498830d04aa 0x248c4a48e6d13ba 0xb2c35f86c11cb2 0x4bc41e860d0652)) (q (w 0x2c6440f443590b2 0x95417185351492 0x16f421a8bc106ba 0x22dc42c8329107a) (w 0x23455b44358556 0x225c21a8821043a 0x13fc52187cd115a 0xca41e4850109f6)))))) (q (q (q (q (q (w 0x247c4388859117e 0x2aaa110c221116e 0xefc52f44358a6a 0x10d42ae8bd28b1f) (w 0x22cc2ef8b0315aa 0x13ec11084358556 0x26c240fc91f0792 0x20f415584531d36)) (q (w 0x114e48f8221103e 0x189431485e9176d 0x22cc2cd8a771d36 0x9542f58af8903f) (w 0x3a6c53b860b0c4a 0x21c441e88b30b32 0x22b428087cd0442 0x247c42c83c909f6))) (q (q (w 0x3a0c41649b188a6 0x14d450e85df1166 0x114c40f89b1116a 0xf2427d8221107a) (w 0x7ac6924453923e 0x114c74482aa9363 0xf24110887110b2 0x13ec21a42ab923e)) (q (w 0x7942f58d24886b 0xb8c1908e891ada 0x9744b2835f0486 0x21c441e84351172) (w 0x248c35f86870d42 0x13fc44b808d02ee 0xf2452185010f9a 0x2084110891f10b2)))) (q (q (q (w 0x29dc54044358556 0x25942cc85a905c6 0x163c45c88b704ba 0x1afc21a8583103e) (w 0x1a1c4918717144e 0x208404681770d06 0x22b444b891f0556 0x13ec27f8a430f9a)) (q (w 0x20f442c88b30a02 0x88611083c910e2 0x5e40f280ed05bd 0x87462a897e8557) (w 0x140420d87cc886b 0x8841e4841b90e2 0x13245568e348443 0x114e54f85b48793))) (q (q (w 0xf9c021823b00d5 0xc3c31980ef01e2 0x196c4ee8acd02a6 0x1c2c381895f0cfe) (w 0x1fda021c11b065e 0x20f411082f305ee 0xdbc13d8e6280d7 0xf9e110806b06d6)) (q (w 0x207e17c82770e8d 0xdac1b7827b1d01 0x1eea035c22100d6 0x243a2ecc7b70bb2) (w 0x233a410c5fb0c02 0x5a2521c9130992 0x251428d4a5f9a56 0x2aae60d81d6953f))))) (q (q (q (q (w 0xb8255bc2231735 0x44005800f038e 0x17ec3664ad59b1a 0x2be61ab831a95d7) (w 0x2c0e32686750265 0x25a60bc89690489 0xc7c0f280ed0436 0x212a5a5c2db05ba)) (q (w 0x2ed25b3cc230abe 0x248c380868313ba 0x31bc28287649703 0x157c2dc4b8580fe) (w 0x145c23b8afe971b 0x11d45a04aff95a2 0xce223acaff08e6 0x1540b446b98d72))) (q (q (w 0x2d0603f89a495ff 0x114a5cdc3370f4d 0x2eae13f8ba78abe 0x2ed62e485cb0afd) (w 0x136c3cd85070f55 0x2741294bb79972 0x2d0612d8b4097a7 0x2e9a604c2bb0c49)) (q (w 0x104c3b74ba784fa 0xb7a3b7ca650ec2 0x2b746c34a658416 0x2aba60ec2db038e) (w 0x55c18d4aaf823a 0x11ac2f94c3382be 0x302e3048c0a988f 0x22621c7c38f118d)))) (q (q (q (w 0x145c28d84c9082a 0x317e1d884aa98ab 0x3346312862308ca 0x16e2672c563070d) (w 0x10ac674c55f04fe 0x228c61b89009a57 0xb9c427877e9ac7 0xb9c1748782909f)) (q (w 0xba6046817885cf 0x180447d4d6d81ea 0x9c40f582509aeb 0x328e3008ca29b0f) (w 0x9426f4c5f711e5 0x3702707c1eb162e 0x177c4164dc1801e 0x392e5528d8a9c43))) (q (q (w 0x512727c5df13f2 0x16a2729c011001e 0x16544824e598cae 0xa43204e5f9216) (w 0x132c5574e6d8686 0x39d650c88ee955f 0xc62741c25d11b5 0x9fc2da473d8e7a)) (q (w 0x23bc7044e898abe 0x362c6e0857a9c13 0x96c0418a4a9d23 0x3a662b085b89d2f) (w 0x158429a8e3d0b99 0x2c3e12e8b0e9c7b 0x3c74ec1c705b5 0x13d44eb4e9f8016))))))) (q (q (q (q (q (q (w 0x2d2a750c383070a 0x1c1c6784b4b811a 0x2f446784707961e 0x13244654bd18826) (w 0x13243b24ea3921a 0x1a2c3854ea58eea 0x33fe67f87e08d17 0x3a9e3da811d1195)) (q (w 0x3aa667889b712c9 0x2340bb84cb1cdd 0x1f6c75388cb1202 0x39bc6214ea78f6a) (w 0xc7a755c4cb1cdf 0x1b52729cdc11ca6 0x91226ac4d909aa 0x1e7c44044d983ca))) (q (q (w 0x1c2c4af85f702ee 0x3abe4af8c429d5b 0x2b32758c12f08e9 0x3ace5c0828912e2) (w 0x34ec246855317a9 0x8441414eb58d2e 0x229474388a28507 0x393e3848e4e9d6f)) (q (w 0xd840f282e305bd 0x86c1224eb98486 0x18c41f08b4e9d77 0x370418c43e18c5a) (w 0x144c5fd8628969f 0x3af63998bfb891a 0xa746ce81cd1cad 0x3b066c687469d7f)))) (q (q (q (w 0x3b0e00380090289 0x36e60078d8d1b71 0x1fca729c7091ca5 0x23e2762c141027e) (w 0x7940f382190abe 0x2c00880129d8f 0x1c004814a8027 0x3b2e03981629d93)) (q (w 0x16ca766c5e90c49 0x3492141c5b70506 0x3b3e31486970416 0x3a7274fc7091d3d) (w 0x13247584e9d8396 0x3b4e46789131da3 0xb3e16782d11589 0x2012168c5f7114d))) (q (q (w 0x7221b8c37106e6 0x3b5618c89ed1646 0x912157c2af0c5d 0x18925efc30b17be) (w 0x375446c4ed78be6 0x141428687ce9db3 0x1f2c28388989db7 0x19d40984edd9db6)) (q (w 0x3a4a063c0c70c9a 0x110425a41319042 0x178c3124441896e 0x20862cb8af08ceb) (w 0x2292578c4c911fd 0xf4a749c8a30b0a 0x14346e0800f1b16 0x1441da4edf8a0e))))) (q (q (q (q (w 0xed62db80b7016a 0x22d2770c34d1955 0x2eaa6baca1d1aea 0x4435e4bab9446) (w 0x1e9a771c00f0016 0x13244644ee58342 0x3a142e74ee7920e 0x28ac3194ee98b9a)) (q (w 0x3bb62f186229dd7 0x3bbe438850310e5 0x1e92778c5c70c45 0x8745924ef38316) (w 0x3bd62658430964b 0x1c6610e87190e9d 0x370277bc9cd0c59 0x31dc3eb4ef98422))) (q (q (w 0x140c4574efb8f96 0x3bfe08d81769dfb 0x3abc37e4f018316 0x2cba757cef50316) (w 0x395a781c3bf023a 0x1db2782c7090022 0x3c1e43187d91c6a 0x3c263e58e350ec1)) (q (w 0x1f643d9808d1e01 0x374a780c8631146 0x1f3c3d5808d0316 0x362a785c85b1132) (w 0x26fc6214f0d8692 0xd243664f0f8996 0x3c4e1a48cd89e23 0x1cf613e87090e79)))) (q (q (q (w 0x5dc6d3cda70fb5 0x3c56352895f0486 0x3c1278bc7091cad 0x3c2a78cc5070a16) (w 0x25e43f04f1b9886 0x10e44064f1d90d6 0x10e61bf83830a86 0x371278ccd8b1e31)) (q (w 0x140c3fb4dc58e12 0x244a790ce531e3f 0x3a7a791c8510bfa 0x29143214e9f8022) (w 0x3a7a522c1310bce 0xa1a522ca45141a 0x2343e24f2583ba 0x81416f4f2790ae))) (q (q (w 0x272410e8bde9e53 0x2f7e34386a10d06 0x231a331c21d0cc5 0x97c3b04f2b8a06) (w 0x2fac4bf4f2d914a 0x1a1c5ef86a10642 0x2fae2a2806297bf 0x2b3276fcedf1b16)) (q (w 0x1adc2db4f2f8316 0x3cc612f8c788d6f 0x374c78dcf1b0f45 0x130c69c89669e67) (w 0x248c51387010a32 0x6543b04d398d0e 0xf4c6a98dc09e6b 0x136c6784d539b16)))))) (q (q (q (q (q (w 0x18c2a28e9e9e6f 0x22a279cc3491e1a 0x394442c4f3b8bf6 0x285456286a89ca3) (w 0x27b407681e51d8a 0xb7416d8b230636 0xf461e881d8958b 0x3a7a762c5e719b1)) (q (w 0x27b40a24f3d8692 0x37e423a4f3f8636 0x14344f244759d62 0xcbc7594f418a12) (w 0x230c3fc888b002e 0x3ace42d87ab11a2 0x190a1e4c1950791 0x3d162f58f4399a2))) (q (q (w 0x3d1e3c981a710fd 0x3d260cb81910f05 0x1de2679c19719e5 0x1e143c4878115ae) (w 0x37ae6f5877e9e97 0x3d362ef8cd11ce5 0x35d27a7c50918d5 0x3d4628485111e9a)) (q (w 0x3d427a9c6010f29 0x1b327a8c34b05f2 0xdb41b5827b05e6 0x29843664f558362) (w 0x130c48586430bce 0x257c385851712ea 0x3d543b9807f02f2 0x3d5e1a580f50bf6)))) (q (q (q (w 0x366c13d82f31b81 0x6c4035836d06d6 0x29843fb406b8696 0x130c45c86430bce) (w 0x21624bac51712ea 0x257c4bc81770f3e 0x1d8c03f89750e16 0x28347ab88ad00d6)) (q (w 0x144468d834b0262 0x446c58f1680d7 0x3c00587fa8f3f 0x17ec3cb47fb8022) (w 0x3d4403589b292eb 0x1f72035c5090a0a 0x279430082f91e9a 0x144403589b38f9a))) (q (q (w 0x36f2035c34b0a12 0xbcc4d98a0d8322 0x60c1b6836b041a 0x1424288834b00d6) (w 0x39443028a1e80d7 0x1dc058840b15b2 0x41c1c080070046 0x12ac0dc829f01da)) (q (w 0x85c6698d0d05be 0x34ec4158c7d0762 0x3b3c2468d750bbe 0x144479e833f0692) (w 0x3a7a4d9c2f91612 0xdac0dc827b1e8a 0x144417c89b3175a 0x233c55787b89367))))) (q (q (q (q (w 0x3c442fd8e809e2f 0x3a844d9891e9e9b 0x35f416e4f518a22 0x6e46cc831b13da) (w 0x3d426bec36906d6 0x3d46282806b0a12 0x1f347abc6050fad 0x3d462848f511eb3)) (q (w 0x34040c8818b0eed 0x1ae0358f511a03 0xdac1b482810371 0x3d6e4f08e9e9ea3) (w 0x3d3a771c8eb1dc5 0x29341bb406b80d6 0x2b1a526c5fb13c6 0x1e9a563cd6d0826))) (q (q (w 0x2b1c79d4a4d949a 0x46c564496d92da 0x1e143c0808d0826 0x25b47a7c7770f26) (w 0x35024b6c5111a36 0x25b444b88b91ca2 0x278a4b6c5111a36 0x29340468d6d17be)) (q (w 0x34924bac23d12ea 0x3a1c31c820b1c7a 0xd2419f85b70b72 0x1cb2526c27d03be) (w 0x137c1c385370bca 0x35060ef859500c6 0x225c71ece511c99 0x257c6a08f0112ea)))) (q (q (q (w 0x102c219851b0e16 0xdbc0dc8a0b149a 0x346c287896d04fa 0xcfc1908511047a) (w 0x1b445ef8d6c92db 0x3ce46558dbd011a 0xd244b68dcb1d02 0x2b124b6c23d067e)) (q (w 0x9546cc82dd1b02 0x9ec522497586d2 0x25b41b583690372 0x34dc4d9496d8a22) (w 0x2baa4b6c51112da 0x25b417982f905ee 0x25b417982f70fee 0x1e1424d88a892db))) (q (q (w 0x104c7878cbc9367 0x32ec49789b3011a 0x140c7508e529417 0xbdc179851112da) (w 0x3c2c1df8f00949b 0x30dc28d870b12be 0x145a562cea70826 0x3ccc49187010d92)) (q (w 0x140c7508dcb011a 0x38cc3a846c98a22 0x24bc366849b0f22 0x3c3c678840b082a) (w 0x1c0465e84cb1dea 0x3ccc34189231402 0x1b2465d89b3011a 0x25b42818511149a)))))))))) (q (q (q (q (q (w 0x174a364c2f705e6 0x17dc55788a701da 0x174e3d388a91b92 0x1c0420989670a2d) (w 0x23479989231a72 0x3a7c50585030ba6 0x35f40dc825504f6 0x3a847a8836b06d2)) (q (w 0x1b24288896d0a06 0x22a42fc88a08ba7 0x14d424385cc9417 0x18e410582df1a4a) (w 0x9f42db85b91d0e 0x146c205841312ce 0x3ccc49187010a2e 0xd2419f8a0b011a))) (q (q (w 0x3a8436485d31e7a 0x259e288896d0a06 0x16dc74389571cbd 0x102c209892f04fa) (w 0x32f40468eab1e1e 0x3cf44b38cbb1366 0x140c75086c90ba6 0x315a2e9c51112da)) (q (w 0x2cb43218641093e 0x6e413d8e9f0bd6 0x140c750836b06d2 0x17fc45346c985f2) (w 0x23456249579142 0x18e467c806312ae 0xb7c1058c7d1a76 0x3b3c246848305ba)))) (q (q (q (w 0x1b2419f83491e7a 0x3a842e982f91612 0x144411e896d0a06 0x259e17c8dae8ba7) (w 0x19042f385f70fb9 0x1c1451385ab0b06 0x25b63bc849b0a36 0x25b43ef86c91e89)) (q (w 0x9546b0827b1962 0xdac1b487db0372 0x36ba364c5111ea2 0x2f74287496d8ba6) (w 0x2b6c16f85830906 0x34ec2a9820b0ac6 0x1c142ff8a270fba 0x12343eb84130a36))) (q (q (w 0x25b45848ecf0fb6 0x1b244a383491e7a 0x174c3ea87cb12ce 0x1fda2e9cd010a22) (w 0x25b636686c98bf6 0xd2c4f08d8d169d 0x1fea526c2f705e6 0x275c70147fb918a)) (q (w 0x17e438085170986 0x32ac3fd89791246 0x140c6e5808d0d9a 0x126c4344ac592da) (w 0x26cc7a58ad7169f 0x126c3664c57997a 0xbdc5268ac51b7a 0x29362e982f305f2))))) (q (q (q (q (w 0x1a944af82ab0485 0x2b161a58f5a8557 0x190c69cc2bb0e8d 0x1dcc24d87509a83) (w 0x145c28c89b3082a 0x35842618d409ac3 0x8f41438c7f158a 0xda41b581b10e16)) (q (w 0x29f44974ac58696 0x123426186290c8a 0x8443b7851b0a32 0x1c2c3998ac504fa) (w 0x6c412a8c6f0556 0x1444526836b06d2 0x2832526c5d30696 0x60c1b582f305ee))) (q (q (w 0x29362e9834b149a 0x1f5474f4a7d92ce 0x126c2aa8bd4958b 0x120c31487df0fae) (w 0x298c5f84d4185be 0x143c69a84e314c7 0x2b1410282111a82 0x14443bc89810fb6)) (q (w 0x6c43aa836904aa 0x75a562c34b06d6 0x7f41ee806d0cca 0x2a4201804f046a) (w 0x1b8412182410156 0x1c2c38086a50cd6 0x31fc3ef849b0a36 0x105456282a71e4a)))) (q (w 0x6c412a8c6f0eaa 0x53453e836b06d2 0x8f43bc85d30696 0x29343e587d30f7a) (w 0xdb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,1026919682362441744),(11,20771215915279992755492794126762762269),(14,8597119583838905966732),(20,134702725259445),(21,109413756493959),(28,954875282531164297),(30,128104380047494),(32,869298093920854161),(33,480499473145944359174848778923432426545168),(35,747805852612901954708832616486),(36,827043686533867342118183862342),(46,129207784038539),(49,1062978719843827886),(50,8117504253868194504717),(51,25942769225118331704186684376394212782683042488326),(52,703177750965524787600633831443),(53,76472195866917410792013871),(54,626459926679380030553078489120),(75,9298167937126775603286),(77,815247750492995727),(80,927837191354318991),(81,1099011912359174291),(86,53198639723788536736989320),(93,309514329630138465305336471574),(98,52174511276858908223245567086349860904),(99,1683603422718953213516427619811334),(101,127242468005662085500534803),(103,8117414157133615882380),(108,547230857286301562250231775387),(111,69289822828910869351608530264234631194),(112,1099011914909573335),(125,828762948898119827),(127,828762947891486858),(144,9335174031210079281335),(152,16644980950),(161,6973675491067398676618),(163,981886983952629915),(164,125903880405126),(183,1425454),(184,104575478007447634317598735),(185,8966176081197418266670),(207,79171347030045),(223,10847144912192706764806),(225,282280554095039643588122443794),(226,194621209362531),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(234,11419319741546961422224856298497859665496098856992),(235,14905419600110310195234),(236,92918531571846),(237,99515601338502),(241,136355885326525),(244,2028466290842674116885172300431366),(246,792729753027223687),(249,101717040808103),(250,95668787273862),(251,128105319817359),(255,1621361843598065703),(265,9187573052075306328274),(271,10994736874783114616842),(272,117660630597718),(277,102266259726474),(278,128654538793098),(279,1053944579198673062),(304,16617053857906804223007045228454756369),(307,29319808829438021958082586),(321,8892393607402158932112),(322,594274090083935931278956806284),(327,11289920813158069854226),(337,837769598330101906),(338,1089973376486105234),(341,1072111691360566120605158727694),(343,14020088505350335438901),(345,517249969341432039186687935647780430217282),(359,23878388113937700028153887),(360,133054732378190),(371,136352327213111),(372,10551893420373096783894),(385,9150454358654328406176),(388,10551785325185745502233),(394,10551929440923711389721),(410,123617277192009961460531234),(440,2914887322415409610766),(443,26296350451642499535708185),(444,14794739153262386675778),(452,9187577560621595115701),(455,827009836278876743022810619921),(457,12027736550504451858438),(458,7674777890850203615367),(461,1103505066156212320),(467,124523196739434889154707464),(471,136903225057464),(474,72845455270037576767119496),(480,14942159955973048975366),(481,20771479611373918284407259527203119136),(482,12175328513094859710474),(483,1630361895557636173),(484,309514329630174494103362068497),(486,10552217703737335218207),(488,8670956114573656211590),(489,8670987648019868237962),(493,8965946382771740328104),(496,517249969260297448407461202620828797698114),(497,963856087935885343),(499,7896044221049846505558),(510,623997044361407790160098787528),(525,1013427576788140065),(528,1085492868750647503),(529,1026937277300465809),(530,9335137998015148269772),(531,1053908840372248633),(532,8892272009660383608988),(534,1085492869623087313),(535,103916131229862),(536,104576031414278396255133725),(538,32340979549718945017839630),(540,76171219020333387930517648),(544,57491443542417847953778846112267059206),(548,12470512451469814947858),(551,1012654900665982928595003260938),(553,76171514199765414210633904),(554,623997044361407790157951033511),(561,133605831123122),(570,460560846300209164299276648479),(572,10551929462364255281166),(575,119861331779735),(586,123159664599129),(606,1139547609755197624),(607,9335174031210683580598),(617,1139544311555612853),(618,123314123386407213708361757),(619,11585037196439035723823),(620,1360178899841269774),(623,1139536064883155144),(624,3481963),(627,1026944424931295389),(628,1139536065151606984),(635,1135030266232520860),(636,12987016787981636993041),(654,2535581007247682056356713288040480),(665,15089733908562725388294),(666,1917155),(667,1982691),(668,3579064710499651502097),(676,123159866687693),(685,13282196222757367775272),(690,131957033337000),(691,9150670557827808493768),(695,13355929156955920621615),(703,1121530463943147702),(711,109411771653779054783848495),(712,2515288693821595332952751874785324),(713,13429788193594314203180),(718,138554573168874),(719,131957302051020),(720,76171219020335037466517712),(721,138554573168844),(737,4612203982417885093917),(745,626459926679380030557038321711),(748,9298248970029465772060),(750,13724918087124272185396),(759,9150688575525389566132),(760,76473708765688922161774772),(761,9298262511619103187123),(762,1135043461982617780),(773,3732416480631746550397719739105311),(777,37783396411922745173442592),(794,8458074324795364698291946002014234),(797,1139547611096924190),(803,14351864145614343323654),(804,106389936675052951844421657),(805,14499438098204019736582),(806,14647012050793696149510),(807,14315123789751604543522),(808,14499591230488700059682),(809,14647165183078376472610),(810,15089887040847405711394),(811,3023169),(812,3514655),(813,3547451),(814,309519165923766794971811274812),(816,3318025),(817,32340979549720044529565710),(820,3481873),(822,14794739135668052885538),(824,3449113),(825,3547417),(826,1121529912375050421),(829,3416349),(830,1085473625216540847),(831,3547421),(832,3023135),(836,1121529912375050407),(837,1589853683737419790),(838,14499591248083033849922),(839,3187015),(840,3186983),(841,3219763),(842,14942313105852063088706),(843,1139547611231617208),(844,36272091640008663909163026),(846,750248187656341085507639566350),(848,3481903),(850,3547439),(851,3350845),(852,711649014735487006),(854,80273610948710),(856,282280555275775397087943393298),(857,57124143269719434202447886),(859,126039408962314107372666940),(860,2515266397298923014271456770277404),(861,1089951383434608754),(862,1080944184179867760),(867,3547457),(868,117659825143929),(869,963849491604750369),(870,136351522816120),(871,1058448728514674830),(872,128654941421674),(873,116560246251666),(874,15052993570294320398402),(875,2842959),(877,623996742093032376757084848328),(878,3187019),(880,3383631),(881,11585118278274758623261),(882,3481935),(883,3514703),(886,29319698112943135964528654),(888,3449175),(890,131957033336999),(891,1121529911972389045),(893,3514715),(895,837771247530205330),(899,279807093454708262015361998880),(900,125356406628520),(905,2434149150677748454006948261855266),(906,1860046026913169450),(907,3416427),(908,264948790484262715057731133471),(913,2271899778577775247328590166507564),(915,86441553801713006451875865),(917,1085492868750647441),(918,1139544862318485724),(919,11806208973589243494429),(920,133605830336563),(922,139104060121269),(923,297140974714950986839901093940),(925,1085489020191482032),(926,4888640139334331138165801559138478),(927,8633918497494601515146),(928,109411771653769707727052827),(929,34156139261156903793066016),(931,828762948696916136),(932,1562766664964194318),(935,12765561280205473407007),(939,101167351906343),(940,9335174031210616398039),(951,1080977169931051089),(957,80273610948632),(958,12986944725439260139545),(974,133605831188693),(975,8966144560399012757672),(991,24181431311140196295327758),(992,454667425350373421740721181635997675683870),(1009,8707921672962785788108),(1011,819735405792378934),(1013,837749804301860922),(1015,105565197238336),(1017,927821796849270862),(1019,117659825143894),(1021,119858848399450),(1023,1008886590141939808),(1024,7822338331537795268742),(1026,23879015370781403396653070),(1028,8965959894120512471208),(1030,9298244509318241714380),(1032,1292583126337929242),(1034,309519165813032273038830600224),(1035,138550546071676),(1036,544757697290793402271590924428),(1037,1094478076094898330),(1038,111225787599529900205940815),(1039,75264524470949539472613544),(1040,1085496716571312273),(1042,1121529911972421813),(1043,5132066197314388150353245138157755),(1044,626472924476876542457211945160),(1045,9335174031211018780849),(1046,9003105606939157643476),(1048,950360688727310483),(1049,13577312602189237706800),(1054,14362787926),(1063,136351656190009),(1162,8264925050529462878257),(1163,13429788191944845393964),(1164,8855301942176215605295),(1165,12322934001327489499206),(1166,125359158403281),(1167,2031830),(1168,2031798),(1169,3383583),(1170,1445673074652528654),(1171,1445673074652561430),(1172,1117015860474355808),(1173,136354475065433),(1174,1445681871819456550),(1175,1117024664016519257),(1176,10551947470165694996502),(1177,5801383230797183359292692140400662),(1178,136354475073632),(1179,16644833376),(1180,19647110820264355939139598),(1181,103366643826715),(1182,3383599),(1183,16644964464),(1184,12986944725439260139551),(1185,2892063),(1186,1589788262728384526),(1187,869298644481982494),(1188,3383611),(1189,9298276039463033012434),(1190,1080943082252017745),(1191,824256599686439062),(1192,100617260703894),(1193,968374537145409671),(1194,100615380738099),(1195,16242032718),(1196,1026940026280878283),(1197,15704465514),(1198,1139544860908757149),(1199,3547423),(1200,103366643630123),(1201,76473745663674069051441309),(1202,11806425149669892284448),(1203,869296445190291486),(1204,14206428078128464511811598),(1205,16644522042),(1206,136353804615848),(1207,136354475982944),(1208,101167352135703),(1209,12482961466),(1210,2542583074217449642266133141498917863380099104),(1211,1753209),(1212,10551947470165694996494),(1213,86441775180659589822799886),(1214,16644751542),(1215,11142315338119512449038),(1216,8892199937224012447774),(1217,1008911880251637793),(1218,1094477525801844870),(1219,14630723674),(1220,1135043461982617785),(1221,13423141001),(1222,72846340947968885637120134),(1223,1062978716488294539),(1224,1364608281359892494),(1225,10551974489564368805902),(1226,837771247731761298),(1227,2629947),(1228,1085497264984948905),(1229,1139543212648366288),(1230,1445681871819423758),(1231,14508844000472858901004302),(1232,1139547611231568050),(1233,1139543212648317130),(1234,19647258394216945615552526),(1235,851266649557827642),(1236,29319845686869884500361230),(1237,3121505),(1238,37783211944482009084559392),(1239,1121530463808848073),(1240,73146875104243433854066857),(1241,1117005963795832910),(1242,3514721),(1243,2892097),(1244,309514329630138468605683433504),(1245,1085473625417785504),(1246,24181431311148993462222862),(1247,1292586425543950368),(1248,3121473),(1249,3383643),(1250,2892123),(1251,27808651491857247890653210),(1252,3416379),(1253,2580767),(1254,3121499),(1255,2028448957264014187371642338213922),(1256,29319845722916825407553568),(1257,1139536612692541596),(1258,1414228693312036890),(1259,16980418780),(1260,138555109851260),(1261,12765628834750780792858),(1262,3416445),(1263,14315123807345938333762),(1264,16980418748),(1265,136353804664890),(1266,136353804435486),(1267,136351656951838),(1268,133606032556210),(1269,16309330098),(1270,103366643826827),(1271,1058448728581857446),(1272,1062978718233223343),(1273,136355683762240),(1274,133055941099616),(1275,1085473625686343855),(1276,1139547611231699122),(1277,13577884559340772655128),(1278,2892111),(1279,1589814654229069838),(1280,3416411),(1281,9298028305192797995054),(1282,1139547611231748312),(1283,2744607),(1284,24181431293125797785845774),(1285,16644685902),(1286,810740298413252639),(1287,1134992872366907451),(1288,837755299443515453),(1289,8929061886975671803965),(1290,783706608773414958),(1291,8265123215508995563547),(1292,16309330130),(1293,9150670557827808231592),(1294,16242098279),(1295,837756402579324955),(1296,869297544702107818),(1297,16711983288),(1298,132505715417264),(1299,3481969),(1300,1914091971019407408),(1301,1135030266030686301),(1302,138554573168849),(1303,3383659),(1304,11585037196439035699226),(1305,11806208971939372072977),(1306,19647110820272602746191886),(1307,6494024117452704669832),(1308,37783211921949166198521888),(1309,981884780365078567),(1310,1135011022429954204),(1311,1135039612953886896),(1312,102816753819802),(1313,9298276025712023183453),(1314,76473708639559541937594536),(1315,1121528814205796553),(1316,828762948562706598),(1317,19647258394225192691040270),(1318,626459926679380030553078489119),(1319,1288114707726852118),(1320,828762948562706601),(1321,129207784136843),(1322,1139543212648317098),(1323,1360165705768886314),(1324,1008906378532102201),(1325,96218677321870),(1326,1139544860908855477),(1327,586850076478031976435410927754),(1328,1085473625686335657),(1329,5131994380164841107525385347923985),(1330,1049439880529387670),(1331,1139544860908855483),(1332,8560226104488653357120),(1333,837769598330101899),(1334,14020088508102268911676),(1335,13577366650333239574576),(1336,8965959893570152480902),(1337,7084252354570109820987),(1338,1026942225639629000),(1339,1121521666642092236),(1340,7708108003858232444792497196466208),(1341,1090000867967975594),(1343,874060931337305936670510252112),(1344,136903694680169),(1345,136903694032953),(1346,864792845495984296),(1347,9187577558973133029576),(1348,1121515066820534441),(1349,136903694622889),(1350,1058442130840731787),(1351,824256600021844102),(1352,106115020226720),(1353,9298280542513307254996),(1354,1094477526070509718),(1355,1094477526070542490),(1356,139104060383445),(1357,8043744272225300602907),(1358,1099011914909311159),(1359,29319698112917294823948302),(1360,12986944727638752886809),(1361,1121530462063894697),(1362,136905573990569),(1363,8154384215269987958920),(1364,869290945081884715),(1365,16617195810009183558124995084640542726),(1366,1292586425544015904),(1367,29319808829410534100279318),(1368,1094498968359362743),(1369,8671001163217602461900),(1370,2842911),(1371,846779546028187787),(1372,1292566082363932698),(1373,133597307232307),(1374,11806479192865420607517),(1375,1085497268139204777),(1376,13356005721448725102666),(1377,27808651491856696322809878),(1379,2292152472179838242480248364195865),(1380,29319698112917294823981070),(1381,869296445190422574),(1382,10551803340134145040406),(1383,1562802403186245664),(1384,29319845736440270149648410),(1385,626472924366164552817562976456),(1386,8412557571359268733078),(1387,86441553765684210439553055),(1388,29319698112917294823981078),(1389,13577312604388730871887),(1390,8966176068551893532811),(1391,1589832798117167152),(1392,12987052816778924392473),(1393,869295894494970001),(1394,97318457368710),(1395,1139516820946149533),(1396,14020088512500852293692),(1397,136351522816087),(1398,1873550777474809888),(1399,65289927305010855409795206),(1400,1134963187700703323),(1401,1032515441575152628765896966170),(1402,309517654212968340240143351840),(1403,309517654397557380915957006361),(1404,76169411027718040785748122),(1405,8265136760399987286172),(1406,8966176068551625236614),(1407,66497856824778177679360139),(1408,37782510927659966457446429),(1409,1825580289944514897476308764278790),(1410,134156726722611),(1411,1099011915446427863),(1412,1139547611097211064),(1413,34156139369260888915304480),(1414,1121523865061089449),(1415,111225344855148633803726895),(1416,851278747542053002),(1417,1562802403186180128),(1418,1121523865060974759),(1419,824256049930616982),(1420,1121529913046130869),(1421,10551893412126692425745),(1422,1139547611231781084),(1423,1121502422503768094),(1424,75264598406563314047271062),(1425,101167352135815),(1426,94904624852840169098043423),(1427,24181431293125797785845777),(1428,240188175867049786649616834577),(1429,3579082724901046706193),(1430,1121530462130938039),(1431,34155069322960886986653713),(1432,10551947485558790660121),(1433,1094475876803010707),(1434,9187573029531962040467),(1435,1121529912375042229),(1436,828762948696940713),(1437,12322888955985366491143),(1438,309514329630174497402702397472),(1439,123616834470152191827386402),(1440,19647258389713345988182033),(1441,114856845130878787506634812),(1442,76473745650139080577949864),(1443,7464753749122787689680940827271182),(1444,792729753094414482),(1445,3793266213132243371076600690114591),(1446,76473450479738995181469900),(1447,9150422783422915624985),(1448,10551929440373620023313),(1449,15975272198044228198417),(1450,1121502422705299616),(1451,2434178864865468816020628893401122),(1452,1121529913046393045),(1453,136903694131257),(1454,34155991687204313848217632),(1455,12765709898993713274909),(1456,1139543212648267957),(1457,66498742345067554189582476),(1458,1085495067505270953),(1459,9187527987488172671030),(1460,1094477525197996179),(1461,1932097572630626384),(1462,1139536064882999453),(1463,11806353092076122865689),(1464,1878069771875745884),(1465,14020088509751939129436),(1466,2271899778577775211286597128749090),(1467,1085473625686147217),(1468,1099011913835520147),(1469,132506990485703),(1470,132506990485680),(1471,1139544311555875029),(1472,710652844971044110869247524896),(1473,1504253408134668358),(1474,5829819695119737282575),(1475,1715924790516842528),(1476,37783211944482009621430304),(1477,117570471193471488694116358),(1478,1121528812326486185),(1479,1504313881341321230),(1480,1950076232918056982),(1481,76171477324280667164786862),(1482,29319845686869884500394006),(1483,1139543212648243401),(1484,5132051339918259620950751416254652),(1485,7600761188634916823101),(1486,1058449279075721355),(1487,10588994098295986184221),(1488,1094477526137757862),(1489,101167351849095),(1490,9298240006267967611082),(1491,76171514199763212838568105),(1492,2150183021712667094620374800023562),(1493,9298280541960329830545),(1494,1121502422705299632),(1495,1085497266528592017),(1496,75264044968212307621019794),(1497,73146875099734884410867846),(1498,1121529912039489715),(1499,9297861643417470869534),(1500,1121521666105204940),(1501,75264524660127665212891353),(1502,9335119983616638746824),(1503,11806479192865622130720),(1504,11806479192865622065184),(1505,1139547610493149365),(1506,1139547609687875765),(1507,76171514204266814009647305),(1508,1121530462130856117),(1509,1121515068766740661),(1510,842273747780214938),(1511,1950085030084952078),(1512,34155991763780352463994912),(1513,932341341542989959),(1514,34155991763778151360233489),(1515,8965964399367460831366),(1516,240188176272918691969226989599),(1517,10551929440923711381518),(1518,76473745663678469782593736),(1519,710635920009830720334532567054),(1520,1139547609419415733),(1521,1139547609687883957),(1522,1139544861915709645),(1523,1121523865061171369),(1524,76473745654662473696542925),(1525,1058471821681574062),(1526,9298280542513306992820),(1527,76171514204269013099806900),(1528,34156139337730741036646417),(1529,963857192078991494),(1530,34155991763778153507848224),(1531,13624279181),(1532,12765561280206010277917),(1533,911199131335221672207444549680),(1534,116009685147786),(1535,124807120543915),(1536,14362787894),(1537,846779546028163211),(1538,1058448728716075162),(1539,819708462119526429),(1540,1121515066820567219),(1541,1491031),(1542,1058448728715903115),(1543,4464548965583463874585),(1544,1445681871819456526),(1545,123615100291544634567647238),(1546,114859759342597481028821024),(1547,117269494144196338226946082),(1548,6977446036167375821851960610578439),(1549,122407096840658888262115334),(1550,343045836853263882442530288901804912689286),(1551,11806208973589042167833),(1552,122105197422654854925770786),(1553,100067639099446),(1554,133605831155925),(1555,1067481219825541326),(1556,1085463728873414798),(1557,1058449279075868826),(1558,981904030141407378),(1559,1139544860908757171),(1560,1085463728604979342),(1561,995398333932773533),(1562,981904030141407383),(1563,34155733468823776722681870),(1564,1094478076094660755),(1565,869295895300276381),(1566,7121294492848293650486),(1567,1121529913046163637),(1568,869295894964723857),(1569,10551947455322220896270),(1570,1441255788969852960),(1571,9298262516566905512115),(1572,1135012671898673308),(1573,98416425255046),(1574,8966135548799832473746),(1575,16616688737389691836617105506075492358),(1576,788210208669253766),(1577,981838051121045537),(1578,871575681714698272472981307409),(1579,389324238247498315707290518120214863020063),(1580,76473561110659443088392348),(1581,1121523862913589427),(1582,15369437304),(1583,1049461873044013268),(1584,96718677547955175890878481),(1585,9003020029747459407968),(1586,129207784546474),(1587,16912924796),(1588,12885614656),(1589,14362869824),(1590,711647911263723535),(1591,927828394320977935),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1595,12322888959833724805134),(1596,13577312602188029493265),(1597,16107618416),(1598,1121530463741477031),(1599,139104932995265),(1600,1876150),(1601,1753270),(1602,7600896314770914394139),(1603,113261912318030),(1604,8855274911783164182555),(1605,12987070831177165439005),(1606,160949132097932079029763121166),(1607,1121530463204548777),(1608,16107880560),(1609,12215107614),(1610,12322934001327489499150),(1611,911186135677808726171221499951),(1612,123159664451680),(1613,1135039063265132714),(1614,7600923336362504347663),(1615,711622073479012382),(1616,8929021365024385925136),(1617,1089970077145645143),(1618,8412584591307564245127),(1619,73147133340642768407642226),(1620,68915892971992665942253714),(1621,102266662355002),(1622,1026919682899566760),(1623,1058449279075877039),(1624,98967322083358),(1625,76171477315281164759933111),(1626,102816753819818),(1627,101716571013289),(1628,1134992874514653275),(1629,1116978476005138460),(1630,1117012560865607769),(1631,833266548525547670),(1632,8264979100320718872634),(1633,1860030631871332366),(1634,1139543212648366256),(1635,12322906976431257542726),(1636,12322906976431257542670),(1637,128105386942614),(1638,1121521664494346375),(1639,12986944725439192760337),(1640,9187577550176570228920),(1641,1121502421899878560),(1642,1139547611231781052),(1643,869297544769216672),(1644,1139544862251368636),(1645,833262699832221838),(1646,71032730812578761746538634),(1647,9298276039463032750258),(1648,8633787863964255625246),(1649,36574175493945280184918033),(1650,9187528012779088347305),(1651,9335115476167445512380),(1652,1121528812326428817),(1653,14362820666),(1654,623997044361407790157951041703),(1655,8265100726655300206736),(1656,12987016787981905813536),(1657,86867928686625),(1658,1053944579802652841),(1659,8892141388778314014750),(1660,16443531443),(1661,1139516821147680944),(1662,10604142622),(1663,9298140884736309698590),(1664,86871888371745),(1665,37783211921949165929889821),(1666,309521584070576447957808676896),(1667,977399328988913830),(1668,16241639454),(1669,8043694749126906568850),(1670,1121502422369714342),(1671,1121523865061171383),(1672,1031447472318914647),(1673,136354474958935),(1674,869295345208991904),(1675,869295345141883040),(1676,134704335896755),(1677,136354475982937),(1678,963883576465236046),(1679,1103483076057931942),(1680,1089994262777110615),(1681,96768768655499),(1682,8929061902373466046630),(1683,15828256725347812728861),(1684,7121294485151041167390),(1685,1121528812259319953),(1686,76472675504782428916056208),(1687,128104850071694),(1688,9298280541963685331113),(1689,1121524963029229674),(1690,1044958273215070297),(1691,136904567423190),(1692,9039733359066578534568),(1693,1139547611231748280),(1694,112163810410637),(1695,7121262966551994310710),(1696,21194171321885165867426651638061558336220219777041),(1697,12987016787981637378080),(1698,18112759891526742782501747786997104674),(1699,1634859997224173600),(1700,1139516820879220912),(1701,9298086833846011830353),(1702,869298094457921712),(1703,68915893008023661917364392),(1704,8375691105909326872751),(1705,8670951612624034660490),(1706,129207985979598),(1707,73146875086226835918618791),(1708,16175112368),(1709,828762948696760467),(1710,9187577558970179969174),(1711,7121168378859754864656),(1712,106394622638968621897580576),(1713,4868357723078377316510569353969678),(1714,869295895300268189),(1715,6789226074074862731402),(1716,1121523863249158325),(1717,8265069165717538734161),(1718,86441406191725022686732313),(1719,711622069653323793),(1720,9187523484988258820246),(1721,1094475876803190950),(1722,1982678),(1723,8412584591307564245134),(1724,8412584591307564245094),(1725,309519165923789311318398599185),(1726,37887541679421515087973717128437285020),(1727,68915893012529460567990440),(1728,846779546229465235),(1729,70729281732942006387622062),(1730,4543804501660713827417859042705548),(1731,824254950418817166),(1732,8965959894120512495790),(1733,15235186856),(1734,1026923531660058792),(1735,8412526037914667270278),(1736,9298249016208954138736),(1737,869298094524981417),(1738,1121502422705234089),(1739,8412557571358597644442),(1740,68915893003520062491336849),(1741,1094478076094898346),(1742,1094477526137757831),(1743,8412557571909225865351),(1744,18777373889419200718953653516160606242),(1745,75263934283211826116313222),(1746,1657454962584387632),(1747,8855148803289835233310),(1748,968375087236792467),(1749,7121285486749288890539),(1750,977367990692626566),(1751,16644292638),(1752,623997044361371742119478616244),(1753,1000293335139089261252850286626),(1754,1022419932166873258),(1755,136904432885943),(1756,76472970648196653763477643),(1757,75264635255001721230229672),(1758,12080971800),(1759,2292167328366708793777896890294289),(1760,125356406562984),(1761,68915745411550324989280394),(1762,9298276039463166967976),(1763,76171292622637906039046322),(1764,14429143118),(1765,113261778632782),(1766,927841584031326247),(1767,828762948898177171),(1768,981870484633411611),(1769,86446239585456102966550542),(1770,8265123242997524987979),(1771,12322888955985366671374),(1772,16242262122),(1773,264946977058585753522872246294),(1774,1139516821147631786),(1775,1085466478055383208),(1776,100067639099495),(1777,1982551),(1778,1982519),(1779,1139544861982597307),(1780,16644874355),(1781,1490968),(1782,14630469687),(1783,1491059),(1784,123157383282784),(1785,66498447197151379519078544),(1786,136355684024416),(1787,711654509138894875),(1788,6862891406993494630427),(1789,963872585442344983),(1790,827014676003959742973000204302),(1791,1008885483583037465),(1792,225322920576877649162462814225),(1794,12080971878),(1795,1139516820946329760),(1796,133052987932786),(1797,460561452496959772361404833824),(1798,264948488215770193770485899281),(1799,824254950418858126),(1800,13023757126250176700438),(1801,279803768724178316658479456278),(1802,869298093987979409),(1803,1139544311555645621),(1804,11806425149670160719904),(1805,1008859097451470879),(1806,11806208974138932191257),(1807,1008889338719428704),(1808,76473745663672971553325268),(1809,138554573168781),(1810,1008911876089978911),(1811,19647110815760756311769105),(1812,16711983320),(1813,86868264230945),(1814,869298093920878737),(1815,1099011913835569335),(1816,6789226074625692450975),(1818,86441553675605619815735313),(1819,264946673646399610962649014289),(1820,11806461196059701379097),(1821,73449143430113391803678865),(1822,5801299041201998267590826514448415),(1823,123315045737123898500644930),(1824,1288112508703596570),(1825,1008923970047057953),(1826,1058442681200525451),(1827,106390084321065885076029457),(1828,7895909093815544946774),(1829,1121530462869323956),(1831,76473745663674070930456744),(1832,7896044218846057586715),(1833,68916815340722097963122844),(1834,13577312602188029632529),(1835,8966135553199758000274),(1836,1445717610041507888),(1837,104576031414278396255363103),(1838,15200626076827052007456),(1840,963876435545997493),(1841,7896075762190894997590),(1842,18136064199188363872485390),(1843,963817601472126993),(1844,1121529912375124149),(1845,1121502422235340957),(1846,1139540460647669941),(1847,264946977058585738679398146062),(1848,12765583798204147130397),(1849,1139547611231649980),(1850,15369650290),(1851,195614173465484308626752667679),(1852,8892357585753643548848),(1853,72846488431829688939323532),(1854,1121502422705283232),(1855,14020088509750865256508),(1857,8855446014478036377647),(1858,950361788171845811),(1859,1139543212648169648),(1860,1121528814205477009),(1861,9003105611337204154580),(1862,1292559484488859662),(1863,8458366497383650357368226083987487),(1864,1062978719977996456),(1865,8855491110951476633678),(1866,8458542304514273450104985848602655),(1867,23878683284360327426474001),(1868,1085481872895901865),(1869,1121513967376064598),(1870,828762946549137542),(1871,1026921882392625320),(1872,1139536614840287388),(1873,9298239996914467348573),(1874,9298140877039728304144),(1876,279803768724178326555694850080),(1878,58656080002175292818025153402232889358),(1879,32342344752912628957028366),(1880,29319845736439718850330655),(1881,2810232852477547639485595339878653364701233183),(1882,5132066197312469189003489245921297),(1883,76472232863998246252265550),(1884,6491118844266153468700924303376398),(1885,1360181098864492558),(1886,1069655456363750347394532450352),(1887,601704753445912548736354107530),(1888,8412557571909225922728),(1889,981871590655615111),(1890,9335147007963584495797),(1891,5050775606442694630595751628365863),(1892,981886983952621703),(1893,66498483964537087903039633),(1894,1139547609419653304),(1895,626472923480504640305651679401),(1896,37782510941182860168790047),(1897,5111781304270591319923034173997087),(1898,6936818046012461826194),(1899,623997043402050974995499638963),(1900,8634085152673193787467),(1901,13892272158),(1902,6040436766),(1903,8670807483141904990367),(1904,9334903783892463099962),(1905,131953476305008),(1906,7600761173241754034209),(1907,9298212975316300472413),(1908,9003105606937009897652),(1909,940910600448647946072283250748),(1910,1121529913448792245),(1911,105559156768832),(1912,9187573050975391776947),(1913,7084252339176946802719),(1914,104576031436796394391986205),(1915,1562817797959811164),(1916,1049464069583937707),(1917,100952906707996479672533006),(1918,123159999938646),(1919,10551803340134145040398),(1921,279806791001833856837592784913),(1922,73450656274819710834868392),(1923,5801348558803643731001742065000480),(1924,5801279225698446264863704062746656),(1925,5801308950768048777652101878333487),(1926,1139535513248047272),(1927,29319808793381737081315342),(1928,9335169500120178032760),(1929,9335151511563211907253),(1930,8782877617357913024862267493269518),(1931,5030577370715277311384546957320214),(1932,1094500065857568927),(1933,3189303323845227978463814813693004512841949198),(1934,708177871660773671217211375630),(1935,120408604213334),(1936,68915671611057732838457430),(1937,138555109589116),(1938,1080963428250927248),(1939,7600896314764337471503),(1940,828762948629766294),(1941,14429241434),(1942,8855364976073895190575),(1943,10551974491763392094230),(1944,13577312602188029485073),(1946,7600707130046225326111),(1947,106390084321065884270723101),(1949,136353266982990),(1951,65893393987040002270527634),(1952,16644694046),(1953,76473745668175471400419512),(1955,1080969471202172961),(1956,105559626096671),(1957,708167596529302829295919693848),(1958,9335169511665318731944),(1959,39881018510486674731412670649995616280),(1960,72846045642424524180013212),(1961,16241057816),(1962,74960522106096806515581048),(1963,10603913246),(1964,14362591262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049199,get4 s2049199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b40c1896706d5 0x1b62e9834b149a 0x2204054c5ff10f5 0x3b454a885283fb) (w 0x17dc0bc89791102 0x29a211ac70b12be 0x21c21eec40b0826 0x21cc6b685d38a06)) (q (w 0x146c385823512be 0x854441849b07ba 0x1e0c17d820d040e 0x25e442942359e92) (w 0x1c2c756895f0ccb 0x138c24d851710e6 0xbd432188830986 0x8d43f782bd0582))) (q (q (w 0x3d2464e878310de 0x19ae035806d0f8e 0x140c5e6866510e5 0x35b40bb8871022e) (w 0x17ac2f389f28ccb 0x1f4e28b84c30c86 0x123424d8be11105 0x199449187010fa6)) (q (w 0x32743c1886f069a 0x1ac03687c71e92 0x269c4b049678cd6 0x7944bc824510a6) (w 0x45c28182df10e6 0x5e40bb887101da 0x269e352895f1ada 0x27ce43d85f91105)))) (q (q (q (w 0x1d7c13f83dd0abe 0x146c209841510fe 0x29363e38f4910de 0x126c441869703f9) (w 0x269c3858a4d091a 0x18ac33589670fde 0x3d2464e878310de 0x19ae035806d0f8e)) (q (w 0x146c43984910ba5 0x35b46218eee8ba7 0x21f408d8a3092cf 0xd0c43f8b6110a6) (w 0x1f4c20984c30642 0x1a0c4e4851b0a2e 0x1e944b389230e02 0x1e0c64e8f490cd6))) (q (q (w 0x1ac03687c710de 0x269e17a8be08fa7 0x1f4c246849b1106 0x1f4e035806d0f06) (w 0x9fc1ee82170769 0x104c20a887f0ebe 0x3c3c2e943b58816 0x1c043e987ef076a)) (q (w 0x1e940dd89671246 0x1e0c64e8f490cd6 0x1ac03687c710de 0xbe448f406b8a22) (w 0x247a036c50b15ce 0x17ec46743b58a16 0x4465143dd915a 0x3a8428587f71e32))))) (q (q (q (q (w 0x1b6283851100da 0x6b47928c7f1489 0xbcc1a48d4d06d6 0x1b6285823d00da) (w 0xdac1b4817d1e51 0xe3c3b245d385ee 0x19ae0d68ae2871f 0x22d42658b3b00cd)) (q (w 0x22c442c8a9b0ec6 0x1e1c3d487f51112 0x1dac2a98f308fa7 0x35d43028d3b11f2) (w 0x22b23e9c6e10fa6 0xe3e37087d3071e 0x3cb44508eb51439 0x289c1c78761114a))) (q (q (w 0x1c2c38087050cfe 0xed4584876f0a36 0xc8457381f90a0e 0xbdc33585d3067e) (w 0xe3e285850d00da 0xe3c2468ecf1a35 0x77417b85d3067e 0xe3e288850b00da)) (q (w 0x1d4a009c7690025 0x67e0cf8777034a 0x1b417b8ae70cd6 0x142c635406d871e) (w 0x1ae035806d071f 0x257c6d78ad71955 0x132440b406d8e16 0x1f4e03687538a2e)))) (q (q (q (w 0x3d04458ce350ec5 0x215a4b3cf090a12 0x29164f18a318a12 0x29366e585090fed) (w 0x28c442c47d38fa6 0x17ec76989e29463 0x1fc3ae4a6988e2 0x29a47a04a7d82f2)) (q (w 0x1f4c562c4710a1e 0x244a3e9c4af0a22 0x36f2571c7990936 0xbe41798f550936) (w 0x2c240368d609613 0x14244d98ae30992 0xbcc28887d31a36 0x2b5c6d7406d85f2))) (q (q (w 0x3c6a3e9c70b12be 0x372a59dc7c51e4e 0x257c2578b3b0fa6 0x10a651c5170e16) (w 0x1fd444487a91c6a 0x3d045188787117e 0x144451583ff0a12 0x328c385895f095e)) (q (w 0x12bc2888a2b0a2e 0x1f4c4af8b3a8feb 0x36ba3e9c4af0e16 0x18cc3a6895f18ae) (w 0x315e65d84af065e 0x24ba5a7cb4f0f01 0x33c42c1840b175e 0x1f4c62b8d610a32)))))) (q (q (q (q (q (w 0x2d3c68d85091366 0x14445158ae30a22 0x11d47a04baf895e 0x2ebc3fa84710a1e) (w 0x1444257806d1456 0x1fea036c2f905e6 0x372444b4c579e3e 0x27946b687969947)) (q (w 0x1f824f2c4710bf6 0x2792701c7991ada 0x372c4f2c70b12be 0x17ec7aa87729c67) (w 0x38cc28d8e4d882a 0xbcc17c806d18ae 0xbe41798c571e76 0x29a44564e3380da))) (q (q (w 0x14142848f411cbf 0x38ce03682f91c66 0x144468d85031979 0x140c71e87cc9d03) (w 0x22fa71ecca31e16 0x144451585031c92 0x141428488ac9c93 0x1c2c4af8e3d9c7a)) (q (w 0xc52753ce490a2e 0x3cba642c785190a 0x1e2442d87ab01ea 0x279476e8c850a0a) (w 0x3a04753870b12be 0x2edc6b6877693cb 0x1ee2755ce0309b6 0x11c42fd89d909b6)))) (q (q (q (w 0x1e9c26d88aa9d5b 0x3b4e75685169d6b 0x3a047198ea713ca 0x32c2036c2f900da) (w 0xbcc0368e33941a 0x31b41558dae80db 0x259c5184c6d8e16 0x259e385895f18da)) (q (w 0x132445f85091a95 0x31b64b3851b0a2e 0x4bc71a83150ea1 0x3c0603f81789dbb) (w 0x11c476e8dfb14f9 0x14445628c6c94fb 0x13246b04ac5895e 0x344c571850912ce))) (q (q (w 0x259e2888ac51a36 0x165c2eb8bb91659 0x160c783862d050e 0xaac3e287c112fe) (w 0x143c6378f1d0992 0x288c2578511047a 0x257c352825512ce 0x277438086e10e16)) (q (w 0x22c43e64ac58e06 0x29f47ab48b19462 0xffc2848c6d9162 0x2b16385895f158a) (w 0x146c28b84c91a95 0x207c15d8e9e9a27 0x3af276ecb2d1446 0x132467f890d0556))))) (q (q (q (q (w 0x123476e876f0a32 0x12bc12a8c6f1a26 0x123476e88b89d7b 0x22fc3b183c91c8e) (w 0x205a1e4ca310f9a 0x1324300891107b6 0x1d42783c23d0a2e 0x3b743c987991c8e)) (q (w 0xf24783848d0922 0x2b1475e83ff0a12 0x1f3a1e4c25512ce 0x2b1615587cd0a06) (w 0x1e244568b8517b5 0x1f2c20a8efa97b7 0x31bc56282ab0eaa 0x2f6c76d4efb84aa))) (q (q (w 0x1b8477d85050a12 0x2f6e385870112be 0x10543b285030ec5 0x393479d4efb9946) (w 0x146c1b581b11df6 0x39361b581831d02 0x3b7445c85031195 0x146c28c8bfb091a)) (q (w 0x9545628efb0e66 0x18143b54ac598de 0x35ca783c41517f7 0x18044cf88a703ca) (w 0x3a7c783878501ea 0x3c1e12a8a230a36 0x3b742a9876f13f5 0x3c1c24684911a6a)))) (q (q (q (w 0x95428882ab0e66 0x124466749fb88e2 0x27ec3bc87550f96 0x2f6c6378e4d158a) (w 0xdac0c181b10792 0x231a4fdc06d06d2 0x1424562c8ad0c0a 0x6c41e489fb0a0a)) (q (w 0x1b41b4836b0306 0x243426d87b48793 0x3d3c75a8ac713f7 0x2cdc7a94bdb8a2e) (w 0x333e5ed848d0922 0x1f2c3ed8bb719e1 0x333c6de4bb78fc2 0x11c45ed8d1b0922))) (q (q (w 0x37c3da4bdb8a22 0x243464488651dc6 0x38f46518cf10d06 0x2ede5db8bdb1c92) (w 0x1e245158aa11159 0x14445db85050a12 0xaac0468c849543 0x2ede12a8f5712be)) (q (w 0x141476d8a2b1d65 0x27944af8e3d176e 0x2a862888aa10e16 0x38a45968d391d3d) (w 0x8f428b848d175e 0x1fc40214bb79972 0x257c56b87a71156 0x37c65840438e16))))))) (q (q (q (q (q (q (w 0xdd402187e10f36 0x3d2c59d8df7096a 0x257c38184af1972 0x10e38089c30e16) (w 0x1ea472880df1499 0x32e423a8a31117e 0x32c46fb80de8fe3 0x1fc43f087c50f36)) (q (w 0x1c0c02183ff0a12 0x29c5508cb9176e 0x60c1e48f510372 0x1444036836b06d2) (w 0x343c4b38e808087 0x13e4751406d891a 0x145c3b785051d4a 0x160c5f843c98a36))) (q (q (w 0xaac3aa87db0f82 0x13e6352823d18de 0xdec1d783d50729 0x119c2e384ab1936) (w 0x8ac48f86231a1e 0x142408380071746 0x1c0437084f90a0a 0x35403683c90e16)) (q (w 0x84416f82db1a4a 0x95413d827d040a 0xbdc1b583690306 0x144411e804303ba) (w 0x372c20a87688087 0x143c09c8bcd1d3e 0x1b62888efb08e2 0x146c2468edd1d01)))) (q (q (q (w 0x8f40dc828700da 0x104c475406d8a22 0x145c5158eb512ea 0xdac0d885110a36) (w 0x35f21cac3690502 0x3a0471483d592ea 0x1b40d88395091a 0xdac0218511047a)) (q (w 0x1324571406d86d2 0x344c75e83959ac2 0x227c67888ea8f83 0x6c41408cb91afa) (w 0x144403684af0f82 0x1b61b4836b0086 0x36345e681351da9 0x23146be87fb0f83))) (q (q (w 0x1f0440b47f18a22 0x3b7468d47c191ea 0x1f042648517091a 0x22fa3e0c3690a22) (w 0xa1a4bac7990922 0xda41b581b90f82 0x1b428285090fe2 0x1f06288823d0086)) (q (w 0x35f428b8d111165 0x1fc43e081b11972 0xdac03685050a12 0x3bea036c0430a22) (w 0x146c17c82f315d6 0x1fc61408ee28f83 0x315c1b68dcb158e 0x28c60d88dbd1962))))) (q (q (q (q (w 0x1f045188ead1c91 0xbe41798e810a2e 0xe5468947c180da 0x1fc46ac8e52872b) (w 0x26cc65c8cf1125e 0x12bc1ca87531612 0xbcc02185110f82 0x27623a9c06d05f2)) (q (w 0x145c1ee87c18992 0x1d4c28285091a36 0x1b6288806d05f2 0xf561b581b107a9) (w 0x1f5444f808d0555 0xda412a823d07aa 0x288410d8bce87ab 0x954155898087bb))) (q (q (w 0xf5463783dd050e 0xf561b48255047a 0x3d40d88b8502f1 0x23143c488ad1afa) (w 0x1424282836b1db6 0xb74591810687bb 0x1d4e5e68291026a 0x36f43b480f51e01)) (q (w 0xa1c5268e9f1302 0x144411e81b90ea6 0x1ebc59888b2850f 0x6c46be87d50f1a) (w 0x141428483dd050e 0xdac1b483d507fe 0x1fda143c95f0a22 0x36f46e585031ada)))) (q (q (q (w 0x1f3a1eac7fb1962 0xf7608b813902ee 0x3b42fb88ef15a9 0x362c36681791966) (w 0xb4445447539962 0x372c046875285a3 0xbe4179895f1962 0x10c036870b050e)) (q (w 0x1e1407a8ca28ea7 0x27660bb8175011a 0xffc36685fb1499 0xa1c17982f90ea6) (w 0x1b6021806d0e16 0x257c12083dd12c1 0x3a0428d870b0d4a 0x1d546a087da850f))) (q (q (w 0x143c38582ab0ef2 0x1dbc14384af072a 0x4c2143c51118de 0x2e846d882870a12) (w 0x9f410282110372 0xdac1b4825504f6 0x144403681dd05ee 0xbdc71940438086)) (q (w 0x10c0c1836b05e6 0x1b615b87468087 0xa1e68e8eb50a2d 0xaae3bb8f370f25) (w 0x124445c8e4919e1 0x3a7a155c9750556 0x10c11e8a2300da 0x3a047698ea687bb)))))) (q (q (q (q (q (w 0x32e45d785168ea7 0x1f4c3e549618ea6 0x257c2578b3b1262 0x3b44b0870b13ca) (w 0x10c1a382b705ba 0x2f7c4bc83d48fa7 0x151404680630da2 0x32c46c58cab1b96)) (q (w 0x1d4a1eac23d1d3e 0x11c43fa475393ca 0x1d4c2578baf0a1e 0xf743e983d48ea7) (w 0x10c11e806c87ab 0x1f4e5348e6280db 0x1f4c51584750fe9 0x11d67a08d1b0ff6))) (q (q (w 0x1414284806d07ba 0x1b6021851107aa 0x136c24d8d0511dd 0x151c3d78c5d153a) (w 0x3a7c40b8dbd1b16 0xc84036833b067a 0x140c364406d8086 0x2ab456b43d58ff6)) (q (w 0x372c24d83d50992 0x205c6de8cab0d9a 0xf5628887531a52 0xf54282850908e9) (w 0x17dc70443d58a22 0x362c3668cb307bb 0x1b417982f907aa 0x2834694406d8086)))) (q (q (q (w 0x10c0368d01068e 0xf5613e8b8c80db 0x11d613d81b119a5 0x146c1e4840b07a9) (w 0x28943318d628d93 0x37ec25583b907a2 0xf4628885030982 0x86c10e8c651191)) (q (w 0x143c42d830b1772 0x171c14f815f07a2 0x36c466984671a32 0x8141448d0f0c46) (w 0xb740f2820b03de 0x5e408b80ed05be 0x774190851113b2 0x31bc19e82f703be))) (q (q (w 0x369c27c43d188ea 0x196c37083d1174e 0x1b24385870112be 0x10c19e82f703be) (w 0x34721e8c06d08ea 0x119e28184c1171e 0x22643b28f311195 0x1dbc51386e508ce)) (q (w 0x1a1c0bc8c9e88cf 0x5540768d1908ce 0x334c16f82db02be 0x154c108820b0abe) (w 0xf442468b2d1a1e 0x31bc021833d05ee 0x29920aac06d08ea 0xbdc59686230906))))) (q (q (q (q (w 0x277473f8f1c87a3 0x119e385870312be 0x243447f825f1b7d 0x33fc752886b1156) (w 0x157c3b785190992 0x119c689848d1a1e 0x12bc28783d10bae 0x144423a8c6f02aa)) (q (w 0x10c19e806d0642 0x13e6281891e82ab 0x6c41b7475382aa 0x261c46747af84f6) (w 0x1d4e0aa87530fa7 0x21544348c1b1b65 0x5dc4bc80f10fd2 0x2dd23fac53f02f2))) (q (q (w 0x100c2ed83bf0776 0x1f2c3ef825f082a 0x8dc3fa87bd0eaa 0x3c747a584c90c66) (w 0x257c37089dd0a7e 0x1c2c380870308ce 0x1d4c2578967072a 0x7e4190815518de)) (q (w 0xbdc3d78043067a 0x25141e4415580da 0x22b45d3849101ea 0x77c76d8b850f12) (w 0x22c2233c5090a0a 0x13245c045db94fa 0x248c38086c912ea 0x14241ff846718da)))) (q (q (q (w 0x1c043e0851688cf 0x346c72f85db1246 0x141428484671e82 0xcf43d7815507fe) (w 0xbdc02183210a22 0x2e846d8415580da 0xbdc0ee82050422 0x102c1ea89fa87ff)) (q (w 0xa1c28b851b0826 0x39247558eb4850f 0x176e5d08d7488cf 0x380c45546c998fa) (w 0x175c3644753917e 0x119c3a986c98c62 0x1c0c4af89dd174e 0x77c19082870e16))) (q (q (w 0x7740aa835505ee 0xa1e281804300da 0xaac046868b05bd 0x34d468e820b0abe) (w 0x251c17b8503050e 0x1b40ee815506aa 0x1152143c0430a22 0x3b416f82dd053a)) (q (w 0x28ac5d388cb1c26 0xbdc0ef82871132 0x7740aa8355128e 0xa1e021851100da) (w 0x1eec4558ef5120d 0x32e43418b811402 0x23408e87a68557 0x326c155817902ea)))))))) (q (q (q (q (q (q (q (w 0xb6c076831319f2 0x343c1ea820b05be 0x145c28c848d0816 0xd544a382f70642) (w 0x55465c804303ba 0xa1c257850f07a2 0x2e9a155c06d0a22 0x310a1eac2f703be)) (q (w 0x1eec4558467811a 0x257c4ee86310d17 0x175c155870b0e06 0x12bc65c850f07a2) (w 0xd544a38321050e 0x144403681dd02aa 0xcc08842878086 0x1c0c4ee86c88223))) (q (q (w 0x1e2445684910a2e 0xaae2888a2b11a2 0x144469a820b0bb5 0x2cc43dd43d185ee) (w 0x27743648799117e 0x145c385870312be 0x142451582ab07a2 0xc841ea82870a0a)) (q (w 0x5541aa894705ee 0x10c288806d03ba 0x2d0a155c4f9050f 0x145c28c8ae30816) (w 0x1a0c49189dd0e02 0x233414e8b4a87a3 0x23444ec8ae9022e 0x176227cc8cf1132)))) (q (q (q (w 0x2e840768f17155e 0x160c55f820b05be 0x277417b86310c66 0x144451585170e06) (w 0x1c0c4ee84f90d16 0xd544a382f70a2e 0x1b413e83d103ba 0xa1c0aa82ab1456)) (q (w 0x176e28880430642 0x3a044d984671975 0xc8413e83d10bb6 0x1b40ee8355128e) (w 0xaac51582870086 0x24ba1e8c1550a22 0x14644d984678826 0x2bca2edc5110a2e))) (q (q (w 0x1e9c168811d053a 0xb7414e85d885a3 0x5e462180ed0f72 0x1a2c31882d1011a) (w 0x1c0c4af89dd09f2 0x28ac1e885db0e16 0x251c17b83210556 0x1b40ee815506aa)) (q (w 0x10e14380430a22 0xa1c0218509123d 0x5560ca8d6e8087 0x5543aa81910ea1) (w 0x10c68087af02ab 0x3a7a021c06d05ee 0x1b617c8a231aca 0x1fc476f84391d3d))))) (q (q (q (q (w 0xdac6b2836f067a 0xa1e2d281ab0a1a 0xbcc155c50b12d9 0x144411e806d050e) (w 0xbdc4dd42878086 0x10c0d5828705a3 0x10c03683b4850f 0xf4630288fe80db)) (q (w 0x2b1473f8439917e 0x247c27cc6230bae 0x34d41e4870313ba 0x19ac1b783210422) (w 0xa1c03682f70ba6 0x142c28385110356 0x12443c7406d8086 0x1bda1e4c605050f))) (q (q (w 0x142c2838b37185a 0xbe45118b351d3e 0xed4021850b1aea 0xa7467643b58086) (w 0x334c0be82df05ba 0x77c0ee83d507fe 0x4f460e43d585ee 0x2ccc14e8d9d1d7e)) (q (w 0x174c1aa83d50262 0x1b41da81dd05ee 0x1b6021850b0a0e 0x6943c484c90f31) (w 0x6943b943d59d4a 0x176636585fb0f2e 0x176438189dd09f1 0x8443b78d350a2a)))) (q (q (q (w 0xdbc19083d504fa 0xed417b85d30cd6 0x142c286806d0306 0x10e28880430a0e) (w 0x18ca036c42f1a49 0x25a1dac8ab1d26 0x21cc28183d598d2 0x248c38085170992)) (q (w 0x1e0c4378c9d0cca 0x10c3e38f49110a 0xc5227cc51100d6 0x25c09784c9155a) (w 0x13e4282850910e6 0x3d244298783110a 0x144403580430f8e 0x220c69c862489f3))) (q (q (w 0x1e0c27c848d0936 0x13e611e806b0086 0x145c2fd84c91ddd 0x327433289230e02) (w 0x1f1c7a4888510de 0x1ac02187830936 0x21cc76880968bb3 0x220c2ec85050a12)) (q (w 0x214c44284f905ea 0x1ac02187c71e92 0x1a0c72040978a22 0x13e608d80df05ba) (w 0x22043818e8f13c9 0x220c24d85f70a2e 0x5c14484f905ea 0x25c3d2832f09b6)))))) (q (q (q (q (q (w 0x21b43f68783110a 0x1f1c7a4885310ee 0x25c1a9806b0086 0x25e03580430fde) (w 0x25c1a9c50b07a9 0x25e288806b0086 0x21cc3d281391799 0x35b209cc4c909b6)) (q (w 0x21c44378491155a 0x3d243c185030a0a 0x293c5e643d58f8e 0x2abc38587a512be) (w 0x13e624880f50a2e 0x17663328c430f49 0x123424d8bc91105 0x176449187010a2e))) (q (q (w 0x21c4284886f193a 0x4e41ea887309f2 0x3d243c188850052 0xa603580430f8e) (w 0x5dc09ccab513b5 0x10c01487ee87ab 0x3aa014c09700d6 0x25e0b0816708da)) (q (w 0x1ac021838f0051 0x1ac0218c688053 0x220c5d5875e88db 0x33c424d841510fe) (w 0x248c38085170a32 0x32742648ad7046a 0x140c284887310de 0x1f1c7a4846d10e2)))) (q (q (q (w 0x214c0148783110a 0x10c1a9806b0086 0x7f21a9c51100d6 0x5e407682dd053a) (w 0x132428b870b12be 0x384a0fec88510e6 0x157c16f887f01da 0x126c4418b0d0416)) (q (w 0x132411a81fd091a 0x1424439886f193a 0x3d2423688710a06 0x10c3c188850f8e) (w 0xe3c1a9802900d6 0x1c22014c06b0086 0x6c45bb404398ba 0x7f638489f880d7))) (q (q (w 0x1a5c61285630955 0x6c41f342359a76 0xe3e2fc88e486a7 0x31521f3c7090d9a) (w 0xe5475288d1197a 0x3c7446843959ac2 0x21ac09788d088db 0x17661f884f289f3)) (q (w 0x732332c2f31b8d 0x3532335c0fd0206 0x2344b4468b868e 0x1d4e1ee86cc8d93) (w 0x1f062fb85f911f5 0x1dc23f6c5f90ee5 0x22623fac8a7082a 0x1ee2458c8571e12))))) (q (q (q (q (w 0x204c4788913002e 0x30da00bc869112a 0x874483492f811a 0x17fc47e494590d6) (w 0x259e3e08961921e 0x25b617c8a231d81 0x26ee0468413153d 0x23e24ecc2911b05)) (q (w 0x27ee48489e58bfe 0x283638084151985 0x28c6384800b151d 0x293e007800b1b1d) (w 0x234793812f1131 0x1732532c17902ea 0x29a62ef869708fe 0xda253ec5df18f9))) (q (q (w 0x2a3e16d8747040a 0x3632550ccc110b5 0x33ec16e82df040a 0x28c255fc33f13c2) (w 0x17fc3b54a3185ee 0x2ba61ac8028958f 0x216a575cdf70619 0x2cc63d18b09823a)) (q (w 0x2cd679282c51759 0x1a943708dd70485 0x97c63c87330e52 0x362c5f587089677) (w 0x34925a1c747052a 0x1e3a5a5c7471aae 0x97c5ea4b758bfe 0x2b3449887aa96ef)))) (q (q (q (w 0x2e3e10d8d96970b 0x3a724c8c9910481 0x181445b4bab8452 0x29b446548b791ee) (w 0x1ec430287a8975f 0x1e042488858976f 0x1ddc24887a89793 0x244c2fc88fe979f)) (q (w 0x1ecc2c787a697ab 0x85c01e458f8f56 0x1ece11e8918807b 0x3b823f8c27b0fe1) (w 0xd4c1104919868a 0x2f6e4728d7886a7 0x36025f5c2f51ae1 0x157c40f4c1d81aa))) (q (q (w 0x286e6ac8a1a903f 0x1c4a1bfc37f178d 0x14f4391453b8a76 0x164629e85908e27) (w 0x2d02391c2fb1d9d 0x64c7134b418326 0x30de0c38f02978f 0x36c24c6cd591319)) (q (w 0x36418e4c5585f2 0x315e5118cec81b3 0x2e9a22aca2308a9 0x35642294ba798fe) (w 0x19e0cc806688a7 0x1c8a0ccc3ad06fd 0x356473c437f83ba 0x2abe0c58aae8e47))))))) (q (q (q (q (q (q (w 0x3c3a580c1a11601 0x77c5d34c6d8316 0x322620a8402974f 0x99a64fc37d19dd) (w 0x3c946a64267824a 0x9ec68a4ca38692 0x32f61798e069973 0x33063b985f90ed5)) (q (w 0xcfc4f08a31157d 0x330e32d830c9463 0x25ba667c58511b1 0x13744164ced95d2) (w 0x33be07a8acc89bb 0x22bc688c60511ad 0x335e1798cd69a27 0x34563ed81850f69))) (q (q (w 0x343268ecae913e9 0x2c0078011038e 0x183419d83ff0086 0x31521ffc2f91446) (w 0x188a694c1dd0422 0xbe415b82c5103e 0x31de20b8c76903f 0x151c1c284dd13ad)) (q (w 0x27be0f589ee89bb 0x38120e5c29b0395 0xbdc3a94d358bf2 0x9dc5488dde8ea7) (w 0x145a69cc2d102de 0x34543c94d418992 0x6bc48a88da9a2b 0x6143d64d57835a)))) (q (q (q (w 0x35be047824a9ac7 0x15662ac8557139d 0x237a4e7c41d1d49 0x2c145fc4017802e) (w 0x2fe64a489c3061a 0x25e24d8c1dd1361 0x37c3414d7180f2 0xcbc08d830c9af3)) (q (w 0x36062fb88669afb 0xf3261dc2f31875 0x1fc62143cd92be 0x360e42d87a30eba) (w 0x2c9259ccb390e8d 0x2ba449b4b258512 0x151438485ce9b1f 0x37c26cbc6411b16))) (q (q (w 0x369e3fb86cd091e 0x132c67889c513b5 0x2b343d84db1824a 0x360c3e24db38fae) (w 0x371e14d8da89b07 0xc626ebc9cb15ad 0x380e6c682db048e 0x36a2703c1eb1a45)) (q (w 0x23c7224e27853e 0x38f608181309c67 0x1f1a720c1c91935 0x6ea722cf4919e6) (w 0x393605a80b100de 0x2c272fc1a50ebd 0x24aa0aec0b502ba 0x2e1c73f4e638bf2))))) (q (q (q (q (w 0x86c3594b878992 0x722359c31f0636 0x39e618e831b0536 0x2592496c92d06bd) (w 0x2fd438586170d8e 0x259230bc25d0a36 0x185430c85ad0cae 0x397c3c1461584ba)) (q (w 0x195e77987c68c33 0x17425facc0f0f1d 0x65c3cd4e5f8896 0x195e32b81a18342) (w 0x3a3e43781970f95 0x3a8e43d81970fad 0x1562157c2af06b9 0xd7c2d683250646))) (q (q (w 0x248c35f8687144e 0x156636b8cc6864b 0x30a236bc46f02d1 0x6f40b24ea7811e) (w 0x3ab619486129d57 0x9cc7034eb38992 0x3ad60f5824c9c0f 0x300c73c4ebd84e6)) (q (w 0x20c606e88309807 0xa94617c2bb185d 0x21ec75688fe9cf3 0xeda756c96b0bf2) (w 0x37ca760c5610072 0x2bc44634ecf837a 0x1d42756c5f91d5a 0x1f2a769c1a9034e)))) (q (q (q (w 0x13ca76dc7d913b6 0x117c1c34edd8f3a 0x1f540cb88789dbf 0x27241948e948fab) (w 0x15f41dc88049dc3 0x904121821b0aa2 0x25541864805811a 0x255636286b506ba)) (q (w 0x397a777ccb31b39 0x11442ea45e58bca 0x38a2779c29f1cbf 0x66421d4ef58946) (w 0x20342a186da8333 0x150c2a285b28877 0x259412e899c8db7 0x267612e85a8901b))) (q (q (w 0x2dc238ac21b0e29 0x48c3234b718b0a 0x734720411f823e 0xedc107803a8247) (w 0x2a142e7403b8b72 0x288a542c625154a 0xc060f081df0602 0x20ec3ad8e551095)) (q (w 0x4ec09e86bc9c83 0x3336666836a8277 0x20da2acc55913b5 0x276c46842e785ce) (w 0x218272ac9071156 0x3c0641a8efb8c0e 0x12d45d7cbaf1191 0x3c0e4ee8a011caa)))))) (q (q (q (q (q (w 0x14fc37782010cd9 0x11245e08c150462 0x11261ae863108b2 0x17f4479466d8192) (w 0x3c1e09784b48ddf 0x303a55ac931156a 0x37b441f4c0f8652 0x176664f85d89bdb)) (q (w 0x1f1c3ef8c0f0ef1 0x38343b04c0f8fa2 0x226c3e588a31132 0x1e2c6ff87d09c1b) (w 0x181c47b415582aa 0x2ec44c4dff9092 0x3a3c44d4f099136 0x23640cb887c9d1f))) (q (q (w 0x3c3e0cb88729e17 0x29b22acc12f0ab1 0x1f44194874f139a 0x236c46088d91baa) (w 0x1bec4aa4f1790ea 0x3c3e78787ce8df7 0x5ba78ccf0b0fb1 0x2b5c2b880791552)) (q (w 0x257c270876712f2 0x4bc37e86f9165e 0x37543e885850e9e 0x138646d88c111b2) (w 0x1e12554c2750165 0x6443cc4f1b8322 0x3c7e1fb85669e3b 0x271a794c6071081)))) (q (q (q (w 0x1f1a798c3bf1bee 0x3cce3d28783030a 0x271a3bbc18f0eed 0xefc79bc125065e) (w 0x314e62988729e73 0x2cf443f84130a39 0x11642c58b56967b 0x18cc100880b11d2)) (q (w 0x30545df8a6d1cfe 0x16143a04f3b8652 0x2cf479d887f14da 0x1b1c4ed83bf0966) (w 0x1c0451789c30e16 0x2cf628b870313ba 0x3cee4398329175d 0x104c5b5cb6b0e95))) (q (q (w 0x1f1a79dc8cb1e76 0xefc59e874f1d66 0x3cf628b87011386 0xca418780c30891) (w 0x21f409789311e0e 0x277479e87d9100e 0x1b1c4af865b1386 0x145c38587010e06)) (q (w 0x104c5b58a6c8187 0x112619481970fb6 0x21fc3e3841317b1 0x30c78c83bf0892) (w 0x26f2061c5111e76 0xbf445444498106 0x9542d4860f1b96 0xc841b5836d041a))))) (q (q (q (q (w 0x289c4ee83b50c5a 0x3a4c28b87050e06 0x20ea1dac8a51156 0x16ac0798255175a) (w 0x12b43c28a271e12 0x57c0d887050ede 0x123426183b50a2e 0x1444279837b09ee)) (q (w 0x22944558e9308ca 0x1f6a1dac7cb1e36 0x276a307c8cb1cb6 0x28bc4e183bf0e82) (w 0x2dae04089928e83 0x9545d68765107e 0x57c0d8876f14de 0x1c14513870b12be))) (q (q (w 0x256e4ad890497b3 0x3cc272dc21d1e71 0x3cc4934f19843a 0x150455949279c3a) (w 0x38764ea8af29567 0x13ca759ceb303a9 0x1daa78dc37b06fa 0x3a5a798c75b0c0e)) (q (w 0x12ca74bc765043a 0x87426b85731576 0x28bc4e18949077e 0x23644488eb28ae7) (w 0x2774318853f0ae6 0x16f45e086bf0d82 0x283428c45738652 0x1d9a448c4150106)))) (q (q (q (w 0x2836769878b0346 0x1d3a55dc27d19a5 0x324c4e18ee11db2 0x3ace5e086bf0d82) (w 0x9546f6898318e2 0x1e7427983f70b6e 0x3b4e2ec84c30a6a 0x32c46f88ee10d81)) (q (w 0x9541088b371782 0x13cc1fb85b70ace 0x168478d85350f3a 0x3b4c2ec89830db6) (w 0x4bc09c8b1a9da7 0x21bc3e3887d0ebe 0x4e64c184c31da6 0x1c0c36389dd14f1))) (q (q (w 0xca420a85190e16 0x372446088730eca 0x17644c1813914f3 0x4e627e850b0986) (w 0xfdc2db82551d65 0x14d43ce84f307e2 0x15cc6e54dc98986 0x9fc13c8b3702de)) (q (w 0xfdc2db856704aa 0x1e74279838307e2 0x16942618dc90a6a 0x4e427e850b1e36) (w 0x5bc10e8e768ae7 0xfdc2db825504f2 0x14d43ce84f307e2 0x15cc3e788c91132))))))))) (q (q (q (q (q (q (q (q (w 0x4e427e850b0652 0x18b430882b28ae7 0x103c13c85b70b06 0x145c0b7840b081a) (w 0x1c043a28ad70a32 0x276c37e89c312be 0x21d43e3887d025e 0x21dc439886f10da)) (q (w 0x142c2de84c30ae6 0x722159c13909fa 0x1f422b9c093053e 0x118427946119c8a) (w 0x160c2db85d107e2 0x18cc13c82890bae 0x1d140b7830d0c62 0x1bf44e1821d0cb6))) (q (q (w 0x4bc1df89db138e 0x4e430884c31e16 0x13f428582b31d1e 0x391443a41398652) (w 0xacc09c84fd0a16 0x4e478788c08273 0x4e628584fd0566 0x146412a86b70e05)) (q (w 0x1f2c3aa84151372 0x1742159c3290fa2 0x1184235865b13aa 0xfdc31984f30e9a) (w 0x387235bc4c30b06 0x1b0635f86c11292 0x1adc2db82551782 0x130c2ec82b3025e)))) (q (q (q (w 0x2a9438442b38652 0x13cc230846b0ba2 0x21de59b82791042 0x37262dc855f1961) (w 0x1b1c31282e3177d 0x1464279870b08d6 0x33dc6e4840b07e2 0x1f446078c93166e)) (q (w 0x2b5a607c2b30986 0x2f040b786bf1246 0xc3267bc25504f2 0x2924144816f1bae) (w 0x13cc230846b0ba2 0x286c1f882150416 0x248467b85b70b6a 0x4bc19484fd1416))) (q (q (w 0x227444381d49b93 0x9e467b816f1136 0x2efa0eac5a504aa 0xa24171830d132e) (w 0x118423585d10c4a 0x7542db83f109e6 0x4bc35b8dc90c1a 0x142c2de82b3181e)) (q (w 0x18440eac32909fa 0x386a159c4fd0a16 0x13f40ea82b3032e 0x10544df8b1a83ab) (w 0x21dc014816e8567 0x17e43038883106e 0x21e426182b30ebe 0x4e443d887510de))))) (q (q (q (q (w 0x7543e3812f09fa 0x75443a8e450a16 0x29e209cc4fd0a16 0x230478784c30bb2) (w 0x75609c850b09fa 0x1cea2ecc27f0ff5 0x36dc312461187e2 0x1844279846b0f3a)) (q (w 0x181c41f8b370bb2 0xca430988cf03aa 0x230443988c71e1e 0x13f428584c30272) (w 0x260458f86748273 0x30f4035875a83ab 0x17665748d3880d7 0x5ba35bc3f11e3d))) (q (q (w 0x95414082771c1a 0x21de2858dae8e77 0x13cc2358b1f0c49 0x142c43b81d50c22) (w 0x27da0eac4fd0272 0x13cc0af879d1aa2 0x5bc13b86111a72 0x24dc49084f715d2)) (q (w 0x37c243bc4fd0272 0x3ca459b8d0f0abe 0x21dc27e813911ae 0x343c2af8dca90f3) (w 0x26064508c87166e 0x2ba417c89f702dd 0x6c43b586070eb6 0xa04548499782be)))) (q (q (q (w 0x181c3b58e05137f 0x1ae55d85d900d6 0x4bc26182b3132e 0x60c0ca806a932f) (w 0x21dc43c8981132e 0x13f409c84f703aa 0xd9c33a8d8a83ab 0xfdc308857904fa)) (q (w 0x2406a8aee86cf 0x21e6303883e8ceb 0xfc414081b11cf5 0x1fea4c0c3f907ee) (w 0x21e459b8d0f0abe 0x4e40ea88c710ee 0x184429a8edc8273 0x21de2af8b0c83ab))) (q (q (w 0x244c4288b37102e 0x4e447f85f90c0e 0x189433a89948273 0x118423585d1165a) (w 0x1d460c78750932b 0x1cc618687310c61 0x235c756850b1d45 0x33c24cbc3070bf2)) (q (w 0x1f7c77081970e06 0x22a448588830a16 0x130c27e899711be 0x114415149978272) (w 0x6c4159876a8547 0x345c7024a798306 0x2ba40b78a791876 0xacc3b94b1f91ae)))))) (q (q (q (q (q (w 0x3712607c1830362 0x5bc6078c3b1a2e 0x17e446f88f315d2 0x142c6d7812f163e) (w 0x13f427b89211416 0x265e3e984c3132e 0x3c0c187866d0619 0x33c438587030cb6)) (q (w 0x1ac2336ccf11356 0x12cc28c89ab881e 0x1afc36289c3136a 0x30541008b56981f) (w 0x116c6078bbf1782 0x16242c583bf167a 0x26aa2c4c6330c62 0x12cc28c8457081a))) (q (q (w 0x1d143a589c3136a 0x16261df8b3d0b12 0x162432d80c10619 0x65c37e86831262) (w 0x1f6c307812f1dc2 0x3062de880b11d2 0x4bc0cb86c10cd9 0x201c480887d0fb2)) (q (w 0x35437f45898b7a 0x161477b89da8b17 0x145c08587848c1f 0x1a0c3818bbf1262) (w 0xca40978ee10d82 0x226c43787cb1d1e 0x153c751466d8986 0x28bc6788cc70ada)))) (q (q (q (w 0x104c3a28a7f0dc2 0xefc0608a6d0b0a 0x18342388f170b12 0x15b67228cf08183) (w 0xc3c09787db0fa2 0x196c4da857d0436 0x1d343a583f707d6 0x175c235863109e6)) (q (w 0x13f4285866d0182 0x3062618139132e 0x3042c4ce29150d 0x4e427e8f1b132e) (w 0x29b44e689da8183 0x1d2c4da856c8dff 0x162426185d70c62 0x265c060887f10ea))) (q (q (w 0x13f4285866d1e36 0xf5c39b40c18272 0x183c22d84f3071a 0x21f4061879d0ab2) (w 0x21b42de84c30a6a 0x21d443f841310f6 0x33c222dc7c7025e 0x3c1c4e187011e92)) (q (w 0x122a2acc4c3087a 0x254c11383990cd6 0x15f42bc816f0b8e 0xfdc1f585590052) (w 0x21fc78d846b09e6 0x116c2c488750272 0x1f1c43d8607106e 0x19b406083290656))))) (q (q (q (q (w 0x11c427e8f1b0a16 0x3064cb860d0272 0x1a0c195c9c91d29 0x196c59285ce88b7) (w 0x276c38c86fd0a62 0x384a298c12f077e 0x1e442acc19101e6 0x1c6667087da8cdb)) (q (w 0x4bc15989db0ed9 0x270c4ee862d0e32 0x1dbc28c87010e06 0x1cde0c181b109c2) (w 0x1b46368860f1dc5 0x17342e782fd0545 0x391a151cb2d0c4a 0x3a4c3b0876f14fe))) (q (q (w 0x1f0a3b6c89b114a 0x1f5c3e8860715d2 0x11d479a876c8f23 0x201e44d87cb1b96) (w 0x202e17f8a8919a5 0x202c658812f0da1 0x16242eb88070e6e 0x31cc17c82dc8da3)) (q (w 0x6c43b78f0901da 0x372a403c89b0306 0x201e3e588071016 0x21b617c86891a19) (w 0x202c748487d9926 0xacc303875a91d3 0x60c0978c7514f2 0x130c43689ab8362)))) (q (q (q (w 0x171c403887d11d2 0xfdc1f586d10af2 0x16244ca83870bc6 0x142c27e84f71e36) (w 0x38a409c83070986 0x26b2060c9970182 0x142c2c48f0f0bae 0x13f478d88c10826)) (q (w 0x265c26188730652 0x4e406088cb1132 0x5e417c89708da3 0x181c040895f107e) (w 0x14643e787650e16 0x201e0c181ab0362 0x33e45ec8ba51191 0x60c40385190f12))) (q (q (w 0x232c44c84130986 0x202c3fd4807918e 0xfac28587cf100e 0x26542c484f30bc6) (w 0x13f427b8f1b1182 0xc1c4cb80c10da2 0x2c4c3a740c18272 0x9b46df46d1832e)) (q (w 0x10f44a98aee900f 0x3c1c2c485c702de 0x244c4288ba515ae 0x3b4483895f1386) (w 0x1c2c38085f90c0e 0x14645ca83b9077e 0x104c09781970da2 0x142c78d88e10fc2))))))) (q (q (q (q (q (q (w 0x130c44288ff09fa 0x22ac09c890d11a2 0x3c7467841398182 0x22ac72a89c30e02) (w 0x6c4159877490db 0x2cdc40b487d8306 0x181c48988511016 0x4bc47f887d0bf2)) (q (w 0x142c27b88e10fc2 0x22ac468813909fa 0x1dda060c4c30182 0xe3c47941398312) (w 0x30e0618f16871f 0x236a3bbcf1b0959 0x3b8457648e9999e 0x2dba483c7cb1d1e))) (q (q (w 0x241c437497185c6 0x312483c89b1132 0x15f2062c30b059a 0x80411b80c50436) (w 0x196c4ee8bbf0c66 0x1c2c381853f0d8e 0xca428b89d11712 0x130c24683eb07ee)) (q (w 0xb366f08e04818b 0x37fc2c2874114d9 0x1454380870313ba 0xed229fcc7b0826) (w 0x3cc41d8bad0e76 0x196c74a81750642 0x145c385870312be 0x1e143e58191025e)))) (q (q (q (w 0x1dda1dac48d0986 0x1cee06084650a3e 0x241a109c2130b65 0x2262061c5bd0186) (w 0xdaa1dac89b076a 0x17342e88d8b056a 0x1bfc2eb84750642 0x4bc307818302aa)) (q (w 0x23643e888db09c2 0x1bfe1df8ac089c3 0x27741b68321175d 0x14743818bd904aa) (w 0x232c0c884130a2e 0x1e2446088c90f9e 0x32a41b7451d8986 0xa42eb816f0e6e))) (q (q (w 0x2c847798b1905f2 0x138429a853f0b9a 0xd6427b84830a3a 0xfdc10980c3076a) (w 0x286448e846509e6 0x11c4261848d08fa 0x30428f850b0e76 0x21cc09787c68187)) (q (w 0x1b1c32d8bc10622 0x31d472285170e16 0x17447488289052a 0x16cc12a861b0abe) (w 0x147c24684c30e46 0x15f410d8a19123a 0xb7467c8d5c876b 0x21045df82e309c3))))) (q (q (q (q (w 0x63c09789270d82 0x21d43c587d10652 0x36dc16e451d9182 0x181c18888370512) (w 0x1f1c43d865b025e 0x145c062870b10e6 0x130c1da851d1c8a 0x120c285848d0b7a)) (q (w 0x15f410d85790e76 0x11f450c8a750186 0x147c27983f71e36 0x1f42062c0c108ca) (w 0x145c1dac8c115ae 0x1a8c32c89b51162 0x9dc0b78c6f0482 0x2604391815504aa))) (q (q (w 0x147624683070986 0x1d6a270c2f909c1 0x3cc0b780791552 0x2ec56b89790a72) (w 0x257c0c889ab025e 0x104c6f685150e16 0x31cc63d8c931bd6 0x31428e84e118ea)) (q (w 0x30c2bc857d0436 0x29d41fb83f90e76 0x13dc78d84f3123a 0x147c28584831432) (w 0x119424684c308fa 0x128c5ea40c38182 0x1d3a062c0c30182 0x1f8228ec197159e)))) (q (q (q (w 0x234472a812f0a16 0x69c28b87011386 0x14fe261848d0f32 0x1e40b78e0f1d21) (w 0x1bdc3f0846d15ae 0x214423e850b0906 0x257c29f88ff0c0e 0x1e640d385170e16)) (q (w 0xc1c26188850e76 0x238446888ab091a 0x13cc1fb80c311ea 0x14fe0608465018a) (w 0x1f84486812f10d9 0x130c23e850b0426 0x2142109c3f711a2 0x14e4303806b09c2))) (q (q (w 0x1f8409788ff10fa 0x142c241857911a2 0xfdc29f873b0426 0x3c6c47084f314ea) (w 0x22ac48e80c509ee 0x123423280c311ea 0x1ee2035c4c30182 0x30650883270bf2)) (q (w 0x3b4490830712aa 0x31619389c68187 0x21d43d681890fa1 0x386c3e842138cae) (w 0x195e722853f90ea 0x10f438583cd0915 0xf360978ad10a2e 0x1b6c007800b18a1)))))) (q (q (q (q (q (w 0x5bc03c8e0f127e 0x104c4af8ad712f2 0x1b4407686fd0816 0x4bc1df8ddb13b6) (w 0x27cc4ad84d31de6 0x24dc29a89211b5e 0x142c03584c31416 0x142c29f44d389fa)) (q (w 0x134c72284fd0d83 0x1b463e984d38a16 0x2df2060c3070181 0x13f449b47378b2a) (w 0x1d061bd8afa8e77 0x1dde3e584130fb5 0xa24436ccc30e15 0x339c2f285190642))) (q (q (w 0x1adc2b384f50816 0x14443a084c30b2a 0x3042fc8bf490fb 0x2e544da80c29163) (w 0x22c4485841319e2 0x282c6d78dd110fa 0x1ac2618ea113e6 0x5ba061c50b0a22)) (q (w 0x1a842be8805044e 0x2b0c49586870772 0x2484076866b1262 0xc8437d4805825e) (w 0x122c21e8b991e0e 0x1f8c12a83cd100a 0x14442ca873716f6 0xf3237dc12f1242)))) (q (q (q (w 0x3b42448b9508ce 0x362a1e6c12f0a22 0x119e3f186410bce 0x17342e882951b15) (w 0x383c233c4670c6e 0xc840b78079087a 0x255456b897b1e0e 0x1c044da895f1386)) (q (w 0xf3449f8cf10e16 0x27cc6d7812f0df6 0x142c2618a0b1242 0x13c455984ef070e) (w 0x1ac368873b0186 0x13f436080c38fa6 0x30e061850b1c8a 0x1226506861910e9))) (q (q (w 0x162e243858b1341 0x14d42e782b50e11 0x177c5528e290d2e 0x226c29887d08c33) (w 0x30a298c8d91182 0x3a4230cc06b0c32 0x1d042c485950e6a 0x177c5528e290d2e)) (q (w 0x2cdc6f846c189fa 0x1b4646b86071082 0x3c1c63989c31cb9 0x2e6237dcc7b1926) (w 0xd7456d83210b06 0x1c2c38286c7144e 0x226443988cb19e2 0xb8c55286d10df6))))) (q (q (q (q (w 0x177c31085530d2e 0x393c59b8657087a 0x2db42ae83ab0916 0x162c30c86c109e2) (w 0x188455284fd0a16 0x30c2ef86971c52 0x30e03583070986 0x5521d5c0f312d1)) (q (w 0x1e722c5c1831c5a 0x9dc30884f50a6a 0x339c2b3461989fa 0x1d0431b81e30c43) (w 0x1b4457485308da3 0x142c261861902de 0x14c627e806b1d42 0x3d2c3ef86490fa1))) (q (q (w 0xc1c32c89b5170a 0x2bac57488c08c33 0x3b40b786190d6a 0x82c0c182df1492) (w 0xa2466282d105ee 0x179414083211e1a 0x1f8c2058c9f19ce 0x1adc2ca856709ea)) (q (w 0x3a8428584c30a62 0x14c627e874100d6 0x254c12882951951 0x122c1cc8009005a) (w 0x374c25a8079087a 0x1c2c380895f1386 0x176c5058daf079a 0x3a8426189371a02)))) (q (q (q (w 0x30c49085310e82 0x142c6fb806b09fa 0x5bc0148936805b 0x30c4908359005a) (w 0x377a016c7d309fa 0xd2c53082771a92 0x5bc27e8d8e879b 0x30c0168921079a)) (q (w 0x17e458f43cd80d6 0x237c44d87d1025e 0x1fb22b3c4c30a63 0x36bc0978b1f0566) (w 0x162c02085671416 0x159e035834b0986 0x159c0b780290a61 0xb428583590986))) (q (q (w 0x14c627e80c31242 0x192c36c85f90725 0x1014095812701e2 0x1d940408b1b02f2) (w 0x1c04020895f0dc2 0x6441cf816f0e16 0x2db457484130a2a 0x232c3e78e810f12)) (q (w 0x231444c88cf1182 0xf34298888b0ff2 0x142c490802d0696 0x30c261847109fa) (w 0xbf46c5402d80d6 0x177c34b8aa50546 0x1ac18380c3005a 0x10625084e8805b)))))))) (q (q (q (q (q (q (w 0x12b2061cee510dd 0x104232812b8e82 0xc1c035802d13a6 0x383c19084668547) (w 0x2b5c03c895502de 0x36bc490897b025e 0x257c26989f31416 0x391428b870b136a)) (q (w 0x142c24684c3126e 0xa8c278851f0906 0x1f4c016847d00d6 0x119428f812a8547) (w 0x159c0b7412b805a 0x4ac28589210052 0xa8c1ac873b0a22 0x104c7a3412b8fa6))) (q (q (w 0x30e28b85150186 0x37dc5758b050969 0x1c044e1870b0cb6 0xb43ac812a8547) (w 0x4945fc43cd80d6 0x13d41f8872288cf 0x1eac0ce89d104aa 0xc8446084c3091a)) (q (w 0x1ac2ef846518b2 0xb409587890946 0x349c35a44a190e6 0x86c15b830f0ba2) (w 0x266c2af857d1be2 0x134e09283210bbe 0x10441c68557074d 0xd7459f810d0daa)))) (q (q (q (w 0x39c26988db06be 0x1afc33c815101ca 0x21d4092819b17f2 0x226c3c587ad11ae) (w 0x1234469888d0ffa 0x39e19085df0946 0x362c15b847d0ba1 0x177c4cd855f0af2)) (q (w 0x30c28582a2821b 0x177c24680e7021a 0xc403340e78642 0x1d9c6b580830156) (w 0xdbc0c181ad1aae 0x226c3fe888d11a6 0x2c14783403191b6 0x1a0c4e48a0115d6))) (q (q (w 0xc43e88185076a 0x199c092889b02de 0xc63d684670cf2 0x86c03c80f31cc9) (w 0x15f469787d11082 0x29f4018850b1492 0x7e417f8d3b1056 0x1e2c3d68df1024a)) (q (w 0x145a018c5df18fe 0xc42858d010546 0x128c24680e70692 0xd3a018c3210bbe) (w 0xb9453e883f085e 0x1c2c3638b6f05c6 0xc1c43984a10186 0x23043c48321091a))))) (q (q (q (q (w 0xfc41fb83eb0062 0x119462c84f507ae 0x130c03583cd0bbe 0x19e016812b0946) (w 0x3941c8811f02a1 0x1c8436e86530092 0x2f4411b89170e3e 0x1b84513855315b6)) (q (w 0x1c043828d3b0cfe 0x33c40fc82ff0e16 0xd2446587fb0826 0x231c0ce806718fe) (w 0x226446087890f56 0xc444588c30ff2 0xfc41fb83eb0642 0x130c27a8c5907ae))) (q (q (w 0x177c25184650c56 0x15a4016812b00d6 0x2acc5b64031879a 0x12941e6803109e2) (w 0xb6035802d0256 0x248454e829d1725 0x1de40cd879a8063 0x22aa024cf330272)) (q (w 0xb44b540679736 0x30e10d899080d7 0x360a072c11d0611 0x21ac3d187c5173e) (w 0x2d7c3e540e790b6 0x181c3d8410d8f4e 0x310c649411f8f42 0x4ae318874d12be)))) (q (q (q (w 0x1f6c4258ec70755 0x4ac08f41398f26 0x4ae27e84f6823f 0x1d7442e83bf1121) (w 0x66e42b886302de 0x2ca211bc2970e11 0x2adc5eb4309882a 0x11403e80c6874f)) (q (w 0x270c20184b313b6 0x105428c87010dc2 0x1ef43aa8045877e 0xc6a03ec7d90f92) (w 0x9fc65540c7846e 0xed64c2873e846f 0x7221e6c1031529 0x366c40d805f026a))) (q (q (w 0xfc478d8f1e8823 0x1e7427e84f30706 0xc2402244678a6a 0x184413c875d0352) (w 0xefc27e84f310ba 0x215c431885510a6 0x53401684c30fd2 0x11629a879d0256)) (q (w 0x44007809f18a1 0x184413982790016 0x13f428584f30706 0x14d43ce8045187e) (w 0x8dc308404588ce 0x66c77d88351632 0x217428587c5032e 0x130c42984fd09e6)))))) (q (q (q (w 0x119c29a879d005a 0x1c24359419b808a 0x324c04683d5022e 0x31c412a8c731bfe) (w 0x130c2db85a10abe 0xfdc1f88383187e 0x119c0cd84fd09e6 0x142c0b785350f3a)) (q (w 0x391463a4237808a 0x8de28584fd046e 0x1682184c47f1641 0xc2443b88090c3a) (w 0x8dc14e8ab1153a 0x13f4279838307e2 0x1e7423380450336 0x21dc3fd40458a6a))) (q (w 0x20fc14e8ab10612 0x231c3e98c3f0c0e 0xb429a804510b6 0x9dc27e81d4808b) (w 0x21745748f008337 0xeac16f09fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,98967321968656),(11,5111781306086415285293226949607455),(14,8597119583838905966732),(20,100611824025647),(21,109413756493959),(22,8966113035201688485947),(24,76171477315281166437671086),(28,954875282531164297),(29,596757224603021240072737521798),(30,15637487750),(32,9335079445721964552407),(33,828761299496534136),(34,5111768931825728345071590991052992),(35,747805852612901954708832616486),(36,105563720744993),(46,129207784038539),(49,1062978719843827886),(50,8117504253868194504717),(51,9298086840439994327101),(52,703177750965524787600633831443),(53,74962366929142210520268986),(54,8929075414271926919334),(62,318530550611822324992321901941454901854236),(75,56826155070416369027793036),(77,815247750492995727),(80,927837191354318991),(81,1099011912359174291),(84,12885844032),(86,53198639723788536736989320),(93,309514329630138465305336471574),(96,1116978473857425467),(97,51683349887643250088689678),(98,227808473021317092718367973402),(99,8966144543904526303386),(101,127242468005662085500534803),(103,8117414157133615882380),(108,66800641758581733673123996),(111,69289822828910869351608530264234631194),(112,1099011914909573335),(114,10551947467966604615705),(115,41875103893079899000691297442077204512),(125,828762948898119827),(127,828762947891486858),(134,856716772695067061192363753550),(136,381160117260342301880228378392609048100870),(143,30243141911099288541449203515457273870),(144,9335174031210079281335),(145,9298240006262598221958),(149,1135028616763728028),(152,16644980950),(156,22747295570864065900159207174052491719712086163470),(157,8855279415932480438384),(161,6973675491067398676618),(163,981886983952629915),(164,125903880405126),(170,123155906691105),(174,62871116281940435107168392),(183,1425454),(184,104575478007447634317598735),(185,8966176081197418266670),(204,623997044361407779714067169424),(205,5111768931825728345071590990946479),(207,85771571437601),(208,711654509541597217),(223,10847144912192706764806),(225,282280554095039643588122443794),(226,194621209362531),(227,91819019944070),(228,94018043199622),(229,842273747645841542),(230,124804368777350),(234,968380035240411194),(235,14905419600110310195234),(236,92918531571846),(237,99515601338502),(241,136355885326525),(244,2028466290842674116885172300431366),(246,792729753027223687),(249,101717040808103),(250,95668787273862),(251,128105319817359),(254,76473745663674071601545384),(255,1621361843598065703),(265,1008911880251736097),(271,10994736874783114616842),(272,117660630597718),(277,102266259726474),(278,128654538793098),(279,1053944579198673062),(282,626472924476808986263375249577),(304,16617053857906804223007045228454756369),(307,29319808829438023770046493),(321,8892393607402158932112),(322,594274090083935931278956806284),(323,56081603305559),(327,11289920813158069854226),(337,7160294778276284340555670570369083),(338,1089973376486105234),(341,136351522816159),(343,940931148534630622182609690656),(345,29319845682366284873023505),(358,12215287976),(359,23878388113937700028153887),(360,1085473625350676640),(371,1116998272918487097),(372,10551893420373096783894),(384,136904567161014),(385,9150454358654328406176),(394,10551929440923711389721),(402,26216945751939740300780551935304179265296927047712),(405,1032515439619671655611281924127),(410,123617277192009961460531234),(425,963872585375948886),(435,41377150591097325381933436711313350817),(440,2914887322415409610766),(443,26296350451642499535708185),(444,14794739153262386675778),(447,9335174016363987919017),(452,9187577560621595115701),(455,2031845),(457,12027736550504451858438),(458,871585959134110393705056444448),(461,1103505066156212320),(467,73449180359629785277874310),(469,136187610749469958703415500814),(471,136903225057464),(474,73450877460084016599351430),(480,14942159955973048975366),(481,20771479611373918284407259527203119136),(482,12175328513094859710474),(483,1630361895557636173),(484,6510288983),(486,8966085996559346221191),(488,16912449623),(489,8670987648019868237962),(490,264946977058585738679398121486),(493,8965946382771740328104),(494,133052987932793),(496,517249969260297448407461202620828797698114),(497,963856087935885343),(499,136351522906280),(510,623997044361407790160098787528),(511,76171513983568989845381297),(520,8965964399369407144070),(525,1013427576788140065),(528,1085492868750647503),(529,1026937277300465809),(530,9335137998015148269772),(531,1053908840372248633),(532,8892272009660383608988),(534,1085492869623087313),(535,103916131229862),(536,104576031414278396255133725),(538,32340979549718945017839630),(540,16913186940),(541,76171477306278364961145032),(544,57491443542417847953778846112267059206),(548,24181431311148993462222865),(551,1012654900665982928595003260938),(553,9298280541963551178928),(554,76171514204273408931684519),(557,710651029405472784137509625887),(561,133605831123122),(563,623996742166850881548722061527),(566,708177872841491411418101317646),(570,1121502421430018193),(572,10551929462364255281166),(575,119861331779735),(580,123158188392481),(586,123159664599129),(606,1139547609755197624),(607,9335174031210683580598),(618,123314123386407213708361757),(619,11585037196439035723823),(620,1360178899841269774),(622,9335147001915733975254),(623,1139536064883155144),(624,9187559537425448886422),(627,1026944424931295389),(635,1135030266232520860),(636,9298140900131283918875),(654,240188176272918688670088126495),(665,15089733908562725388294),(666,1917155),(667,1982691),(668,3579064710499651502097),(669,297137347494716228791800496162),(671,1008911880251244577),(676,123159866687693),(684,279803768724178321057532600345),(685,13282196222757367775272),(690,131957033337000),(694,106392556387442541883785295),(695,13355929156955920621615),(697,601694174053664785226502627466),(703,1121530463943147702),(708,1121530463741739208),(709,8265010643115799986209),(711,7342811698354348181614135569932316),(712,307042076882487431396084695084),(713,13429788193594314203180),(718,138554573168874),(719,131957302051020),(721,138554573168844),(737,4612203982417885093917),(745,869298094457823391),(748,1085473625350602849),(749,106394622792125094088638496),(750,13724918087124272185396),(759,9150688575525389566132),(760,76473708765688922161774772),(761,9298262511619103187123),(762,1135043461982617780),(773,3732416480631746550397719739105311),(775,309520072839559989372977274906),(776,132505983885488),(777,37783396411922745173442592),(778,36574175408367542557073440),(779,299615645240530850851462701088),(784,76473708761183123108593852),(794,8458074324795364698291946002014234),(797,1139547611096924190),(803,14351864145614343323654),(806,14647012050793696149510),(807,14315123789751604543522),(808,14499591230488700059682),(809,14647165183078376472610),(810,15089887040847405711394),(811,123158188507169),(812,3514655),(813,3547451),(814,309519165923766794971811274812),(816,3318025),(817,32340979549720044529565710),(818,9298253493974353764530),(820,3481873),(821,1022435325195247754),(822,4746363653743482677658356904484895),(824,3449113),(825,3547417),(826,65289927305010855410032787),(829,3416349),(830,1085473625216540847),(831,3547421),(832,3023135),(836,1121529912375050407),(837,869295345544593565),(838,14499591248083033849922),(839,3187015),(840,3186983),(841,3219763),(842,14942313105852063088706),(843,1139547611231617208),(844,36272091640008663909163026),(846,750248187656341085507639566350),(848,3481903),(850,3547439),(851,3350845),(852,711649014735487006),(854,80273610948710),(856,282280555275775397087943393298),(857,463043377573595008880301309966),(859,9150670553429292196040),(860,2515266397298923014271456770277404),(861,1089951383434608754),(862,1080944184179867760),(864,5132066197314351243354299105468572),(867,3547457),(868,23878019120503932116525078),(869,963849491604750369),(870,136351522816120),(871,1058448728514674830),(873,116560246251666),(874,15052993570294320398402),(875,74054823978158554413744268),(877,16175112400),(880,3383631),(881,11585118278274758623261),(882,3481935),(883,3514703),(886,29319698112943135964528654),(887,16644874295),(888,3449175),(890,131957033336999),(891,1121529911972389045),(895,109412398870107956041179215),(899,279807093454708262015361998880),(900,125356406628520),(905,277331515939597768003812868140),(906,1860080661596823626),(907,3416427),(908,8855491084563197567006),(913,1085489020795486384),(915,86441553801713006451875865),(917,1085492868750647441),(918,1139544862318485724),(919,11806208973589243494429),(920,7708093149182888012823166202634266),(922,139104060121269),(925,16644759648),(926,4888640139334331138165801559138478),(927,8633918497494601515146),(928,1008927827197239452),(929,34156139261156903793066016),(931,828762948696916136),(932,1562766664964194318),(935,12765561280205473407007),(936,648554082684100624),(937,9150675037785049981108),(939,101167351906343),(950,2776769487173769353358490985398902126799339552),(951,1080977169931051089),(955,8855364983771751915550),(957,80273610948632),(958,12986944725439260139545),(968,1008912430006657054),(974,133605831188693),(975,8966144560399012757672),(983,869295894494945425),(985,1080969473349263407),(991,24181431311140196295327758),(992,1982585),(1001,16644784218),(1002,1031429878388105249),(1009,8707921672962785788108),(1011,819735405792378934),(1013,837749804301860922),(1015,105565197238336),(1016,869293696008462448),(1017,927821796849270862),(1018,8929151952371149709393),(1019,117659825143894),(1021,119858848399450),(1023,1008886590141939808),(1024,7822338331537795268742),(1027,2292167328366708820805541968470033),(1028,8965959894120512471208),(1029,1121515067424448672),(1030,34154552733070276633559054),(1032,1292583126337929242),(1034,309519165813032273038830600224),(1035,138550546071676),(1036,544757697290793402271590924428),(1037,1094478076094898330),(1038,111225787599529900205940815),(1039,75264524470952838343073969),(1040,1085496716571312273),(1042,1121529911972421813),(1043,5132066197314388150353245138157755),(1044,626472924476876542457211945160),(1045,9335174031211018780849),(1046,9003105606939157643476),(1048,116010826260627),(1049,13577312602189237706800),(1054,14362787926),(1063,136351656190009),(1078,1589803657770450970),(1083,1121528812863414441),(1084,119858982084698),(1115,15705227370),(1140,8855491120847081283680),(1162,8264925050529462878257),(1164,1139514620849135674),(1165,12322934001327489499206),(1166,125359158403281),(1167,2031830),(1168,2031798),(1169,3383583),(1170,1445673074652528654),(1171,19647258425742143007178777),(1172,1117015860474355808),(1173,136354475065433),(1174,19647258394225192691089440),(1175,279803768576604378913216659487),(1176,10551947470165694996502),(1177,5801383230797183359292692140400662),(1178,136354475073632),(1179,16644833376),(1180,19647110820264355939139598),(1181,103366643826715),(1182,3383599),(1183,16644964464),(1184,12986944725439260139551),(1185,2892063),(1186,9298212957725321977899),(1187,869298644481982494),(1188,3383611),(1189,9298276039463033012434),(1190,1080943082252017745),(1191,824256599686439062),(1192,100617260703894),(1193,968374537145409671),(1194,1059731987518848873676346228762),(1195,16242032718),(1196,1026940026280878283),(1197,16644915306),(1198,1139544860908757149),(1199,3547423),(1200,16644980856),(1201,76473745663674069051441309),(1202,11806425149669892284448),(1203,2031858),(1204,14206428078128464511811598),(1205,16644522042),(1206,9187347846252058755240),(1207,136354475982944),(1208,11806749426435853090841),(1209,12482961466),(1210,1135024762163830873),(1211,1753209),(1212,10551947470165694996494),(1213,86441775180659589822799886),(1214,16644751542),(1215,11142315338119512449038),(1217,1008911880251637793),(1218,1094477525801844870),(1219,14630723674),(1220,1135043461982617785),(1221,13423141001),(1222,8892375595203142484102),(1223,1062978716488294539),(1224,14508844018487257410519054),(1225,10551974489564368805902),(1228,1085497264984948905),(1229,1139543212648366288),(1230,13577312604388730609711),(1231,14508844000472858901004302),(1232,1139547611231568050),(1233,1139543212648317130),(1234,19647258394216945615552526),(1235,1139547609419407541),(1236,29319845686869884500361230),(1239,1121530463808848073),(1240,8929061902373466005673),(1241,1117005963795832910),(1242,3514721),(1243,2892097),(1244,309514329630138468605683433504),(1245,279803768576604364068803043350),(1246,24181431311148993462222862),(1247,1085473625216385169),(1248,3121473),(1249,3383643),(1250,2892123),(1252,3416379),(1253,2580767),(1255,76170370064718250629636177),(1256,29319845722916825407553568),(1258,1414228693312036890),(1259,16980418780),(1260,8633945524040772264110),(1261,12765628834750780792858),(1262,3416445),(1263,14315123807345938333762),(1264,16980418748),(1265,136353804664890),(1266,16107069552),(1267,136351656951838),(1268,133606032556210),(1269,16309330098),(1270,103366643826827),(1271,8670811988390934077609),(1272,1062978718233223343),(1273,16644571200),(1274,133055941099616),(1275,1085473625686343855),(1276,1139547611231699122),(1277,16242311280),(1278,2892111),(1279,1589814654229069838),(1280,3416411),(1281,9298028305192797995054),(1282,1139547611231748312),(1283,2744607),(1284,24181431293125797785845774),(1285,16644685902),(1287,1134992872366907451),(1289,8929061886975671803965),(1290,783706608773414958),(1291,8265123215508995563547),(1292,16309330130),(1293,1117025214578163880),(1294,16242098279),(1295,837756402579324955),(1296,869297544702107818),(1297,16711983288),(1298,132505715417264),(1299,3481969),(1300,1914091971019407408),(1301,1135030266030686301),(1302,138554573168849),(1303,3383659),(1304,76471679376111494900334742),(1305,11806208971939372072977),(1306,19647110820272602746191886),(1307,6494024117452704669832),(1308,37783211921949166198521888),(1309,981884780365078567),(1310,1135011022429954204),(1311,1135039612953886896),(1312,102816753819802),(1313,9298276025712023183453),(1314,136351924731962),(1315,1121528814205796553),(1316,828762948562706598),(1317,19647258394225192691040270),(1318,98967321493582),(1319,125356406538407),(1320,828762948562706601),(1321,129207784136843),(1322,1139543212648317098),(1323,1360165705768886314),(1324,1008906378532102201),(1325,96218677321870),(1326,1139544860908855477),(1327,586850076478031976435410927754),(1328,1085473625686335657),(1329,5131994380164841107525385347923985),(1330,5801308950768048777592174132060182),(1331,1139544860908855483),(1332,76473745663672971553079447),(1333,837769598330101899),(1334,14020088508102268911676),(1335,13577366650333239574576),(1336,8965959893570152480902),(1337,7084252354570109820987),(1338,1026942225639629000),(1339,1121521666642092236),(1341,1090000867967975594),(1342,9335174031211018780839),(1344,136903694680169),(1345,136903694032953),(1346,75264635376617605148704950),(1349,136903694622889),(1350,1058442130840731787),(1351,7121289990349184712878),(1352,106115020226720),(1353,9298280542513307254996),(1354,1094477526070509718),(1355,1094477526070542490),(1356,139104060383445),(1357,8043744272225300602907),(1358,1099011914909311159),(1359,29319698112917294823948302),(1360,8265123232005697019962),(1361,1121530462063894697),(1362,136905573990569),(1363,8154384215269987958920),(1365,16617195810009183558124995084640542726),(1366,1292586425544015904),(1367,3579078226246335963158),(1368,1094498968359362743),(1370,27808651527885493341773846),(1371,846779546028187787),(1372,1292566082363932698),(1373,1121528811319795872),(1374,11806479192865420607517),(1375,9334921798841802350742),(1378,14631485530),(1379,9664618512),(1380,29319698112917294823981070),(1381,869296445190422574),(1382,10551803340134145040406),(1384,29319845736440270149648410),(1385,626472924366164552817562976456),(1386,8412557571359268733078),(1387,86441553765684210439553055),(1388,29319698112917294823981078),(1389,13577312604388730871887),(1390,8966176068551893532811),(1391,1589832798117167152),(1392,12987052816778924392473),(1393,1135043453861503065),(1394,97318457368710),(1395,1139516820946149533),(1396,106115153797167),(1397,94906506713487256108621874),(1400,1134963187700703323),(1401,1032515441575152628765896966170),(1402,309517654212968340240143351840),(1403,309517654397557380915957006361),(1404,76169411027718040785748122),(1406,8966176068551625236614),(1407,66497856824778177679360139),(1408,4612122915974116999197),(1409,1825580289944514897476308764278790),(1411,1099011915446427863),(1412,8043618117555973234715),(1413,34156139369260888915304480),(1414,1121523865061089449),(1415,111225344855148633803726895),(1416,851278747542053002),(1418,1121523865060974759),(1419,824256049930616982),(1420,1121529913046130869),(1421,10551893412126692425745),(1422,1139547611231781084),(1425,101167352135815),(1427,24181431293125797785845777),(1429,3579082724901046706193),(1430,1121530462130938039),(1431,34155069322960886986653713),(1432,8043618171433854951451),(1433,1094475876803010707),(1434,616568195125877223662843969680),(1435,1121529912375042229),(1436,828762948696940718),(1437,279805884750195533073965260814),(1439,123616834470152191827386402),(1440,2398346971400487747601),(1441,73450914349074063895675048),(1442,76473745650139080577949864),(1443,7464753749122787689680940827271182),(1444,792729753094414482),(1445,73146875104243433854058664),(1446,76473450479738995181469900),(1447,1116994968679555130),(1448,10551929440373620023313),(1449,15975272198044228198417),(1450,1121502422705299616),(1451,2434178864865468816020628893401122),(1452,1121529913046393045),(1453,136903694131257),(1454,34155991687204313848217632),(1455,12765709898993713274909),(1456,1139543212648267957),(1457,66498742345067554189582476),(1458,1085495067505270953),(1459,9187527987488172671030),(1460,1094477525197996179),(1461,86441775126610894857117713),(1462,1139536064882999453),(1464,15385147571206445949020),(1465,14020088509751939129436),(1466,942104),(1467,34155991763778151293124625),(1468,1099011913835520147),(1471,1139544311555875029),(1472,710652844971044110869247524896),(1473,1504253408134668358),(1474,86446239585456102966550550),(1475,37783211944481459865616416),(1476,37783211944482009621430304),(1477,117570471193471488694116358),(1478,1121528812326486185),(1479,8412557571358463311915),(1480,1950076232918056982),(1481,76171477324280667164786862),(1482,29319845686869884500394006),(1483,1139543212648243401),(1486,1058449279075721355),(1487,10588994098295986184221),(1488,1094477526137757862),(1489,101167351849095),(1491,1121528811319918761),(1492,2150183021712667094620374800023562),(1493,71031291813405979613216902),(1494,1121502422705299632),(1496,75264044968212307621019794),(1497,73146875099734884410867846),(1498,1121529912039489715),(1499,14362574876),(1500,1121521666105204940),(1501,75264524660127665212891353),(1502,9335119983616638746824),(1503,11806479192865622130720),(1504,11806479192865622065184),(1505,1139547610493149365),(1506,1139547609687875765),(1507,2398328957001978265617),(1508,963872581348958266),(1509,1121515068766740661),(1510,842273747780214938),(1511,963856088674541596),(1512,34155991763780352463994912),(1513,932341341542989959),(1517,869293696008708198),(1518,76473745663678469782593736),(1519,710635920009830720334532567054),(1520,1139547609419415733),(1521,1139547609687883957),(1522,1139544861915709645),(1523,1121523865061171369),(1524,76473745654662473696542925),(1525,1121523862846480534),(1526,9298280542513306992820),(1527,76171514204269013099806900),(1528,34156139337730741036646417),(1529,963857192078991494),(1531,13624279181),(1533,9664389136),(1534,116009685147786),(1535,124807120543915),(1536,14362787894),(1537,6936818045462168944774),(1538,1058448728716075162),(1539,819708462119526429),(1540,1121515066820567219),(1541,1491031),(1542,1058448728715903115),(1544,1445681871819456526),(1545,123615100291544634567647238),(1546,114859759342597481028821024),(1547,117269494144196338226946082),(1548,6977446036167375821851960610578439),(1549,122407096840658888262115334),(1550,103366643605651),(1551,11806208973589042167833),(1552,122105197422654854925770786),(1553,100067639099446),(1554,133605831155925),(1555,1067481219825541326),(1556,1085463728873414798),(1557,1058449279075868826),(1558,981904030141407378),(1559,139102986346675),(1560,1085463728604979342),(1561,995398333932773533),(1562,981904030141407383),(1563,34156102417216046910119953),(1564,1094478076094660755),(1565,869295345544462493),(1566,7121294492848293650486),(1567,1121529913046163637),(1568,869295894964723857),(1570,1441255788969852960),(1571,9298262516566905512115),(1572,1135012671898673308),(1573,98416425255046),(1574,8966135548799832473746),(1575,16616688737389691836617105506075492358),(1577,981890278393331745),(1578,76171514204269011489185972),(1579,76171514204273408931692711),(1580,76473561110659443088392348),(1581,1121523862913589427),(1582,15369437304),(1583,1049461873044013268),(1584,96718677547955175890878481),(1585,9003020029747459407968),(1586,129207784546474),(1587,16912924796),(1588,12885614656),(1589,14362869824),(1590,3579078221848289452046),(1591,927828394320977935),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1595,100949475365900790123339790),(1596,13577312602188029493265),(1597,16107618416),(1598,1121530463741477031),(1599,139104932995265),(1600,1876150),(1601,1753270),(1602,5801279234161443803739097009487903),(1604,12322861933837510909966),(1605,12987070831177165439005),(1606,160949132097932079029763121166),(1607,1121530463204548777),(1608,16107880560),(1609,12215107614),(1610,12322934001327489499150),(1611,911186135677808726171221499951),(1612,123159664451680),(1613,1135039063265132714),(1614,7600923336362504347663),(1616,8929021365024385925136),(1617,76473413397076021429518480),(1618,8412584591307564245127),(1619,73147133340642768407642226),(1620,68915892971992665942253714),(1621,102266662355002),(1622,1026919682899566760),(1623,1058449279075877039),(1624,98967322083358),(1625,76171477315281164759933111),(1626,102816753819818),(1627,101716571013289),(1628,869295344739156113),(1629,1116978476005138460),(1630,1139516820879220896),(1631,833266548525547670),(1632,16644177936),(1634,1139543212648366256),(1635,12322906976431257542726),(1636,12322906976431257542670),(1637,128105386942614),(1638,9187505475537887035527),(1640,9187577550176570228920),(1641,1121502421899878560),(1642,1139547611231781052),(1643,869297544702107808),(1644,1139544862251368636),(1645,833262699832221838),(1646,71032730812578761746538634),(1647,9298276039463032750258),(1649,36574175493945280184918033),(1650,9187528012779088347305),(1652,1121528812326428817),(1653,14362820666),(1654,9150593984537166274607),(1655,86441406101644783734988825),(1656,12987016787981905813536),(1657,86867928686625),(1658,1053944579802652841),(1660,16443531443),(1661,1139516821147680944),(1662,10604142622),(1663,9298140884736309698590),(1664,86871888371745),(1665,37783211921949165929889821),(1666,309521584070576447957808676896),(1667,977399328988913830),(1668,16241639454),(1669,8043694749126906568850),(1670,1121502422369714342),(1671,1121523865061171383),(1672,15033172055),(1673,15034138720),(1674,1080950782457413665),(1675,869295345141883040),(1676,134704335896755),(1677,136354475982937),(1678,8929233055652651655215),(1679,1103483076057931942),(1680,1089994262777110615),(1681,96768768655499),(1682,8929061902373466046630),(1684,76171514204247570341306537),(1685,1121528812259319953),(1686,76472675504782428916056208),(1687,128104850071694),(1688,9298280541963685331113),(1689,1121524963029229674),(1690,12080971897),(1691,136904567423190),(1692,1085473625350602798),(1693,1139547611231748280),(1694,112163810410637),(1695,7121262966551994310710),(1696,12987070831177367224352),(1697,12987016787981637378080),(1698,18112759891526742782501747786997104674),(1699,1634859997224173600),(1700,1139516820879220912),(1701,9298086833846011830353),(1702,869298094457921712),(1703,68915893008023661917364392),(1705,8670951612624034660490),(1706,129207985979598),(1708,16175112368),(1709,828762948696760467),(1710,9187577558970179969174),(1711,7121168378859754864656),(1712,106394622638968621897580576),(1713,8264843959342521901081),(1714,869295895300268189),(1715,6789226074074862731402),(1716,1121523863249158325),(1717,8265069165717538734161),(1718,86441406191725022686732313),(1719,6494042137350181625995),(1720,10552181674940316254239),(1721,1094475876803190950),(1722,1982678),(1723,8412584591307564245134),(1724,47689867897405986416921665534679031834),(1725,309519165923789311318398599185),(1726,11585118260681968443421),(1727,68915893012529460567990440),(1728,133053390200890),(1730,4543804501660713827417859042705548),(1731,824254950418817166),(1732,8965959894120512495790),(1733,15235186856),(1734,1026923531660058792),(1735,1117015865843703855),(1736,9298249016208954138736),(1737,869298094524981417),(1738,1121502422705234089),(1739,9335151513209392234664),(1740,68915893003520062491336849),(1741,1094478076094898346),(1742,1094477526137757831),(1743,8412557571909225865351),(1744,18777373889419200718953653516160606242),(1745,75263934283211826116313222),(1746,1657454962584387632),(1747,9150593984536293736537),(1748,968375087236792467),(1749,7121285486749288890539),(1750,977367990692626566),(1751,16644292638),(1752,279806791223248854758038175773),(1753,86444025976190899132301334),(1754,1022419932166873258),(1755,136904432885943),(1756,76472970648196653763477643),(1757,75264635255001721230229672),(1758,12080971800),(1759,2292167328366708793777896890294289),(1760,125356406562984),(1761,68915745411550324989280394),(1763,968376736571383955),(1765,113261778632782),(1766,927841584031326247),(1767,828762948898177171),(1768,981870484633411611),(1769,86446239585456102966550542),(1770,8265123242997524987979),(1772,16242262122),(1773,264946977058585753522872246294),(1774,1139516821147631786),(1777,1982551),(1778,1982519),(1779,1139544861982597307),(1780,16644874355),(1781,1490968),(1782,14631223386),(1783,1491059),(1784,123157383282784),(1785,66498447197151379519078544),(1786,136355684024416),(1787,711654509138894875),(1788,6862891406993494630427),(1789,963872585442344983),(1790,827014676003959742973000204302),(1791,15704965226),(1792,225322920576877649162462814225),(1793,564557484327566339441213956264),(1794,12080971878),(1795,1085468127255666827),(1796,133052987932786),(1797,460561452496959772361404833824),(1799,824254950418858126),(1800,13023757126250176700438),(1801,279803768724178316658479456278),(1802,869298093987979409),(1803,1139544311555645621),(1804,11806425149670160719904),(1807,1008889338719428704),(1808,76473745663672971553325268),(1809,138554573168781),(1810,1008911876089978911),(1811,1094492919300546707),(1812,16711983320),(1813,86868264230945),(1814,869298093920878737),(1815,1099011913835569335),(1816,6789226074625692450975),(1817,1058442681200550027),(1818,86441553675605619815735313),(1819,264946673646399610962649014289),(1820,11806461196059701379097),(1821,73449143430113391803678865),(1822,1117025760777003143),(1823,123315045737123898500644930),(1824,911196412064095052748571549750),(1825,1008923970047057953),(1826,105563720261665),(1827,106390084321065885076029457),(1828,1134992874514653270),(1829,1121530462869323956),(1830,4543774792309250200223153719959688),(1831,76473745663674070930456744),(1832,7896044218846057586715),(1833,68916815340722097963122844),(1835,8966135553199758000274),(1836,1445717610041507888),(1837,309517351981630540618521763869),(1839,1094498968694833299),(1840,963876435545997493),(1841,136354475221081),(1842,18136064199188363872485390),(1843,963817601472126993),(1844,1121529912375124149),(1845,1121502422235340957),(1846,1139540460647669941),(1847,264946977058585738679398146062),(1848,12765583798204147130397),(1849,1139547611231649980),(1850,15369650290),(1852,9335142493365619548306),(1854,1121502422705283232),(1855,14020088509750865256508),(1856,136345952141401),(1857,8855446014478036377647),(1858,950361788171845811),(1859,1139543212648169648),(1860,1121528814205477009),(1861,9003105611337204154580),(1862,1292559484488859662),(1863,8265069192108837552161),(1864,1062978719977996456),(1865,8855491110951476633678),(1867,36224383817068255530060829392864927776),(1868,1085481872895901865),(1869,1121513967376064598),(1870,828762946549137542),(1871,1026921882392625320),(1872,1139536614840287388),(1874,9298140877039728304144),(1875,1085463728873414795),(1876,279803768724178326555694850080),(1877,4543804502870635771214118203326608),(1879,32342344752912628957028366),(1880,29319845736439718850330655),(1882,824255500577489065),(1883,76472232863998246252265550),(1884,6491118844266153468700924303376398),(1885,1360181098864492558),(1886,1085468127255675049),(1887,601704753445912548736354107530),(1888,4888595568657767060404891605606545),(1889,981871590655615111),(1890,9335147007963584495797),(1892,981886983952621703),(1893,66498483964537087903039633),(1894,1139547609419653304),(1895,4543804506497560939119134182113424),(1896,37782510941182860168790047),(1898,6936818046012461826194),(1899,623997043402050974995499638963),(1901,856725236946700783730016108570),(1903,1026940026213728456),(1904,1032515439619671655611617468447),(1905,131953476305008),(1907,9298212975316300472413),(1908,9003105606937009897652),(1909,940910600448647946072283250748),(1910,1121529913448792245),(1911,76171477315281164759916679),(1912,9187573050975391776947),(1913,1094498968694874259),(1914,136904567431383),(1916,1049464069583937707),(1918,123159999938646),(1919,10551803340134145040398),(1920,12483739706),(1922,73450656274819710834868392),(1923,12765561280206010277919),(1927,8043645194133748531233),(1928,9335169500120178032760),(1929,9335151511563211907253),(1930,8782877617357913024862267493269518),(1932,3205006987011381251101328037863471),(1933,1135030266232520905),(1936,68915671611057732838457430),(1937,138555109589116),(1938,1080963428250927248),(1939,7600896314764337471503),(1941,14429241434),(1942,8855364976073895190575),(1943,10551974491763392094230),(1944,12214992912),(1947,37782326473734976247775261),(1951,65893393987040002270527634),(1953,76473745668175471400419512),(1958,9335169511665318731944),(1964,14362591262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc1c1873d0c21 0x75419e8c3f09fa 0x66c23385350f3a 0x116022812b005a) (w 0xc620cdc1350399 0x7364c281350392 0x66a0eacab7074e 0x1c64383419b826e)) (q (w 0x21243368900846f 0x5dc03e87d08613 0x1bf44c18c6f12be 0x45c0ab84b5015e) (w 0x23821d3c14d0986 0xc2476d446791d2 0x35ac224430993b6 0x236446d8767077e))) (q (q (w 0x73609b81cc8893 0xed2250c25d17a1 0x23464643b5839a 0x29643e8878b04ba) (w 0x63c43a884111b6 0x12ce43a87d10f16 0x2fc2269c2d31bf9 0x1d843b68f2d091a)) (q (w 0x226c4558e93114a 0x236c48a844889d3 0x91426982e88893 0x1c04352895f0dc2) (w 0x31bc03e85190e16 0x13a4224876f09a7 0xa5c04b81830362 0x30e418d821b00aa)))) (q (q (q (w 0x5340e683b5063a 0x33320e6c16f067a 0x1e140c884e90362 0xcf444d889f0f96) (w 0xc7410d8448876b 0x333419e81570362 0x134a224c33d11aa 0x6c418e876f0436)) (q (w 0x534261818302ae 0x5dc03e44d3867a 0x205a03ecc6f02aa 0x1fc42098d3314de) (w 0x1be44af8a2700fa 0x83412a83090dfa 0x8b418e407d85fa 0xdb41b5807d022e))) (q (q (w 0x1c1da844909a6 0xcf40a684c3039a 0x248203ec50b02de 0x14d44b581d51dde) (w 0x24820a6c02d0256 0x14d40f181cd953a 0xc240a680308613 0xb429a879d12d6)) (q (w 0x53630388348063 0x28bc48d854f0dfd 0x65c67887010dc2 0x130c429850b0f8a) (w 0x219442b8863077e 0x345a184c85d10d6 0x5bc6558d9502be 0xc240a68b1915d2))))) (q (q (q (q (w 0x14d443084fd10ba 0xc2611181c8829b 0x45c3a287150639 0x16141df860f0c5a) (w 0x1126108824c876b 0x1c2465b86290d12 0x10f42b885d50436 0xc843a2865d145e)) (q (w 0x31ec2c283b50c5a 0x37fc29a8c3f077e 0x28e2269c5890bae 0x21d452c87d1031e) (w 0x14c47228b868a63 0x37ac2eb83b50642 0x11f46ff85cd18f6 0x142c63384d3091a))) (q (q (w 0x13cc63983831e36 0x53427e85350f3a 0x4ac0228031005a 0x2dc438144d38986) (w 0x1f440c78e188a63 0x1b1c4da856d10ea 0x18b4190874d0e96 0x2a121dac585076a)) (q (w 0xed42eb85cd08fa 0x319c6ff8c7b1bd6 0x31cc269816f0a16 0x4ac018814d0986) (w 0x11429a84fd005a 0x564184831e876b 0x56614e89530822 0x2bc1d3898309d1)))) (q (q (q (w 0x1c01080250e7e 0x30cc2438a71152a 0x2ac421e815902de 0xed414e850b1de6) (w 0x114018814d0986 0xfe41f8802d0256 0x14d43ce84fd09e6 0x31c0ab836c815f)) (q (w 0xcf40ea8d95194a 0xa7417c8a8e818f 0x2bc19e80c700fa 0x30fc27e84f30706) (w 0x114095802d029a 0xc601885350f3a 0x4ac43c8ef302b1 0xb4018885b118e))) (q (q (w 0x142c787407d8a6a 0x21cc27e88c10e0e 0x23442c288990986 0x2ba42ac883e815f) (w 0x1f3c3c484fd1182 0x1f441180af0a16 0xc444c88c91196 0x27c2018c4c3008a)) (q (w 0x33c2022c3f707d6 0x38bc490407d832e 0x114279846108d6 0x2be035803109fa) (w 0x212c420807d0f85 0x31bc120407d9076 0xe0c1c284f2818f 0x11842358e2e829b)))))) (q (q (q (q (q (w 0x1c2c2ed87d082af 0x1ecc6378f151322 0x206c14281171306 0x2a546e181e5004a) (w 0x121c10d822914e2 0x30cc0b786b70afa 0x3c6c09584c30a16 0xfe41fb83f1029a)) (q (w 0x2e4c71784f307d6 0x56614e803102ae 0x56419e86651da9 0x55c5c98e2f08a2) (w 0x2bc27e8921053a 0x3c02057c12b00d6 0x2f1c79841d5805a 0xdb66788c748613))) (q (q (w 0xc721d3c1171321 0x101408b85511d76 0x1a944af86e102ee 0x6443858701108e) (w 0x37ac28a808d0ab2 0x31ec63a84131926 0x392a1dac33d18e6 0x1184235879d104a)) (q (w 0x1142798bb907f3 0x2a946dd44d3829a 0x13a6230846b104a 0x26441a082971275) (w 0x324c2af808d1b16 0x95410d83f10b66 0xfac30885790afa 0x391427484f307ee)))) (q (q (q (w 0x370228acc7318ea 0x2094141857d1d12 0x2ee448e847d07ee 0x134c0b7851514ea) (w 0x3c040a68f1b0256 0xc405784fd0a16 0x11ac2c44283805a 0x53478d84f31772)) (q (w 0x3aa45418bd088d7 0x31ec63a8cf304ba 0x2aaa269cc7318e2 0x16344c883730fca) (w 0xbac07881f90a7a 0x3aa4046892f0ab2 0x37ac6e08e130e0e 0x2094722825d1926))) (q (q (w 0x11f42598c6718f6 0x31c42698c73091a 0x1142be816f0436 0xa0c23583f707d6) (w 0x2bc01684c31e02 0x142c27e814d0062 0x9f473e8d8a83f3 0xfac308857906ce)) (q (w 0xfe4279428387ee 0x9f474842838506 0x11f439183f7104a 0x5341418bb9123a) (w 0x30cc4054283867a 0x16242f18cf91b16 0x15e40b783b5091a 0x11ac1fb83eb008a))))) (q (q (q (q (w 0x142c0fc81d50506 0x3c6c057812b0986 0x32aa0fcc03109fa 0xa0e0168b3710ee) (w 0x1bdc2bc855f1b15 0x247423e83f70b66 0x2bc1418a751772 0x7e40a680311e36)) (q (w 0x3c9c120414d89fa 0x7c474e428384ba 0x36dc3358e2705be 0x1a94141816f044e) (w 0x86c0cb8cf10e16 0x142c2bc857d0f8a 0x219423583f707d6 0x215c429885d029a))) (q (q (w 0xc4057802d0986 0x36220a6c4fd03f2 0xfdc30885791b6e 0x2eaa141c04507d6) (w 0x15f46db8d9d1b8e 0x13cc1fb83eb0af2 0x13f4057814d02ae 0x17620a6c1f90062)) (q (w 0x19aa0afc9f702be 0x15e42be84e1044e 0x57c23583f707d6 0xbe442e8ae902de) (w 0xa7419e8ed482bf 0x53417c8e2702be 0xb405784fd03f2 0x2f42057c0310256)))) (q (q (q (w 0xcf42c58caf04aa 0x5360578dec8257 0x1a940f2869b008d 0x1c2c2c68ba10ca6) (w 0x1c1c17182ed05d6 0x11e12e8ea919e2 0x314c02382831195 0x130c43981590f12)) (q (w 0x23443fc88c30ad2 0x11441188991182 0x5340ab84fd09e6 0x2bc018802d10b6) (w 0x13cc022882315d2 0x5340ab84fd1182 0xb401880af10b6 0x1f147938eae8063))) (q (q (w 0x9b449c404790ae 0x165431040af8102 0xfdc2bc414d93c2 0x5665bf84f507d6) (w 0x57e70b85770e69 0x1f420fcc20d1055 0x236446d8767186e 0x13a2141c8c10f5a)) (q (w 0x362c0fe436788ca 0x3c845838aa486e7 0x11c41b38c590686 0x13f4750850b0bbe) (w 0xd9e018892103aa 0x26821dac55f0b65 0xc4c55283f988fa 0xd0c1f5857d1e42))))))) (q (q (q (q (q (q (w 0x11c462c84f50c7a 0x11ae28584fd0bbe 0x11944128aa51ca5 0x1504285846b08c2) (w 0x177c0ea8367097e 0x16221b3c0311242 0xfdc5dc84fd0e82 0x31fc19f8de713c2)) (q (w 0x24842ef81d506ce 0x14d454243678062 0x177c1a289e11772 0x15dc65a8d8a88c3) (w 0x258c5518461097e 0x27845b685df09e2 0xbf46cb4461868a 0x2db44b18aa308c2))) (q (q (w 0x13b41a2882713c2 0x177c1b384f109de 0x75601881d51242 0xd9e40d805f1b35) (w 0x2a740f1881b028a 0x1ac28585351de6 0x254c116414583aa 0xd142088d9b06ce)) (q (w 0xc4035829d028a 0x7bc538414583aa 0x8a4790866b152a 0xfac022857d1cda) (w 0x3a840ac84f507ee 0xc40ea815708e2 0xc12022c50b09fa 0x367454a81ef02be)))) (q (q (q (w 0xd142088d9b0206 0xc40a2806b008a 0x40c518415783aa 0x1146198411197a) (w 0xcfc6ee8145044a 0xc40ab806b053a 0x2cdc6e0404583aa 0x145c432848d1852)) (q (w 0x1e43808d8719e2 0x10c4757816f1386 0x2cac3ae885f008e 0x11e42b83bf0f8a) (w 0x2ee45518b371c9d 0x11c3d184f116da 0x142c42e87c5032e 0x754261886309fa))) (q (q (w 0x217c01880450bbe 0x11e016885310b6 0x2ee45518b371955 0x217c2ef84f116da) (w 0x3a1c48e86c080d7 0x516018804504f2 0x3a240a28db71685 0x13f40ac885f0b2a)) (q (w 0xc40ea804500d6 0x1bdc1a74145805a 0x1624232847d18b2 0x474159875d028a) (w 0x21743a087c50342 0x1ac3d184fd0a16 0x216c42b8853008e 0x177c0ea802d0986))))) (q (q (q (q (w 0xb72023c031008a 0x38bc6db869708fe 0x1ae2ef8121053a 0x29a4335898f0a69) (w 0x5bc6558d5d04de 0xfdc66a8ae90692 0x2cb40208bb910ba 0x217c02382f918fe)) (q (w 0x75402285df00d6 0x1f7a016c02d0062 0x32d416e4017802e 0x2f9a018cad51b1a) (w 0x157c17f8bef0abe 0x20a2020cc7f03ba 0xa54021404593ae 0x1ae7058834808f))) (q (q (w 0x3c12090c4d11e6d 0x2a920a2c82d0bc6 0xcbc43041578bc2 0x3c643e241598f62) (w 0x57e3e587cf0fb2 0x215c4318e6f0f45 0xadc5a541a190b6 0x1ec20eac96d0e8e)) (q (w 0x1e3c43087d706ee 0xfae293862483c7 0x7de12681f7049d 0x22ac44c84430219) (w 0x24c46fc410d912e 0x2040bc443182ea 0x16ac11c853a88c3 0x7944cf446b8b5a)))) (q (q (q (w 0x134e28188cc8967 0xcdc31844e18996 0x20413689a489d3 0x14562bb8cb689df) (w 0x1b522acc1690f6d 0x35d22b3c4970932 0xee4032456989fa 0x134425b81530c66)) (q (w 0x2774500867b023a 0xbd468f862480cb 0x10fe21f86988adb 0x22022c4c2931b51) (w 0x37944268ae904ba 0x1ac22c5c56911ba 0x16aa239c45708e6 0x1c04394851907ca))) (q (q (w 0x15a469043e58832 0x168628488a68b1b 0x176645d87dd011a 0x75c11c8a810b51) (w 0x1a5417182eb05da 0x1ca41f289651c32 0x203c44988ed0d7e 0x37944268ae91102)) (q (w 0x28a22f2c56911ba 0x277c36181ff0832 0x12c32383610e1e 0x90407780f10216) (w 0x17640bc824302ee 0x1e542f28923127a 0x203c44988ed0c1a 0x22040cb858d091a)))))) (q (q (q (q (q (w 0x1f746f2884d15d2 0x1e520ffc56911ba 0x7fc20cc90f0936 0x23720ffc56911ba) (w 0x10122ecc5690832 0x17ac70445e5811a 0xbb419a86251222 0x23b41b0835f05c6)) (q (w 0x45c5c7460f901e 0x25ec0bb824110ce 0x65c4778923127a 0x37944268ae91102) (w 0x146230cc56911ba 0x1b54310c40d098e 0x186435f87010c1e 0x140c45388cd011a))) (q (q (w 0x176443b87950a12 0x22040cb81ff1212 0x213444988ed15d2 0x12342b488dd1bca) (w 0x7fe2c688bb0fba 0x1b54379860f0939 0x123444988ed06f2 0x2f2c74f449d8c1a)) (q (w 0x157424e83d7070e 0x23bc1b082e30c52 0xf5e6f2884d091a 0x277c3798c190c8d) (w 0x2334310812d06f2 0x2fc2848503114e 0x248c4da817902ee 0x65c1eb86bf0d8a)))) (q (q (q (w 0x2374407889311da 0x163445d87dd0ad2 0xb1470443798c1a 0x220417c8b2d13ee) (w 0x3794426848d06f2 0x237420c81ff02de 0x104c2d043798ad2 0xf946a285aa87af)) (q (w 0x248c17582ed144e 0x5e449c89a50d0e 0xaec70443e5832e 0x379442682f905ba) (w 0x289c1eb85ac8833 0x106407681790d0e 0x15a446e87950322 0x22046878553165a))) (q (q (w 0xf5e6ba8de5109a 0x159431184830831 0xbe42d28d75094a 0x12766f2884d1102) (w 0x5bc67d89b11c11 0x23746f2884d15d2 0x315c524458d8ad2 0x5bc07e8ca70b1a)) (q (w 0xbe42b488dd15d2 0x10622c6cde5109a 0x2ba40b782df03d6 0x213417c856911ba) (w 0x2cb42c684199bca 0x16822c6cde5109a 0x95465083d70102 0x16340ee82c5175a))))) (q (q (q (q (w 0x5bc20c81010fba 0x16942b488dd15d2 0x37944268881165a 0x35bc0dc43d79aea) (w 0x4040818c4b0626 0x35d416f82db067a 0x9bc66989b11b2a 0xbe41eb849d03d6)) (q (w 0x21344408ae902de 0x259c2b488dd1bca 0x2cb424182dc87af 0x35d470482c50cfa) (w 0x242413b8bad0082 0x2374574816f07ae 0x22044b382f90ad2 0x3822020cde5109a))) (q (q (w 0xf5e6f2884d03d6 0x125c1ec826106f1 0x101428d8519071a 0x248c37287011912) (w 0x3b40bc87950d0e 0x2374407889311da 0x1f7447d80410ad2 0x46c0b087b684c3)) (q (w 0x18942468539037a 0x363415d82b910ce 0x229c13082dd056e 0x1f743b889830fea) (w 0x26c753809900a2 0x237447781c71692 0x7ac02083590ad2 0x2134127807903e2)))) (q (q (q (w 0x16241eb82a71bca 0x37944268d7507ae 0x26e4da895480a3 0x284c270811b0a2e) (w 0x2ee430881690f6e 0xaec15c8625091a 0x213447782d9056e 0x1040cb88671bca)) (q (w 0x15620b0c56911ba 0xca45c4861109c2 0xb1c2f68911070e 0x15742eb82c50bd6) (w 0x23bc24186290c4a 0x1040cb88671aea 0x3cba1bcc56911ba 0x1edc270811b1af2))) (q (q (w 0x24441c3861102d2 0xb142f582c70bda 0x123431486250aba 0x58416e80ed06f2) (w 0x219c28587dd032e 0x71c111805500be 0x15a446e88ef0b12 0x21340f88d750082)) (q (w 0x19d2028c0511bca 0x14470441618a12 0x1466f2884d03d6 0x2e8c1bcc0fd0d75) (w 0x1441288d2305be 0x1466f2884d1aea 0x1c04055810f0a35 0x248c13680af0cd2)))))))) (q (q (q (q (q (q (q (w 0x1dc43fa88a70d0e 0x1e4047809902f2 0x2ae020856911ba 0x2be5c1854f078d) (w 0x2bc2b38b3f0649 0x1c5c37287010a32 0x125c34186871246 0x152c56d40af8826)) (q (w 0x28bc37387290802 0x161c1de85710e36 0x5d40458c130daa 0x126420980af02f2) (w 0x224c47685a1092e 0x1042b488dd101e 0x86c4848d7511f6 0x14246ba40af854e))) (q (q (w 0xc962f58cd8821f 0xc2c19083291222 0x22c00286ab051e 0x49c4af865b02f2) (w 0x104c4a08ad90e16 0xa9c057810f114e 0x89c43389031c12 0x7ac127821b0446)) (q (w 0xfc40788931a46 0x40c07e86bb0156 0x237402083591c8a 0x4043ee87950ad2) (w 0x3b46f2884d1aea 0x31f2055c0511212 0x49e15280af8576 0x379442688ef1b19)))) (q (q (q (w 0xb74028800d024e 0x213405582df03d6 0x281c64a40519bca 0x71c1498e08824f) (w 0xb7c0f881eb00a2 0x379442680ab05ba 0x2ae2858d7480a3 0xde2152c1011ae9)) (q (w 0x21346ba830b8206 0x2f408843799bca 0x155c0eb83c10cc2 0xab4176808b0472) (w 0x5e423085ab0b5a 0x19cc513835f06c2 0x1c2c38286c712be 0x104c0cb8ad91282))) (q (q (w 0x5a41638624817b 0x53c08b87b700de 0x38241af81750642 0x1ccc26186c712be) (w 0x2042d68bd10ee2 0x18a41f285530422 0x2f424684970932 0x203c44988ed0826)) (q (w 0x1f740cb805104aa 0x229c2b488dd0082 0x43c1bc8795007e 0x2f647d80ab01da) (w 0x382404082a704c1 0x9e413987710fea 0x43c45380bd1212 0x2ac3ee819700a2))))) (q (q (q (q (w 0x2f62b488dd0082 0x24440388b6d02d5 0x23bc1af8bc11426 0x1fd2088c8670082) (w 0x26d4130c51b0a12 0x2ee40de81110d8a 0x1aec2ae8625091a 0x2fac15d82b70572)) (q (w 0x9e47048d8d0b12 0x65c12a835911de 0x237402080ab0fba 0x7c40f582dd0ad2) (w 0x2f46ba805105be 0xb7a028cde5109a 0x213405e82dd015e 0x7ac70480511bca))) (q (q (w 0x379442680bd05be 0x2be2698d7480a3 0x14ca05ec4c909a5 0x2f428b411181de) (w 0xde617a8e08817b 0x3794426805105f6 0xef610689b080a3 0x4043ee8e451271)) (q (w 0x23746f2884d01da 0xf1e02083590ad2 0x5e2028c05112cd 0x166c5dc43d79d1a) (w 0xbec43b85b508a6 0x43c45343d98abe 0xf96028882f011a 0x1006003800d020d)))) (q (q (q (w 0x237420cc1a70f29 0x1f7224ec0410ad2 0xa966f2884d054a 0xa92270c2ed0f29) (w 0x125c0ff43e587ca 0x20bc2b488dd0932 0xac461041ff80a2 0x131426941138226)) (q (w 0x248c38085171aea 0xa9407683e502f2 0x153e24e856911ba 0x75c4d2823307ad) (w 0x155e17582ed1842 0x155c1e3811306b9 0x20bc020880f11da 0x19c46ba879500a2))) (q (q (w 0x5e449186bf0d0a 0xa9424e80ed07ca 0x1a5420785a08227 0x145c1ef854f0226) (w 0x237444988ed0a36 0x248c3808d750ad2 0x127407683e502f2 0xf47264113854a)) (q (w 0x103445380910b72 0xd642b488dd0816 0x131c269403d8082 0x15a446e803d0a32) (w 0x248c38081030616 0x127407683e502f2 0x7fc2c5890904aa 0x21346ba87950226)))))) (q (q (q (q (q (w 0x20bc152816d1bca 0xa9c704403d80a2 0x21dc01e85670caa 0x162c12c82571212) (w 0x259c089848d03fe 0x203c44988ed0f2a 0x15a446e8de5109a 0x5b4028882f0082)) (q (w 0x7fc130403d854a 0x5b42b488dd0f2a 0x248c380804104b6 0xf43b8807f02f2) (w 0x12740768051105e 0x313a01ecd75054a 0x2fc025801903f6 0x5e40bb82430482))) (q (q (w 0x246156895f0d4a 0x1abc07787c105e1 0x23b432786510c8e 0x44e6f2880f1126) (w 0x21341198757047d 0xf4028882f1bca 0x1b1c270836083f7 0x306c057423f8082)) (q (w 0x8fc08981d715b2 0x244044808503f6 0xd841af82e3055a 0x104407889311da) (w 0x1a943638051105e 0x15a446e851b0e16 0x4541d08032810b 0x3e4175835d0562)))) (q (q (q (w 0x1432f8c170cde 0x11e400d804d0c8e 0x17942018177017e 0x43c453808d05d2) (w 0x1b84042825b04b2 0x1c04363895f0ce6 0x224c476851b0e16 0x15a446e8de5101e)) (q (w 0x6e028882f0082 0x164c2628d470ae1 0x2c0c39286d5077e 0xce206840f0a66) (w 0x64019803f0459 0xc74481821b048a 0xcc443389111d0e 0x224c47683230666))) (q (q (w 0x16942b488dd101e 0x954046801b0816 0x1a9408b804104ae 0x20bc4af82e9017e) (w 0x101a019c32100a2 0x38fc2a8851713fa 0x13412286b9037e 0x2e2c1e0804b0232)) (q (w 0xba405f86a5011a 0xfe348865512be 0x305c01f80f10f29 0x23b41ae80331842) (w 0x103c6f2880f1126 0x9642b488dd0036 0x257c174804104ae 0xce4538051105e))))) (q (q (q (q (w 0xf0402587570489 0x1abc3e082f101e2 0x224c4768c210ca2 0xf46f2884d101e) (w 0x144417825704b2 0xfe02082e3017e 0xfc026c2eb0f29 0x1a944af82e90066)) (q (w 0x144417808d0082 0x1340204033914e 0x379416f884c807f 0x367c433404d807a) (w 0x5401f8c171716 0x23bc171804d03ea 0x2134407889311da 0x104028882f1bca))) (q (q (w 0x2f2c1c340158abe 0x1cc01fce091772 0x7d401080250162 0x1446f2884d11de) (w 0xde402640219aea 0xd740a787b70042 0x21342ae855f002a 0x16e412a80411bca)) (q (w 0x1c2c28b896704aa 0x6c3fa840b0066 0x237200ac56911ba 0x866ba8569017a) (w 0xfa012cbb910ed 0x157c2db80338b36 0x8448885b90aba 0x1b144da89671aea)))) (q (q (q (w 0x379442688ef002a 0x5612a801b0816 0x379442688ef0065 0xaba010c55f0aba) (w 0xce71f8655066a 0x23b42c180211222 0x15a446e880f1126 0x95c12c85b70082)) (q (w 0x145c0208051105e 0x9546ba856911ba 0x166c0128e088043 0x160c5f580331222) (w 0x259c6ba80210b76 0x277435f87010a2e 0x540bb86831246 0x23bc12a825904ae))) (q (q (w 0x2134407889311da 0x102c01e80411bca 0x103c028882f011a 0x15a446e801b114e) (w 0x7142818a1c802b 0x131435c88cd0ade 0x195438686d509aa 0xab4315856911ba)) (q (w 0xd841af80910e3a 0x203c028882f0082 0x102010c8ed1126 0xefc057402589c2) (w 0x9401082330ae2 0xd841af80910e3a 0x104407889311da 0x86028882f011a))))))) (q (q (q (q (q (q (w 0x1b5426a84c50265 0x12c00285330cee 0x9044bf80bf0032 0x24f417481770486) (w 0x240c01086bf1246 0x203c44988ed0b2a 0x20bc046856911ba 0x14ca002c58300a2)) (q (w 0x90405f80190096 0x24f417481770486 0xcd2010c08d1246 0xd841af802589c2) (w 0x244471f80210d7e 0x203c44988ed000a 0x103c028882f0082 0x237400d88a7081a))) (q (q (w 0x92002c0150ad2 0xd841af880f11da 0x19144888e3f0082 0x224c476835f0642) (w 0x130c020856911ba 0x240c29b8a54804b 0x13144888b0312fe 0x2fc00c821b0096)) (q (w 0x90436a84d51c7e 0x8417481770486 0x9435f8923127a 0x203c44988ed000a) (w 0x103c028882f011a 0x237400d88a7081a 0xd82002c0150ad2 0x274438586c70122)))) (q (q (q (w 0x23400a80050a2e 0x203c44988ed114e 0x20bc020856911ba 0x18a2002c10f00a2) (w 0x143ee40159772 0xbd460482dc800b 0x259c43b803d1c12 0x142468de5109a)) (q (w 0x185430b40058156 0x6e101853a8033 0x1b1c1b0809106bd 0x1b1c3528eb88043) (w 0x84385851a804b 0x23b43ee81ff011a 0x162c020880f1126 0x43c4538413105e))) (q (q (w 0x143ca890911ba 0x35d4285856900a2 0x15a446e80410832 0xce09e8c0c800b) (w 0x1b4a01ec22514b5 0xc6c02a816908d2 0xfe09b800d063a 0x2742020c4130dd9)) (q (w 0x29ea025c4cb04ba 0x281c63b404d81b2 0xa6c069831e80a3 0x22614d82dd010b) (w 0xb740f8829b038d 0xbec16e409185be 0xa60148874815f 0x145c3828a271039))))) (q (q (q (q (w 0x1894311848d0aa6 0x10f42218c62817b 0x157c64785b8817f 0x3e615e864281b3) (w 0x1f42087c5eb0c4a 0x44e3b388d91c6e 0xb9a08ac2890621 0x63c6b64119909e)) (q (w 0x4bc40889788267 0x53e2ff8e04827b 0x6fe46b85ff11b9 0x7165c2843110b5) (w 0x71e2bc83e90fc5 0x29420ebc18f124d 0x6dc1b741fb85f6 0x181445041ff84f6))) (q (q (w 0x80e27f84fd112e 0x29da116c18f0629 0x8ce312851f17ca 0x174211fc47702e9) (w 0x364a120c2c5056e 0x380c1b4425b85ee 0x78419d826184b6 0xa9e0da8c3a854b)) (q (w 0xd4c3d4819d0f0d 0xabc28088ae855f 0xabe1a983e30f9a 0xabc65c8cd70fed) (w 0x39841b542b18306 0xac40c182af0676 0x334c158897c855f 0x60c15787f704f6)))) (q (q (q (w 0xac62758eca855f 0x21c472182af0835 0x1b2c45742af855e 0x399c3e642e7855e) (w 0xb9c15787630a02 0xb9e1df8b2a855f 0x1f62185caa10341 0x1f443ed87cf1b62)) (q (w 0xc8e3cd87cb0f8a 0x28d2198c2bd1ad1 0x234167893905a6 0xb4e17e8eec859f) (w 0x9744b2808d1821 0xcd620e85188667 0x12da1a9c5831615 0x390441b43598996))) (q (q (w 0xe861068dc086f3 0xda21acc12506b1 0x62439743c19e4a 0xf1e6cd89fa8313) (w 0x8946e08325127d 0xc960f588eb078e 0x7ac19283431dc5 0x3b8c15e82dc864b)) (q (w 0xd0e0f588eb1b1a 0xf7e1a1881b13f5 0x4d609a81370d79 0x340a1f1c05f078d) (w 0x21fc051890b1b22 0xbcc16082f51a2a 0x2443da890d05c6 0x1af409f88cb09a2)))))) (q (q (q (q (q (w 0x24340f58ee307c6 0x1ed409d8343064a 0x2460f883df026a 0x2460488a9513f5) (w 0x24fc17a82fb1dc5 0x2ff429a8ab08147 0x4d611182251742 0x367409a80850d79)) (q (w 0x1af2042c0a30122 0x22e209dc0fd0206 0x24409dc13b0c02 0x27ea042c0851212) (w 0x31f2048c0a31742 0x28c771813f858a 0xf1c04881eb127e 0x1e8a042c0850446))) (q (q (w 0x2463cd87ab0e9e 0xbe45aa83ff06dd 0x3965cf80e48147 0x353a192c9cb1af9) (w 0xbcc15243439afe 0xf1e2ff8004854b 0x2c21efc3b10ac9 0xf8e1c38039075a)) (q (w 0xf3e1e782270b01 0x2e421f2c6bf1c31 0x8444cd43e981e6 0xd405b43ff9d0e) (w 0x10661728c8c880f 0x7ea20dcadf0a31 0xb7c06a83511952 0x1076511870903d6)))) (q (q (q (w 0x2fb2218c19309dd 0x7ac20e829d0892 0x1daa20eca230e12 0xf1c4ab887b09de) (w 0x112658587d08887 0x5bc23bcae9037d 0x127627e810688f3 0xc4c20e84790046)) (q (w 0xa741088cfb06d2 0x343c16b82910536 0xb5c51182910e12 0xb5c5118d8c89a7) (w 0x134c6d1847889ab 0x8e14e829b0046 0x365467d83130839 0xa4426a802304de))) (q (q (w 0x110c684402385ae 0xec476b441d8642 0xa745f6856506fa 0xa746ba44438522) (w 0x72e0e5810309a7 0x71a063c7b3018d 0x105c59d44d5945a 0x235c0c8878e89c3)) (q (w 0x36641b744ef8fae 0x14ee0c181550cae 0x153e1af89c11cfd 0x92e6548dab0495) (w 0x34f22a8cd290885 0x120c6ba455787de 0xa4414e870910ee 0x41a2acc2d71446))))) (q (q (q (q (w 0xcdc5a0456f9772 0x21ec47f87b10ed6 0x1b5c2f94587878e 0x4042694589988e) (w 0x236c233899c8203 0xe04569446790ea 0x134e30d84ab19a2 0x72c11182d904a5)) (q (w 0x23c20e8c028447 0x3b411180590046 0x21408081cb000e 0x288c29d829d0ab2) (w 0x41c27e810105ae 0xa6c08081cb000e 0xfec2cf408582de 0x13b409b864502ce))) (q (q (w 0x15640e58049173a 0xb5c0c1836b0202 0x15bc0cc852e8447 0x139c0b3807100de) (w 0x158c0248007026e 0x2fb422181831446 0xa4414d829d0446 0xdac2ac81010396)) (q (w 0x40429d82d70306 0x20620ccc2d71446 0x288c314856316da 0x15bc278803e8447) (w 0x15466c85e90446 0x2e7409b8db9063a 0x36b201fca23000e 0x3abc3d84223800e)))) (q (q (q (w 0xf1c6ec88c70fae 0xa0e637828304a7 0x140c05b841d92ae 0x85c67d81070376) (w 0xa741fd87090422 0x72c00382910536 0x156404281011446 0x13b616b8629184e)) (q (w 0x167a2c5c0b10839 0xa4401f822309da 0xa6c0e585590202 0x339438444ed85ae) (w 0x18a432284ed0b32 0xa4411186250bd2 0xa6c0e581011446 0x8a402644ed85ae))) (q (q (w 0x84410b858a809b 0xf54465458b8c52 0x23022c6c7db1202 0x2f443e888d907aa) (w 0x2f443e843d58b1a 0xf561ea808d0fb6 0x13d41f8858b0e11 0xc7402c814100a6)) (q (w 0x189431b804d0bd2 0xfc2768a230446 0xa4416b8559010a 0xa740e581010536) (w 0x137c553841c8283 0x8442b18217070e 0x50402d83171b72 0x17a42768637009a))))))))) (q (q (q (q (q (q (q (q (w 0xfc11186250c52 0x72c148829b053a 0x21408082d71446 0x2f447f403f8ab2) (w 0x6fc1e38dd913f6 0x6642618c4712ae 0xa7401f855905ae 0x189423480ea809b)) (q (w 0xa4414d858902d2 0x16c02a831c80b7 0xfc0e5804d026e 0x28dc141404d85ae) (w 0xf5405a87b280b7 0x16c18e811700b2 0xff41c08957086e 0x6ec28184831456))) (q (q (w 0x85c1b4804d020e 0x1c14d82110ac6 0x21451181010396 0x2fb42a985590332) (w 0xa7401f829105ae 0x21bc03389a4809b 0x289c64b405b8f96 0x5d47498ae90d0e)) (q (w 0x1f2c45288ab1136 0x1564026844280cf 0x1f6a026c03f05ae 0x12342c380bd8892) (w 0x1ecc63783fd00b6 0x168c1b480b10702 0x110c1088563042e 0x14c53d8583184e)))) (q (q (q (w 0x2e7418e805900c2 0x2fb42a9804d0452 0x3b4148829d007e 0x40416b8a230396) (w 0xfe0cc8559010a 0x136486825d1109 0x1c080849d007d 0x41a01fc29b0396)) (q (w 0x94a02dc0070a06 0xf1c46b87d7011a 0x18e429b857b12ae 0x4dc23c8356826f) (w 0xa4411e805b0c4a 0x21401f83130536 0xa740e5810105ae 0x1f4425087c6826f))) (q (q (w 0x232a0a0c7db0f96 0x66646d87b5155e 0x8f423c8c49007d 0x21d2111c29d010a) (w 0xba44dd892307ca 0x226c557889884a7 0x6660cc82530f4e 0x1f1c3cd804b0f9d)) (q (w 0x84c0cc87db0fa2 0x4dc2468223067e 0xfc02d832101da 0x72c2ac8101010a) (w 0x33fc0a0404b8536 0x384c4ab41378fa2 0x1afc70c887a8283 0x6661748923078e))))) (q (q (q (q (w 0x226444d84c90281 0x4dc4fd81991156 0xd145f685530a76 0xa4402d804b067a) (w 0xfc1908a2301da 0x72c2ac8101010a 0x127414e829b05ae 0xa6c0e580070202)) (q (w 0x12e2538ecc807f 0x235202dccff0fa1 0x35ac46d40858faa 0x16c11b41418ede) (w 0x1f2c3e887c70fc2 0x13fc23c41998fb6 0x404011824b007e 0xa7414d82d91446))) (q (q (w 0x41a011c29105ae 0xfd420442238a12 0x404111803e846f 0xfe14d81cb000e) (w 0x2fb2080c2291935 0xa20e5c2fb0abe 0xb7a111c87109fa 0x1c2417d81cb08aa)) (q (w 0x72e01f8291053a 0x5bc125cae91be9 0x2e7471e8c4a84a7 0x366401181b90be2) (w 0x29841b58369157e 0x278438485d305ee 0x8e148829d067e 0x329a125c29d0495)))) (q (q (q (w 0x92c0b782611bd2 0xda4148829b053a 0x38242fb80428497 0x10c1378eb48087) (w 0xc4c1298291053a 0xa743a9829d0496 0x31740e540438522 0x8c021860d05f2)) (q (w 0xa940f58e9e8047 0x8a460e81da8087 0x3a7c510833b13b2 0xbe43068c5d0086) (w 0xf8c03c89688397 0xdec04480770436 0x12ac08384010372 0x120c2f0833d128e))) (q (q (w 0x2fb45868623151e 0x72c0ee820b040a 0x28c0c1817d02de 0xb7407681e51646) (w 0x34343068c5d0086 0x28520e5c2f90046 0x27b460e87ff15d2 0x2c8c02181cb067e)) (q (w 0xbe46868c5d05ba 0x5ba0e5c0230c1a 0xb6c0e580431b1e 0x2a741ee40438046) (w 0x7842a385410497 0x72c02188f303be 0x151c12588f28087 0xbdc17981cb0a82)))))) (q (q (q (q (q (w 0xd8c18c41cb8086 0xbdc17983431b82 0x37c45748aca8497 0x72c12582f705e6) (w 0x1f02011c0430046 0xb2021c6410bce 0x25dc0e5c5030a12 0x190432280430bde)) (q (w 0x7ac17b8a488087 0xd8c74f424b84de 0x140c7a64253995a 0xd2412582531d42) (w 0x94a021c0430696 0x94e2a283490496 0x3b8c0098ce31b79 0x32b412a827704ea))) (q (q (w 0xa5471e82de84df 0x106a141c2f305b6 0x2a3404c829b8ede 0x60c2c182831d3a) (w 0x373c6a4827504aa 0x27dc15d8f13197a 0x30bc261804304a6 0x26a2141c2f305b6)) (q (w 0x2a3404c80790ede 0xa0c48487db0276 0x3b46a482750306 0xa5465e82df02fa) (w 0x94c4fb82bb1e26 0xb6c61784c30086 0x18dc52f409985e6 0x6e406980cd0592)))) (q (q (q (w 0x3a7414980fb05ba 0x166476287c0819b 0x96c13782f313ee 0x10c12985450b06) (w 0x294c02b8d8481f7 0x179c16385370b02 0x4ee16e817d0c86 0x18dc164815b0371)) (q (w 0x4ee16e817d0276 0x14dc26183cf0535 0x167c09d8295185e 0x33412a818301f6) (w 0x2640f889f7048e 0x32f41798d4904ea 0x15142c1825b04de 0x27dc49f804304a6))) (q (q (w 0x160c2a2826f05e6 0x10e021825304b6 0x2c2c04cc54b0081 0x1f7c39388ce81f7) (w 0x1f7a09dc50d0a0a 0x60c076817d02ea 0xb74023896082b7 0xcd4385895f02b6)) (q (w 0x27dc13a890b0ee6 0x32f41798d490306 0x56e021825b0d9a 0x259a123c24b1e21) (w 0x56c26186430bce 0x10c123825b0d9a 0x1f7c57387b882b7 0x21a40ad812f024a))))) (q (q (q (q (w 0x91c12d86cd05e6 0x298a129c0430046 0x56a137c4e31d02 0x1f7c13787b90236) (w 0x1dcc12988cf0a0e 0x27dc12a82751216 0x32f41798d490306 0x21a4123825b0d9a)) (q (w 0x322a021c0230086 0x1e5c7408cef1286 0x1f7c0c58503117a 0x1b320adc8cf0a0e) (w 0x2a7a0c5cc3b1a2e 0x3a0420a808101ea 0x60c0d887730f2e 0x22f40ad87b90316))) (q (q (w 0x141428187df1152 0x4ea0adc8cf0a0e 0x142445e8d1b155a 0x1f7c09782b31152) (w 0x6c40d587730f2e 0x56c264818b0306 0x10c489802310d2 0x11642e086988277)) (q (w 0x13241338b890192 0x1c0c310418b865e 0x170c487847315e6 0xcbc26488f10192) (w 0x1e5a064c289024a 0x1bf433f81510212 0x4260928e71156a 0x126428480c91151)))) (q (q (q (w 0x5c08487971a36 0x244c19784c90fbe 0x32601188690f72 0x326064850b1a35) (w 0x324645818b10d9 0x494489832f0596 0x32601188690f72 0x1ee4064819d0f2d)) (q (w 0x21a4489815b0276 0x3102064c0430046 0x340413a8e2d147a 0x34d2084c183033e) (w 0x60c09dcd171876 0x5ba084c16f0212 0x2d4c526413b8276 0x4bc28b82b30e16))) (q (q (w 0x36f40098cb10936 0x32b450c87c08027 0x4c7838275087a 0x145c38089c31962) (w 0x13241558dbd0936 0x4e1258cab102e 0xa2414a86e30f6d 0xb7414a891082b7)) (q (w 0x1f8449880ed0bee 0x257c2fd88bf0a16 0xbcc57185170e16 0xb7414a87c08317) (w 0x257c179893101da 0x398c6d785170e16 0x90445d419d8192 0x1c0c21e8d0501be))))))) (q (q (q (q (q (q (w 0x1ea428b8ad1065e 0x142c6b284951536 0xbcc25780c9033a 0x424009818b0bf6) (w 0x8c0b780430192 0x142407a88be8317 0x14e44e788ab15b2 0x1f843ba8a03025e)) (q (w 0x6c41b4879915c6 0x28ac09d83471aca 0xbcc257818b0992 0x10c06481090026) (w 0x21820c5c02302de 0x21945228c790aaa 0xda44fb875d04aa 0xbcc09d83470362))) (q (q (w 0x145c3828a270026 0x4240c5886b0992 0x8c0b780430192 0xb7407681c48277) (w 0x36041798023052a 0x257c00984af0276 0x21ac26485170e16 0x10c06481090316)) (q (w 0x278a009c02302de 0x62c00987c50a16 0x8c0c58b4f0046 0x17e479589768027) (w 0x8f400980c90087 0x22ac209890c8213 0x181477e413b8a32 0x676281896e8317)))) (q (q (q (w 0x143a0cfc18b11ad 0x16dc241817d0852 0x31f45968d3904ee 0x235c0cf8935047a) (w 0xadc21782c505ba 0x92c6f882f3068e 0x91e28488ae833f 0x36fc44d82538c0a)) (q (w 0x96c0c588c084b7 0x235c0c5c17d0fa2 0x60c46d829505ba 0x62e0c1818a84b7) (w 0x96e12a825b037d 0x118446085051135 0x96c3b342679262 0x27dc6a6836b04ea))) (q (q (w 0x92c6f882f3033e 0x235a0cfc02310ba 0x35ac20285a70a96 0x96e3b3889b0102) (w 0x9dc703868b1be1 0x9bc12d88da84df 0x3f408181b90ffe 0x289c0cf85830a1e)) (q (w 0x1d9c13386870dca 0x5f43e8818301da 0x3baa07ec02310ba 0xda44708321068e) (w 0x5a212dc2f31a92 0x34c2d18e2307ee 0x6e408380cd01d2 0x452066c17d0802))))) (q (q (q (q (w 0x7c45e98b230436 0x96c1b280cc81d3 0x14244ee819f0b06 0x230409780fd01d2) (w 0x1d9c13386831392 0x60c0be87d101da 0x21741258df105e6 0x2fc5af40cd8046)) (q (w 0xd1c16288e10f5a 0x9dc33e89f71a92 0x3f428488af019a 0x92c6f882f31182) (w 0x1d9c13386831402 0x60c0be87d101da 0x6e2066c02310ba 0x3a617989f7068e))) (q (q (w 0x3a446d8c7711ad 0x140c44d88af0102 0x1a1c37280cd0a0a 0x8c42e876704ce) (w 0x60c076824b1be2 0x6fa066c17d0fa2 0x93c0478bfd0482 0x1a0c4e4830f0436)) (q (w 0x1eb4190811b159a 0x9d40d883691492 0x60c0be87d1019a 0x37c4179802310ba) (w 0x24da047c0ed0496 0xdac21782c518fa 0x37c4179823d1a72 0xa540df40cd8496)))) (q (q (q (w 0xbcc066808f05ba 0x259a047c24b1be2 0x19f415d82951aba 0x23a066c2f305ba) (w 0x113462f40e98212 0x140c37b8b3705a6 0x42607483c701fb 0xf1c37b8c35166d)) (q (w 0x13241734115819a 0x121c37b83c68237 0x3340748109022a 0x17ac2418f428213) (w 0x3f46ba4115934e 0x1f5c05d88c70a06 0x42443088ff129a 0x9dc13a80e9022a))) (q (q (w 0xbcc047802306ca 0x60c066817d01da 0x3242478c8a81fb 0x136c4918b810e02) (w 0x23fc3d88db3116a 0x426047802310c2 0x12ac22f8241078d 0xcc463e8b2d0aba)) (q (w 0x5f40768109123e 0xc846a48183019a 0xda4162842f068e 0x3412084c2f301fa) (w 0x4c46888cd1d02 0x39241208b2d0192 0x11c428184870906 0xc841a382c50212)))))) (q (q (q (q (q (w 0x8f407e8d4906d2 0x60c06682f3011e 0xb1463e80e88193 0x32469c836b085e) (w 0x3a7a064c23d05e6 0x33606482f91a6e 0x183417c8c5d1d3d 0x31741258e9e81fb)) (q (w 0x1fea084c60d05f2 0x140c08480130496 0x4e064808f047a 0x4c074824b0199) (w 0xe042558b0c8027 0xb6c2d1820b06f6 0xbe408380d5174e 0xdec51285a2811f))) (q (q (w 0x188c62a85e10956 0x23c16f820b161a 0xbe43068c5d1d3e 0x1f4403f8662811f) (w 0x2ba446c885d0ece 0x188c62a85c700c6 0xb7c14481e50416 0x8c009816f015e)) (q (w 0x62a064c32105f2 0x1d9c46d88d704be 0x2e9c066cae910ba 0x11d40b7808f0192) (w 0x6ac3068c5d1d3e 0xda4009802306aa 0x33416f408f85f2 0x11d404781ef174e)))) (q (q (q (w 0x8c0b7836906aa 0x183462e8e9f0026 0x62c46b408f85f2 0x2ba442e876711b6) (w 0x81413d827d05be 0x8c0b7808f04aa 0x183462e8e9f0026 0x62c3b3408f85f2)) (q (w 0x236c46b8475122a 0xda4574835510ba 0x120c58688770422 0x317474f801302de) (w 0x8c04782f90c1a 0x86c48a8e00819b 0x217446d88c10ece 0x167457487911936))) (q (q (w 0xf64011801302de 0x171c1aa84750192 0x8143118c5506d2 0x33405782df0416) (w 0x60c047850b0a06 0x183462e8e9f0046 0x120c689408f85f2 0x334c10282df15d2)) (q (w 0x4c0b7808f1016 0xbe43068c5d1d3e 0x8140fc8d24811f 0x33bc4e58aea8193) (w 0x22bc3d687d11182 0x2ba4066c85d0f16 0x172c58e85750982 0x33442b184d30286))))) (q (q (q (q (w 0x177c69d8401046a 0x3494144817d0906 0x4c0b78d0d05be 0xc841b7818306fe) (w 0x31fc06483690696 0x8c3068c5d1d3e 0x11da06ac08f05f2 0x23c63f80d514fa)) (q (w 0x23e17c801302de 0x24c444d80f5048d 0x33b40b740d595ae 0x2ba43e840e98026) (w 0x5bc0478d8e8213 0x2ba40b741158026 0x217408988c08287 0x60c12a82810286))) (q (q (w 0x44e0b78cbd1a92 0x7743a3829513e9 0x4c08a850905e6 0x62e009816f15d2) (w 0x30ea0a1c0130285 0x2f7c3d680d50306 0x8746ea808d0242 0x230446c88e11136)) (q (w 0x50c42e878b0fa2 0xbcc009802302de 0x396c3d640d5822a 0x230446c88e11136) (w 0x35945748a2b10ba 0x62c08a82f301aa 0x356011801302de 0x142c16e82951a39)))) (q (q (q (w 0x35465e811302fa 0xbcc009802302de 0x2ba41cd40d5822a 0x4860ee83da8227) (w 0x75403185b11a99 0x77409086230a6e 0xe6c6fa812185e6 0x8c00981150286)) (q (w 0x77400983db01aa 0x5ba06ac11505e6 0x50e08a80130226 0x62e0c189bf02a9) (w 0x2f7c46c812112dd 0x22bc44d8d6d011a 0x21743c587d10736 0xbcc011816f15d2))) (q (q (w 0x141c0c585030a0a 0x356009811501aa 0x248c08e823f16bd 0x1afc3eb81219386) (w 0x11745ab418b8c0a 0x13a460a86330476 0x19e43a2815302a2 0x1f5c471811d0242)) (q (w 0x2af41af82011006 0x17ec3028601066e 0x18140c5887b09a2 0x54620b84048243) (w 0x20c44c480af0289 0x395c231854701ae 0x51614e8a9d1562 0x30145db81f10335)))))))) (q (q (q (q (w 0xa7423885350d9e 0x178471741539bc6 0x57456e842317fa 0x228410484110336) (w 0x202416e8d890ed6 0x1fc0468ba11b3a 0x247c5db87d71b6e 0x378c14e860508e2)) (q (w 0x5bc29a80790a82 0x2eda03fc07902a6 0x378c2388d9d0336 0x54c6db88fc82a7) (w 0x18ac0a285fb0c0a 0x1f7a0a9c4711bc6 0x36dc076835d124a 0x5765d08a9505c6))) (q (q (w 0x62e1038a411b81 0x3b40b789690fad 0x7940c582dd026a 0x2a5c190821b02ba) (w 0x150403f81531036 0x11c4605829d028a 0x12bc2fd86051bc6 0x218463481210c56)) (q (w 0x1594169407f8c0a 0xdbc68b827717b6 0x14b4032414585f2 0x14ac0da8bb702b2) (w 0x378c2548a77028a 0x247c30288e51906 0x13445db406588e2 0xdbc19081b50c62)))) (q (q (q (w 0x2cb45ed85d7175a 0x18146f18065166e 0x11c4641891f05f2 0x10fc318406593ba) (w 0x13440348d7d16be 0x11c41838bb702b2 0x17ec30286010c12 0x277450089c90cf6)) (q (w 0x1a609783150d06 0xdbc19089d51671 0x19403481b506d6 0x1e3c18a86831392) (w 0x4bc641830705f2 0x247c3028ed111ae 0xe2c1e2406588e2 0x18bc249856b08f6))) (q (q (w 0x133426785dd0daa 0xc2228f070972 0x19540e186df0e72 0x2f0460f82010462) (w 0x277437886bf177e 0x1a0c34289231402 0x180430480f5062a 0x1e3c194812f0bf6)) (w 0x238c4478803061e 0x19443d8329025e 0x38c0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,777464126960781036820095041567),(2,1982578),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,123158255820975),(10,9187523509179662303416),(11,5111781306086415294320222111416352),(12,36574175444396339576037408),(13,297137347494716231541116469282),(14,8597119583838905966732),(16,71946493676246668789299004826024402958),(17,123158255853751),(18,1072111387911702669827462397966),(20,1008911881928704047),(21,109413756493959),(22,1094496220117393614),(24,8412557571358597644438),(25,1058448728715944075),(28,954875282531164297),(29,596757224603021240072737521798),(30,1058448728514699406),(31,1121499123834839191),(32,34155733468823776454246414),(33,991322),(34,76473745663681218024734920),(35,8965946382771606061176),(36,105563720744993),(37,1139547610023633080),(38,9298239982621621100591),(40,86744596985428897320542222),(45,9298167939323516395550),(46,129207784038539),(49,1062978719843827886),(50,58335282892299683873685535),(51,23021327195927062636994912010663819882326988636182),(53,460568706568773605417541820448),(54,8929075414271926919334),(62,7140002459411691748480985925689398),(63,58034269075629479643529248),(66,1031447472856350753),(68,842274297670353043),(71,1121519465471074484),(72,856720400505552597449374777372),(75,56826155070416369027793036),(76,279806186981727002874874167310),(77,874040981626041832441477595162),(80,927837191354318991),(81,9298280515572252205216),(84,12885844032),(85,1982623),(86,53198639723788536736989320),(87,1121496924475957398),(93,309514329630138465305336471574),(94,4868332949770555592031013840355358),(95,73752739939530917873901651),(96,1116978473857425467),(97,51683349887643250088689678),(98,227808473021317092718367973402),(99,747788326878469900157426458666),(100,5132066196405848931071673605955753),(101,127242468005662085500534803),(102,37222805977165798200087597716752187424),(103,8117414157133615882380),(106,132506185113783),(108,1121530463808782505),(111,69289822828910869351608530264234631194),(112,1099011914909573335),(114,37782289539703984942719001),(115,41875103893079899000691297442077204512),(116,1117015867253072055),(124,1139544860908789941),(125,279807093676091713846755196942),(126,1121502422369730728),(127,828762947891486858),(128,9298240006267967332491),(132,8265010640365879156766),(134,7018337710537631101633530939990094),(135,1139547609688113333),(136,1012654900665982928595003195398),(137,74054971462036404374454319),(138,123158255820980),(140,136352328237113),(141,37782879903088132489469969),(143,30243141911099288541449203515457273870),(144,58034269075629479643316253),(145,9298240006262598221958),(147,10588940058398791647246),(149,2620642485899528022227460489402541957425365071),(152,16644980950),(153,86441406191734919298015257),(154,73449143452635238231269527),(155,343044507239979073989135290770696922464286),(156,22747295570864065900159207174052491719712086163470),(157,871585958838908400247044276256),(158,27506087995559712257204238),(159,9187559516534123962535),(160,1080987069696835665),(161,134705208369335),(163,981886983952629915),(164,125903880405126),(166,9335169526511544369340),(167,12080971891),(168,12322933991431280402446),(170,123155906691105),(171,1121529912375287977),(173,6369129756311500936870677155897403),(175,38884340952089902412651269944693350430),(176,7969961829224555110547),(183,1425454),(184,104575478007447634317598735),(185,8966176081197418266670),(196,11806208973589243486237),(197,8412557572458176372890),(204,343044507442818028933417540403493760925726),(205,1022419930287661190),(206,136354476023904),(208,38884340952089902338576044580126580750),(225,282280554095039643588122443794),(226,86446239720617418101612566),(227,8707921672962785812686),(228,94018043199622),(229,16309264599),(230,1117026864315777211),(235,2398346975798534291481),(236,92918531571846),(237,99515601338502),(241,56220880485825171643924522),(244,2028466290842674116885172300431366),(246,792729753027223687),(249,101717040808103),(250,95668787273862),(251,1049438780548047018),(252,9335174031211018723497),(253,1121496924341788841),(254,76473745663674071601545384),(255,1013416031379857553),(257,1843278),(265,1008911880251736097),(271,10994736874783114616842),(272,117660630597718),(273,864791739540963375),(277,102266259726474),(278,10551929459065653248025),(279,1053944579198673062),(281,76473745668181519654199480),(282,626472924476808986263375249577),(283,7637875395503328444557),(288,133604757184693),(293,106115154436265),(297,123159194689632),(304,68915893008025861477556399),(322,594274090083935931278956806284),(323,56081603305559),(327,11289920813158069854226),(337,7160294778276284340555670570369083),(339,1013416031312847005),(343,14362001441),(344,68009641239055374371422353),(345,29319845682366284873023505),(358,12215287976),(359,23878683261842879380979743),(360,1085473625350676640),(361,1121529913448865973),(384,136904567161014),(385,9150454358654328406176),(388,55011437747523621059026966),(389,38884462676264130927638662805811617806),(394,10551929440923711389721),(401,39881586512057762335909090680954421278),(402,10588994080701652656157),(405,1032515439619671655611281924127),(409,279798327561762288056119066655),(425,71633024244755130426712096),(428,12765583798203610259485),(435,1094478076094898315),(438,106393737087149650016329760),(440,2914887322415409610766),(441,9335174031210213441704),(443,26296350451642499535708185),(444,911196412064140109638250856502),(447,9335174016363987919017),(452,9187577560621595115701),(455,2031845),(457,12027736550504451858438),(458,871585959134110393705056444448),(461,1103505066156212320),(464,1026922431947088043),(467,46847646609190231015153678),(469,136187610749469958703415500814),(471,136903225057464),(474,1121528814205796521),(478,8929061901823307538601),(480,72542670466868099532832912),(481,20771479611373918284407259527203119136),(484,6510288983),(486,8966085996559346221191),(488,16912449623),(489,8670987648019868237962),(491,14508844018487257410486286),(492,75264524628593118952161449),(495,131957033476264),(496,517249969260297448407461202620828797698114),(499,136351522906280),(500,15975128083406243708953),(501,1121530462734844065),(508,9335174031209475530930),(511,1139543212648169641),(512,117658348609675),(515,62870636635070970534658183),(520,8965964399369407144070),(524,19647073926776208520060942),(528,1085492868750647503),(530,9335137998015148269772),(531,1053908840372248633),(534,1085492869623087313),(535,103916131229862),(536,34155069282443883503075345),(538,32340979549718945017839630),(540,16913186940),(541,76171477306278364961145032),(544,57491443542417847953778846112267059206),(551,1012654900665982928595003260938),(553,9298280541963551178928),(554,76171514204273408931684519),(557,710651029405472784137509625887),(560,10551893412126692392977),(561,133605831123122),(563,7464550728467797809687260811755567),(565,500915584819723041118006952914951292125218),(566,708177872841491411418101317646),(570,1121502421430018193),(575,119861331779735),(580,123158188392481),(601,50474424068028620913950734),(606,1139547609755197624),(607,9335174031210683580598),(618,76171182131347190468714702),(619,11585037196439035723823),(620,1360178899841269774),(622,9335147001915733975254),(624,34155991790794801254899726),(627,1026944424931295389),(628,14020088509750529499165),(631,123155906347041),(635,1135030266232520860),(636,9298140900131283918875),(650,8744815161657745858729),(654,240188176272918688670088126495),(664,13023964329771623342172),(665,15089733908562725388294),(666,1917155),(667,1982691),(668,3579064710499651502097),(671,1008911880251244577),(676,123159866687693),(679,309520072249192106574746091552),(680,41875732786451680946991902815616917681),(683,13624377485),(685,13282196222757367775272),(690,131957033337000),(691,123314123386405014953541657),(692,1982689),(694,1121515066753458342),(695,616563056342643159948204327046),(697,601694174053664785226502627466),(703,1121530463943147702),(711,7342811698354348181614135569932316),(712,307042076882487431396084695084),(719,131957302051020),(721,138554573168844),(749,106394622792125094088638496),(762,1135043461982617780),(773,3732416480631746550397719739105311),(777,37783396411922745173442592),(784,12986944727088460570656),(794,8458074324795364698291946002014234),(797,1139547611096924190),(803,14351864145614343323654),(806,14647012050793696149510),(810,15089887040847405711394),(811,123158188507169),(812,3514655),(813,3547451),(821,1022435325195247754),(832,3023135),(836,1121529912375050407),(838,14499591248083033849922),(839,3187015),(841,3219763),(843,1139547611231617208),(846,750248187656341085507639566350),(848,3481903),(850,3547439),(851,3350845),(852,711649014735487006),(854,80273610948710),(857,463043377573595008880301309966),(867,3547457),(868,23878019120503932116525078),(870,136351522816120),(877,16175112400),(880,3383631),(882,3481935),(887,16644874295),(890,131957033336999),(891,1121529911972389045),(899,279807093454708262015361998880),(900,125356406628520),(905,277331515939597768003812868140),(907,3416427),(917,1085492868750647441),(918,1139544862318485724),(920,7708093149182888012823166202634266),(925,16644759648),(929,34156139261156903793066016),(932,1562766664964194318),(936,648554082684100624),(951,1080977169931051089),(955,8855364983771751915550),(957,80273610948632),(958,12986944725439260139545),(975,8966144560399012757672),(983,869295894494945425),(985,1080969473349263407),(991,24181431311140196295327758),(1001,16644784218),(1009,8707921672962785788108),(1011,819735405792378934),(1013,837749804301860922),(1015,105565197238336),(1017,927821796849270862),(1019,117659825143894),(1021,119858848399450),(1023,1008886590141939808),(1024,7822338331537795268742),(1027,2292167328366708820805541968470033),(1028,8965959894120512471208),(1029,1121515067424448672),(1030,34154552733070276633559054),(1034,309519165813032273038830600224),(1035,138550546071676),(1036,544757697290793402271590924428),(1037,1094478076094898330),(1039,75264524470952838343073969),(1040,1085496716571312273),(1042,1121529911972421813),(1046,9003105606939157643476),(1048,116010826260627),(1049,13577312602189237706800),(1054,14362787926),(1083,1121528812863414441),(1115,15705227370),(1164,1139514620849135674),(1167,2031830),(1168,2031798),(1169,3383583),(1172,1117015860474355808),(1173,136354475065433),(1174,19647258394225192691089440),(1175,279803768576604378913216659487),(1176,10551947470165694996502),(1177,5801383230797183359292692140400662),(1179,16644833376),(1180,19647110820264355939139598),(1182,3383599),(1183,16644964464),(1185,2892063),(1186,9298212957725321977899),(1188,3383611),(1189,9298276039463033012434),(1191,824256599686439062),(1192,100617260703894),(1193,968374537145409671),(1194,1059731987518848873676346228762),(1195,16242032718),(1196,1026940026280878283),(1197,16644915306),(1198,1139544860908757149),(1199,3547423),(1202,11806425149669892284448),(1203,2031858),(1205,16644522042),(1207,136354475982944),(1208,11806749426435853090841),(1209,12482961466),(1210,1135024762163830873),(1212,10551947470165694996494),(1213,86441775180659589822799886),(1214,16644751542),(1215,11142315338119512449038),(1217,1008911880251637793),(1219,14630723674),(1221,13423141001),(1222,8892375595203142484102),(1224,14508844018487257410519054),(1225,10551974489564368805902),(1228,1085497264984948905),(1232,1139547611231568050),(1233,1139543212648317130),(1234,19647258394216945615552526),(1235,1139547609419407541),(1239,1121530463808848073),(1241,1117005963795832910),(1242,3514721),(1243,2892097),(1244,309514329630138468605683433504),(1245,279803768576604364068803043350),(1246,24181431311148993462222862),(1249,3383643),(1250,2892123),(1252,3416379),(1256,29319845722916825407553568),(1259,16980418780),(1261,12765628834750780792858),(1262,3416445),(1263,14315123807345938333762),(1264,16980418748),(1266,16107069552),(1267,136351656951838),(1268,133606032556210),(1269,16309330098),(1271,8670811988390934077609),(1273,16644571200),(1276,1139547611231699122),(1278,2892111),(1279,1589814654229069838),(1280,3416411),(1282,1139547611231748312),(1284,24181431293125797785845774),(1285,16644685902),(1287,1134992872366907451),(1289,8929061886975671803965),(1291,8265123215508995563547),(1292,16309330130),(1293,1117025214578163880),(1295,837756402579324955),(1297,16711983288),(1298,132505715417264),(1299,3481969),(1301,1135030266030686301),(1303,3383659),(1305,11806208971939372072977),(1307,6494024117452704669832),(1309,981884780365078567),(1311,1135039612953886896),(1312,102816753819802),(1313,9298276025712023183453),(1315,1121528814205796553),(1316,828762948562706598),(1317,19647258394225192691040270),(1319,125356406538407),(1320,828762948562706601),(1321,129207784136843),(1323,1360165705768886314),(1326,1139544860908855477),(1328,1085473625686335657),(1330,5801308950768048777592174132060182),(1331,1139544860908855483),(1333,837769598330101899),(1334,14020088508102268911676),(1336,8965959893570152480902),(1337,7084252354570109820987),(1339,1121521666642092236),(1342,9335174031211018780839),(1349,136903694622889),(1351,7121289990349184712878),(1352,106115020226720),(1353,9298280542513307254996),(1354,1094477526070509718),(1355,1094477526070542490),(1356,139104060383445),(1358,1099011914909311159),(1361,1121530462063894697),(1362,136905573990569),(1367,3579078226246335963158),(1368,1094498968359362743),(1370,27808651527885493341773846),(1372,1292566082363932698),(1373,1121528811319795872),(1374,11806479192865420607517),(1378,14631485530),(1379,9664618512),(1380,29319698112917294823981070),(1382,10551803340134145040406),(1387,86441553765684210439553055),(1388,29319698112917294823981078),(1389,13577312604388730871887),(1390,8966176068551893532811),(1392,12987052816778924392473),(1393,1135043453861503065),(1394,97318457368710),(1396,106115153797167),(1397,94906506713487256108621874),(1400,1134963187700703323),(1401,1032515441575152628765896966170),(1402,309517654212968340240143351840),(1403,309517654397557380915957006361),(1404,76169411027718040785748122),(1406,8966176068551625236614),(1407,66497856824778177679360139),(1408,4612122915974116999197),(1412,8043618117555973234715),(1414,1121523865061089449),(1415,111225344855148633803726895),(1416,851278747542053002),(1418,1121523865060974759),(1419,824256049930616982),(1421,10551893412126692425745),(1422,1139547611231781084),(1425,101167352135815),(1427,24181431293125797785845777),(1429,3579082724901046706193),(1430,1121530462130938039),(1431,34155069322960886986653713),(1432,8043618171433854951451),(1433,1094475876803010707),(1434,616568195125877223662843969680),(1435,1121529912375042229),(1436,828762948696940718),(1442,76473745650139080577949864),(1443,7464753749122787689680940827271182),(1446,76473450479738995181469900),(1447,1116994968679555130),(1448,10551929440373620023313),(1450,1121502422705299616),(1452,1121529913046393045),(1453,136903694131257),(1454,34155991687204313848217632),(1456,1139543212648267957),(1457,66498742345067554189582476),(1458,1085495067505270953),(1459,9187527987488172671030),(1460,1094477525197996179),(1461,86441775126610894857117713),(1465,14020088509751939129436),(1466,942104),(1467,34155991763778151293124625),(1468,1099011913835520147),(1471,1139544311555875029),(1475,37783211944481459865616416),(1476,37783211944482009621430304),(1478,1121528812326486185),(1481,76171477324280667164786862),(1482,29319845686869884500394006),(1483,1139543212648243401),(1488,1094477526137757862),(1489,101167351849095),(1491,1121528811319918761),(1492,2150183021712667094620374800023562),(1494,1121502422705299632),(1496,75264044968212307621019794),(1497,73146875099734884410867846),(1498,1121529912039489715),(1499,14362574876),(1500,1121521666105204940),(1501,75264524660127665212891353),(1502,9335119983616638746824),(1503,11806479192865622130720),(1504,11806479192865622065184),(1505,1139547610493149365),(1506,1139547609687875765),(1508,963872581348958266),(1510,842273747780214938),(1511,963856088674541596),(1512,34155991763780352463994912),(1513,932341341542989959),(1518,76473745663678469782593736),(1519,710635920009830720334532567054),(1520,1139547609419415733),(1521,1139547609687883957),(1524,76473745654662473696542925),(1526,9298280542513306992820),(1529,963857192078991494),(1531,13624279181),(1533,9664389136),(1534,116009685147786),(1535,124807120543915),(1536,14362787894),(1539,819708462119526429),(1541,1491031),(1550,103366643605651),(1551,11806208973589042167833),(1553,100067639099446),(1554,133605831155925),(1556,1085463728873414798),(1557,1058449279075868826),(1558,981904030141407378),(1559,139102986346675),(1560,1085463728604979342),(1565,869295345544462493),(1566,7121294492848293650486),(1567,1121529913046163637),(1568,869295894964723857),(1570,1441255788969852960),(1573,98416425255046),(1574,8966135548799832473746),(1580,76473561110659443088392348),(1581,1121523862913589427),(1582,15369437304),(1584,96718677547955175890878481),(1586,129207784546474),(1587,16912924796),(1588,12885614656),(1589,14362869824),(1590,3579078221848289452046),(1591,927828394320977935),(1592,12886392896),(1593,13825917006),(1594,15033876576),(1596,13577312602188029493265),(1597,16107618416),(1598,1121530463741477031),(1600,1876150),(1601,1753270),(1602,5801279234161443803739097009487903),(1608,16107880560),(1609,12215107614),(1610,12322934001327489499150),(1612,123159664451680),(1613,1135039063265132714),(1614,7600923336362504347663),(1617,76473413397076021429518480),(1622,1026919682899566760),(1623,1058449279075877039),(1624,98967322083358),(1625,76171477315281164759933111),(1627,101716571013289),(1628,869295344739156113),(1629,1116978476005138460),(1630,1139516820879220896),(1631,833266548525547670),(1632,16644177936),(1634,1139543212648366256),(1635,12322906976431257542726),(1636,12322906976431257542670),(1637,128105386942614),(1640,9187577550176570228920),(1641,1121502421899878560),(1645,833262699832221838),(1646,71032730812578761746538634),(1647,9298276039463032750258),(1652,1121528812326428817),(1653,14362820666),(1656,12987016787981905813536),(1657,86867928686625),(1658,1053944579802652841),(1661,1139516821147680944),(1662,10604142622),(1664,86871888371745),(1667,977399328988913830),(1669,8043694749126906568850),(1670,1121502422369714342),(1671,1121523865061171383),(1672,15033172055),(1675,869295345141883040),(1676,134704335896755),(1677,136354475982937),(1681,96768768655499),(1682,8929061902373466046630),(1685,1121528812259319953),(1686,76472675504782428916056208),(1687,128104850071694),(1688,9298280541963685331113),(1691,136904567423190),(1693,1139547611231748280),(1695,7121262966551994310710),(1696,12987070831177367224352),(1697,12987016787981637378080),(1700,1139516820879220912),(1701,9298086833846011830353),(1702,869298094457921712),(1705,8670951612624034660490),(1706,129207985979598),(1708,16175112368),(1709,828762948696760467),(1711,7121168378859754864656),(1712,106394622638968621897580576),(1713,8264843959342521901081),(1715,6789226074074862731402),(1718,86441406191725022686732313),(1720,10552181674940316254239),(1721,1094475876803190950),(1722,1982678),(1723,8412584591307564245134),(1725,309519165923789311318398599185),(1731,824254950418817166),(1732,8965959894120512495790),(1733,15235186856),(1741,1094478076094898346),(1742,1094477526137757831),(1743,8412557571909225865351),(1744,18777373889419200718953653516160606242),(1745,75263934283211826116313222),(1746,1657454962584387632),(1747,9150593984536293736537),(1751,16644292638),(1754,1022419932166873258),(1755,136904432885943),(1759,2292167328366708793777896890294289),(1760,125356406562984),(1763,968376736571383955),(1765,113261778632782),(1766,927841584031326247),(1768,981870484633411611),(1769,86446239585456102966550542),(1773,264946977058585753522872246294),(1777,1982551),(1780,16644874355),(1781,1490968),(1782,14631223386),(1783,1491059),(1784,123157383282784),(1785,66498447197151379519078544),(1786,136355684024416),(1787,711654509138894875),(1789,963872585442344983),(1791,15704965226),(1794,12080971878),(1795,1085468127255666827),(1799,824254950418858126),(1800,13023757126250176700438),(1801,279803768724178316658479456278),(1802,869298093987979409),(1804,11806425149670160719904),(1807,1008889338719428704),(1808,76473745663672971553325268),(1809,138554573168781),(1810,1008911876089978911),(1811,1094492919300546707),(1812,16711983320),(1813,86868264230945),(1815,1099011913835569335),(1816,6789226074625692450975),(1817,1058442681200550027),(1818,86441553675605619815735313),(1819,264946673646399610962649014289),(1820,11806461196059701379097),(1821,73449143430113391803678865),(1823,123315045737123898500644930),(1826,105563720261665),(1827,106390084321065885076029457),(1832,7896044218846057586715),(1833,68916815340722097963122844),(1835,8966135553199758000274),(1836,1445717610041507888),(1839,1094498968694833299),(1842,18136064199188363872485390),(1844,1121529912375124149),(1845,1121502422235340957),(1849,1139547611231649980),(1850,15369650290),(1852,9335142493365619548306),(1855,14020088509750865256508),(1856,136345952141401),(1857,8855446014478036377647),(1858,950361788171845811),(1861,9003105611337204154580),(1863,8265069192108837552161),(1867,36224383817068255530060829392864927776),(1868,1085481872895901865),(1869,1121513967376064598),(1870,828762946549137542),(1871,1026921882392625320),(1874,9298140877039728304144),(1876,279803768724178326555694850080),(1877,4543804502870635771214118203326608),(1880,29319845736439718850330655),(1883,76472232863998246252265550),(1886,1085468127255675049),(1887,601704753445912548736354107530),(1888,4888595568657767060404891605606545),(1889,981871590655615111),(1892,981886983952621703),(1895,4543804506497560939119134182113424),(1898,6936818046012461826194),(1901,856725236946700783730016108570),(1903,1026940026213728456),(1904,1032515439619671655611617468447),(1907,9298212975316300472413),(1908,9003105606937009897652),(1912,9187573050975391776947),(1913,1094498968694874259),(1914,136904567431383),(1916,1049464069583937707),(1919,10551803340134145040398),(1920,12483739706),(1923,12765561280206010277919),(1937,138555109589116),(1939,7600896314764337471503),(1944,12214992912),(1951,65893393987040002270527634),(1964,14362591262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049199 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc414786930d5d 0x2f0407b82010552 0x1afc4988315177e 0xc35a89490cb2) (w 0x4bc2fd86010c12 0xe302806510f6 0x1ad432c83150f1d 0xca40978003061a)) (q (w 0x1f5c302806510f6 0xcfc05140038c0a 0x7ac117406596aa 0xc47f4069995a) (w 0x11c4051c605158a 0x51617c8b3881ef 0x11e5aa804700d9 0x183462081ad04f6))) (q (q (w 0x11a036cd0d05f2 0x343417c860d1972 0x54e1928acc808f 0xb4c68683b10de9) (w 0xdaa0acc2951cd2 0x23420aec2f3085e 0xc3425b8091065e 0x374c34189c91402)) (q (w 0x2bcc453419f9ba2 0x22a464285f70d06 0x60c1f5832109a2 0xadc16288ab0f4e) (w 0x35241538a911a9a 0x4bc27e889705e6 0x1f2c42b84fb1132 0x3ada0d5c4ff0a02)))) (q (q (q (w 0x3214637835517be 0x5bc0c18529036a 0xbdc53082d103fe 0x16940d58dcb0496) (w 0x225c42b85010f96 0x6ae06a84ff09fa 0x35465e852316c1 0x229c0ad8af28373)) (q (w 0x22ac086832f09a2 0x228c4e48a010372 0x61c77f8e370d06 0x372c63782a70f4e) (w 0xa0413e816f0ec2 0x4bc0d5825504ee 0x13f43e588571132 0x35428084ff09f6))) (q (q (w 0x2ad414480be821b 0x1eb4515818502a6 0x2fe47080f51182 0xd1c61d81b10781) (w 0x12f44b7415b85e6 0x2fc1a48c590c86 0x14243e888af02b6 0x1e2c1cd850d0a0a)) (q (w 0x2ba4179885d1136 0x80c009811502de 0x36242a840bf821a 0x43617c8bad151e) (w 0xb7a05fc023017d 0x80c05f403f807e 0x62c6c589e8817f 0xaf4103829d152e))))) (q (q (q (q (w 0x366c60e81c8830f 0xb840c3881a8317 0x37020c3c29d05ba 0x109c48241ab84e2) (w 0xfe01f82da8373 0x9120dfc1ef05f6 0x177c2e641d58d3a 0x8060d982b083ff)) (q (w 0x13720c5c3670315 0x63c20c42038a82 0x11e0328046845f 0x299211dc2ff174d) (w 0x654159423f82da 0x91e0e08ba8832b 0x3b0206ec0dd02c1 0x77c1ec416186fa))) (q (q (w 0x20e04184e08497 0x93a095c5110255 0xbd45a2424f844a 0x586219816084b7) (w 0x190a093c12702f1 0x4c1a4816f0226 0x140c0744113822a 0x2bcc3418dd284cf)) (q (w 0x37d40468185052a 0x494197850b0212 0x1e2c470885d1182 0x2ba451587ad01d2) (w 0x454009816f02b6 0x44c05f80d50046 0x24a42d440e984ce 0x23477f8687144e)))) (q (q (q (w 0x60c12a85831abe 0x352432080a7035a 0x2fc1a48ca3197a 0xe6c46d815b0f5a) (w 0x5bc574885d022a 0x13da084c0230026 0x56c5748109033a 0x3a408a801302de)) (q (w 0x13f448f40e981aa 0x18fa074c0e90213 0x151c2a288ef005a 0xb6c07684b2805b) (w 0x3554007411385ba 0x36fc45a41259aa6 0x22e442c82af04be 0x2c220adc8ad0ec6))) (q (q (w 0xbe4064419d9ba2 0x3a2064c1dd01d2 0x177c1f540fd81fa 0x3a46a482f91a4a) (w 0x3f409f815c835b 0x4fe0748b5505f2 0x14043eb818d0005 0x1dac3c784fb118e)) (q (w 0x1f32001c60511fe 0xc28084fb02b6 0x128c68b816f1972 0x3a4032813f1016) (w 0x202c2518ceb017e 0xe0748065027e 0x1ec447f81530fad 0x4fe302878e80cb)))))) (q (q (q (q (q (w 0x2eb20adc5270005 0x13ec07b426786aa 0x3de00181af0306 0x1932137c4fd1169) (w 0x87c123869b0516 0xc3c18681c1009e 0x14f42c28bad0642 0x169c12a826b04ca)) (q (w 0xe444e48a2718f2 0xdc459386830d0e 0x105c0748b1b165e 0x13e05f80830102) (w 0x6d472885031ba1 0x13c27e88be8107 0x18a42a981830106 0x1d8a027c0e905f2))) (q (q (w 0x3dc137804f09fa 0x13e00181b702b6 0x3dc02784fd0f99 0x1182027c003035e) (w 0x13f46fd885900a2 0x1d7443087c50102 0x6bc0c180bf009e 0x3242027c003036e)) (q (w 0x3f2027c04f09fa 0x1460748bad0676 0x183462e82610219 0x20e02780e905f2) (w 0x14410585271619 0x13c01f808306ca 0xe07482f90006 0x82c58684a31ae9)))) (q (q (q (w 0x33ec0d680fd14fa 0xc17c836f1a92 0x96c07e404f81d2 0x3f2028c0e90192) (w 0xfc63e82050bd6 0xc17c804f00a2 0x3524047400381d2 0x8c028800301d2)) (q (w 0x50c63e404f8006 0x14600180e905f2 0x343416f8e1f1895 0x3a417c88d700a2) (w 0x146001816f15d2 0x144041c0030025 0x3a40ac808e80a3 0x1002055c0ab0006))) (q (q (w 0x2cd45d98b2d0906 0x2ac08a801302b2 0x34003800301d2 0x4e001802300a2) (w 0x3a011c0030045 0x54c3d640ab858a 0xa2407681b11abe 0x343416f804700da)) (q (w 0x217405380e905f2 0x77423a8266808f 0x238402381f515ca 0x8c041816f15d2) (w 0x13c00180e90026 0x2aa009c051000e 0x183462e8c7d040a 0x8c0ae808e8047))))) (q (q (q (q (w 0x4c0c18b5506de 0x14400180e905f2 0x4e0a280e88007 0x652011c5ff11ad) (w 0x1f5c3b587b109b6 0xa023c8ff143e 0x207c07e404f81aa 0xbe45aa8abb06de)) (q (w 0x4a028c00301d2 0xfaa009c00304ee 0x9f407e80130576 0x13c02880e905f2) (w 0x14b42dc40138006 0x13c02880031a1e 0xfaa036c0e90026 0x1b42af80fd058a))) (q (q (w 0x2eb402780510006 0xe07482f90026 0x2362009c0a312e5 0x251410e87311dce) (w 0x1a0c4e489dd061e 0x3a5c439404f82ee 0x31a2028c8c91132 0x6843e2406d8006)) (q (w 0x374429a804e8107 0x28ac0418a0f02be 0x88c28184fd0426 0x142c001816f08e2) (w 0x1a5c0dc404f8a12 0xd74241821d05c6 0x11c41118955061e 0x160c2c740838006)))) (q (q (q (w 0x20c19083270c8a 0x19644e487170d7e 0x37446e986831246 0x72c28185090616) (w 0x88c27e850b0426 0x312041c00308e2 0x37dc10e83bf0996 0x1f443ec879b0f8a)) (q (w 0x13a047c7cb0f9e 0x11c4111808f0106 0x142c27e800302de 0x1e2a027c5090a06) (w 0x1f7a041cd011ac6 0x18ec047c7d115c2 0xd6419189c30e02 0x1f2c3ec83bf060e))) (q (q (w 0x1f3c3e8879b0996 0x23c31d87da814f 0x34ea047c7d119e2 0x299c2a987c712e2) (w 0xa8c3ed87c515b6 0x39cc2c183210c76 0x1e6c26585df163a 0x1c14513870b0d8e)) (q (w 0x279c10d8a968157 0x1f5a05fc571022e 0x1f7c3e580bd0aaa 0xc3e140bd8fb6) (w 0xc8471c85fd0f8e 0x2fc3e240c58c8a 0x1f640538edb077e 0x3142c180bd0b2a))))))) (q (q (q (q (q (q (w 0x28bc05587df0936 0x1c2c38086c71386 0x1e6c26587cb011e 0x184a047c7cf0fa2) (w 0x279c00187c7066e 0x1f12053c4cb0fbe 0x1894151847d1c5e 0x2c045c382e30bae)) (q (w 0x13f43e884cb1a82 0x1f1c19b85030f9e 0x2ae285879b0006 0x277455e8b5b09d1) (w 0x2f638587030d8e 0x33c43ed88771961 0x2ac2468b37017a 0x132c3e580030f8e))) (q (q (w 0x72c04787e1014e 0x1f443cd85091a02 0x1de428187cf09fa 0x23e2858c930a16) (w 0x1c2201ec05d0079 0xf466e40a7985e 0x2ae28a85b4807b 0x25ea05ec7490969)) (q (w 0x337205fc32908b6 0x168c3f140c58202 0x16dc77c85b28193 0x3566328597038e) (w 0x140c3f18b7f0b45 0x25aa074c3810a12 0x122c07685f900ca 0x5e0b48399002e)))) (q (q (q (w 0xf4c02b8d0b000e 0x13f428585090b02 0x15400b40658a06 0x194115800714a6) (w 0x8f427e850b0a12 0x1f141778af6802f 0x1f443f0805b0fbe 0x65c71240658ef2)) (q (w 0x140c0148065002e 0x5e00184fd0a16 0xb5c07bc0270915 0x381c1288a490392) (w 0x5bc1398ebd03d6 0xc14e8351002e 0xa245ac8b7f0396 0x160c22585cd08de))) (q (q (w 0x30941be846301ba 0xe043f180e9024a 0x12200bc5030a12 0x20fa074c18302ca) (w 0x248207ec78901e6 0x10ea00bcb59002e 0x43628c85db0816 0x147208acb591241)) (q (w 0x24ac47f84c9077e 0x1c0a0a1c5f90086 0x4bc194810d0c6a 0x50c46789130992) (w 0x27cc505895b12d6 0xa7449b8e451b5e 0x142c28481150006 0x2d641c0837d09fa))))) (q (q (q (q (w 0x112c2e685d708c6 0x5e5bf8503002e 0x52c0a3805302d5 0x4361a8816480a7) (w 0x4563c082ef10d1 0x3914680833d0605 0x26e43b241438306 0x5163ae875f0eea)) (q (w 0x1f143f089b90f8d 0x4bc42b41478f9e 0x34020acc7cb1132 0x67a0adc18302c6) (w 0x39120aec0e718de 0x2ae46e9415f86de 0x2f443d341639ba2 0x4e407e8a17023a))) (q (q (w 0x1ecc63783d71322 0xfec2bc41978106 0x7451b855700ee 0x86c2a981bb032e) (w 0x1eea03bc211042e 0x384a08fc7ab023e 0x285c08e889901fa 0x2bcc67888e0832f)) (q (w 0x1c041228a3b1b9a 0x1a0c34389230d42 0x4e408f819702ee 0x1214091802f00f2) (w 0xc4c2ea848708a2 0xda419083550202 0x28ac047808300ee 0x186c34484d502de)))) (q (q (q (w 0x84410b8c9b0436 0x13f42bf861d024a 0x1de28185090a16 0x20e0c18cd31c89) (w 0x60c0418cd30a7d 0x1b845138b468107 0x47e67887010e0a 0x31d4041813918e6)) (q (w 0x65e284850b09fa 0x67e0398e230fc5 0x68603c8c6f0162 0x3a9412f89bd18e5) (w 0x142463941ad8ede 0x3f4264804c835f 0x6b423a8127137a 0x12c451d404d8826))) (q (q (w 0x1a944af824502ee 0x15e42c18adb0e66 0x16c0d7804d0772 0x31d40d08139032e) (w 0x85c10880770106 0x326c26a81250436 0x13f4281850902de 0x15fc30e85530a16)) (q (w 0x5e425880fc809b 0x2b6c399895f02ee 0x1de1dc85790b06 0x1efc07e84c909f1) (w 0x31d42098077024e 0x31ea03bc05b18f6 0x6bc03b8c75023e 0x1de27e850b0a06)))))) (q (q (q (q (q (w 0x326a08fc0830249 0x1dc0aa811f0356 0x3146aa84fd0a16 0x21fa09cc5090a06) (w 0x24344658865017e 0x34bc03c8138832f 0x140c2a9804d024a 0x204798404d8a12)) (q (w 0x15e20d0cc9318e6 0x6820d5c3fb07de 0x6820d6c0790162 0x13540d581ad04e2) (w 0x18a45dc8c651b82 0x140c284850b1aaa 0x6b61d08c9a8343 0x35540d68cdb0249))) (q (q (w 0x9441078dc0836f 0x2ee4252898b18ca 0x1e40db86290342 0x68628485031aaa) (w 0x33c023809918f5 0x1dc0de81ab189a 0x31d42468bb908fa 0xd444c18629035e)) (q (w 0x9246bb8271035a 0x35540e58c9b1b82 0x3140d0850b09fa 0x211a03bc5090a06) (w 0x257c02089930a96 0x1c2c6498deb18f6 0x104c63d40418a36 0x6bc63a80410133)))) (q (q (q (w 0x18a42468139023e 0x140c284850b09fa 0x114406e85d48083 0x14642a589fe819f) (w 0x24c0b48a2b008e 0x33c09180eb0296 0x264064837b0356 0x47c1a881af18ea)) (q (w 0x187c0db82ff0272 0x49464d82270082 0x142406281a100ee 0x13f400b81cb0a06) (w 0x16a020c57f0a16 0x31c463d8ea90666 0x142c27e81af18ea 0x6b417f80830a06))) (q (q (w 0x355427e850b05c6 0x14242818c9b0436 0x16e535822a808f 0x1c2c3528407018d) (w 0x20c1b481bb0a2e 0xbc3528a5680ef 0x954102820f0e16 0x28ac03b815b0a2e)) (q (w 0x2bf418b80eb02d2 0x175402d82a10626 0x123423e84830902 0x6ac63a80470c52) (w 0x326c26a80c90436 0x5c0e585030a12 0x142c020816f09fa 0x32544fe8cf08083))))) (q (q (q (q (w 0x1040924047835e 0x24842848503009a 0x2e4c0df8dc08083 0xa7454e83d30392) (w 0x13e2026cd550202 0x1a7c4c889dd0c5a 0xa1463780c70f66 0x5a4515808f0376)) (q (w 0x160c529805d01d2 0x18c11583510356 0x5bc0e584d50192 0x13f4075850b0006) (w 0x5c0208ef3009a 0x326c10d85030a12 0x18b409d88e0809b 0x1a0c49189dd0e02))) (q (q (w 0x374c598817680b7 0x12dc17d87d280ef 0x7ac081819d05be 0xee409281c90122) (w 0x160c2bd8579044e 0x13f4341805b1402 0x140c28480c50a16 0x1e4707812480b7)) (q (w 0x16c0e2807701da 0x3140208ef3011e 0x16e2848503009a 0x16a048ca530295) (w 0x16e27e85031456 0x4340de819f02d1 0x33c074805a819f 0x5c0e584fd01d6)))) (q (q (q (w 0xd442858ef30122 0x1342848503018a 0x3582020c0410006 0x24c49b80771286) (w 0x7247078aa500f2 0x23c64d8227024a 0xd4406780e91456 0x31477480910006)) (q (w 0x3ac23e850b0396 0x142428184fd090e 0x175c2e68451002e 0xa74490404d8082) (w 0x1a94063405b8456 0x6ec2ed82850e16 0x24dc06780e91456 0x174774800306a2))) (q (q (w 0x6ac02d810114a6 0x494064821b154a 0x11f42e78c9b09aa 0x142428184fd01d6) (w 0x5bc2e68451002e 0x72c02085d7009a 0x6fc2fa40418a16 0x1367798a9d0392)) (q (w 0x28ac0478e110a31 0x121c2ea8b111be6 0x102c01781af01da 0x7cc72280a1037a) (w 0x18a463a8161076e 0xe1c5dc8037072e 0x72c00480eb0476 0x134285816f09fa)))))))) (q (q (q (q (q (q (q (w 0x157c00b83d30456 0x1046aa80d5024a 0xeaa02dc5030a12 0x1dec0f3808d0322) (w 0x1ffc35687f30d52 0xa842ea405d8fce 0x1a9426c409188a2 0x284637870b005e)) (q (w 0x31d40b08143072a 0xdc1cb847d090e 0x17402d83871296 0x8ac10d804d0122) (w 0x354092801707a6 0x13f428185091aaa 0xbe285804102de 0x23c01bca0f02c5))) (q (q (w 0x3b3c6388c6f01ce 0x8ec0b0835101d2 0x17d421e847d090a 0x4940e58ee9189a) (w 0xe1c529850b02de 0x14246aa804101aa 0x13f400b800d01d6 0x140c01782290436)) (q (w 0x31bc01b80e6809b 0x10f423e848502c2 0xde281850b0a12 0x252c02dcbb91619) (w 0x3a40b4808f006e 0x134001802906a2 0x72c10d822900aa 0x3ac529850b02de)))) (q (q (q (w 0xe1c2b084fd001a 0x3540928017005e 0x10428185091aaa 0x12140b0815c806f) (w 0x252c144843d08fa 0x28ac047805b19be 0x2b741a880e902d2 0x142c0b781cb0006)) (q (w 0x13f400680eb14a6 0x49400b83870ac2 0x140c2848d5501aa 0x160402b83b90082) (w 0x1efa026c02f006e 0x434073808f1ba2 0x2ed40de831f035e 0xec20589210476))) (q (q (w 0x12140b08c6f02aa 0x5bc0e5843d08fa 0x340758a530a16 0x5c1c3856109fa) (w 0x14246aa80d5024a 0x16041dc80410a06 0xbc003804d006e 0x122c106898c806f)) (q (w 0xdc4a58bb90c52 0xe1c2b0804d020a 0x142c0178007001a 0x355406a8125002e) (w 0xbe28185090082 0x146401bc94300ed 0x3b2404b8a2b011e 0x1d40de80790012))))) (q (q (q (q (w 0x31d41138251013e 0x32dc103840b0e56 0x18a45c6811f06a2 0x17d42b08a250476) (w 0x5c27e8ee9070e 0xbc01e82730a16 0x1046aa80d5024a 0x23a01dc5090a06)) (q (w 0x24dc7678395006e 0x72404980eb02aa 0x142c00b81cb0496 0x381c75e8ef309fa) (w 0x1e401e800306a2 0x9cc01d81eb04a2 0x355406a8125005e 0xbe02085030a12))) (q (q (w 0xbec43b82051a0d 0x2c5a01dcd31006f 0x332c51f403d840a 0xec4a58487007a) (w 0x1060ac80668077 0x2340cb825d1065 0x1a1c51384670082 0x20c2a98199047e)) (q (w 0x5bc4a580290c52 0x1a40768483090e 0x140c2848ba105be 0x77c285800309fa) (w 0x10600b802f0076 0x256c4b5893d12fd 0x65c12e89650d7e 0x1560468a0a809b)))) (q (q (q (w 0xa47228199009a 0x32cc034816f126e 0x77c00182e305f6 0x3a3c1e188a4809b) (w 0x227444d88a31156 0x15e0468f27110e 0x5a43f5806f0379 0x11b408b8bc102ca)) (q (w 0x24f432c86bf02ee 0x236a02ec2430d46 0x14c0744067832e 0x97402e409f8306) (w 0x66402b804f00ce 0x140c2848351013e 0x142c0b780290396 0x29c202bc00309fa))) (q (q (w 0x3ac02b8ab1090e 0x3bcc0f281ef03d6 0x15e00b802f0076 0xb5c31482110081) (w 0x120c24385d51296 0xb7a020c057002e 0x15c020803d009a 0x142c28185090076)) (q (w 0xee017801709fa 0xec020ca190e11 0x38a4384404d85c2 0xb84026847d0076) (w 0xb7c01d8003060a 0x286438485d4809b 0x13601d804d090e 0x13401d89eb149d)))))) (q (q (q (q (q (w 0x346431283e680af 0x15c02082d508fa 0x4f2020c04d0076 0x151c5274057877e) (w 0xec0268041153a 0x1062648dec8077 0x34472f404d98ce 0x181c3f3405d81d6)) (q (w 0x94469180930d5a 0x9fc698409384e2 0x2d9c13f8a3e8143 0xefc264804718f6) (w 0x20fc428808d0322 0x248428585030f86 0x37fc2848c731bd6 0x49c0508c7a808f))) (q (q (w 0x13bc04680f3077e 0x11c30387d7118e 0x24846f58c731bfe 0x24427e809302de) (w 0x142c017803b059a 0x23fa023c5090a06 0x2142048c8c70236 0x244303883f0236)) (q (w 0x2466398f311926 0xbc28480471bfe 0x31d4285803b0a06 0x31d2023c03b09fa) (w 0x1045b9409389fa 0x146c38189dd18ce 0x1a2420985d7091a 0x31cc6ff8c7b18fa)))) (q (q (q (w 0x8141038a3f1242 0x57a050c2cd0416 0x60c2858205040e 0x11c04980a1059a) (w 0xec01785030a12 0x13f42858082808f 0x39143d78d008107 0x142c041820d02aa)) (q (w 0x14c4678408389fa 0x31cc6ff8ded0992 0xb340418c7b18ce 0x13f463a85030a12) (w 0x34c413f80908107 0x13f463a8dff059a 0x20c28485030a16 0x11c77485d70bea))) (q (q (w 0xbe00b802f0076 0xee77485df1241 0x4bc3e94047805e 0x8740468e650107) (w 0x25ac505895b1b5e 0x82c10a82df01da 0x19142da8a1b0642 0x15c028409182de)) (q (w 0x25ac505895b1b5e 0x12140b0815518de 0xe1c384843d08fa 0xc8431c85cf0b9a) (w 0x2442cd800302de 0x5c2de802d00d2 0x140c28584fd0396 0x3a62028c02f0a12))))) (q (q (q (q (w 0x3a7a02bc3870e56 0x13a049c003060a 0x142c2848c6f1d9e 0x15c27e80030396) (w 0x2442cd80510126 0x72c034816f00ba 0x16f4017802d002e 0x11c28585030a12)) (q (w 0xc844d28dae80a3 0x174014804f1a5a 0x5bc0aa81bd18de 0xf4139827f01da) (w 0xbc00b81cb0a12 0x95427e80030a16 0xbc01680510126 0x11c28485030b7a))) (q (q (w 0x1145518708808f 0x72c02389f90bbe 0x16f4017802d002e 0x2302022c5090a06) (w 0x292c21a8e45025e 0x36bc12e821d011a 0x24fc4b58a0b12b6 0x1f4a023c0030052)) (q (w 0x27cc4b58daf0c16 0x33d4138825502aa 0xc023816f00d2 0x2341d38168808f) (w 0x36bc12e80c1043a 0x24fc4b58a0b12b6 0x13e00180290642 0x34b44f980c112d5)))) (q (q (q (w 0x5bc0348271037a 0x27c2cf83fb009e 0x72c02383210c8a 0x14242de802f005a) (w 0x3bcc27e80450a06 0x5c02e850b0006 0x11e23e837e808b 0x116017804503fe)) (q (w 0xb402281fd0125 0x142428185bd005e 0x2d3201dc02f0076 0x3b4707404581aa) (w 0x257c6b8404f80f2 0x5bc38580ed1c1e 0x24ac00c851b15b2 0x10c2fc8413025e))) (q (q (w 0x27cc4b58a0b1b5e 0xc49b8e45127e 0x3b4707816e8087 0x3ec56c8079011a) (w 0x1a0458740518826 0x18846d0405d95ae 0x1afc38085ab183e 0x104c3438923144e)) (q (w 0x24cc02789788123 0x125c02e816f0122 0xe1c097839f00a2 0x233c441890b0f2e) (w 0x21a447e889511e2 0x10c40987df1152 0x160c09289371c8a 0x142428180450fc6))))))) (q (q (q (q (q (q (w 0x10e285800309fa 0x12b42e480f71c1d 0x4940ec89530206 0x18fc2bc80630796) (w 0x3bcc021837b0b32 0x5c0e584fd1242 0xbc2de802d0076 0x7f200bc5090a06)) (q (w 0x5c0ff84bf008e 0x16f4017802d0076 0x2a9200bc5090a06 0x177c0ff81fd08fa) (w 0x140c2de802f005a 0x73400b403b8a12 0xec49040438076 0x1144a78a94808b))) (q (q (w 0x5c24380430b92 0x5c55880448087 0x17f461140178086 0xec00b86cd0126) (w 0x14242de802f005a 0x6f40b540178a06 0x14d400b402f81d6 0x10e03387da8077)) (q (w 0x1163b3876f0289 0x319c79884c90329 0x1ac6498ded025e 0x1e2a023c15518ea) (w 0xca40eb404f845e 0x56442b886f0f0a 0x362c00b40519076 0xb842b9824c80cf)))) (q (q (q (w 0x5c0f58d870cd6 0x7b2035c06704e2 0x2c74490409184e2 0x1ac0e5824d0aee) (w 0x19c1388e33002e 0x81c69d89208127 0x38cc03580930416 0x31ca049c06704e2)) (q (w 0x1dc491870106da 0x28ac1ab8213195e 0x8940cd8b68813f 0x30607988368143) (w 0x37b46f580bf0176 0x6bc04c8f0118ce 0x140c28584fd0cae 0x142404f80a118ea))) (q (q (w 0x1ac27e850b0a06 0x38cc00b809103b2 0x266049806704e2 0x2e1c05d83290181) (w 0x319c6f68f011bd6 0x175c03980b10816 0x12344908c7d1772 0x1a24490409f8a82)) (q (w 0x142c32b8c75013e 0x81c281801709fa 0x2b204fc0670412 0x944104809f0376) (w 0x142c04c8079049e 0x9c4719806b09fa 0x1ac63d809300ce 0x24e03382711c66))))) (q (q (q (q (w 0x16dc2dc857703ed 0x27e24f81568133 0x24c41080571242 0x38cc00b806b0a82) (w 0x1ac649806704e2 0x142c03382711c66 0x27c5518bbc80af 0x324a035c5df163a)) (q (w 0x72c03540938a16 0x1ae03380170a82 0x311461540a19242 0x1c2c78081170d8e) (w 0x132472380bf032a 0x3cc463a826d0102 0x319c6398ded18f6 0x2ee1178798815b))) (q (q (w 0x142405080ad18e1 0x13f428589830a06 0x2e82056c0570126 0x3060f589ef041a) (w 0x1d9c46d880710b9 0x230444d887511ae 0x24aa062c9830fa2 0x36fc29c88ff00d6)) (q (w 0x282a063c12f09fa 0x26e406388ab00d6 0x3bc2063c26d0a12 0x36dc0fd82db0422) (w 0x31c6d740cf83d6 0x260c28187d31982 0x50449f84fd0a16 0x27cc4b5850909fa)))) (q (q (q (w 0x2b406080c5019e 0x5c03385030a12 0x15e27e850b00ae 0x3af452485771331) (w 0x15c490827303d6 0x114a056c01700ce 0x5c2af806b0156 0x15c056806704e6)) (q (w 0xd442e3872c80af 0x82c10a8ba105b6 0x66c0f783cc8157 0xd5c1a88577152e) (w 0x72c0558cc50b6a 0x2b8a055c067002e 0x2b22056ce81017e 0x25ac04680ad0106))) (q (q (w 0x366c49b80651416 0x33142da85830aee 0x146a041c0290cae 0x248c0468701015a) (w 0x31611f8a0b12d6 0x53407689371b5e 0x8542b082df1742 0xa405580830416)) (q (w 0x19c28185091242 0x15c32b816f002e 0x51a041c50b09fa 0x24dc2e3872d018a) (w 0xf46c48b3901da 0x95432b816f0052 0x14240418921041a 0x5c03381cb0a06)))))) (q (q (q (q (q (w 0x20e285805709fa 0x256408b80c30af9 0x165c02385b30d66 0x31bc2e38bb9035e) (w 0x83413f86230c52 0x142c281850904aa 0x157c00b854109fa 0x11e0358067013e)) (q (w 0x171424580ed0611 0x2ee41c38aa50752 0x16d4171872b0b2e 0x31c402384530b72) (w 0x5bc00b85411926 0x142c27e80570cae 0x1ac033809f0abe 0xdc12540478106))) (q (q (w 0xde0338083008e 0x157c1da859700b5 0x352c1948114808f 0x24dc0328939134a) (w 0xf46c48c6f01da 0x16e12a820d04fe 0x17e44c380bf11fd 0x23405685171486)) (q (w 0x248c3808a0b12d6 0x24dc03280ed047e 0x82c10a8d9b05be 0x15dc02d85b90156) (w 0x195c28185090b06 0x5bc27e802907fe 0x102c023850b00ae 0x5c2a08067006e)))) (q (q (q (w 0x16dc10885b2808f 0x11c2af892080b7 0x19c01b840b00b6 0x83400a892080cb) (w 0x165c02380650b72 0x150401b840b00b6 0x31ea00ac01700ce 0x1c1a01bcc7104ba)) (q (w 0x2142020cc7b0082 0x13c42040478176 0x84385807c809f 0x20fc41c87e50992) (w 0x13c020853d059e 0x324c6388037008e 0x140c28481af0cae 0x6ba010c50b09fa))) (q (q (w 0x142c0108c93011a 0x5402b816f0142 0x642a688fc8043 0x9740468b5d101a) (w 0x160c02e40378826 0x171c14e863f022a 0x1f4c01b82e30226 0x282c046893f04ba)) (q (w 0x195c0e585030a12 0x24dc27e80290a16 0x13f40108015002e 0x36bc035805702de) (w 0x2ba01bc50b00d6 0x51c586829d0906 0x154c2aa825d0fbe 0x1f5c09b87770fb6))))) (q (q (q (q (w 0x142c28185090fa2 0x341a020c4fd0052 0x1a22023caa518fa 0x171c05782db0906) (w 0x19c00b8db7008e 0x282c209893e808f 0xa432b8937018a 0x8a4030857c809f)) (q (w 0xe042d1804f15ba 0x121c33585d10bea 0x104281850901da 0x5bc27e8657006e) (w 0x11c033850b00ae 0x254400b80150042 0x146202ec02100ce 0x9438580191486))) (q (q (w 0x234021825d0826 0x24dc0278a0b01da 0x104023805d053a 0x540108029006e) (w 0x142402b816f0cae 0x142c03384fd0a06 0x248200ac0170a6a 0x5400180670476)) (q (w 0x5400180a08033 0x324a00bc0170a6a 0x8628580150006 0x5400181911bd5) (w 0xee449740258042 0x38ec189816f0afa 0x31f4246847d0ba2 0x18cc2eb8583154a)))) (q (q (q (w 0xda419083551cfe 0xbfc010827b08ea 0x31ec678870313ba 0x6400b892118e6) (w 0x142400a800300ce 0xde26480250076 0x125c5bb812b02dd 0x7a42a587a1106a)) (q (w 0x25e40948391071a 0x1f94421884718da 0x20458d81511656 0x1b8401b8f3116d6) (w 0x33c4385870112be 0x31cc63d8deb0826 0x6428484c9004a 0xec28580150006))) (q (q (w 0xc6f640198042 0x8400c8c668043 0x5c00a80030a06 0x13f400a800318ea) (w 0x30bc1fc810e802b 0x31d200bc0150396 0x178c2e8847d166e 0x6627e873b002a)) (q (w 0x13f400c829518e9 0x6c43dd4019802a 0x3cc29c8aaf0eea 0x20943cc836b09f2) (w 0x22ac246847d0482 0xbf43f088d110a2 0x140c28480171cd2 0x8600c80150a16))))))))) (q (q (q (q (q (q (q (q (w 0x72c0108a5d1e45 0x179c7914021802a 0x8600a80210bc6 0x5ba012c5e31241) (w 0x9dc7988f011c6a 0x1c2c4af85650502 0x129424681dd1a82 0xdac0c1882505a6)) (q (w 0x39a423e824106d2 0x64010892105fa 0x140c6f68093002a 0x542288b788043) (w 0x1dc0b880fc806f 0x1afc49189c3038a 0xb8c15e835d1e7e 0x174421e847d0c4a))) (q (q (w 0x23c010850b0426 0x28ac00a85e3006e 0x13f42818921002e 0x37b41958f008077) (w 0x123428b870318ce 0xec14b82b50c4a 0x8428582130032 0x28ac00a85e3011e)) (q (w 0x13f42818921002e 0x1e8c19b886a8077 0xa5c79f4041941e 0x140c01d83210082) (w 0x178c01b80170a16 0xe2201bc0151242 0x394557843d091a 0x1e0c3d2888501e6)))) (q (q (q (w 0xdc2f1883710e6 0x140c0478921002e 0x5e0108019002a 0x1c0a01bc5e712b9) (w 0x31c46a08f011dc2 0x2484312848d18ce 0x5c01b80210032 0xad414b82bb0396)) (q (w 0xee2818ded002a 0x592021c0511155 0x60c01d404780a6 0xae415b8299008e) (w 0x72c00b8015052e 0x142c64985030a16 0x2345ff816e8077 0xfa43c2404f817a))) (q (q (w 0x12d402786fd1076 0x209421e8c3f1bda 0xc6c08b8319009a 0xec64983411242) (w 0x6400b81cb006e 0x1424281850b002a 0x13e13c8098809b 0x31ea028cf071e01)) (q (w 0x5bc29a8f31009e 0x102c20a8f0115ae 0x257c380851919e2 0x10c02886fd1386) (w 0x324c2e785d1087a 0x5c0e580370076 0x142c00a80190042 0x9402685090a06))))) (q (q (q (q (w 0x962818ded002a 0x319a01dc5031bd9 0x64012803b0992 0x72c00a8017006e) (w 0x13f428580210cae 0x36bc02a81d4802f 0x86c0f8816f0052 0x77428480310822)) (q (w 0x13f4001865703c2 0xb8c23e8b370a16 0xb7415e82e103ca 0x5400b8295090e) (w 0x257c5df846c8043 0x2b428b870b0d8e 0xd844db85da804b 0x76c719825504f2))) (q (q (w 0x94046816f12a6 0xb8c228865712d6 0x190c50585cf0a6a 0x121c16e82c1057a) (w 0x11f459b81cb052a 0x13f400b8003002a 0x1424281850b0032 0x17e45788986804b)) (q (w 0x190c01280319486 0x121c16e82c1057a 0x11f459b81cb052a 0x140c00c8017002a) (w 0x11f459b800313e6 0x84012c015002e 0x840238daf037a 0xc27e850b0a06)))) (q (q (q (w 0xafc23e8b3708a2 0xa5424382dd057a 0x860e58015002e 0x27cc5078dd10135) (w 0x3cfc012896b072a 0xaf43218021011e 0x114459b82dd0582 0x140c284847d090e)) (q (w 0x195c14a80190396 0x13f400b8003002a 0x257c0e240218a16 0x6f41ca80470e16) (w 0x47406f40258cae 0x32ec7408b4f15c6 0x1a0c49187010a2e 0x1c4a01dca2b038a))) (q (q (w 0x18b41ba8457065a 0x12d473f86211bb6 0x2d3c4d98ae30b4a 0x145c2ed83a31d02) (w 0x1a0c4ee8a01172a 0xc40ba89230e02 0xec0378169022e 0x3b43358daf004a)) (q (w 0x179c71382dd1daa 0x17542eb82c1058e 0x8412085d10dee 0x5c00182950cae) (w 0x13f40e580150032 0x5628485030a16 0x20f200bc32915e9 0x174200cc2210006)))))) (q (q (q (q (q (w 0x862f38c2f1dbe 0x362c00884631001 0x8400787090016 0x146c2078e3e801f) (w 0x9cc52840118a2e 0x9627e8f588043 0x388434b8db71905 0x378c41e403189ca)) (q (w 0x4746fb87a28077 0x62021cdd110b6 0x92026c4fd1bc6 0x13ec3cf40258a02) (w 0x13e27e85690406 0x424028c5df1549 0x13e027851f0ad2 0x13f401d89a70261))) (q (q (w 0x247a01dc04f0a3e 0x147c27d84fd0062 0x2e474e40318076 0x100414481c31646) (w 0x25541af8aeb0462 0x233c3dc832706ee 0x196408c811511e2 0x248c35f86831392)) (q (w 0x1240218019062a 0xbb417582e505c6 0x23b40e1403b85de 0x41c5fe80b91342) (w 0x10041448b2305b6 0x25541af8aeb0462 0x272432c832706ee 0xc5449186bf0d06)))) (q (q (q (w 0x2fa42b2404f8032 0x149453b84a90416 0x1a5c69d834f085e 0x275c43380539ce6) (w 0x14c3db40558062 0xc44eb8055009e 0xbac17280490086 0x13f427d803b05da)) (q (w 0xde2027c2e30a02 0x2fa41fd8255003a 0x149c53b855306be 0x1a5c69d83270a4a) (w 0x21343d08835163a 0x12401889d709fe 0x1afc3438a270a02 0x11fc37b401d9246))) (q (q (w 0x39cc34b8955069e 0x13c3d588cd064e 0xb9401d801d00aa 0xc5432c803105c6) (w 0x13ec02184fd0032 0x21a200ec5010092 0x39cc2fd87b90312 0x741ae83211426)) (q (w 0xc5449186bf0062 0x13ec02184fd0032 0x6430085010092 0x13f400c8c6909fa) (w 0x7409f8018803b 0x140427e8f5909fa 0x275c53b8050803b 0xc605403b8062))))) (q (q (q (q (w 0x7600e84fd0032 0x592021c4fd12f9 0x1fec1a68643058e 0x1d9403c81b31b0e) (w 0x4cc230817902de 0x20fc0018873031e 0x13fc08b8159025e 0x13f400c803109f6)) (q (w 0x20da027c01d0a02 0xdac02381651ab6 0xd3432182c1058e 0x1fbc0018c2280a7) (w 0x14e4eb80a700a6 0x32743af8d8702dd 0xd2c02ac079106e 0xdc4eb86430f3e))) (q (q (w 0xc1a5830280af 0x17402a805280bb 0x2d440c180570bbe 0x13c116831502f6) (w 0x6427d84ff01ea 0x13401b850109fa 0x13e0128031003a 0xd2c0da8e7300b9)) (q (w 0x247a01bc031006e 0x8cc29a40539ce6 0x177c0258055905a 0xc841ae82e3123e) (w 0x63c49186bf00a6 0xdc6348025009e 0x275c00c804d003a 0x1e3c27e84fb0062)))) (q (q (q (w 0x7627e80190c0a 0xc458e85990075 0x64304801c804b 0x13f4675401d89fa) (w 0xe04745401d803a 0x12e0288372806f 0x29c6e089190631 0x13618389d71ca6)) (q (w 0x2f144eb804b0ad1 0xda025c031003a 0x20f46f1803b004a 0x13ec27e861f05f6) (w 0x13f42ef8054804b 0x15a401889d709f6 0x13402584a7004a 0xc427d8501178a))) (q (q (w 0x7627e891f003a 0x59a012c2c101f1 0x3403780eb0586 0xc60018c6a801b) (w 0xfc16d8cd11cf1 0xc2868656806f 0xfc17a800a8077 0xbd4527404b837e)) (q (w 0x12c6ba81bf1b3a 0x12e27f891f1a6e 0x332026cd370015 0x13e515804113a2) (w 0x64020860503c5 0x2fdc11b807480a7 0xd447648053012e 0xac69d81bd0a0a))))))) (q (q (q (q (q (q (w 0x8341de8d871ace 0xc4001804d0422 0x86c003804b0012 0x2740f8825117a6) (w 0xbd462d82da809b 0x15b2029c1f1009a 0x1560f881dd07be 0x1546188cd11d55)) (q (w 0xae415d842f0006 0x7c42828ec905b6 0x13417a8d67013a 0x15602580070012) (w 0x12445e481530ef1 0x13c0668975179e 0xc402980550082 0xec12882550032))) (q (q (w 0xb7c07680091ace 0xbd428282db0512 0x1c0f8804b009a 0xa5415d8037013a) (w 0x2402682f505b6 0xf0c47f400783e2 0x223c47188d710c2 0x6464888b70c0a)) (q (w 0x18fc5138da4806f 0x34ec26186870aa6 0x28c75889310bbe 0x14140b68de3158a) (w 0x1c0b7803104ba 0x12c00c80f50a22 0x4e0098018809b 0x2c8c36d82950015)))) (q (q (q (w 0x1560f78d7500a7 0xd44279802f009d 0x34ec2f083ed04aa 0x16c5fb848d0432) (w 0x34ac43b855f01b2 0x7c6ba8d7300a6 0xa24204805505be 0xc591802b1746)) (q (w 0xec00480310096 0x26286850509fe 0x1b6c17a82fb0015 0x2fea004c5090012) (w 0x10ac38586c71466 0x12c00c80310012 0x142401d800702de 0xf2428d401f89fe))) (q (q (w 0x242058d11003e 0x142401d804b0032 0x17846ba401f89fe 0xbe24686250057) (w 0x31842d78b1d11fd 0x17843b58cd10c46 0x1b1c4b98de30c0a 0xbc688851b0e16)) (q (w 0xec210801f05c6 0x640038d3702de 0x10ac284804b0062 0x2627f80090816) (w 0x12a00fc50d0fad 0x1814702402f8a12 0xbec17a804b0032 0x13400f40318a12))))) (q (q (q (q (w 0x64302878f10c2 0xbc00485091922 0x142400340098062 0x94c46b400789fe) (w 0x13fc01d84ff0012 0x36c06b81868013 0x7e14e8ab11cae 0xbe2af8b650c51)) (q (w 0x159a018c28711ad 0x4fc3c3403b8222 0x1e2c679850b0097 0x131426389de809b) (w 0x14e0018c82809f 0x1202acbb917c1 0x14d400f4057802a 0x10e40908019107a))) (q (q (w 0x2b1400e84fb002a 0x2edc024801509f6 0x2904404405b802a 0xa741128af903ba) (w 0x54641405d952e 0x16c1128db480c3 0x5403084fb003e 0x34c6d1868880cb)) (q (w 0x19e14e8ba105ba 0x19c0328bf314e1 0x247c009805d1d86 0x13ec00a804900c2) (w 0x1e0a00ac05b003a 0x38a42164049809a 0x2c34641405b8a4a 0x38a427e879f042a)))) (q (q (q (w 0x38aa02ec4fb0a4a 0x1742b440618c0a 0x17417a8c8280bb 0xac02d405d89fa) (w 0x149402e862509fa 0xd4407580468057 0x2e8400a85e1053e 0x320c0ee880b05b6)) (q (w 0x14042b286f51aea 0x148427e801d09f6 0x149431286290a52 0xae015805d075e) (w 0x1de2023c7510ea9 0x11e02381a30326 0xae27e802b123d 0x1202dc5e30009))) (q (q (w 0x177c002405d8b8e 0x19e226800480cb 0x12035c29d0009 0xa7c00240758bc2) (w 0x1f6344800480ef 0x2a4a040c5bd0a6d 0x2c7400240838b7a 0x24e37b8004811f)) (q (w 0x1204bcb330009 0x20b4002409982e6 0x27659b80048137 0x1204fcc250009) (w 0x2a7400240a181c2 0x2ae5d08004814f 0x12056cd3b0009 0x39cc00240af97ba)))))) (q (q (q (q (q (w 0x2ee2de84548173 0x35d205ecebf0009 0x16f44b340bf8b7a 0x3162de89568187) (w 0x12063c2350009 0x104400240cd94fa 0x3460fc8004819f 0x1206ac79f0009)) (q (w 0x281400240d79c42 0x36e09a800481b3 0x1206ec5bd17d9 0x27ac00240df8316) (w 0x3961b9800481c3 0x12028c0510009 0x304002400f801e 0x7e00f80048183))) (q (q (w 0x247a002c0150009 0x326200ac0c300ae 0x189a073c8d70a16 0x17c57f40e9891a) (w 0x3ce0ee825a80bf 0x1fbc6f881a70099 0x11d461e8e14809b 0x6440d387c3106e)) (q (w 0x3e6285897c81ef 0x6143bf40fb9cd6 0x301c42040fd8f86 0x1e8407e85010f42) (w 0x24842518c0081fb 0x20dc4058c228203 0x10c28087c3031e 0x4063bf81830202)))) (q (q (q (w 0x1d6c69f80f701f1 0x20dc0c887c3034a 0x1dfc0808841034e 0x3ec3e140f781fa) (w 0x21040d38191106e 0x3e607b877f01fa 0xbf402140fb8a02 0x63c41b834706d6)) (q (w 0x3dc07c80fb0f86 0x10e0c180fd0efe 0x396207bc5010091 0x26ba07cce1904ba) (w 0x16540578065172e 0x1045398884815f 0x181477a88b281f7 0x77c0f08e05071e))) (q (q (w 0x211418086ee81fb 0x7840ef814e8203 0x40c0538c808207 0x39d2082c5470a82) (w 0x4260f080e11d0a 0x369c47285ff0141 0x26d428d848d1c52 0x2f044dc86c5118a)) (q (w 0x95413c87690352 0x15042d98d590816 0x1fbc2a285430a8e 0x77c40b80fd11aa) (w 0x436082885f03c2 0x1b144da877d0f19 0x288c24682e306b6 0x150c1c28de90106))))) (q (q (q (q (w 0x1fbc19480fd11aa 0x20e0f081df102e 0x2f040d380f70109 0xa2426b89490d7e) (w 0xca407e88d501c2 0x5bc0f081df0fde 0x95403188e70106 0x15042d98d590816)) (q (w 0x41442f85450a86 0x4340f081df102e 0x26c284802c8107 0x18fc4f0834f09c6) (w 0x15040f083070206 0x20c2a283850a8e 0xb4082885e805b 0x36423e8d36805b))) (q (q (w 0x3f41c78e750a86 0x7840ef804c8107 0x40c041404d81fa 0x15142a080628107) (w 0x22cc05087e2810b 0xe3c0a48605000e 0x326c03b82271c0a 0x214081810901c2)) (q (w 0x151c0ef854103c2 0x20c01685450706 0x145c17180e8800f 0x1d2c36389b5177e) (w 0x13240268a6d0e9a 0x181445980a1118a 0x151c2a08e05071e 0x23ac07e88d50a86)))) (q (q (q (w 0x20c40b8329005a 0x217c0f081df0fde 0x1e081800711ce 0x151c2a08103014d) (w 0x3202003c101000e 0x214a003c0070006 0x10a016c0fb0082 0x1c1c3404d8c06)) (q (w 0x2160038a768107 0x2ee2005c0070015 0x1c212409b800e 0x29e0038bba8143) (w 0x367a06cc0071761 0x1c27340e1800e 0x35600380d481d3 0x15ba034c00700d1))) (q (q (w 0x1c07240f7800e 0x3e003800e81cb 0x2ba02ac00700a9 0x38401f4007800e) (w 0x181444740af85ea 0x223a070c0571112 0x15a070c0e10bfe 0x5da054cc6b0152)) (q (w 0x113a07dc087025a 0x2a07ec0e101de 0x15c287400b837e 0x40e02b8ac48203) (w 0x157c01580a7005d 0x10e3048042805f 0x29e02b82af0006 0x1e0c3af818d0f8d)))))))) (q (q (q (q (q (w 0xfc0214047808e 0x2140398b6306a2 0x834545851f094e 0xabc0c181dd040a) (w 0x10e2808047003a 0x2dc013806f0149 0xe42b183b7016a 0x14bc03a84eb01d2)) (q (w 0x13fc0158501154a 0x1640068200804f 0x2dc0598035014a 0x147c253808500e6) (w 0x140238043004e 0x15c280802b09fe 0x2a2006c0a70306 0x12432b80e7034e))) (q (q (w 0x12aa006c0a7001a 0x2d431183af00ea 0x34bc1288209040e 0x195c2448271012a) (w 0x31aa013c18300ae 0xabc013850100c2 0x9e00680a700ae 0xe42b1839d076d)) (q (w 0x11c27580e90122 0xac27f80050a5e 0x1d40c180570a02 0x2c54128402b954a) (w 0x122413880951a5e 0x34013802b0cae 0x7c641400d814e 0x1ac03440278026)))) (q (q (q (w 0xae0ee81eb05b6 0x740068535004d 0xf42013c0570a02 0x140400e80a300fe) (w 0xd602b8103001a 0x3b4190825d1349 0x254406f88b9011a 0x1ac005802f02de)) (q (w 0x20f43e688710182 0x77401a8019112e 0x15c2808027001a 0x9e02b805309fe) (w 0x31a017c05700a5 0x27c06b40358a6a 0x14429a803980ae 0x11e17d8c828087))) (q (q (w 0x3e4648404980ae 0x93404c8c830052 0x12405680cd0aa6 0x2e42c185770642) (w 0xdf4232845f1532 0x34401c802f001a 0x9c2a480430142 0x2b201cc05100ae)) (q (w 0xe425583b1008e 0xe6013805700a2 0x10e2021c0571905 0x14d2023c03900ae) (w 0x7c03580bd0066 0x340358012803f 0xce02180570072 0x86c5c38e831259))))) (q (w 0x4c18d80890642 0x114c06985d70052 0x7ac07b862302de 0x25440f2820b040a) (w 0x404004803305b6 0xe4017800d0206 0x10c02382fb091a 0xce02b80270a92)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1581239),(2,1013415479879106674),(3,9335174030111171895410),(4,136903090692231),(5,1121499123834847367),(6,136900539990049),(7,76472675635411010251456626),(8,8276094665860160089353458796740640),(9,9298140915528608497696),(10,248),(11,37782916774043986778521632),(12,14362820694),(13,297137347494716231541116469282),(14,2072801),(15,539806541559686229031658864754),(16,1085468677548400809),(17,15033327712),(18,139102986379445),(19,1121520016904495218),(20,1008911881928704047),(21,70728949673530432412786802),(22,1135012671697158205),(23,1581170),(24,123152148144215),(25,9187460452734477779058),(26,626472924144758580237777051762),(27,5111761502069503482040066704269344),(28,1139547609553510514),(29,136129065463146919049809389030130734678022),(30,100617193595030),(31,1121499123901980838),(32,1135009371148263485),(33,1491058),(34,343044507239979073989135416893476788502544),(35,1121516165325095026),(37,1753112),(38,12214755361),(39,117269494288334069109948482),(41,1753281),(42,9335174015815440072885),(43,1761394),(45,136905640812658),(46,134705409581170),(47,8117414163180929843339),(48,86867257597985),(49,1062978719843827886),(50,139104933027954),(51,120410819158130),(53,102816619585650),(54,12281634880),(58,136905641074802),(59,100617327632498),(62,1121515066820452466),(64,1859699),(65,14228750536),(68,842274297670353043),(71,1139547610761887858),(73,1121511768218574962),(75,828762947421626482),(77,136903762043084),(78,1121515066753458290),(84,1572928),(85,842274297670320242),(86,1139547610493157490),(87,1121499123834855559),(93,76171514195235423015723123),(95,1753203),(97,2031731),(98,13825368142),(100,76171182131347190468690124),(101,127242468005662085500534803),(103,6936818045460960821362),(106,981902378591912050),(108,9187460452737296728210),(109,56524071293057989585592434),(110,9298280537012527595635),(112,67),(114,1139547607003365490),(121,1139547611030020277),(125,10551947481160811274251),(126,15089589791725851959306),(127,828762947891486858),(128,1008926177124139122),(129,14630666330),(160,1080987069696835665),(183,1425454),(213,129207784546445),(223,1121499123834757255),(253,1121496924341788841),(343,14362001441),(425,71633024244755130426712096),(457,12027736550504451858438),(496,517249969260297448407461202620828797698114),(536,34155069282443883503075345),(540,16913186940),(544,57491443542417847953778846112267059206),(553,9298280541963551178928),(565,500915584819723041118006952914951292125218),(665,15089733908562725388294),(668,3579064710499651502097),(676,123159866687693),(679,309520072249192106574746091552),(685,13282196222757367775272),(691,123314123386405014953541657),(712,307042076882487431396084695084),(784,12986944727088460570656),(803,14351864145614343323654),(810,15089887040847405711394),(811,123158188507169),(813,3547451),(832,3023135),(838,14499591248083033849922),(839,3187015),(851,3350845),(854,80273610948710),(867,3547457),(868,23878019120503932116525078),(880,3383631),(882,3481935),(929,34156139261156903793066016),(985,1080969473349263407),(1019,117659825143894),(1034,309519165813032273038830600224),(1036,544757697290793402271590924428),(1048,116010826260627),(1054,14362787926),(1083,1121528812863414441),(1115,15705227370),(1167,2031830),(1169,3383583),(1176,10551947470165694996502),(1192,100617260703894),(1199,3547423),(1209,12482961466),(1212,10551947470165694996494),(1233,1139543212648317130),(1234,19647258394216945615552526),(1245,279803768576604364068803043350),(1249,3383643),(1250,2892123),(1261,12765628834750780792858),(1262,3416445),(1263,14315123807345938333762),(1266,16107069552),(1280,3416411),(1284,24181431293125797785845774),(1298,132505715417264),(1299,3481969),(1301,1135030266030686301),(1315,1121528814205796553),(1362,136905573990569),(1367,3579078226246335963158),(1379,9664618512),(1380,29319698112917294823981070),(1389,13577312604388730871887),(1414,1121523865061089449),(1466,942104),(1476,37783211944482009621430304),(1505,1139547610493149365),(1510,842273747780214938),(1512,34155991763780352463994912),(1521,1139547609687883957),(1533,9664389136),(1541,1491031),(1551,11806208973589042167833),(1556,1085463728873414798),(1558,981904030141407378),(1588,12885614656),(1590,3579078221848289452046),(1601,1753270),(1608,16107880560),(1613,1135039063265132714),(1631,833266548525547670),(1635,12322906976431257542726),(1636,12322906976431257542670),(1640,9187577550176570228920),(1652,1121528812326428817),(1662,10604142622),(1672,15033172055),(1677,136354475982937),(1696,12987070831177367224352),(1697,12987016787981637378080),(1718,86441406191725022686732313),(1725,309519165923789311318398599185),(1763,968376736571383955),(1783,1491059),(1794,12080971878),(1799,824254950418858126),(1813,86868264230945),(1816,6789226074625692450975),(1869,1121513967376064598),(1964,14362591262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2049199 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7e04b8057003d 0x104302854f11ad 0x2d40b280290f66 0x6040be8a2502de) (w 0x254410281eb02fe 0x7741a882fb05b6 0xa2024c3b3075a 0x35ec46b4037806e)) (q (w 0x1143028c91116e 0x5bc015825504e2 0x143424680c9006e 0x774075804900ba) (w 0x1d425584f3012e 0xbec00f80190bae 0x11c02b85490066 0x9c01780390086))) (q (q (w 0x2172015c103001a 0x28ac0208b89002e 0x5fc0be802902ca 0x95401e816f0b06) (w 0xac2298021148e 0x12ac27980eb075a 0x3431185d700ea 0xd4404b8047091a)) (q (w 0x9c2a48033003e 0xe402182fb00ae 0x25ca00bc1dd005e 0x5040148c91102a) (w 0x38c405a816f0f66 0x10dc16f818102fa 0x157c10b82110416 0x6400b85530ac6)))) (q (q (q (w 0x11c019850d003e 0x15c2a4804305f6 0x5e0178027001a 0x1ecc0a087431921) (w 0xfdc02f80b1005a 0x60407f858307e6 0x18c64d81ab0a1a 0xa416f80370026)) (q (w 0x3ac0fd808302de 0x2ac03b805d06a2 0x158c10b821105b6 0xbec43b862900fa) (w 0x9c00681dd00ae 0x2a9403a8039005e 0x5e021800d802e 0x352005c0af0015))) (q (q (w 0x7e02b80cf0682 0xfa014c0311169 0xae17d8b0d0416 0x13c41a280711031) (w 0x18a406e809b093e 0xfc6e386ad0416 0x38145e682fb037e 0x47443087b1179a)) (q (w 0x140c3eb88c7025e 0x2fc0618def0a16 0x279402b402d822e 0x3f2018cc91005f) (w 0x14ca019c17501f6 0x3844ef403781c2 0xf6070868c8073 0x1642020c0e10c8d))))) (q (q (q (q (w 0x3841f0404381c2 0x11e0708566808b 0x13a008c0e10021 0x38401d404981c2) (w 0x1628080048077 0x10e2027cc690031 0x20c461640518a06 0x15e04e809305ea)) (q (w 0x643028e2b0025 0x13f428084fb003a 0x16427e804e80b3 0x2c48f404f8006) (w 0x107a027c04f09fa 0x104375807b010e 0x13142638049007a 0x140c67e810080b3))) (q (q (w 0x17627e850b0a12 0xd345f184f100a9 0xab41d2801a80ab 0x1c041af83611a86) (w 0x9402a401b8d7e 0x140c0628100804b 0x15627e85090a16 0x10202fccbf05bd)) (q (w 0x9470240638252 0x17fc06187b119d2 0x142c28185090202 0x4042ff88ff09fa) (w 0x13f428585030a12 0x130c265802f0ed6 0x4042ff85171a82 0x13f428585030a12)))) (q (q (q (w 0x3bc02c8440804b 0xb40bb81750116 0x16620785ff1006 0x1a60bb808b0881) (w 0x1c044af89c300b1 0x40420580250e16 0x13f428585030a12 0xb2012c05500ba)) (q (w 0x140c28481010bfe 0x218202cc4fd0a16 0xb7414482910622 0x5410d8e0505ea) (w 0x5bc7078ac71852 0x5d403c808d01da 0x15402e80591592 0x140c28481010bfe))) (q (q (w 0x196c4af84fd0a16 0x94017851b0e16 0x17c05d82dc804b 0x383c70282f501e6) (w 0x1e404680ed02de 0x540168ac902ea 0x350c209870b12be 0x15402e80250b4a)) (q (w 0x140c28481010bfe 0x14e2012c4fd0a16 0x15402e8025005a 0x140c28481010bfe) (w 0xce2012c4fd0a16 0x11c01d86a703a2 0xbe07884c9098e 0xe4c1dd868f0071)))))) (q (q (q (q (q (w 0x1c0437084050806 0xd74131802f0a32 0x5e4078810b06c2 0x1b1c4af80fb12f2) (w 0x104c6368499092e 0x156c0218ada805f 0x6a02cc26904c6 0xd7c2d685ab0472)) (q (w 0x248c00086bf00b2 0x1a3c38881770726 0xe401e84c90962 0x100c66486210a32) (w 0x1ba43858733080a 0x104c24c8497005e 0x331c02185aa8003 0xce200dc6e90e66))) (q (q (w 0xd84175810b1262 0x6c363895f06be 0x16b434081748037 0x3f401b855b0252) (w 0xe4c00d81cf03a6 0xf434786a70e22 0x132c2638049008e 0x104c24c84970992)) (q (w 0x6e000808b010e 0xbb4314881308d5 0xd7c1b082e305d6 0x1c142a986c7144e) (w 0x6c28c8bd10e16 0x6e2098499091a 0xbe28c89c50881 0xa3407180cb0d09)))) (q (q (q (w 0x10432a8175088e 0x131c02480470076 0x98c401802d005e 0x21c045801b04d2) (w 0x17dc2ff84130002 0x268c47b40018932 0x6e04088f911fe 0x12e4663802f8772)) (q (w 0x1a0c3438a010dca 0xec0208175088e 0x12426384c9010e 0x18a01bca090932) (w 0x1a3c1c98037025a 0xba01bc4990092 0x1a1c37284031992 0xdc04580f102f2))) (q (q (w 0xc05480010bfe 0x1424080805d00aa 0x11c427e850b0a06 0x17fc40180250992) (w 0x142c28185090202 0xb4034402f89fa 0x1c044af89c31006 0x17401785190e16)) (q (w 0x142408085ff00aa 0x126427e850b0a06 0x11400d402f804a 0x276c25b85bf0772) (w 0x1a0c50089dd096a 0x42ff802d0066 0x40402e80030152 0x13f428585030a12))))) (q (q (q (q (w 0x126424b851308e2 0x154017840d008e 0x4042ff8803004a 0x13f428585030a12) (w 0x140c28481011bde 0x17fc46384fd0a16 0x142c28185090202 0x4042ff88e309fa)) (q (w 0x13f428585030a12 0x14245ba81008003 0x427e850b0a06 0x142401181008003) (w 0x427e850b0a06 0x195c001804c8003 0x142c28185090202 0xa2000c00109fa))) (q (q (w 0x43c3801b8c0a 0x9600080be8047 0x6404e802b0fed 0x346c2468491107a) (w 0x8e01280230002 0x4011801b115d 0x13c00f80048037 0x20f400c8003000b)) (q (w 0x4a001c4fb0002 0x27406a4013803a 0x7627d80270002 0x13ec0138c0b0005) (w 0x6c2468015003a 0x1b4157401b804a 0x1954008401d8002 0x96435f8701183e)))) (q (q (q (w 0x35b44d2892304ae 0x4619480f5011a 0x4157806118d1 0x7c3d440238a02) (w 0x22bc2878aaf0012 0x6c456800d0006 0x6441e816d002a 0x1b240b740038002)) (q (w 0x41c044821b01b6 0x2c01f82dd03ca 0x1ac0b680151d36 0x141444b883d0032) (w 0xb72001c0010006 0x1ac00180ed1d36 0x441e80150032 0x20c406c4003804a))) (q (q (w 0x27404982f50a92 0x406a80150002 0x2600a8025001a 0x2e0b680010026) (w 0x3400580050011 0x3a002c025002a 0x2f0c2a484bb0762 0x4072809d0126)) (q (w 0x3242004c4fb002a 0x1c2a9808f06a6 0x235c45080ad19a2 0x6c00082fb006a) (w 0x5403284fb0a0a 0xec404140078012 0xbd42a4862300ce 0x381404e805b0126))))))) (q (q (q (w 0x2627d80150002 0x3244138843117f5 0x440b7802103f6 0x228447188030652) (w 0x417d88d710c2 0x181407a80150036 0x13ec05485050012 0xc302800700a2)) (q (w 0xc2005c005004a 0x82c0b784531376 0x228401f81eb040a 0x6c00482fb11ae) (w 0x1c27d8505002a 0x94002800b0c0a 0x4641800301ea 0x35400080568007))) (q (q (w 0x9400a80170002 0x142838f58800b 0x320a001c0030002 0x3442001c0030002) (w 0x4157801d034e 0x8c0008c830006 0xe00080530006 0x180010095)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h76 h86 h95 h97 h111 h115 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2049199 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z309,Z4076,Z309,Z309⟩,Z1228,(R u111 Z2201 111),Z3460⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,(R Z1441 u76 76),(R u127 (R u111 Z2418 111) 127),Z3758⟩,⟨(R u111 Z768 111),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,Z2040,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z350,(R Z4108 u115 115),Z350,Z350⟩,Z1280,Z2254,Z3540⟩,⟨Z625,Z1500,(R u111 Z2463 111),Z3813⟩,⟨Z793,(R u34 Z1803 34),(R Z2804 u86 86),Z3944⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4041,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1153 u31 31) u55 55),Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4124,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R Z2327 u125 125),Z3615⟩,⟨Z664,Z1532,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2922,Z3963⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4059 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,(R u98 Z2148 98),Z3357⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,(R (R Z1393 u95 95) u123 123),Z2363,Z3680⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2692,Z3906⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),Z2994,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R Z2007 u119 119),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z317,Z4081,Z317,Z317⟩,Z1235,(R u111 Z2214 111),Z3465⟩,⟨⟨Z569,Z4162,Z569,Z569⟩,Z1455,(R u127 (R u111 Z2425 111) 127),Z3763⟩,⟨Z780,Z1746,Z2761,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z2045,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z377,Z4112,Z377,Z377⟩,(R u18 Z1290 18),Z2266,Z3555⟩,⟨Z631,Z1504,(R u111 Z2470 111),Z3826⟩,⟨Z797,(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4045,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,Z2088,Z3318⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,Z2332,Z3620⟩,⟨Z668,Z1539,(R u59 Z2596 59),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,Z2948,Z3967⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1200,(R u98 Z2158 98),Z3395⟩,⟨⟨Z491,Z4145,Z491,Z491⟩,Z1404,Z2369,Z3688⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),Z2700,Z3911⟩,⟨Z941,(R u98 Z1932 98),Z3003,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),Z2017,(R u59 Z3074 59)⟩,⟨⟨Z330,Z4093,Z330,Z330⟩,Z1262,Z2230,Z3491⟩,⟨⟨Z587,Z4166,Z587,Z587⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3794⟩,⟨Z784,Z1765,Z2778,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,(R u18 Z1077 18),Z2054,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,(R u18 Z1305 18),Z2285,Z3589⟩,⟨Z639,Z1512,Z2488,Z3831⟩,⟨Z817,(R u98 Z1839 98),Z2898,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4049,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1180 u95 95) u119 119),Z2106,Z3325⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u59 Z1351 59),Z2339,Z3637⟩,⟨Z694,(R Z1548 u86 86),(R u59 Z2614 59),(R Z3895 u76 76)⟩,⟨(R u18 Z887 18),Z1898,(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨Z282,Z4068,Z282,Z282⟩,Z1214,Z2170,Z3434⟩,⟨⟨Z517,Z4149,Z517,Z517⟩,Z1418,Z2375,Z3719⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z960,(R u98 Z1942 98),Z3015,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z2025,(R u59 Z3081 59)⟩,⟨⟨Z342,Z4104,Z342,Z342⟩,Z1271,Z2241,Z3498⟩,⟨Z620,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3806⟩,⟨Z788,(R (R Z1795 u97 97) u115 115),Z2787,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,(R u18 Z1094 18),Z2059,Z3221⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z654,Z1525,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R Z825 u76 76),Z1852,(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,(R u34 Z2125 34),Z3337⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,Z2344,Z3644⟩,⟨Z707,Z1606,Z2654,Z3900⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z2966,Z3976⟩⟩,⟨⟨⟨Z300,Z4072,Z300,Z300⟩,Z1218,(R u59 Z2190 59),Z3451⟩,⟨⟨Z536,(R Z4154 u115 115),Z536,Z536⟩,Z1427,Z2379,Z3738⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨Z970,(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4005 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z310,Z4077,Z310,Z310⟩,(R Z1229 u86 86),(R u111 Z2203 111),Z3462⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,(R Z1444 u76 76),(R u127 (R u111 Z2420 111) 127),Z3759⟩,⟨Z777,(R u98 Z1740 98),Z2753,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z351,Z4109,Z351,Z351⟩,Z1282,Z2255,Z3542⟩,⟨Z626,Z1501,(R u111 Z2465 111),Z3816⟩,⟨Z794,(R u34 Z1810 34),(R Z2805 u86 86),Z3945⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4042,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1154 u31 31) u55 55),Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),Z2329,Z3617⟩,⟨Z665,Z1533,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,(R u59 Z2928 59),Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,(R u98 Z2151 98),Z3375⟩,⟨⟨Z462,(R Z4141 u115 115),Z462,Z462⟩,Z1394,Z2365,Z3682⟩,⟨Z719,Z1643,Z2693,Z3907⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u34 Z1918 34),Z2995,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z2011,(R u59 Z3042 59)⟩,⟨⟨Z318,Z4083,Z318,Z318⟩,Z1241,(R Z2220 u123 123),Z3467⟩,⟨⟨Z575,Z4163,Z575,Z575⟩,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2427 111) 127),Z3764⟩,⟨Z781,Z1751,Z2762,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1070 u86 86),Z2047,Z3177⟩,⟨⟨Z378,Z4113,Z378,Z378⟩,(R u18 Z1297 18),(R Z2271 u76 76),Z3559⟩,⟨Z632,Z1507,Z2474,Z3827⟩,⟨Z806,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),Z2093,Z3319⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,Z1341,Z2333,Z3632⟩,⟨Z670,Z1542,(R u59 Z2602 59),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,Z2958,Z3969⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4064,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1201,(R u98 Z2160 98),Z3399⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4146,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1406,Z2370,Z3690⟩,⟨Z723,(R (R Z1655 u95 95) u128 128),Z2710,(R Z3912 u115 115)⟩,⟨Z948,(R u98 Z1936 98),Z3004,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4013,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),Z2019,(R u59 Z3075 59)⟩,⟨⟨Z332,Z4097,Z332,Z332⟩,Z1264,Z2232,Z3493⟩,⟨⟨Z588,Z4167,Z588,Z588⟩,Z1478,Z2446,Z3800⟩,⟨Z785,Z1770,Z2779,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4033,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1081 18),Z2056,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z403,Z4117,Z403,Z403⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z643,Z1513,Z2512,Z3832⟩,⟨Z818,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4050,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2112 u97 97),Z3327⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u59 Z1361 59),Z2341,Z3639⟩,⟨Z695,(R Z1550 u86 86),Z2647,Z3896⟩,⟨(R u18 Z890 18),(R Z1900 u97 97),(R Z2962 u123 123),Z3973⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,Z1215,(R u59 Z2173 59),Z3439⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,Z1421,Z2376,Z3729⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R Z965 u115 115),(R u98 Z1943 98),Z3016,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z2028,Z3111⟩,⟨⟨Z343,Z4105,Z343,Z343⟩,Z1273,Z2242,Z3521⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3808⟩,⟨Z789,(R (R Z1796 u97 97) u115 115),Z2793,Z3940⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4038,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z1095 18),Z2060,Z3222⟩,⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1323 82),(R u111 Z2303 111),Z3604⟩,⟨Z656,Z1527,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R Z826 u76 76),Z1854,(R Z2911 u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,(R u34 Z2131 34),Z3339⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),Z2345,Z3652⟩,⟨Z710,(R (R Z1628 u31 31) u64 64),Z2671,Z3901⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z2978,Z3977⟩⟩,⟨⟨⟨Z302,(R Z4073 u115 115),Z302,Z302⟩,Z1225,(R Z2192 u47 47),Z3452⟩,⟨⟨Z550,(R Z4155 u115 115),Z550,Z550⟩,Z1429,(R u127 (R u111 Z2411 111) 127),Z3739⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R u63 (R u59 Z3024 59) 63),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4006 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z314,Z4078,Z314,Z314⟩,(R Z1230 u86 86),(R u111 Z2207 111),Z3463⟩,⟨⟨(R Z559 u76 76),Z4160,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1446 u76 76),(R u127 (R u111 Z2422 111) 127),Z3761⟩,⟨Z778,(R u98 Z1742 98),Z2755,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,Z2043,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z352,Z4110,Z352,Z352⟩,Z1286,Z2257,Z3543⟩,⟨Z628,Z1502,(R u111 Z2466 111),Z3817⟩,⟨Z795,(R u34 Z1813 34),Z2859,Z3946⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4043,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4126,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),Z2330,Z3618⟩,⟨Z666,Z1536,(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2946,Z3965⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,Z1198,(R u98 Z2154 98),Z3378⟩,⟨⟨Z471,(R Z4142 u115 115),Z471,Z471⟩,Z1400,Z2367,Z3684⟩,⟨Z720,Z1646,(R Z2696 u115 115),Z3908⟩,⟨Z917,(R u34 Z1922 34),Z2997,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z2013,Z3071⟩,⟨⟨Z320,Z4085,Z320,Z320⟩,Z1245,Z2223,Z3488⟩,⟨⟨Z579,Z4164,Z579,Z579⟩,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2428 111) 127),Z3774⟩,⟨Z782,Z1752,Z2768,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u86 86),Z2051,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,(R u18 Z1299 18),(R Z2275 u76 76),Z3561⟩,⟨Z633,Z1509,Z2479,Z3829⟩,⟨Z811,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3321⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u59 Z1345 59),Z2335,Z3633⟩,⟨Z671,Z1545,(R u59 Z2603 59),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4065,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1202,(R u98 Z2161 98),Z3405⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1411,Z2371,Z3697⟩,⟨Z724,(R (R Z1656 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z949,(R u98 Z1937 98),Z3007,Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,Z4014,Z88,Z88⟩,(R u82 Z1011 82),Z2020,(R u59 Z3079 59)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1265,Z2233,Z3495⟩,⟨Z591,Z1479,(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨Z786,Z1779,Z2781,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,(R u18 Z1082 18),Z2057,(R Z3202 u61 61)⟩,⟨⟨Z404,(R Z4118 u115 115),Z404,Z404⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z650,Z1515,(R (R Z2537 u97 97) u115 115),Z3842⟩,⟨Z819,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4051,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2117,Z3328⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1369,Z2342,Z3641⟩,⟨Z700,(R Z1551 u86 86),Z2652,Z3897⟩,⟨(R u18 Z894 18),(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4070,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1216,(R u59 Z2180 59),Z3445⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,Z1424,Z2377,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2732,Z3917⟩,⟨(R Z966 u115 115),(R u98 Z1944 98),Z3017,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z2031,Z3112⟩,⟨⟨Z345,Z4106,Z345,Z345⟩,Z1274,Z2247,Z3536⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),(R Z2461 u64 64),Z3809⟩,⟨Z790,(R (R Z1798 u97 97) u115 115),(R Z2801 u86 86),Z3942⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4039,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1129,Z2064,Z3223⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),Z2311,Z3613⟩,⟨Z658,Z1529,(R u34 (R u18 Z2560 18) 34),Z3855⟩,⟨(R Z828 u76 76),Z1855,Z2912,Z3961⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,(R u34 Z2137 34),Z3341⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),Z2358,Z3661⟩,⟨Z711,(R (R Z1629 u31 31) u64 64),Z2690,Z3902⟩,⟨(R u82 Z907 82),(R u34 Z1912 34),Z2989,Z3978⟩⟩,⟨⟨⟨Z307,Z4074,Z307,Z307⟩,Z1226,(R u111 Z2197 111),Z3456⟩,⟨⟨Z554,(R Z4156 u115 115),Z554,Z554⟩,Z1433,(R u127 (R u111 Z2414 111) 127),Z3741⟩,⟨(R u111 Z757 111),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨(R u18 Z973 18),Z1955,(R u63 (R u59 Z3025 59) 63),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z315,Z4079,Z315,Z315⟩,(R Z1231 u86 86),(R u111 Z2209 111),Z3464⟩,⟨⟨(R Z560 u76 76),Z4161,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1447,(R u127 (R u111 Z2424 111) 127),Z3762⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,Z2044,(R Z3121 u123 123)⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,Z1288,Z2261,Z3553⟩,⟨Z630,Z1503,(R u111 Z2468 111),Z3823⟩,⟨Z796,Z1824,(R (R Z2880 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4044 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,Z2083,Z3317⟩,⟨⟨(R u1 Z424 1),(R Z4127 u115 115),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),Z2331,Z3619⟩,⟨Z667,Z1538,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2947,Z3966⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,Z1199,(R u98 Z2157 98),Z3392⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,Z1401,Z2368,Z3686⟩,⟨Z721,Z1649,(R Z2697 u115 115),Z3909⟩,⟨Z935,(R u34 Z1924 34),Z2998,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4011,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),Z2016,(R u59 Z3073 59)⟩,⟨⟨Z329,(R Z4091 u115 115),Z329,Z329⟩,Z1259,Z2229,Z3489⟩,⟨⟨Z585,Z4165,Z585,Z585⟩,(R (R Z1471 u31 31) u61 61),(R u111 Z2430 111),Z3793⟩,⟨Z783,Z1763,Z2776,(R (R Z3934 u76 76) u115 115)⟩⟩,⟨⟨⟨Z139,Z4031,Z139,Z139⟩,(R Z1074 u86 86),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,(R u18 Z1303 18),Z2276,Z3582⟩,⟨Z634,Z1510,(R Z2487 u128 128),Z3830⟩,⟨Z813,(R u98 Z1837 98),Z2897,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),Z2102,Z3323⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u59 Z1350 59),Z2337,Z3635⟩,⟨Z681,(R Z1547 u86 86),(R u59 Z2608 59),Z3881⟩,⟨(R u18 Z886 18),Z1894,(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z275,Z4067,Z275,Z275⟩,Z1213,(R u98 Z2163 98),Z3427⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,Z1413,Z2374,Z3703⟩,⟨Z726,(R (R Z1657 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z951,(R u98 Z1938 98),Z3013,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4016,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2021,(R u59 Z3080 59)⟩,⟨⟨Z340,Z4103,Z340,Z340⟩,Z1268,Z2236,Z3496⟩,⟨Z618,Z1490,(R (R Z2458 u47 47) u64 64),Z3803⟩,⟨Z787,Z1781,Z2782,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z177,Z4035,Z177,Z177⟩,(R u18 Z1089 18),Z2058,Z3220⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z652,Z1516,(R (R Z2538 u97 97) u115 115),Z3848⟩,⟨Z823,Z1850,(R (R Z2909 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,(R u34 Z2119 34),Z3335⟩,⟨⟨(R u65 Z447 65),(R Z4135 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,Z2343,Z3642⟩,⟨Z701,(R Z1552 u86 86),Z2653,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z2965,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4071,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1217,(R u59 Z2186 59),Z3446⟩,⟨⟨Z525,(R Z4153 u115 115),Z525,Z525⟩,Z1425,Z2378,Z3735⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2733,(R Z3918 u76 76)⟩,⟨(R Z967 u115 115),(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4022,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1046,Z2034,Z3113⟩,⟨⟨Z348,Z4107,Z348,Z348⟩,Z1277,Z2252,Z3538⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),(R u111 Z2462 111),Z3810⟩,⟨Z792,Z1799,(R Z2802 u86 86),Z3943⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),Z2065,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),(R u111 Z2313 111),Z3614⟩,⟨Z663,Z1530,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R u59 Z2915 59),Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u98 Z2145 98),Z3351⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R (R Z1392 u95 95) u123 123),Z2361,Z3670⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),Z2691,Z3903⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z2992,Z3979⟩⟩,⟨⟨⟨Z308,Z4075,Z308,Z308⟩,Z1227,Z2200,Z3458⟩,⟨⟨Z555,(R Z4157 u115 115),Z555,Z555⟩,Z1438,(R u127 (R u111 Z2416 111) 127),Z3756⟩,⟨(R u111 Z763 111),(R u98 Z1737 98),(R Z2751 u125 125),(R Z3923 u76 76)⟩,⟨(R u18 Z974 18),Z1958,(R u63 (R u59 Z3029 59) 63),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
