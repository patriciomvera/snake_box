import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 133605361377491) (lf 3162371)) (node (node (lf 113811198697607) (lf 131956428636256) (lf 113811198697607) (lf 113811198697607)) (lf 12685058227) (lf 1558296054712647754) (lf 3293509)) (node (lf 50031738740763) (lf 139100906021045) (lf 1876195) (lf 113259361976336)) (node (lf 123708011454609) (lf 5973352521) (lf 132506990739632) (lf 138549069316126))) (node (node (node (lf 4765048839) (lf 15369502784) (lf 4765048839) (lf 4765048839)) (lf 11745452175) (lf 7852433429) (lf 3375385)) (node (node (lf 3422724115) (lf 131956831289446) (lf 3422724115) (lf 3422724115)) (lf 12416639143) (lf 68725718605853) (lf 3440987)) (node (lf 1286173) (lf 1499311) (lf 127558852591782) (lf 12885426200)) (node (lf 1482921) (lf 120410416455883) (lf 2007157) (lf 15033172003))) (node (node (node (lf 2885804043) (lf 117661569302606) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 118761685926086) (lf 3309861)) (node (lf 99516339626131) (lf 136901614297269) (lf 121510733389981) (lf 3342701)) (node (lf 88521357582479) (lf 581699) (lf 7315742763) (lf 100066027552796)) (node (lf 1384489) (lf 15906480331) (lf 139104664330421) (lf 11677491246))) (node (node (node (lf 17043571204103) (lf 14362165334) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 66526963769417) (lf 3359035)) (node (lf 819742003734659206) (lf 103916399648923) (lf 1585320401323032608) (lf 3539321)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 925743) (lf 95668115193886)) (node (lf 1400875) (lf 53331750412361) (lf 136905573990584) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 981902380739747986) (lf 3260675)) (node (node (lf 7600842271574581174406) (lf 15436914790) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12685058197) (lf 121510733439179) (lf 3342663)) (node (lf 120407060603019) (lf 139101174472877) (lf 1892455) (lf 126453501706256)) (node (lf 319523) (lf 7047028745) (lf 1990771) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 14832836821) (lf 3244315)) (node (node (lf 5570256915) (lf 16107044970) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 53332555702301) (lf 3318163)) (node (lf 103914654638235) (lf 1581121) (lf 136905372803303) (lf 14630469656)) (node (lf 1876149) (lf 119860593524939) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15369617486) (lf 10403045515) (lf 10403045515)) (lf 132504104607917) (lf 118211594469526) (lf 3309863)) (node (lf 47830836387863) (lf 136902151184553) (lf 139103322218701) (lf 3424627)) (node (lf 10671546511) (lf 598083) (lf 1941613) (lf 117658213859356)) (node (lf 3288670217) (lf 15906480269) (lf 9298276040562678857908) (lf 123156980039726))) (node (node (node (lf 25840603750411) (lf 138552827412566) (lf 25840603750411) (lf 25840603750411)) (lf 133602945179827) (lf 136903762043093) (lf 3277117)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 123709823844512) (lf 3391869)) (node (lf 35736342732817) (lf 127008023060679) (lf 843855) (lf 10603749406)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 1711436585663037532) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 5973385299) (lf 3350935)) (node (node (lf 97317584773257) (lf 16108003440) (lf 97317584773257) (lf 97317584773257)) (lf 31339772796951) (lf 120960977551514) (lf 3342675)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 6912794663) (lf 136349106503696)) (node (lf 1368227) (lf 14564270217) (lf 1666395090623021106) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 66524816023607) (lf 105181121531399715324264476) (lf 3490145)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 136904835915945) (lf 868376)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 112434676557187076642734132) (lf 16107462768))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 53332287348809) (lf 3162419)) (node (lf 30238650327047) (lf 1531963) (lf 139103053652125) (lf 3309941)) (node (lf 18144022470673) (lf 1745097) (lf 139104396091597) (lf 126454307012636)) (node (lf 11879653543) (lf 5436465167) (lf 1693419988130267192) (lf 11677810734))) (node (node (node (lf 81605370723237347941498886) (lf 126458467762266) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 133603213598867) (lf 136904298930389) (lf 3440961)) (node (lf 50029859676187) (lf 33539064438813) (lf 1859683) (lf 3383707)) (node (lf 53328528744465) (lf 127008023044231) (lf 7584194665) (lf 123155906297886)) (node (lf 4094009387) (lf 63227757748243) (lf 139104664527069) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (lf 3154436111) (lf 7852466261) (lf 3383707)) (node (node (lf 792721505079378056) (lf 16644874360) (lf 792721505079378056) (lf 792721505079378056)) (lf 1396146674501730326) (lf 53332555817037) (lf 3490135)) (node (lf 8043492070650799079562) (lf 1581215) (lf 127558852821190) (lf 1335320)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 134156727894226) (lf 14362001443))) (node (node (node (lf 1138699) (lf 868419) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 1540279456911474710) (lf 3178789)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 66524816023605) (lf 123709890977949) (lf 3211625)) (node (lf 1288047087694594062) (lf 12953526449) (lf 8855486620552901755048) (lf 16912449560)) (node (lf 127005338427527) (lf 7315529805) (lf 139104664576213) (lf 16912769148))) (node (node (node (lf 918828891648401546) (lf 123159664394326) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 48934106505241) (lf 3408183)) (node (lf 118208171532435) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3408249)) (node (lf 35736342749209) (lf 1876181) (lf 1135037413527748780) (lf 136349911810076)) (node (lf 11879653513) (lf 13893189830) (lf 136905641238745) (lf 138550143057966))) (node (node (node (lf 113811198713999) (lf 138553095848026) (lf 113811198713999) (lf 113811198713999)) (lf 7852171315) (lf 1117012018962530504) (lf 3178821)) (node (lf 32437673615379) (lf 68723839311917) (lf 827491) (lf 95667175669776)) (node (lf 123705863954577) (lf 1646665) (lf 7583965233) (lf 10604068894)) (node (lf 3288702989) (lf 120410953392339) (lf 139104597409980) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 120410953375891) (lf 3187075)) (node (node (lf 113811198828687) (lf 133055940280416) (lf 113811198828687) (lf 113811198828687)) (lf 16443154611) (lf 1558296054712647706) (lf 3342661)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 1908965) (lf 117657408552976)) (node (lf 864779649745649808) (lf 7047094345) (lf 16175169712) (lf 11677319203))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 14564368595) (lf 3424537)) (node (node (lf 1812127763) (lf 133056342933606) (lf 1812127763) (lf 1812127763)) (lf 12282290327) (lf 68725987057749) (lf 3490139)) (node (lf 51131384569877) (lf 1499295) (lf 127008761233574) (lf 548888)) (node (lf 1876137) (lf 113813212455051) (lf 68727597867123) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 132504104607919) (lf 972895731106496662) (lf 3326245)) (node (lf 1237015) (lf 136902151184567) (lf 139103053766813) (lf 3285391)) (node (lf 10805829783) (lf 614467) (lf 59930564976683) (lf 102265050841116)) (node (lf 3288670247) (lf 13758980237) (lf 9298276040563618513076) (lf 113261375242286))) (node (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 63225610002451) (lf 53332287234073) (lf 3391803)) (node (lf 963857191810515078) (lf 12550824091) (lf 1585320401054597152) (lf 3187075)) (node (lf 18143888220177) (lf 118211393167559) (lf 876647) (lf 100066161770526)) (node (lf 58827831877675) (lf 53331750412305) (lf 136904768684216) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 12483117114) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 1089988771796639890) (lf 3285391)) (node (node (lf 44533509398543) (lf 868453) (lf 44533509398543) (lf 44533509398543)) (lf 16443220149) (lf 120410684874907) (lf 3342667)) (node (lf 120409073885339) (lf 139101174472861) (lf 7047274535) (lf 9664544784)) (node (lf 352291) (lf 14564270279) (lf 64329148424243) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 16443449557) (lf 3391773)) (node (node (lf 10403094675) (lf 16241279082) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 68725987057693) (lf 3375457)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 132506789404873) (lf 15033171992)) (node (lf 1026919682631073954) (lf 113263389532298) (lf 68727597867061) (lf 868387))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 1777753) (lf 3244331)) (node (lf 47832447000599) (lf 864792845495992488) (lf 123709890863261) (lf 3506547)) (node (lf 720663361889681550) (lf 630857) (lf 68726792478765) (lf 119857237147676)) (node (lf 7046832169) (lf 1695823) (lf 2039929) (lf 11677769774))) (node (node (node (lf 43432789794827) (lf 123159932829786) (lf 43432789794827) (lf 43432789794827)) (lf 133602810945683) (lf 123709622509769) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 35738222026797) (lf 123709823844512) (lf 3416479)) (node (lf 53328528777233) (lf 127008023109831) (lf 843823) (lf 113260301500446)) (node (lf 783720904639398026) (lf 63227757764691) (lf 1711436585663037500) (lf 15369420854)))) (node (node (node (node (lf 1006706695) (lf 138550948364346) (lf 1006706695) (lf 1006706695)) (lf 3288719375) (lf 6241820755) (lf 3449251)) (node (node (lf 720655664502898824) (lf 16241279077) (lf 720655664502898824) (lf 720655664502898824)) (lf 11437233557518980268054) (lf 120410617757850) (lf 3359063)) (node (lf 120409073868947) (lf 1581243) (lf 128108608643271) (lf 138548129792016)) (node (lf 1400995) (lf 15638012041) (lf 134706483716307) (lf 548899))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 1761367) (lf 3440927)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 123709890978005) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1441187618644951072) (lf 136905372803273) (lf 16107044888)) (node (lf 127005338443943) (lf 6241755211) (lf 139104933028083) (lf 16241279011))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607889) (lf 66526963769431) (lf 3277107)) (node (lf 47830836371463) (lf 33539064487963) (lf 9298167940976811344076) (lf 3342709)) (node (lf 35736342749213) (lf 1876169) (lf 139104396091565) (lf 10469851164)) (node (lf 12416524455) (lf 5302214727) (lf 1693419988130136120) (lf 131953073193006))) (node (node (node (lf 113809185431691) (lf 14630600794) (lf 113809185431691) (lf 113809185431691)) (lf 6863008549520194945170) (lf 136904298930377) (lf 3506497)) (node (lf 50029725442067) (lf 68723570860077) (lf 106993846205060452603936802) (lf 9663873040)) (node (lf 53330676293657) (lf 963883583378350214) (lf 7584194609) (lf 10604027934)) (node (lf 3020251149) (lf 102157552558725185994768402) (lf 139104664527037) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 119859653066816) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 5973385237) (lf 3244303)) (node (node (lf 792721505079361672) (lf 16912449637) (lf 792721505079361672) (lf 792721505079361672)) (lf 1396146124410372118) (lf 68725987057755) (lf 3539287)) (node (lf 8043618172539944263826) (lf 1532087) (lf 127558852821158) (lf 11677319192)) (node (lf 1417379) (lf 58829979639883) (lf 134156727894194) (lf 14362632278))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (lf 91882494582086001678942224) (lf 1540279456911376406) (lf 3195173)) (node (lf 15944596496403) (lf 35737953443865) (lf 139103053766869) (lf 3309929)) (node (lf 1288047087694561294) (lf 12953526433) (lf 9150634525732254580904) (lf 86871887822876)) (node (lf 127005875298439) (lf 5436448781) (lf 139104664576181) (lf 100067235512366))) (node (node (node (lf 918828892453707914) (lf 14362124374) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 66526426882073) (lf 3424567)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 1843297) (lf 3424633)) (node (lf 53328528793625) (lf 125358554317000) (lf 925803) (lf 138548935098396)) (node (lf 15637815465) (lf 13893189774) (lf 136905641238713) (lf 102266795671606))) (node (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 3825639445) (lf 1117015867454554312) (lf 3195205)) (node (lf 50029859659795) (lf 68723839311901) (lf 860261) (lf 100065222246416)) (node (lf 123708011454623) (lf 5436416071) (lf 132507057856689) (lf 131951999451166)) (node (lf 7315267629) (lf 133605092925651) (lf 139104597278908) (lf 12482797626))))) (node (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 133605092909203) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 136354475212896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685090997) (lf 1558296054712582170) (lf 3162439)) (node (lf 120407194837147) (lf 139100906021021) (lf 1941733) (lf 119856431841296)) (node (lf 1008911880453079196) (lf 5436416009) (lf 16175136944) (lf 11678277678))) (node (node (node (lf 11208302727) (lf 12885770304) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 14832804051) (lf 3490073)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 53332555767837) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 1433759) (lf 1908841) (lf 13825064984)) (node (lf 1482925) (lf 120410282221707) (lf 66528306159701) (lf 1876131))) (node (node (node (lf 5033517067) (lf 123159127523406) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 118761685926038) (lf 3162407)) (node (lf 17044108140563) (lf 136901614297257) (lf 139103322218709) (lf 3359091)) (node (lf 10805829775) (lf 680003) (lf 7181459499) (lf 105563585773596)) (node (lf 7046766631) (lf 15906611405) (lf 9150688575524852891828) (lf 117659421818926))) (node (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3506491)) (node (lf 963870385950048390) (lf 846779546229620890) (lf 123709890961569) (lf 3219847)) (node (lf 35736342732825) (lf 127007486189767) (lf 876623) (lf 102265185058846)) (node (lf 58827831894059) (lf 53331750363153) (lf 2072701) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 88520417992841) (lf 1876074) (lf 88520417992841) (lf 88520417992841)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3162451)) (node (lf 120407194820755) (lf 139100905971869) (lf 6913024071) (lf 131951059927056)) (node (lf 417827) (lf 15638012103) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 14564368533) (lf 3522845)) (node (node (lf 14161191059) (lf 16643981418) (lf 14161191059) (lf 14161191059)) (lf 35737953558569) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 132506789404841) (lf 1875992)) (node (lf 1368103) (lf 119860459298954) (lf 112434528969722038816768052) (lf 1335402))) (node (node (node (lf 13624270987) (lf 13825294414) (lf 13624270987) (lf 13624270987)) (lf 106114751733905) (lf 53332287348821) (lf 3326251)) (node (lf 30238650327059) (lf 1116998273120780468) (lf 139103322218653) (lf 3539315)) (node (lf 1318945) (lf 11953940565911115726914) (lf 68726792233005) (lf 123155772080156)) (node (lf 7046897705) (lf 5436465227) (lf 66528305946681) (lf 15369355310))) (node (node (node (lf 43432789794823) (lf 14630559834) (lf 43432789794823) (lf 43432789794823)) (lf 133603213631667) (lf 136904298930391) (lf 3375425)) (node (lf 1269787) (lf 35738222026781) (lf 15101296800) (lf 3441021)) (node (lf 53330676293661) (lf 118211393151111) (lf 647215) (lf 117658348077086)) (node (lf 837764100167843978) (lf 63228026216531) (lf 1711436585662906428) (lf 126456051843126)))) (node (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (lf 3154468903) (lf 7852433491) (lf 3514795)) (node (node (lf 792713258540826760) (lf 16242221170) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828646) (lf 1810525) (lf 3408215)) (node (lf 120409073868939) (lf 1581239) (lf 128108608643239) (lf 10469212184)) (node (lf 1466531) (lf 1044953874296258696) (lf 134706483716275) (lf 13825064995))) (node (node (node (lf 92368641532038) (lf 15033172035) (lf 92368641532038) (lf 92368641532038)) (lf 35737416572945) (lf 1540279456911474758) (lf 3490079)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 123709890977997) (lf 3539297)) (node (lf 1302559) (lf 12953559217) (lf 136905372803241) (lf 16241279000)) (node (lf 127005875314855) (lf 7315497035) (lf 136905641320661) (lf 16643981347))) (node (node (node (lf 42333143965709) (lf 138552290541646) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 53332287348761) (lf 3309875)) (node (lf 47832447049751) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3252619)) (node (lf 53328528793629) (lf 1745101) (lf 132507057627309) (lf 131951865233436)) (node (lf 15637749927) (lf 5302214671) (lf 1693419987324829752) (lf 133052584837166))) (node (node (node (lf 113809185431687) (lf 131956025983066) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 9150593986187843240136) (lf 3522881)) (node (lf 32437539397643) (lf 68723570860061) (lf 126459139874978) (lf 85771570872336)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 7584161873) (lf 15369224222)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 139104127525053) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 7852499029) (lf 3178773)) (node (node (lf 1204243) (lf 16913309820) (lf 1204243) (lf 1204243)) (lf 12416639155) (lf 53332555816989) (lf 3359067)) (node (lf 8043618172539944263818) (lf 1532079) (lf 1044962122311188646) (lf 12214255640)) (node (lf 1482915) (lf 50033081278475) (lf 134156727763122) (lf 14630469667))) (node (node (node (lf 2885787659) (lf 16241279043) (lf 2885787659) (lf 2885787659)) (lf 132503030849709) (lf 1540278906820018198) (lf 3227941)) (node (lf 46731190542357) (lf 66524816023593) (lf 121510733455517) (lf 3244397)) (node (lf 1288046537603203086) (lf 12953460897) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 139104933028053) (lf 102266258800686))) (node (node (node (lf 1171471) (lf 15369683030) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 66526963769429) (lf 3506487)) (node (lf 118208171532423) (lf 12685107379) (lf 53332555800657) (lf 3449251)) (node (lf 35736342749201) (lf 1630279) (lf 925799) (lf 10603487262)) (node (lf 15637881001) (lf 13893157006) (lf 136905574121688) (lf 105565330604086))) (node (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 4094074901) (lf 1794139) (lf 3227973)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 893029) (lf 105562780467216)) (node (lf 123705863938193) (lf 7047028807) (lf 16175169768) (lf 133051511095326)) (node (lf 7315365933) (lf 133605361361107) (lf 139104060407996) (lf 113262180548666))))) (node (node (node (node (node (lf 1335431) (lf 15369453626) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 133605361344659) (lf 3227907)) (node (node (lf 7600842271574581174410) (lf 138553498501216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16443187381) (lf 1558295504352788506) (lf 3211591)) (node (lf 120407060603027) (lf 139101174472885) (lf 2007269) (lf 123154966773776)) (node (lf 1008911880453079184) (lf 7047159881) (lf 132506990739632) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 16443416787) (lf 3522841)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 68725987057741) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 864793395251757214) (lf 108807456308923179341512744) (lf 14362001432)) (node (lf 1876141) (lf 120410416439435) (lf 68727329415253) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 106114751766673) (lf 118761685827734) (lf 3211559)) (node (lf 30238650343447) (lf 136902151184565) (lf 123709890928797) (lf 3391859)) (node (lf 10671579279) (lf 811075) (lf 7181262891) (lf 113260167282716)) (node (lf 3825606697) (lf 14832738445) (lf 9298262528114529304756) (lf 119858445107246))) (node (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3522875)) (node (lf 48932092911641) (lf 1548349) (lf 15101296856) (lf 3375485)) (node (lf 53328528777241) (lf 113812943986823) (lf 876591) (lf 105563719991326)) (node (lf 58827831861259) (lf 62128917192721) (lf 68727329235005) (lf 123157516910646)))) (node (node (node (node (lf 89070240874630) (lf 133053390143546) (lf 89070240874630) (lf 89070240874630)) (lf 3288719403) (lf 1744981) (lf 3326211)) (node (node (lf 97317584773263) (lf 16107044965) (lf 97317584773263) (lf 97317584773263)) (lf 1499191) (lf 120960977617050) (lf 3293523)) (node (lf 120407194820747) (lf 139100905906333) (lf 6913024039) (lf 133050571571216)) (node (lf 811043) (lf 15638143177) (lf 1666395641519685682) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 16443482325) (lf 3359007)) (node (node (lf 10403111059) (lf 16912449642) (lf 10403111059) (lf 10403111059)) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3440993)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 136904835915977) (lf 15435874328)) (node (lf 30239724216359) (lf 1679437) (lf 112434676543674628493180980) (lf 16107044899))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 48934106603545) (lf 3211569)) (node (lf 47830836371475) (lf 1116998273120780456) (lf 139103053717661) (lf 3277173)) (node (lf 18144022470681) (lf 1679561) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 7046766601) (lf 5436465223) (lf 1693419988130267224) (lf 126455514972206))) (node (node (node (lf 43433863667727) (lf 15369715802) (lf 43433863667727) (lf 43433863667727)) (lf 133602945163411) (lf 136903762043081) (lf 3408193)) (node (lf 32437673631771) (lf 68723839311931) (lf 15101264032) (lf 3539325)) (node (lf 35736342700049) (lf 127007486173319) (lf 1974385) (lf 119857371365406)) (node (lf 3288703019) (lf 50033618214931) (lf 1711436585126035516) (lf 12214681654)))) (node (node (node (node (lf 1543626759) (lf 113262583201856) (lf 1543626759) (lf 1543626759)) (lf 3154468879) (lf 6241853525) (lf 3547567)) (node (node (lf 792721505079378060) (lf 16643981413) (lf 792721505079378060) (lf 792721505079378060)) (lf 1396146674501828630) (lf 53332555817045) (lf 3424599)) (node (lf 6862900449933387776138) (lf 1581231) (lf 128108608413863) (lf 10603446296)) (node (lf 1859747) (lf 1663051) (lf 134706483585203) (lf 13825761358))) (node (node (node (lf 109962438189190) (lf 15435874371) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446953) (lf 12617969311018801217558) (lf 3522847)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 139103322218715) (lf 3162467)) (node (lf 1288047087694594070) (lf 12953559201) (lf 132506789159081) (lf 16643981336)) (node (lf 127005875364007) (lf 6241787981) (lf 136905641320629) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 66526426882121) (lf 3359031)) (node (lf 47832446984199) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3375481)) (node (lf 18144022437905) (lf 1876173) (lf 1080994217999302828) (lf 133051376877596)) (node (lf 12416589993) (lf 5302181903) (lf 13872496542763149099064) (lf 136351119769646))) (node (node (node (lf 113810124972175) (lf 136354072559706) (lf 113810124972175) (lf 113810124972175)) (lf 3825639475) (lf 1008925627905638600) (lf 3547567)) (node (lf 50031738724379) (lf 68723839311925) (lf 133056209641634) (lf 86871082516496)) (node (lf 123705863954589) (lf 1035945575462789254) (lf 7584161841) (lf 126454441230366)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 139104597410012) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 12885729344) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 6241820693) (lf 3277077)) (node (node (lf 1812111379) (lf 15435907174) (lf 1812111379) (lf 1812111379)) (lf 101717107957911) (lf 51133398229021) (lf 3391835)) (node (lf 8043618172539877081226) (lf 1532063) (lf 1044962122311188646) (lf 12482723864)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 133605831098546) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 16643981379) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 119311441748167) (lf 3260709)) (node (lf 10182981059645553156114) (lf 66524816023577) (lf 139103053766861) (lf 3309933)) (node (lf 10805829787) (lf 106115557171377) (lf 7315742795) (lf 95667980976156)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 139104933028021) (lf 105564793733166))) (node (node (node (lf 17043571204107) (lf 126458199326806) (lf 17043571204107) (lf 17043571204107)) (lf 32439284424723) (lf 53332287332377) (lf 3522871)) (node (lf 118209782145159) (lf 12685107355) (lf 1585320401323098144) (lf 3506553)) (node (lf 53328528793617) (lf 47834058006599) (lf 925775) (lf 10940039198)) (node (lf 15637749897) (lf 53331750412365) (lf 136905574121656) (lf 12214362166))) (node (node (node (lf 113810124955783) (lf 15033253984) (lf 113810124955783) (lf 113810124955783)) (lf 12416622771) (lf 51133398278171) (lf 3260741)) (node (lf 50029859659787) (lf 139101174472891) (lf 958565) (lf 9664225296)) (node (lf 123708011454621) (lf 4899528713) (lf 132506990739632) (lf 136350046027806)) (node (lf 12684992683) (lf 120410819158163) (lf 1139544861982818492) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa45dc4010881 0x1bf2118c2310472 0x8c611886f9045e 0x22f62ae855f1095) (w 0x22fe45085610f9d 0x22fc2ae856b0fa5 0x2306378862e917f 0x231609b88c38cda)) (q (w 0xcc2463c6f10cd9 0x119439948c99186 0x4da465c8b31102 0x1e41ed48cd8202) (w 0x19d630b8674919f 0x185433948d18666 0x1b6a469c6350666 0x235e33888d58dba))) (q (q (w 0x1aba46cc3330ba2 0x138c36dc6db0dba 0x58427148db8ba6 0x21c4080880891bb) (w 0x238646086aa91bf 0x1aaa471c6f10dad 0x1bc433048e58de2 0x195a473c6ab0cc3)) (q (w 0x119439348e391c6 0x23ae0ea853c91d3 0xd6a476c02907b9 0x185c31b48ef8746) (w 0x23c622d872a8c6f 0x23ce43a849d0ea9 0x58447ac0d51199 0x23e6176875491ef)))) (q (q (q (w 0x228247dc35d07b9 0x4e247ec55b0ac6 0x24060b088ff8202 0x240e0b0815d0e0d) (w 0x24160ca8271001d 0x18e4328c6e30ca1 0xa52132c19904ca 0x145c29d49078562)) (q (w 0xbbc1964909871a 0x56c063813a9217 0x243e13f8272921b 0x7fe0ff82010bf1) (w 0xb54488c6610cd9 0x244e0b082ef065e 0x206c40e84b71059 0x1a9c36a867c922b))) (q (q (w 0x6dc28d4917869a 0x246e2d9859c9233 0x247619888c30275 0x247e37486eb0d59) (w 0x248618c83170ec1 0x1b9a491c79b001d 0x1acc35846198c32 0x196a492c6730d63)) (q (w 0x196e14c86138c26 0x138230cc6190c5d 0x1bac337462f91c2 0x24a619889278dd2) (w 0x1aac495c6f10d39 0x24be30a8664925b 0x18c4331c6eb0cc5 0x24be49786a29263))))) (q (q (q (q (w 0x1b9a3cfc79f001d 0x1ee400749339256 0x1e463c8800e8f73 0x3a3d1c7a3001d) (w 0x1844341478d8f1a 0xf6249ac643069a 0x13141ad493786d6 0xe8424849398992)) (q (w 0x2494198493b897e 0x141c18885f8927b 0x24fe0d381a90a0a 0x46e08e80090235) (w 0x4761ad87a5001d 0x174a3d2c6f10cad 0x1e94336494191ae 0xb5a4a2c2991287))) (q (q (w 0x185432e494784ae 0x252e31a82991293 0x253628285070bed 0x18cc34bc6dd0d2d) (w 0x1a4a4a8c43b129f 0x254e36b86938de2 0x3a4aac6130c65 0xac443347898f12)) (q (w 0xd6a4abc8190fc6 0x114c3fa4959897e 0x1aaa4adc7e70fc6 0x1bac374495d8d26) (w 0x185630a86348dd3 0x1f9c40e82b11109 0x99c30586528c6b 0x1e6c0d5460b8c7e)))) (q (q (q (w 0x19e41a6479b90ba 0x141428385f892bf 0x258e2af876a92c3 0x15ac29349658ef6) (w 0x157c40b49678ac2 0x664308864292d3 0xd3413d86830c23 0x190e2d985e084f7)) (q (w 0x166a4b5c5510af9 0x1bac34f496d8b66 0xf724b8c69512df 0xd8c1ee497386d6) (w 0x25de2d985dc92eb 0x25e6431852910bd 0x14824bdc5510b05 0x25fe0d9897d8a5a))) (q (q (w 0xf741ec804d0109 0xf641df835a9303 0x254409d498389da 0x261e3b087c5130b) (w 0x1de24c4c3a70919 0x21c24c5c77b0ab6 0x1de24c6c8a307da 0x1d6a4c7c76b0aca)) (q (w 0x1d424c8c2ef05da 0x1f624c9c80905da 0x22ba4cac73f05f6 0x205a4cbc75305f6) (w 0x266e3df89998ada 0x3a4cec8d30275 0x1e5c00747858f0a 0x140428385988f2f)))))) (q (q (q (q (q (w 0x7440ea8584933f 0x158c2ae88a89343 0x1ddc07787509347 0x141c2ef49a59012) (w 0xe3c2c249a78a06 0x22a42b387d29353 0x15842ad87d09357 0x1f5a4d5c9ab135b)) (q (w 0x21fa4d7c7c508a6 0x26ce3e489b18ace 0xb624dac36f07b9 0xb324dbc2f503ca) (w 0x1b220d0c2cf0342 0x1bc436242cd8dba 0x1b160eb8254859f 0x17b4364c927065d))) (q (q (w 0x26e637586588de3 0x1b624ddc5050ab1 0x19b419749bd8dd2 0x27063718600937f) (w 0x270e0cc80010c72 0x174a4e2c5250ba1 0x11942e949c78b4a 0x1b1e37586c69393)) (q (w 0xcc24e5c2270b05 0xac441249cd8cda 0xabc39349cf915a 0x180c300800093a3) (w 0x180e01883dc8c03 0x274e14c88e30ba9 0x275615782b10e6d 0xcbc4ebc91105b1)))) (q (q (q (w 0x20440f287d693b3 0x1eec15887be93b7 0x185e30b866693bb 0x1b9a333c2b51391) (w 0xac419949c98cc2 0x168417385fa93bf 0x278e158876693c3 0x171225dc4bb12b1)) (q (w 0x250c14b49598856 0x12542d085fa93cb 0x17f414585f693cf 0x27ae13082d693d3) (w 0x15f24f6c4270815 0x15242be49ef8a56 0x27ce113858493e3 0x1a324fac42f0bf9))) (q (q (w 0x27de33c868d8dc6 0x27e603f80830f09 0x8c43e9822d0e19 0x27f615a882a93f7) (w 0xd6a4ffc36507b9 0x1124222836308ce 0x280e20084929403 0xd6a502c04907b5)) (q (w 0xbd43a24a07896a 0xbc01984489413 0x2836214835a9417 0xf62507c08307b5) (w 0xe2c2224a1186c6 0x28561df848e9427 0x14ea50bc3a106b5 0x28662be858303b6))))) (q (q (q (q (w 0x286e233846b06b5 0x112250ec2030621 0x5dc2764a1f86da 0xd6c214848e9443) (w 0x2896239835a9447 0x272a4dcc9b90d3d 0x10941ad4a278a92 0x178c14385c69453)) (q (w 0x12cc50345c78bba 0x28b622d85d29457 0x14e2517c27f0595 0x14e62ee85e103ba) (w 0x3a518c14907b9 0x270433c47198e32 0x270a33cc34d0002 0x13ba4e0c25904be))) (q (q (w 0x28ce1a7835508f2 0x17da49ac9350331 0xabc38d4a358856 0x140427a4a378f76) (w 0x28e61c5837289eb 0x138a49ec93d09bd 0x10042224a3b87ce 0x28fe2178598947b)) (q (w 0x1782520c4b70bf5 0x11220eec5dd03ba 0x17ec3ec4a139426 0x182e30581989487) (w 0x137a522c94f0871 0x292609b8a4791c2 0x4da50aca150925 0x1bac3184a4b8192)))) (q (q (q (w 0xb5c4988138949b 0x13b2527c2ef02ba 0x26e414b4a518302 0x26e61f682610906) (w 0xe661cc839d0cf1 0x11121cec93105b1 0x13c1d54a5388da 0x4ea52ac48f091a)) (q (w 0xcba52bc29712aa 0x25041974a5985f6 0x15661e285589283 0x296e29285a10b9d) (w 0x138a52ec5290b09 0x1a7a4aec43b12ba 0x1214466869f949a 0x14942c24a4d8202))) (q (q (w 0x29862ea8a5f844e 0x2892531c2bf0666 0x81c2ac4a2588e2 0x138a2acc5850afa) (w 0x3bc09b4a6591c2 0x32422a895094cf 0x54438a4a699496 0x8c01b4a6b8de6)) (q (w 0x1122536c09b012e 0x126c2424a6f86d6 0xf74015898094e3 0x29d60278a0494e7) (w 0x120c496c92d09bd 0x183c335868a94ef 0xf7253cc001073e 0x252434c4a7b80ee))))))) (q (q (q (q (q (q (w 0xa5a53ec2971293 0x29fe09b895592aa 0x2a0621c894f0275 0x4da532ca65026d) (w 0x146a4a8c0d512a2 0x138a541c1b50a5a 0x5c438d4a8587c2 0x1cfa544c6f9150f)) (q (w 0xc1439f4a8b82aa 0x126c24e87d9151b 0x1c6a521c49b1486 0x12545214a8f8192) (w 0x2a46232871a9487 0x1c6a341c6830699 0x195a549c7bf02e6 0x249c2f7465791ca))) (q (q (w 0x249e49087be91cb 0x1efc54ac2ef0f79 0x1eec15a871a952f 0x2a6e22a871a9533) (w 0x1d8234cc6b30d31 0x19d452c4a9d863e 0x19dc32f4a9f8d6a 0x2a8653187be8cbf)) (q (w 0x2a8e22080310889 0x2a961ed802d07b1 0x1d84490831f152d 0xc6c18a8a96954f) (w 0x2aa60a684ec952f 0xdd655183750881 0x2aae37c80770ec1 0x2ab61ec8aa506ed)))) (q (q (q (w 0x2abe27088e10271 0x139a558c3150f7d 0x112c2734ab388da 0x2ade06a8136956b) (w 0x1c6a55cc3c509cd 0x1aa43684abb857e 0x2af61a685af0d02 0x1abc55fc6970871)) (q (w 0x146c0e985e29583 0x6d428d4ac38a62 0x157c3e14ac58a62 0x19f633e834c958f) (w 0x146428d803306e5 0x2b261b7852286e7 0x23ae28c88eb0a45 0xf72565c5290bb9))) (q (q (w 0x16cc2fb4acd8056 0x2b462d085ec959f 0x9a62db82690b39 0x1102569c1010909) (w 0x1a041a64ad588f6 0x167c14185c88d03 0x27741974ad78b32 0x56c0b9892695b3)) (q (w 0x2b6e2368374924f 0x2aae0b081751555 0x4040788a8d0f79 0x27de4fb834c951b) (w 0x1be256ec3310f7d 0x5840af87bf04a6 0x1a8e35986a295bf 0x1ef2570c1150925))))) (q (q (q (q (w 0x231c34e4a9d953a 0x231e06a82968d3b 0x1efa571ca19117d 0x3dc54e4ad995b2) (w 0x12c1ed4a9d81e2 0x2b96493871a8097 0x40426f88e705ad 0x2a7c26f48e782c2)) (q (w 0x2b9e55d87be953f 0x1f62574c4c50bed 0x125424d8aeb8bee 0x2bbe06a87ba95db) (w 0x2bc6276842909dd 0x1efa579c9390bed 0xdac2204a4f949e 0x2bde294857c95eb))) (q (q (w 0x139a57cc0650271 0x65c27a4afb8846 0x6f60c881bc89eb 0x13da2e2c5070b89) (w 0x64c0f644f7832e 0x7ae0c981ea83db 0x24220dfc191037d 0x141c2e149098a06)) (q (w 0x9ce0ca82728b87 0x155a2e4c5070b91 0x140c29e45578a0a 0x14ee281853a8a7b) (w 0x27ea487c195121d 0x1ec4fc49fb8652 0x2566283895893f3 0x149a0f4c18b03d1)))) (q (q (q (w 0x13fc2d7452789f6 0xe7e1a1839e8b5f 0x16b22d8c4ff0b61 0x63413345ad89fe) (w 0x153e27e854e84cf 0xfca1fbc34507ed 0xd141fa43f3868a 0x6c60c481b087eb)) (q (w 0x13ca1b0c34106c1 0x13ec4b344f3831e 0x9960c6826492cf 0xe6253cc34314f1) (w 0xd3c4c143998686 0x183630680009307 0x2307c60f0001 0x181c00046058c0a))) (q (q (w 0x630480008c0f 0x662304c6390331 0x18f40cc46398c76 0x18f631f81988c77) (w 0xd320ccc6410331 0x19fc1a6463f8cf6 0x18ae375862a869b 0x1892311c6dd0c45)) (q (w 0x19dc31346258d66 0x18b633b862c8c4f 0x1a12320c6e30d6d 0x1b8c32246778dc6) (w 0x181637286048c8b 0x18fa31cc6e50c71 0x1b54303463f8dca 0x18ee36a863a8c0f)))))) (q (q (q (q (q (w 0x233dc6d50cf9 0x1b0c31e40018d86 0xd36361834c8c7b 0x183233ec6a90d1d) (w 0x1aa4340460d8d52 0x1936335864c8cff 0x3a307c66b0c1d 0x67400741918322)) (q (w 0x65e0cb800e833b 0x3a0c9c193001d 0x66c0074195832a 0x19ae3af800e8337) (w 0x3a340c7a9001d 0x1cf400746858f62 0x1aa63db800e8d1f 0x6aa007c7ad001d))) (q (q (w 0x2c0d54007800e 0x3600681aa8017 0x6ae27c834709e5 0x2422279c50109ed) (w 0x56c53444f783aa 0x1ade1ab89828d67 0xb5a361c35d07b1 0x14ec2c246d58cc6)) (q (w 0x67e4dd8207033e 0x166229dc29f121d 0x158c3e746dd89ea 0x1f42372c7d10dc7) (w 0x1c0ca46eb8ac6 0x404525473d8016 0x5340bb871b0ec2 0x1ea6176832e8ebf)))) (q (q (q (w 0x1eb620480b90b35 0x28623d8c3c50b05 0x1a7c09c47b78aa2 0x195630686549213) (w 0x10e24c1c2ef05ad 0x2ab2534c5d312a6 0x1b543184afd8742 0x2bfe0788ab68dab)) (q (w 0x167a51fc425147d 0x121a580c59b084e 0x4e43b04b0392e2 0x2c1e02683ac960b) (w 0x144c584c3dd07b2 0x1f0c4d585591617 0x2c363e887cd0aca 0x28fa587c5650f85))) (q (q (w 0x2c3625984c5161a 0x26ea588c5650fa1 0x2c4e2be8585040e 0x17944d58b0b9616) (w 0x230c3af4b1588fa 0x1efc18882bf065e 0x1ef4276814d066e 0xb9c16e820b0502)) (q (w 0x2c543ec8ae90bf6 0x28943e2871b0fae 0xd6c58684e708ce 0x167458887c30f9a) (w 0x5fc527475f8dca 0x1d43b081170df2 0x13b41ee813f00ba 0x45a527c7bd01da))))) (q (q (q (q (w 0x9cc27683230252 0x293c3ec85fb0502 0xb8c05a819506de 0x1d7c3e3848f1312) (w 0xd6c586859d04ae 0x1b9458887c30f9a 0x293e21584e68ebf 0x1f341ad8b0d0ebe)) (q (w 0x293c2cc475f8dca 0x1f341ad8b0d0ebe 0x82c2ab475f8dca 0x2ba65748a4f8bf6) (w 0xd6c5868afb0ebd 0x183a3afc6e50f9a 0x2bee09d80d3019e 0x1212586c2f90c21))) (q (q (w 0x128407b85ef1266 0x16d45654b1585ea 0xbbc15f832e962f 0x2c6e22d8a629633) (w 0x15f4294851315ad 0x25bc24183e91356 0x2a743b081390c62 0xf6439f805d028a)) (q (w 0xf141df84cb07b6 0x13bc273814d092a 0x2c762f283550f9a 0x1f0a58fc8e50661) (w 0x1d7c3728b11163a 0x2c861aa8478963b 0x5f42764b238ebe 0x2a52593c4cb164b)))) (q (q (q (w 0x235c2ea4a958636 0x89c2928b298666 0x1f0a595c5830afa 0x26742b2805d07b6) (w 0x2cb638d80c9146e 0x1ef417788c91199 0x1c6c0648b2d0636 0x5141ed8b0e9193)) (q (w 0xcf43df88c90ec2 0xf0411384ed029a 0x14a42be85850ab2 0x1f443e687c51646) (w 0x5163af86e50bca 0xf0435b833d0b05 0x15943e1893706d6 0x53459548c986aa))) (q (q (w 0x24dc1b583c10d6e 0x1efc15f85650f86 0x11b43eb871b1192 0x1b9422587d1028a) (w 0x1d7c1aa8b1d1356 0x340038784828b 0xfa42ce48c98016 0x1482591c257163b)) (q (w 0xd74597c525035a 0x11e426484e69663 0x5143ec875f06aa 0x2b3c2a889aa9667) (w 0x1f642648b33166b 0x17f2599c75f028a 0x2c3c49b83c1066e 0x175a19bc4c909da)))))))) (q (q (q (q (q (q (q (w 0xb9c292832f11ae 0x2bcc2fe857d0b42 0x1efc15f89ab0aa2 0x112c0a6871b066e) (w 0x1f343eb84e709da 0x1f6426486e50fa2 0x2acc599875f028a 0x5143ec84c91666)) (q (w 0x3c452541458ebe 0x5fc38d873f066f 0x296c2be45d7829a 0x27264e482d894b7) (w 0x2c7a599c5290ab1 0x15f42c28549044e 0x116c55f4b378a52 0xc545774abf8c66))) (q (q (w 0xe845874aef9242 0x1f4423c8401091a 0x2c3e25a84e706aa 0x17f4296820304a9) (w 0x2ce62a8857d0b06 0x1d7c0a28b0f0f8d 0xbbc08587bc961f 0x2cee52c832f0e7e)) (q (w 0x161259ec3a107b5 0x13b44d58529067a 0x107449a433d896a 0xb642f785eb03c6) (w 0x1f0c3de835f05de 0xadc15d831b07b2 0x19b421b8b3b06ba 0x230433186e90d2e)))) (q (q (q (w 0x32452586310c66 0x3b43c187c10f96 0x2cb4246849107d2 0xf04248813f0ec2) (w 0x16142be82270a92 0x112c38d89ab0a52 0x1efc27684e7029a 0x1f6425a83af067a)) (q (w 0x12d4559413f8fa2 0x1f1459a813e8577 0x1f1c25a8b0f0576 0x4fe3af86e5028a) (w 0x2c5a0a2c3710891 0x24cc24142bb88e2 0x120c4b88438867b 0xd7e1f6845b0192))) (q (q (w 0x152409b86190bd1 0xdd450080c31432 0x1c6c078835f0f8a 0x168c212817b0ec2) (w 0x13bc0a6813f0faa 0x13143ec84c70e7e 0x22fc24a84b30f8e 0x1f341ad84290fae)) (q (w 0x186654e8482886f 0x1bbc33a8ae7065d 0x10dc3df89950bda 0x53409f87d50b46) (w 0x13143ec84c709de 0xd6c21487d7092a 0x2bd456344378f9a 0x32c534475f8f8a))))) (q (q (q (q (w 0x2a9c2eb87be94d3 0x18dc37385ed05f6 0xfb424186a51256 0x2c443e14ac7953a) (w 0x13bc56387c515ea 0x1f5c2d184370f8e 0x1f642128429092a 0x12cc263873f098a)) (q (w 0x4fc3ea87cd06b6 0x10bc2148538886f 0x14e621b87cd06b6 0x2a7418989b90f79) (w 0xb0c38d87bb0196 0x17ba4dcc2a7092a 0x19d4373832d0ae6 0x2a7424186a51256))) (q (q (w 0xfb44dc87bf132a 0xa9c39f87d9092a 0x1a74241475f8ebe 0xcec3df8a9d14b2) (w 0x14e43af85e09373 0x10bc21284c50852 0xd6c25987c7098e 0x10dc09f87d50f9a)) (q (w 0x5344dc45398fa6 0x1d7e1f682a709de 0x1efc3b088c514b1 0x53454e833b0286) (w 0x2b6c50084ef0186 0x1784153875f0f8a 0x109424a813f0faa 0x13143ec84b30f8e)))) (q (q (q (w 0x14e456584c70e7e 0x1f341ad842f0852 0xb244644437886e 0x120a29cc7cd058e) (w 0x3c4525875f8d3e 0x5340bd87610e36 0x3dc19e85ec9373 0xddc1ee433d85ea)) (q (w 0xeb4500c04d0006 0x230c1974a9d955a 0x2b6e21b84e6958f 0x29fa55dcabb0665) (w 0x24a42f64ae784c2 0x24a62d184a105f6 0x2afa182c3050bf5 0xfb42eb8abf8192))) (q (q (w 0x175e38d817b0ec2 0x29f2587c02b0321 0x10dc2764b1784c2 0x29a615a8a68965b) (w 0x29a44a08a950f75 0x174a54ac2bf0b46 0x19d436b832f13c2 0x1afa4f0c69b0d26)) (q (w 0x149a35fc54f0cfe 0xeb259ac6390d72 0xf641ee876100f6 0x10d421c835d0192) (w 0x1f0c54a87d913c2 0x175c3df82bf1622 0x119c3e2871b07da 0x2cb40a68adb0896)))))) (q (q (q (q (q (w 0x10dc3e6835b08fa 0x175e09f87d50fae 0x23ea54ac04d0f09 0x2cee21d8b2d80ba) (w 0x122c53a8aa50f09 0xa5c2c585d28917 0x10e43dd8a99167f 0x184c34b88d5062a)) (q (w 0x1d840648a4b0c66 0x298a54cc14d02f6 0x18cc46088d50cda 0x2d0e4da87849683) (w 0x292c3b0810d13f2 0x1efc2b187cf1682 0x13b43e8814d1532 0x3b402789ab14aa))) (q (q (w 0x1f14246848f0e36 0x2b6c22584670846 0x1f341ad85d70f8e 0x4fc3ea87d7086e) (w 0xcf6250833c809f 0x43e087810d0f09 0x1f341ad847115b5 0x1a241b0404f809e)) (q (w 0x175e52785f6886f 0x3b42474a4f8b7a 0x2b6e29483729533 0x2d1615385a10bc1) (w 0x2d1e07884a10905 0x2bae2d085a315d5 0x5fc3df82311575 0xa2c2e24231829a)))) (q (q (q (w 0x8c60be82309577 0x15f2016c02d0891 0x23542e78b498a4a 0x17f25a5c4810d42) (w 0x2d2a55dc5f71576 0x1f344644b4b872e 0x2324296857c9193 0x2bb42fe85bb061e)) (q (w 0x127439f84950aa2 0x2d360b6893c95db 0x80c46483070f7e 0x160c39f852d044e) (w 0x17e426882e70afa 0xfd25a7c5510bee 0x73429343f593ee 0x1ef413087ba839b))) (q (q (w 0x13441ad49f78646 0x1cfc2fe8b51899e 0x2a363e680f1151a 0x28d25a9c35508f5) (w 0x249c26f4a358852 0x2d5e51a8aba96ab 0x10325acc173065d 0x2d6e22384410166)) (q (w 0x146235ec6bd0a9d 0x2d7e1b48b5d8a56 0x27c25b0ca910fad 0x2d8e2e785e90a4a) (w 0x2d961a8836916b5 0x15f2550caa10e35 0x94c2c24b67871a 0x2dae1fd859896d3))))) (q (q (q (q (w 0x2daa5b6c1b50a41 0x16ec2cd4b6b8b72 0xd3c2958b1296df 0x10ec05283f696e3) (w 0x7342e94b73886a 0x73631f86b90b9e 0x12be33d86a7095d 0x137a35ccadf0b05)) (q (w 0x148256fc5ed123e 0xda42958a130546 0x2dde32481b096eb 0x2de6291838d0a35) (w 0x2d32560cac109bd 0x2b9426f4b4d85da 0x2df61b8844696f7 0x4da5a9c34f16a5))) (q (q (w 0x95c14b4b7f8c5e 0x2e0e2f8857c9703 0x2e1624880b70815 0x1efc3b081530661) (w 0x251a5c3c3150646 0x2e26247859d01da 0x6f25c5c0c90875 0x286c2734b8d9342)) (q (w 0x2e461f4858e971f 0x2d8e37488d516c5 0x2aea30cc96f0c31 0xeac2484b938aa2) (w 0x29542058009016e 0x130425e835a8757 0x18ec32581e8897b 0xc8c0198b8c8983)))) (q (q (q (w 0x192e29485190a36 0x138448fc91f0bdd 0x2e5601981bc971b 0x27da5cbc5510bed) (w 0x2e5428c49f7863e 0x3643c24b958a36 0x178c1508b949733 0xd6a5cdc51b1586)) (q (w 0x1462234c46f08d2 0x37c5be4b9d8a5e 0x14641c5837296fb 0x2b2c21785c686e7) (w 0x14cc2e34b9f8a52 0x2d1419745c786a2 0x12325a2c2ef0bda 0xbbc1974b85970a))) (q (q (w 0x123a5d1c7bf1743 0xbbc1984ba5820e 0x2ea62948b9a974f 0x2eae2df82c10bbd) (w 0x16fc5d6c3010bf5 0x191e32381b0975f 0x16125d8c4b709cd 0xc3c2fe4bb383ae)) (q (w 0x14e629c8a92976b 0x2a4e1a88355009d 0x2322559c3bf1565 0x1d825dbc30d061e) (w 0x2edc2fd4a8d951a 0x2ee624a849d0e7e 0x167a35cc6b909bd 0x92c2c34bbb880e))))))) (q (q (q (q (q (q (w 0x2cde1778b36977b 0x23225dfc20b0bf5 0x31c09b4bc18aaa 0xf141e0848c9787) (w 0x2f1e25f8ace978b 0x11da5e4c42308ed 0x11a25e5c34f06aa 0x11a45e38401178a)) (q (w 0x1b9c4f885e8978f 0xfa41ba49f18936 0x2f3e2a985f8979b 0x2f461ad8551159d) (w 0x1b0a3d6c7ad0b31 0x10d42408bd3872e 0x2dea5eac6931256 0x112c5bdcbd50d56))) (q (q (w 0x26ac29487ce97af 0x2c125ecc7d10ac6 0xfa424980ed028e 0x1aac31b8693086a) (w 0x2f6e02e84df0d6a 0xf641ed835d15ca 0x1f142258b110f86 0x2f7e1b5851897bb)) (q (w 0x15f458985550a71 0x27c426f85a10bbe 0x10d434b86930d5e 0x2f7229cc7d907da) (w 0x1f1c2be8b130782 0x1f54225835d0a72 0x2c443e18bdf0f8a 0x158c3e784f30a32)))) (q (q (q (w 0x1f245ec89ab0fa2 0xf641c58aac8a73 0x2f644b589aa93e3 0x25ae29c87cd08d2) (w 0x25ac3e283ed17ad 0x1f543e48b110f86 0x1744fc8b0492d7 0x1ad431b83dd17af)) (q (w 0x249c201843f09be 0x24ec38d848d01da 0x1f3423484bf0742 0x2f762258b110f86) (w 0x1d825f0c3a11709 0x1464325835d1716 0x2f644d585630f9e 0x1a4c3e287d109e6))) (q (q (w 0x112c49384df0d56 0x25ac3e38bdd0e36 0xd8229cc5390f92 0x183c53c86890696) (w 0x120c00f80430146 0x10e21c84350902 0x124c076810f1609 0xd7402e843507d2)) (q (w 0x28e1ec83db154a 0x24d21a5cb990ec1 0x18e4327496b8386 0x23b4223423b8476) (w 0x2c4c45f464f86da 0x1d40398784960b 0x2d5622a8b549733 0x2e62150c2a10379))))) (q (q (q (q (w 0xf6c5c2848d07fe 0x293e527835a97bb 0x293c5f1c35517c1 0x2e6c29785290976) (w 0x2f645cd4be589e6 0x14e6372853909e6 0x24dc3278a9507b9 0x4ec3b04a9586d6)) (q (w 0x2c7e4ca8b1e9737 0xd2a5f3c4bd0921 0xd2e06180290276 0x10e421a801f06c1) (w 0x2a54059844697d3 0x2e6a54acaf506d6 0x52602e80c30292 0x1aba021c3ed0085))) (q (q (w 0x137c5b1c6ad16c6 0x2fae49b88be9737 0x2f7449084bd1515 0x2a1c55586f90f7e) (w 0xf6c1ae836517b6 0x2c443e187cd07b2 0x15dc1994a8b8f8a 0x2dc24545778baa)) (q (w 0xfa45758b4a8917 0xd541e083bf15aa 0xe3c02688eb075a 0x2a5449b83dd0896) (w 0x1f5429c87d70f9a 0x1f0c2798bdf06d6 0x29ba5edc7c71622 0x1e140de83f901b6)))) (q (q (q (w 0xe841d3802b06b6 0x2a5449b83dd071e 0x2f760ea836b0f9a 0xdac5ef852317b6) (w 0x2f6e58887c309e6 0xfb45888b7b0f85 0x1f145458b7b8f8e 0x2ac40de4a8b8faa)) (q (w 0xf740ea802b1556 0x2a82558c5230a32 0x1abc18a867511aa 0xac26f81bd0d6a) (w 0x14641ee8ab103aa 0x2a8658887c30a46 0x17b42a486b9154d 0x173c36c86e90bd2))) (q (q (w 0x2c4c2d1852516c6 0xec4e146b98fb2 0xcbc0e3825d03f2 0xbb45a682d7024e) (w 0x4e457780d30f7e 0x18dc3168617026e 0x55426f86b50cea 0x43439f87bd0ec2)) (q (w 0x123c07681070226 0x2741ff86b90976 0xdbc1b2878506b6 0xe841d389ab1542) (w 0x1f043e587cd1516 0x2dec58887c30f06 0x26bc3ea84f30f8a 0x14e43eb87c917b6)))))) (q (q (q (q (q (w 0x97636d84de8077 0x232201dc03b0dc9 0x135229cc309060e 0x35409d462d86a2) (w 0x1b6e1f68bd48d73 0x992545c5450b21 0xac0de4aa184ee 0x19fc36885ac9563)) (q (w 0x2dee1df8a0c8b5b 0x27744838b2f0ba9 0x1efc12b826d0f76 0x2f6e05a848e965f) (w 0x16d42cc4bed8b3a 0x2fc61e0857c97df 0x1b945f9c529126e 0x2c443e187cd08d2))) (q (q (w 0x11dc1aa8b1297eb 0x26ac2948bf516e2 0x14cc5894bf58dca 0x10142224bf786b6) (w 0x16dc0eb8bc097f3 0x178c2be85851626 0x1f4437185291596 0x1f5c4d5803b17ea)) (q (w 0xcd449e87be9783 0x160c2fc822705ce 0x11a438d8551124e 0x1eb219ac44b0f9a) (w 0xd545a78afd09ea 0x234435a4b4f869e 0x249c5aa87bf11a3 0x89c38d82a70672)))) (q (q (q (w 0xce629989a90bbe 0x14a45aacbb30bbd 0x154c14084f51192 0x28d42fd859d0b32) (w 0x2d3c1ad84290846 0x16cc19a844b0f9a 0x16cc19a87c50672 0x177219acb110f86)) (q (w 0x2f0419a85b317b2 0x26ac01d87c90fae 0xcd42e58b52866b 0x24dc58383dc8673) (w 0xd2c5374a3586d6 0x1740268a350802 0x1b941b5893707ba 0x249c26f86b50c6e))) (q (q (w 0xec3e483390e36 0xce62258b110f86 0xd2e1a7835508e9 0xccc30281c30c8d) (w 0x277401c80d7120e 0x1f0418d89050f76 0xe63df82570f06 0x2c443e1847d1615)) (q (w 0x2d45eb8b428c0b 0x1f1c4c4848f01da 0x108c2cc859d0c0a 0x2c443e1842b0852) (w 0x191e5b884748c0b 0xd2c4d5803b0c0a 0x18dc19a85cb0672 0x112c3e484df0d6a))))) (q (q (q (q (w 0x2f6c5cc46058dca 0x166428983dd1612 0x10ac21484230b3a 0x2c4c54386f90c8e) (w 0x2a22323c34b0f92 0xf7455587bf16d2 0x1b7237cc38b071e 0x1be423a842b0846)) (q (w 0x2c443e186050c8e 0x172c4d5803b0f92 0x2cba19cc339066a 0x2bbc46646058626) (w 0x239c3b046479242 0x1efc4ee82ef0646 0x2adc3dd46dd8c8e 0x2e240768a97154e))) (q (q (w 0x1b745d146f9891e 0x95c37c87c70c8e 0x231c3b046478b3a 0xc4c18f87bb13ba) (w 0x95c32387bd04da 0x150416a426d8b3a 0x1b92323c2ef0bde 0x1b7658887c3152a)) (q (w 0x9ca0cfc3c1033d 0x2bbc09d46f98502 0x1ef432387bf1242 0x16842ce82570c0a) (w 0x185c32f863716c6 0x235435686e90d6a 0x1f0c1ee805d0d5e 0xbbc2f646059622)))) (q (q (q (w 0x1f6430287d08c8f 0x144c2ac460589be 0x2d8c2d0859904da 0x18dc33a87d90f9a) (w 0x137c35a86170cbe 0x285c051426d8c0a 0xfa45ea87c707fa 0x1aac31b869304da)) (q (w 0x1f0c3e684df0d6a 0x2fc4589426d9622 0x1f14572826c8c0b 0x2862136c5cb135e) (w 0x9b4556819f833e 0x172c58887c30f9a 0x239e59d813a84db 0x1b92493c92115de))) (q (q (w 0x1b7413689dd96e2 0x121434f813c84db 0xce413646dd8202 0xcd44d5803b0f92) (w 0x2f5c2a88a8c84db 0x10141ad87c713f2 0x52422483fb0802 0x2a4426f86b50c6e)) (q (w 0x2c443e187cd07ba 0x13d45b5835a8673 0xce41b58a190aa2 0x172c58887c30f9a) (w 0x154452d8b4e8673 0x172c4d78b110f86 0x3b405a8bd694b7 0xff425d848f0b3a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c2dc83dd1612 0x133c2fd4a878f9a 0xcc45a682e70e7e 0x161401c82270f7a) (w 0x13d4289850906de 0xfa405285990b3a 0x2a1c1ae84350876 0x1efc52d835b0b72)) (q (w 0x2c443e187cd124e 0x197c31b86750f8a 0x235435586930d6a 0xce44d784df0d5e) (w 0x2c2201ccae50b96 0x18dc0a48a130802 0xf7454884df0d6a 0x1f0c01c834f06c6))) (q (q (w 0x9ac2ce40a59622 0xac46487850b76 0x15f429085531342 0x13437181498a56) (w 0x2c443e183dd07b2 0x158c21b43398fa2 0xc6c3de80fd15f6 0x7c3b080d50f76)) (q (w 0x10d421c89f917ae 0x2c2419c83e9080e 0x1f041ee805d0fa2 0x1a4c1bc834f0f06) (w 0x137c35a86370d56 0x1f142e589af0072 0x7e58887c3014a 0xe400f83650dc9)))) (q (q (q (w 0x9b45728b110f86 0xec3e489ab066a 0xe61df8a28803f 0xee17382ff15b1) (w 0x1aac349892b0085 0x14a45ef404389be 0x17459e8b12814b 0xd745478433130e)) (q (w 0x2f74291426d8a32 0x1b8c1b582ff97be 0x1f2400f849b0f8e 0x1f0c3e287d10fb2) (w 0x14a413643359622 0x732136c4f3026a 0x138c0e6c5cf0706 0x123a19cc6ab0dae))) (q (q (w 0x4e43c280ed07fe 0x14ac02e802b06b6 0x1f3428c83dd0a46 0x1e141f48ba4886f) (w 0x10dc1ae836f086a 0x125405183a70742 0x126c3e384ab0e7e 0x1a4c4608b110f86)) (q (w 0x15bc28485a30672 0x1f2400f84a3094e 0x9b43eb87cb0f82 0x1f2400f849b0f8e) (w 0x13cc19a8b110f86 0x1b8c3ea89ab0fb2 0x2ea437140a38fa2 0x10cc051844b135e))))) (q (q (q (q (w 0x26ac3e884f3066a 0x27e44ba40a38f92 0x1f341fc840306b6 0x41424883a1091e) (w 0x12ac39f80a30ec2 0x1f1c58887c3092a 0x1f2400f87d90936 0xb3c4fb858e84db)) (q (w 0x192c3eb85a30672 0x13cc3e087cb0a12 0x123c1f489ab0ade 0x1d843e38495020a) (w 0x12ac39f87d50146 0x7c24d84a3094e 0x26aa082c7c90fb2 0x1f3c08289af0c96))) (q (q (w 0x1d84279826d0dd6 0x287a051c7c90146 0x41c3c2836d11da 0x12542008989091e) (w 0x2c443e184ab0e7e 0x1f6424d87c70146 0x2b22082c7c9003e 0x101c5d2426d8376)) (q (w 0x6ec1b78520866b 0x14ac56685208c97 0xff43c2835b06de 0x124424783a70742) (w 0x179c5c446eb8f9a 0x14a43eb83390b42 0x18c446085210cc6 0xf742458bd70056)))) (q (q (q (w 0x15bc28487c10f96 0xdbc08587bd01da 0x26ac37581090f0a 0x28c19a84a3094e) (w 0x126c3e384ab0e7e 0x7c24a87c90fb2 0x2a6c3728b110f86 0x28e3e481050f8a)) (q (w 0xa453784230819 0x2a541ee804d0f0a 0x2bd2082c36b126e 0x23b61b584470166) (w 0x2b524bac1d10a41 0xf0c1aa8131015a 0xdac49b8a35020a 0x2945af81d5176e))) (q (q (w 0x26ac27985230a32 0x127439f80a3092a 0xdac3e4801f0f8e 0x2963e28b110f86) (w 0x2b605b80af14dd 0x1f0c3e280a5020a 0x23aa052c6e51622 0x2fa2082c519071e)) (q (w 0x2b7233bc95f0cee 0x1b2a4fbc2e70616 0x2eac0de49f98d32 0x15f40e882071192) (w 0x146428d836f0b0a 0xd545c94a5b8a52 0x27dc29689f2950f 0xce42d085fb1772)))))) (q (q (q (q (q (w 0x10d434d86930cea 0x1f2c5438b0906ba 0x127439f84950f82 0x26ac52d87d70ade) (w 0x7c24c84970a12 0x1f543e383ed09e6 0x1f0c3e480a3014a 0x154c4644a899622)) (q (w 0x2ee41ad85fd0b82 0x1f34296852b176e 0x2a3624e873f092a 0x2a6c3e88a890dc5) (w 0xbfa052c7c9014a 0x1f0c052836b09e6 0xd945ce42ff9622 0xdbc4d082a09513))) (q (q (w 0x16f428c851b0bbe 0x2a24527835b0a52 0xce42c582d68543 0x230417684a90cc6) (w 0x1efc3de873f0c62 0xc5418d81070272 0x51c0de87850ec2 0x1f043e5805d0056)) (q (w 0x1f141f585090f92 0x3b44c487d505fe 0xe8415087d7091e 0x7c24a83e9091a) (w 0x28c4d5856f0f9a 0x146429181d5014a 0xf742798b110f86 0x270a547cb110f86)))) (q (q (q (w 0x71c13b81ef03ce 0xcc419782d705b2 0x4dc3df80d305da 0x18dc30b8693124e) (w 0x1f2c35a86ab0cea 0x2c443e187830f82 0xa9c2c5894084ef 0xc9c17682a505ae)) (q (w 0x198434989270f7e 0xc9a493c7bd1182 0xa9c2fd82a50a72 0x1b5c19c85d50b42) (w 0x1f2c29284f7124e 0x1f141f585090f82 0x1f5c07687d505fe 0x1f3427983a10542))) (q (q (w 0x43c24689ab0ade 0x12a405a80af0226 0xdbc3c281070e7e 0xfa42478989151e) (w 0x28c58887c3092a 0x14e600f87c9014a 0x235416b858b0399 0x2e1c33686710cc2)) (q (w 0x89c18a87bf05da 0x1f2c29c8585172a 0x1f5c1f585090f82 0x1f3427983a10542) (w 0x138c25489ab0ade 0x1cfc08987bd04ee 0x1d844c48785020e 0x1234547836f021e))))) (q (q (q (q (w 0x12541f4848f01da 0x1f441f880a3003e 0x29417f87c50faa 0x43e3e48b110f86) (w 0x43c29689a10a35 0x19da087c4f31356 0x10d4271837b076e 0xd6c34b86ab081e)) (q (w 0x10dc29586331182 0x6f419187611356 0x148c28c81d50056 0x1f243e087cb0f9a) (w 0x1f14284801f092a 0xf7408784f305fe 0x1f0c1ec83a1074e 0x6f20e6c0a51622))) (q (q (w 0x2a2c16a427783a2 0xb9c01d87bd04c2 0x30c152403b8f76 0x232439f828114ce) (w 0x161427b852d176e 0xcc41978227054e 0xc543b087bd0f7e 0xb9c01d83230636)) (q (w 0x168457585fb0aa6 0x2a1c1ad840f0672 0x156c1db8a5b0fae 0x1b1c35784e31356) (w 0x1a4c33a86370c2e 0x10d434d86950d2e 0x1f340e6835d06ca 0x12543e487c10f96)))) (q (q (q (w 0x1f0c28480a3003e 0x13cc17f87c51622 0xee08787d50fa2 0xec2258be5135d) (w 0x28c3e487cd05fe 0x1b9458887c3014a 0x14c416285de8077 0x2c4451a87c2814b)) (q (w 0xec00f89ab15da 0x43e3e487c70146 0xfa423f89470b39 0x19b43308693086a) (w 0x290c17389f70f7a 0x89c1ad85b90bf6 0x2c242c2835d06ca 0x125458887c30f9a))) (q (q (w 0x2bb4546849d0e7e 0x28c3e3803b1356 0x43c3e287c9003e 0x2ee2087c7d10dc6) (w 0x28c5b085b303ba 0x1f2400f87c70076 0x24da087c10f0896 0x122c24641cd8782)) (q (w 0x25f2150c3a11276 0x23240ddc36f0376 0x2d4140878504e6 0x2624247859d05be) (w 0x101c24586ea85bf 0x17dc2fd855305be 0xe9c2c9814885bf 0x14ac1ec83dd0a32))))))) (q (q (q (q (q (q (w 0x1f34150835b06ca 0x26ac0a4c2df0b72 0x43c051801f092a 0x1b9401d8b110f86) (w 0xee1b383dc803f 0x7e3e48ae5003d 0x10d2051c3ed0871 0xe2c584410f87da)) (q (w 0x13c17fc4b905bf 0x1f0c2778b2709da 0xce600f817d1622 0x11021b3c5a31281) (w 0x22fa1f5c363080a 0x11e415f836b1656 0xf0438d844b0fae 0xf6c1ee838b009e))) (q (q (w 0x2c443e1801f1526 0x10de5ec857c87e3 0x13c1e083f11356 0x7c1ed83dd0716) (w 0x2a021f8cb110f86 0x1f3a245c0c907da 0x26ac2b18b2b039a 0x286c3eb82bf0fa2)) (q (w 0x7c24587c508da 0x112c3e68b110f86 0x13de1a782de839b 0x1740e687d5027e) (w 0x1f0c00f87c707e2 0x261a0e6c71b1622 0x1f141ec80c906ba 0x1f34512846d0742)))) (q (q (q (w 0x13a29cc7610896 0x1f4c11383a11352 0x42c11883330922 0xbbc37087bd0cea) (w 0xafc2d183670ba6 0x139c22585390fae 0x5fc3df8177029a 0x26aa118c4ed0e36)) (q (w 0x4fc1a7838f1626 0x17411885398faa 0x1efc3b081cd07e2 0x13b40a6817f02ee) (w 0x2c443e1801f09ce 0xbfc27741cd8fb2 0x7c0e684cb009e 0x2c12118cb110f86))) (q (q (w 0xf7417fc365071a 0x7c0278b110f86 0xa4206844287e3 0x10361b18981000a) (w 0x1a5c2408bd30879 0x4ec318863312de 0x10343e280c907da 0x1f0c00f8a930b12)) (q (w 0x1743b087c71622 0xd8c3278980881b 0xcbc17b82668887 0x1eec51b865314ae) (w 0xfbc07f831b0002 0x293424084850f7a 0xf644c083970022 0x2c443e187830f82))))) (q (q (q (q (w 0x2304336863112de 0x1d8438d80c90276 0x103422187c505fe 0x1efc38d83f100ba) (w 0x534272817f02ee 0x12e402787c70462 0x7c0e684950996 0xce43ec8b110f86)) (q (w 0xd3c27988ea8003 0x11b41b58ae28023 0x1f3458887c3003e 0x43c30c8694839b) (w 0xd740e687c507da 0x135c1a786b7078a 0x2a4c27784ed0896 0x128458887c3003e))) (q (q (w 0x439f87d90f8e 0x22fc1b58010839b 0x463e68b110f86 0x23c539814114dd) (w 0x2d2c2c1852307d2 0xf641e0819f09e6 0xdac372414187ba 0x1f5c2d180110282)) (q (w 0x7c236846b1436 0x16243e68b110f86 0x1cfc3ec87c70942 0x4622581cd0002) (w 0x89c2a485831355 0x1b9c4ca83310bde 0x26e45ea87bf0cda 0x112c00887c507da)))) (q (q (q (w 0x128458887c3003e 0x439f87d90f8e 0x2faa008c1cd029a 0x139c00084d7077e) (w 0x1f0c00f8a930022 0x2f6450c41419622 0xd3c49b81410afa 0x426b83bf1572)) (q (w 0x1f34549801109ce 0x50600f8b110f86 0x24a2118c92f05b1 0x2e7c2c187d7044e) (w 0xfb44dc87bf1356 0xefc0a087c5155a 0x139c26b834f1572 0x12840e6814d0022))) (q (q (w 0x1f0c00f8a930f8e 0x439f87cd1622 0x1b92008c7d90b12 0x7c50d83a1126e) (w 0x5063e68b110f86 0x736027838f1625 0x26ac0e684b517c1 0x1f0c00f8a930282)) (q (w 0x50600885891622 0xd8c1ec84890881 0x12d40278b110f86 0x2c7c3df41cd803e) (w 0x13c4ee89aa85ff 0x440a084e7096a 0xb7c2734011803e 0x2c443e18a9309ae)))))) (q (q (q (q (q (w 0x1f5409f834f0002 0x14e20a0c01f0022 0x50219cc01f0022 0x7c19c84e7039a) (w 0xd3c3e68bf6839b 0x116c064898687df 0x5340bd871b0ec2 0x152411382ff0f8a)) (q (w 0xe345b3805d0b0a 0x1f641ec83db06ba 0x13d456b42ff829a 0x1f5c17f848916e2) (w 0x40e689ab07de 0x443ea8141027e 0xce4273849509de 0x2c443e187cd1526))) (q (q (w 0x12d45c24001803e 0x28942a884368023 0x50600f80010f9a 0x1f340278939150d) (w 0x13dc0a0801f0002 0x73658887c31356 0x14cc2be85f10bb9 0x2c241b286e285ff)) (q (w 0x139c49c84c90fa2 0x1f3458887c3039a 0x1eb20e6c01f0002 0xd945b384f50be2) (w 0x13dc2738b0906c6 0x73409f834f1356 0x458887c31526 0x1474371413f803e)))) (q (q (q (w 0x1f442798a73039b 0xe2c1ee808f071e 0x26ac150804f1352 0x4fc25b84ed09ce) (w 0x7c58887c30002 0x9540e881cc8673 0xf74047833902f6 0x154c1c7838b1352)) (q (w 0x5041508abb009e 0x13b427384f31356 0x409f84b70fa2 0x2c443e1801f1526) (w 0x158c0a487ce809f 0x12dc02787d11356 0x1f0c00f8001027e 0x16fc2f040019622))) (q (q (w 0x13e0638a4c803f 0x13bc27684731271 0x5062ec85f6827f 0x17ea0a4c0c714ad) (w 0xf142be417b8b76 0x5042be41cd86b6 0x3dc24141418aa2 0xbc05981908543)) (q (w 0x1fbc2b287e0805f 0xeec20d827a8167 0x49c09281c703f2 0x9ee0b7871c83f3) (w 0x1c7219cc4ab153d 0x1fd21f7c7f508b6 0xbec3fb43f1857e 0x106e17a85ee881b))))) (q (q (q (q (w 0x2e9a1b6c36d07b9 0x3f4307443791ca 0x8ac304444381f2 0x275c5d342298452) (w 0x131c1ad422b85de 0x139627384c78996 0xcba29cc49d1699 0x1e2215bc2e9056e)) (q (w 0x164e3f5800d0016 0x132c264840d0e81 0x148410d89a8881b 0x1eec2b487ed0716) (w 0xe3c2af87f10ada 0x158411187ba8be3 0xac10e82768c33 0x161430c87f08057))) (q (q (w 0xf743f685210056 0xe2c1c785f10fc2 0xf7410f858484ef 0x17c43f0838b071e) (w 0x15ac3dd855d0fe2 0x108c5f6427784ee 0xd5458484290856 0xf7411185228be3)) (q (w 0x15943f085670f76 0x13cc3f785630fda 0x194e10f85828c33 0x18642f8835b0782) (w 0xf7402680810f12 0x1eec13b87eb07b2 0x1f842ad87f10ace 0x2e6a2f8c7ef0aca)))) (q (q (q (w 0x164a30cc5a30936 0x108c2cc4677800e 0xc943b146958856 0x1b8e064871c8d6f) (w 0x1b961f68a451199 0x17ea375c07d07b5 0x1acc38e46f98df2 0x1cfe14085fa8d67)) (q (w 0x167418e86f91625 0x2c0a37cc51309e6 0x1fcc080810f07da 0xc7434a87630fb6) (w 0x17c41ae844b064a 0xe5c00485f10df2 0xd6c211842b0852 0x156c3f887eb04ee))) (q (q (w 0x1f8c3f785630fda 0x1fbc2b187ed06d6 0x1bac1d383a30fca 0x159c3f743a38be2) (w 0xe8e1d187bb0dd7 0x1be63b183190fb9 0x1fd438e8b190fb9 0x1f8c5c5871c8ec3)) (q (w 0xd7422587eb1436 0x289c19847838be2 0x441ad47858bde 0x1e0c4a78a4a8023) (w 0x534076810d0ec6 0x108c38e84ed091e 0x9dc3f5835b0852 0xdbc3c4836b0fc6)))))))) (q (q (q (q (q (q (q (w 0xe8c2f885630fda 0x101c24647bd8fde 0xd541d084b50022 0xdac13b87eb0f7a) (w 0x158c3f6836f0f12 0x461d185f10fde 0x281a3dec5410bd5 0x1acc3b147c38852)) (q (w 0xd7424780ed021a 0xdbc3c4836b0fc6 0xe8c3f785630fda 0x108c2f880110fce) (w 0x1fac13b83a106b6 0x124405b848c8d67 0xdbc3c486b30f8f 0x17c43f785630fda))) (q (q (w 0x2ccc23a46b38746 0x4435984290976 0x156c3f882770fd6 0x1fbc2b187ed06d6) (w 0x10344e640118be2 0x54409c87dd1182 0x1bec113824301e2 0x233c2c1874100ba)) (q (w 0x2bdc23a84cb07b6 0xf141df8a0f0ec6 0x9dc3f5842906b6 0x156c3f885670f76) (w 0x1fbc2b187ed06d6 0x103600887e50be2 0x1fb41b582771641 0x11d62f887ef0ac6)))) (q (q (q (w 0x1c7433a86d71635 0x1fc43c1869b0d26 0x1fb41b587e30ab6 0x283c3b185f10ac6) (w 0x1eec00883a3075a 0x17ea359c7ef0ace 0x154c2c98783861a 0x126c24e87f70e82)) (q (w 0x43c34a87f28f93 0x1f2426f86ab0d26 0x1f262c2852d0a26 0xd742258331044e) (w 0x1f8c1b7855b0fe2 0x1fbc2b187ed06d6 0x103400887e50be2 0xb5c3ed47cb8856))) (q (q (w 0x11fc2ce825704e2 0x43c21a84df0fe6 0x19cc33086930d62 0x1f2c4e5447f8cda) (w 0x1acc3f3847f0662 0x156c3f8835d0896 0xdbc3c4836b0fc6 0x17c43f785630fda)) (q (w 0x10ac00887e50746 0x1fac13b835b0846 0xd7422587c888ff 0x1f8c1b7855b0fe2) (w 0x1fbc2b187ed06d6 0x103400887e50be2 0x17ec4dd47c98856 0x10ac20687c9047a))))) (q (q (q (q (w 0x1fc43f5827706b6 0x1fbc2b387bb0ab6 0x186413587f28f93 0xa9c3fb8593051a) (w 0x2cac2ff852d047a 0xb9c3e4857d0b06 0x112c359847f0fce 0x443f2836f0f12)) (q (w 0xd6c215842d081a 0xc5c3ee87eb04ee 0x156c3f885630fda 0xe8c3f785670f76) (w 0x56438e42778be2 0x1d8c18b87dd04ee 0xe8c23a83ad141e 0x443f785670f76))) (q (q (w 0x5d43e440118fea 0x28942ef87e7050a 0x2bdc3f585510b7e 0x17c41b782410b26) (w 0x1bec12187dd047a 0x1fb42948585048a 0x159c3dd80110ac6 0x9de3f7855b0fe2)) (q (w 0x1c7402e80c91309 0x283c3b1815d07b6 0x1bec13b8b130782 0x161412182450fba) (w 0x1f8c008852915ee 0x1eec3f887ed06d6 0x1fbc2b3855b0ac6 0x462f8835d0896)))) (q (q (q (w 0xd9a13bc1b30a35 0xe8e15f828d85de 0x160a008c0110165 0x25c421a440d8a92) (w 0x10ac23c4435890e 0x11d63f586768857 0x2ae09780ab0265 0x26c0ef839314d9)) (q (w 0x80c10385fc8137 0x6fe0ea81be8267 0x77e3c489051775 0x3921c9c2030b05) (w 0x82402c40e58012 0x26da02cc12b025a 0x3c409c412b81ee 0x8261b2835a825b))) (q (q (w 0x12ec247447f9276 0x17c61d383d88b27 0x1866220802f088d 0x148c29281ad13a5) (w 0x8f42c146778a32 0x1f264eb83308d67 0x9ca3e5c9450665 0x1f362cf85990506)) (q (w 0x167a3e7c4010b3d 0x1f4620085990506 0x10043e882730b3d 0x1f5e50a8a228fa7) (w 0x6f23e5c2af0f95 0x1f6628c852303aa 0x239617681690661 0x1f5a493c07f1369)))))) (q (q (q (q (q (w 0x1482497c4451426 0xdac2914945871e 0x261e1b4835a92fb 0x13524cac36b0fb1) (w 0x26be2fd85f9078a 0x22624dcc2610b1d 0x98414a49cd934e 0x140c5ef888893a7)) (q (w 0x13e44e149dd8a02 0xdac2904347868e 0x14142be889089f3 0x111a4fbc92f0a06) (w 0x1f5a503c38f071a 0x1f5e224844506d2 0x1242072c00301c9 0x284e570840b084a))) (q (q (w 0x102a4dec9bd0bd5 0xff42c9440b884a 0xe341ee4a2386b6 0x14a428d4a279626) (w 0x290e5bd84ec946f 0x24e2522c3651289 0xe341bb4a5b86ca 0x3cc05d81249517)) (q (w 0x3ce299857c8177 0x1bda546c55f0ff9 0x1c02033c06700de 0x19e033876b00c6) (w 0x1bf2380c0d50871 0x2a3e40e876702be 0x1ff43b580ef0e8d 0x1dec07787549523)))) (q (q (q (w 0x31c4ce4a93901a 0x295e06a8a56952b 0x201c00580070f19 0x2c3354a97801a) (w 0x1dd40068775000e 0x26f64de85d09537 0x1c005800d0f21 0x9742e94a9f9042)) (q (w 0x27d64fa85c484bb 0x1aca553cbbf0bed 0x27d42e14aab8aa6 0x200c24e87428b87) (w 0x2ae62d985f893eb 0x2c722abc3c50aad 0xd4426b4acd8b42 0x155c2fd4ad5869e))) (q (q (w 0x2a8c07045578bf2 0x6042774ad9888a 0x154c0e88a9a8303 0x15fa56ec57d0b0a) (w 0x154c1c94ae18a52 0x16fc18085f895c7 0x1ddc2b187788603 0x13542148acb15cb)) (q (w 0x2bae09084db08fa 0x1cec57589390ee1 0x14cc25d8b510ede 0xf142df87750b0a) (w 0x137a575c301175e 0x1c5c3b3817311a2 0x177c22582a7058e 0x2bb624a85bf0bba))))) (q (q (q (q (w 0x1dc449c84730bb9 0x2bac113857b15da 0x1dd42df8baf0602 0x2bbe29a8bb295d7) (w 0x14d45778b830bbd 0x2c0e0b9871695f7 0x1dda582c53516a9 0x10ec28881ad0a36)) (q (w 0x2c1e3d286930532 0x107c13e83b71269 0x3a427184df03ee 0x1884355832f0666) (w 0x32c0b98b070cda 0x1db438b8379055e 0x1544279846906b6 0x1dcc3b4875d0eea))) (q (q (w 0xc6c2be87630896 0x16f42d985350382 0xc4c3b34935960a 0x5045124935926a) (w 0x2bec3ba89350ee2 0x24d65d985e28283 0x2bac54d85350282 0x146c2b187768283)) (q (w 0x1de427981d315d7 0x7742d985350bc6 0x2c1e2df85dc960b 0xfd2585c9390bf5) (w 0xeec05e838108aa 0x49427084df04c2 0xb5c15080bb024e 0x1984495862b0d62)))) (q (q (q (w 0xcbc336866f0ce6 0x1dbc39d82ed01ee 0x17ec24a84bb16a2 0x1d8c585877102e6) (w 0xb1c16087670e2e 0x1da43ba82a7050a 0x178429985bf0ee6 0x2c1454d85bf160e)) (q (w 0x2b9205dc1410eca 0x89c57640bd8a52 0x154451287710b0a 0x2a6a092c57d0eea) (w 0x2f405d812515f6 0x13cc56e8aea8177 0x2a6c3bc8b550b66 0x16fc2fb4125817a))) (q (q (w 0x17ec14285de8283 0x2f405d81250b7e 0x2f61cd84848177 0x49639d81670e2d) (w 0x29a21ddc5310a35 0xa8c2234a6988b6 0x2d4418785fe8547 0x204422d871e95bb)) (q (w 0x23c622988f095d7 0x23c439b84551109 0x219c474885891e3 0xe341ba48e991e2) (w 0x115439848f18882 0x32c38b4aed90fe 0x28c4fc859095f7 0xd3c51349f987da))))))) (q (q (q (q (q (q (w 0x2c1629a8584944f 0x1a2a583c14f1785 0x5d43b8468b8c9a 0x13b2481c9030dee) (w 0x15ac3f64b0b8996 0x91c12684749633 0x93625c84ec848f 0x13ba58dc1570e39)) (q (w 0x1b8c3f14b1d9436 0x17062e0835a8dc7 0x1f0a58dcb1b0ec5 0x5e427647c388d6) (w 0x240e4818a8e963f 0x1cf2547c56d1621 0xd4c2e3473d801a 0xcde0a7833686a7))) (q (q (w 0x2b5a0c7c18f068d 0xd141fa4347933e 0x16b627f85ac87eb 0x2bf22e3c1a715b9) (w 0xc0444ad7869e 0x186c0384087810e 0x201c54b40718c0e 0x2c042e4859a8113)) (q (w 0xb6014802c8b93 0x161230dc0c70e3d 0x12542474807848a 0xcc28b81be952f) (w 0x140c282857e8067 0xd741cb8434837f 0x59c3a2451787b6 0x146c5bc853c95bb)))) (q (q (q (w 0x2bf614585de8a7b 0x2c46040807d0cd5 0x1c5a590c0810c05 0xc442fd4b2f82e2) (w 0x2c00686a89677 0x216244cc899000e 0x2c4a59ec86b0146 0x11121e4c57d0792)) (q (w 0x2bc08c4b43884e 0x2d1c49985ec8233 0x2d1e22d87169267 0x2d2e2a985c3179d) (w 0x65a5a7c4cb1435 0x1404003800b001a 0x2d86006819096ab 0x2d8e45a85a31161))) (q (q (w 0x1f8a334c63d0cd1 0x10042cc4b6987de 0x2a8e2008aa296f3 0x28322e1c5c30bf1) (w 0x283622284490716 0x2e0e2de84290bc1 0x17b254bc3e9152d 0xa5a566c483159a)) (q (w 0xb145aa4b8584c2 0x1c0074b878582 0x2e2e446800d0016 0x64e00680070325) (w 0x3400580070f2d 0x17cc2bf4b939092 0x93c58245f38bbe 0x16f44bd835a9733))))) (q (q (q (q (w 0x15445c1835a9737 0x14cc5cd85f90bf6 0x27362e589cd0b0a 0x2e0e2fc857b0bbd) (w 0x2e6e2b58567113d 0x23fc5cec0ef0e95 0x2e0c4e64ba38272 0x2e562948b949707)) (q (w 0x2e2c12485671191 0x2e6418b8b830b7e 0x23224e6c9cd0492 0x2e2c2b388c9862e) (w 0x2e0e4e683070612 0x1d4a5ccc2cd0c65 0xb5416b81e501de 0x2e8e5d186310cc6))) (q (q (w 0x21aa5d2c5b30bbd 0x2e725d4c8450736 0x14d42f94b9d8202 0x17ce4e68b83049e) (w 0x23224e6c39b1499 0x17cc16482c70aa6 0xb1c2a98b8b0ace 0x1a025c1c5f30592)) (q (w 0x15ac4444bb38ad6 0xb1c5d98007176f 0x2a5d9c5f30592 0xb1c1648bb3176e) (w 0xcfc2bf4bb38be6 0x2e0c5d9800d0a06 0x17e42f982c70592 0x2e0c5d9800d0a0e)))) (q (q (q (w 0x2e542f982c9058e 0xb245aa82c3041a 0xb1c46485f3058e 0x2f3a161c5f30592) (w 0x9242f9857f0bb6 0xb0e5c182c30612 0xb2606a80c70e4d 0x1a3c3d1849d0f3d)) (q (w 0x3400387a2867f 0x59c37945f38016 0x40439d416782d6 0xb24371416b81ee) (w 0x55c0ad87068dc7 0x17ce43d85f29193 0x2c00680070d01 0xad43984b839112))) (q (q (w 0x10044974bb3915a 0xe341c788ba925f 0x6541d388f0976f 0x22ec2ce85130162) (w 0x2dec2178a3f1546 0x24bc5018bb706b6 0x2ee6200848f142a 0x2c1a5dfc0d50531)) (q (w 0x5643954bc181de 0xabc0ac832e9787 0xc16080e097a7 0x156c4404bd58012) (w 0x20725ecc87f17af 0x85414c4bdb9786 0x18cc331861305b2 0x18c4ce4bdd8c62)))))) (w 0xfb44dc4be1845a 0x141c28185dc9373 0x15b42b3884c97cb 0x17d7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948714),(8,14564114486),(15,1139547609419415733),(21,100067437764751),(22,118211594018951),(23,116009685147786),(25,128106460790951),(28,1026942225236975816),(29,113812943519879),(33,1282437145588709876344517400990511179273355296),(37,113813010866315),(39,227808473021290068920909422617),(44,544755278406032920444406988938),(51,927828394320977935),(56,1582191371073917348503010435743750),(67,927837191354318991),(68,837768498281513018),(77,1049435480939176076),(81,12618090910408166268950),(82,1121530463137489065),(85,8117414157133615882380),(86,1040449725315375251),(89,13825916982),(93,9335174030106943537182),(94,12765628834750780792858),(114,117659959222411),(121,136905372827849),(130,74962256293719262833090758),(135,12618090910408166268998),(140,8043492070650799120522),(141,981886983952629915),(142,7822338331537795268742),(146,711654509541335070),(149,94905289007702009469853725),(150,10551947455322220896270),(153,139102986313901),(159,1139547610225057952),(160,1139547610761887925),(162,1040449725516660871),(164,16926990841650492131713038),(179,79171347030045),(181,711654509138894875),(189,1139544311153000629),(192,123709555220625),(199,29922832695026112912244742),(200,91819019944070),(201,8412526040113959207050),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,95117554827398),(206,99515601338502),(207,76171477306276167280058568),(208,136352328261814),(213,194620672491619),(216,10847144907794660253702),(221,8892371088853662244999),(222,819750800968704134),(223,16175112368),(230,8892375604000712196296),(238,136905573990569),(239,601707171482019217629267410998),(244,10994736874783114616842),(245,95669055742090),(246,102266125508746),(252,212523165492200682788326650029407069528578917757329434),(255,139104596893867),(260,8523422699330979070151),(276,117269494144196338226946082),(277,37781330205425513064038426),(280,1562782060006162458),(285,2271877479334687806636249575604240),(291,7121262966551994310710),(294,123709756276893),(302,36574286124867380446691360),(306,282280554095039643588122443794),(307,11289920815357093109778),(308,1121529911972389045),(310,1040455772629557383),(313,837769598330101906),(315,1044962122311000233),(317,819690869933482001),(326,309521584070535900715809177632),(336,12765561280206010277917),(337,972895730301067431),(347,11806208973589042167833),(349,9187573055923462873301),(353,139104932995265),(356,117651435413527),(358,3449203),(359,3383667),(367,981904029671588041),(383,9335174030110232346825),(384,1139547610761617589),(386,1139544860908806301),(410,1094495670428213395),(411,10551947485558790660121),(412,37782510927659966457446429),(414,4612208486017445355549),(415,67707889381477186628796509),(419,9298276039463033012434),(421,1117015867454570701),(422,14794739153262386675778),(425,9298280542513911234761),(431,299616249518986732073845473305),(432,12027736546106405347334),(435,309521584070535900715876286496),(438,118211392684167),(441,8560329705974532849870),(442,8486475169637500305608),(457,132506990387373),(460,2028466290842674116885172300431366),(462,1292566082363932698),(463,12175328513094859710474),(465,309521584070535900715808981017),(469,73148129640483477639512268),(477,1121523315976249510),(484,138554640236685),(501,8966090515553747280019),(503,1116992769119412278),(504,9150404751430072582169),(505,12470404365078758055954),(506,282280555275775397087943393298),(507,12470512453668838203410),(517,1089992620221554834),(518,16174678125),(525,14020088505352482938909),(533,1117027412326662344),(538,27506309415048039130251290),(539,309517654212968340240143351840),(545,123615100291544634567647238),(564,1121521666105204940),(570,819754099772031030),(575,626467483757186866425871523994),(581,284753715345052483775252078606),(599,2515266406971510306941989988876316),(605,1139536064883155144),(606,1026942225773822109),(608,2150183021712667094620374800023562),(611,1026944424931295389),(626,1026944424595751069),(633,1982691),(634,1884387),(635,119861331747017),(636,1044962121573064870),(651,512567325562958454493633200154),(659,13282160193960348811304),(668,29319808829428677921341469),(669,837771247530205330),(670,9150666051479267508390),(679,13429734148749316948012),(683,1139544862250991788),(684,1135039612819636445),(699,931027628072796158036596424736),(713,9335079442422691332250),(726,297140974714950986839901093940),(727,13724936101522781667380),(728,13724936103172250435636),(736,9335156008563756302517),(737,9335169527061367193780),(738,1117027414004367540),(739,9335151509361906786461),(740,9298276039463032750258),(747,1139544862251253964),(760,120410416398475),(761,1008905284121591904),(768,14351864145614343323654),(769,113809588076679),(770,138554640236747),(771,14647012050793696149510),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,3514655),(779,3547451),(780,972895730300936330),(781,837701420219359255),(785,3449113),(786,3514649),(787,3547417),(789,3416349),(790,8265136760399987286172),(791,1292586425543950368),(794,9150593972441799458873),(795,3547423),(796,14499591230488700059682),(797,14647165183078376472610),(798,14794739135668052885538),(799,14499591248083033849922),(800,3187043),(801,1139547611231617208),(802,3186983),(803,14020088509750529499195),(805,1044962121035997319),(806,3350827),(807,118761685901447),(808,3186995),(809,132506990272655),(810,11326598117525976858630),(811,2892087),(813,1896046233139855382),(815,3547447),(816,3383611),(817,3416379),(819,13872496542762679066649),(820,11695686131284848214050),(821,711649014735487006),(826,3547457),(827,571996609764109550677930729494),(828,2028448957264014187361744988487686),(829,14647165200672710262850),(830,3318099),(831,14942313105852063088706),(832,1035908187906162790),(833,15052993570294320398402),(834,1080944184179867760),(837,2711851),(838,3187027),(839,702641815480746012),(841,3383639),(842,133605831155925),(843,3449175),(844,3514711),(846,2842945),(847,2842911),(849,3514715),(852,1116972981198831736),(856,3514721),(857,132506990272685),(859,100067302621214),(860,10551929453568162258958),(862,14610325769466728251436),(863,2271899778577775247328590166507564),(865,13893189703),(866,7084382987553988771984),(867,3416435),(868,1715907196183052320),(874,1292566082363998234),(877,124829228345221518832894039),(878,27808651491856696255627278),(881,117659958239255),(882,284753715345052498618726211606),(884,3416445),(885,12214255663),(888,37783211921949166198521888),(892,100059853537310),(896,12617969311018801094687),(908,80273610948632),(926,1026919683100868776),(927,1139544860908757171),(943,1292583676697788442),(944,792356585627828931104357138464),(961,1139544860908757149),(962,940931152814351823320633540640),(964,819735405792378934),(966,837749804301860922),(968,864771402066083904),(971,927821796849270862),(973,963869287847886934),(975,981864992377716826),(977,1008886590141939808),(978,3383607),(980,11806208973589243494429),(982,9003105606939157643476),(984,132505983885488),(987,76473708761179824573751496),(988,1134987379708313724),(990,14020088509751536091179),(993,8412728729038447386839),(995,120960977551507),(996,19647258443765338347929626),(997,19647073926779507122053142),(998,8966135548799832473746),(999,1094498968963571890),(1000,1094498968963571893),(1001,73450582456316567458594962),(1003,69823878784448976383066262),(1004,8523413684433464967302),(1027,132506721837201),(1100,1116991675178483832),(1117,1094495120471548102),(1118,15436726385),(1119,16108011694),(1120,3383583),(1121,2629919),(1122,1445673074652561430),(1123,11437373169657520209951),(1124,1008885483583037465),(1125,1117024664016519257),(1126,10551947470165694996502),(1127,113813010899089),(1128,1589806406348177440),(1129,1292568830941724704),(1130,3449209),(1131,3088705),(1132,36574286156377732283760672),(1133,36574286124865180886564896),(1134,12986944725439260139551),(1135,8486484160886587252763),(1136,2892063),(1137,3088695),(1138,11806208973588706598929),(1139,846837432704650965130858979350),(1140,136354475982937),(1141,74962256293719262832951494),(1142,1040450275608486035),(1143,8412670174545636294795),(1144,8597218685024632193230),(1145,8855419025868775497821),(1146,86441553801713007995387935),(1147,708131022280062442320593084447),(1148,8855139778499468304443),(1149,13892698183),(1150,16108011627),(1151,10551947470165694996494),(1152,86441775180659589822799886),(1153,1008911880251637793),(1154,1094477525801844870),(1155,11437526296992653131814),(1156,1562766664964194318),(1157,11806479192865622130736),(1158,10551974489564368805902),(1159,837771247731761298),(1160,2629947),(1161,309514328670813196232205615135),(1162,8154325639884241059904),(1163,12876277769596593307714),(1164,1044962122311065775),(1165,1139547611231568050),(1166,19647258394216945615552526),(1167,1589839395187032124),(1168,12952387614),(1169,963850593868234838),(1170,2892097),(1171,127007485845639),(1172,309521584070549411513952895005),(1173,3383643),(1174,1562802403186245664),(1175,8966144560948835467414),(1176,2580767),(1177,309520072064724675183499272221),(1178,1121528813937426601),(1179,127008023109834),(1180,1139536065151606984),(1181,1139531116141191322),(1182,29319845722916825407553568),(1183,1139536612692541596),(1184,36574286084320138514333728),(1185,2629943),(1186,1040450824424702118),(1187,1414228693312036890),(1188,2810167),(1189,1292563883072208918),(1190,16980418780),(1191,2810143),(1192,26599578080272879938953242),(1193,3088727),(1194,1292563883072307222),(1195,9150548936445525671993),(1196,1117027414004408500),(1197,9150593984536427307062),(1198,29319698144468883111936022),(1199,14315123807345938333762),(1200,16980418748),(1201,113260301787166),(1202,131955221053470),(1203,1621353595046060072),(1204,113262583488576),(1205,16617053857906804222948496783695994914),(1206,1139547611231699122),(1207,3416411),(1208,2842967),(1209,127008023109774),(1210,1044962120431968425),(1211,1139547611231748312),(1212,9187528005075795230806),(1213,139104395829424),(1214,1040455773166624934),(1215,1085494517078286505),(1216,7637843854910089724038),(1217,11585118263981107462170),(1218,26599578080260235488051214),(1219,8523422700980582056135),(1220,990912328639307915),(1221,16107421726),(1222,8929260079443331440723),(1223,13825720350),(1224,1134992872366907451),(1225,8486340029205837258813),(1226,69823804979453883109982342),(1227,1134992875118403645),(1228,113262583087151),(1229,113262583988288),(1230,19647110820264355939139598),(1231,16309330130),(1232,16174620839),(1233,1966183),(1234,8486340030308973068315),(1235,16711983288),(1236,132505715417264),(1237,1966254),(1238,1425521),(1239,76473561110659443088392348),(1240,15033172015),(1241,15033811040),(1242,127007485706375),(1243,94905289007684416478355482),(1244,111829918476942290041921591),(1245,138554371571884),(1246,37783396497499936803749944),(1247,1855518784631537696),(1248,16616688732438838669006218255830958086),(1249,2028404384168011861222355525255174),(1250,1693481561117065272),(1251,13872496542212319518776),(1252,1715904447336759322),(1253,16175169585),(1254,264946977058585753522872246294),(1255,1116998267818156087),(1256,963817603619823671),(1257,11437499272096421175334),(1258,136343804387383),(1259,1445688469694529562),(1260,19647258443769736394440730),(1261,9150422825756194070571),(1262,125908511481958),(1263,11806461178466844147744),(1264,849303339624973870246088081440),(1265,7084261359569871495198),(1266,1445686270402904086),(1267,139100838338653),(1268,139104060407989),(1269,11585073225236054728730),(1270,1103514963975757970),(1271,132506990731465),(1272,1035947225669820618),(1273,16175136817),(1274,8264979100320718872634),(1275,8080642293663725174896),(1276,34760233285634986286137366),(1277,1080959577744744497),(1278,9150449786876590481433),(1279,127007486189710),(1280,8486466158039729242251),(1281,1094495120404332698),(1282,113813010735243),(1283,128107534688406),(1284,7084252354570109820987),(1285,118211594215559),(1286,8412710711340798935190),(1287,113813010899103),(1288,118211393175753),(1289,599229175598864247485581377675),(1290,120410617782426),(1291,8412701702492075417800),(1292,9150670557827942875336),(1293,1026944424662982860),(1294,7084401006900703273116),(1295,968389382498336903),(1296,123709823377565),(1297,76473524235186243397812378),(1298,1121521666642092236),(1299,1135039611141693582),(1300,1026942225236984008),(1301,1026944424931451080),(1302,13872496542762007986201),(1303,864792845495984296),(1304,113812742332567),(1305,1117016417008984224),(1306,1040451375120113868),(1307,1121528813870399654),(1308,977398780709625990),(1309,12987016787981636993041),(1310,1094495120471548054),(1311,133605831188693),(1312,1139544861244612796),(1313,8412728726838350250144),(1314,1040450824827379878),(1315,1292586425544015904),(1316,29319845722898681519357974),(1317,10551929440923711389721),(1318,27808651491856696322809878),(1319,76473745650163272316977352),(1320,123709823656081),(1321,1121520016703504534),(1322,990912328639299788),(1323,26296202859679909463449614),(1324,11806479192865420607517),(1325,76473081513331774044364999),(1326,136905372786864),(1327,16174096433),(1328,13873036977466138624049),(1329,931027632500050764523907579929),(1330,29319698112917294823981078),(1331,10551803340134145040406),(1332,4464634531228745654297),(1333,702640708921843736),(1334,7379490355387953193100),(1335,1040449725517127830),(1336,12765709902292852490266),(1337,7637843854910693818512),(1338,13892804747),(1339,29319845736440270149648410),(1340,262466865186225991416331452422),(1341,113812742332561),(1342,1544765462205054998),(1343,16926990841650492131721238),(1344,26599578134303431016497166),(1345,1085494518957400233),(1346,12986944725439193096224),(1347,9335169527061703000269),(1348,1121523315976560841),(1349,1049465171377447046),(1350,113262180835386),(1351,1425487),(1352,7600896314770914394139),(1353,8855274911783164182555),(1354,160949132097932079029763121166),(1355,120406858768467),(1356,120960977616923),(1357,810742502202261534),(1358,8486484176286797889736),(1359,864790096045736000),(1360,282280554205729115229634494482),(1361,1094495120471548039),(1362,13893189767),(1363,139104597278893),(1364,15101296673),(1365,139104395583661),(1366,1035945575932575944),(1367,29319845686869884500393998),(1368,819750800968704143),(1369,1121520016703463627),(1370,15101296729),(1371,10551929453568162258970),(1372,1139547611231781052),(1373,9335169527061367455956),(1374,2515308503280075497729613917339700),(1375,10588976081698453446681),(1376,29319845722928921511723030),(1377,1121523315976634537),(1378,1121523315976364201),(1379,1292568831210225696),(1380,1040455772629418119),(1381,1121530463808970968),(1382,7708172377343631389729685710012442),(1383,1139547611231781084),(1384,1711502556964552764),(1385,12765561280205473407007),(1386,1135028616763613340),(1387,1035948325181448397),(1388,7969961829223346978962),(1389,75264524642109967228846280),(1390,7084252339176946802713),(1391,37783211944482009621430304),(1392,1121528814205984944),(1393,139104395698349),(1394,15436333086),(1395,284744042757759830836367278102),(1396,76473561182720885954093260),(1397,1116994968142667834),(1398,123152416579671),(1399,136905372410025),(1400,15101239456),(1401,9335151509363786260680),(1402,1040450275608510671),(1403,136905372827879),(1404,10551893412126692425745),(1405,711616573571579927),(1406,1121523863249158325),(1407,86441553801710807428620317),(1408,133605831123122),(1409,711622071800832030),(1410,136905372336297),(1411,10551785325185745502233),(1412,119860660633798),(1413,123708816752797),(1414,1012672734756945604285477224482),(1415,91819019985034),(1416,7637740263321761865758),(1417,138554640236748),(1418,4612172457219889520669),(1419,12654984380961251581974),(1420,126456051449903),(1421,819741997224173585),(1422,1026944424528674976),(1423,123709823377553),(1424,113811198763143),(1425,134156726722611),(1426,123709823361169),(1427,123708816728209),(1428,36573843362462369216593952),(1429,72846488039968136470396960),(1430,13892116495),(1431,711622069653323793),(1432,127000640020519),(1433,9298280541963484430557),(1434,2271889873848535090615370251567138),(1435,616566985867709920896671506464),(1436,626470506182420867191395434640),(1437,626471412470831097305934168220),(1438,846818694760842776950768074774),(1439,7626953570371634206016490371997718),(1440,86749319432977109074837529),(1441,1103500670391722134),(1442,7708108006276379231926934898696224),(1443,711635267551420446),(1444,16175169641),(1445,76473708765689468830515373),(1446,29319845722916825340444701),(1447,8412728729038313152669),(1448,1139536064882999453),(1449,136354476007629),(1450,124806650757288),(1451,9335169527061367455961),(1452,11806353092076122865689),(1453,8929206035155875692742),(1454,1085494518957547718),(1455,1085494518957662409),(1456,68915413320611904489603206),(1457,9298249016208954138736),(1458,8929264583050610270409),(1459,132506990485703),(1460,1117010367546597430),(1461,1139544311555875029),(1462,1044962120432017577),(1463,1139544311555596466),(1464,138554640228553),(1465,846853145309220565352855535686),(1466,8892371093253520957623),(1467,14905428604010761609222),(1468,1099011914909573335),(1469,1026942225639629000),(1470,1040450275608289415),(1471,29319845686869884500394006),(1472,1396214294534086678),(1473,1035926881885814886),(1474,11437499272096421175318),(1475,1121521114201645228),(1476,777500098112323837167787278395),(1477,98967590600810),(1478,37782916796576829731733536),(1479,1026944424864309452),(1480,1666447868389384242),(1481,927840490828922958),(1482,75264524642109965081100456),(1483,1139544862318362829),(1484,3039519),(1485,1884207),(1486,981870484633411611),(1487,623997044361412295409798979800),(1488,11806479192865622130720),(1489,4421951549024385426292226694307854),(1490,1139547611231748280),(1491,11806479192865622065184),(1492,8265123242997524987979),(1493,1139547610493149365),(1494,1139544860908806325),(1495,1139547609687875765),(1496,139103322202328),(1497,136346555850807),(1498,1139540462862180509),(1499,1094502817254269129),(1500,8966167083895043580058),(1501,1094498968963268755),(1502,1085497268139040913),(1503,11437373169657520111647),(1504,10551803352778528759833),(1505,1008859097451470879),(1506,130306826453197),(1507,76473745663674071132086487),(1508,1008925627905630408),(1509,123159866687693),(1510,8486475169637231820883),(1511,1139544862318100653),(1512,626472924476876542457211945160),(1513,11806208974138932191257),(1514,9187311814154826997899),(1515,131956428595296),(1516,16107962464),(1517,1008911876089978911),(1518,710595718614070529746301829142),(1519,1044962122311327951),(1520,19647110815760756311769105),(1521,8929215044004330725581),(1522,16711983320),(1523,8412701696994047139994),(1524,846849518089030855946956030024),(1525,1687599),(1527,1121529913046376658),(1529,9187564043225576104141),(1531,9298280541963282972876),(1532,1094493471136465043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fb639781590eed 0x24ce17d84a11265 0x2b9a118c2310909 0x218a5f8c7e30dc6) (w 0x2d625fac8610ab6 0x128c33f4b598cea 0x2c3617b8b0c97f7 0xcb62ea88d70659)) (q (w 0x128e25384a30d05 0x2fea542c4611509 0x6e45644bfb894e 0x2ff6371876c9593) (w 0xaae15982ab0c21 0x1c9a5ffc39715a5 0x1d44da4c0182b2 0x182432281b09807))) (q (q (w 0xcd43a4401d803a 0x125424d84ab10ae 0x301655289228c8b 0xf6a017c3a7005d) (w 0x30260398c07874e 0x177a605c0fd0c01 0x6409d4c0d8a52 0xb6422180d10532)) (q (w 0x128c46087a50cc2 0xcbc37884610cda 0x20c443389571282 0xbbc3f1879910b6) (w 0xeea607c81902c2 0x18ec35e43bb8366 0x1af628983dc8c77 0x3012608c56310bd)))) (q (q (q (w 0x125432284910212 0x242a322c49b10ae 0x301633a8585044e 0x1af62be86530d79) (w 0x217c2ad88630a92 0x304e2b288410ac6 0xff45b88a170c89 0x126c25588570e92)) (q (w 0x16842ce8c130bde 0x218c17785e510ba 0x21042b1885f0ab6 0x150460746458aca) (w 0x285e40c82ef0bd6 0x19162d086450b35 0xcbc33786e9142e 0x285e40c82ef02c2))) (q (q (w 0x303e273842308f1 0x217460783c51451 0x1bbc2928c049453 0x16742d085eb137a) (w 0x219c17785491452 0xcb401c8ab4937b 0x89c29283db0b3e 0x160c2be86530d7a)) (q (w 0x285c42c8b71137a 0x206417785e510ba 0x158c42f855b10c6 0xe643385651082) (w 0x2dc42778a43119d 0x5840ae88590e06 0x2bda196c85d029a 0x19142f546bd8a92))))) (q (q (q (q (w 0x158c42f82ef0d7a 0xf6a322c55b10c6 0x161457b83c1043e 0x191442c82bb17ee) (w 0x19bc01c86e912f2 0xcb4177885d065e 0x158c42f85651082 0x179440c855b10c6)) (q (w 0x1554120879a8073 0x16d45fb8af70b0a 0x255c60689790b6e 0x218c42f8039054e) (w 0x179442e855b0ac6 0xfca01cc8610eda 0x16342c886910b4e 0x3442a281010886))) (q (q (w 0x2e1416a82d7019a 0x19b43d28661059e 0x274413082ef065e 0x15944318841065a) (w 0x17943cc88310ab6 0x30443f188651032 0x1db43ff88610072 0x167c58084088073)) (q (w 0x17bc2a18484865b 0xe6192803887e7 0x1026374896f1599 0x4f616c89310279) (w 0x2f4a01cc3170071 0x1c9c37182af13ca 0xbbc01c82570fc6 0xe63b687ff1032)))) (q (q (q (w 0x8922a1c0d10c01 0x1740d6855583c2 0x198409d829305aa 0x169e33688c10f4a) (w 0xe2322c2270661 0x1944204039864a 0xe618b80388d7b 0x2fd24dec55b10c1)) (q (w 0xc3c3cd49d18482 0x154c2c14a17861a 0x285a521cbf51453 0x219a566c86913a2) (w 0x17ec2d085b30cce 0x233442b84c3159a 0x19b433888c111aa 0xabc43488590666))) (q (q (w 0x158c4304acd844e 0x303e0d98c0590be 0x4e416c805d0aa9 0x16122aac6611182) (w 0x21742a8835b0a6e 0x16e42dd879b17ea 0x215a29bc5fb0bfa 0x304607681010922)) (q (w 0x304e50b817b0f35 0xff41ad803b1245 0x1244247893b074e 0x2744609492390ba) (w 0x21a456684cd0266 0x7b2099c7e30eda 0x304402e822500a2 0x19b44608555121a)))))) (q (q (q (q (q (w 0xc3c50b8bd3181e 0xe443487ff05ce 0x14da4e8c7e30e4e 0x1af438145379486) (w 0x13b419a817d1246 0x4ec076885700ba 0x19b44608555119a 0x27445e98c0f10b2)) (q (w 0x1ffc29b82e7142e 0x1c9c01c88690fc6 0x1db437181330dc6 0x15563ff80390e4e) (w 0x137c1f4891b11d1 0x23044b786ab0906 0x216408088cd0c62 0x125426184cd10ae))) (q (q (w 0x20643ff86e30aaa 0x155601c88690eda 0x1af607788c1160d 0xbb435e866d17a5) (w 0x20643b687490e4e 0x15563f187ff0aaa 0x16c22a2c5450b19 0x17ec43445b1882a)) (q (w 0x71400e46bd85ce 0x17444838b850a16 0x1e6442d886712ae 0xbac3f1886504c2) (w 0x25e200ec81905d2 0x143c42f851b137a 0x4e2433c4f1035a 0x63c07e82db0082)))) (q (q (q (w 0xab40c7c0cd01a2 0x7443389d30536 0x235435e85a10b1a 0x23043d28661059e) (w 0x2194130866d0ce2 0x206417482eb0fc6 0x219c0c7829a803b 0x1e9433082cf0b1a)) (q (w 0x63e43282611182 0x178c381844b1475 0x9040ed823f10c6 0x8f45fa423f90b2) (w 0x1af411f879a8d7b 0x16842df818f0d56 0xa9c4ab82ad0bf6 0x8343f1801d0666))) (q (q (w 0xbac173822710d2 0x219200ec81905d2 0x1ffc12b82610aaa 0x2794195418f8fc6) (w 0xabc3b686e3044e 0x2f4a11fc7e30e4e 0x1f8c37182af0b4e 0x8fe3b6823f0e4e)) (q (w 0xcae07786d51781 0x290424785a11721 0x3b408086c710ae 0x745c28bf10cb2) (w 0x1b8c434813310ca 0x1f8c39382af0eda 0x8fc176874905ce 0x14dc434401d9032))))) (q (q (q (q (w 0x7440c823f05ce 0x763ff8039031e 0x163c1f48a9917e1 0x233442b85fb0b42) (w 0x197432c86150d8e 0xb9c00e8865170a 0x1c9c37182af047e 0xe443487e30ffe)) (q (w 0x760c7876d1032 0x4ce20883b10cf1 0x4ca11fc5330b09 0x138406680d10082) (w 0xb6c569848309be 0x24ac35881370272 0x19b433988c10cc2 0x10444b541338202))) (q (q (w 0x120c14984df05d6 0x2f4c15b83330762 0x2dfc4b786130d56 0x18c431988c10266) (w 0x216408088cd149a 0x2d44266885706f2 0x217442d88310986 0x4ce15784950f32)) (q (w 0x4cc3a482ed0655 0x63c00e87270dc6 0xe443487e30ffe 0x1db4600876d1032) (w 0x16cc2fd401d9032 0x76192801c8073 0x4ce336866113d5 0x218200ec3170039)))) (q (q (q (w 0xa4e3e2818f8ace 0xf141ad401d803a 0xa5215bc5831352 0x302a0d7c2b3035e) (w 0x3342a1429581f2 0x14de51284ee8657 0x155627685438996 0x18242c7c6410355)) (q (w 0x1af62a8835a8b4f 0x6ac2c685b10b21 0x182430886410da6 0x16c625d85fa8357) (w 0x17ea320c0b904e5 0x10a415b46d38b72 0x126c0808408856f 0x2a8236ac101128e))) (q (q (w 0x1c0e16c82d5014e 0x1c9e00e83210f89 0x17e23a4c07707b5 0x2d423ccc287050a) (w 0x190c5d28039071e 0x175420c85ae8f37 0x14ac2c244198ba2 0x155e2df85568f8b)) (q (w 0x23fa3f1c4b91649 0x5f42aa485b80de 0x63e0c7872690bb 0x227a393c26f1775) (w 0x2142433c8fd1346 0x1d02483c8ab0aca 0x195413349238562 0x22e424d88768cab))))))) (q (q (q (q (q (q (w 0xcbc2f385d2928f 0x14b42c245e78dae 0x181c314810292af 0x102620486308207) (w 0x10f2303c8c30271 0x19521a0c341068a 0xcca053c18d014e 0x2ada314c2ad046a)) (q (w 0xbf232ac0d512aa 0x18c48e42fd8cd2 0x255634987008cd3 0x25ae105820315c1) (w 0x19a24bcca470d71 0x156c43a4669845a 0x15942ad884e937b 0x15b42b5884a93a3))) (q (q (w 0x285e0788a4893cb 0x11da521c5310a41 0x17842ef8429071e 0x14d4128858488ef) (w 0x27541f8871c9493 0x27544fe872087e3 0x10cc3718afa93ab 0x2a662b2873093fb)) (q (w 0x2c0c94aa18e4a 0x2bfc24e8a468327 0x2bee2b38824959b 0x285a57fc35d021d) (w 0x15844274a17893a 0xac437d4b918ada 0x3c443a4bbb8e22 0x21b42574bc18eaa)))) (q (q (q (w 0x12a4252868297e3 0x112c4bc801097eb 0xa6c10a82da92f3 0xb641078330842b) (w 0x18c446086630cda 0x210c07b8746841f 0x84c10b822a9817 0xbbc080820f11fe)) (q (w 0x13fc27d85ce981f 0x304e29485e29823 0x305642b80d50fc9 0x5841998943177d) (w 0x18cc108865a982f 0x306608087da8cb7 0x1e5e08481070f2d 0x255a4edc9db1159))) (q (q (w 0x114c2ea425184a2 0x248c3ac4c1b8562 0x1f8415888529247 0x11d41588898983b) (w 0x1c006868488eb 0xfb42c84c1f8016 0x126c4394c2184c2 0x2e44874c23915e)) (q (w 0x177e2db85de8173 0x2bda612c1550e89 0xc245a54c278aa2 0x30a61248b548613) (w 0x299a196c73d0659 0x184c10a4c2b82aa 0x85631886330cc6 0x209a566c1551599))))) (q (q (q (q (w 0x1c82616c73302e6 0x2c0a617c16102b6 0x2d541964b0382c2 0x1c3cf432d801a) (w 0x1c523cfc00d0016 0x496092815b02aa 0x214a60fc891183d 0x1e7a618c72508ca)) (q (w 0x1194379479f90de 0x138461883e30e22 0x5c437a4c3389be 0x21520b3c1670e2a) (w 0x1cc261ac7470956 0x57c5974c378192 0x1bdc0ad86f2965f 0x291c4664b2f965e))) (q (q (w 0x291e3fe88430936 0xc2261cc73d12d9 0x30c45234309834a 0x4142234a4790aa) (w 0x36c06f81969863 0xdac4ee8c309877 0x2d9401789369863 0x277408288eb15ea)) (q (w 0xbe29e850906d6 0x1242082c5091861 0x1c5b0453d8782 0x27d440048eb8016) (w 0x25645a185c493bb 0x93e12789568b8b 0x24dc2c183c11611 0x23343a549f586d6)))) (q (q (q (w 0x76c28d4b4394ce 0x11544314b61836a 0x2bb44304c318e66 0x2c460418b1095db) (w 0x27f25dcc5031771 0xb0c18449fd851e 0x2ba62628ae88613 0x1afa5a5c1a51695)) (q (w 0x13f431d46bf89fa 0x2fc64198bf08c77 0x2f82334c15d0cd1 0x6344e04be182ba) (w 0x27062dc8ae8831b 0x285a0dfc1bf056d 0x5b419c415582aa 0x64e1008192856f))) (q (q (w 0xce62778af108f1 0x1d6a50bcaeb0ffd 0x55c37a4ae981ee 0x18c0a8812c95d7) (w 0x1e0438988790eb6 0x29ae5358716825b 0x2bc63bd814f0ea9 0x2bae535814f15d5)) (q (w 0x28cc27782df0671 0x218422d873085bf 0x1d4407b88709467 0x30fe25b84ec987b) (w 0x1ffe3ff84531005 0x22f44508569109d 0x217c22d872e9143 0x22ac2b188a2917b)))))) (q (q (q (q (q (w 0x22bc2b188a69147 0x221c2298868914f 0x202c2b1880890d3 0x1d442b187529883) (w 0x21c42b188729887 0x311e031870a988b 0x1d32578caf10e65 0x2c8c1504c49829e)) (q (w 0x2c8e330892b05ae 0x25f408281d5005d 0x1004246402f97be 0x313607782d69897) (w 0x25cc0334c4f85ea 0x94c0df4c5180ba 0x31442778c5389da 0x212e2b2884a98a3))) (q (q (w 0x29ac39d81630ded 0x15744044a6b95d6 0x157443e4aeb901a 0x114c4404c559102) (w 0x229262bc8b310c6 0x1ffc4084c598aba 0x28ee0af8a3a98b7 0x1d9a62ccc591165)) (q (w 0x1bf262ecc2f1606 0x5cc38f417182e2 0xc8445f4c5f8ff2 0x4260848be698c3) (w 0x2f9e1b1893b06b5 0x12441f484951581 0x5c43904ac18926 0x3096612876698c7)))) (q (q (q (w 0x15da1fdc3fb0b39 0x1ad4357867511aa 0x15e42ba8b288aef 0x1cea2bac57709c6) (w 0x5b6612816d02c2 0x15de40b81610ed5 0x2092594c4c3091d 0x12a612c8230ac6)) (q (w 0x158c007404b80a2 0x2e6c00040518d02 0x31962b1872e8d03 0x1edc1ad4c678e62) (w 0x31a619086808f6f 0x1cc2635c56b1011 0xf0450c4c6d8ace 0x2c241ec834f06ae))) (q (q (w 0x31c615f8a2c98df 0x160a639c3210001 0x15ac41145f58bea 0x31de2b4872498eb) (w 0x2e9a141c2830e7d 0x212c44f473f844e 0x20b425587449097 0x9960f7826498f3)) (q (w 0x213263dc56b18e5 0x212e42585630ad2 0x167a63ec3250001 0x1bca63fc0b5016e) (w 0xd6a640c17502e6 0x5844104c838846 0xbbc36a47758eea 0x2a9c59d4c858cc6))))) (q (q (q (q (w 0x321e1d08a249677 0xfea644c1590e49 0x1341ee43fb8b72 0x2408a8a129917) (w 0xe961d2848c9427 0x69410589591481 0x1eda246c4b716ae 0x18125abc46708d6)) (q (w 0x2d5a0cfc19f0a06 0x14142be4b5788da 0x65c4be45038a06 0x18661b588ed0c32) (w 0x17aa1d2c3a514a9 0xe8450d46c98d92 0x3236063873091db 0x512509c3a71425))) (q (q (w 0x27f45fe41458186 0x323e0618a6e97fb 0x268410d80250379 0x14ac2c28521072a) (w 0x24dc1df8a34804b 0x324e2a88b2a9923 0x1cb20b4c1690de5 0xff452a4c9582ca)) (q (w 0x5bc37a4c9786aa 0x3645fc46f582ca 0x5a60b4871497f3 0x326627a8927032d) (w 0x16a64dc5a30de1 0x16e0498099040a 0x166a04cc9871175 0x8162f081dd145e)))) (q (q (q (w 0x2fda1b9c52906e5 0x7445824a2f8a06 0x7465ca85290a36 0x1cca5cac89106b5) (w 0x28ac64b4bf7856a 0x5a637a8168993b 0x21e237ac9d50fb9 0xefc1d44ae995d2)) (q (w 0x20942b288168753 0x27442af88a8993f 0x21cc42d884c9943 0x8ac33681e51182) (w 0x2f43a9422b8662 0xb6417a87470e96 0x2d0c318866312de 0x26443c24b43973a))) (q (q (w 0x230433686310dd2 0x2b660048ad88f0b 0x1a7c651c1010905 0x14ac4254ca5919a) (w 0x329e2818559098e 0x32a642485651119 0x329459983e911e1 0x291e4218495148e)) (q (w 0x1cac5d4804f0ee1 0x2be2027c7e710fe 0x15943bc870b0202 0x13c61986b50c6e) (w 0x32ae2b288729867 0x23243b84c339866 0x2112464cb2f0e56 0x58441245778aee)))))))) (q (q (q (q (q (q (q (w 0x32be3bc8cad90fe 0xfca658c15b0e65 0x19b4337892b0dd2 0xafc60589d91742) (w 0xbbc4298725098e 0x210c40b846d08d6 0x211442688551092 0x91437e4cb3892a)) (q (w 0x1d9c0958af90002 0x5ac1138ba70e8a 0x20b417683308257 0x18dc30b812b0eb6) (w 0x5ac05e86a50cea 0x914382412b844e 0x1e141158af90002 0x21e440d8b9d05de))) (q (q (w 0x1c2a382c2270ede 0x8ac57c8001048a 0x22bc41282ef0f0a 0x1c140b5812b0ef2) (w 0x140c0df84c7044e 0x1d1a095c49508d6 0x11ac263872502ca 0x8ae4228849102e)) (q (w 0x1c161cd816b0461 0x1c143b781530e95 0x53c3b347859322 0x1e1265ac7450e42) (w 0x54c3a9478583ca 0x465a87850ef2 0x6fc2638a6b048a 0x1e1624a846b0a06)))) (q (q (q (w 0x8c412281e50001 0x240c1778101037e 0x21fc40e8ba90ee2 0x12543c2888710d6) (w 0x56438a47858456 0x20940b987309753 0x32e65f58000996f 0x2ccc4254cbb864a)) (q (w 0x32fe0bb84ee997b 0x1bc433685a11645 0x1c92660c2f51742 0x24ca661c853057e) (w 0x178c2d08529179a 0x33041538cc30bc2 0x534628493382a6 0xdd40618b43027a))) (q (q (w 0x1a8c15083e9088a 0x44db81e50cca 0xbd44998817062e 0x1dac3a38c0b109a) (w 0x330209ec8551086 0x22b43f781530562 0xc842b287790ea6 0x794382493382d6)) (q (w 0x216c12b8408936f 0x1d4c03781531746 0xbbc0b589b70ef2 0x24cc5f28cbc80df) (w 0x2b5409e806f0002 0x32ac64f8cbb092a 0x125465d8ad5027a 0x102618b8cb880df))))) (q (q (q (q (w 0xcc112406f80de 0xc8422382450ab2 0x402e80c30e26 0x23fc4e68af903c2) (w 0x26440a98705136e 0x18dc3ad8781113a 0x125445780bd0d4a 0x40c0812c83c3)) (q (w 0x18dc0f0882d062e 0x21e457480bd0d4a 0x125409e806f115e 0x2312037cad51976) (w 0x208a096cbd3018e 0x329c037413d8ad2 0xd3c1a884d280df 0x111e2db8aca83c3))) (q (q (w 0x3204395816f0e0d 0x1c4e192899a8e0b 0x291a3adc325151d 0x1114061804f1866) (w 0x2ccc65d82d1092a 0x1cfc2c1404f80de 0x134c35283c50cea 0x13c1f484251946)) (q (w 0x1bc2818559092a 0x21cc2b28842809f 0x212c64f804f0e7f 0x44818321131e) (w 0x13e0378cbb17d6 0x321442dc66f1741 0x103244ec845183a 0x1b9c00085ef048a)))) (q (q (q (w 0x2f4118892b03ca 0x125465681010736 0x3214158885a817b 0x159443f87ef115a) (w 0x2fac0008321113a 0x8c405e85768463 0x1cfc64f82ef131e 0x212c000824514ba)) (q (w 0x32ec037804f17d6 0xf8c3178af8809f 0x2f609e881680df 0x22ba027c409009d) (w 0x13c09ec8550aca 0x8c60ac86f2809f 0x328442643e382ba 0x30b4440440d93a2))) (q (q (w 0x13e027840c8c5f 0x210a379c17f09dd 0x14a42dc8750abe 0x198c36a4053810e) (w 0x26a36ac631010f 0x144c2cc409b878e 0x24ce220889d8bba 0x1d6c115c22b1965)) (q (w 0x4aa4e6c04f09b6 0x103426d822b0f0a 0x2ea2095c04f139a 0x1024095422b82a6) (w 0x10a40f0847a8257 0x10320f0c12b009e 0x134c1ab81e11666 0x212c095804f0852)))))) (q (q (q (q (q (w 0x21142b2887e809f 0x5844968ad28257 0xafc0f289d883c3 0x1c9442682ed02ca) (w 0x205c4298c0b0e8e 0x4b419087e086af 0x1dac1ab82ed0002 0x205c60587470e4a)) (q (w 0xda4048839486af 0x60c42587c50a56 0xa8c012409189de 0x14ac1b482a38a42) (w 0x24fc048893889a7 0x32ec02782d1099a 0x32dc43f4091881a 0xd5e2bb83568f0b))) (q (q (w 0x2c8a496c2ed137d 0x25ec33684d5085e 0x1c2c1588245065e 0xc84176806f0fde) (w 0x21fc3a988ad195a 0x2fac4c785650002 0x12540b58357193e 0x32ec048804f0e7e)) (q (w 0x1d340a9877080df 0x1032048c16d103a 0x140c5a8406f80de 0x13c037884b09a6) (w 0x20745e1877080df 0x1bc206416d98ba 0xd5e4a5813680df 0x1822269c34f0c59)))) (q (q (q (w 0x1c14631462d8572 0x166c14f8204937f 0x24e42978a0709ea 0x16cc2ee8be50c86) (w 0x26bc14282ca840b 0x190c191890f07f6 0xa7e5fc85b303ba 0xc8404d80530335)) (q (w 0xf1c0c282cb16fa 0xa14188820303fe 0x101421284d5135e 0x190c1d481dd1266) (w 0xa7c08d85b30bba 0xb44027806f040a 0x1dac4db877880a7 0x29b40338ba30ede))) (q (q (w 0xc440c280010406 0x9fc1e382e70642 0x13544d78257121e 0xdd45b5859b080a) (w 0x190c24a805309ea 0x134c14f85b303ba 0xb44027806f040a 0x814168829f0122)) (q (w 0x14ea029c04f00de 0x13d4478859b080a 0x14c5a8852f140e 0x17745f2864305a2) (w 0x14e027806f0b66 0x19e1768ac714cd 0x1be3828c631039 0x24e2029c40900a5))))) (q (q (q (q (w 0x134c23d409188d6 0x14c49f80910852 0x208dc2d1009e 0x2fac0df85210436) (w 0x2d441c7838b1096 0x46c029804f1952 0x66e47c88268237 0x46e204811b0819)) (q (w 0xa041888203037d 0xb4457b84f512da 0xf1402785b3135e 0x46c236842909aa) (w 0x2c8a0ffc40d00a6 0xb0c206420581ee 0x7fe08d804f03fe 0x12044108b590d49))) (q (q (w 0xa9c1cd82e70616 0x2234396896107d2 0x21bc424899f134e 0x12540ff8b5110f6) (w 0x46c237846d009e 0x1594405404f80a6 0x203208dc7fd00a7 0x1cea0ffc80b0ab6)) (q (w 0x32d4115871702ca 0x13e027811a853f 0x13a1bac5031665 0x200a027ccb9063a) (w 0x6cc521439b98be 0xdc40dc85228367 0x7ae0f582e487f7 0x22b223dc0c70e65)))) (q (q (q (w 0x5e427744d58aca 0x14ee64a874e82f3 0x212644281610efd 0x214a437cb551871) (w 0x2d3c5b248f989aa 0xf34557490f898e 0xf4427043cd87aa 0x24ac31b86ab0272)) (q (w 0xf361e684850d4a 0x89c02e81ad0449 0x197c199813b0532 0x12121eac6750c6e) (w 0xc643be49338d3e 0x267e4a68bd0927f 0x1b8e3718bfd0ec5 0x11b44f88503190d))) (q (q (w 0x26de53e8438934f 0xcb24e6c2430001 0x17742f185b703ae 0x8fc0798533040e) (w 0x253c21e49d197ca 0x24e451289d0929f 0x132425b87ad0a02 0x24e2280c5b3098a)) (q (w 0x11b45f285dd0a66 0x1daa280c5b30a02 0x1eb642087e114ae 0x217c3bb8a570fd9) (w 0x274651584e69083 0x1fb440482611081 0xddc56c83ac9083 0x135a1bbc3dd07b6))))))) (q (q (q (q (q (q (w 0x4ea26bc4e70f62 0xe8449b47b180c6 0x243e25c890e93b3 0x20a2521c2870595) (w 0x230c5d04a478632 0x19b45d34a6d91fe 0x3bc30388e494fb 0x2a3e03983dc91cb)) (q (w 0x38a557c0ef0271 0x1cd2071c0030012 0x2a433c4ad582e6 0x27c33c40a98826) (w 0x100c537441f883e 0x16f62de8aca8cf3 0x81e57b820714b9 0x2b6614a8615026d))) (q (q (w 0x314074809f026d 0x31656a8a46813f 0x1cd23eac5610fa9 0x316062877d02b6) (w 0x1f52523c1bf09d9 0x60462988b1062e 0x1f560628883029a 0x1f543878157127d)) (q (w 0x133427647d58e6a 0x23545a485d4927f 0x29ec4284ad58ce2 0x131c0bc838b0ada) (w 0x1df40628883112a 0x1d5c0b7870f02b2 0x1f54414873502ca 0x220c0ac877d163e)))) (q (q (q (w 0x1cd40b7870f018a 0x1df463e87d51052 0x1f54414873502b2 0x1d5e31b813a818b) (w 0x22aa2d7c6d10b5d 0x184c5df46d18ace 0x70c58647d58c66 0x220e051881a90a3)) (q (w 0x148a44ac1570e41 0x168c51641b7836e 0x9840778654945b 0x2be6130865495d3) (w 0x121a586c699021d 0x2ec3bf4b1f87da 0x1a7e34f84869647 0x60a599c3250305))) (q (q (w 0x296c5844b43941e 0x15442998a9c94b7 0x2a762c18a5d0b0a 0x2a742bd85db0bf1) (w 0x116448b84b08bb7 0x2f9417f84ba8963 0xa96152832685ff 0x2d4188800900b1)) (q (w 0x32c3ee405984e6 0x7d416c43118e42 0xfc437a41fd83fa 0x245e13089b68deb) (w 0x13aa4dbc3210fe1 0xa6a5a4c4cd02fa 0x23c42ee4b5984c2 0x154c07948f19596))))) (q (q (q (q (w 0x2e8e2a98bb496fb 0x14d44bb84f31585 0x40434f88fe9587 0x2b0c1038b929753) (w 0x4725dacacb0b7e 0x2c00385511512 0x81c57b8b55001a 0x2b0c28385bf176a)) (q (w 0x1422decacb0b7a 0x2ed6006800b000e 0x17742a98aef0b7e 0x2bbe281857d0bc6) (w 0x14d428185531769 0x140c5da4bc395de 0x1a025dacaef0a6a 0x2f0c5da8583047a))) (q (q (w 0x2f5408c81ea976b 0xc7454e8a0d063e 0x15442bd89af084a 0xc0417f8b511272) (w 0x2bbc2998503175e 0x1784142827f034a 0x309208ccbb50b7e 0x23046208c43125a)) (q (w 0xa7c1bb805d0276 0xc9434041eb8176 0x283406181eb0603 0xbfc5a88425153a) (w 0xa1415381a50bf6 0x15ec2df85e10582 0x140c299855106b6 0x1e645778bb50232)))) (q (q (q (w 0xa142d885db0c9e 0x14cc5da85bf0bc2 0x10c208cc50315de 0x7ae144819d07fe) (w 0x1d3208cc5bd0231 0xa2640e88030f52 0x207217fc56310fd 0x59e0b383778e0a)) (q (w 0x10c62de81191095 0x15ee06381590f95 0x205a096c1590259 0x1a2c0f445bd983a) (w 0x1141d9839f873e 0xb5c651848703e2 0x1b2c30b86a305b6 0x7c608085910d9a))) (q (q (w 0x2243c1591495 0xc7c3b64591863a 0xc4c0c745db9802 0x1a2c2ed88188d17) (w 0x126c26f45db831e 0x1b2e1428afc8d17 0x178a2efc2c70bbd 0x8223b6c5dd1486)) (q (w 0x8261ed83dd0742 0x155a3ccc3e709c1 0x72c59a4557834a 0x7618e801c925b) (w 0x15f4113852511b1 0xac1ee48d98b06 0xa4a28ec51d135f 0xb8c247401d803a)))))) (q (q (q (q (q (w 0x26a435e42938b2e 0x16740eb84230afe 0x16cc29a8ba512ee 0x17bc29f848485c7) (w 0x2e142e689b88b2f 0x1a9432f80d50e02 0xfb435082cd0d2e 0x17361df83d8859b)) (q (w 0x113622684510d05 0x1af633686d714c5 0x270a19ec5a30679 0x72400981f704fa) (w 0x3ac199809f01d2 0x8d431641c98276 0x9f6198832f0466 0xf6c1ee838b16f5))) (q (q (w 0x21d45e084848c5b 0x1dea4e1c495096e 0x8c01a4a438632 0x14841ee81d3011a) (w 0xd9427785e3072a 0x1ea2011c4730a5e 0x724197403582a6 0x7260ac8732811b)) (q (w 0x37e06d80df0d09 0x74e45784a10ea5 0x43c21d8c150edd 0x204415887f8821f) (w 0x1df406286b8872b 0x40440645e38fe6 0x1ef416a4a9d90ea 0x313a3dec6630dd2)))) (q (q (q (w 0x2c5c21d4aef9262 0x2e8258bc0cb15fb 0x25ca59acb851286 0x8040f64bb580f2) (w 0xfda025c2250096 0x80621d843d0822 0x1cd2112c3171359 0xf5c21d4411855e)) (q (w 0x1b4636880008e6b 0x25cc43249ad864a 0x23fc47a805d1787 0x2f364d6877d018a) (w 0xcca5e8c55b1155 0xcc0254bd58822 0x1e42c2858307ba 0x1b44019c321048a))) (q (q (w 0x2025cbd11162 0x3545e14bf98ace 0x2f0c208899c9787 0x26b43be80c51146) (w 0x14a420c88b697fb 0x146c36784198a4a 0xa6417481ad0c7a 0x19b42088ba1065e)) (q (w 0x18cc46088d50c26 0x1ecc4498bc30276 0x228c4d6877d018a 0x22c45fe82350466) (w 0x3145ea48b789e6 0xd74100886497ab 0xa640d6852312fa 0x3e422186910822))))) (q (q (q (q (w 0x1e943498bcd026e 0x3143d9883d1182 0x148e4d6877d1786 0xba432e8ad90c11) (w 0x10440c6832f052e 0x19b43148bd50466 0x17c4518bc30a46 0x224c41e88b700c2)) (q (w 0x26b43be80c50f66 0x106428d452389e6 0x34414a81388833 0x1b3c20c88a2916f) (w 0xcbc11982e90c7a 0x1ecc44983331742 0x1066062862909e6 0x182431b88b707a9))) (q (q (w 0x106411982e90dc2 0x18a42088333065e 0x3143d98893107a 0xc843f989ad0efa) (w 0x228c4be8864818b 0x31433688c10bc6 0x148c02e82210446 0x22ac5fc83210fe6)) (q (w 0x22c440789ad09e6 0x241c025870f17a2 0x20a418b86d08097 0x181c198404b8096) (w 0x18dc0618136818b 0x88e1578a948443 0x104615781590291 0x106606a894f0d71)))) (q (q (q (w 0x2202291c8831031 0x16dc60645e39862 0x32c21d46078582 0x299a31ec4550c53) (w 0x13dc49c46cf95de 0x140c2778c3f09da 0x101406d84488e1f 0x32243b5477d86d6)) (q (w 0x1fce6178bda8f67 0x139a407c4bf17c5 0x137a40cc35b1352 0xfe42c9482988a6) (w 0xabc398483d86a2 0x64e282819290cb 0x14162dc83fd0b39 0x2552441ca8f1301))) (q (q (w 0xf2c650489387d2 0x22ae2d985989147 0x2702218c2c30861 0x12fc54348b786aa) (w 0xe964c483a4920f 0x20f2111c1590445 0x140c2ac435986b2 0x20f62818a188ab3)) (q (w 0x13024aaca011559 0x54c47244c18316 0x24b627d892c91cb 0x17f2441c0031105) (w 0xa2c0f549898aa2 0x2a61a280a883d7 0x162087c433021d 0x68c17140598502))))))))) (q (q (q (q (q (q (q (q (w 0x18c11680c48347 0xa2e4f08438818b 0x2ae2171c45304b9 0x1d8a4d6c5fb078a) (w 0x249441449c193c6 0x1d9c3b8832f13c7 0x5ee183817a9403 0x1caa183c5b51139)) (q (w 0x1cf244ec1251892 0xc5c6564a198506 0x40418e880a952b 0x42b2873f079a) (w 0x28a46114aad8ada 0x411e8a95155a 0x4ac2b2840d0ada 0x120e4848482952b))) (q (q (w 0x1b5617786d51201 0x1dac42181010ff9 0x1014138859e9213 0x2126424882a955b) (w 0x1f6a4e0c9c10efd 0xac44594395872a 0x2b3a56cc7f1104e 0x2e82105c0390416)) (q (w 0xbbc0964aef8562 0x1d0c17d88129787 0x16ec3c149919322 0x124420584928f07) (w 0x87428a85848817 0x10de17784368a2b 0x208a084c3a70211 0x1dda5e6c8270aba)))) (q (q (q (w 0x7325e8c7ed01aa 0xfa421c41cd8852 0x2c161208b0497ab 0x2f6e05b80b51235) (w 0x16ec1418c830b39 0x34580811c97c7 0x2c39e800716aa 0xf84251400797c6)) (q (w 0x1dfa005c4df09c6 0x7e2006c717057e 0x322c508411d8702 0x26241ad41f986c6) (w 0x27242f7438196a2 0x26265938b1c87c3 0x1dda4e4c9a713a1 0x7345cf49d18ad6))) (q (q (w 0xfb45344a118a52 0x2c062b5859094d3 0x24e45ca855d1111 0x24ca262c4c9098a) (w 0x217c397833701e2 0xcde3bb88710ea2 0x1a9431b8a4b0e65 0x12dc2668bc11386)) (q (w 0x218c1c584ef029a 0x24ce45084c506c6 0x2cca4e1c31d1881 0x2e6c00088070486) (w 0x140c49c838d0b0a 0x12dc26683a90e1e 0x24cc192877a8753 0x201e1cb83a9117e))))) (q (q (q (q (w 0x140c49c83631809 0x157419283369267 0x13141b18807117e 0x12541cb83a91142) (w 0x319a19bc4b7099a 0x22cc3f8895108b6 0xfb445889770642 0x218c3bd8bc10906)) (q (w 0x12dc266849510ea 0x1741c6836306ba 0x22fc19b83db0106 0x22841c584ef029a) (w 0x22f44a843a9898a 0x25dc19088a50fda 0x1ddc0788483131a 0x1574438875110be))) (q (q (w 0x20c277814d0752 0xd8c1c6838b00ba 0x228445f84c507b6 0xd7425b84cd092a) (w 0x87c000438d866e 0x10cc54585851736 0xcdc552893307b6 0x121219bc84b071a)) (q (w 0x2c24425438d8d3a 0xcde19b84b70992 0xea63a7814f0e59 0x20943f789df1159) (w 0x131615888d88907 0xcca34ec5650ea5 0x5ac3a1474f82a6 0x208449c416b81e2)))) (q (q (q (w 0x2e740b58800900f 0x1c2c0a8875282d7 0x1d7e3af81369163 0x24e245ec55313dd) (w 0x16cc0ee48d98a5e 0x1a7634e87469267 0x26363a382ed102d 0x1cda4efc45b0d79)) (q (w 0x206a599c82b17a6 0x2e2a5cac729055e 0x30643f24b9d8aca 0x21dc638872897c7) (w 0x1d5242bc8571036 0x1dfa5fec77b02a6 0x112c3454b47968e 0xf7402686189803))) (q (q (w 0x205a026c64f126e 0xf3c46e46198f66 0x1aac31986970876 0x47426f47b39182) (w 0x1aac198832f09c2 0x18c4460862b0cda 0x25c4150411d85da 0xd4a150c3ed0146)) (q (w 0x8fc1ad48dd8b12 0x2f94142886e92e3 0x21be01c86431266 0x24ce17689d70069) (w 0x13a369c4cf0da5 0x17f425f83bf126e 0x28d402749d78aa2 0x282c5ba81bc97cb)))))) (q (q (q (q (q (w 0x16ec2fd8be50802 0x14844d0821b16aa 0x14ac5af89a9117a 0x25844eb835b06d2) (w 0x275e1278c28837b 0x1dc25bac1650e99 0x107a5f2c7e70caa 0x131c5104c05870a)) (q (w 0x21be105886e9443 0x16cc3218a2508ed 0xf8c44a86fc88ef 0xfb41668ca287c7) (w 0x22562d189b88c87 0xc844dccafb0001 0x1de424387309817 0x253450c486190c2))) (q (q (w 0x26b62d989ac929b 0x1dec54e84870e65 0x3066294864a9433 0x306460ec3211355) (w 0x230c4664c1998d2 0xa43014c299742 0x1ddc60788708053 0x15ac43e46038ad6)) (q (w 0xf161e28586985f 0x1cea619c315053d 0x19d42f3422b8456 0x2e322f3c69b0d26) (w 0x245a2b9c5730af2 0x1dc4b9457987da 0x24964928ba0922f 0x2e3638582391049)))) (q (q (q (w 0x30e64758b55146d 0x26be1b589af12f9 0x25f44ca8ab106d9 0x3126648804e932b) (w 0x233229ac5351269 0x3645374935818e 0x1fc03d8197080a 0xc1c2204c4f92e6)) (q (w 0x1dfa183c46906b6 0x22b24edc9db064a 0x18414a4c518ab6 0x2622629c13b026e) (w 0xc74025498982fa 0xc0c2a985fc8097 0x291e52384ee98bb 0x1b4260bc219182d))) (q (q (w 0xad414c404b8096 0x153c32686c08da3 0x1541cf41e983d2 0xb6424281f3007a) (w 0x18ac331896f024e 0x15622d8628807b 0x10ea093c62d09dd 0x7ce319869711f6)) (q (w 0x7a20edc1db12e9 0x12140fa8045076a 0x2e9c336892b086e 0xd3c2a8883c808b) (w 0xc5419087be83d3 0xc845fc41f58ac2 0x2caa22dc731073f 0x90c0a687210dea))))) (q (q (q (q (w 0x439989f509da 0xf0422d85670ab6 0x319c49b83a1077e 0x1cdc50d844b0e62) (w 0xefe396872508da 0x153e2b689cd0e41 0x1a942c186750c89 0x2c5407b84850a92)) (q (w 0x17f2314c2ef0942 0x2a641df42e185c2 0x18ae580872e877f 0x2e82322c56b0e35) (w 0x1c8437a871707c6 0x1c9418b83250066 0x19d42b585690002 0x1254323464d8e3e))) (q (q (w 0x418b84e70e42 0xefc32686ef0ad6 0x18ac38f872f0e72 0x2c40a180e08c8f) (w 0x28f45518b1d0b3a 0xefc39684b50802 0x106c10286e681c3 0x131c2a4871505ea)) (q (w 0x1254315871f107a 0x139c2d080e10e52 0x1ce432385a30096 0x81639683bf0e6e) (w 0x18ae1f581f90e31 0x384027864f040a 0x16842d1804b09ce 0x1cdc39c83bf0c8e)))) (q (q (q (w 0x38463d872e81c3 0x81663b872e81c3 0x23121a9c62b06a5 0x1c8438b8a5901e2) (w 0x30c0a6833b0286 0x10bc52985e1054e 0xefc27784e7084a 0x50e1218b4281e3)) (q (w 0x2acc1ed808f0c8a 0x1c54078835b09ae 0xd4c4e484c70e52 0x81427384ef0c9e) (w 0xefc396872f01c2 0xdac02640e18e72 0x3c645d8c48809b 0x2d6c515852b0545))) (q (q (w 0x139c220842501e2 0x89c494854e81e3 0x812121c585040b 0xc5c37a4205829a) (w 0x446a85d10642 0x15242f4856d0dda 0x90c29282050b06 0x12c5cf87370b46)) (q (w 0x28ac38a87291892 0x5340788369098e 0x1cb427384ef092a 0x38402687250e72) (w 0x12dc62440e1877e 0x193c31540f189ce 0x139c49c84b7009e 0x8161df872d01c2))))))) (q (q (q (q (q (q (w 0xefc121c33709cd 0xefc5d842a381c2 0x24e4273433b81c2 0xefc070872d16ca) (w 0x386102833b0546 0x81643788d912ed 0x13aa151c55b0e61 0xcee0a6829f099a)) (q (w 0x3841a9c2a30e65 0xc94636871a81c3 0x125c24c895e884b 0x13ae4d6804a89af) (w 0x153e1ad836314f5 0x109639584251605 0x12a2f4c7cf0095 0x1943f04087810e))) (q (q (w 0x32c3f8462b8df6 0x12dc52d46458e66 0x13bc04884ec8c8f 0x15e606585788123) (w 0x382326c3190ef1 0x15442ff464f818e 0x12dc24745ff8992 0x7442ef84f28d4b)) (q (w 0x2aba2efc3150a52 0x18c0778151073a 0x167e2cf804a82a3 0x12a360cc9d0095) (w 0x193c16447159236 0x7e234801e8593 0x2094327c55b104d 0x191e26486468e33)))) (q (q (q (w 0x111e10384471871 0x18dc34987350d71 0x1c6e06a86b50d56 0x165e4b786e90b2d) (w 0x21544218c0f0ff9 0x2c14000472d8ada 0x32c21283108e6b 0x1f3e21287208f7f)) (q (w 0x1d9c3c0890b0ec9 0x231650c88269177 0x1c5a118c2310ded 0x576118816f02ba) (w 0x25720b7c1011305 0x1ecc09d83d707a2 0x236606484550463 0x12a200c4010095))) (q (q (w 0x16dc025426b84d6 0x16ee2dd804a8b6f 0x12a2cdc59b0095 0x167402545998b32) (w 0x23ee482804a8b3b 0x12a279c58909e5 0x16cc02545958b2a 0x16e62dc804a8b67)) (q (w 0x12a1fec3fd0095 0x10140254407880e 0x16d62da804a880b 0x12a138c2710095) (w 0x280c025426f84de 0x242e2c489ec920b 0x12a48dc58912b1 0x2b3c0254347868e))))) (q (q (q (q (w 0x9a6134804a9253 0x2aea45bc8b70095 0xaec02549598b12 0x25765b5804a8577) (w 0x2e7a4baca3f0095 0x16241d549838b12 0x26b65e3804a8757 0x2a1a4e6cb890095)) (q (w 0x1a5402549ed8b12 0xfae1f5804a8d2b 0x12a19ac3350095 0x1f4402547d38fa6) (w 0x280e511804a8fa3 0x12a0efc1df0095 0x1724025496d92da 0x2866551804a8b93))) (q (q (w 0x2d2a511cb790095 0x16245b14a3d8b12 0x294e55c804a947f 0x170a52ccb6f0095) (w 0x2e9402545c38b12 0x1f363e6804a94b7 0x12a543cbb90095 0x2edc025492f925e)) (q (w 0xe601c804a9533 0xba3cdc79b0095 0x16242e2402f8b12 0xc262c483088b8b) (w 0x241a393c7270095 0x162424649078b12 0x284e2c48a12891b 0x12a551cc7f0095)))) (q (q (q (w 0x325c025404f809e 0x2ae6625804a9567 0x12a04cc0990095 0x22ac025432d865a) (w 0x25de4bb804a9157 0x12a280c5010095 0x68c025499f933e 0xa4e149804a8347)) (q (w 0x203a303c6070095 0x1414025480f8b12 0x1df63be804a8a0b 0x102a55dcbef0095) (w 0x82c025440b8b12 0x2b3e5ed804a8417 0x12a0bdc17b0095 0x2ab402547838f06))) (q (q (w 0x1e003804a955b 0x12a36ac6d50095 0x6f40254b019892 0x1b4e369804a837b) (w 0x284223bc4770095 0x313c0254a118b12 0xc1e183804a9607 0x243a437c86f0095)) (q (w 0x3c402545898b12 0x816102804a81e3 0x1bf2025c4470095 0x66c40644479776) (w 0x5c60b98170921f 0x2c5620685291095 0x128417a83f305b1 0x1e945c243f381ee)))))) (q (q (q (q (q (w 0x46c5a5c66d1687 0x17ec2a885c096b7 0x21da0d4c1a90bfa 0x4c22e0c86b08a6) (w 0x26f443940c18182 0x2ac08f812e8263 0x1fbc2ad87f08157 0x4be0b98424823f)) (q (w 0x2afa212ca8d1019 0xd2a4deca4b07da 0x5cc37c434b8992 0x53c37c4a8d82b6) (w 0x1be638e874102ca 0x5cc3f380111691 0x1be438e83190fba 0x56c49f87e6957f))) (q (q (w 0x1c7437c8abf0ec6 0x2c6c37d46f9829a 0x1f7255fc3190df2 0x1be437d8abf04f6) (w 0x1be60a684ee84f7 0x2a343f34abf8022 0x13ba546c71d157e 0x1d8255fc01102fa)) (q (w 0x5fc2764761951a 0x2c6c2658b1c9637 0x15ac3dd4b1b82fe 0x4402687ed063a) (w 0x2d8e5f085909693 0x2d263b18b490dc6 0x1744958bff07b5 0x1f6c3b08a6d0cda)))) (q (q (q (w 0x13bc0bb87631692 0x133425c87f70fca 0x2afc37d8a8d092a 0x1d8637a87dd0022) (w 0x1d825a4c01109cd 0x1bce0088b490de6 0x32fa35bc6b70f75 0x15743f847618022)) (q (w 0x13342734b658fda 0x89c2a4843696d7 0xc7411f80f30fb6 0x15ac3f087bb0de6) (w 0x139c24a84c70ad2 0x5fc3ee8b6b0fee 0x1fb40088a8d0fd6 0x8fe00884ef16ca))) (q (q (w 0x1fac27280230de5 0x139a21bc23f0022 0x1fac11f80110b12 0x1f945b4848a8b13) (w 0x2d2426684b91306 0x1fac38e8589003a 0x18ac11f8011151a 0x1f842af87f1157e)) (q (w 0x8fe21b87610ec6 0x1a7221bc4370165 0x32e2245c73f093a 0x26ca2c4c583047a) (w 0x160c2c4823d0c8e 0x131441245898a0e 0x2d440b38567115a 0x92411e89ef0002))))) (q (q (q (q (w 0x141c2d085830496 0x13162c484db0b66 0x82c52982030be9 0x15f22c4c5530a0f) (w 0xac44dc45f59532 0x22b234ec9b305c6 0x17e42d0869d17f2 0x92411e820302ce)) (q (w 0x130c24a85530496 0xa3c00e8583096e 0x69c25d85f50aa6 0x2b8c2fe45f58aa6) (w 0x141c2a985f50d3b 0x3cc25d45078aa6 0x10c2079c553034e 0x212c2bf83cb0bb2))) (q (q (w 0x154c2fe896b0406 0x28f2079c0f3154e 0x141c079857f95c6 0x1b5c051885681e7) (w 0x2e1432e87a50d32 0x741cd88e90f7e 0xc3c26945d9851e 0xc2407985d88beb)) (q (w 0x25622ecc14d09de 0xd442a98a3d0bea 0x59c12585828beb 0xc242a985c70ec3) (w 0x17642d0814d09de 0x53407984ef0bea 0x171e1878a3c8613 0xe3c2c382031479)))) (q (q (q (w 0x69c214834b06b6 0xc2448d8aa70aa6 0xc0c2e14309834a 0xc0e2a98309034a) (w 0x5d41ad89ef18e9 0x30ba184c5f90b72 0x1c221a5c35b13de 0xc241ad89ef0ad6)) (q (w 0x17e42dc81a70696 0x8f400083030aa6 0x154c2fe84d10492 0x9242c143099452) (w 0xc240b342498aa6 0x92c51441678492 0x13241ad416782ce 0x22f427b884a8613))) (q (q (w 0x16e40b384ef0612 0x154c0d385fd0bf2 0xe4c181814d01e6 0x69c04841678aa6) (w 0x28c2181c167029a 0x240c2be8a0716ce 0x13c580824b107a 0x154c51e85fd0b06)) (q (w 0x59c57183030492 0x9244ea416781e6 0x53409f416782ce 0x59c16187608607) (w 0x14cc5de43098aa6 0xd2c5a88ba28697 0x26fc1a5c553034e 0xddc0b382c30612)))))))) (q (q (q (q (q (q (q (w 0x59c16183090696 0x59e0d381670606 0x2e8c0d38b7d16a1 0x2aac34043038b8e) (w 0xc244f783808613 0xc3c18186d3034e 0x2b343b243038aa6 0x1d0c40088030ffe)) (q (w 0x4ca184c28f003a 0x202c07b87a905da 0x3de4398753104a 0x1cba1a5c5250ba9) (w 0x2e6c2c84377855e 0x270c000438f9012 0x21c7c38f0ad6 0xe4e2a9856b0d66))) (q (q (w 0x198433689cb0661 0x1d4441182ed13d6 0x59c2a98393187a 0xe3c07982490606) (w 0x92631a828882cf 0xcba144c55315ed 0x15fa1c7c5d111ae 0xe3a0b3c1670512)) (q (w 0x131441e42898562 0x17e40b384d314a6 0x28a410185fd01e6 0x2fe20b3c3030aa6) (w 0xc0e43f8203864a 0x24e21c7c33702cd 0x59c1c781a7117a 0x17ba0b3c5530d3a)))) (q (q (q (w 0x18fc31c82f30a9a 0xdf401083610d0e 0x5cc39741a7838a 0x534387887d06fb) (w 0xe4e19087ec871f 0x2cb457e437786ee 0x2ebc19288091082 0x59c0658b051706)) (q (w 0xddc45583210fda 0x25c4397885f0846 0x22244bd81bf08d2 0x212c5fc838f09ea) (w 0x227c2b284310896 0x31c1928776837f 0x2e1412b8a5886ef 0x2fe427a8377052e))) (q (q (w 0x2ebc1c98809113e 0x1e9435884df092a 0x112c199866d0ce6 0x212c1c785650862) (w 0x8f41208b83044e 0x2fe41618823037e 0xabc1c94377913e 0x2fe443382c31046)) (q (w 0x30f458f4393913e 0x267c1cb8809061a 0x2ebc2ff887110be 0x11b4238847313e2) (w 0x24ac19b8a25134e 0xccc1bb866d10fa 0x159421888890726 0x16fc113884b071e))))) (q (q (q (q (w 0x6fc11e82411706 0x2fe443382c31046 0x1fb20dfc72f113e 0x4943b842c38ac6) (w 0x1f145cd4125913a 0x426884cf06b6 0x4944648253062e 0xc2c4b0437782da)) (q (w 0x4941bb887b0eea 0xc4c387d886ef 0xe4e1c58944871f 0xddc0b682251101) (w 0x1d62214c135099a 0x11c63a587430c86 0x53c38f82a10e51 0x60409f844b08e2))) (q (q (w 0x9ec1648a6b029a 0xc4c2ed889d062a 0x12dc24a8135053e 0xea458e8135113a) (w 0x4d40a6889d0992 0x53c0ad8428829f 0x6042b087328303 0x5b418b800106ee)) (q (w 0x53e09a814f099a 0x60638b83190f9d 0x9ee266831906ed 0x9ec52185611241) (w 0x14bc28d427b829e 0xd6c278850f1046 0x39c0d6882113f2 0xa6c1578b950dea)))) (q (q (q (w 0x39e130828f170a 0xea629181731679 0xf4c43e8a891089 0x10f424084f10a1a) (w 0x21ac1ad83ed1842 0xea422a88e910f6 0x196434c86a30d8e 0xa3c3df80e70cba)) (q (w 0xc8c54640e78bb6 0x6041cd80e70753 0x53c26784c309a2 0x133413d816d092a) (w 0x9ec18f816c81cf 0x1c4a073c4cd01ce 0x208440e81710a9e 0x133c266816d0f9e))) (q (q (w 0x21120a7c0e709a2 0x5cc43d854f0eb6 0x5b43e7814f0e0a 0x133c26880e704f6) (w 0x5cc5ba40e7899a 0x53c56e881c829f 0xc744cd414f8f9e 0xc4415087f914f6)) (q (w 0xe2c50d85db0646 0x58c37e81790896 0x1d143908807122a 0xa7c24a85e51042) (w 0x39c0a784c909b6 0x394023814a82e3 0x2faa023c05b0126 0xc94000804700ee)))))) (q (q (q (q (q (w 0x5342778391051e 0xea40b4814f053e 0x24e40bc8a1b053e 0x13240b881690a76) (w 0x11e073829f029e 0x17a455180b1125d 0xb0c3f7405b8fa6 0x2f141708a1481cb)) (q (w 0x11b450d8347096a 0x39e34a85e90802 0x16c2f482931445 0x264072414f8fd6) (w 0x1fac2008a1508d2 0x254123818482e3 0x287c013862b0126 0x4e4061805d0892))) (q (q (w 0x23043b18a8d026e 0x112c26f86ab0222 0x13640ef83c71432 0x5c4076810b022a) (w 0x1f442008a8d068e 0x125426d87eb00b6 0x884506402792ea 0x9c26f84bf0d6a)) (q (w 0x286422580e70fce 0x45408881df0ec6 0x1fac02d8401151a 0x147c0724027892a) (w 0x24bc5438a0b0062 0x392018c4010fd6 0xc43c4831d071e 0x17a41388401142a)))) (q (q (q (w 0xc64ba87eb00b6 0x53c01880ed004d 0x100457a84f4804f 0x9e0598011004e) (w 0xc6095845311f1 0x304c56582871871 0x1db204ac241047a 0x251c44240e79586)) (q (w 0x9045ce8b928223 0xac41974115881a 0x5c61578352829f 0x23720b9c5a31389) (w 0x20b20c0cadb06e6 0x53a0c2c9911412 0x114c2ba41df93c6 0x156c44642218562))) (q (q (w 0x175211ec5031122 0x9c621c824792a6 0x8f40fc88ef07b1 0x2334080869e83f3) (w 0xa1e17f887c84f7 0x83a014c029032d 0x2094405875305da 0x2fe4623429397f2)) (q (w 0x58441342a18002 0xb864fd83308587 0xbfe3bc87b10e15 0x1fe2188c8691171) (w 0x21c20c2c1851322 0x26221a3c8750aba 0x8f41ad4373847a 0xe3e11e893886b7))))) (q (q (q (q (w 0x286a1c8c23d0975 0x8f4512439b847a 0xf1e11e8af28753 0x293a1e9c23d08d1) (w 0x8f44d64429847a 0x11c611e84bc88d3 0x139209fc23d027d 0x8f45a844bb847a)) (q (w 0x12fe11e873c897b 0x164a262c23d1405 0x8f43eb44c9847a 0x11fe11e847e899f) (w 0x24ba268c23d16f5 0x8f43cd44d3847a 0x139611e854289b3 0x1eda278c23d0aa9))) (q (q (w 0x8f45ab4503847a 0x143e11e8c868a1b 0x23b228fc23d17cd 0x8f404c4523847a) (w 0x14ee11e8a2a8133 0x131a2a1c23d169d 0x8f42d844c7847a 0xcb611e832c8a9b)) (q (w 0x2c722a7c23d0c59 0x8f41044555847a 0x15fe11e885c8413 0x27222c3c23d11d5) (w 0x8f41c04593847a 0x73611e81cc8703 0x1a084c23d0211 0x8f423b4007847a)))) (q (q (q (w 0x49e11e812688ef 0xc1a2d8c23d1421 0x8f461c4307847a 0x171e11e8a208b87) (w 0x812048c23d0121 0x8f43604205847a 0x17d611e88188bb3 0x12a29bc23d0a6d)) (q (w 0x8f4323404b847a 0x7e11e801e8bf3 0x2e3a2ffc23d1635 0x8f402d462b847a) (w 0x18b611e87c280b7 0x1b4204ac23d0129 0x16842ce423d8196 0x190e4618a668c73))) (q (q (w 0x19e0a980d500cd 0x1c52323c3030ee1 0xd5c3f3469d87d2 0x1cac5c381ad0192) (w 0xa9c42c8a890726 0x2c041bb81cd0202 0x1dc46068529179e 0x159418188810862)) (q (w 0x16cc01c812b0ab6 0xdde401887f10d6 0x2fe418b81b30595 0x16234fc87f0716) (w 0x10b40d18a49030e 0x25ac5cb899f0be6 0xc0c18b8881039a 0x177443f8bf90ab6))))))) (q (q (q (q (q (q (w 0x16cc2ee869f0b66 0x2f5a02cc28505a2 0x16643f80590a52 0xb1c40e80670c8d) (w 0x1d3429785dd0d3e 0xe41bb84c30722 0xa9c3f385b300b2 0x2e42cd405985a2)) (q (w 0xb4402c84f50b32 0x301407540598b66 0x1de205cc3b701d2 0xc5c5fc418797f2) (w 0xa162b2882e8347 0x2fcc163c3d30099 0xdde18e8bf88607 0x2f4c24382d3118d))) (q (q (w 0x197c39182d3855e 0xd0434d86750c6e 0x2054101876901aa 0xd061bb87fb0346) (w 0x24b446a85d5107d 0x89c119863314ba 0x88c48686ff04b2 0x1e4c02e80790822)) (q (w 0x2fe4284856f0692 0x1c8c157804d0896 0xddc3fd83411062 0xf740d18815050a) (w 0xd04418836b106a 0x148c1ec4349850a 0x31c13d88330692 0xd141a1872302b2)))) (q (q (q (w 0xddc3fd81a3102a 0xd04418804d06d6 0xc943b44285850a 0x291a142cbf9050a) (w 0xa1441c4341848a 0xd0e02e83dc850b 0xa1441b85631071 0xd16236804c850b)) (q (w 0x20e21a4c08106d9 0xa16142883b0ab6 0xa1614283210fbd 0x2aea1bbcbf91071) (w 0x17e4273442d87fa 0x21bc5cb83d2890f 0x30045a245dd8b66 0x1a7e1768c4c8c8f))) (q (q (w 0x1f021bbc20d06ed 0x1772142c377050a 0x2b1c09b4377809e 0x1ace46981388d47) (w 0x45a360c3f906b5 0x1fc208bc4910f8e 0xe7409b46d188f6 0x1bf40ab8766873b)) (q (w 0x1e620aec15d0e42 0x2af20bac17511a2 0x1bfe1428499092e 0x1ea206dc0db0cf1) (w 0x2fe4457470582ca 0x83445f4709841a 0x2efc4b9801c8e27 0x84c199866d0f4a))))) (q (q (q (q (w 0x2672391c05d0432 0x1b4439ec13b0cb6 0xca456c87f10e46 0x196c35c46d18e26) (w 0x196e06a8723133a 0x138a389c4d91169 0xf3c31e472388a6 0x25921e7c6330d2e)) (q (w 0x2b023adc4e30e36 0x220421986450bc6 0xb8617088268c8b 0x1d86206867910cd) (w 0x1da6413890f0259 0x1ccc3b6c77b062e 0x44c083810d01da 0x85c3e447758fe2))) (q (q (w 0x2abc3c9c213042f 0x20343bd80ed041e 0x2ff4089890f0eaa 0x4083810d104e) (w 0x1e6e18b88268f33 0x22cc413890f029d 0x41c0898acf062e 0xb623d8c3210fe2)) (q (w 0x22d417a85eb0a82 0x198c374866d0f62 0x1fc455b86311182 0x167419088630b42) (w 0x3b445489ab0ec2 0x1dec05b80b5015e 0x1d54089880d021a 0xc843ba40b5820e)))) (q (q (q (w 0x35410a8ab6816f 0x19e43f8886304c2 0x43cc8b91062a 0x1dec05780ed016e) (w 0x219c089880d021a 0x4340838af1016a 0xcbc0e38702815f 0x2d633a86170662)) (q (w 0x220415a815b04b9 0x112c237862d1166 0x12e444040b7892a 0x4363bd8af102b6) (w 0x2dc1f580991141 0x16742d0842f06b6 0x364058877b0e66 0x2bc2478a1509a6))) (q (q (w 0xc944d540d9880e 0x71e5c88c7c8227 0x209c10ac3171355 0x197c31b867505a6) (w 0x44c3bd42d38d6a 0x1ccc61884df05a6 0x101c057848f092a 0x1fc406c8863101a)) (q (w 0x2b442ce42d39102 0x1b3c31882570dd2 0xfae17a80d514ce 0x77413583190595) (w 0xb820eec59d0bc2 0x1bbc33a8319064a 0x5e40ee85a10bda 0x22d417a83eb0ef6)))))) (q (q (q (q (q (w 0x12e435283a90eaa 0x123c24a8a1505a6 0x218c4068407015e 0x14da0bcc7f101b2) (w 0x53420380af142a 0xc6461641dd82f2 0x7760bc81dd1102 0x5e40ee810d0e65)) (q (w 0x5e620380af091e 0x10ec2ea8511034d 0x1a4c37488d5047a 0x1c6c2d485ab0cbe) (w 0x1ad435586ad0d5e 0x43415a882905c6 0x35424a888f0f5e 0x22d439982850ef6))) (q (q (w 0x101c057848f1652 0x220443188b3101a 0x20a2086c0d918ae 0x2bc453381a791c2) (w 0x1254440810d0eaa 0x203420380af091e 0x218c3bd80d51166 0xfac45a410d81b2)) (q (w 0x12e4352875515e2 0x4343bd880d092a 0x218c20380af091e 0x1fc40bc811301b2) (w 0xc744d540d9983a 0x174a06cc0d9021b 0x1cca0bcc8c711c6 0x22040b0886311b2)))) (q (q (q (w 0x9ae2b6859083bb 0x1e4386815f0c89 0x122425c83db1102 0x57e14783250ef6) (w 0x2a0422584e70bc5 0x1c34431873302ae 0xc943bd80d507d2 0x219a0abc40310c6)) (q (w 0x1062165c0790412 0x12240af8af10d86 0x100c43183e902ae 0xffc16583250ef6) (w 0x12241ed4157815e 0xe844ff835a82bf 0x174433815f0922 0x26dc05783ff02ae))) (q (q (w 0x57e51f88b282af 0x2cd20abc1571355 0xb2e15780c702b2 0x203406c88270e66) (w 0x2ca445a81130ef6 0x26ac18b80af02ae 0xb4e549876c82af 0x26ac08981570e66)) (q (w 0x26ac18e89ab136e 0x55c135884e82af 0xb862b68c7284d7 0x2e4463943eb909e) (w 0xfae0ab83ea885f 0x209c38680650821 0x213c126817f02fa 0x2032c7f104c2))))) (q (q (w 0x194549856d0eda 0x213c1f587f10e66 0x364135880d02ae 0xf4448640658ef6) (w 0xc543f8875b079e 0x7742f1815b104e 0x218c3bd884f0e66 0x24c434f41dd9102)) (q (w 0x1940ee43cf9856 0x57c05b406582ae 0x11c41b4844108de 0x1ccc3f882d31652) (w 0x424784cf01be 0x19420188a11722 0x55c06c80af0012 0x32c77b04d6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,626464158805286995980201558130),(5,8276094665860160089353458796740640),(6,1116979573369020446),(7,80273610948714),(8,14564114486),(14,14362787926),(15,9335174015815440072885),(17,1121523315909451977),(18,8892371093802672767158),(19,986406528108871734),(20,1022430925001212042),(21,100067437764751),(22,118211594018951),(23,74962256293718162583183475),(24,1117015866715349079),(25,1085481322133446801),(26,11806208973589243486237),(28,1139547609687883890),(29,113812943519879),(30,4649849668905177246855952763819621033412083729),(33,1282437145588709876344517400990511179273355296),(34,1393949039022681677936019624959045249339228186),(35,1139532214645448737),(37,9187564043225642893426),(38,127008090284239),(39,995415378846400626),(40,126453636219014),(41,12482895930),(42,12618117929805699014681),(44,5132066191570108750079871444246587),(45,8338914727845095194738),(50,1080984317696565360),(51,26296534919090934823247901),(55,123158188392481),(56,1582191371073917348503010435743750),(67,1032479775902164654429017956383),(68,837768498281513018),(70,239478555724302879372056982676053456799775627191435274),(72,139103322169504),(74,9187564043225642967215),(76,69823546729544850863652978),(77,8597178146578054250641),(79,708186330525489717430808944659),(81,12618090910408166268950),(82,1121530463137489065),(83,282270278373146871828672757766),(84,2028471242300489109506482273075206),(85,4462669911486872350414054800588938),(86,1040449725315375251),(89,13825916982),(90,71946777714161043026866710741162213408),(92,209530010150096005081521412084636491548285924710367238),(93,9335174030106943537182),(94,126457663193152),(96,66497856869814173953056908),(98,19647258389713345988214801),(109,8523382168583600005267),(112,15101255704),(113,117658348609675),(114,15436529718),(115,626472924403049035414726246582),(120,9335092956520511103090),(121,1139543211574140983),(123,4422040718791956252649551070421024),(129,1825580289944514897476308764278790),(130,74962256293718162583183510),(132,986402131270672523),(134,1966267),(135,846816880043695580120248672326),(136,9298276029017134923869),(137,1966239),(138,927840491164524716),(139,66499000662538279307149450),(140,76473745654660274002067534),(141,13825949754),(142,390660774542806199975480254115423709274138),(143,16107618358),(146,123155906789409),(147,1013431426086076558),(149,15034073184),(150,2398346975798534291481),(151,123151812403233),(152,16107913306),(153,11843327642267988451354),(158,16913121404),(159,139104932864160),(160,1139547610761887925),(161,596749668300000188691945586832),(162,1040449725516537879),(164,16926990841650492131713038),(167,11806461178467179749408),(168,18136064221712409658892305),(170,3579078226246335963158),(171,1080984320984899696),(174,105563720646689),(179,139104395567159),(180,85771571175457),(181,8043618172539943247899),(182,123158188507169),(183,94905288935630121780789279),(184,131945757876279),(185,13873000950870357991480),(186,34155733486830477442940945),(188,299616551602849651702133833759),(189,1139531664957284466),(192,623997044324473768516387455091),(194,1135012671697158205),(195,11678236702),(198,2028404386284037923462673126735878),(199,14362820694),(200,91819019944070),(201,130304208887976),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,8855301932278463569979),(206,99515601338502),(207,9298276038363789746376),(208,136352328261814),(209,1581163),(211,10588976087196683132960),(212,9335137989766931775669),(213,4125806661722910743014263376384913609589063714),(215,11437526291494759424041),(216,10847144907794660253702),(217,1121523314097250473),(219,1040455772025577647),(221,8892371088853662244999),(222,626470506182407361891413753970),(223,139104932905062),(227,16107815071),(228,1080925487582421023),(230,1085495068377948360),(232,9187564043226314096814),(233,1134992875118633051),(237,127006882013353),(239,299610809352780439751368302624),(240,240188176272918688670088126495),(244,1139547061341700301),(245,544759813944144032382082695302),(246,102266125508746),(248,19109802617489906538005272892369387551),(249,10589363421503380185110),(250,12281847872),(252,968390482010357899),(254,1414190210337841178),(255,16107651130),(256,846853145309220564801958363154),(257,1302635),(258,9335174024612942643314),(259,136905372786861),(260,1040451924674601102),(261,1139547609687761010),(263,86742825904327641916506138),(266,1966273),(267,160950341171325654495018565647),(272,36574175444400187866800160),(273,2398324453952106733582),(274,1581169),(276,117269494144196338226946082),(277,711654507393851420),(280,240186967199484584104573526038),(285,2271877479334687806636249575604240),(286,11437526309087280939033),(287,1013409982253522998),(289,139103657795800),(291,1544801199621603384),(292,6490985159134950370192605347315744),(294,123709756276893),(295,132506654875817),(296,132506654679185),(302,36574286124867380446691360),(306,2312442299146564760276648040136722),(307,11289920815357093109778),(308,1121511768218574962),(310,1040455772629557383),(311,100617327632498),(312,36573843362474465589395478),(313,837769598330101906),(315,1044962122311000233),(317,27506087995559712257204246),(318,7870367244415686452791706793541649),(321,139102986346675),(322,67),(323,15436873824),(324,36574286156377732552253472),(325,42041297796418856933272514776873041942),(326,309521584070535900715809177632),(329,710635617852122287512660213786),(330,117570471193471488694116358),(335,105563720744993),(336,95667175546895),(337,925720),(338,475425196925401661345327464598),(341,123617129618052973334986786),(347,4612122915974116999197),(349,9187564043226247241842),(353,8855301908088200896543),(355,1121523315238363340),(356,123698749366295),(357,37783174906860529969782809),(358,859166961513258265664530341919),(359,3383667),(367,9150598490337226383520),(368,1499215),(369,36574286124867380379582496),(382,2515266397298923014271456770277404),(383,86444025922149901821804566),(384,1884319),(385,1121528813870309583),(386,1139544860908806301),(387,75264155635162102235725938),(388,4543799557759496850596632258363447),(392,9298276029016866521177),(405,117570471175457090184601610),(406,8043744285425212391538),(410,990912325082046578),(411,139103657795805),(412,1117016417008943264),(413,9335065929973333475361),(414,37783396492986989851140125),(415,67707889381477186628796509),(416,1085491216999776401),(417,13893156879),(418,1121523315909517519),(419,131956832157786),(420,118211392954503),(421,1693481561116835896),(422,14794739153262386675778),(425,1966104),(427,16926990787607296603275286),(428,1139531116678127770),(429,14228750536),(431,299616249518986732073845473305),(432,12027736546106405347334),(435,309521584070535900715876286496),(438,118211392684167),(441,123709487816849),(442,1135044011470151901),(443,76473745654661374050680946),(446,1035883995898322977),(448,9335137985368885264541),(454,1445706064028319770),(455,139103322218696),(456,139103053766856),(457,127008157278374),(458,9150449853955188408377),(460,2028466290842674116885172300431366),(461,123709622509772),(462,18136064199188913963876374),(463,1499243),(465,309521584070535900715808981017),(466,120960977617035),(468,136904298930380),(469,66499000716595771708375155),(477,1121523315976298665),(479,123709622509592),(482,1085495068377850032),(483,1139544861982859464),(484,138554640236685),(486,29319845736435318991872026),(487,29318849468124207614500886),(489,136903762043084),(490,8782716688776668839248514517295126),(496,37782916774041237999403034),(497,105562780213279),(503,1116992769119412278),(504,136351656190009),(505,940939013525403961419945697309),(506,282280555275775397087943393298),(507,12470512453668838203410),(509,1040455773166362759),(510,120410819158130),(512,120410953375858),(514,118211661160562),(515,120410684416114),(516,1687745),(517,8080637785666051260531),(518,1966286),(520,2398324455051618361358),(524,26297162157928485549760526),(525,14020088505352482938909),(527,16617236399593237087901235419493253126),(530,131955221282874),(532,9335174029560409325768),(533,1117027412326662344),(534,1121520566727778418),(535,16107815095),(536,1139547611097399374),(538,27506309415048039130251290),(539,123707273224246),(545,123615100291544634567647238),(547,9150449851753615007760),(550,123314123386405015691821122),(557,1499160),(564,9335174018015335997554),(568,121510733349021),(570,74960116241692341310070841),(571,76473745564587181741637746),(573,1080925486911315991),(575,76473081472792229632860314),(577,96723216019022085041291296),(579,1139537714419007695),(581,981897978934206557),(582,76473708689116182483411059),(593,123315045737123898500644930),(599,2515266406971510306941989988876316),(600,168796671290074395025922142542957067337753),(605,123709555277981),(606,139103053611165),(607,98968060395688),(608,262473513392659557448776220682),(610,9335038901779036323954),(611,123709890822301),(612,1139531116342476954),(616,121510599155912),(618,16643981391),(619,117269494288334069109948482),(620,9335174000970690699378),(626,1121520017105748125),(629,1139547608681250930),(632,136904298463389),(633,1859699),(634,1884387),(635,119861331747017),(636,1044962121573064870),(640,9335174030110500823154),(641,9335169526511208923336),(642,1139531116543623282),(643,9335137989215363416119),(646,9335137995266167873751),(647,9187491979034602627275),(650,8892371099848241635471),(651,512567325562958454493633200154),(654,70126220951337874474057905),(655,76472638732920062094139546),(657,8302021240799134081227),(659,13282160193960348811304),(666,136905372663977),(668,29319808829428677921341469),(669,123709890977992),(670,1067474072664383642),(673,1013431426757615773),(674,13651113095330942828587),(678,1139544860841803964),(679,121510599188622),(682,123709488201888),(683,1139547611030061237),(684,138554640236765),(697,37783101264017565484982304),(698,36574175444400737622622240),(699,8265069192108837552161),(700,284753715345052498620337020953),(701,2398324453952576544793),(703,136904298438801),(707,98967590600871),(708,1139547611097047154),(711,213862125977699),(712,1531950),(713,75264524637605818181214408),(714,134705409581170),(715,126035128862779262621941786),(716,134155586912370),(717,134155586650226),(718,134154512908402),(719,124258908258418),(723,262474119626695491017844785186),(726,297140974714950986839901093940),(727,14905527722240192970804),(728,76171514199764863985188979),(729,139104933027954),(730,136905641074802),(731,136905640812658),(732,139104664330354),(733,139104664068210),(734,9150512907648506642489),(736,9150593986729276547159),(737,9187564043223227007144),(738,9150688560678224183411),(739,123708481200285),(740,9298276030114096889970),(742,121509928083654),(747,1139544862251253964),(748,8302021238599506788466),(749,14362001441),(750,9335174030110165229682),(751,9187564043224099496110),(753,1080987070233444441),(755,849264650346164774728439889952),(756,1017933926738837618),(760,120410416398475),(761,1008905284121591904),(762,8892344074404670046384),(764,1139537714419048655),(767,123709488111773),(768,14351864145614343323654),(769,569518310358178036727345963040),(770,138554640236747),(771,9187564043223428407410),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,3514655),(779,3547451),(780,927847086958428193),(781,837701420219359255),(785,3449113),(786,3514649),(787,3547417),(788,596724881225056973188738842653),(789,123709823836364),(790,1013431426891849943),(791,1080987068757049377),(794,9150593972441799458873),(795,3547423),(796,115460667252850),(797,277331515939561726010775109666),(798,12618009843414642122777),(799,14499591248083033849922),(800,950361788171845811),(801,11843075425293813653526),(803,517287690242628605853346771535619414253600),(805,1044962121035997319),(806,12952879134),(807,131954281111616),(808,3186995),(809,132506990272655),(810,26296202859679909463449626),(811,2892087),(813,38385657287713872560659185595540832287),(815,3547447),(816,3383611),(817,3416379),(819,13872496542762679066649),(820,2398346971400487747601),(821,711649014735487006),(826,3547457),(827,571996609764109550677930729494),(828,8523382168583599734931),(829,14647165200672710262850),(830,3318099),(831,14942313105852063088706),(832,1884334),(833,15052993570294320398402),(834,1080944184179867760),(837,12987070831177367224352),(838,3187027),(839,702641815480746012),(841,3383639),(842,124259378307186),(843,3449175),(844,3514711),(846,1139547606868705363),(847,11584848044704326213661),(849,19647258430245742634549270),(850,1139534415481421978),(852,1116972981198831736),(856,3514721),(857,19647110820264355939172366),(859,100059182383134),(860,10551929453568162258958),(862,124528251295934270784405529),(863,277331515939597768003812868140),(864,986406530055766216),(866,7084382987553988771984),(867,3416435),(868,37783211994006760236449824),(869,136904768463029),(871,37781108803955435071840278),(872,5030631855493097532009655514169375),(873,1139527816330846322),(874,309519467786282299260091490318),(877,124829228345221518832894039),(878,27808651491856696255627278),(881,117659959279639),(882,284753715345052498618726211606),(884,3416445),(885,12214255663),(888,37783211921949166198521888),(889,9150598484287764537398),(890,136352328237113),(892,15101263905),(895,2515308503280075556285756197109812),(896,12617969311018801094687),(898,11806208973589243469849),(900,16912449583),(903,1139543211977072800),(905,616566682050100775016459026544),(906,1139547609016713330),(908,16107700288),(909,106690950599804599530684447),(913,12987052816778589241376),(915,1017933924591100018),(918,623987673857896919475488555039),(922,136905372278830),(926,160949132097927575430135726094),(927,14631419994),(932,113813010768017),(935,11806208971939439173661),(939,1950076232918024206),(943,27808651527870649867649046),(948,4868253730072292988437552492134425),(958,8523364149785433104498),(961,1139531664151781490),(962,123158188081185),(964,819735405792378934),(966,837749804301860922),(968,864771402066083904),(969,19647258443764787920977935),(971,8080601732130087682126),(973,131953140301888),(975,981883686357368922),(977,1008886590141939808),(978,3383607),(980,11806208973589243494429),(982,4340945741489597362302450498011150),(985,710606902247952746125117874198),(988,1134987379708313724),(990,126035128903319903525101618),(994,132506654941360),(996,19647258443765338347929626),(997,19647073926779507122053142),(998,8338874179505261527154),(999,123158187483160),(1002,10588822942266880737311),(1009,123709756252305),(1017,123158187483167),(1031,9335038907277064642675),(1044,12987052816778924843040),(1060,9150593972440189042721),(1061,1884366),(1064,1012672734756945604285275889698),(1069,131956026753114),(1072,10552501467350653476890),(1074,58278478815287),(1075,1966310),(1079,1139547609688113266),(1089,932353986195079307),(1097,15237960912789815353375),(1098,916113412467674390415538610231),(1100,1116991675178483832),(1105,1966159),(1107,16913318012),(1109,1139547610090717298),(1112,702640713820807199),(1115,1139542662221308018),(1117,792357794553666578273781809182),(1119,16108011694),(1120,3383583),(1121,2629919),(1122,708174246064059604523786567767),(1123,11437373169657520209951),(1124,123155906691105),(1125,1117024664016519257),(1126,10551947470165694996502),(1127,113813010899089),(1130,3449209),(1131,3088705),(1133,36574286124865180886564896),(1135,8486484160886587252763),(1137,3088695),(1138,19647221500728248306376718),(1139,846837432704650965130858979350),(1144,75264635367604908268863694),(1145,8855419025868775497821),(1146,86441553801713007995387935),(1147,708131022280062442320593084447),(1148,16644685944),(1149,842271545871089778),(1150,16108011627),(1151,10551947470165694996494),(1152,86441775180659589822799886),(1153,1008911880251637793),(1154,986406529451376754),(1155,9335169526510470668403),(1156,8043708259925788049435),(1157,1103499570611110003),(1158,10551974489564368805902),(1160,2629947),(1161,309514328670813196232205615135),(1162,8154325639884241059904),(1163,1040449725315408017),(1164,1044962122311065775),(1166,19647258394216945615552526),(1167,1589839395187032124),(1169,9150404801458388541468),(1170,13023964301730452537376),(1171,127007485845639),(1172,1139547610761887858),(1173,3383643),(1174,277330306866150144393750085666),(1176,2580767),(1177,19647221536763092773609498),(1178,86441553675610017862246425),(1179,127008023109834),(1181,1139531116141191322),(1182,29319845722916825407553568),(1183,139103321718941),(1184,36574286084320138514333728),(1185,2629943),(1188,2810167),(1189,1292563883072208918),(1190,1139531664017686696),(1191,1292580927314640918),(1192,26599578080272879938953242),(1194,1035945575932559499),(1195,132506654736553),(1197,9150593984536427307062),(1198,1139534964968824946),(1199,14315123807345938333762),(1201,113260301787166),(1203,1621353595046060072),(1204,113262583488576),(1206,1139547610090455154),(1207,3416411),(1209,127008023109774),(1211,1139547610493419634),(1212,537320986753730234229943689230),(1213,139104395829424),(1214,1040455773166624934),(1215,1085494517078286505),(1216,7637843854910089724038),(1218,26599578080260235488051214),(1221,16107421726),(1222,7600923335263932358715),(1223,13825720350),(1225,8486340029205837258813),(1226,69823804979453883109982376),(1227,1134992875118403645),(1228,113262583087151),(1229,113262583988288),(1231,76473745654662473360932978),(1232,16174620839),(1233,1966183),(1234,8486340030308973068315),(1235,75264524637605818181296335),(1236,132505715417264),(1237,1966254),(1239,8523413693780991590577),(1240,15033172015),(1241,15033811040),(1242,127007485706375),(1244,12886327360),(1245,138554371571884),(1246,299616249482075199291347124249),(1248,9150449851754554531870),(1251,13872496542212319518776),(1254,777500097263769101223275757627),(1255,1116998267818156087),(1256,126454440779806),(1257,11437499272096421175334),(1259,8892371099849449701553),(1260,1040451924875927757),(1261,1116994970222682142),(1262,8265123232005697019962),(1263,124528251295933721028591641),(1264,849303339624973870246088081440),(1266,15436726319),(1267,139100838338653),(1268,139104060407989),(1269,11585073225236054728730),(1270,9335169526510537777267),(1272,1035947225669820618),(1273,16175136817),(1274,8892371094903123992752),(1275,8080642293663725174896),(1277,1080959577744744497),(1278,86867257516055),(1279,127007486189710),(1280,37222278495847171376844260680000602142),(1282,113813010735243),(1287,113813010899103),(1289,8080637788417044865139),(1291,1117010367815032890),(1294,7084401006900703273116),(1299,1135039611141693582),(1302,113643639274792352479641625),(1303,1135044011469996236),(1305,117655865213017),(1306,1040451375120113868),(1307,1121528813870399654),(1308,977398780709625990),(1309,12987016787981636984849),(1312,1139544861244612796),(1314,1040450824827379878),(1315,132506252083360),(1317,10551929440923711389721),(1318,27808651491856696322809878),(1320,123709823656081),(1322,990912328639299788),(1323,26296202859679909463449614),(1325,1139547610493157490),(1326,136905372786864),(1327,16174096433),(1328,13873036977466138624049),(1329,931027632500050764523907579929),(1330,29319698112917294823981078),(1331,10551803340134145040406),(1332,36574286205931623916429337),(1333,86871888756769),(1334,309512515282083774287235506190),(1335,1040449725517127830),(1336,12765709902292852490266),(1337,7637843854910693818512),(1338,13892804747),(1339,29319845736440270149648410),(1340,262466865186225991416331452422),(1342,15200680102428179562528),(1343,16926990841650492131721238),(1344,26599578134303431016497166),(1345,1085494518957400233),(1346,12987052816778052313120),(1347,1049459124130234482),(1348,1121523315976560841),(1349,1049465171377447046),(1350,12214255649),(1351,113812742217867),(1352,7600896314770914394139),(1354,8265123243001954033695),(1355,120406858768467),(1357,810742502202261534),(1358,8855419042361449373723),(1359,864790096045736000),(1360,1687576),(1362,13893189767),(1364,15101296673),(1365,139104395583661),(1366,1017931725836279922),(1367,10551803340134145040398),(1368,819750800968704143),(1369,990912328840626290),(1370,15101296729),(1371,10551929453568162258970),(1372,990912328974811250),(1378,1121523315976364201),(1380,1040455772629491847),(1381,1121530463808970968),(1385,12765561280205473407007),(1386,11843895192582221398072),(1387,1035948325181448397),(1388,9150666030035837517881),(1391,37783211944482009621430304),(1392,1121528814205984944),(1393,139104395698349),(1394,15436333086),(1395,284744042757759830836367278102),(1396,284752505349182113926925770781),(1397,131956831895610),(1398,123159664476249),(1399,96718677800160054364004384),(1400,1080950782457413665),(1403,136905372827879),(1404,284752505349182113926925770778),(1405,12885426223),(1406,284752808613717738307371589654),(1407,12618469225971206258775),(1408,1040453024588947570),(1409,8523418197380618772594),(1411,10551785325185745502233),(1412,119860660633798),(1413,123708816752797),(1414,15827824379233628250182),(1415,91819019985034),(1416,932341339932188702),(1417,138554640236748),(1418,16712016078),(1419,284752808613717738307371589657),(1420,126456051449903),(1423,12765664862997775466522),(1424,113811198763143),(1425,9335137963375833579550),(1426,123709823361169),(1427,123708816728209),(1428,1139531116342124698),(1429,72846488039968136470396960),(1430,13892116495),(1431,86871083065377),(1432,127000640020519),(1433,96723216018987997093879839),(1434,309519768837001462063827255318),(1435,616566985867709920896671506464),(1436,626470506182420867191395434640),(1437,76473561092630749182853276),(1439,7626953570371634206016490371997718),(1440,86749319432977109074837529),(1441,15237528551280588808214),(1443,1116979574979878942),(1445,11843327641718031310870),(1446,29319845722916825340444701),(1449,136354476007629),(1450,124806650757288),(1452,11437499272096353927190),(1453,97023897920365115973492758),(1454,1085494518957547718),(1455,1085494518957662409),(1456,1040455771018895529),(1457,6899375048331557519377),(1458,131956831862838),(1462,1044962120432017577),(1464,138554640228553),(1465,846853145309220565352855535686),(1467,14905428604010761609222),(1471,29319845686869884500394006),(1472,1396214294534086678),(1474,11437499272096421175318),(1477,98967590600810),(1478,864770300876505137),(1480,16107814959),(1481,927840490828922958),(1483,1139544862318362829),(1484,3039519),(1485,1884207),(1488,11806479192865622130720),(1489,1139543211641249949),(1491,11806479192865622065184),(1492,27506087995559712257204238),(1493,1139547610493149365),(1494,1139544860908806325),(1496,139103322202328),(1497,136346555850807),(1498,1040449725315539089),(1503,11437373169657520111647),(1504,8855419025868774957083),(1505,37781330205429360616488985),(1506,130306826453197),(1508,1008925627905630408),(1509,123159866687693),(1510,131956831944768),(1512,8486322015906839584791),(1513,11806208974138932191257),(1514,1540347076943732758),(1515,131956428595296),(1516,16107962464),(1518,710595718614070529746301829142),(1519,1044962122311327951),(1520,2398328957001978265617),(1521,8043618185727237677083),(1522,4543710409148386094868209466605594),(1524,846849518089030855946956030024),(1525,1687599),(1526,1035914782559445025),(1528,539779337260333621221463228444),(1530,123314123386407213708361757),(1531,1080930438539059255),(1532,1425515),(1533,122408351372412926619615298),(1537,127007485730951),(1539,120410415939723),(1540,120410415964299),(1541,12886401088),(1542,1121530463808970936),(1543,37782289463144991374442527),(1544,206716307021912),(1545,1121528813870317752),(1546,8043744286519219970071),(1547,1967609152768158539089066319929359),(1548,136903090692231),(1549,113643491624268673533354039),(1550,1966263),(1551,1080962878159519856),(1553,1135026959979126877),(1554,15436611648),(1555,1139547611097522381),(1556,309512515282083774287235506198),(1557,10551974491763392094230),(1561,100615918420001),(1562,9298086840441269624910),(1563,58279954997271),(1565,1022435325195247754),(1567,139103322202272),(1568,15436562490),(1569,15436316700),(1570,15436824666),(1576,16643981425),(1577,7890565457472423925014783756255249),(1578,131956832206944),(1579,9150666047630171045977),(1580,136355549855864),(1581,9150593984536695742522),(1582,1139543211641364653),(1584,16108011703),(1586,15435915288),(1587,1884184),(1588,1884343),(1589,126456319918127),(1590,385048),(1591,9150670554528602513606),(1593,1499182),(1594,126456722620463),(1596,9298023790046486437952),(1598,1302574),(1606,58277807513623),(1607,1040449725517127703),(1608,1040453024588947663),(1609,626470505222744254665435054112),(1612,1022430925538082954),(1613,309521584070553915114385768480),(1615,13825998912),(1618,27808651527885493341773846),(1623,1008911880251326497),(1624,1080925489729904671),(1627,105560230600737),(1628,1687726),(1629,1687711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a057cb4b0f51 0x1c12032c06502ae 0x230c35c40b7855e 0x24fc45a40d9829e) (w 0x203454e812d05de 0x4344d5879b0e66 0x37e089877b00ca 0xbbc15f80c90d45)) (q (w 0x150c45a88b310c6 0x56427684cd09ca 0x2a744068315104e 0x1dec06f87f10636) (w 0x1ccc27780650226 0x4360628c7281bf 0x57e089877b05de 0x57c45a84cd0415))) (q (q (w 0xc6c60f880d153a 0x1dec03282c1058a 0x5fc413814d0226 0x57e06f817d0e1a) (w 0x17ec54e82e70259 0x1ccc26685b3060a 0x2f0a0e3c17f104e 0xc740eec80d153a)) (q (w 0x2f8400081c7116a 0x1940af87f10592 0x209c39981130ef6 0x37c0be870d02fe) (w 0x18c359415f854e 0x18e190800113f6 0x57c0d0831b153a 0x44c3bd8065054e)))) (q (q (q (w 0x1c340bf8827029a 0x18a0afc0df02fa 0x1c3439988b3057e 0x194089877b153a) (w 0xb9c177871280c7 0x2a74031810d0343 0x44c3bd8065101a 0x1c340bf8827029a)) (q (w 0xc6c0af80df02fa 0x1ccc1578b6280c7 0x5f4386817f104e 0x37c03187f10592) (w 0x174a086c1130ef6 0x22cc2fd85a1156a 0xb9c0d084cd11aa 0x24d409688b50c66))) (q (q (w 0x4344068a9d03ba 0x57c03187f1055e 0x5340bf8733104e 0x1dec032887501be) (w 0x7243bd40638226 0x57e6078c72821b 0x44c3bd8875101a 0xc6c18a882700ca)) (q (w 0x2144b98b908343 0x44c00283210002 0x12c2002cc610012 0x1a5c1d98439089e) (w 0x3243198ca504f6 0x21d444783ed118a 0xa14399880d0ef6 0x218c1b98004838f))))) (q (q (q (q (w 0x136c0898065038e 0xc6c18a80630242 0xc5441381c90342 0x2b9a002c1130ef6) (w 0x1c32090c80d153a 0xabc090817d16c6 0x534399817f104e 0x143f882c901be)) (q (w 0x194089877b00c6 0xc5c0cd89ea800b 0x145e0831d101a 0x198c03281130ef6) (w 0x145e081370c62 0x26ac089877b00ca 0xb24089800515e2 0x18c2031c1130ef6))) (q (q (w 0x35435140df8b2e 0x1fc418e87688343 0x1ccc5e089ab0642 0x14032877b042a) (w 0x2b640d040058226 0x1a720d0c8270fe2 0x203416b870104ae 0x21bc18282e70896)) (q (w 0x126c45a85b30072 0x198c43a849511e6 0x71e31986970c62 0x1aac0e385e309bd) (w 0x218c4408ab71182 0x22040328cb1038f 0x1dec60e87f1000a 0x9e437f426b8226)))) (q (q (q (w 0x1aac2e984df0d16 0x18cc460837b11aa 0x2adc4a88a650caa 0x2b640b082c181aa) (w 0x22cc3f8888f104e 0x56c15a82c085a7 0x9ac4598c570e66 0x19443a888f10c6)) (q (w 0x1444081130ef6 0x1bfa135cc1d0fe2 0x137c34582790706 0x235435585d30baa) (w 0x299453f86331182 0x22cc23d82d7826e 0x19443a80051102 0x1fc4089877b111e))) (q (q (w 0x22cc3f88bf7183a 0x44c3bd8cb1183a 0x1446580051102 0x25bc1d8848486d3) (w 0x1d7c5bf863107ea 0x117c231849b026e 0x1c5439988b502b6 0x112c22280c30162)) (q (w 0x1dec43a888f013a 0x10cc00288810226 0xda4032826b080a 0xc2c09688268163) (w 0x125445a803905ce 0x1d5435584df0d16 0x31c09b81551182 0xda4058873302b6)))))) (q (q (q (q (q (w 0x19443a8c1d0fe2 0x1444081130ef6 0xe6142860c800b 0x12ba058c2850c1d) (w 0xa1433d4113850a 0xc2e142834c84d7 0x257a1a6c2850cfd 0xa143414369850a)) (q (w 0xece142863e8763 0x16b21f5c2850c01 0xa1402143f5850a 0x10ce14284428087) (w 0x2fea220c2850d7d 0xa142514443850a 0xcae142832a889f 0xa520c6c2850319))) (q (q (w 0xa145fa4295850a 0x40e142810288bf 0x107a053c285014d 0xa14046441f850a) (w 0x1136142844c811b 0x2a038c28500e1 0xa1408e400b850a 0x118e1428c52823b)) (q (w 0x2e223dc28509ad 0x197c5c040b9850a 0xa162d086b50b3a 0x1aac074812309bd) (w 0x2c1c31988c10c46 0x58415780c7025a 0x1dec36880008247 0x10143428b0300fa)))) (q (q (q (w 0x416082897314de 0x63a202c07d0d09 0xc7401942d185a2 0x5ae09a816a8067) (w 0x13d2242c1351865 0xf2c54a448993ae 0x83c3c981388947 0x1c2c11688e4895f)) (q (w 0x61c5fc880b0ea6 0x7940a8422d8002 0x20943b387f90e8a 0x4240c2822d0dfa) (w 0xc6c18a847f06ca 0xff41ec8c090646 0x1f4000805d0926 0x2aba084c3a707b6))) (q (q (w 0x54607782ed041e 0x31aa116c56b0ea1 0x31d40c3822d02a2 0x15620a8c001053e) (w 0x42454581510986 0xf641ed805d00fa 0xc8c18d83150006 0xe1d38491120a)) (q (w 0x26aa084c1f5104d 0xe0018c0700fa 0xe0018049180d 0x1de438580c51049) (w 0xc845fc880a8093 0x19a461b818e818b 0x54618a882505de 0xdac53783f903f1))))) (q (q (q (q (w 0x1de433480c302a2 0x209417783db00f6 0x418a839f115e 0x54606283a70642) (w 0x30240a88bf90e15 0xdac2f841518642 0x7e4509815083f3 0xf620a8cc690006)) (q (w 0x2420583590a3e 0x29d40a88003074e 0x2603e8c068007 0x54606a894f156d) (w 0x7e64e08a010efd 0x8b64c580d5023d 0x22b21fcc55b0ea5 0x1fbc412880b15de))) (q (q (w 0xa5c3ee440b915e 0x1a6c33a865f065e 0x1cc46444b1887a 0x932267cc0700f6) (w 0x29ac26784d3829a 0x1ce603807b00e6 0xe9c49b80090d01 0xd7420c86ea899f)) (q (w 0x174004800107b2 0xc00e8073180e 0xe9c24983e9099e 0x301c03d8009030e) (w 0x262b3880a8007 0xe1d38a050005 0x123a039c06b0161 0xfac1b4407b8802)))) (q (q (q (w 0x98e14b89c704c6 0x2cfa1d3caad00b5 0x49c27644198562 0x124e04a8a5c824f) (w 0xcc2086c10d104d 0x31c09041338266 0x151c16d4121855e 0x9ee318827b0cc6)) (q (w 0x1cca267c973031d 0x17c19541218242 0xbcc0fe85ee89af 0x10e454b84de85e7) (w 0x19b433986930d62 0x27c00981028a23 0x107a04fc03f01d6 0x138c1c280130932))) (q (q (w 0x1ac407580e909be 0x29fc01f865d0c4a 0x31c0ad8149052e 0x4c07f80b88207) (w 0x4dc48684df09c6 0x189430a86b101d6 0x29da009c0c702b6 0x99c07f84990b16)) (q (w 0x187c32883eb0616 0x28421080bf0c3a 0x3ac0748389002a 0x29a00ac27902b6) (w 0x6424c838304c6 0x243426f84e301fe 0x189c46086b5026e 0xa6413c80150c42))))))) (q (q (q (q (q (q (w 0x1b7c32e86670baa 0x56c06381030026 0xc64597401388ca 0x5b200ac4db0f9e) (w 0x28626d8325062e 0x56c0508319030d 0x136c0508bf90f0a 0x961b280248143)) (q (w 0x1f3a00ac0a10029 0xb0c3bd40a78142 0x2fe0fd80b48173 0x3a615a80c714fd) (w 0x214c3f082610e4a 0x4de13080e88207 0x5264f58911029d 0x7ee18684bd0351))) (q (q (w 0x98e40d81010ff1 0xc5c00080a118d9 0x99e070872a8143 0x28413cc3171365) (w 0x26c1e240a186e6 0x89457882530aaa 0x534050812514a2 0x132c2aa409b8632)) (q (w 0x26c4648a6b029a 0x26c46484ed0632 0x163204dc14d0632 0x1722050c1af0b4e) (w 0x32ea092c197032a 0x32e20a3c14706da 0x51c0a5832500fe 0x1d1203fc0dd029a)))) (q (q (q (w 0x3760b486fd02c6 0x5b414f837302b9 0x1fe03f81478136 0x15ac422891710f9) (w 0x52e19280010ada 0x3a0b1c44b0099 0x26c05341698ace 0x76401b40a78296)) (q (w 0x1ba01bc093012e 0x372049c09b014e 0x53427783bf1616 0x5342aa80930136) (w 0x15b43a340978126 0x2aa42a1899b02ca 0x1be419280010136 0xf0c01b409b81c2))) (q (q (w 0x1fc0a6846b0736 0x26c03b874909de 0xde04b8093029a 0x1862031c0630d09) (w 0xdc0a340778abe 0x1fe03c8000806f 0x1f82049c19d0249 0x25e19280010ada)) (q (w 0x89c11785851151 0x1cc40ad864c8137 0x5ec5c540a7996e 0x37618a87ef02ce) (w 0x13741ee835d15f9 0xdec00d80a881c3 0x35457e870109c6 0x1a6432a8a57007e))))) (q (q (q (q (w 0x984463865d0d62 0x10ec1bd84e2807f 0x496253844f089a 0x1e9435c80190535) (w 0x16720a3c0d51182 0xa14171414b9702 0x122452e415b89be 0x26ac5cd81d10bbe)) (q (w 0x59618a83170002 0x73c1a686bb12cd 0x17541c283b7083a 0x3ac27184df0cce) (w 0xad431086ab0dae 0x2434326417b88ca 0x23043d282990432 0x4053888b02f6))) (q (q (w 0x59445682b5062e 0x5ee18a87ef0e62 0x1fbc0bd80c70c99 0x53a0bdc731062a) (w 0x19d40cec5fb05ce 0x138c46d86b50b42 0x168c18288ae835f 0xf9422141cf8b42)) (q (w 0x70c0cc82fd0476 0xa640fb825b0422 0x19d432f8483052e 0x25042e988db0dc2) (w 0x222c3d5880b039e 0x15d42e58495051e 0x1d4c0bd8825014e 0x1b5c53084828387)))) (q (q (q (w 0x2e143d281cf8cda 0x15d445485cb051e 0x7660bd8825014e 0x172c0bd80a7039d) (w 0xa641088590839f 0x89614781cf0f4a 0x142c1a686bb0a4d 0x23542ea8383038a)) (q (w 0xa6411283330ce2 0x22bc0d781cf0f4a 0x70c15b84a50952 0xa3c44581d91016) (w 0x29c2ba88a9092a 0x20e1c17b104a 0x7060e0824112ce 0x274c0e2850b0a4d))) (q (q (w 0x7045c58bad1016 0xd340b386bb0b0a 0x14941c183b7115e 0x271c27185a10b46) (w 0x235435885d30baa 0x19b433886730f4a 0x15d445484951116 0x7060bd8825014e)) (q (w 0x1de20e7c7a5039d 0x41928731018e 0x161429582259736 0x29c2ba88a90352) (w 0x8be113817b104a 0x42c595853d1375 0x8bc61189970816 0x15d44548495034a)))))) (q (q (q (q (q (w 0x20940a782e70386 0x172c14781c10906 0xb920d2c17b014e 0x15ac050819304ae) (w 0x1b5c00082cf1656 0xbdc08585d3063a 0x308c4cb840b0b46 0x1eac5c58167115e)) (q (w 0x53c0fb82e71116 0x73c2e581c10906 0x209405385751152 0x2860d2828f02f6) (w 0x120c11389570449 0x5ec05385cb051e 0x70c2ba88a90142 0x5ec41280a70382))) (q (q (w 0x42e28482428143 0x21bc4bb852f0721 0x23d45cc88948327 0x6ce0d98000834b) (w 0x1ae20e0c3b70225 0x1a2a04fcab7013e 0x23542ea41c3924a 0x7de24a84de839f)) (q (w 0x89624a87830915 0x18cc16b88d51821 0x18ca117c8cd0202 0x138a0e7c525039e) (w 0x1ecc38d813b07a2 0x1a5c20c84388487 0x266a12dc8d50c26 0x232142c0010e5a)))) (q (q (q (w 0x189c1578a4b01fe 0x1e2c40286750c6e 0x1b9434d87db0ff2 0x232051c0c90146) (w 0x3f431286150cda 0x2e1453f865d0f4a 0x1f9440082af04c2 0x28c3ce886d1036)) (q (w 0x1a341b4408d8192 0x22c03840a396e6 0x3e407e83330e46 0x29fc33886af0036) (w 0x16f43d6825b15fa 0x354121879510a6 0x1d7a00dc261003a 0xfb4080889708f6))) (q (q (w 0x1704229845101aa 0x274a07fc2d112b6 0xa6e29285d511c6 0x1dea161c0d516b1) (w 0x1d9c3bf89c10aea 0xb4606a86e4859f 0xb5e45285631159 0x2f4406a85630fdd)) (q (w 0x23dc40542e595ca 0xbde43987ef104a 0x21e43fb88f51025 0xc1626384e885fb) (w 0xcf40a484370e81 0x114c117430b85de 0xc7606a89230eb2 0x1d2c43b82b100cd))))) (q (q (q (q (w 0xfe43aa43258fca 0x56c44986aa867b 0x126c0d388f482b7 0xdb615882c0834f) (w 0x138c1bd80210151 0x1ac421d87010532 0x179c25380fd0f4a 0x77c351866d0ce6)) (q (w 0x8615882ef15de 0x2a61bd84130381 0x70645a855b115d 0x7e21c2c55b10fd) (w 0x1dc43b382ed093a 0xe265b8847083f3 0x90c42387950041 0x23e4059811b01aa))) (q (q (w 0x90e4c78031193e 0x821dfc91f1051 0xd7433b402188a6 0xf163ea86b88787) (w 0x225a13ec3eb04f9 0xbbc4f543f99822 0x106641587f51172 0xdcc4bd89e91439)) (q (w 0x6f41cd8b390aa2 0x6f6078832108ce 0xdce40d81590e51 0x107e0958c230799) (w 0xcac1f4806b1751 0x11841cc847b088a 0x334068818f0896 0x29fc32a80a10186)))) (q (q (q (w 0xf3413082b1092e 0x4ac3d5888b0166 0x327c08085650796 0xb8402983cb09aa) (w 0xcae177814880d7 0x1ae09a816d00d5 0x2cc1ccc1370e61 0x10862b283cb11f2)) (q (w 0x984221c2c914fd 0x1f7409b8720888b 0x14c080842088a3 0xd041f142e185c2) (w 0x403582e1029a 0x4c38f406b8ada 0x2e2c08a89568027 0x4ac1e6822505c3))) (q (q (w 0x1ac00085650946 0x14c08083cb0ada 0x15941e5841e844b 0x14e0298101044a) (w 0x40417682c90d45 0x13343c182e0844b 0x46c0b382250ea6 0xb861648c28844b)) (q (w 0x2cc4e78225027a 0x31cc0298c9f0236 0x15b400085650796 0x291c43f405380d6) (w 0xf8c122814d196e 0x15b4000856500a6 0x2aa029c3cb0e7e 0xf745478057011e)))))))) (q (q (q (q (q (q (q (w 0xdac51a89f51922 0x27d40478a7280af 0x1ae4b9897d06d6 0x31ca055c163031d) (w 0x15c4c0416397d6 0x4d447f820f05ce 0xa4c000836b0202 0x2fe4412834311fe)) (q (w 0x9b41b581b70002 0x2bfc1ec40578202 0x2ea431983970d2e 0x10d20dbc3ed11fe) (w 0x1a41a18a7906ba 0x33c0698499036e 0x1eac22986e514ee 0x44d98bf9115a))) (q (q (w 0x15c0c783ed0642 0x14c27980c50202 0x26f4398405782c6 0x202c456818f0202) (w 0x13cc1908bf900d6 0x4d40b180570e1e 0x17ec0fd85c480af 0x30c2798b5f097a)) (q (w 0x29fc173898d031e 0x16f413081490caa 0x1ff448488530fc2 0x1a60298135102e) (w 0x112c035c61b0ced 0x1f6c408804d06d6 0x14944f98332844b 0x316c12d82710ce2)))) (q (q (q (w 0x9160c780d51022 0x121c225808d0e3d 0x8940c783ed048a 0x1a43fc87db072a) (w 0x27d2046c4f300ae 0x9ea122c4f3135e 0x22b447b826101aa 0x404442882b0fea)) (q (w 0xac45f2427187da 0x9ee4ad845304c2 0x1741e6c51707b9 0x40409a827b036e) (w 0x114c168441f87da 0x9c420f87dd103a 0x112c168801084e3 0x9140c78271090e))) (q (q (w 0x15e02b8069011a 0xbbc19081490fc1 0x24244298855050a 0x1a609a88170ffa) (w 0x236412815f115d 0x15c122c0c5073e 0x63c534871e84e3 0x204c2d184f3044a)) (q (w 0x1a440887db072a 0xa16138805300ae 0x23d4210c05d099d 0x1064332861511fe) (w 0x1c8220cc1010fea 0x4409b87390656 0xac432a4435809a 0x107c18587f704c2))))) (q (q (q (q (w 0x20b2185c3ed0202 0x63c18587dd034a 0xa140808419086a 0x14c02b806904e2) (w 0x2e8c3c18b5480af 0xd42a3838c80d3 0x213424587471266 0x4544ab8b92806b)) (q (w 0x211401a81a58f06 0x13c0b3884d17f2 0x112c649839a806b 0xd6429803501e2) (w 0x1b4c1c082270f89 0x1d1c33682e70666 0x35403388c10d46 0x16f401a818f11ea))) (q (q (w 0x24245f58c730fc2 0x14c09a88170ffa 0x14b45b6403580ae 0x2e8c3c18088809f) (w 0x5541f48c8e8113 0x5ac4ee874314ee 0x6f4401804f0112 0x1342258b0106d6)) (q (w 0x1c2a889e881e3 0x25fc0b3822516aa 0x3c419387db072a 0x1341b58b0109ee) (w 0x3c601a8057026a 0x55625e84f70049 0x5ae29682410b09 0x1c3a044c1550112)))) (q (q (q (w 0x22418482258306 0x31419387db0066 0x15c09a881101e2 0x2d343474089806a) (w 0x1d411387a3067e 0x220c1ee89f51672 0x134225836b146a 0x1a40c8897c81e3)) (q (w 0xf740788b3900ea 0x2c040de8a351106 0xdac027877d0642 0x2ce403a879081e3) (w 0x3c451a888307ba 0xc841b5877d1602 0x3c62e68b0880eb 0x114c48082130a71))) (q (q (w 0x26cc14988ad0ea6 0x3c41b284bd0ace 0x63c00081010bf2 0x27a4125832c837b) (w 0x2c242a88b390b06 0x2182120c321009e 0x408085670526 0x4d404480750642)) (q (w 0x122125c057006a 0x1b4c17387c903ca 0x255c59c822706b6 0x7ec5d1832d04a2) (w 0x6f412083650496 0x1d419080010202 0x15c01a81350112 0x27d2024c3211372)))))) (q (q (q (q (q (w 0x1d61b583dd043e 0x1fbc43f845312a1 0xbb418e41bd915a 0x19b42a3824905b2) (w 0x18c44608a4d0cc6 0x79608088f501aa 0x151c35a82330169 0x137c1768539016b)) (q (w 0x256c37d874103c2 0x6f40f287e70fd2 0x5542fc80f106ba 0xcc0448101092a) (w 0x4d41938075031e 0x87e02b80350092 0x2c241ee85510ca5 0x92424e831c8483))) (q (q (w 0x23d40f288c10cda 0x20a405a81e083cb 0x1d0424e82ed0a72 0x1fa43fa895b0df6) (w 0x6f40c781e50fce 0x224112818f0202 0x9041ae80750066 0xd409a8049064e)) (q (w 0x2e8c19640b580ae 0xd940b580b503f6 0xc9c03a821f0482 0x15c01a8049026a) (w 0x114c243881c816b 0x9041ae89510896 0x63c05a87dd1056 0x404024832700ea)))) (q (q (q (w 0xd609a80350112 0x12640b815f10a9 0x1f84044c12d0e49 0x242442a82ef0092) (w 0x14c09a88170ffa 0x316c3454049806a 0xd412240b59006 0x112c15b801282bf)) (q (w 0x2caa009c78b100a 0x200c31583d90782 0x204c3ed83950026 0x4e22587f91022) (w 0x7860268b531469 0x17437a82270d65 0x796080897313ea 0x1bd430281cf1269))) (q (q (w 0x78426d83d904ce 0x4c0f287dd1056 0x1341b58b010896 0x57c024803500ae) (w 0x306c0e5860a8027 0x235417c8333118e 0x3ec2d586750cbe 0xb8c35a86af03be)) (q (w 0x316c05a849b0582 0x1e2c402818f1006 0x112c59540b59022 0xf6458484e70782) (w 0x1a4c02a40fb81e2 0x3ec1ae871f13be 0x204c3ed8395016a 0xd402b87f91022))))) (q (q (q (q (w 0x2d60af818f0092 0xc44443836d0fed 0x29c431a41cb9136 0x2b4c08881cb14da) (w 0xe5c47f863112de 0x4041ee83d900ba 0x72e0e588b8839f 0x1fd408880df11e9)) (q (w 0x165c35640df8202 0x256c3f3849b0d16 0x35461441118202 0xbbc06f81110562) (w 0x73c1ae81bd0396 0x69c40e40df8202 0x37c3ee882d1056 0x23044ef873881bf))) (q (q (w 0xf82088c8b905fa 0x1284314853f0a8e 0xbbc3f784370e82 0x3541f88c28834f) (w 0x4460808111034e 0xd540d3c35d1611 0x12ec390847900aa 0x1ba434b83f30e8a)) (q (w 0x18c4319866312de 0x20b4415882511ea 0x37c5b881110fba 0x2d40af818f006a) (w 0x4e02b80490026 0x21ca01ac9df0e51 0x126009832117f2 0x14945d388d70b9d)))) (q (q (q (w 0x168c2c1857d044e 0x2e9c52f85ce80af 0x1bbc376867511aa 0xbbc02b85490bd6) (w 0x6b414d40578b46 0x1344be8bdf0896 0x231c3d28034816b 0x210c27980b5031e)) (q (w 0x206c43b82b100a6 0x200402487e504c2 0x5ac3cf40358026 0x63c19281550f06) (w 0x4d40b3832700ea 0x206c40080531086 0xd400980490fca 0xf0410e858080eb))) (q (q (w 0x13e451a893707ba 0x1754439852517f2 0x37e026836b0896 0x3ec348835d0401) (w 0x3e400c886b0866 0x36455b8bbf0042 0x235406f818f182a 0x19c446087a50d26)) (q (w 0x21e41778aef0cda 0x1f94158803500ea 0x200440d88770092 0x4c3ce886d1086) (w 0x4d430c401380a6 0x53416f816c8043 0x14c0108135006e 0xd621780138026))))))) (q (q (q (q (q (q (w 0x12600981210fe1 0x109408081030abe 0x4c42d8013006a 0x14e0be893e806b) (w 0x1d6225804d18b5 0x112c229804d031d 0x40e0098c1c81bf 0x15d440140498092)) (q (w 0x44603a8811072a 0x18dc47f84d71199 0x98430481ab0d9a 0x195421086b28243) (w 0xbac1748121055a 0x40428482390266 0x163c07f412184c2 0x63c1f682d103e2))) (q (q (w 0x25cc3fa8261110a 0x1794090871100f2 0x225c3da87f50832 0x42ad83cb0a12) (w 0x40c02481110ac2 0x29e458f40ff806a 0x17c06784991256 0x1b9402186ab00c2)) (q (w 0x63c4ad8723036e 0x1e1c00883e7009a 0x14241588635088e 0x10e08881010796) (w 0x884055c0ab0ae9 0x1f9a090c6fb0e0e 0x63c13d80d51476 0x230435888cd12e6)))) (q (q (q (w 0x1acc336867300ba 0x10c09082390666 0x10e0888101026a 0x9ec16885750fcd) (w 0x1e41f88973031e 0x44408080ff0086 0x1242b0855b0002 0x10e0818035026a)) (q (w 0x1f9411082b10155 0x10c43b887510d6 0x10e08180350026 0x40413086f50885) (w 0x7fa055c8110fea 0xac408f40ff8026 0x42055c0ab0223 0x29e2090c04d088a))) (q (q (w 0x24ac01e8b1f093e 0x17c336866f019e 0x23943a786a300c2 0x1bec3a0823905da) (w 0x2be40808787047e 0x156c0558121031e 0xf608083cb0ac2 0xfb41e6815107dd)) (q (w 0x25cc1ee818f06ba 0xf42b0800100f2 0x4c02480ff0202 0x4c40218103006a) (w 0x4d408640358026 0x1da01ec0350026 0xf601e8035026a 0xc12021c7f30069))))) (q (q (q (q (w 0xf341ee844b06ca 0x1584000815d00f2 0x1ccc115871f0202 0x534009813507da) (w 0xdc0ac81530bb6 0x1ca4021803d006a 0x114201ac03502b2 0xf63fc826303ea)) (q (w 0x10e01a80130211 0x41cb88cf02b9 0x2a341668561163e 0xdc2ed89690086) (w 0x1fe44158827007a 0x4d401a881b04c6 0x4c20640358026 0x10e1cf88ac807b))) (q (q (w 0x15d2024c6110899 0x41203bc7e712b6 0x8bc1ee80c30102 0x22cc026836b0896) (w 0x1b4400087f11102 0x63c62b82d28157 0x4c4408ad90156 0x404081803d006a)) (q (w 0x15d41c240ab81fe 0x33e026844b07e2 0x44403b82210709 0x2ac62880cf031e) (w 0x1de081803d0026 0x10aa055c0810809 0x133424385fb0726 0xbbc1ab88b5035a)))) (q (q (q (w 0x68406a82e70336 0x40558973031e 0x143f88ad90da2 0x40c01e80350026) (w 0xd603b80ff0202 0x42ad8bb51719 0xfc402e85610d66 0xcca067c10112e6)) (q (w 0x22bc3368053171a 0x156c61488c1067a 0x47c06a88f500ce 0x3144067818f0222) (w 0x4c07f8077006a 0x4c0988103007a 0x72201ac0130e32 0xd400981590546))) (q (q (w 0x1382009c0130e32 0x138201ac3df094e 0x1b41e88433089e 0x13ec058844e807b) (w 0x3e40c580d108c2 0xd9c14486f101fa 0x1b61958913166a 0x2cd203bc2ef0b46)) (q (w 0x96a058c88701aa 0x1b3c3a240cf81aa 0x136c23e84b9122a 0x4d4269829e81ff) (w 0x2fac018801a8207 0x63c018c0b30256 0xac464d4105826a 0x61405988f9027a)))))) (q (q (q (q (q (w 0x46c0828b5f0722 0x58c009849509e6 0x20a44014105881a 0x246465c41099022) (w 0x46a086c4f30a56 0x2d7c086818f0062 0x11c420684f3026a 0x15da018c013020a)) (q (w 0xc4082ccaf0aca 0x1b0452a4031826a 0x4362798b5f120e 0x4d40c784530035) (w 0x43403b813c8037 0x2cc13082b10036 0x4ac08d8beb02c6 0xc4009840d11f2))) (q (q (w 0x2a00dc13502da 0xd454283b108ba 0x6e00d8c9e8017 0xc4be80db0321) (w 0xac405a403184da 0x2d7201ac04d0022 0x41c207835b08fe 0x179423e87530226)) (q (w 0x230410b8aae80ef 0x36e07783310cda 0x4e409d80d30529 0x116a088c2290426) (w 0xbb406d4121857e 0xe0c2c28077044e 0x1c8c2ea83b70a4a 0x114c35a86e11052)))) (q (q (q (w 0xccc174811080ef 0x1dc33a8637065e 0x2fe400788af120e 0x48414683210002) (w 0x114c062826d0006 0x10c2798031031e 0x4861cf888a80ef 0x48403b839f0f55)) (q (w 0x48619089b280ef 0x22e203bcc1d00ee 0x30c26486f5166a 0x64433c8403015a) (w 0xc5af897d07f6 0x14742c241518fea 0xffc1ad847f0a56 0x1aa20a9c1071652))) (q (q (w 0x13cc48381531592 0x2ddc161415f8006 0x3f43d281470072 0x98419881330cda) (w 0xee42a58048828f 0x1bbc35a84e10bde 0x8cc01987108093 0x49402484de8317)) (q (w 0x230431b86970d56 0x182411d84630c66 0x225c2b7818b0c22 0xbbc06a88ad0f6a) (w 0x1fd415482ad1172 0x4cc07c81468093 0x1fd43da82ad0092 0x22e459a88b905de))))) (q (q (q (q (w 0x3541e7875902be 0x2fe41308151031e 0x221445687f50ace 0x1dc27985091022) (w 0x1aa099c0130036 0xb9c4f3406b86d6 0x1b840a781090ba6 0x33c1ea86710d5e)) (q (w 0x7b4035818f01aa 0x1d400184f301e6 0x2efc428812481e7 0xccc035818f01aa) (w 0x179c33a865f0d62 0x174c12e86e10dbe 0x3cc40985a306ce 0x1d43ed839517f2))) (q (q (w 0x20143c588031016 0x4c00d807709e6 0x2b243c440758266 0x13cc176874102a6) (w 0x2aba079c9070006 0x66401c8c2b002e 0x19b40f181e71182 0x5e07783310f92)) (q (w 0x11d41ad81eb0351 0x160c2c285530a56 0xc414849502d6 0x10413e80708213) (w 0x30ac55782d901a6 0x1ad433a86370c2e 0x3bc00b82270212 0x1e2404e81530e82)))) (q (q (q (w 0xae415e80030796 0x2b2415887870fd2 0x442b38bf901e6 0x63c31a82b10fde) (w 0x4cc03b8075006a 0x4c48384f30036 0x114c06a81d88083 0x2fa2038c87f0fde)) (q (w 0xecc34f86870b16 0x1c8c1c183b70226 0x235435885d51052 0x19cc2d286610d26) (w 0xcbc4a0866d0ce2 0x11f428487e901e6 0x63c22985e50796 0x1c8a069c4f3006a))) (q (q (w 0x1abc02e882901c2 0x98406a80cf14ae 0x63c22980d301c3 0x672069c4f3006a) (w 0x54c594866d1216 0x1d3407687a50986 0x9845748be5118e 0x3ce01a81350fce)) (q (w 0x1c407980d317f1 0xd40c789070082 0x4cc009807700ea 0xfc2020c4f30036) (w 0x34e00d801300ee 0x114c14680e10fed 0x38405887e681c3 0xd40c7804101a6))))))))) (q (q (q (q (q (q (q (q (w 0x1dc279813300ea 0x22ca020c0130036 0x1a1203ac8ad0ab6 0xac4038855b02ae) (w 0x26ac0c78ac900ea 0x10408f802f03fe 0x6c00184f300ee 0x10609a816d0026)) (q (w 0x1f7441586f50169 0xbc4155845e80ef 0x198c35589eb1052 0x299431888c106f6) (w 0x3bc5748c2b12a2 0x54a058c0d508a6 0x1bd40bc40b5920e 0x1d1405a882d0b46))) (q (q (w 0x1dc0c784530162 0x9845fc8ac90f22 0xc2798c0b0fba 0x207c3c780130036) (w 0x2074412882b0ff2 0x193c09a816d0082 0x29ba00dc041104a 0xc20080311876)) (q (w 0x3bc09187368083 0x1a2058c04d0896 0x34e261832712fe 0x137c35a86751665) (w 0x2fe2070c44b092a 0x38419a86a91642 0x1d6406988b905de 0xdac2008a6f0162)))) (q (q (q (w 0x204409a805b009a 0x1fd40098003115a 0x11341fb8a808163 0x66430880610cfa) (w 0x12a4252823b031a 0xab40f181e7002e 0x159c12f8259023a 0xf3c6158067073a)) (q (w 0x5e06a80ef05da 0x1aa4070c36f12fd 0x1e0c19383351132 0xc3fa85070986) (w 0xf14024891c81e7 0x14841ee81ad00ba 0x1fd406a83650a56 0x26d2024c8b905de))) (q (q (w 0xcd435481098102 0x159c5fc804908e2 0x63c00b875901e6 0x11f409a856f0162) (w 0x22b440887b5112e 0x12600980030fea 0x1d2058c3610401 0x221402188f90092)) (q (w 0x10e00d81351092 0xe940ca81970bd1 0x12620084c3066a 0x3bc176812d0e61) (w 0x4762b287530227 0x16c024837101a5 0x2a444c680888093 0x4d4024811d026a))))) (q (q (q (q (w 0x34409d4089804e 0x1ca01ec03d0866 0x1a8c09c80d1019a 0x222c3d5800b007a) (w 0xbbc1588565150a 0x19cc358866d1182 0x1504499400b95de 0x1d1c5488c350836)) (q (w 0xe2403d403d826a 0x1e5c0a286a280e7 0x213401e807301da 0x2bbc33786e90016) (w 0xac4044813d05de 0x692005c0270802 0x19c11887470986 0x2cc15880d50a0e))) (q (q (w 0x46c005818f08a6 0x10c009801b02c6 0xf4121813c807b 0x4d408d800b031e) (w 0x58c021801b0026 0x4ac0b18135064e 0x2e09a8105081a 0x1aac31b869311cd)) (q (w 0x26c06d403d8d6a 0xe443a9852b05da 0x192c00740738986 0x123c26284070a56) (w 0x13a044c0031276 0x16e41ad8b8b06ca 0x17ec2a885530b76 0xb9c257404f8bfa)))) (q (q (q (w 0x1cc04480ed009e 0x13e190800117f2 0x1ad42d586370221 0x114c4148adf127a) (w 0x300c385407385de 0x30dc5fc80010cd2 0x12ac3a98335001e 0x22bc1778073092a)) (q (w 0x45fc888b0f56 0xc062804f0642 0x4840098041031e 0x307400580430036) (w 0x11d2027c13502da 0x17f42fd85530b76 0x1ad40fb828280e7 0x30c2dd83d50b3a))) (q (q (w 0x141c5378b5503da 0x1004225897f0562 0x16c026836b004e 0x25342ce40898006) (w 0xfa424a85a112fe 0x10e426f85d306ba 0x1a6c35a86e10876 0x141c06a81ed07aa)) (q (w 0x4c19387db072a 0xe02062c453026a 0xbb42fd87410b72 0x2e5c1ad40cd85ce) (w 0x253423a85050b76 0xe440b5807315c6 0xd6c1fe89cc80e7 0x19b42d085510cc2)))))) (q (q (q (q (q (w 0x1cc19789411656 0x440128391019a 0x137c1fc80a8819b 0x1b84380843b09c6) (w 0x7b41ea869b0d6a 0xac428380d500ce 0x63c22980c5019a 0x11f42f283270112)) (q (w 0x2260098003026a 0x24f435a8541017d 0x2a61778829077e 0x1d0419a81090f11) (w 0x2fe405484950956 0x1fbc4ad87f7031e 0xc01387db0fd2 0xa605680288153))) (q (q (w 0x241403d8b7109a1 0x1342008a6f0052 0x20a2056c00300b6 0x2fe06a845302b6) (w 0x20407681f3156d 0xcd41f4878d091e 0xadc2f387430e02 0x114c15880031026)) (q (w 0x1ee2062c49501aa 0x6141778081066a 0xc55b86a303e6 0x4243dc40cd81aa) (w 0x14442478ba1080e 0xc06280cd01da 0x125406a84530562 0x31432d8000818b)))) (q (q (q (w 0xac4056818f017e 0x13c00580890152 0x226009801b0086 0x9243a680c30c85) (w 0x4d4200804914de 0x13c005801b0026 0x17ca054c0891006 0xcd43c187a301c2)) (q (w 0x63c033874d0986 0x4d428383270152 0x4c00580030036 0x22431a87e71006) (w 0x16840a540a9809e 0x112c53785d30186 0x1752056c04d0802 0x6c41b081c508ae))) (q (q (w 0x1a2434886490402 0x3f407c84330072 0x36455b8bbf0032 0x2354056818f01aa) (w 0x19c446087a50d26 0x221c1778aef0cda 0x1f9c31a80a90ace 0x22443f88030f42)) (q (w 0x2c1e5847d0a12 0x4c00d8043009e 0x137c32b82988073 0x1ec27c8495035a) (w 0x29bc0618029150e 0x9c200844b0562 0x226001805b009a 0x2a60278039023d))))) (q (q (q (q (w 0x55c34280ab1369 0x63c05489ab0442 0x13c00580030112 0xe4009801b0086) (w 0x26ca01cc03917b2 0x58409a89030066 0xe4657816117ae 0x302c005c1350016)) (q (w 0x10e0058c9e8073 0x1ec27c85150a9d 0x10042248029150e 0xc02d804d06d6) (w 0x10c2ad882717f2 0x2094009801b0072 0x1744bc404f8016 0xe441b2802507ba))) (q (q (w 0x16ec2ce4025892a 0xd744bf894d153e 0x141c24780ed12a2 0x1e4402e89b48113) (w 0xc1f484071502 0x1f7401280888153 0x125401e8828804b 0xcd463c403d88a6)) (q (w 0x1aac04084df0f22 0x3b455b88c103e6 0x2a4012803d091e 0x13c0c7845301aa) (w 0x6c5fc855b104e 0x1f7440e88251056 0x10c001800b0072 0xcc05c401b8026)))) (q (q (q (w 0x6c4818bf90ab6 0x2c412881d0086 0x18b404c400b826a 0x14ea00dc4b3096a) (w 0xe6554802596e2 0xbfc01ec7e30ea5 0x22b40648b4114ce 0x4d42b38c6d1016)) (q (w 0x112c1908001031e 0x58c27980311762 0x457d80130016 0xc619089ab0642) (w 0x202c45683a3115d 0xc84000856718da 0x2dc429d84e70896 0x302c00580130062))) (q (q (w 0xe460e4031983a 0x2c018814d187e 0x23c10440318026 0x65c13785050bea) (w 0x45c1d081831806 0xe661f84b70006 0xcd403481bb032d 0xe625b80030072)) (q (w 0xe4393826d02d1 0x409a81630006 0x4c018800b0642 0x3bc10788608073) (w 0x159c40581350ea6 0x3245a0813a8087 0x10c3f18c6d0542 0x202c45688af05de))))))) (q (q (q (q (q (q (w 0x14ec273844b0ace 0x1040c7803916e2 0x2c190800102c6 0x457d80130062) (w 0x1212018cc1d0642 0x2c009803109a6 0x4c25b80248063 0xf5c25840258016)) (q (w 0x52406c80d51522 0x46c05982610562 0x109c52082e711f2 0x29541d5818f07d2) (w 0x4c09a8907021a 0xe6012800b0062 0x19bc07787bd0ea5 0x9840a781490b46))) (q (q (w 0x23e408d80b3027a 0xe60188039030a 0xeaa020cb5b065d 0x4345208a55084e) (w 0x2cd409e4043920e 0x10417380430236 0xe411f86f50592 0x94018800b0026)) (q (w 0x86c1c94025881a 0xe627385f506b6 0x17f45958ae31131 0xd3c2a8807313d2) (w 0x139c225816b0072 0x63a020c4b71566 0xfa420086930e02 0x2cac5778bc50cda)))) (q (q (q (w 0x46c059813d0562 0xd6c273844b11f2 0x1045b885d90a76 0x94018800b064e) (w 0x327c20681350026 0xf543708a62804b 0x1c7c0678bf90ce2 0x295a020c8111016)) (q (w 0x1041308afd165a 0x63c0f686f50592 0x18ac008844b091a 0x9400189071762) (w 0xc40058013096e 0x120a021c1ff0083 0x156c0be866d171a 0x2e14031833d0f4a))) (q (q (w 0x26ac1588ac915d2 0x10c08f80d500ea 0x30fc020802f031e 0x4c012800309e6) (w 0x2f52020c00b0062 0x1bd416487cd13c2 0xcd403480f3031e 0x5ac0c186f30092)) (q (w 0x139c2258c3f0066 0x1041938013096e 0xc409a80250016 0x12603c82088087) (w 0xf72027c5231571 0x11e41b28a45161e 0x1240c18335009e 0x30fc1938043116e))))) (q (q (q (q (w 0x4d425b804109ce 0x9400180310016 0x189c04f40418026 0x35437086330e3e) (w 0x63c17d85d3019e 0x204c03583670b46 0x11f43c58811072a 0x139c008844b09e6)) (q (w 0x4c0208b710a76 0x10e018800b004a 0x1e9445c86bd0e71 0x1bd41648297166a) (w 0x112c008804304c2 0x4c5b8853b09ce 0x10e01880410016 0x1260218031023d))) (q (q (w 0x3142034c04303fd 0x702035cad90562 0x354034806b166a 0x10c017818f0092) (w 0x104012803109e6 0x1a540848196805f 0x60c027833508f2 0x14ec01984e709da)) (q (w 0x10e0018b71064e 0x94020802f023e 0x4d4009800b0062 0x13400d804e8093) (w 0x7fc077833c8037 0xd82027c1850d46 0x1c0421e868908ae 0x62400c83e90866)))) (q (q (q (w 0x1a4c0768bbf091e 0x19b435180d90f4a 0x1d40e08aef05de 0x1ac02784b903fe) (w 0x12400d818f01aa 0x4d4020802f0086 0xc400580130a12 0x2bf200cc0250796)) (q (w 0x139c22586f50786 0x35407f80d509e6 0x13cc1308077031e 0x1fe400980250016) (w 0xc400c87dd1056 0x3540548088805f 0x139c22583270c9e 0x63c4128135096e))) (q (q (w 0x193a020c7dd0036 0x209401780410086 0x4c09a80250032 0x2c08180310016) (w 0x4e425800b8026 0xb5a00cc00b1881 0x2c63440258016 0xe62017c00b01ca)) (q (w 0x40409b8c650202 0xbc0058025188a 0x204028402f8032 0x147c59483dd0806) (w 0x3b407783591886 0xe64018c6810006 0x3941588071031e 0x1b1c2a282da8083)))))) (q (q (q (q (q (w 0x118449640498cc6 0x1b6419985d30ba2 0x17ec2d080490cde 0xba417589930986) (w 0xac4130814905ce 0xa2a024c5630f4e 0x130c1f480d508a6 0xc44d28b29031e)) (q (w 0x1042b1804901da 0x1a0419080e50562 0x942b7800b026a 0xa1c0098019005e) (w 0x8e40ba402f8016 0x2c01788668083 0x1b2017c00b114e 0x31a407282610562))) (q (q (w 0xbc17780250b46 0x2c143800b1882 0x31141f486a4805f 0x1a4c07681010872) (w 0x1af45a08a4b0192 0x319c19b84e70896 0x139c2868049831e 0xbc0058c41066e)) (q (w 0x219c00588a7004a 0x152436440698016 0x15e55a805680d7 0x1bc4158832101c9) (w 0x2e6c0008057092a 0x942d18c4105de 0x96034802f0016 0x3164158832116c9)))) (q (q (q (w 0x3bc256406d917e 0x9ac0fe86a70202 0x17442b883870882 0x13f41de866111aa) (w 0x1b2420b866d0ce2 0x1b41468ba10de2 0x168c57582ef11fa 0x136c034802518b2)) (q (w 0x3092012c00b005e 0x140a012c0250016 0x13d44ae8c6f06c6 0x1a61a48000805f) (w 0x6542dc803b0a05 0xf6a01dc59f0b32 0x17aa036ca27033e 0x63a038c4ff09fa))) (q (q (w 0xbc425407381b2 0x8ba03ac00b004a 0x39417284530562 0x1d40c78287188a) (w 0x9400c8c69026a 0xeb44f840758016 0x13dc0f4850d12aa 0x1d419b884b09ce)) (q (w 0x2c43340758016 0x229c00582d700ea 0x3b428840758016 0x9cc1f4863880ef) (w 0xcd43c1828b0ba6 0xf5424a8c430dc2 0xb9422980bf00ce 0x39402d82b1031e))))) (q (q (q (q (w 0x1e627a813518d2 0xc84143805b0091 0x1a0455581ed00f2 0xb5c009800309ea) (w 0x9403a800b0032 0x2c453800b10ce 0x2bbc043866e8093 0x1c41328ba680eb)) (q (w 0x1ba4336816f05b2 0xac415c809d0cc6 0x14431888c1057a 0x1f404088ff14da) (w 0x3114036810100ba 0x1794012801305ae 0x124301800105de 0x4e09a800b0032))) (q (q (w 0x3154190807516c9 0x124301800105de 0x31641a381350032 0x1c6012800b0026) (w 0xc845b282b105c1 0x4c1a38c5900e2 0x2c09a86030002 0x1a8a009c0490032)) (q (w 0x1cc072407180ee 0x2040288727074e 0x1b4340800300ba 0x2c27a82d71096) (w 0x12417785e5004a 0x2c43380130032 0x1fcc009c00b184a 0x9609a8bec8033)))) (q (q (q (w 0x5340ae83410e65 0x942ae856b0002 0x56400581350032 0xcc00040198026) (w 0x2f42b583e30067 0x4c00c8823179a 0x86c12a40138016 0x661038a5d1342)) (q (w 0x75c1c981cd000d 0x81c52e8c270032 0x1e2948a5b12ee 0xa9200cc5350095) (w 0x8dc19940498b2a 0x2942e1404b855a 0x1b630385b30b12 0x262039c4690325))) (q (q (w 0x1d61a7835108de 0x10042d9846911e1 0x16840358ae080ef 0x2b2c04a82ef054e) (w 0x1ae00887f71826 0x2bda03cc55b0f55 0x10041838081978a 0xde41ad407580ea)) (q (w 0xe841f483fd17d2 0x10cc248848f0d12 0x1d5a043c3cb01da 0x137c4b986b500ba) (w 0xc014807b092a 0x29bc061804d0896 0x68c0bd40298802 0x2fe401e82a080f7)))))))) (q (q (q (q (q (w 0x14845d9834a807b 0x10ec1ae83dd1562 0x93c45683150fde 0x22634b88d51356) (w 0x18cc35c8a670079 0x35418b8a330112 0x1fbc0bd88ad10fe 0xf60c781a3062a)) (q (w 0xf601e81a31015 0x2f7c0ea83171329 0xc5401e84f312fa 0x6c01482788113) (w 0xc5401e808900b6 0xd7c38e403d8812 0x134273818f092a 0x1fd43f387e517c6))) (q (q (w 0x31b2044c3150022 0x21cc130810101d2 0x2fe4000880b115a 0x22603d803d0112) (w 0x18ea04cc17f05bd 0x9645ee83b50566 0xbd420d8a4d05e6 0x1eac45781d30d9e)) (q (w 0x18c437486630202 0x17e406e409f8ea6 0x27c47a40a9849e 0x202c0c7809901aa) (w 0x1b7204cc873115a 0xd0c0e982c9072e 0x2641b585ff126e 0x26cc40588730152)))) (q (q (q (w 0x1fbc4d580010ac2 0xf403d8bf90112 0xf62048317062a 0xf203dca9d038d) (w 0x29c4d9403d82ca 0xc5c01e808997f2 0x27e053887e8133 0x94c2638bf91161)) (q (w 0x1c3c52384ed16e2 0xf40008beb029a 0xf618b8099042a 0x285c15a824700a9) (w 0x2660c788110e3e 0xf601e83170d01 0x1a12053ca0f0001 0x190445540a99592))) (q (q (w 0x15439840b392da 0x14cc2ac40b9915a 0x2f64d3859309ce 0x21205fc1b90001) (w 0x83412a4085841a 0x3261068326818b 0x203ec07d0001 0x8344d540838106)) (q (w 0x33e10686c4819b 0x2ce2068c8cf0001 0x2c4400040d3841a 0x36e10681d081b3) (w 0x206ec3bb0001 0x83444140e184ee 0x3be0a1800081d3 0x204ac0950001))))) (q (q (q (w 0x45400040f39592 0x3fe106818681fb 0x122081c4930001 0x8340444049841a) (w 0x2ae05580008113 0x2082c16b0001 0x1ac00040a98152 0x601c800080d7)) (q (w 0x7201cc0370bb5 0x4262258455009a 0x1de2086cb310479 0xf618c803d0346) (w 0x19b420e86930145 0xac40a781df1282 0x44604181268147 0x1d9208ac03d0191))) (q (q (w 0x2c9c14f411798fa 0x47619d83a902ba 0x4860a684e51551 0xa7a091c03d02d9) (w 0x24c40b741218242 0x1b9c323412591ea 0x199433086b10cda 0x1be019806e824f)) (w 0x4ce1978943118d 0x9acc7d0ecd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72846304040974338255061038),(1,14698537099),(2,1080944732324888602),(3,76473745654668519332249714),(4,12482723887),(5,1117019714067316767),(6,1116979573369020446),(7,80273610948714),(8,14564114486),(9,136352328269855),(10,9664471073),(11,85315159272417455037011896745006965187313896180146205),(12,1121528813870317682),(13,8523409192380924551282),(14,14362787926),(15,9335174015815440072885),(16,927847081589350431),(17,1121523315909451977),(18,1035883993750577183),(19,986406528108871734),(20,4685798709417993086737063210123295),(21,100067437764751),(22,118211594018951),(23,626472622171585117411285262450),(24,626467181193672552284583878683),(25,132505043869742),(26,4685796232328693435870563699007547),(27,1761313),(28,704545),(29,344406966280489292627176340900462405435506),(30,1581242),(31,10505658187620803681588654651823965248114730991647),(32,4169401060404111015953),(33,2810231495170523253567504381921249932738805874),(34,1393949039022681677936019624959045249339228186),(35,1139532214645448737),(36,40712211953318274462212936599759372335),(37,11806425149669825126432),(38,127008090284239),(39,41875550120954922289246691318659538966),(40,126453636219014),(41,139103321694353),(42,12618117929805699014681),(43,4888617853993263303116805355560992),(44,5132066191570108750079871444246587),(45,8338914727845095194738),(49,72543850833281343355224119),(50,131956093378672),(51,26296534919090934823247901),(52,118211392626734),(53,41875732783973080378949131845891375136),(54,9335174030110903165042),(55,8892339563656873623585),(56,436958948710481234456654919306464085663766),(57,9335174024612539981938),(58,9187564043225844605042),(59,76473745654661923806494834),(60,925731),(61,338961118836927814845204875627904517799967),(62,113809051181102),(63,113809185431598),(64,9187564043225844564173),(65,113810124955694),(66,5829819724262903169071),(67,31242050878041637754729622104330759610630089695238),(68,15032770593),(70,623979814991158923319480418335),(72,139103322169504),(73,9298275986130812846194),(74,9187564043225642967086),(75,113261912776758),(76,74961296860297266513526839),(77,1044893392028704815),(79,15033253921),(80,299616250035522591037837475895),(81,90553363750259384712343385261445972170757882067214368),(82,1121530463137489065),(83,113813010767918),(84,594281042661925923499612700718),(85,8855369480777396781102),(86,62480003920862672815812206777862651959),(87,284745856257174233466464870422),(88,3813887544877166941502320473594279677359439878),(89,76473745587089785239273586),(90,344406966280491768507586953074131191619699),(91,11806208973589176360985),(92,12618689897404876505143),(93,9335174030106943537182),(94,76171514199764314497966287),(95,127004801294382),(96,66497856869814173953056908),(98,7084346956007787855919),(100,864793395251626031),(102,1966127),(103,7084382987553854324783),(104,113813010653230),(105,626470506182420867191395188783),(108,932325396811464734),(109,9187564043226314096687),(110,1121523315976249390),(111,8523328109439380889689),(112,1044962122310950958),(113,117658348609675),(114,15436529718),(115,626472924403049035414726246582),(116,932353985121181743),(119,596749668300000180995028549678),(120,121510666297542),(121,1040455772629164078),(123,4422040718791956252649551070421024),(125,4888617853391826006118048977059872),(126,927840491164500014),(127,10603585566),(129,1121528813870317614),(130,132506654679086),(132,8523328107238746955801),(133,139103322177639),(134,767592644287603506904402681881),(135,846816880043695580120248672326),(136,1013423726350557230),(137,3911002510041488285725),(138,102266796490799),(139,102258474074142),(140,76473745654660274002067534),(141,13825949754),(142,9335174021312192692257),(143,16107618358),(144,1121520015159574561),(145,123157785853985),(146,2535526531840143661293822783258655),(147,6389575557072351248608943141249056),(149,15034073184),(150,2398346975798534291481),(151,123151812403233),(152,16107913306),(153,215421214094086426220741001247),(154,105557411610654),(158,16913121404),(159,139104932864160),(160,1139547610761887925),(164,299616248522722925113529073690),(170,626470506182425377938855084189),(174,105563720646689),(179,139104395567159),(182,123158188507169),(183,94905288935630121780789279),(184,131945757876279),(185,13873000950870357991480),(192,623997044324473768516387455091),(200,91819019944070),(202,98416089710726),(203,124804368777350),(211,119860660633671),(213,4125806661722910743014263376384913609589063714),(215,42041297796421577053251128640680681504),(217,1121523314097201198),(223,139104932905062),(224,16913399932),(225,309514329630174497402702463008),(230,1085495068377948360),(236,2454456320291001043248023547076630),(237,127006882013353),(238,4868318102953192130084776423186457),(239,299610809352780439751368302624),(252,337597330264126235231457091032810304815133),(255,16107651130),(257,1302635),(258,9335174024612942643314),(259,136905372786861),(261,1139547609687761010),(273,2398324453952106733582),(278,1080963976730959895),(294,123709756276893),(308,1121511768218574962),(311,100617327632498),(321,139102986346675),(323,15436873824),(326,309521584070535900715809177632),(335,105563720744993),(337,925720),(347,4612122915974116999197),(349,9187564043226247241842),(355,1121523315238363340),(357,37783174906860529969782809),(359,5030631850959625915637973905571870),(360,284753715345052498620269723679),(370,1035927980457254935),(379,5801308946536808517059803033034783),(384,1884319),(385,1121528813870309583),(410,990912325082046578),(411,139103657795805),(412,1117016417008943264),(414,16107405340),(417,13893156879),(418,1121523315909517519),(422,1824012830304206920),(425,1966104),(429,14228750536),(436,1747451636638908488),(441,981890277923102751),(442,1135044011470151901),(443,76473745654661374050680946),(446,1035883995898322977),(450,15033311328),(455,139103322218696),(457,127008157278374),(468,136904298930380),(483,1139544861982859464),(484,138554640236685),(487,29318849468124207614500886),(489,136903762043084),(497,105562780213279),(501,1751918947952836614),(506,36272091640008665385730100),(512,120410953375858),(515,120410684416114),(517,792357796619728951528634794016),(518,1966286),(520,2398324455051618361358),(532,9335174029560409325768),(533,1117027412326662344),(534,1121520566727778418),(536,1139547611097399374),(537,15089702383366206349318),(564,9335174018015335997554),(571,76473745564587181741637746),(579,1139537714419007695),(606,139103053611165),(607,98968060395688),(608,262473513392659557448776220682),(611,123709890822301),(620,9335174000970690699378),(629,1139547608681250930),(632,136904298463389),(633,1859699),(634,1884387),(635,119861331747017),(636,1044962121573064870),(640,9335174030110500823154),(647,9187491979034602627275),(657,8302021240799134081227),(669,123709890977992),(678,1139544860841803964),(683,1139547611030061237),(684,138554640236765),(697,37783101264017565484982304),(700,284753715345052498620337020953),(701,2398324453952576544793),(703,136904298438801),(707,98967590600871),(712,1531950),(715,126035128862779262621941786),(717,134155586650226),(718,134154512908402),(727,14905527722240192970804),(728,76171514199764863985188979),(729,139104933027954),(730,136905641074802),(731,136905640812658),(733,139104664068210),(737,9187564043223227007144),(739,123708481200285),(747,1139544862251253964),(750,9335174030110165229682),(753,1080987070233444441),(756,1017933926738837618),(764,1139537714419048655),(770,138554640236747),(771,9187564043223428407410),(778,3514655),(785,3449113),(789,123709823836364),(791,1080987068757049377),(798,12618009843414642122777),(816,3383611),(821,711649014735487006),(826,3547457),(841,3383639),(843,3449175),(844,3514711),(856,3514721),(859,100059182383134),(862,124528251295934270784405529),(867,3416435),(868,37783211994006760236449824),(869,136904768463029),(874,309519467786282299260091490318),(877,124829228345221518832894039),(881,117659959279639),(884,3416445),(885,12214255663),(890,136352328237113),(896,12617969311018801094687),(900,16912449583),(903,1139543211977072800),(906,1139547609016713330),(908,16107700288),(922,136905372278830),(926,160949132097927575430135726094),(927,14631419994),(961,1139531664151781490),(978,3383607),(980,11806208973589243494429),(997,19647073926779507122053142),(1031,9335038907277064642675),(1061,1884366),(1074,58278478815287),(1075,1966310),(1079,1139547609688113266),(1105,1966159),(1107,16913318012),(1109,1139547610090717298),(1117,792357794553666578273781809182),(1120,3383583),(1123,11437373169657520209951),(1126,10551947470165694996502),(1130,3449209),(1135,8486484160886587252763),(1139,846837432704650965130858979350),(1146,86441553801713007995387935),(1149,842271545871089778),(1152,86441775180659589822799886),(1153,1008911880251637793),(1166,19647258394216945615552526),(1171,127007485845639),(1172,1139547610761887858),(1179,127008023109834),(1184,36574286084320138514333728),(1188,2810167),(1189,1292563883072208918),(1190,1139531664017686696),(1192,26599578080272879938953242),(1195,132506654736553),(1201,113260301787166),(1206,1139547610090455154),(1209,127008023109774),(1211,1139547610493419634),(1218,26599578080260235488051214),(1221,16107421726),(1223,13825720350),(1228,113262583087151),(1231,76473745654662473360932978),(1232,16174620839),(1233,1966183),(1235,75264524637605818181296335),(1236,132505715417264),(1240,15033172015),(1248,9150449851754554531870),(1254,777500097263769101223275757627),(1255,1116998267818156087),(1256,126454440779806),(1257,11437499272096421175334),(1260,1040451924875927757),(1261,1116994970222682142),(1264,849303339624973870246088081440),(1266,15436726319),(1269,11585073225236054728730),(1270,9335169526510537777267),(1274,8892371094903123992752),(1275,8080642293663725174896),(1278,86867257516055),(1279,127007486189710),(1302,113643639274792352479641625),(1303,1135044011469996236),(1305,117655865213017),(1306,1040451375120113868),(1307,1121528813870399654),(1308,977398780709625990),(1309,12987016787981636984849),(1325,1139547610493157490),(1326,136905372786864),(1335,1040449725517127830),(1342,15200680102428179562528),(1345,1085494518957400233),(1348,1121523315976560841),(1350,12214255649),(1357,810742502202261534),(1358,8855419042361449373723),(1360,1687576),(1362,13893189767),(1366,1017931725836279922),(1370,15101296729),(1371,10551929453568162258970),(1378,1121523315976364201),(1381,1121530463808970968),(1386,11843895192582221398072),(1387,1035948325181448397),(1394,15436333086),(1398,123159664476249),(1403,136905372827879),(1405,12885426223),(1414,15827824379233628250182),(1417,138554640236748),(1418,16712016078),(1419,284752808613717738307371589657),(1420,126456051449903),(1425,9335137963375833579550),(1426,123709823361169),(1429,72846488039968136470396960),(1434,309519768837001462063827255318),(1435,616566985867709920896671506464),(1437,76473561092630749182853276),(1441,15237528551280588808214),(1443,1116979574979878942),(1449,136354476007629),(1450,124806650757288),(1456,1040455771018895529),(1464,138554640228553),(1474,11437499272096421175318),(1477,98967590600810),(1478,864770300876505137),(1480,16107814959),(1483,1139544862318362829),(1485,1884207),(1488,11806479192865622130720),(1491,11806479192865622065184),(1493,1139547610493149365),(1503,11437373169657520111647),(1508,1008925627905630408),(1509,123159866687693),(1513,11806208974138932191257),(1516,16107962464),(1525,1687599),(1528,539779337260333621221463228444),(1542,1121530463808970936),(1547,1967609152768158539089066319929359),(1548,136903090692231),(1553,1135026959979126877),(1554,15436611648),(1555,1139547611097522381),(1556,309512515282083774287235506198),(1568,15436562490),(1570,15436824666),(1582,1139543211641364653),(1586,15435915288),(1587,1884184),(1590,385048),(1593,1499182),(1598,1302574),(1606,58277807513623),(1612,1022430925538082954),(1615,13825998912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b5a09bc2cf0ee1 0x252414c41438db6 0x12e02581aa828b 0x2cda0a3cc7d02d9) (w 0xf4090414b8936 0x1462018050829f 0x2de39880b70ea5 0x1c620a8c0cb0e61)) (q (w 0x203c2144153807a 0x56e63e898a82af 0x2e433803d0016 0x20c4c5841106a5) (w 0x57e206897300ba 0xbac363866d0095 0x4cc32c87a505d2 0x1eac4328261118e))) (q (q (w 0x1794284855b1116 0x2c0af801d0b96 0x219c0a981ff04c2 0xb42025c98b051e) (w 0x12f40ab81310bc6 0x12c44083cf067a 0x1034544898b045a 0x2c0af801d09e6)) (q (w 0x219c0a981ff04c2 0xabc2bc4133851e 0x4ce63e813282af 0xc0988ab505a1) (w 0x262c0258063071e 0x13cc20680f31512 0x984005815f003a 0xa3c433815303fe)))) (q (q (q (w 0x2f62025cc7d0266 0x262c0098161023a 0x54c0258c7d007a 0xc03280a88097) (w 0x49409882a300c7 0x262c0af82cb003a 0x103443384f3051e 0x7fc130804b0382)) (q (w 0x12e63e803d0e32 0x2a604f855b0c5d 0x2a44c581210025 0x12c63e811d807a) (w 0xa042ab404b819a 0x12c147896d0166 0xf40098116824b 0x4ce0418972822f))) (q (q (w 0x4c0afcc7d0ef5 0xf4009813482c3 0x1dfc06f8962826b 0xf40098771026e) (w 0x33463e828f10ce 0x33401e8160826f 0xf040684137826e 0x27fc25e85d70bee)) (q (w 0xf041ed407f80fe 0x4dc2ad809e82c3 0x4de01e81370c5e 0x1ac4437844b1475) (w 0xccc0208673092a 0xc3c1868b8a8083 0xa9c52d84d90a62 0x156c3858b8d0082))))) (q (q (q (q (w 0x13d42d9803d00fe 0xcf2020c04b024a 0x1034020855b0226 0xe140a9813703fe) (w 0x14055404182b6 0x1dec0398973153a 0x5842eb400598fa 0x19426180ab1252)) (q (w 0x1403d40658b66 0x10463e877b081a 0x12c09b812509ea 0x19400b875480e7) (w 0x1ebc0ff807308fa 0x1400e88a9111e 0xf44138881081a 0x13d40208c7d0ef6))) (q (q (w 0xa3c0258137024a 0x33401e8c7d02da 0x5e63e8780800b 0x4c2020c0050381) (w 0x1de415780c71852 0xb1c099873113b2 0x1c45d04065881a 0x15cc53e407185de)) (q (w 0xf417b8c231182 0x1ce2ad82ef051e 0x2bb439882af00e1 0x7400280d500e6) (w 0x219c020855b00ca 0xa3c0ff813702a6 0x1463e8778800b 0xa400e40058ab6)))) (q (q (q (w 0x774084806300e2 0xa3c39982af018e 0x219c0a981ff0096 0x57c002840d0082) (w 0x160668bd9000a 0x16002803d0151 0x4c2014c50f09cd 0x6cc1ae89510202)) (q (w 0x4a44c58b550922 0x82c27a8c7d0f06 0x1b2c0688b148083 0x4fc0208b3b0306) (w 0xe3c1e384eb0782 0x11b423983a9003a 0x13d41028c7d0896 0xf400581250b66))) (q (q (w 0x140ff804b051e 0x2e408685d48083 0xa3c00e8a330e62 0x1a4422c80b080c7) (w 0x1a4c21980870d12 0x19b407c80610262 0x2f4c096891d1852 0x1cc45c6870b055e)) (q (w 0x1034451855b00f2 0x1860e082ef1346 0x4b407680290921 0x131c030873303ba) (w 0xbbc011803d0afe 0xd1400e822d0382 0x262c1478867081a 0x140a980410016)))))) (q (q (q (q (q (w 0x13a014c04b03fe 0x74116802902e2 0x262c2068867068a 0x54c002828f007a) (w 0x33463e800b0082 0x160668c7d023a 0xf441285670269 0x17541c183688017)) (q (w 0x3d446a81af07d6 0x35c24a84a9083a 0x77c0a489410ce2 0x1cec17687a9015e) (w 0x3cc335809d016a 0x1d744e080050006 0xd400e80df0ee6 0x4c3bf800b09e6))) (q (q (w 0xa61478117007a 0x27844f681a7021d 0x37c4e0800502aa 0x2c2798035003a) (w 0x45c01e80130efe 0x263c5728029051e 0x7e439d803d0026 0xcc48180290ede)) (q (w 0x263c5728035003a 0x4c14787710efe 0x13cc002800b007a 0x1af2014cc7d022e) (w 0x112c38b86e31686 0x263c5728035090e 0x45c27980050016 0x1dfc14789c10052)))) (q (q (q (w 0x263a020c03d0026 0x104025c14d0e1e 0xa4002803d0026 0x41454d402998fa) (w 0x552020c1670f06 0xa3c020804f8986 0xd3413a85ae8083 0x107425483e51676)) (q (w 0x1ac426f84e3092a 0x1ea44a086730b42 0x1bdc020873b05da 0x263c572803301be) (w 0x1dc44e0877f0ee6 0x4c2f2828f0eca 0xa4002800b007a 0xcc4c7404198fa))) (q (q (w 0x104030cc7d1206 0x106002803d0026 0x16742a884230001 0x2a6c4a68b2b0b76) (w 0x17e424381050896 0x27043bf898f15ca 0x2c01e801302ce 0x1414780410052)) (q (w 0x31f4025400198fa 0x401e80050026 0x4c07f40018082 0x72014c001007a) (w 0x13cc0ec803502a2 0x2e400e4035851e 0x26840ed84f906ba 0x27845c5852d12ae))))) (q (q (q (q (w 0xa3c01a804f0f06 0xd645689cf02ce 0xc4e68407001d 0x12740508873124e) (w 0x198435884df092a 0x250433686730b42 0xd43a982ed0f52 0x202c4e788ad01be)) (q (w 0x2e6c2b38beb1362 0x40058005007a 0x3e00080890052 0x23542a8862b00c5) (w 0x19c456a87a50d26 0x121c05b844b0cda 0x202c38781770bf2 0xac45cd856717d6))) (q (q (w 0x3c01480010016 0x159c456400f800a 0x11da000c001001e 0xa0414184eb003e) (w 0x3e4b680b304fe 0x7e181807706ed 0x3032014cc7d0175 0x6b42df89d3054e)) (q (w 0x13cc06e851b0b86 0x2e1201ac52902ce 0xc46224041991a 0xfc09c8901003a) (w 0x138c19983b70116 0x1854358866d09be 0x3094020865d0f4a 0x1eac4458c41007a)))) (q (q (q (w 0x2e6c42580330e16 0x3c2b484310896 0x427a81bf0ac6 0x59c014828f000a) (w 0x219400280011736 0x30940df82870ac6 0x18f2007c001007a 0x200c38f80cb028a)) (q (w 0x197458687288053 0x740148035162e 0x7340a0855107a6 0x112c1c582a70a9a) (w 0x16fc3658acb181a 0x3840d6835d0b86 0x13cc28d80db0a32 0x42948167051e))) (q (q (w 0xcc0034029800a 0x202c08d8567000f 0x40078029007a 0x1c64f4031800a) (w 0x140078029007a 0x7344cf40078002 0x6b438a83930846 0x25dc4638bbf04ae)) (q (w 0x742948a5b054e 0x2fc201ac28f003e 0xdec24a83b7091e 0x138c07683e90826) (w 0x2adc380843b09be 0x185434c86b111ea 0x35403380350cba 0x179463e8b23000e))))))) (q (q (q (q (q (q (w 0x25dc22585cb02ce 0x7c00e8059054e 0xa452d8031051e 0x4002800f0a52) (w 0x1a4c31e8c6c800f 0x1484199835d0cda 0x296c15381ad0422 0xa3c00f801d0a52)) (q (w 0xa9c0a88298807f 0x19b404d83328083 0x209401f80410f4a 0x7402c80070ace) (w 0x296c1538031003e 0xf400785290052 0x1e0008005051e 0x311400e81570e61))) (q (q (w 0x42c22589a708da 0x6fc620884b0ac6 0x14147803d184a 0x2ca007c0070002) (w 0x3c280896d0506 0x4002828f09ea 0xea4073400f800e 0x1c0078529184e)) (q (w 0x4002828f007a 0x27c2b181be800f 0x13b2007c0070002 0x1c0a6800f066e) (w 0x13bc05f8a38801f 0x146c06d85190e1e 0x53414784f30052 0x3c2948007006e)))) (q (q (q (w 0x2e5a00fc0050002 0x51a014c34f039a 0x25dc01483a90112 0x3c294801f0b66) (w 0x1401e8001000e 0x4c63e8ae48003 0x27da003cb9b007a 0x1a4076800300a2)) (q (w 0x5bc00e89eb188a 0x30c57282e50cc2 0x2e8459a8c7d0cda 0x2e6c002856f051e) (w 0x445382ef1096 0x3104130803d184a 0xf46128865001f 0x309400782af18ca))) (q (q (w 0x158c1be400f807a 0x3c04f8287184a 0xf8c572401f807a 0xcc007814d0222) (w 0xf400f8b9b1096 0x2b5c517400f800a 0x14147805b085a 0x212c00784f50002)) (q (w 0x17c36a401f800e 0x1140f782350982 0x5bc080825905b2 0x7c6228c23024e) (w 0xbbc2b7888b0e16 0x30946208001114e 0x1c019800f007a 0x3e0028b9b1096))))) (q (q (q (q (w 0x5bc5d082911199 0x165c093866f0c62 0x7c62288df0936 0x229c177800f0ac6) (w 0xf46128c410002 0x4b4633400f800e 0xa1c05e8c450202 0x229c177884b001e)) (q (w 0xf46128c410002 0x2b92007c007000a 0x482007c00f0602 0x53400a82870222) (w 0x212c0038033001e 0x1e002803d1736 0x4c40582030ec9 0x5cc28d400f807a))) (q (q (w 0x274c16a81ad13b6 0x19c43d2866111aa 0x4c0038ba10cda 0xbbc13084f3007a) (w 0x5463e89c0802b 0x5c01e8013051e 0x2c01e80130002 0x37c1464015801e)) (q (w 0x26c445788ad139e 0x3c00a856717d6 0x1c000803d0016 0x3e04480608017) (w 0xf400980050016 0x4c00080168017 0x3641ee4017807a 0x1254051833506ba)))) (q (q (q (w 0x137c00e83b70706 0x1cec2ea80ad09c6 0x1e9446a86b10ede 0x19c433981c3056e) (w 0x263c5d080df0cda 0x27043bf87730ee2 0xf40098007051e 0x45c00b82ef0016)) (q (w 0x24a00bcc7d026a 0x12540018335124e 0xadc26f88730ea6 0x19cc06f86b10386) (w 0x22bc20588ad139e 0x26c407f88251016 0xa3c00b856717d6 0x2c01e80130002))) (q (q (w 0x4c002800f000e 0x149404c400b807a 0x25cc1ed835d0c0a 0x46c3b2808307ba) (w 0xf400980070002 0x15438b400f800a 0x1a4c1ae836b003a 0x2e84021866d01f6)) (q (w 0x1dfc3b38781131e 0x1c000828f1382 0x2c01e8013000a 0x3e63e800f002a) (w 0x2dc407b853b00ad 0xf44128005000e 0x5600088af1016 0x18c00d836b01f5)))))) (q (q (q (q (q (w 0x1e9434988d5002a 0x273c33686710b8e 0x20942058779115a 0xa3c007856717d6) (w 0x2c5b8803d0026 0x3e0028001000e 0x3c0a680370671 0x1c000800b16e2)) (q (w 0xac1ed400b800a 0x3e2948a5d0c0a 0x1c00584f3146e 0x5614780050002) (w 0x5e0cb8191146d 0x14a400c8bcb1625 0x418180150037 0x5600380050016))) (q (q (w 0x409e82cb1541 0x46c01e8c9f131e 0x7c03a801a803f 0x4ac08d814b0e7e) (w 0xf400a813d193e 0x2c0038001000a 0xf4037401598fa 0x4aa00dc015000a)) (q (w 0x5400d8c9f025e 0x32640644015807a 0x12ac0018753066a 0x2cdc2798873092a) (w 0x209440588af0296 0x2fac4d8808901b6 0xa3c01e80150ace 0x1c002800b0002)))) (q (q (q (w 0x19d44a888ba802b 0x303434d80ed054e 0x16dc365843b0182 0x1f42e189fd032e) (w 0xf439a80ef014e 0xf24181801d040e 0x112c552814d044e 0x13b41ed808f09ce)) (q (w 0xf641ae858506ea 0x28dc27985290c0a 0xa3c0008015001e 0x6e0058007000a) (w 0xbbc15785a10d91 0x20944058731181a 0x6c2b380cf0e12 0x15240a683db011e))) (q (q (w 0x2bdc1ba84ed0c0a 0x401e82070b0a 0x14003800b0a52 0x11b4081401b802a) (w 0xfd200fc4f30302 0x3ac21d841506fe 0x1ba431184390bd6 0x19b433786710d26)) (q (w 0x32c0a682ef174e 0x152400e8aa1055e 0xebc225846d04ea 0x3f457b837509da) (w 0x16141ad8227012a 0x46c00f82070576 0x6c5f5813d193e 0x172c294801516e2))))) (q (q (q (q (w 0x1400080070016 0x1d8a000c03d051e 0xf4009800118e6 0x1e6398a8c800b) (w 0x2e6398001023d 0x39200ac0130d6d 0x10c4035401b8002 0x2c1e580150022)) (q (w 0x43ed803d0fba 0x40038c730036 0xf400980ff000f 0x1c00086ea802b) (w 0x5600a801f8646 0x1c52014c115000d 0x166a015c26f080e 0xc0158197032a))) (q (q (w 0x3c2015c5b31832 0x12fc52d820b0a26 0x22ac38a8269053a 0xae2d980a50056) (w 0x1a018c0cd000d 0x81c2c340339736 0x2eac2798a37158a 0x24003403f8a52)) (q (w 0x170c36580c08013 0x1d4c08382070792 0x20944578b370956 0x16c400485671362) (w 0x28dc5628a890322 0x14a460c800309e6 0xc40038033007e 0x10601e80150052)))) (q (q (q (w 0x242b3808d10e5 0xcc01f80410013 0x1c0148015007a 0x20451740418062) (w 0x9bc203859d0b6a 0x3064001801700da 0xac27b8bc8802f 0x5c18183cb0232)) (q (w 0xa400b803d0012 0x5401980070082 0x18141ed40098062 0x1c00480fe802f) (w 0xae04780c48013 0x13cc5b083db09da 0x297401f86050ab2 0xf40198529040e))) (q (q (w 0x2400a80070052 0x38c024403f8062 0xb140da80a5010a 0x170c276808f1506) (w 0x7341d483c107b6 0x6457b8a5d0c0e 0x14a418182070046 0x306401e803f0066)) (q (w 0x2400a80070052 0x53c09180078062 0x1e00f8015000e 0x260038b910015) (w 0x4c3b5856d0009 0x6a002c007007a 0x2e00389e518e6 0x404a8c730021)))))))) (q (q (q (q (q (w 0x2fac0048a5d0012 0x160058005000e 0x25a004c2070175 0x1419180070002) (w 0x2002c3130003 0xc6c000400791f6 0x4e2c880008017 0x200ac31f0001)) (q (w 0x2ab4000401b85ba 0x662e8000803f 0x4ea011c2230e5d 0x1cba014c0c71296) (w 0x9441140318af6 0xc410c8022804b 0x1441187770026 0x1cbc15780288047))) (q (q (w 0x8c00982110426 0x15ac00288230eee 0x8e0098b190026 0x2744009856b0049) (w 0x8e01180050026 0x84c412857b0e61 0x1400985670432 0xa60668012804b)) (q (w 0x20944e78c8d0e79 0xa406d80050ace 0x13cc0118013004a 0x4c375801301fe) (w 0x4c00289988047 0x8e0058022804b 0x94194856d0041 0x8a010c0230026)))) (q (q (q (w 0x2c008402582da 0x120435086970e02 0xdcc1ec83ed072e 0x112c24a84b90716) (w 0x484276829f0672 0xdc0a6802509de 0x1401080230072 0x1c5c0068a2c8043)) (q (w 0x1e043b581430efe 0x2c9424a80470ada 0x13c43b7815d168e 0x1d9c012829f049a) (w 0x8c01c814d0026 0x3600a80050042 0x8614f805302b9 0x4a011cbeb0025))) (q (q (w 0xd0c39e402595f6 0x100453780c301fe 0x340058013004e 0x2d4c0128a3506d6) (w 0x13400583030dea 0x27d2013c0230052 0x148c1d680d3011e 0xf7401385f90122)) (q (w 0x1341b5893701d2 0x9e01480230026 0x22ac234843f01e1 0x341e581190bba) (w 0xec01680068063 0xbc00184010bd2 0x9c27a801f0062 0xe011800d0052))))) (q (q (q (q (w 0x197430a869911cd 0xd400840078896 0x2c00e800b000e 0x464004800d0046) (w 0xf2c00580030dc6 0x305a003c0230052 0x4c4d8873d0426 0x3fc00580130dd6)) (q (w 0x1b8c00e8013004a 0x2c00180070dea 0xf740ed802a8013 0x1672008c3651352) (w 0x10ac21185fb0036 0x121c000801108f2 0x1c004870f0bf2 0x8c001800d0026))) (q (q (w 0x60098b9b0052 0x6000802102d9 0x112c02e835d1309 0x3c00c80170a42) (w 0x2c181801d0a52 0xc0c37180ff001a 0x8c00580130052 0x2e6c00940018002)) (q (w 0x8643e540018002 0x1cf2001c73d0426 0x1cc43f78343018e 0x4c2b3800b06d6) (w 0x1cc400187ee800f 0x4c00386e30ace 0x8c00580010dea 0x1e00980ff004a)))) (q (w 0x1fb439780c70005 0x9437a80130ad6 0x60058001000e 0x600080ff0025) (w 0x940ac8c6d0025 0x5400980ff0002 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h104 h117
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),Z2102,Z3317⟩,⟨⟨Z345,Z4137,Z345,Z345⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨Z634,Z1533,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z823,(R u34 Z1810 34),(R (R Z2908 u104 104) u119 119),Z3980⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1169 95),(R u34 Z2137 34),Z3432⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1372 95),Z2339,Z3737⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),(R (R Z2645 u119 119) u123 123),(R Z3925 u76 76)⟩,⟨(R u82 Z907 82),Z1880,Z2965,Z3999⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4103,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨Z491,Z1424,Z2364,Z3817⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),(R u55 Z2704 55),Z3944⟩,⟨Z970,(R u98 Z1937 98),Z3010,Z4020⟩⟩,⟨⟨⟨Z305,(R Z4119 u117 117),Z305,Z305⟩,Z1248,Z2240,Z3589⟩,⟨(R Z559 u76 76),Z1479,(R (R Z2459 u47 47) u64 64),Z3864⟩,⟨Z787,Z1769,(R u63 (R u55 Z2815 55) 63),Z3963⟩,⟨Z1023,Z2016,(R (R Z3120 u123 123) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4059,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),(R Z2112 u97 97),Z3323⟩,⟨⟨Z351,Z4142,Z351,Z351⟩,(R u82 Z1331 82),Z2307,Z3651⟩,⟨Z653,Z1541,Z2594,Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z2912,Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R u98 Z2154 98),Z3445⟩,⟨⟨(R u1 Z424 1),(R Z4158 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,Z2344,Z3756⟩,⟨Z700,Z1606,Z2678,(R Z3930 u76 76)⟩,⟨(R u82 Z914 82),(R (R Z1899 u97 97) u117 117),Z2977,Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4107,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1223,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z519,Z1438,Z2369,Z3837⟩,⟨(R u95 Z767 95),(R u34 Z1714 34),Z2753,Z3950⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),Z3017,Z4025⟩⟩,⟨⟨⟨Z314,Z4123,Z314,Z314⟩,Z1265,Z2252,Z3602⟩,⟨Z588,Z1501,(R (R Z2483 u104 104) u111 111),Z3874⟩,⟨Z791,Z1780,(R u63 (R u55 Z2823 55) 63),Z3967⟩,⟨Z1046,Z2064,(R (R Z3198 u61 61) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R u55 Z1136 55),(R u34 Z2119 34),Z3328⟩,⟨⟨Z396,Z4146,Z396,Z396⟩,Z1344,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z660,Z1547,(R u55 Z2613 55),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2166,Z3462⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1401,Z2355,Z3762⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),Z2682,(R (R Z3935 u76 76) u117 117)⟩,⟨Z940,(R u34 Z1906 34),Z2991,Z4010⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2228,Z3553⟩,⟨Z529,Z1447,Z2375,Z3848⟩,⟨Z779,(R u98 Z1736 98),Z2793,Z3955⟩,⟨(R u82 Z997 82),(R u55 Z1968 55),(R (R Z3093 u59 59) u64 64),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z323,Z4127,Z323,Z323⟩,Z1280,Z2261,Z3616⟩,⟨Z622,Z1508,Z2488,Z3881⟩,⟨Z795,Z1792,(R u55 Z2860 55),Z3972⟩,⟨(R u18 Z1081 18),Z2080,Z3220,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4068,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u55 Z1148 55),(R u34 Z2131 34),Z3341⟩,⟨⟨(R Z404 u104 104),Z4150,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1366 u31 31) u59 59),Z2331,Z3722⟩,⟨Z666,(R u127 (R u95 Z1589 95) 127),(R (R Z2641 u119 119) u123 123),(R Z3921 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,(R (R Z2959 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z194,(R Z4093 u117 117),Z194,Z194⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1407,Z2359,Z3794⟩,⟨(R (R Z748 u31 31) u47 47),(R u95 Z1637 95),Z2696,(R Z3939 u76 76)⟩,⟨Z962,(R u34 Z1917 34),Z2997,Z4016⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4115,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,Z2232,Z3574⟩,⟨Z551,(R (R Z1471 u31 31) u61 61),Z2381,Z3859⟩,⟨Z783,(R u98 Z1742 98),(R Z2804 u117 117),Z3959⟩,⟨(R u82 Z1008 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3111,Z4033⟩⟩,⟨⟨⟨Z336,Z4132,Z336,Z336⟩,(R u18 Z1297 18),(R Z2273 u76 76),Z3632⟩,⟨Z630,Z1515,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z812,Z1799,(R u55 Z2869 55),(R Z3976 u117 117)⟩,⟨(R u18 Z1088 18),Z2091,(R (R Z3225 u125 125) u128 128),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2103,Z3318⟩,⟨⟨Z346,Z4138,Z346,Z346⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3641⟩,⟨Z643,Z1535,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨(R Z824 u76 76),(R u34 Z1811 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1172 95),(R u98 Z2145 98),Z3434⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1384 95),Z2341,Z3739⟩,⟨Z690,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),(R Z3926 u76 76)⟩,⟨(R u82 Z909 82),Z1882,Z2966,Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1217,(R Z2218 u111 111),Z3496⟩,⟨Z512,Z1427,Z2365,Z3823⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1666 1) 34),Z2710,Z3945⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3013,Z4022⟩⟩,⟨⟨⟨Z308,Z4120,Z308,Z308⟩,Z1251,Z2241,Z3591⟩,⟨(R Z560 u76 76),(R u95 Z1485 95),(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z788,Z1777,(R u63 (R u55 Z2817 55) 63),Z3964⟩,⟨Z1032,Z2020,(R (R Z3122 u123 123) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),(R Z2114 u97 97),Z3324⟩,⟨⟨Z363,(R Z4143 u117 117),Z363,Z363⟩,(R u82 Z1332 82),Z2320,Z3670⟩,⟨Z654,Z1542,(R u55 Z2601 55),(R Z3913 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2922,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u98 Z2157 98),Z3452⟩,⟨⟨(R u65 Z437 65),(R Z4159 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2345,Z3758⟩,⟨Z719,(R Z1627 u31 31),Z2679,(R Z3931 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1901 u97 97) u117 117),Z2978,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2223,Z3521⟩,⟨Z522,(R Z1441 u76 76),Z2370,Z3840⟩,⟨(R Z772 u111 111),(R u34 Z1719 34),Z2762,Z3951⟩,⟨(R u18 Z983 18),Z1958,Z3071,Z4026⟩⟩,⟨⟨⟨Z315,Z4124,Z315,Z315⟩,Z1271,Z2254,Z3613⟩,⟨Z590,Z1502,(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨Z792,Z1789,(R u63 (R u55 Z2824 55) 63),Z3969⟩,⟨(R Z1072 u117 117),Z2067,(R (R Z3199 u61 61) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u55 Z1139 55),(R u34 Z2122 34),Z3333⟩,⟨⟨(R Z401 u104 104),Z4147,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1362 u31 31),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z663,(R u127 (R u95 Z1583 95) 127),Z2623,Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2946,Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,Z2170,Z3463⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,Z2356,Z3763⟩,⟨Z723,(R (R Z1631 u31 31) u64 64),Z2690,(R Z3936 u76 76)⟩,⟨Z950,(R u34 Z1910 34),Z2992,Z4011⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,Z1228,Z2229,Z3559⟩,⟨Z530,Z1453,Z2376,Z3849⟩,⟨Z780,(R u98 Z1737 98),Z2794,(R Z3956 u117 117)⟩,⟨(R u82 Z998 82),(R u55 Z1970 55),(R (R Z3094 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨Z330,(R Z4128 u117 117),Z330,Z330⟩,Z1282,Z2266,Z3618⟩,⟨Z625,Z1509,Z2511,(R Z3895 u76 76)⟩,⟨Z796,(R Z1794 u97 97),(R u55 Z2863 55),Z3973⟩,⟨(R u18 Z1082 18),Z2086,Z3221,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4069,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u95 Z1160 95),(R u34 Z2132 34),Z3385⟩,⟨⟨(R Z405 u104 104),Z4151,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1367 u31 31) u59 59),Z2332,Z3724⟩,⟨Z667,(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u82 Z902 82),Z1866,(R (R Z2960 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1205,(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z460,Z1411,Z2361,Z3799⟩,⟨(R (R Z749 u31 31) u47 47),(R u95 Z1638 95),Z2697,Z3940⟩,⟨Z963,(R u34 Z1918 34),Z2998,Z4017⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4116,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,Z2233,Z3575⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),Z2435,Z3860⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2808 55) 63),Z3960⟩,⟨(R u82 Z1009 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3112,Z4034⟩⟩,⟨⟨⟨Z341,Z4134,Z341,Z341⟩,(R u18 Z1302 18),(R Z2275 u76 76),Z3633⟩,⟨Z631,Z1516,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨Z813,(R u34 Z1800 34),Z2898,Z3977⟩,⟨(R u18 Z1089 18),Z2093,(R (R Z3226 u125 125) u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2106,Z3319⟩,⟨⟨Z347,Z4139,Z347,Z347⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3642⟩,⟨Z648,Z1536,(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨(R Z826 u76 76),(R u34 Z1812 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4074 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3437⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1391 u123 123),Z2342,Z3741⟩,⟨Z694,(R u127 (R u95 Z1599 95) 127),Z2647,(R Z3928 u76 76)⟩,⟨(R u82 Z910 82),Z1887,Z2968,Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4105,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z513,Z1429,Z2367,Z3833⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1668 1) 34),(R u55 Z2713 55),Z3946⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z3015,Z4023⟩⟩,⟨⟨⟨Z309,Z4121,Z309,Z309⟩,Z1259,Z2242,Z3595⟩,⟨(R Z562 u76 76),(R Z1498 u125 125),Z2474,Z3868⟩,⟨Z789,Z1778,(R u63 (R u55 Z2820 55) 63),Z3965⟩,⟨Z1038,Z2029,Z3177,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R Z2115 u97 97),Z3325⟩,⟨⟨Z384,(R Z4144 u117 117),Z384,Z384⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z657,Z1545,(R u55 Z2606 55),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u98 Z2158 98),Z3458⟩,⟨⟨(R u65 Z441 65),(R Z4160 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1399,Z2351,Z3759⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),Z2680,(R Z3933 u76 76)⟩,⟨Z917,(R (R Z1903 u97 97) u117 117),Z2989,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4109 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1225,Z2224,Z3525⟩,⟨Z524,(R Z1443 u76 76),Z2371,Z3841⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2773,Z3952⟩,⟨(R u18 Z985 18),(R u55 Z1961 55),Z3087,Z4027⟩⟩,⟨⟨⟨Z318,Z4125,Z318,Z318⟩,Z1274,Z2255,Z3614⟩,⟨Z618,Z1503,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3876⟩,⟨Z793,Z1790,(R u63 (R u55 Z2826 55) 63),Z3970⟩,⟨(R Z1074 u117 117),Z2076,(R (R Z3200 u61 61) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4065,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1142 55),(R u34 Z2125 34),Z3337⟩,⟨⟨(R Z402 u104 104),Z4148,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1363 u31 31) u59 59),Z2329,Z3718⟩,⟨Z664,(R u127 (R u95 Z1586 95) 127),Z2624,(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1850 u104 104),Z2947,Z3993⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4085,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,Z2357,Z3764⟩,⟨Z724,(R u95 Z1634 95),Z2691,(R Z3937 u76 76)⟩,⟨Z952,(R u34 Z1911 34),Z2994,Z4013⟩⟩,⟨⟨⟨Z262,Z4113,Z262,Z262⟩,Z1229,Z2230,Z3560⟩,⟨Z531,(R (R Z1469 u31 31) u61 61),Z2377,Z3854⟩,⟨Z781,(R u98 Z1739 98),Z2795,Z3957⟩,⟨(R u82 Z1000 82),(R u55 Z1974 55),(R (R Z3096 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨Z333,Z4129,Z333,Z333⟩,Z1288,Z2270,Z3619⟩,⟨Z626,Z1510,(R (R Z2537 u97 97) u117 117),Z3896⟩,⟨Z797,(R Z1795 u97 97),(R u55 Z2865 55),Z3974⟩,⟨(R u18 Z1083 18),Z2088,Z3223,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u34 Z2134 34),Z3412⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R u95 Z1368 95),Z2333,Z3733⟩,⟨Z668,(R u127 (R u95 Z1594 95) 127),(R Z2643 u119 119),(R Z3923 u76 76)⟩,⟨(R u82 Z903 82),Z1867,(R (R Z2961 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4097,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1212,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z472,Z1412,Z2362,Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1640 95),Z2699,Z3942⟩,⟨Z964,(R u34 Z1922 34),Z3003,Z4018⟩⟩,⟨⟨⟨Z300,Z4117,Z300,Z300⟩,Z1242,Z2235,Z3578⟩,⟨Z556,(R u95 Z1474 95),Z2446,Z3861⟩,⟨Z785,Z1746,(R u63 (R u55 Z2811 55) 63),Z3961⟩,⟨(R u82 Z1011 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨Z342,Z4135,Z342,Z342⟩,(R u18 Z1305 18),Z2276,Z3635⟩,⟨Z632,Z1525,(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨Z818,(R u34 Z1802 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3978⟩,⟨(R u18 Z1094 18),Z2096,(R (R Z3227 u125 125) u128 128),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2109,Z3321⟩,⟨⟨Z350,Z4140,Z350,Z350⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3644⟩,⟨Z651,Z1539,(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨(R Z828 u76 76),(R u34 Z1813 34),(R (R Z2911 u104 104) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u98 Z2151 98),Z3439⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,Z2343,Z3745⟩,⟨Z695,(R u95 Z1600 95),Z2670,(R Z3929 u76 76)⟩,⟨(R u82 Z912 82),Z1893,Z2971,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1222,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨Z518,Z1433,Z2368,Z3835⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1669 1) 34),(R u55 Z2716 55),Z3949⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),Z3016,Z4024⟩⟩,⟨⟨⟨Z310,Z4122,Z310,Z310⟩,Z1260,Z2250,Z3596⟩,⟨Z584,Z1500,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3873⟩,⟨Z790,Z1779,(R u63 (R u55 Z2821 55) 63),Z3966⟩,⟨Z1043,Z2031,Z3196,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4062,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u55 Z1133 55),Z2117,Z3327⟩,⟨⟨Z387,Z4145,Z387,Z387⟩,Z1341,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z659,Z1546,(R u55 Z2607 55),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u98 Z2160 98),Z3460⟩,⟨⟨(R u65 Z443 65),(R Z4161 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1400,Z2354,Z3760⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),Z2681,(R Z3934 u76 76)⟩,⟨Z922,Z1905,Z2990,Z4009⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,Z2227,Z3546⟩,⟨Z525,(R Z1445 u76 76),Z2374,Z3847⟩,⟨Z778,(R u98 Z1735 98),Z2776,Z3954⟩,⟨(R u18 Z986 18),(R u55 Z1964 55),(R (R Z3092 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z320,Z4126,Z320,Z320⟩,Z1277,Z2257,Z3615⟩,⟨Z621,Z1504,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3879⟩,⟨Z794,Z1791,Z2859,Z3971⟩,⟨(R u18 Z1077 18),Z2077,(R (R Z3201 u61 61) u64 64),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4067,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u55 Z1145 55),(R u34 Z2128 34),Z3339⟩,⟨⟨(R Z403 u104 104),Z4149,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1364 u31 31) u59 59),Z2330,Z3719⟩,⟨Z665,(R u127 (R u95 Z1588 95) 127),Z2630,(R Z3919 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2948,Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4091,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1200,(R Z2192 u47 47),Z3467⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1406,Z2358,Z3765⟩,⟨(R (R Z747 u31 31) u47 47),(R u95 Z1635 95),Z2692,(R Z3938 u76 76)⟩,⟨Z961,(R u34 Z1916 34),Z2995,Z4014⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,Z1235,Z2231,Z3572⟩,⟨Z532,(R (R Z1470 u31 31) u61 61),Z2380,Z3858⟩,⟨Z782,(R u98 Z1740 98),(R Z2802 u117 117),Z3958⟩,⟨(R u82 Z1007 82),(R u55 Z1977 55),(R Z3097 u64 64),Z4032⟩⟩,⟨⟨⟨Z335,Z4131,Z335,Z335⟩,(R u18 Z1290 18),(R Z2271 u76 76),Z3620⟩,⟨Z628,Z1513,(R (R Z2539 u97 97) u117 117),Z3897⟩,⟨Z807,(R Z1796 u97 97),(R u55 Z2866 55),Z3975⟩,⟨(R u18 Z1087 18),Z2089,(R (R Z3224 u125 125) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1163 95),(R u34 Z2135 34),Z3417⟩,⟨⟨(R u1 Z411 1),(R Z4153 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1370,Z2338,Z3735⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),(R Z2644 u123 123),(R Z3924 u76 76)⟩,⟨(R u82 Z906 82),Z1875,(R (R Z2964 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4099,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2198,Z3493⟩,⟨(R Z484 u2 2),Z1413,Z2363,Z3816⟩,⟨(R u95 Z753 95),Z1643,(R u55 Z2703 55),Z3943⟩,⟨Z967,(R u98 Z1936 98),Z3004,Z4019⟩⟩,⟨⟨⟨Z302,Z4118,Z302,Z302⟩,Z1247,Z2236,Z3579⟩,⟨Z558,(R u95 Z1476 95),(R (R Z2458 u47 47) u64 64),Z3863⟩,⟨Z786,Z1751,(R u63 (R u55 Z2814 55) 63),Z3962⟩,⟨(R u82 Z1012 82),Z2013,(R (R Z3119 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨Z344,(R Z4136 u117 117),Z344,Z344⟩,(R u82 Z1316 82),Z2283,Z3637⟩,⟨Z633,Z1530,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z819,(R u34 Z1803 34),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R u82 Z1107 82),Z2097,(R Z3229 u128 128),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
