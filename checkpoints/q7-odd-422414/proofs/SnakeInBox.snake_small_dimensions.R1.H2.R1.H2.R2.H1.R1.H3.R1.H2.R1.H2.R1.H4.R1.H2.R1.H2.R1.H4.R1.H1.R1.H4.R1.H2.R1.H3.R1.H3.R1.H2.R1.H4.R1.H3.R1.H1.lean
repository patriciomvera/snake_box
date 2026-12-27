import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 1515577) (lf 134155989614776) (lf 17314234374)) (node (lf 47830836371475) (lf 1663051) (lf 3359063) (lf 47830836371475)) (node (lf 2214846481) (lf 14832804051) (lf 1425454) (lf 2214846481)) (node (lf 12684992683) (lf 193520221159456) (lf 12684992683) (lf 12684992683))) (node (node (lf 1400987) (lf 103916399648939) (lf 3375389) (lf 1400987)) (node (lf 1269787) (lf 7315496973) (lf 3359083) (lf 1269787)) (node (lf 160532187676712) (lf 118211661586583) (lf 128657222615126) (lf 160532187676712)) (node (lf 96218677297294) (lf 127558852591782) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11745239183) (lf 103916399599773) (lf 3211559) (lf 11745239183)) (node (lf 14698143899) (lf 936862535504150670) (lf 3506557) (lf 14698143899)) (node (lf 3825541159) (lf 14564384921) (lf 3825541159) (lf 3825541159)) (node (lf 133603213615283) (lf 1639370194860736556) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1812127763) (lf 127008023060679) (lf 3375425) (lf 1812127763)) (node (lf 1302559) (lf 63228026183699) (lf 119856968712216) (lf 1302559)) (node (lf 11745468587) (lf 6241869901) (lf 11745468587) (lf 11745468587)) (node (lf 12416622741) (lf 16443662549) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 92919001391241) (lf 3825541145) (lf 3162371) (lf 92919001391241)) (node (lf 118208171548823) (lf 129206509478091) (lf 3391835) (lf 118208171548823)) (node (lf 2214797329) (lf 16443449557) (lf 119858981978166) (lf 2214797329)) (node (lf 12684992653) (lf 133606435250403) (lf 12684992653) (lf 12684992653))) (node (node (lf 10537279629) (lf 103366643826858) (lf 3359007) (lf 10537279629)) (node (lf 50031738724379) (lf 14832771277) (lf 3285391) (lf 50031738724379)) (node (lf 12081004712) (lf 118211594469526) (lf 128657491050586) (lf 12081004712)) (node (lf 3288719377) (lf 15638012073) (lf 3288719377) (lf 3288719377))) (node (node (lf 113811198713999) (lf 175925887434800) (lf 3408175) (lf 113811198713999)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 85771570872336) (lf 85837127663781805736280084)) (node (lf 11342766217) (lf 1558296054712647754) (lf 11342766217) (lf 11342766217)) (node (lf 133053390684339) (lf 64329148424243) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 5570256915) (lf 126458200129735) (lf 3547567) (lf 5570256915)) (node (lf 720663361889681550) (lf 133605361361107) (lf 102265050841116) (lf 720663361889681550)) (node (lf 12550791339) (lf 761941) (lf 12550791339) (lf 12550791339)) (node (lf 1499191) (lf 942167) (lf 1499191) (lf 1499191)))) (node (node (node (lf 109962438312073) (lf 12416639129) (lf 3326211) (lf 109962438312073)) (node (lf 117658348617879) (lf 129207314800843) (lf 3318163) (lf 117658348617879)) (node (lf 88521357631633) (lf 1761367) (lf 119859250413626) (lf 88521357631633)) (node (lf 1360113478899417102) (lf 1892455) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 43431850270727) (lf 1548349) (lf 3522847) (lf 43431850270727)) (node (lf 10404224882845128286226) (lf 8707854109071898132620) (lf 3162487) (lf 10404224882845128286226)) (node (lf 127005338443943) (lf 5973401625) (lf 133056342933606) (lf 127005338443943)) (node (lf 97318457409704) (lf 1630361895557480490) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 113811198828687) (lf 178126521466952) (lf 3211569) (lf 113811198828687)) (node (lf 121508719730837) (lf 114912858316945) (lf 119856431841296) (lf 121508719730837)) (node (lf 15637815465) (lf 1558295504352788506) (lf 15637815465) (lf 15637815465)) (node (lf 3825639445) (lf 133605898215603) (lf 3825639445) (lf 3825639445))) (node (node (lf 116560313385109) (lf 14564270279) (lf 3342661) (lf 116560313385109)) (node (lf 87971601760398) (lf 133055538430163) (lf 126454307012636) (lf 87971601760398)) (node (lf 1053944579064430763) (lf 121510733389981) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 3691405351) (lf 712759) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 1663117) (lf 1531963) (lf 3547567) (lf 1663117)) (node (lf 119307280507029) (lf 1053962173398221003) (lf 3514795) (lf 119307280507029)) (node (lf 88521290514576) (lf 5839151127) (lf 128656685744206) (lf 88521290514576)) (node (lf 96218744414351) (lf 127008828350631) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 25840603750407) (lf 499765) (lf 3260709) (lf 25840603750407)) (node (lf 12550643867) (lf 1504246261309063182) (lf 3219847) (lf 12550643867)) (node (lf 126455515512999) (lf 14564384981) (lf 126455515512999) (lf 126455515512999)) (node (lf 1466419) (lf 129207784521898) (lf 1466419) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 14228750536) (lf 3391803) (lf 7674566190327676371080)) (node (lf 8117414157133615939732) (lf 114912791167120) (lf 85772107743256) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 120960977617050) (lf 58827026571307) (lf 58827026571307)) (node (lf 12685058227) (lf 133605831098546) (lf 12685058227) (lf 12685058227))) (node (node (lf 17044108140551) (lf 15638077641) (lf 3490127) (lf 17044108140551)) (node (lf 2214846493) (lf 7852466261) (lf 117658348077086) (lf 2214846493)) (node (lf 7315267629) (lf 121510263619740) (lf 7315267629) (lf 7315267629)) (node (lf 101167352135846) (lf 2007225) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 2617368583) (lf 3825655861) (lf 208914994790492) (lf 2617368583)) (node (lf 47830836371463) (lf 50033081294923) (lf 3539287) (lf 47830836371463)) (node (lf 270367) (lf 16443416787) (lf 102266795671606) (lf 270367)) (node (lf 15906218155) (lf 193519952724000) (lf 15906218155) (lf 15906218155))) (node (node (lf 1663131) (lf 103916399648923) (lf 3391773) (lf 1663131)) (node (lf 32437673631771) (lf 14027432139) (lf 3457387) (lf 32437673631771)) (node (lf 1417385) (lf 118761685926086) (lf 1753174) (lf 1417385)) (node (lf 1450033) (lf 127008761233574) (lf 1450033) (lf 1450033))) (node (node (lf 13892722831) (lf 103916332548268) (lf 3309863) (lf 13892722831)) (node (lf 120409073901723) (lf 114363102478478) (lf 3539325) (lf 120409073901723)) (node (lf 3825606697) (lf 14564368537) (lf 3825606697) (lf 3825606697)) (node (lf 133603213631667) (lf 15906717868) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 3422740499) (lf 127008023109831) (lf 3408193) (lf 3422740499)) (node (lf 1288047087694594070) (lf 12470512451469814947858) (lf 126454038577176) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 761947) (lf 129204361732267) (lf 129204361732267)) (node (lf 12685058197) (lf 16443662517) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 110511187435657) (lf 12416639157) (lf 3195139) (lf 110511187435657)) (node (lf 118209782161559) (lf 13893214411) (lf 3473755) (lf 118209782161559)) (node (lf 270361) (lf 16443482325) (lf 126456051843126) (lf 270361)) (node (lf 15906349229) (lf 15705358563) (lf 15906349229) (lf 15906349229))) (node (node (lf 11611021453) (lf 103366643826842) (lf 3408159) (lf 11611021453)) (node (lf 50029859659795) (lf 15906513101) (lf 3482023) (lf 50029859659795)) (node (lf 1368103) (lf 1777753) (lf 1785946) (lf 1368103)) (node (lf 11215841098488869093392) (lf 128108541313192) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 11745353871) (lf 175925887434784) (lf 3457327) (lf 11745353871)) (node (lf 85837127663781805736280076) (lf 5436465229) (lf 86871082516496) (lf 85837127663781805736280076)) (node (lf 15637749927) (lf 12765561280206010400794) (lf 15637749927) (lf 15637749927)) (node (lf 3825639475) (lf 134706483716307) (lf 3825639475) (lf 3825639475))) (node (node (lf 15944596496403) (lf 1646665) (lf 3178821) (lf 15944596496403)) (node (lf 720663361889681550) (lf 133605361377491) (lf 113260167282716) (lf 720663361889681550)) (node (lf 129205167055019) (lf 761933) (lf 129205167055019) (lf 129205167055019)) (node (lf 3825655859) (lf 942135) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 1171597) (lf 12416622745) (lf 3350935) (lf 1171597)) (node (lf 117659959230615) (lf 14698537163) (lf 3375457) (lf 117659959230615)) (node (lf 88521357598865) (lf 5973401683) (lf 126456320278586) (lf 88521357598865)) (node (lf 1360113478899384334) (lf 128108608643271) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 25840603766799) (lf 4094124061) (lf 3178789) (lf 25840603766799)) (node (lf 10404369013426366930962) (lf 1695823) (lf 3252619) (lf 10404369013426366930962)) (node (lf 127005875314855) (lf 5973385241) (lf 1917034) (lf 127005875314855)) (node (lf 97318457409680) (lf 129758144512202) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 927837191354318991) (lf 1679561) (lf 3162419) (lf 927837191354318991)) (node (lf 121508719730829) (lf 114912858284177) (lf 126453501706256) (lf 121508719730829)) (node (lf 15637749897) (lf 121510733439131) (lf 15637749897) (lf 15637749897)) (node (lf 7852204085) (lf 134156727894226) (lf 7852204085) (lf 7852204085))) (node (node (lf 116560313417877) (lf 15638012103) (lf 3359055) (lf 116560313417877)) (node (lf 87421510402190) (lf 133055538446547) (lf 1277980) (lf 87421510402190)) (node (lf 3288703019) (lf 121510666338508) (lf 3288703019) (lf 3288703019)) (node (lf 101717107957911) (lf 1684408939645157430) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 1269903) (lf 1414163272303001642) (lf 3383707) (lf 1269903)) (node (lf 88520954929289) (lf 1679437) (lf 3539297) (lf 88520954929289)) (node (lf 88521290481808) (lf 12617969311018801217558) (lf 1687630) (lf 88521290481808)) (node (lf 96768768688294) (lf 127558852821190) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43433863536647) (lf 499757) (lf 3309861) (lf 43433863536647)) (node (lf 14698127515) (lf 1504246261309030414) (lf 3375485) (lf 14698127515)) (node (lf 126456052383911) (lf 119311441764505) (lf 126456052383911) (lf 126456052383911)) (node (lf 11289920813158069854226) (lf 1941613) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 3506491) (lf 7674638247921714299016)) (node (lf 8117414157133615939724) (lf 114912656949392) (lf 86871619387416) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 120960977551514) (lf 58827831894059) (lf 58827831894059)) (node (lf 12148170901) (lf 2007157) (lf 12148170901) (lf 12148170901))) (node (node (lf 30238650343447) (lf 14027399305) (lf 3539279) (lf 30238650343447)) (node (lf 2214846489) (lf 5973385237) (lf 126454441230366) (lf 2214846489)) (node (lf 7315365933) (lf 6241853521) (lf 7315365933) (lf 7315365933)) (node (lf 101167352135830) (lf 16443449529) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 2617434119) (lf 3825655833) (lf 208914994659388) (lf 2617434119)) (node (lf 47832447049751) (lf 58829979639883) (lf 3211609) (lf 47832447049751)) (node (lf 2214830105) (lf 14295916693) (lf 113261912113206) (lf 2214830105)) (node (lf 12685025453) (lf 1859683) (lf 12685025453) (lf 12685025453))) (node (node (lf 1663147) (lf 102816351084699) (lf 3490077) (lf 1663147)) (node (lf 50029859676187) (lf 14832738507) (lf 3244397) (lf 50029859676187)) (node (lf 1482921) (lf 118761685926038) (lf 133055269191766) (lf 1482921)) (node (lf 3288719405) (lf 15638257865) (lf 3288719405) (lf 3288719405))) (node (node (lf 96217938927759) (lf 103915929829532) (lf 3326251) (lf 96217938927759)) (node (lf 14698373275) (lf 114363102445710) (lf 3383707) (lf 14698373275)) (node (lf 11879653543) (lf 14564270233) (lf 11879653543) (lf 11879653543)) (node (lf 102266796671155) (lf 15906472108) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 5570224147) (lf 117661570236615) (lf 3506497) (lf 5570224147)) (node (lf 1288047087694594062) (lf 120410953392339) (lf 1245208) (lf 1288047087694594062)) (node (lf 12550774955) (lf 6241869853) (lf 12550774955) (lf 12550774955)) (node (lf 16443220149) (lf 134706416484532) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 109961364504713) (lf 101717107875993) (lf 3227907) (lf 109961364504713)) (node (lf 118209782210711) (lf 14698520779) (lf 3490139) (lf 118209782210711)) (node (lf 270353) (lf 14832803989) (lf 128655075131446) (lf 270353)) (node (lf 1433647) (lf 16242229475) (lf 1433647) (lf 1433647))) (node (node (lf 13758603405) (lf 103366643761306) (lf 3473695) (lf 13758603405)) (node (lf 50031738740763) (lf 15906611405) (lf 3309941) (lf 50031738740763)) (node (lf 10847144912192706764806) (lf 5973401685) (lf 128658296356966) (lf 10847144912192706764806)) (node (lf 97318524526737) (lf 1925227) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13892837519) (lf 175925887369248) (lf 3506479) (lf 13892837519)) (node (lf 121508719730843) (lf 5436465225) (lf 102264245534736) (lf 121508719730843)) (node (lf 12416589993) (lf 1558296054712647706) (lf 12416589993) (lf 12416589993)) (node (lf 7852171315) (lf 134706483716275) (lf 7852171315) (lf 7852171315))) (node (node (lf 99516339658901) (lf 5973352521) (lf 3195205) (lf 99516339658901)) (node (lf 87971601793174) (lf 119861130461395) (lf 117658213859356) (lf 87971601793174)) (node (lf 15772016811) (lf 761885) (lf 15772016811) (lf 15772016811)) (node (lf 3825655847) (lf 843863) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 1269901) (lf 12416524441) (lf 3482023) (lf 1269901)) (node (lf 117659959279767) (lf 15772278987) (lf 3408225) (lf 117659959279767)) (node (lf 88521223381137) (lf 5973401671) (lf 1523770) (lf 88521223381137)) (node (lf 1360112928808026126) (lf 128108608643239) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 43432789811215) (lf 499771) (lf 3195173) (lf 43432789811215)) (node (lf 10671595675) (lf 44535523139599) (lf 3277175) (lf 10671595675)) (node (lf 127005875364007) (lf 5973286937) (lf 1982578) (lf 127005875364007)) (node (lf 97318457376912) (lf 129758144512170) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 114910844690577) (lf 1745097) (lf 3309875) (lf 114910844690577)) (node (lf 6936696433977169445004) (lf 114912791199944) (lf 128652524994576) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 120960977617098) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7852236853) (lf 134156727894194) (lf 7852236853) (lf 7852236853))) (node (node (lf 1237015) (lf 13490512009) (lf 3408207) (lf 1237015)) (node (lf 1318945) (lf 5973385299) (lf 100066161770526) (lf 1318945)) (node (lf 4094009387) (lf 121510666338460) (lf 4094009387) (lf 4094009387)) (node (lf 101717107859607) (lf 2007273) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 1400975) (lf 1414163272303001626) (lf 3244315) (lf 1400975)) (node (lf 119307817394327) (lf 7315529805) (lf 3309923) (lf 119307817394327)) (node (lf 88521156264080) (lf 119311441748119) (lf 119861129461846) (lf 88521156264080)) (node (lf 96768768688270) (lf 127558852821158) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 43433863667727) (lf 499741) (lf 3326245) (lf 43433863667727)) (node (lf 120409073885339) (lf 1504245711217672206) (lf 3391869) (lf 120409073885339)) (node (lf 126456052433063) (lf 14564384969) (lf 126456052433063) (lf 126456052433063)) (node (lf 102816619602099) (lf 7315742797) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638256168252850316) (lf 118211393167559) (lf 3522875) (lf 7674638256168252850316)) (node (lf 8117414155484147122316) (lf 1728595) (lf 100065759117336) (lf 8117414155484147122316)) (node (lf 1342104577880981547) (lf 120410617757850) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16443154611) (lf 7852679221) (lf 16443154611) (lf 16443154611))) (node (node (lf 47830836387863) (lf 15638143177) (lf 3162451) (lf 47830836387863)) (node (lf 2214846489) (lf 7852433429) (lf 128653464518686) (lf 2214846489)) (node (lf 7315234829) (lf 193520221225040) (lf 7315234829) (lf 7315234829)) (node (lf 101167352037526) (lf 1908953) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 4764917767) (lf 3825639449) (lf 208914457788476) (lf 4764917767)) (node (lf 100615985504407) (lf 120410416455883) (lf 3359067) (lf 100615985504407)) (node (lf 270365) (lf 14832836821) (lf 117659958689846) (lf 270365)) (node (lf 15906250925) (lf 194621209362531) (lf 15906250925) (lf 15906250925))) (node (node (lf 909820593553129612) (lf 846779546229620890) (lf 3522845) (lf 909820593553129612)) (node (lf 50029725442067) (lf 15906480331) (lf 3309933) (lf 50029725442067)) (node (lf 1482925) (lf 118761685827734) (lf 126458467762266) (lf 1482925)) (node (lf 3288719401) (lf 15638257833) (lf 3288719401) (lf 3288719401))) (node (node (lf 113810124972175) (lf 4094107697) (lf 3359023) (lf 113810124972175)) (node (lf 1286173) (lf 113813011087502) (lf 83572547584016) (lf 1286173)) (node (lf 12416524455) (lf 1794139) (lf 12416524455) (lf 12416524455)) (node (lf 133053122248883) (lf 1990771) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 3422773267) (lf 126457663258823) (lf 3522881) (lf 3422773267)) (node (lf 1288047087694561294) (lf 133605092925651) (lf 86871887822876) (lf 1288047087694561294)) (node (lf 15772000427) (lf 6241869853) (lf 15772000427) (lf 15772000427)) (node (lf 9002857885867424759956) (lf 942183) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 109962438246537) (lf 12416639145) (lf 3293443) (lf 109962438246537)) (node (lf 100066162573463) (lf 15772262603) (lf 3539291) (lf 100066162573463)) (node (lf 88521357631641) (lf 16443416725) (lf 1490998) (lf 88521357631641)) (node (lf 1360113478899417126) (lf 16242262243) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 102816283967642) (lf 3490079) (lf 1171471)) (node (lf 50031738707987) (lf 14832738445) (lf 3342709) (lf 50031738707987)) (node (lf 100617059377319) (lf 5973401673) (lf 1884262) (lf 100617059377319)) (node (lf 97318524493969) (lf 59930564976683) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13892968591) (lf 175925618933792) (lf 3522863) (lf 13892968591)) (node (lf 121508719763613) (lf 5436465169) (lf 113259361976336) (lf 121508719763613)) (node (lf 11879653513) (lf 1558296054712582170) (lf 11879653513) (lf 11879653513)) (node (lf 4094107701) (lf 134706483585203) (lf 4094107701) (lf 4094107701))) (node (node (lf 117108525703317) (lf 14027399367) (lf 3293509) (lf 117108525703317)) (node (lf 87971601793166) (lf 133055269994707) (lf 119857237147676) (lf 87971601793166)) (node (lf 15772115115) (lf 121510733455517) (lf 15772115115) (lf 15772115115)) (node (lf 3825655831) (lf 843831) (lf 3825655831) (lf 3825655831)))) (node (node (node (lf 1400973) (lf 833265998702641304) (lf 3514795) (lf 1400973)) (node (lf 1253401) (lf 15772377291) (lf 3490145) (lf 1253401)) (node (lf 88521290514584) (lf 5973401623) (lf 119860592590926) (lf 88521290514584)) (node (lf 97318524510375) (lf 128108608413863) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 43433863553039) (lf 4094124061) (lf 3227941) (lf 43433863553039)) (node (lf 102815008792731) (lf 1504246261309063238) (lf 3187075) (lf 102815008792731)) (node (lf 100067236446375) (lf 12691760790363645214744) (lf 100067236446375) (lf 100067236446375)) (node (lf 97318323159184) (lf 129758144315562) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 6493974569610265067656) (lf 1745101) (lf 3359035) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 114912791199888) (lf 1179664) (lf 8117288054694580748428)) (node (lf 1400875) (lf 990912328639266970) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 134156727763122) (lf 12416622771) (lf 12416622771))) (node (node (lf 17044108140563) (lf 14564335817) (lf 3457359) (lf 17044108140563)) (node (lf 2214846493) (lf 7852433491) (lf 113260301500446) (lf 2214846493)) (node (lf 3288702989) (lf 121510666272924) (lf 3288702989) (lf 3288702989)) (node (lf 100617327796375) (lf 2007257) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1663119) (lf 1414163272302936090) (lf 3293467) (lf 1663119)) (node (lf 7969822190145161560200) (lf 5436448781) (lf 3342691) (lf 7969822190145161560200)) (node (lf 434217) (lf 119311441649815) (lf 126458199326806) (lf 434217)) (node (lf 96768768655502) (lf 1044962122311188646) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10671497359) (lf 103916399665309) (lf 3162407) (lf 10671497359)) (node (lf 12550660251) (lf 114363102478534) (lf 3416479) (lf 12550660251)) (node (lf 1384489) (lf 119311441666201) (lf 1384489) (lf 1384489)) (node (lf 133602945179827) (lf 7315742765) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 3350935) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 63228026200147) (lf 117657945423896) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 1810525) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685090997) (lf 1675403390463148084) (lf 12685090997) (lf 12685090997))) (node (node (lf 47832447000599) (lf 15638012041) (lf 3277139) (lf 47832447000599)) (node (lf 2214846481) (lf 14564368595) (lf 1294366) (lf 2214846481)) (node (lf 11879686315) (lf 193520221224992) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 1908921) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96229bc2eb0645 0x9bc161453984ee 0x1314214453b858e 0x38c29fc4610a7b) (w 0x150e26284608a83 0x38a2a2c53f0499 0x741614547815a 0x152e16882c28a93)) (q (w 0x1192233c41908cd 0x10be217824f082e 0xeda2a6c3890735 0xcfc12c454f803a) (w 0x15462628446867f 0x115a2a9c53d0925 0x124421d4457898a 0x9442aac12108de))) (q (q (w 0x15660a381fa8aaf 0x7ea2adc543088d 0xa8c29c455d8402 0xb122b0c2c50abf) (w 0xb4c12c4563803e 0x14ec13442d185a2 0x106421842d3858e 0x15960ab822c8863)) (q (w 0x159e295836509e5 0x15a622584ab0859 0x3922b5c23309e5 0x15be081856d815a) (w 0x114a2b0c561058d 0x4840dd8433096e 0x15c604680f288a7 0xc9a2b9c2350491)))) (q (q (q (w 0x3922bac26f04ee 0x1ec07345778ad2 0x75c0e240fd81fa 0x15ee22b84608af3) (w 0x10b420a844b0325 0xbfc2af457d81ce 0x15fe09a839c8abf 0x1606126853f01cd)) (q (w 0x160e25e84bf0929 0x3ba2c2c08901d9 0x106c25d458780a2 0x162e24c84968b13) (w 0x9342c6c38108ca 0x11de25584768b1f 0x118420d84470325 0x11cc15d4447849a))) (q (q (w 0x11e220dc4930836 0x10a2226c44d0932 0x154c1c044298b12 0x12f425f846288f3) (w 0x105c24b83808b13 0x105c232824c8b23 0x13142434497892e 0x116a2cac4930b27)) (q (w 0x12fc22c4417882e 0x12322ccc42b0b2f 0xfc42844417882e 0x98c15f459b8a3a) (w 0xcee19d833e8b3b 0x87219fc4150895 0x131424044158372 0x13d41f884f88897))))) (q (q (q (q (w 0x113e20c844e8903 0x7fa2cfc1610339 0x12fc25e45a1826a 0x168e02880f2897b) (w 0x3ba2d2c21103f5 0x1440ce45a7809a 0x484209843c8b53 0x9440e885548827)) (q (w 0x10f600d81a083a3 0x8a22aac04b01dd 0x8ba2d5c22b0042 0x154424945ad803a) (w 0x16c602580f28b5f 0x11ca2d9c3890769 0x16d62498473898a 0xb122dbc4bf0911))) (q (q (w 0x11dc21645b984ba 0xc3406880728b77 0x7c15f41e383c6 0x4d41d045bd858a) (w 0x170609a81a08b7f 0xb0c13485c3804a 0x39a134c04f058a 0x5a40ce442f885e)) (q (w 0xfb41f385248b8b 0x6040c583b68a4b 0x172615583c48b8f 0x172e12a825705b5) (w 0x87a250c4c50941 0x3b2262c23702b6 0x92a2e6c089021e 0x77c11545cf8b12)))) (q (q (q (w 0x118412545d183ae 0x92c2bd821c8ba7 0x102625b84088bab 0x175e09080010866) (w 0x156c12645d982b2 0x12fc22445db8322 0xc041bc445988b2 0x15ee2bd821e8bbb)) (q (w 0x12ea20cc41908b9 0x8c1dc445d88ae 0xa4416345df8042 0x7400f83b88bc3) (w 0x6040c2819c8bc7 0x179e0a2819c8bcb 0x11f22f4c0210341 0x135a23ec46b096e))) (q (q (w 0x17b628085eb8352 0xca4192827104cd 0x17c6175835c8bdf 0xb1a2acc5590271) (w 0xc1c12c45f384c6 0x17de09381b68beb 0x6ca2afc55f064d 0xb1a0d9c1b50246)) (q (w 0x51c09c41b580a2 0x17ee2ac81fe8bf3 0x944000840908d5 0x11ae0e181fe8813) (w 0x9922fec1c3045d 0x125c1bf45ff84e2 0xdd412b8376892f 0xdde01182c686eb)))))) (q (q (q (q (q (w 0xf4a300c2eb0649 0xa4415f46038616 0xaa4157805a8c0b 0xd7415283588c0f) (w 0x182e0e183d88c13 0x1022306c4bf0855 0x9bc1d042838506 0x166410f440984f2)) (q (w 0xd6401183548c1f 0x184e11e824a8c23 0x4230ac0c30455 0x1834244461784ea) (w 0x2b41a785470913 0x128c255848a8c1b 0x128e14283b10692 0x12ae07285530705))) (q (q (w 0x17a30cc0a301c5 0x98c194461b8022 0x187e1b1834e8c3b 0xb0a2f3c5e70341) (w 0xdfa310c0230036 0x3c2311c34d0b2a 0x70c1ea46258226 0xfc08980e88c4f)) (q (w 0x44e0b785fc81d3 0x942314c49506fd 0x1624203447188e2 0x18b602682c68c57) (w 0x38a317c02f01cd 0xf841e945538aa6 0x18ce13383228c63 0xe7231ac13903f1)))) (q (q (q (w 0xf5231bc3a70266 0xeda31cc3e3037e 0x153c161463b8502 0xfee1fd81fa8a9f) (w 0xf5a31ec14b0755 0xd3a31fc3e3037e 0x11bc1284641815a 0xae42da838088df)) (q (w 0x404321c0350b6b 0x11f41284101859e 0x106e20d838288fb 0xd72246c4990919) (w 0x150c2434645818a 0xeca2a1c24b090f 0x2841a64647804a 0x192e13183228c93))) (q (q (w 0x191a22ec45d0809 0x42323c5b30712 0x103c000464d8292 0x10462088000881f) (w 0x2205c40b0001 0x10cc0904001881a 0x10ce21a8120881b 0x48221ac4370241)) (q (w 0x10ec09044378872 0x94623682508243 0xfca21cc4b507e5 0x12fc21143f38962) (w 0x109624c84248847 0x10fa213c469084d 0x12dc1f9443b896e 0x102e25c840a87e7))))) (q (q (q (q (w 0x942219c4b90865 0x12cc00042518972 0x10d625984348003 0x107a21bc4a9086d) (w 0x1244207441f8922 0x10fe248846e881f 0x1042222c45f0889 0x7cc2bc441188be)) (q (w 0x11a6119824a88bf 0x180a236c48901c9 0xc0c1ec446f8602 0x16ec072449187aa) (w 0x12a624483508933 0x39c04180810821 0x20e11d84128103 0x39211dc2630b79))) (q (q (w 0x16aa214c4070852 0xb741eb44b18386 0xae225ac1b90967 0xbc07244998932) (w 0x6e42ae44b78a7a 0xa0e17082828973 0xaf2170c4890699 0x14fc12544bf88ee)) (q (w 0xf0421f84a68abb 0x284071417b82f6 0xa04050835a894f 0x2941b3834c8af3) (w 0x193e08384968c07 0x92a23ec47d05c5 0xbc419146518216 0xf0625283c08ca7)))) (q (q (q (w 0xe6a252c2dd0699 0x984193465584c2 0x19661c483b28caf 0xdfa32dc0bb06b5) (w 0x17c232ec4050b06 0xa5c1ad465f8176 0x9cc1ce4661818a 0x8cc32746638746)) (q (w 0x8b40ec81c68c9f 0x11e407141c7845e 0x199605c822c88f3 0x27a333c1c303f1) (w 0xb84071407380e6 0x12be20984ae85c3 0x19a61b8836f04b1 0x8dc1c08583080d))) (q (q (w 0x75c0e4458386da 0xc9a335c1ff03fa 0x962336c261067a 0x1952337c33d0672) (w 0xd0c12c4655874a 0xaa429c4343868a 0x8d41254345860e 0x19c611a824c8a73)) (q (w 0x1642339c1e507c9 0xb7c14145918592 0xb7e11a84968507 0x10121fdc3fb07a9) (w 0x8d42a145cf8b9e 0x19d615482588a87 0xf5a33bc1c30455 0xf4a33cc3e30382))))))) (q (q (q (q (q (q (w 0x70c31a467b85da 0x19f623d82ba8c6b 0x19fe023811101dd 0x3ba340c2630735) (w 0x10cc2284683808e 0x10c16341ab8356 0x114614a82c68867 0x158c2ce46858086)) (q (w 0x1a1e10084008ac7 0xd6a0f2c1e50455 0x97432946898cd2 0x214073468b84aa) (w 0x72e0e584528d1b 0x3ca229c2810585 0x12b41ef468f809a 0xa942fa44ad887e))) (q (q (w 0xf7e25783de8d23 0x7560ea82f90959 0x10c257c2950585 0x18c617386308d27) (w 0x75620381d50805 0x152a2acc55908d5 0x9742de42898512 0x1a560ec81c48a97)) (q (w 0x18be16384310c5d 0xb1a34bc2ff05e1 0x105c10f46998036 0x1a6e04380f0882f) (w 0x3ba34ec0a90699 0x1a8601f869f816a 0x8b216fc36305bd 0xbec0e846a382d2)))) (q (q (q (w 0x3240a18177053e 0xc541c141778196 0x11ec24d81d18576 0x8f41b68496853f) (w 0xc561f3850a85f7 0xca4195825b0835 0x5ac117441b864a 0xd8c2c686708d4b)) (q (w 0x1aa61c483b88d4f 0x8ba315c62b0ce1 0x5e420346ab82de 0x1abe14e84068d5b) (w 0x1ac6120823f0251 0x1012359c2390495 0x1ad611c824b03a6 0x1ade0d281a70819))) (q (q (w 0x1ae611a857b0ce1 0xd2a055c0ab081d 0x193a1a5c3810b2a 0x69c090464f86ca) (w 0x76411746bb834a 0xd9431146bd845a 0xc2417f83d28d7f 0x1b060b5822c8613)) (q (w 0xb1a184c3890611 0xbfc17646c3809e 0xdfc2ca83488d8b 0x1740a786168b2b) (w 0xf8c1ea461780b2 0x4c40cd46c78382 0x1b2e12f82588d93 0x912366c2310499))))) (q (q (q (q (w 0x1b460c286cf83b2 0xd741ad83010ce9 0xf4c0ee81c48ceb 0x157c16246d387b2) (w 0x1b5617583d88abf 0xbac1e981dd07b1 0x175e0ba85d68daf 0xbac36b81c507b1)) (q (w 0x71e0b481c68daf 0x6d236cc13503f9 0x51c012813b04c6 0x4ee028819f033a) (w 0xe6c1d1814b026d 0xe6e15683c4836b 0xe8a22cc4590435 0x9bc33a46db84c6))) (q (q (w 0x96236ec2c70586 0x98c0da46df84c2 0x51c0e481fa8dc3 0x1b8e3358139024a) (w 0x1872372c2a905b5 0x157e13185f30abe 0xf122adc55b031d 0x8c42ed46e78316)) (q (w 0x152e2ba854a8dd3 0x1914177830106b5 0x114e164845285df 0x1ae053806b0191) (w 0x29e1da82a70771 0xa9e29183ed0a5d 0x15d601b803d0995 0x15d427b8033099d)))) (q (q (q (w 0x15d61f7852e899f 0xfbc28346458a1e 0xfc428546eb87da 0x13ca285c6eb0a3e) (w 0x1bae28a84ff0146 0x13ea376c36d06fd 0x8b2377c4f507de 0x1b9e05383b50dce)) (q (w 0x1bc613b82790801 0x672379c0c3045d 0x1bde11686f58036 0xe72331c66304c9) (w 0x77c11446f98712 0x5340a3819a8df7 0x1bfe18082ec8dfb 0x1c060af85e50459))) (q (q (w 0x146a37dc1d70df5 0x17a40794703859e 0x1c1e23982b88e0b 0xae215bc285056d) (w 0x12fc2454709850a 0x8b225fc34904b6 0x74116470b8186 0x17c2386c0bf01de)) (q (w 0xf6c259470f803e 0x1c4604783248967 0xb6232dc2970cb5 0x67a16bc2d704a6) (w 0x5340a386fd003a 0x1c4e142834e85b3 0x1154096811f0375 0xc033840f0886)))))) (q (q (q (q (q (w 0x63c0c8821b043e 0x924230855108ae 0x9c42a6400382b6 0xe9c1ce411f84fa) (w 0x7741e781c88377 0xeae13c83aa8887 0x115619182730c65 0x66a2a6c04b0ae1)) (q (w 0x7240fc4715803a 0x1c5638a819e8393 0x52e0a8814b033d 0x171238bc0bf0ae1) (w 0x9d400747198096 0x40c08684ca801f 0x1c760ab83b68e37 0x1b1238fc03d0a09))) (q (q (w 0xc2c3394721863a 0xbee08382fa8ce7 0xc9a345c33d0d15 0x94169472384ce) (w 0x1c9e01086f48e4b 0xf12394c08701d9 0xe8a395c3b5014e 0xa5416946638cc6)) (q (w 0xe3c1e8835c8e5b 0x1cc614283b08e5f 0x7ea13fc27f0021 0x51433347338116) (w 0x6f409447358c6a 0x1ce618183e48e6f 0x1cda39dc0790821 0x1cf6117822d0482)))) (q (q (q (w 0x1cfe11f81bd044d 0x17d23a0c1c30451 0x9c6192832904e2 0xf960e181bd07c9) (w 0x17d6117801b0bc9 0x8a239fc0b90e7d 0x61c1da45f58bea 0x4d40fc47438e56)) (q (w 0xd3425984048e8b 0x82c10781288967 0x7960f286268e8f 0x1d2601080250be1) (w 0x15b43a5c0a309dd 0x2b43a5474d81ca 0x1d3e142860c8e97 0x216042807b09bd))) (q (q (w 0x137e05480ad09cd 0x141a3a8c0a509d1 0x1f604284dd00fa 0x21628687090a09) (w 0x11360c8844d0571 0xbac304827106b1 0x9cc13e85368a0f 0xe4c149845484fb)) (q (w 0x964348846f0a6e 0xd6430485f104fa 0xf415e427d85d6 0x1a461fc862688ab) (w 0x1c2610280fb0495 0x10ba3a9c03d0af9 0x6c23aac1a90066 0x53e02e8059029e))))) (q (q (q (q (w 0xd3a3abc1c307ad 0xd7c06d4759882e 0x1d7601f80f08eb7 0x20a3afc369087d) (w 0x62c37b40838472 0x5ac1da872b0e86 0xdac1b4847082d7 0x1bde1b5875e86d3)) (q (w 0x72222cc459031d 0x4d438a41c9878e 0x17d60b485f48ebf 0x3ba3b0c0230dcd) (w 0x5b40ce4763808a 0x17123b3c5e30ecb 0x1042cf47698082 0x1dae027819c8b3f))) (q (q (w 0x128410f85790761 0xa4c161457988ae 0x6ee09881ba8edb 0xbb21e0c4350781) (w 0x12ca1ecc3d90922 0x11e221ac4bd0b6e 0x392248c0ad06c6 0x12dc23044b38a7a)) (q (w 0xd9434e44b78bca 0x1dc6051821c8edf 0x1dce12581eb0439 0x1b9629d86e50585) (w 0x115c0c781f10435 0x7b422c41f18aa2 0x7c4230857303d6 0x1f427c41f1846a)))) (q (q (q (w 0x13e62b4819088b3 0x1dd61b180ad0869 0x1b723bbc3890cc5 0x1de61dc85e30042) (w 0x105605684150ee9 0xcda320c2850c81 0xeda128c251090a 0x72a19bc17f030e)) (q (w 0x19e10f821b00ce 0x72e0ec81df03f1 0x7660d480370321 0x10fa242c1690cc9) (w 0x80e10186bb0d5e 0x652253c075094d 0x15f22b4c0e70ad2 0x1dd60d486af8066))) (q (q (w 0x154a3bdc19f0a01 0x154e311837f0632 0x154c189831705c1 0x154e02785e685c3) (w 0x1602311c3630809 0x8f4275477d8066 0x1c06380850089d7 0x135a3bec1a90ef9)) (q (w 0xe9c1d047038e06 0xe601c80aa8eff 0x143a3c0c30b07c9 0x6b40ce478387e2) (w 0x13d23c3c15f0f0b 0x1fc26d471f8e3e 0x39a03fc31100fa 0x4bc0cf4789807a)))))))) (q (q (q (q (q (q (q (w 0xdc2ed478b835e 0xa5c1db478d8352 0x1e461f485348f1f 0x14aa3c9c23d09e5) (w 0x163a3cac4f3014a 0xd7c1c04797847a 0x118405084b28f33 0xb8605682e08967)) (q (w 0x7f23cdc3ed0a4d 0x64c127812b0402 0x1e7e11a84148f3b 0x5ea3d0c3ef0a25) (w 0x5ee2018405053a 0xb823d1c7930495 0x11843b942e186c6 0x1dce215853d0b2e))) (q (q (w 0xe723d2c02900b1 0x107405847a7828e 0x1322000c0690002 0xd32034c107021a) (w 0x14c2058c34f0506 0xa0e292851f07d2 0x4e220ec00b0f49 0x62406b41398292)) (q (w 0x5fc094451f8486 0xc561f583148a4b 0x14c628a815b0a65 0x1862296c3e70a59) (w 0x4ac0aa40f981f2 0x1ea608584e482ab 0x1eae081810b09b5 0x138e26e83ef09c5)))) (q (q (q (w 0x1eb635481830cb1 0x14723d7c36d09e5 0xdc268451d8f36 0x1b1431f479b8a2e) (w 0x36c18680708f63 0x2b426640db81aa 0x39c071803309a2 0x1ece05d8356861b)) (q (w 0x14ba3dac0550561 0x1ee629a87b787ce 0x1c1a3ddc5c9076d 0xc9a383c493059e) (w 0x5bc1dc47bd84c6 0x158613185608f7f 0x13ba3e0c31f0bfd 0x6423e1c6190a8e))) (q (q (w 0xcc429145778aee 0x2d42d347c589ca 0x13c41f684ec8b4f 0xfc04680f089db) (w 0x1f1e060850689e3 0x15c02e827b0021 0x3b400d80f084f7 0x54c13f47c9811a)) (q (w 0x167e0d6859e84ff 0x1a8203fc1e900fd 0x6f40f246a18222 0x1df607f877c83cb) (w 0x4a23aac0ff0ea9 0x2a435f41838306 0x1cae0c5872a8d7f 0x1a723e5c04f0e59))))) (q (q (q (q (w 0x115c2c9821d096a 0x1a761758354896b 0x3b23b8c2370ee1 0x12bc38147cd816a) (w 0x1eec25747cf8592 0x4bc38a44af852a 0x67437a870e8f77 0x1043b2470f8e92)) (q (w 0x15660e185588ecb 0xedc16181870b91 0x5b414a804f033a 0x89e1188226830f) (w 0x1cb23e8c0450c49 0x2ec34447d38086 0x8ac0ab86e88fab 0x156c12646e9845e))) (q (q (w 0x41c08184e68ab7 0x1f5e08184f689cf 0x1623ecc10309f5 0x76c06e400b8016) (w 0x95417f872280b3 0x15220edc5ef05e2 0x1d0c3b342ff804a 0x6c169454982da)) (q (w 0x42c26347438046 0x11c0784767821a 0x1f7623783728fb7 0x8723cfc5970f3d) (w 0x119422d824b0972 0x12e6060868e88b7 0x372347c169045d 0x31417747df80e2)))) (q (q (q (w 0x70c05f85ac85df 0xa4c17745ad8e2e 0x1fe03f84588e2f 0x184222cc0890fa1) (w 0x1b7c29b47d185d2 0x1f862e085008dbf 0x140a14cc2a50531 0x56c22647a18f42)) (q (w 0xd34295444d850a 0x50c21b47e38b6e 0x19c435a817308fe 0x92c20282f705c6) (w 0xb8e056834c82e7 0x1c8a23fc5470912 0xfbc2934489811a 0x56c0f847238a12))) (q (q (w 0x1f9607a838083e3 0x1d43f3c48d08b5 0x2a411b87588fd3 0x1f323f5c285046f) (w 0x42c27147cd8112 0xbdc1df83de8217 0x14e431184070286 0xd2416f82350d6a)) (q (w 0x164c24d8467050a 0xdfc24a84bd0926 0x87c032817285ef 0x2b42a382e3046a) (w 0x164c25e82f709fa 0x125423384310832 0x1961bf849b0926 0x1940b9c10309fd)))))) (q (q (q (q (q (w 0x190427f40658a56 0x1ec2a044e38a56 0x9541b946418e12 0x1c1c1c0470984a6) (w 0x1d9a383c2cf006e 0x1f3635080f50f9a 0x43e08780b50e51 0x191c1c482ad0fb9)) (q (w 0x1f7601e85008c8f 0x105e056841705c5 0xd2c17c82cd0959 0x1a7a1a5c28505ee) (w 0xb741a580f50096 0x7341de83db07ae 0x87420384050372 0x56c20c84bb0a02))) (q (q (w 0x1c4c3ac848f0b26 0x73629983c7050a 0xe041a5c2cd08f9 0x11942c9858b0692) (w 0x50c1ef44ad88c2 0x12b429c86710d6a 0xefc14282f705f2 0xef62038405077a)) (q (w 0xe0417a82cb0695 0x13042c9858b0692 0xa1417b83bd0976 0x3d42c287a88697) (w 0x14cc1e383110696 0x146c0e680a1015e 0x18c10e40af846a 0x10ac2a3834b0832)))) (q (q (q (w 0x2b43cf8103091e 0xc441e384ff09c6 0x2bc28d80638a66 0xd7c1ba8647046a) (w 0x7362f68670815f 0x2bc38484890c89 0xef610887328697 0xedc0ab841709fd)) (q (w 0xc041b982ad054a 0xd7c031863305ba 0xd2c28d8709015e 0x165c20a4063846a) (w 0x14aa1a5c42b015f 0x1ea417b406380c6 0xd0428d852b0a66 0xcac1e3835f0c8e))) (q (q (w 0x1e7c314441580c6 0x42a256c4f70fae 0x42e07a876709e2 0xd7c08582f70a65) (w 0x146c1a0832b078e 0xbde2958063082a 0xbdc03284ad0a2d 0xcac1e3835f0622)) (q (w 0x7ac033406580c6 0x50c0bc871d0436 0x106425e8539080e 0x125c24d849508ce) (w 0x42c10dc23506fe 0xf1c1a0832b06be 0xab4152841500ca 0x42e031830706e6))))) (q (q (q (q (w 0xcac15282ad0435 0x19408587ab06be 0xc1c1b983c70682 0x138c299406380c6) (w 0x42e05484b480cb 0x86e27282050a1d 0x190a17bc04b004d 0xc40004415859e)) (q (w 0x164c15c83490e26 0xb3c1c0849308e6 0x2dc2aa4001850a 0x13f400084ca8063) (w 0xc9c16e84be8003 0x2341fd42cf864a 0xfea244c4890386 0x2dc2e643fb8e42))) (q (q (w 0xc40678484895b 0x135c0d787688063 0x14ca20ac4ff082a 0x105620a84b5850a) (w 0x12fe10a8009013d 0x4a420a871b0f56 0x12140688241019e 0xc6018835f0cf2)) (q (w 0x121420ac0cd0d1d 0xc428d44c187a2 0xbda018c5150982 0x1c0c20d42f7816e) (w 0x1eac01381af005e 0x33409486c9011e 0x1214120822105ee 0xfdc15783d70a36)))) (q (q (q (w 0x19e401883410cde 0x199a018c5150982 0xc43ab813507f2 0x1dfa018c5150982) (w 0x6ec09441318262 0xc436384850482 0xdd414c80630a2a 0xbde01b84d68063)) (q (w 0x93c23085510322 0x36c35080f50bd6 0x100410082150e22 0x2e42d58017079a) (w 0x55c28086790252 0x146c258866502ca 0xc428a83230726 0x14ca20dc06306ea))) (q (q (w 0xdfc24984a10e62 0x8b406d815701ea 0x130619583850172 0x146a271c4b50579) (w 0xd0433c835f0982 0x145420d866f055e 0x8aa20dc06306ea 0x145420d83d10172)) (q (w 0x92220dc06306ea 0x804271847b08ce 0xf34191840104b6 0x1a8411785eb07a2) (w 0x1404077802f003a 0x17ac26785da8983 0xaa40ab801d029e 0xc041e88373045e))))))) (q (q (q (q (q (q (w 0x140403185150e22 0x133c37444fd8f56 0xf3400485eb0e36 0x13f410a8401013e) (w 0x146c1d385010982 0x7e2004c0630a2a 0x13060e187470266 0x2603185150012)) (q (w 0x64c04281ed0491 0x124c233844f08e6 0x17ac381837d0936 0x216077802f0d42) (w 0x9261eb83db0cb9 0xca4017825b09c5 0x924110808f004e 0xdfc24984730462))) (q (q (w 0xb7425a85948443 0x8c404287ab0442 0x2419583410a36 0x34c06682310532) (w 0x130428080cf01a2 0x106c120823f0252 0xd7c03183750a2a 0x8040aa40098062)) (q (w 0x119c227824f031e 0xe9c38187e50936 0x340ab81650252 0x8b407a81b30bd6) (w 0x2dc256870d0222 0x1e9c200400d8a02 0x2161d38711079e 0x17ac38d87530001)))) (q (q (q (w 0x524192860700ea 0xe741e7812b028a 0xe9c04282150802 0x8b400e81650252) (w 0x31c1af80b90456 0x146c363800d0d8e 0x12c4280835f0a2a 0x1d9c2c740018a2a)) (q (w 0x12b435085eb0e06 0x53c26b40c78a02 0x34e0ab801d0f1a 0x9c04284bf00a5) (w 0x1c6c0694085845e 0x21400e814f01a7 0x31c28086c70252 0x4a2042c2410462))) (q (q (w 0x90436380850c6e 0x406680d1019e 0x145415782a90a36 0x1ec3c4400186be) (w 0x10c428784ff09ca 0x3d403dc37f0936 0x146c36380b901b6 0xd04258832b0a02)) (q (w 0xabc1af86c7001a 0x21625e8404801b 0xe7c09581930892 0xf4c2f583a707b6) (w 0xc7c39086a10252 0x1b1c07780ed005e 0x1eac03d40c78a02 0xd041958501018e))))) (q (q (q (q (w 0xfec305407b8a36 0x904067807b0386 0x40068231019a 0x2423783730a2a) (w 0x18c1af87090062 0x6295829906ea 0x105425840098c8a 0x34c28d400d8386)) (q (w 0x8c4067805f045e 0x12c409c81230172 0x1a4433387350c6a 0xe2c00685010386) (w 0xdd428a80090912 0xabc154870900c6 0x41c5846f06e6 0xc0418386328003))) (q (q (w 0x5bc03185148013 0xdcc15682a5076e 0x432387090012 0x3604486248003) (w 0x1602018c10709e5 0x2417840638462 0x1752004c0010c66 0x1b640ff82010372)) (q (w 0x1fc27a407b826a 0x151c3a8407d80fa 0xa1c2ce407f81c6 0x33611e8404818f) (w 0x4a2068c02901ad 0x11c2069c1ad035e 0xb1206dc333066a 0x1c5428040ed8086)))) (q (q (q (w 0x53e01e82ba8273 0x55616583610701 0x7ec19281dd0e71 0xa8c16a418f8802) (w 0x77605180e48367 0x39a10ac0770821 0x926019822189f2 0x18400281410bad)) (q (w 0x39c07281930322 0x6460e78431089e 0x64c03080050821 0x14f42a8878901ca) (w 0x6441264005807a 0x1e720c8c467049e 0x1aaa0e7c467089e 0xaac1db4299817e))) (q (q (w 0xabe02187a4854b 0xd6a15dc2050495 0x16dc1a4431f8186 0xdf609a83a286c3) (w 0x6721cfc05505b5 0x62402f43cf8da2 0x13c39243fb830a 0x13c013441182e2)) (q (w 0x1056149862105fe 0x144a20dc04d0ed9 0x1fc288444987ce 0x42c2e9407f8f86) (w 0x12d607d86408913 0x38a0b1c1630f09 0xd8c1bf43198632 0x13061428100897f)))))) (q (q (q (q (q (w 0x13d629083f10a19 0x6c609281270361 0xb0c16282870d95 0xd941a744f985a2) (w 0x11e02382c4869f 0x102227ec3e90a45 0x126c22781930256 0x14c40ca41938702)) (q (w 0x145e1f885228a1b 0xcbe196832f08e1 0xe0a290c025058d 0x2a41a743318662) (w 0x161607b8468869f 0x7ea2c7c7410f71 0x4bc39b812903be 0x80425b86128b9b))) (q (q (w 0x2fc27f80f703f6 0x90427980a10446 0x17f43dc44b78b9a 0x17340c084b70ba7) (w 0x19dc3dc44b7826a 0x163a2e6c4b7026a 0x173425b81350042 0x4a22e6c1fd096f)) (q (w 0x77c0cd86fd030a 0x17340b484b70bab 0x68400d86a28b9b 0x12de25b81690b9a) (w 0x15722e6c14d0e29 0x7d42e6455d8462 0x6da2e6c129096e 0x5a438a81a10082)))) (q (q (q (w 0x12dc0fa85cd024a 0x57c2ea82288b9b 0x12dc0fa81f30b9a 0x10f60fb843c82bf) (w 0x2fc29185fd0f21 0x17360b484b7011a 0x68c351810300c5 0x6840cd843d005e)) (q (w 0x57c25b807503f2 0x18e2e684ff02d2 0x4d40b4801b0ba5 0x15020afc5c500c6) (w 0x3dc117824d0142 0x614094873f09e6 0x1d4118815f0346 0x12dc0fb84ff02d2))) (q (q (w 0x163c2e68063025e 0x18e031813502d2 0x3de29580ad0a29 0xb6a0afc5990ee1) (w 0xf9c29a427784ee 0x10f6148877885b7 0x12de1ad85dd06b9 0x188a2c7c6330505)) (q (w 0x148a2c4c24d0b12 0xa8c15245c58f22 0x19bc1a18090854b 0x173605c873c8687) (w 0x174e04681c30b89 0xbc22eac1a10a01 0x13ac2c042f18606 0x1e4c12644eb89ee))))) (q (q (q (q (w 0xaf4042847489ef 0xfec2f584cf09d6 0x171c00881170502 0x96c132838f0116) (w 0x48c2c783a1073a 0x1d40e185670d9e 0x932042c23103ee 0x16ec22a42bd88ce)) (q (w 0xe3c31d83fb8f12 0x18cc191863704b6 0x13fc28d87910a46 0x214120873d078a) (w 0xf6c2e980750446 0x95416a83f507ee 0x1ce41f282570c22 0x2160e18781037a))) (q (q (w 0x185c1c787cf029d 0xc8c08b839d04b6 0x11dc291808b0c66 0x1d4071842d0f22) (w 0x5405c84ff0a36 0x8b20a7c0a10036 0x95c16a814f010a 0x6f439c83e504aa)) (q (w 0x7dc2e983f707ea 0x18dc2c740858386 0x5bc0b2838f0252 0xf9412a83f7010a) (w 0x2160e181bd0e72 0x139c38d80b901a1 0xe9c3dc414f81ea 0x1ee41d3873c8447)))) (q (q (q (w 0x1f041d087b8878b 0x6c1e283f58802 0x22c08b861a88ab 0x12dc17782530552) (w 0x138c29542ef86ea 0x96c23b851b06eb 0x1ee407383a3085a 0xbbc1ad838f09fe)) (q (w 0x1b4436781230b8e 0x1d40e1808508aa 0xbc28081f703e6 0x18c0298013003e) (w 0xbbe00d822d0ba6 0x1bc04c83e50801 0xce4200406f83e6 0x1bc0488071061e))) (q (q (w 0x1be2e981f3037a 0xb5412b86530505 0x544133805f05ab 0x1cf41d483a702a6) (w 0xd6c0a7806f07fa 0x4c00d801f0386 0x139c07a806300a6 0x242029c5d305de)) (q (w 0x54c344809f0012 0xff439e83a9074e 0x1eaa004c22d03c6 0x1f041d082830116) (w 0x14c33980090802 0x8b417780f509ce 0x7cc0e1801f0036 0x53a004c5d303ee))))))))) (q (q (q (q (q (q (q (q (w 0x1e041f28085061e 0x14e2e980630a02 0xa40a9815100ad 0x139c38d80b90e7a) (w 0x1c0c15c405f81ea 0x133c27582bd08f6 0x9e40d9406f8bd6 0x16c04d8116810b)) (q (w 0xa04037808500ba 0x1b443678189004e 0x70c1168231078a 0x17c031850100ea) (w 0x13da02ec5d30012 0x13da037c0570346 0x45c03780858bd6 0x1184291808b04fe))) (q (q (w 0x13fc071853d0f22 0x17405080150172 0x140403a81c300be 0xfd400485d300c6) (w 0x14c0fb81f30386 0xe3c1ce87b88013 0x3d402b871a80a7 0x16c33a82d480af)) (q (w 0x99c0128017003a 0x133c11084fe80bb 0x54402b805d0bd6 0x4a41d483a702a6) (w 0x5bc00b805307fa 0x55c00e822502ca 0x70c03185010012 0x174c0fb8075037a)))) (q (q (q (w 0x59411181288013 0x148a029c1bd0386 0xe3c3c887b90db6 0x31405c856680bb) (w 0x6c0c5822c80bf 0xe4c1d382c70252 0xa541db87bf071a 0x6f40e1805300ba)) (q (w 0x1712029c00903ee 0x1efc1c683a104c6 0x240fb81c3052a 0x174004405380a6) (w 0x260fb81c300a6 0x14e20283630a55 0x1b6c2f98295071d 0x1be2ef86e680bb))) (q (q (w 0x1302015c02b04f5 0xc64301409b86c6 0x27e2c9853d014a 0xf7a0a7c46109fe) (w 0x1ad4203817d05fa 0x12ec06580c9019a 0x13fc052809f0842 0x9340a1836707d2)) (q (w 0x27e0a78613047a 0x13cc3c882410961 0x6b428040c9813e 0xfc4064850e829f) (w 0x54611884848193 0x44a0a9c1c307b1 0xc441c484ed0172 0x8fc279417d8f22))))) (q (q (q (q (w 0x4a20c4c1330252 0x11ac0e58091041a 0x16ac18881890cce 0x5f41c587910386) (w 0x5f6188879102a6 0x6260a385d10251 0xd1c064817d0f05 0x1ec4200409f813e)) (q (w 0x4cc1ca812907c6 0x27c28a40c98e8e 0x5f609a8662813f 0x6ce1f682e109f5) (w 0x1f2c0dec16d0b81 0x1d0a0f1c051011a 0x1882106c0210b82 0x4a2111c72700aa))) (q (q (w 0x6cc28e42258f76 0xb1c15182c48367 0x9fe0af861884f7 0x87417183c90c45) (w 0x10ac2cb85b7097a 0xa8e1b1856d015a 0x7f215cc3970c79 0x188411742bd8012)) (q (w 0x6043a342d585fe 0x13fa171c4b10cce 0x2fc273824b0a82 0xb8c11780a10172) (w 0x12c411886670402 0xe02171c0750386 0xbbe24982c90ace 0x13fa17ec7270a01)))) (q (q (q (w 0x139c177853d01c6 0x31405f80b90142 0xb5603a81c305aa 0xb4c1c583210c15) (w 0x79409442ef858e 0xb1c17781330732 0x44c0c0801d004a 0x12c417182d50bfa)) (q (w 0x17f40c0818883cb 0x4a42fa85f88313 0x6c16386910732 0x51c0ef81890046) (w 0x12c40f281ff03f6 0x19da0f2c51b0386 0x70c0fd81ff0312 0x7e615e81f88313))) (q (q (w 0x1faa074c08901d1 0x48c01541ff86ce 0x83600d820c8057 0x392101c2470405) (w 0x91e01981a90a8a 0x1d6a124c1a90491 0xaf61a883490142 0xaa139c2730571)) (q (w 0x7c33a402b8036 0x117c1eb42b98036 0xb8e236834c85ab 0xbbe11a834b0add) (w 0x140206cc51f01b1 0x183c3a6430f8f0e 0x46c06f43198e96 0x17ac2bb40df80e2)))))) (q (q (q (q (q (w 0x8d425a434b899e 0x13fc01e851a86cf 0xe8e01780fc873b 0x8f611a823d09d1) (w 0x18aa1d4c04f0341 0x5b41d443c5846a 0x60c1dc43c9826a 0xa4c3ea41838766)) (q (w 0xf7e3d4837e8773 0x1c6a1f2c2970cbd 0xb341b443f5835a 0x10321fec37f0706) (w 0x50c20386b502f2 0x5da206c24d0496 0xb6c293417784da 0x29426f84e88843))) (q (q (w 0x1402052c74b0a22 0x81427044558f16 0xe040bb837e88bf 0x124c126824b08d7) (w 0x10ac29e842308c2 0x17c4000446d8466 0x8cc2bd858488eb 0x133e08384d8896f)) (q (w 0x1b0a10fc45d043d 0x137e131845d852a 0x47e184811f04b1 0x13fa184c3ff03f1) (w 0x7e2019c4d70066 0x14fc2a344e18402 0xa542a744e38a72 0x13ae025850089d3)))) (q (q (q (w 0x3d4273868300d1 0x13ee09285f689db 0x3aa1dac72b0769 0x1b4a075c0b5007e) (w 0x3ca28ec1b50642 0x8d43b9451f8bbe 0x150613d82588a7f 0x95419c82e70c65)) (q (w 0xaee11a82ba8a8b 0x12222a7c2a90c41 0x1cc428d4107820e 0xdc26a448982b6) (w 0xde3cd84890a32 0x81410e80a909b1 0x106412581eb08be 0xdfc11a849b08ce))) (q (q (w 0xd04195845f8ace 0x1582244c3f10a46 0x30430444d5809a 0x1a5402c44d985d6) (w 0xfdc1eb4059838a 0xb405a8059063a 0x19bc26c84890002 0x14d42ba833909aa)) (q (w 0x8641f8852307d6 0x7b42b9402d83d2 0x113c25080370a1a 0xe0c24d849308ce) (w 0xde10c87030bd6 0x140401b811101d5 0xe1419580b50b62 0x19bc26c84890712))))) (q (q (q (q (w 0x148c2ba833909aa 0xb41f5853507e2 0x14e410284e4805b 0x1c0c1c1849b08ce) (w 0x3ae0288560806f 0x3ac22f86a1006d 0x8641f585350dae 0xce41a0832b0aea)) (q (w 0xb40f483f10a46 0xcac350845e81d7 0x1b5c1f885230682 0xfac29a8219005a) (w 0xdc0f483f10a46 0x15d401680eb0dc2 0xfc429183410656 0xe242a4402d83d2))) (q (q (w 0x3ae1318540806f 0xe0427284590e05 0x164c23384930576 0xd8c1428349091e) (w 0xfc4291852b0a36 0x12c07586d305ba 0x15d436b86550c62 0x7a41f885230432)) (q (w 0xdc29983eb0a6a 0x7161f585350aea 0x7b632582e701d5 0xb5a15dc2d50801) (w 0x96409482b1035e 0xf0c15d83e107c6 0x58401280170002 0xe4c38a81a10e92)))) (q (q (q (w 0xc8c32582610732 0xc8438241af864a 0x14aa16ac04b0732 0x8cc23484610216) (w 0x11d406e856709e6 0x8401280170276 0xe8410082eb032e 0x22410b81e103be)) (q (w 0x100416c82d5064e 0xdc02581af0796 0x148c2ba81c50432 0xfac29a81e907e2) (w 0x41c295410b805a 0xbac2b38201046a 0x6740db86a109e6 0x22410b81270216))) (q (q (w 0x100416c82d5064e 0x86402581af0796 0x15d401681c5006e 0xfc429183eb0a6a) (w 0x1ed4077410b83d2 0x9400b83c3036e 0x68400081610042 0xe540f682590e2a)) (q (w 0xb540858131074a 0x12c0d782eb05ce 0x15d410c8037038a 0x148c1f58535005a) (w 0x6fc1ec400187e2 0xa041af85b4806f 0xd52085c35d06b2 0x14f414084930f32))))))) (q (q (q (q (q (q (w 0x42c05080e50932 0x1b410981e68217 0x4ee0eb85a0824f 0x36a0cbc0870db1) (w 0x121c30f419d842a 0x6e43a241af8ce2 0x96412e8046838b 0x19bc36f404785a2)) (q (w 0x14d20ebc37106de 0x2bc29a41df8daa 0x7860f282da815f 0x131a0f3c0410a01) (w 0x136a109c4cb01f6 0x3fe109810901fe 0x42605682350439 0x84e14986690f65))) (q (q (w 0x14d210ac2f70a35 0xbac29a42338b66 0x6fe0df853485ab 0x14d20e0c1c10a69) (w 0xf5429a42d987c6 0xbae1e9853485b7 0x14d217bc3d70a69 0xf1c1c7436f8712)) (q (w 0xe0e1e6853486e3 0x14d21c4c3d10a69 0xb9c29a438f8796 0xba6174853485cf) (w 0x14d2179c3c705e5 0xf8429a41c38386 0xf362f885348797 0x14d21c6c3c70719)))) (q (q (q (w 0x44c29a43d18c16 0xf4e31f85348227 0x14d21eac3c70ca5 0x18c429a43d788de) (w 0xf8e32c853487c3 0x14d2227c5370a69 0x18d429a44598cf6 0x11a61e3868a88bf)) (q (w 0x1b8a237c6d70a69 0xf1c3354487878e 0x126636385348913 0x14d20e3c3c7038d) (w 0x1d0429a44c78c4e 0x136e33385348997 0x14d2286c6790a69 0x1d2429a45198da6))) (q (q (w 0x150630085348a6f 0x14d213ec27d0a69 0x18e429a45078a0e 0xf661ec85348adb) (w 0x14d221ac4350a69 0xf1c14145738d52 0x15de3d685348507 0x14d22bdc7c70a69)) (q (w 0xf1c0ed45598ab2 0x1616387853483b7 0x1c5a2c7c5ad0a69 0x1f4429a45ad878e) (w 0x16d634e85348b67 0x14d2258c4b10a69 0x17f429a45bb8dbe 0x63e1e3818e8b8b))))) (q (q (q (q (w 0x14d22e3c6f90a69 0x79429a45d18cee 0x326064853483cb 0x1a5a0c4c1890a69) (w 0xf1c02e45d3878e 0xbc61e382f080bb 0x108223ac4750a69 0xf9429a43c7878e)) (q (w 0xbbe177853487cb 0x14d2083c1070a69 0x47c29a4037806e 0x108628e8534823f) (w 0x14d215dc2bb0a69 0x151429a41ed83da 0x136626c85348a3b 0x14d20a9c1530a69))) (q (q (w 0x75c29a45458eee 0x14d61f5850e83af 0x1a8438c85e7036d 0x12c05f822d0482) (w 0x8bc02583cf02d2 0x12e05f8169045a 0x13ca0dbc0b50b61 0x16a2082c4cf020a)) (q (w 0xf3e02885f3004a 0x10ba0c2c1850485 0xdbc0b542438402 0x133e0b0876a82d7) (w 0xe041bf833302f5 0xc520bdc4930976 0x52c09445d78dc2 0x145435f84f28297)))) (q (q (q (w 0x8441a0818e8bbb 0x10c38d418f8116 0x7942d682f28be3 0xb4407645f58566) (w 0x10c16882c081db 0x145411a85808583 0xbc04580750ece 0xacc0f285010bd6)) (q (w 0x17de27f8433009e 0x17e611d84090ce9 0x144c21e815b0a59 0x13840adc38d07ce) (w 0x88409585f9085e 0x6c1ea871b0afa 0x13c28085eb0bee 0x13fc219831d00ea))) (q (q (w 0xafc21985cb005e 0x2b425444e1858e 0x1344266830d0953 0x134c14981e109a3) (w 0x14c20f0c2810566 0x1abc09581f9052a 0x6a43aa82010492 0x7b20d4c2dd03c2)) (q (w 0x134202ec05d0812 0x4ac0fb8775045e 0xa4c012802300ba 0x3fc14082dd0352) (w 0xc7404584e1058a 0x151a0d4c07509fe 0xdcc06f41e18952 0x1fc1f382e70ada)))))) (q (q (q (q (q (w 0x37e07f848f0862 0xd44052811b0579 0x37c289411b85ba 0x3fc16e81e10236) (w 0x46e2b6812881bf 0x37c28983e70bca 0x37e16e80ff03c2 0x37c0f282f10801)) (q (w 0xeac00c827b0a56 0x7d41c582c50aa6 0xa5401285c10342 0x6a4280831d0526) (w 0x13fc27082810116 0x138400f82b300ea 0x11240f083c681bf 0x1eac0f98075045e))) (q (q (w 0xb14168805d05ce 0x22c18e84ff05ba 0x37c02181f50502 0x9427080230526) (w 0x78428940ff89c2 0x1741f381f90a4e 0xb9c18e82dd00ea 0x14ac0f085148353)) (q (w 0x1d40d481f7045e 0xb1416887ab05ba 0x3fc140808b09fe 0x9414980df0086) (w 0xb1a06fc4e10046 0x35a07fc2930be2 0x17c438d802906ee 0x35a0d4c4e701ea)))) (q (q (q (w 0x6a206bc0190046 0x3fc37f82ed060a 0x6a60fb83d881ff 0x154c1d581f50801) (w 0x1b1413485c10342 0x37c176830304aa 0x13ba0f9c01f004a 0xd442948511098a)) (q (w 0x29421585970b6e 0x1df4268407f80fe 0x35c06e81150462 0x8c0f9850100fe) (w 0x1d414082950032 0x13fc04880ff05ba 0x17d417683050dfe 0x172c2de407f81be))) (q (q (w 0x1fc21980df05da 0x16f4164838080ff 0x35c317849a81af 0xa4c34c835b06be) (w 0x37c27f80ff00ea 0x19a427b407f80fe 0x144a06bc25f0bd6 0xfb423080d7039a)) (q (w 0x13c07385010a7a 0x1b74291802f0086 0x1c6a06bc3530526 0xee41378275055e) (w 0x35e06b80f509ce 0xfb429784f90109 0x139c071853d08c2 0x83400d80bb0a02))))) (q (q (q (q (w 0xba406b835b0142 0x148c1f485230526 0xc8427f80750bea 0x454068408580fe) (w 0x35e15981e481a3 0x35c29582e10a29 0x35e17985230206 0x35a06fc5ed0499)) (q (w 0x1fc19084ff010a 0x3b2042c09500ff 0x25604282e70642 0x35e26f836f0369) (w 0x1c6c2f5842f0ddd 0xaac12c86f10402 0xa542f183b7071e 0xb9c28085bd003a))) (q (q (w 0x1d4027802f01ae 0x21404a832100fe 0x256042832108a2 0xf542e5823b0629) (w 0xc74190809500fe 0x2141908685010a 0x4dc09185c8812b 0xae41c683b70812)) (q (w 0xa4421e845d003a 0x25416a86050bc2 0x256042832100fe 0x175a06bc6db0629) (w 0xdc4190807f0d86 0xa4c04a808505aa 0x14240f0850281ff 0x1b8409e411587d6)))) (q (q (q (w 0x139c08a413d838e 0xa0401180d1027a 0x16f42e58043058e 0x1fc16e8075011e) (w 0xc1404a837109fe 0xc7419083d50602 0xdc406b80ff010a 0x25604a808500fe)) (q (w 0x9e43408389045d 0x158c16381ed004a 0x16041c4822681a3 0x13c00e86e10bda) (w 0xdda068c0d1005e 0x3b432280d10036 0xb9c27f831d00ea 0x1fc0428321012a))) (q (q (w 0x1e8423f872281a3 0x140414086c281af 0x10c42c9830d0692 0x14ac1c0849b0926) (w 0x35c2b182c905a2 0x14aa06bc2e705ba 0x34406b836301fe 0xc8407f84ff012a)) (q (w 0x34603a807f010a 0xa2c00c800b04b1 0x1c6c16880430582 0x1fc04780d101ea) (w 0x21404a82e70642 0x2c04685228017 0x133c09a841080ff 0x21602885a9033e)))))))) (q (q (q (q (q (q (q (w 0xbb404ac2930db9 0x95c1cf826881a3 0x3bc04280d104aa 0x1440f185f5041a) (w 0x14aa042c00b011a 0xb7408287c50bba 0xba4043808d0bea 0xfa400586a105a2)) (q (w 0x30406840d780fe 0x23406b85cb05da 0x346005804d0016 0x19fc06e85eb0d99) (w 0x119c249837f0ace 0x1f1418d84830896 0x3bc00c830501ea 0xb0c12d82ed0dfe))) (q (q (w 0x1d4162841b0c42 0x140403f808705ba 0x2c068808d009a 0xe7c2aa407f810a) (w 0x1a043708279079e 0x4dc0a386f0810b 0x13ec10b86f081a3 0x11c06883cf0bce)) (q (w 0xdc41c782e703da 0x13411d805d010a 0x8c14580250c8a 0x1fc005831d052a) (w 0x148a023c07f0126 0x22403f805d8f06 0x172023c00b008e 0x11c316807f0642)))) (q (q (q (w 0x1b406a400b8016 0x1b6041824a808f 0x12ec230820308e2 0x2c3de407f834e) (w 0x24e33780858c96 0x18dc2b682970305 0x2342bd40d186de 0x8c405085d081ab)) (q (w 0x18dc14a818281af 0x1702076c36f0ada 0xd142ce40ff8a42 0x174c30e4115810a) (w 0x1dc39d4137810a 0x51e1728258827b 0x38a088c11109e1 0xe9c2e341838c1e))) (q (q (w 0x96408f8656836b 0x7361738324838f 0xd2a08fc11f038e 0x18dc08d41c781ee) (w 0x71c27f411b86de 0x524079805b00ae 0x177c09481b5028a 0x144202bc36f0bc6)) (q (w 0x2941ce831905c6 0x13fc2b384e7047a 0xb6416d80f300b2 0x46c28c82dd00ae) (w 0x11d41d985010556 0x5b40b3816f0abe 0x177c2f18017051e 0xdbc08f80a702ae))))) (q (q (q (q (w 0xdbc08f80a70a6e 0x1e4c05b809e80af 0xfa41f8850f0ba2 0x16628a82310a46) (w 0xe6073803901c5 0x1a4a053c47b03a1 0x10c13b40e385a2 0x46e16382bf0646)) (q (w 0x3f429e8493097d 0x135401787ab09fe 0x19bc195826304f6 0x143c1a084e50672) (w 0x47e35084f281fb 0x1d820a2c3410109 0x5260b7857306de 0x10a2037c16f00dd))) (q (q (w 0x59e27f84e70f26 0x32c35a82a10781 0x12f4211879302ce 0x13cc30981430856) (w 0x39429e846109ee 0x13dc0b3817909fe 0x13fc072853d08c2 0x59e0c685fa8197)) (q (w 0x934125814300cd 0x9fa0bcc4670832 0xf7a0dac4f309ce 0x6d427f41c78f8a) (w 0x74637580ca836b 0x14e207cc15f01f1 0xd9a0afc3630b1a 0x14020f0c51501ee)))) (q (q (q (w 0x40c17041e38e8a 0x7ce0f2864483db 0x322101c2b3010a 0x8ac11781f90302) (w 0x10d412580a10402 0x143c0e1815300b2 0x86429182a707e2 0x126c2338363068e)) (q (w 0x3a202cc4bf092a 0x81427f84e5017e 0x1aec1f981ef0072 0x103435a80df0496) (w 0xe61888501049a 0x1cc2064c3910462 0x21206fc4a10aca 0x2e406f851b01fa))) (q (q (w 0x32401c87930962 0xd8c1c8836f0a66 0x129c27f4039870a 0xe2c2c785590226) (w 0x188a01cc0390c8a 0xb741ed834d01ae 0x3261b183d1098e 0xa0414283e30a65)) (q (w 0x4fc041849e81af 0x5941d88129070e 0x1284299822d02ae 0x37c0b7823281bf) (w 0x14ca06fc3bb01ae 0x3a614082850f7e 0x8c430f80a101bd 0xbac1ed84030c46)))))) (q (q (q (q (q (w 0x146c074859505ba 0x143c32283ef0dc2 0xd8c01c84990192 0x164c24d843108ce) (w 0x12fc24a84bd0926 0xe8c272403980b2 0x13fc19c83410ac2 0xfc4291804b010a)) (q (w 0x143c25f849b0862 0x18c322803900c6 0x50c0d540598072 0x101c126824b077e) (w 0x1a8c26086b50462 0x1c4c050804b09fe 0x146c322816b0a66 0xe40c6806300b2))) (q (q (w 0x12542338593097a 0xd8c25f849b0926 0x135c05b87628073 0x40c086803109fe) (w 0x10aa02cc03901ea 0x14cc3c4828506c2 0x1d4046816f09fe 0x62205bc0630a02)) (q (w 0x79416e80b70042 0xe042138176816f 0x12542478613049a 0x10d41a684f308c6) (w 0x171411880a10172 0x70c1b180b70996 0x2de16e87c50f52 0x572064c0850c89)))) (q (q (q (w 0x93c15b817500fe 0x119c23b84a30ca2 0x123c2458593070e 0x10fc1a48445093a) (w 0x14cc14d828501b6 0x96c130805704b2 0xcd4199832b064e 0x1fe1c88363040a)) (q (w 0x135c23386a10f45 0xa141a48707091e 0x12c0a485010a66 0xb9c16e807f011e) (w 0x19141b1850f040a 0x1ea427287c5016e 0x32428d407f8432 0x1f1419580b700fe))) (q (q (w 0x2de05c85c480ff 0x12c42b4824502ae 0x4ac092812300ea 0x80426d845f0ab2) (w 0x32607d80630a02 0x1d4258855d0f11 0xe7406485fb01bf 0x18c0e1850101f6)) (q (w 0x3a627f851b0c8a 0x37c12584b30311 0x436062850681bf 0xc2c09182170801) (w 0x191433785bb0d9e 0x1bcc38586bd019e 0x9f4304808901de 0xd641ae801f021a))))) (q (q (q (q (w 0x31429b85c505aa 0x1af406985848227 0xc8c12d83fb0a02 0x23c080833b09ae) (w 0x146c08984ff02e6 0xa04149835f0b8a 0xd6430480750a6e 0xb54062810d06ba)) (q (w 0x19142c780e88203 0x43615981f281d3 0x1ea408184ad09fd 0x54427940318062) (w 0xbe428080cd080a 0xb340068251073a 0x11dc25d82b70e06 0xb3c2458593005e))) (q (q (w 0x1fc04b83630692 0x96c01883110072 0x14cc14282590536 0x80c28d826700ae) (w 0xc9c19282dd05ce 0xef2006c1010a56 0x3a427286450386 0xc9c101800d04c2)) (q (w 0x341958038801b 0x36080852b0062 0x79408080fd0a55 0x1fe08680850566) (w 0x1bec16c83950801 0x1da40d080d30932 0x26c26b81690082 0x14ac322816b0a66)))) (q (q (q (w 0x12c27f81010a36 0xcac02c409b80fe 0x166080852b0136 0xbd41dd80d70691) (w 0xe04166825103aa 0x16dc25e849302aa 0x13fc3c4842b0a7a 0x1d418880970112)) (q (w 0x146c047809786c6 0x140432280310072 0x14ac006807f00b2 0x55423e409b8202) (w 0x108c2c5834900d6 0x118423184650b26 0x1a8427987a30f26 0x14cc142870709ae))) (q (q (w 0xccc19a809b0292 0xe404b84e5040a 0x1404322803106c6 0x14ac188850f00b2) (w 0x40403f851b001a 0x10dc1c884388063 0x50c0d282070192 0x8c407d858101be)) (q (w 0x140427284ff073a 0x18c045808d0962 0x1fc28d803103d2 0x36188800d00ea) (w 0x148a018c0e10149 0x2c1ae40398366 0x16614980c10972 0xc1c25b83930d0d))))))) (q (q (q (q (q (q (w 0xb1c298830b07ae 0xa9c26b857309f2 0x139c279823d048e 0x28401080bb0036) (w 0x1454149835506ba 0x16427f82b303ca 0x135c168862080d7 0x28427f823d048e)) (q (w 0x2ec273820d0a02 0xacc0f2805905d2 0xb4420e407f85aa 0xee438d87ab0be2) (w 0x5c204bc0f509ce 0x9c20a805b02fe 0x38c160802904ea 0x9e149804305a2))) (q (q (w 0x97c15f82c90325 0x13c2f68501054e 0x7940138095005e 0x25c1af83cd0566) (w 0xa4c1ad835d05d2 0xba4129837900b2 0x9e149835b06ba 0x10c2f685310bb5)) (q (w 0x13a436e8501005e 0x964134823d055a 0x79401386750772 0xba404b83cd0566) (w 0x164149835b06ba 0x6c149853a804f 0x153c3084097804e 0xaa04dc02700fe)))) (q (q (q (w 0x45c25786e5066e 0xe2c39682710116 0x8404d825907ae 0x184404b82930036) (w 0x164013807f0176 0x14042f9806a8057 0x6c01580210b82 0x9e013807f0526)) (q (w 0xae26685830991 0xfa429185f30f6d 0x166013801b0526 0x148c035c11506b5) (w 0xa4c2ed83e902b6 0x13c28085eb004e 0x164276802f0086 0x16602c8095047a))) (q (q (w 0x2ec149804f0db9 0x97408d407f80b2 0x256149821304a6 0x9c04a800b090d) (w 0x9a04ac0270506 0x1fc04a806b09fa 0x16614980590176 0x9c2d681150f6d)) (q (w 0x164062829306b6 0xd6c08a8314804f 0x1660138293079a 0x16602c802700b9) (w 0x172035c0270c89 0xa4c013801b0be6 0x8f2013c06b00b2 0x1e3a02cc0bf016a))))) (q (q (q (q (w 0x4ec36c406b82da 0x484356858080ff 0x14f423086b50106 0x256073842b097a) (w 0x1a2204bc077081d 0x174c194409b851a 0x53429240a5864e 0x1a2064c19f0342)) (q (w 0x3d408280890eba 0xb9c19140898f9a 0x2260448172819b 0x16ea06bc0490a01) (w 0x37e1f5802d09b2 0x1402071c1310a01 0x32436c40e982fa 0x3f6108819681f7))) (q (q (w 0x5e2080c3ed0fb1 0x1fc07d4103834a 0x1d403d407f826a 0x42410081c481f7) (w 0x151c215859709c6 0x3ee056823501f6 0xa5401b85770251 0x13c07f403786de)) (q (w 0x1040de40ff84c6 0x42601784aa8083 0x11a086c07f0a01 0x8401480910396) (w 0x67c2e0807f01a6 0x1222010c049026a 0xdac1c04029826a 0x36c1fe40478596)))) (q (q (q (w 0x11c10384130093 0x4b435d844680ff 0xff2089c209040e 0x11942c58047033a) (w 0x103c22081130a72 0x8d403c813d0816 0x42616481088227 0x2ec1ac809b028d)) (q (w 0x45e1908488822b 0x1184249807f0a71 0x11b403a86188237 0x8d4051836d00f6) (w 0xcbc21f809480f7 0x25618b832d06f6 0x18440ee835f08d9 0x38401e84f30dd6))) (q (q (w 0x8da090c51b0147 0x1e404b413186ca 0xb442dc8258812f 0x4fe23680e48277) (w 0xd8c24884530c19 0x51e11a84468287 0x13ec01782430391 0x1d438a81bd0346)) (q (w 0x15fa014c1350052 0xa8a014c02906e2 0x145411a80fb0fba 0x52629a852b0a36) (w 0x3ec280839d05dd 0x524295851501c2 0x7bc2a1861e81f7 0x14fc2b78547056a)))))) (q (q (q (q (q (w 0x14ac28a851b015a 0x7bc24841498a1e 0x52428a850f02be 0x3ee07d81498a56) (w 0x2be1c080af0929 0xc605080d90061 0x1d9206cc0fb0f6d 0xbbc15a81af0346)) (q (w 0x2ba07dc0ad0e06 0x146c07d823506c6 0x146c01e82ee815f 0x36428a80af0a02) (w 0x34c2cf8224815f 0x1943f4874e81b3 0xd8c05680e10a66 0x2bc28d8515046a))) (q (q (w 0x58c3c5812880cb 0x524032852a815b 0x2be0de850080cb 0x1bac07dc13f09e5) (w 0xd7c33481d0827f 0x1bac3d780ca8293 0x3840a48115029b 0x2ba0a4c3a5075a)) (q (w 0x2be0a4802f007a 0x100429e83db02f5 0xe8403a81f50f12 0x19a419e82610cda) (w 0xa20a4c3ad06be 0x9ac0a440298082 0x13940a6865b0faa 0xa4280818f007a)))) (q (q (q (w 0xa61d680e1052e 0xa2020c02f0215 0x170a014c065015e 0x19a42c08357005e) (w 0x1d427981a30176 0x122411a807b0e2a 0xdf408b8135074a 0x4fa057c371026a)) (q (w 0x45e070835f0cd2 0x38437587af01f5 0x1de03b811281f7 0xe9408b811501f5) (w 0xa40578501007a 0x46a057c0650a2a 0x69c0d287890a7a 0x139411a85db00ee))) (q (q (w 0xf41c881e90a62 0xdc42bf8501031e 0x13f428a8029015e 0x1ec28040298a36) (w 0xb540eb84f30242 0x10203bc2d50c22 0x6b42e083890e06 0x6fc094852502fa)) (q (w 0xe9c1ff875f0e8a 0x10413285be8083 0x3ec05d809a8083 0x16cc12c8501007a) (w 0x104280803d022e 0x19428a802900ee 0x125c18b85808083 0x1ee11a87150346))))) (q (q (q (w 0x2ec3a3872f0e89 0x170c2e0819f02fe 0xd7c1bc807b005e 0x24203dc1350a46) (w 0xe243a285a10422 0x3842bf807b0c22 0x1ee1d2825504a6 0x29c023809506fd)) (q (w 0x69c0d281790936 0xf429882350bb6 0x2042cc8066812b 0xe1c2bc84610496) (w 0x176c24e81a7034a 0x14c41b482350dee 0x2541af803d0a66 0x104135807b0a02))) (q (q (w 0x148c1c881e901a2 0x19428a802900ee 0x1063db80298a36 0x1c0c16a83d301b1) (w 0x10403282d50216 0x14dc0fb81a080cf 0xde41f2838b03be 0x14741ac85070c12)) (w 0x3bc02f05aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,788217349924118560),(1,2312459644814519774913872125100079),(2,124836680667673518697349151),(4,102816619585687),(5,14161666199),(6,14429937778),(7,109412682432649),(16,4685766519349013472295415683719313),(19,1794255),(20,8523323605843913736223),(21,56220806644808979342163984),(22,977368534273679392),(24,544759510605735849569378623515),(25,86871082655759),(27,581901641973955774306785230962),(28,8486484176283508367392),(32,7600896328512057901087),(35,193519348719648),(36,15054128474651638366233),(37,12550791327),(41,208921839960124),(43,1058472920454709362),(44,10671579197),(46,1753270),(47,12550627421),(49,12550856879),(50,981897980946939935),(51,4361228152303097626406519432273934),(52,10470162465),(53,129758144454831),(54,1842148173213401120),(55,15772434619),(57,534854176828936409132123234440),(59,4665496491564454881167909499846671),(62,963870386419859479),(63,106388386968380384183844889),(65,27448025128),(66,127008090284239),(68,1761313),(73,127008023109836),(75,222653185204247),(79,711618774742548512),(81,4442367694237022034607968977420319),(82,981902929555538035),(85,1824007878944710662),(86,8670793972343089799310),(88,856689267197407851383156326406),(91,842273747042017394),(99,8523382168583667310797),(100,833264898855452814),(101,47758325736360989964845070),(102,972895731307823218),(104,1058472920723415154),(105,98967926202513),(106,986406528176349298),(107,113809185431598),(109,224306345377817),(111,571994494771524390181954576416),(113,127006881947694),(116,8523413693231168675886),(117,8523364152535823220878),(118,1058472919918108786),(123,119859249930267),(124,265739867886166038),(126,1040432130981879961),(127,1040449725315604655),(128,126454441107489),(129,8782565626846194613513293222199328),(130,10470228001),(131,604149196951735361200208674845),(132,7711383085937965916186),(134,1040432129304018990),(135,100615985537177),(136,968374535870193809),(138,990912328974794909),(143,10671497244),(147,9002857884217955819673),(152,409868251980709917),(155,8523377664983972364403),(156,11812519982),(157,7933054828629254611086),(158,224852208459799),(161,62567150450233997135175702),(162,127008023109785),(163,2176931999320914526222),(165,1049437680969285774),(167,97318390079534),(169,8338910223695779127410),(179,1035928531555762223),(185,1294369),(188,1072090530620873365907048841248),(193,18136064199188913963876374),(194,103916332548273),(195,15772278959),(196,842273745968218226),(199,1044953323332116595),(200,15975096566455256473614),(212,68312352552513622515048562),(215,3357640720226378317850),(216,12148154542),(218,711654506991337494),(219,96217939026070),(221,127008761045161),(223,100617462112370),(224,102816485367922),(225,102816619585650),(227,193528409030748),(230,972895731307430002),(231,130872972157180921396854798),(235,8523391177982414659698),(236,1360130521329647633),(237,8486484176836486152307),(239,1017933926738837618),(240,981886977039392793),(241,1040432681274720302),(242,102816619053134),(243,9731956782),(246,50033618018335),(248,481917599413043247),(252,102816686727334),(255,3948013102774603825181),(262,963884131993116827),(266,113259361722383),(269,12215058489),(271,4280058989255642660890),(272,14508844018487257410486286),(273,932341340938920081),(274,824257699667894444),(286,12483526717),(313,15637995687),(317,113813212414094),(324,1058459725644046478),(332,129205167079583),(335,15938378736838400802830),(337,34759974891590419294183438),(338,129206643695786),(339,1884374),(349,73753035258635561605455986),(361,1035945575932575886),(362,120410953375858),(363,14027440272),(364,16443154546),(367,409875948562153504),(372,120410819158130),(373,134155586912370),(375,513460389258977294),(379,134154512908402),(381,5905973277),(382,11812429870),(383,13960339627),(388,128105655492774),(391,842268247806033966),(399,990912328102273183),(408,1585314902959194137),(415,3481903),(417,119310703116439),(423,1558295503815794717),(439,129208120270962),(440,15705333875),(442,12323479003402854776846),(449,134705409581170),(452,124808731189362),(454,15436898419),(455,134705409843314),(461,15906611372),(462,113260301246479),(468,113811198918822),(474,129207784415402),(478,118209782366361),(482,486439341250707488),(484,1058472919918108847),(485,16443416690),(489,115461003321458),(496,124259244089458),(498,1058466323385000050),(506,797233352923136033),(509,23879015370789649801011222),(510,1837662167919878176),(521,224853617901608),(523,27808651527886044909617183),(527,3318043),(528,571996610391591634844800704626),(530,3514653),(535,2066251526631850164238),(536,3547423),(541,3186983),(545,134704335896755),(547,2213825487468333629454),(550,264946674421302480245042307086),(551,986407080079966322),(554,824251650273296430),(555,3383611),(556,9003029041347177382002),(557,129361814882669232803545114),(559,69520134538887693346340978),(563,3547457),(564,981902930159935603),(565,7140111358235209802383010262392858),(567,8338914727845095194738),(569,3383631),(570,8154429267762761384050),(572,3394561215127013769238),(576,117659959279646),(578,103366643802269),(580,837770147146154099),(582,3514715),(594,1558361475721682970),(600,103366643867762),(602,270246216292581401),(607,193520154116128),(615,113811266068653),(618,8523373161384681005215),(621,842274297670320242),(627,10604478497),(629,10671480878),(634,128657223237738),(637,12148154512),(638,1753203),(643,986406526230118514),(645,15436791990),(646,115461271756914),(651,1753143),(655,1058470167917543566),(664,128655343083563),(666,1491059),(670,3383583),(672,986407080079573106),(674,8671010163818981802098),(676,15772434607),(677,118211393167510),(678,968374536943952026),(680,3383599),(682,96218006151322),(683,3099395317540793450536),(685,2213825487468602114080),(691,14631010397),(692,14206428078128464511811598),(693,10469482555),(694,124257096343666),(696,968374535870169230),(698,1884215),(701,986406526565662834),(702,14508844000472858901004302),(703,1044962122311065775),(704,2213825479221526577166),(707,932341340871843994),(708,522467588580966432),(709,3514721),(712,235859270664224),(713,3383643),(717,119861130215514),(721,932341340804694166),(722,100617260572822),(723,113810192195741),(725,12617998514),(727,2892079),(728,96217939001494),(730,990912328974811250),(734,13960339654),(737,1040443126635159694),(738,842273747041992818),(741,14295900304),(742,842273747042107549),(743,522468138336845856),(746,93469629595694),(748,32340684347767820887670790),(755,96218677321870),(756,96218408771726),(757,9664077871),(759,1035946125889749142),(767,119311374598343),(772,120410617782426),(776,14765744338),(777,175925618802717),(778,986391685037965471),(784,13960339611),(795,127008761110697),(798,128108541313191),(802,1884342),(804,1558330689396105298),(806,109962371203209),(807,409875948562153501),(810,127008761372873),(816,129207382007995),(817,1040455773099507878),(822,127008023060630),(823,14564384972),(830,1945599024791339022),(838,10551929453568162258958),(845,824246703410585742),(848,10671595665),(850,1058448728716075162),(851,409871550515642400),(856,103916399558813),(857,175925618974752),(859,213308745850927),(860,265738769112760346),(861,222104838873135),(862,102816485294234),(864,1058449279075868826),(865,113813011087535),(866,119861331804371),(872,103915862761628),(877,1040455773166624934),(882,995409330659524750),(886,193519952330781),(889,986391134678106271),(890,96768768688283),(894,101716571013289),(896,842268248410013742),(897,13825605713),(909,10604380193),(911,7600878300365559554063),(916,824246703410593945),(919,8634098664021563957402),(926,6899906535768945041562),(929,126458200187035),(931,12416639148),(947,10201727009),(951,1558295504352665629),(957,96768164479022),(961,1491031),(964,10551893420373096783894),(970,119857236664347),(971,414375149404684317),(977,175932329885728),(981,10604445729),(983,1278045),(987,1884275),(994,14362542169),(996,118209782218911),(997,1058472370632253615),(1001,1058472370632253585),(1005,932333094467453073),(1007,544757697290793402271590973580),(1008,1040432130646196270),(1009,1878120897555611674),(1011,104881067035472992015745050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1c0c03583bb0055 0xae01780ad07ca 0x1d405d80f909e5 0x77c0dc82d50bde) (w 0xd403b802b0716 0x145416a83d300ce 0xa9c03280290082 0x96c227402b8052)) (q (w 0xa0403a834307f6 0x3841ae85070c12 0x2ec051403585aa 0xa9c28a82d5006a) (w 0x104014802b0a02 0x143c014c51b00ca 0x7ac0da402b87d6 0xd7c0eb83db0b9e))) (q (q (w 0x1d41c986110576 0x8d416a8541089e 0x182405084b4806b 0xd41a0866f09ca) (w 0x145407082d5046a 0xa4032850f08de 0xae014805d0056 0x3aa01ac4bf0a55)) (q (w 0x16d2020c0850672 0x19606382870552 0x1402020c4690081 0x66c2804067825e) (w 0x1de0b4850080d7 0x140203dc1350a01 0x6642804045808a 0x13e02785008103)))) (q (q (q (w 0x1402028c0510a01 0x179c280409582c2 0x28e0c6845e8137 0x1402053c6f50a01) (w 0x168c28040ad8dfa 0x2ee2bf8500815f 0x1402063c6c30a01 0x155428040d9830e)) (q (w 0x3ae2a6850081c3 0x140207cc7cb0a01 0x121428040fb8a92 0x44e0dd85008217) (w 0x140208bc6c10a01 0x161c280411b8d4a 0x18e03185008243 0x1402097c18d0361))) (q (q (w 0x83428041358446 0x5261128500827f 0x14020a6c3c90a01 0x63421041518752) (w 0x6000850082ab 0x1402025c04b0a01 0x52c280415b8b62 0x34e06985008297)) (q (w 0x14020aec4cf0a01 0x17a4280415f836e 0x3f607e850082c3 0x1402064c0c90a01) (w 0x170c280416387ea 0x3fe07f850082cb 0x148a010c0210a01 0x5ae1f881698112))))) (q (q (q (q (w 0x50e177802f0285 0x5561b7815500ad 0x145a020c02f0081 0xdbc07d415582aa) (w 0x5542ba83eb02db 0x5560f4857507d6 0x5c6131827b0125 0x24c042825709a9)) (q (w 0x7820bbc51702eb 0x24c272806580ca 0x148c27f802b028a 0xfac2ba800107e2) (w 0x19427f40018a2a 0x5140ba809309ca 0xf2c15d406587d6 0x15ec22780df0726))) (q (q (w 0x7fc295846f05aa 0x13fc01686a109e6 0x148c032851b0056 0x14c40f885eb07e2) (w 0xfac0f485750a66 0x5ac0aa80010a2a 0x522015c50f0003 0x110c200402d82ba)) (q (w 0xd040fe83250c7a 0x1961de82110116 0x6bc35c83af0789 0x14cc29580f706c6) (w 0xb40d1851509fe 0x3641c580270ada 0x47206fc02b0f6e 0x57c2a5813500ca)))) (q (q (q (w 0x144046857101e2 0xf2c1b987de80cb 0x21c0fb82f7023a 0x61406985d50016) (w 0x9400c828b015e 0xb4c3a180e1005a 0x3641c5856d00ca 0x37c028802b004e)) (q (w 0x1b6c27e40198f6e 0x534015402d86e2 0xac03d802d0032 0x27c288402d8032) (w 0x37411e818280cb 0xaec04c809d0062 0x44c27f86e50706 0x4a406981850296))) (q (q (w 0x24410881e3037e 0x55c04a813f002e 0x1dec0b280750016 0x148c032810d0fc2) (w 0xac03d802701fe 0x2e027802d0032 0x474038818501b9 0x1542e584fb0dca)) (q (w 0x59409082ff002e 0x3f40b085d50ef6 0xac03d800b00a2 0x22407c400b8032) (w 0x1d0c07040198016 0xc61f48168805b 0xb604480f50059 0x15b4094816302b9)))))) (q (q (q (q (q (w 0x1c6c06b84550062 0x143c00c802d0716 0x139a00cc0010016 0x22407a871b0042) (w 0x482010c0010a1e 0x1ec01084eb02c2 0x2c07a850f0032 0x9c09b400b8002)) (q (w 0x40c24d4019811a 0x41404387da8043 0x3d42d380f500d2 0x19bc0e6813a805b) (w 0xbbc03a802f0066 0x2c01c852b0286 0x13fc28a87b7004e 0xbc14480328073))) (q (q (w 0xe427f852b05de 0x2c3db8515004e 0xa8c02085228067 0xcc295823503da) (w 0x3b427f8515004e 0x1f4a019c02b0066 0xca01cc71b0112 0x18dc01b40418062)) (q (w 0xe4013804106de 0xce01980890056 0x105c1ed82dd05d5 0x3dc11a8363043e) (w 0x9c28a85310a56 0x1edc019838b0016 0xcac084403389fe 0x98c04281710b7a)))) (q (q (q (w 0xdc0f68522806f 0x145401380f70a56 0x5a2019c4ff0066 0x5cc01940378202) (w 0x93423584f28067 0x162c22b84610f46 0x116c2b3821d084a 0x28405a80590372)) (q (w 0x134046857102ce 0xac28a80270066 0x148a01cc2a70016 0xcc01c83e90032) (w 0xe401580ed0056 0x1dbc18986ec8033 0x5e4279848f0936 0xfa42f581a50d42))) (q (q (w 0xefc2ab4041846a 0xcb40a081d3053a 0xc1e2858904da 0x10435382df0ab6) (w 0x14c42998363046a 0x2c00085150a56 0x148c1f480270066 0xe44019804d02e2)) (q (w 0x143a001c0190072 0xcc0018001005a 0xc01484fe8007 0x3040ad400b8056) (w 0x122403d81db011a 0xac27e8003011a 0x73c33e40198016 0xfc2f581468053))))) (q (q (q (q (w 0x14540608571005e 0x116c2c8805a805b 0x15ac2b380a1002a 0x17ac01f81110ae2) (w 0xa200ac08d0346 0xa628d8703042a 0xec24683350161 0x284223845b0c9e)) (q (w 0x15c42b584f30ace 0x54014803f0222 0x9cc0c784e50c9a 0xb429580a504b6) (w 0x122409587b70cda 0x2c28a8019011a 0x13f401580030a36 0x66275810c802b))) (q (q (w 0x3aa014c2d50bdd 0x2342f782dd0c92 0x3a2015c4930b26 0x3ca016c00306de) (w 0x8040834033807e 0xe3c1b184f303f6 0x14ac07d815f0712 0x8d404680290bde)) (q (w 0x23400c4039854e 0x540018039005a 0x2c000850f0a2a 0xd8c0158380805b) (w 0x2843f3834e8057 0x114088857109e6 0xa1411a802b0e06 0x146c04680290a56)))) (q (q (q (w 0x143c0058515054e 0x14cc00180150002 0x1cbc0f1402b805a 0x25416f87470a56) (w 0x1f840b281610346 0x1f1433184eb0272 0x1ec00c80fd011a 0x1454001802d0056)) (q (w 0x66000850f0016 0x1c0c2f582150899 0xa1409884f30222 0x15c29585330a62) (w 0x4287808d01aa 0xae001851b0a2a 0xc38185eb0d4d 0x1292016c0190a2a))) (q (q (w 0x2a422d85ef091a 0xd8c016811109e6 0x2c11a808d0a56 0x145400180010a1e) (w 0x54001808d0052 0xa600580010a1e 0xa9a016c0c10065 0x73c14f40298052)) (q (w 0x146c38185eb042a 0x148c00180010a1e 0x5400c80290056 0xb400540338016) (w 0xfc28f402d8066 0x4c408f403986de 0xe42998531050a 0x54019802d0a56))))))) (q (q (q (q (q (q (w 0x2c001851b0a2a 0x1512016c0290032 0xce1b780d10352 0x13cc17d80210dd9) (w 0x21c3e285150ad6 0xac01680330a62 0x4287800b0052 0x8600c8003002a)) (q (w 0x135c19885af03b1 0x8201cc51b0e06 0xcc29880390d42 0x148c016808709ca) (w 0x143c00c80290056 0x5400580030002 0x1ca400d869a8007 0x2e07a86a1020a))) (q (q (w 0x1d9a00ac1730005 0x143c0058069021e 0x600180150002 0x2001c0470091) (w 0x704000400b8432 0x6611f8000802b 0x2010c16f0001 0x2f40004029818a)) (q (w 0xb606180008057 0x2019c0bf0001 0x8a400040398172 0x10611680008077) (w 0x2ca022c22f0001 0x70c00040498016 0x14603b8000809b 0x202ac2410001)))) (q (q (q (w 0x198400040598b56 0x1a6051800080cb 0x2038c7010001 0x136c00040778e7a) (w 0x2262868000810b 0x2046c30f0001 0x12c400040918216 0x2762e280008133)) (q (w 0x2051c1170001 0x46c00040a58532 0x2be18f80008153 0x2058c6b10001) (w 0x2c04f406380c6 0x27e2e680008017 0x2059c1e50001 0x2400040b583f2))) (q (q (w 0x2e60c480008013 0x202fc05f0001 0x12c00040bd8c2a 0x2fe18480008097) (w 0x2060c1530001 0x1bcc00040c38d7a 0x2de05b8000818b 0x2037c06f0001)) (q (w 0x26c0944001801a 0x2d2038c071001b 0x232033c20f00ce 0x82c05a408d81ae) (w 0x19c04a80810252 0x18e03186448103 0x32038c0c300e1 0x166a046c08d01ae))))) (q (q (q (q (w 0x11d415840958016 0xe0c20085ff0cde 0x44c07183a7015a 0x10402a80b10786) (w 0x79c16b8013003e 0x18c0388045009e 0x9641c486548137 0x19bc03180cd0646)) (q (w 0x9841f08258815b 0x11d415880ad0732 0x62c035805d00c6 0xb5c04d82450da2) (w 0x13c0f3801f0026 0x1c4020804502da 0x4e29a806300a2 0x242006c01b0019))) (q (q (w 0x6c0b8401f80aa 0x1cc03e8478809f 0x3c22c83f707f2 0x31c16485cb0732) (w 0x8c310805f09fe 0x46402781510052 0x2340068123003e 0x4c05080630a6a)) (q (w 0x17c3cb400f80a2 0x29c0d1814f0e06 0x4c01c84f3001a 0x5a2006c00f00a2) (w 0x36006800f8f06 0x30a009c0950a45 0x93200fc00d00a2 0x68c11887e308c6)))) (q (q (q (w 0xa417e805900be 0x22405082dd002a 0x7e29a800d003e 0x139c3d58019024d) (w 0x3400a82d9003e 0x1dc368400d8a6a 0x2ea00ac0a90146 0x1ac00a8371017e)) (q (w 0x324040809d00ce 0x18c03d80b50416 0x82c064801b001a 0x18c006807b016a) (w 0x841db400d8096 0x17640ca4015852e 0x1040c5839a8033 0x1940148021002a))) (q (q (w 0x83c09980b4802b 0xe743ca80ca8037 0x34010809f0ace 0x14d400d8015075a) (w 0xe34037401589fe 0x2d200ac015003f 0xc9c108818f072e 0xff406d832b09ca)) (q (w 0xd7c08a87ae8047 0x8c20983dd080a 0x14f407380750cda 0x69c0d2824b08c2) (w 0x126c02384c3001a 0x8c04584e48073 0x8e02383fd01b6 0x104c01c83dd00a5)))))) (q (q (q (q (q (w 0x126c26180230106 0xe600681a7034a 0x2aa020c3470091 0x1042958375000e) (w 0x8c20f849308e6 0x8e404180610d76 0x184c12580e701ca 0x146c01c84670862)) (q (w 0xc9a003c00d034e 0xd040c7808b072e 0x10c404b80e68073 0x81c03f86bb0936) (w 0x80405a803909ca 0x340d281a7000e 0xe427240078a36 0x20c1008209016a))) (q (q (w 0x14230824d049e 0x1c0c8849b0046 0x13f43db851b001a 0x540068535073a) (w 0x55c01d400589fe 0x242c082210462 0x1fc036400780ea 0x124c00181a5034e)) (q (w 0x4b400c400988c2 0x560d386b70876 0x119c00a82070d65 0x1e409e80030936) (w 0x14f4072878900c2 0x242a8803d0012 0xd7401280448007 0x16f400e82a4802b)))) (q (q (q (w 0x1413181710126 0x661f48523003e 0x4ac09b80750af9 0x7e00680270db6) (w 0x5c400f80430bd5 0xdc41f4800d0a46 0xbc0b88522803f 0x1400c83e9003e)) (q (w 0x2d2002c4ff0f6e 0xc400240198422 0x7e01c8018800b 0x7400f80770239) (w 0x6c2b887c9007e 0x14d400283e90a46 0x1600280330f6e 0x2e200fc08f00ad))) (q (q (w 0x1e2407280750142 0xf400280b3001a 0x8e00280b3001a 0x1a34217853d0011) (w 0xe7428d84e50a1e 0x3410d807d0a46 0x1eac002801f09fe 0xbe0028000803f)) (q (w 0xed200fc01f0c89 0x141b780990042 0x6540ab80b68043 0x494091812b048a) (w 0x1403480850132 0x8c404c4031801a 0x118401882010496 0x8c216853d067e))))) (q (q (q (q (w 0x3400280b3007a 0x7c3d584ff0042 0x8240ac807e803f 0x14f421782210926) (w 0x141426e80e70006 0x1f427a83f10e3e 0x7c1c8802f0a46 0xe32287ab001a)) (q (w 0xe001802f0901 0x1ebc003802b0171 0x1f140e380350012 0x14f4017849309ca) (w 0x14059803d0046 0x13fc00680030f56 0x1e017805c8007 0x494097801100b5))) (q (q (w 0xde412282530552 0x3bc17480cf023a 0x7400b8015015e 0x31405e8181004a) (w 0x134001800d005a 0x1002004c005000e 0xe5416c83d30d8a 0x1d1c00d80850252)) (q (w 0x2741c581810182 0x30404c8033014a 0x1c0268003005e 0x9c001c009000a) (w 0xacc059802f0026 0x142a004c0050006 0xc15980b30002 0x1eac0044001800a)))) (q (q (w 0x240bb850e8013 0x1400182b30166 0xa404e40018002 0x1d4095856902ae) (w 0x13400085a50032 0x14059800d007a 0x14ac00585228007 0xc0268001077a)) (q (w 0xe27f8007000a 0x6c01b4009801e 0x262005c0030012 0x2400184e70162) (w 0x2e2001c00b000a 0xc00380870066 0x1000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h56 h59 h69 h96 h97 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1394,(R u124 (R Z3121 u123 123) 124),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z525,Z1852,Z3716,Z525⟩,⟨(R u48 Z786 48),(R u98 Z2148 98),(R (R Z4030 u56 56) u120 120),(R u48 Z786 48)⟩,⟨(R u82 Z1107 82),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1478,Z3451,(R u69 (R u65 Z237 65) 69)⟩,⟨Z618,(R u34 Z1924 34),Z3801,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2211,Z4119,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z329 69),Z1534,Z3500,(R u69 Z329 69)⟩,⟨(R u69 Z659 69),(R Z2006 u111 111),Z3878,(R u69 Z659 69)⟩,⟨(R u18 Z972 18),(R u124 Z2259 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1268,(R (R Z2776 u50 50) u56 56),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z417 1),Z1780,Z3614,(R u1 Z417 1)⟩,⟨Z724,Z2083,Z3930,Z724⟩,⟨(R u69 Z1052 69),(R u48 Z2331 48),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u82 Z1328 82),(R u124 Z2994 124),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1411 32),Z3317,Z184⟩,⟨Z545,Z1881,Z3735,Z545⟩,⟨(R u32 Z794 32),(R u98 Z2157 98),Z4040,(R u32 Z794 32)⟩,⟨(R u82 Z1119 82),Z2525,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1495 u95 95) u125 125),Z3460,(R u69 Z275 69)⟩,⟨Z628,(R u98 Z1942 98),Z3823,Z628⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2222 u111 111) u123 123),Z4128,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1190 32),(R u124 Z2693 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z336,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3538,Z336⟩,⟨Z694,Z2011,Z3896,Z694⟩,⟨(R u82 Z999 82),(R (R Z2297 u47 47) u61 61),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2922,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1796 u67 67) u97 97),Z3620,(R u1 Z424 1)⟩,⟨(R Z771 u95 95),Z2096,Z3945,(R Z771 u95 95)⟩,⟨(R u69 Z1063 69),(R u62 (R u48 Z2341 48) 62),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1341,(R u63 (R u59 Z3030 59) 63),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u124 Z1430 124),Z3327,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z560 u67 67) u73 73),Z1892,Z3756,(R (R Z560 u67 67) u73 73)⟩,⟨Z805,Z2170,Z4055,Z805⟩,⟨(R (R Z1153 u31 31) u55 55),Z2594,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z307,Z1500,Z3467,Z307⟩,⟨(R Z639 u5 5),Z1955,Z3850,(R Z639 u5 5)⟩,⟨Z950,(R u48 Z2230 48),Z4155,Z950⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2726 u55 55) u61 61),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z346,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3546,Z346⟩,⟨Z716,Z2041,Z3908,Z716⟩,⟨(R u82 Z1009 82),(R (R Z2302 u47 47) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1302 18),Z2958,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1827 98),Z3641,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2115 u73 73) u97 97),Z3955,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1071 u81 81),Z2364,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u59 Z1356 59),(R u63 (R u59 Z3037 59) 63),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1447,Z3339,(R u69 (R u65 Z227 65) 69)⟩,⟨Z595,(R Z1899 u97 97),Z3763,Z595⟩,⟨(R (R Z827 u96 96) u112 112),(R u59 Z2186 59),Z4109,(R (R Z827 u96 96) u112 112)⟩,⟨Z1167,Z2636,Z1167,Z1167⟩⟩,⟨⟨Z317,(R u62 (R u32 Z1513 32) 62),Z3493,Z317⟩,⟨(R u69 Z652 69),(R (R Z1982 u47 47) u55 55),Z3868,(R u69 Z652 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R u124 Z2252 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,(R (R Z2752 u119 119) u125 125),Z1235,Z1235⟩⟩,⟨⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3591,Z401⟩,⟨Z720,(R (R Z2062 u112 112) u120 120),Z3918,Z720⟩,⟨Z1027,(R (R Z2325 u111 111) u125 125),Z1027,Z1027⟩,⟨(R u82 Z1319 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z517,(R u98 Z1837 98),Z3686,Z517⟩,⟨(R u48 Z781 48),(R u34 Z2131 34),Z3970,(R u48 Z781 48)⟩,⟨(R u18 Z1089 18),(R (R Z2381 u112 112) u126 126),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 (R u124 Z3110 124) 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1395 32),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u1 Z100 1)⟩,⟨Z530,Z1854,Z3724,Z530⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z2151 98),Z4034,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u82 Z1109 82),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1479,Z3452,(R u69 (R u65 Z238 65) 69)⟩,⟨Z621,(R u98 Z1932 98),Z3806,Z621⟩,⟨(R u82 Z906 82),(R (R Z2217 u111 111) u123 123),(R (R Z4120 u56 56) u120 120),(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),Z1182,Z1182⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1548 u96 96) u126 126),Z3505,(R u69 Z330 69)⟩,⟨Z660,(R (R Z2008 u111 111) u119 119),Z3879,Z660⟩,⟨(R u18 Z981 18),(R u124 Z2265 124),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1274,(R (R (R Z2801 u114 114) u120 120) u126 126),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z420 1),Z1789,Z3615,(R u1 Z420 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z2088 u33 33),Z3934,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,(R u62 (R u48 Z2332 48) 62),Z1053,Z1053⟩,⟨(R u82 Z1331 82),(R u124 Z2995 124),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z185,(R u124 Z1424 124),Z3319,Z185⟩,⟨Z548,(R u69 Z1882 69),Z3738,Z548⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z2160 98),Z4044,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1120 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1496 u95 95) u125 125),Z3462,(R u69 Z276 69)⟩,⟨Z631,(R u98 Z1943 98),Z3830,Z631⟩,⟨Z917,Z2223,(R (R Z4129 u56 56) u120 120),Z917⟩,⟨(R Z1205 u56 56),(R (R Z2696 u114 114) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u69 Z340 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3540,(R u69 Z340 69)⟩,⟨Z695,(R u48 Z2013 48),Z3897,Z695⟩,⟨(R u82 Z1000 82),(R Z2298 u47 47),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1290 18),Z2946,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z460,Z1799,Z3632,Z460⟩,⟨(R Z772 u111 111),Z2102,Z3949,(R Z772 u111 111)⟩,⟨Z1064,(R u62 (R u48 Z2343 48) 62),Z1064,Z1064⟩,⟨(R u59 Z1345 59),(R u63 (R u59 Z3031 59) 63),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u124 Z1436 124),Z3328,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z562 u67 67) u73 73),(R u69 Z1893 69),Z3758,(R (R Z562 u67 67) u73 73)⟩,⟨Z808,(R u59 Z2173 59),Z4059,Z808⟩,⟨(R (R Z1154 u31 31) u55 55),Z2623,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R u32 Z1503 32),Z3488,Z308⟩,⟨(R Z643 u5 5),Z1958,Z3854,(R Z643 u5 5)⟩,⟨Z952,(R u48 Z2236 48),(R (R Z4158 u56 56) u120 120),Z952⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2747 u119 119) u125 125),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R Z351 u67 67),(R u98 Z1735 98),Z3553,(R Z351 u67 67)⟩,⟨Z717,Z2044,Z3912,Z717⟩,⟨(R u82 Z1012 82),Z2309,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1303 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1828 98),Z3680,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2116 u73 73) u97 97),(R (R Z3957 u56 56) u120 120),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2376 u112 112) u126 126),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1370,(R (R u59 Z3042 59) u60 60),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1469 u31 31) u61 61),Z3341,(R u69 (R u65 Z231 65) 69)⟩,⟨Z596,Z1905,Z3764,Z596⟩,⟨(R (R Z828 u96 96) u112 112),(R Z2192 u47 47),(R (R Z4110 u56 56) u120 120),(R (R Z828 u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z319,(R u62 (R u32 Z1515 32) 62),Z3495,Z319⟩,⟨(R u69 Z653 69),(R (R Z1983 u47 47) u55 55),Z3873,(R u69 Z653 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2253,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1259 u17 17),Z2753,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z402,Z1746,Z3595,Z402⟩,⟨Z721,(R (R Z2063 u112 112) u120 120),Z3919,Z721⟩,⟨Z1038,(R (R Z2326 u111 111) u125 125),Z1038,Z1038⟩,⟨(R u82 Z1322 82),Z2965,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z518,(R u98 Z1838 98),Z3688,Z518⟩,⟨(R u32 Z783 32),(R u34 Z2132 34),Z3975,(R u32 Z783 32)⟩,⟨(R u18 Z1094 18),(R u48 Z2446 48),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u124 Z3113 124),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u32 Z1400 32),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u1 Z102 1)⟩,⟨Z531,Z1866,Z3726,Z531⟩,⟨(R u32 Z789 32),(R u98 Z2152 98),Z4038,(R u32 Z789 32)⟩,⟨(R u82 Z1113 82),Z2488,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1490,Z3456,(R u69 (R u65 Z239 65) 69)⟩,⟨Z622,(R u98 Z1936 98),Z3813,Z622⟩,⟨(R u82 Z907 82),(R (R Z2219 u111 111) u123 123),Z4121,(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),(R u124 Z2681 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z334,(R (R Z1552 u96 96) u126 126),Z3525,Z334⟩,⟨(R u69 Z664 69),(R (R Z2009 u111 111) u119 119),Z3881,(R u69 Z664 69)⟩,⟨(R u82 Z997 82),(R u124 Z2269 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1794 u67 67) u97 97),Z3618,(R u1 Z421 1)⟩,⟨(R (R Z748 u31 31) u47 47),Z2091,(R (R Z3936 u56 56) u120 120),(R (R Z748 u31 31) u47 47)⟩,⟨(R u69 Z1057 69),(R u48 Z2333 48),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u82 Z1332 82),(R (R Z3016 u114 114) u126 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1428,Z3321,(R (R Z189 u66 66) u67 67)⟩,⟨Z557,(R u69 Z1887 69),Z3739,Z557⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z2161 98),Z4045,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1129,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1129,Z1129⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1497 u95 95) u125 125),Z3464,(R u69 Z282 69)⟩,⟨Z634,(R u98 Z1948 98),Z3848,Z634⟩,⟨(R Z941 u17 17),(R u48 Z2224 48),Z4153,(R Z941 u17 17)⟩,⟨Z1211,Z2700,Z1211,Z1211⟩⟩,⟨⟨(R u69 Z341 69),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3542,(R u69 Z341 69)⟩,⟨Z707,(R u48 Z2016 48),Z3902,Z707⟩,⟨(R u82 Z1007 82),(R (R Z2299 u47 47) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),Z2947,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z497,(R u34 Z1810 34),Z3633,Z497⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2112 u73 73) u97 97),Z3950,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R u62 (R u48 Z2345 48) 62),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u59 Z1350 59),(R u63 (R u59 Z3035 59) 63),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u124 Z1440 124),Z3335,(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z564 u67 67) u73 73),(R u69 Z1894 69),Z3759,(R (R Z564 u67 67) u73 73)⟩,⟨Z814,(R u59 Z2178 59),(R (R Z4061 u56 56) u120 120),Z814⟩,⟨(R (R Z1155 u31 31) u55 55),Z2624,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z309,(R u62 (R u32 Z1504 32) 62),Z3489,Z309⟩,⟨(R u69 Z646 69),Z1962,Z3855,(R u69 Z646 69)⟩,⟨Z961,(R u48 Z2241 48),(R (R Z4162 u56 56) u120 120),Z961⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2748 u119 119) u125 125),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z399,(R u98 Z1736 98),Z3560,Z399⟩,⟨Z718,(R (R Z2058 u112 112) u120 120),Z3913,Z718⟩,⟨Z1021,(R (R Z2323 u111 111) u125 125),Z1021,Z1021⟩,⟨(R u18 Z1306 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z512,(R u98 Z1829 98),Z3682,Z512⟩,⟨Z777,(R u34 Z2119 34),Z3964,Z777⟩,⟨(R u18 Z1081 18),(R (R Z2378 u112 112) u126 126),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1375,(R u128 (R u124 Z3108 124) 128),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1470 u31 31) u61 61),Z3445,(R u69 (R u65 Z232 65) 69)⟩,⟨Z598,(R u34 Z1917 34),Z3773,Z598⟩,⟨(R (R Z829 u96 96) u112 112),Z2200,Z4114,(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u62 (R u32 Z1516 32) 62),Z3496,Z320⟩,⟨Z654,(R (R Z1984 u47 47) u55 55),Z3874,Z654⟩,⟨(R (R Z969 u67 67) u81 81),(R u124 Z2257 124),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1262,(R u62 Z2761 62),Z1262,Z1262⟩⟩,⟨⟨Z403,Z1777,Z3596,Z403⟩,⟨Z722,Z2064,Z3923,Z722⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R Z2328 u111 111) u125 125),(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u82 Z1323 82),(R u62 Z2972 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z519,(R u98 Z1839 98),Z3697,Z519⟩,⟨(R u48 Z784 48),(R u34 Z2137 34),Z3976,(R u48 Z784 48)⟩,⟨(R u18 Z1095 18),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u128 (R u124 Z3114 124) 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u32 Z1406 32),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u1 Z103 1)⟩,⟨Z544,Z1880,Z3733,Z544⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z2154 98),Z4039,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1115 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z244 69),(R Z1494 u95 95),Z3458,(R u69 Z244 69)⟩,⟨Z625,(R u98 Z1937 98),Z3816,Z625⟩,⟨(R u82 Z910 82),(R (R Z2221 u111 111) u123 123),Z4127,(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),(R u124 Z2682 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z335,(R u32 Z1617 32),Z3536,Z335⟩,⟨Z671,(R (R Z2010 u111 111) u119 119),Z3895,Z671⟩,⟨(R u82 Z998 82),Z2276,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2912,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1795 u67 67) u97 97),Z3619,(R u1 Z423 1)⟩,⟨(R (R Z749 u31 31) u47 47),Z2093,Z3940,(R (R Z749 u31 31) u47 47)⟩,⟨(R u69 Z1059 69),(R u62 Z2339 62),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨Z1337,(R u63 (R u59 Z3029 59) 63),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u124 Z1429 124),Z3325,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z559 u67 67) u73 73),(R u69 Z1888 69),Z3741,(R (R Z559 u67 67) u73 73)⟩,⟨Z804,(R u98 Z2163 98),(R (R Z4046 u56 56) u120 120),Z804⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z3465,Z300⟩,⟨Z637,(R u98 Z1949 98),Z3849,Z637⟩,⟨Z948,(R u48 Z2228 48),(R (R Z4154 u56 56) u120 120),Z948⟩,⟨Z1214,Z2710,Z1214,Z1214⟩⟩,⟨⟨(R u69 Z342 69),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3543,(R u69 Z342 69)⟩,⟨Z713,(R u48 Z2020 48),Z3906,Z713⟩,⟨(R u82 Z1008 82),(R (R Z2300 u47 47) u61 61),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1299 18),Z2948,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z498,(R u98 Z1826 98),Z3639,Z498⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2114 u73 73) u97 97),Z3951,(R (R Z774 u95 95) u111 111)⟩,⟨(R u69 Z1069 69),Z2362,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u59 Z1351 59),(R u63 (R u59 Z3036 59) 63),(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1441 u96 96),Z3337,(R u69 (R u65 Z226 65) 69)⟩,⟨Z565,(R u69 Z1898 69),Z3762,Z565⟩,⟨(R (R Z826 u96 96) u112 112),(R u59 Z2180 59),Z4104,(R (R Z826 u96 96) u112 112)⟩,⟨Z1156,Z2630,Z1156,Z1156⟩⟩,⟨⟨Z310,(R u62 Z1510 62),Z3491,Z310⟩,⟨Z647,(R (R Z1979 u47 47) u55 55),Z3866,Z647⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2247 u60 60),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2750 u119 119) u125 125),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z400,(R u98 Z1739 98),Z3589,Z400⟩,⟨Z719,(R (R Z2061 u112 112) u120 120),(R (R Z3914 u56 56) u120 120),Z719⟩,⟨Z1023,(R Z2324 u111 111),Z1023,Z1023⟩,⟨(R u82 Z1316 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z513,(R u98 Z1836 98),Z3684,Z513⟩,⟨(R u32 Z780 32),(R u34 Z2125 34),Z3969,(R u32 Z780 32)⟩,⟨(R u18 Z1088 18),(R (R Z2379 u112 112) u126 126),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1381,(R u128 (R u124 Z3109 124) 128),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1471 u31 31) u61 61),Z3447,(R u69 (R u65 Z233 65) 69)⟩,⟨Z617,(R u34 Z1918 34),Z3774,Z617⟩,⟨(R u18 Z891 18),Z2205,Z4118,(R u18 Z891 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2644 u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z328 69),Z1532,Z3498,(R u69 Z328 69)⟩,⟨(R u69 Z658 69),(R (R Z2005 u111 111) u119 119),Z3875,(R u69 Z658 69)⟩,⟨Z970,Z2258,Z970,Z970⟩,⟨Z1265,(R u62 Z2762 62),Z1265,Z1265⟩⟩,⟨⟨Z405,Z1778,Z3613,Z405⟩,⟨Z723,Z2070,Z3929,Z723⟩,⟨Z1051,Z2329,Z1051,Z1051⟩,⟨(R u82 Z1325 82),(R (R Z2989 u50 50) u60 60),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z522,(R u98 Z1841 98),Z3703,Z522⟩,⟨(R u32 Z785 32),(R u98 Z2145 98),(R (R Z3977 u56 56) u120 120),(R u32 Z785 32)⟩,⟨(R u82 Z1103 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u128 (R u124 Z3115 124) 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
