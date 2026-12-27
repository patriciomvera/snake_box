import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15436636262) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 97318323159184) (lf 12617996332616565440534) (lf 3293509)) (node (lf 936845489248256136) (lf 12550815914) (lf 6376054815) (lf 3391859)) (node (lf 6107160595) (lf 5973286983) (lf 129758144315562) (lf 1277982)) (node (lf 127005875364007) (lf 114363102445710) (lf 3293443) (lf 100067235512366))) (node (node (node (lf 2617434119) (lf 133054732320846) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3178833)) (node (lf 14161207443) (lf 4362477601) (lf 8929278099347788546210) (lf 3359103)) (node (lf 1318945) (lf 1663051) (lf 1657386792259289136) (lf 1278064)) (node (lf 8560118009301034123400) (lf 114912791199944) (lf 3522841) (lf 12214337590))) (node (node (node (lf 11476787339) (lf 14630715482) (lf 11476787339) (lf 11476787339)) (lf 11437260579116744491030) (lf 51133398278219) (lf 3375457)) (node (lf 47832446984211) (lf 1679561) (lf 1612345848116068390) (lf 9664225296)) (node (lf 417827) (lf 129207314768011) (lf 133605831098546) (lf 15435874334)) (node (lf 8633859947400709554314) (lf 120410819158163) (lf 3162411) (lf 113262180548666))) (node (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 1405189058262908952) (lf 14832853205) (lf 3342697)) (node (lf 963870385950048390) (lf 98531217821732469624815622) (lf 128108608430249) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 15906611405) (lf 13872496542763149099064) (lf 13825064995)) (node (lf 96218744414351) (lf 7852499029) (lf 3424567) (lf 1876032)))) (node (node (node (node (lf 1597575) (lf 1597552) (lf 1597575) (lf 1597575)) (lf 11289668611578869858322) (lf 118211661586583) (lf 3260743)) (node (lf 1204243) (lf 4362592311) (lf 1585318752055656528) (lf 3309941)) (node (lf 120957017759892) (lf 7047159881) (lf 1639370194860933196) (lf 12215091254)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 3449251) (lf 13087653934))) (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 12148170901) (lf 8120901705) (lf 3424599)) (node (lf 99516339658901) (lf 581699) (lf 958565) (lf 3473791)) (node (lf 35736342749201) (lf 12175256455500821782594) (lf 64329148424243) (lf 1335326)) (node (lf 1342130966965346338) (lf 63227757764691) (lf 3473695) (lf 117659958689846))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3514795)) (node (lf 47832446984199) (lf 1876181) (lf 127558852821190) (lf 119856431841296)) (node (lf 1466531) (lf 1679437) (lf 1675405039932047444) (lf 983070)) (node (lf 15906218155) (lf 133605092909203) (lf 3408175) (lf 15369453626))) (node (node (node (lf 113811198697611) (lf 16241328242) (lf 113811198697611) (lf 113811198697611)) (lf 101717040857240) (lf 14832853149) (lf 3506539)) (node (lf 84628054252200188107210760) (lf 127008023060679) (lf 1925227) (lf 10201096216)) (node (lf 56628003266567) (lf 43435743043599) (lf 16443613405) (lf 14631067738)) (node (lf 96218677297294) (lf 16443416787) (lf 3211577) (lf 16241279040)))) (node (node (node (node (lf 1335443) (lf 1597560) (lf 1335443) (lf 1335443)) (lf 133602945179827) (lf 118761685827734) (lf 3244363)) (node (lf 5570224147) (lf 4228341807) (lf 1859683) (lf 3424633)) (node (lf 120957017759892) (lf 13490512009) (lf 1067481769849749676) (lf 1597596)) (node (lf 12416524455) (lf 5436465169) (lf 3383707) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 16443154581) (lf 103972048106303450790821912) (lf 3211609)) (node (lf 1237015) (lf 1630403) (lf 2007269) (lf 10470162448)) (node (lf 4362346521) (lf 129206509478091) (lf 1666395090623021106) (lf 524318)) (node (lf 102815948431499) (lf 63227757748243) (lf 3195173) (lf 126456051843126))) (node (node (node (lf 43433863553039) (lf 16242221170) (lf 43433863553039) (lf 43433863553039)) (lf 828762948696850582) (lf 14765744338) (lf 3309923)) (node (lf 118207768879251) (lf 56630151028807) (lf 127008761233574) (lf 128652524994576)) (node (lf 1417379) (lf 6241787981) (lf 66528306077785) (lf 12215148598)) (node (lf 25841409253391) (lf 8929206032956583854226) (lf 3522863) (lf 133053390143546))) (node (node (lf 927837190414786698) (lf 3959840811) (lf 6376087631) (lf 3342701)) (node (lf 119309428007061) (lf 118211393151111) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 10847144912192639614982) (lf 12322848423038629232654) (lf 3162371) (lf 15704342563)) (node (lf 62125695688721) (lf 16443482325) (lf 3440961) (lf 14362001475)))) (node (node (node (node (lf 1006706695) (lf 15369617486) (lf 1006706695) (lf 1006706695)) (lf 102816619585683) (lf 5973401673) (lf 3440975)) (node (lf 10134659219) (lf 4228243487) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 2080563215) (lf 15638143177) (lf 62129454063665) (lf 1278053)) (node (lf 15637815465) (lf 7583965201) (lf 3326223) (lf 11677859886))) (node (node (node (lf 7305658333200028598407) (lf 126458467762266) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239992635415) (lf 119311374647448) (lf 3244381)) (node (lf 47830836387863) (lf 630857) (lf 57731273252903) (lf 95667175669776)) (node (lf 10805772432) (lf 129206375243915) (lf 133605898215603) (lf 14362001438)) (node (lf 129205167055019) (lf 120410953392339) (lf 3326245) (lf 12214796342))) (node (node (node (lf 43433863667727) (lf 15435956326) (lf 43433863667727) (lf 43433863667727)) (lf 35737953558553) (lf 1810525) (lf 3424615)) (node (lf 118209782145171) (lf 56630151012359) (lf 66527500755017) (lf 10470227992)) (node (lf 1876137) (lf 14832738507) (lf 1693419988130267224) (lf 1335360)) (node (lf 11142112670088899641358) (lf 6241820755) (lf 3309875) (lf 13825065024))) (node (node (lf 97317584773263) (lf 12550815914) (lf 778271) (lf 3457393)) (node (lf 7969822186296669536392) (lf 8486430125394151096454) (lf 130307900137643) (lf 128653061865496)) (node (lf 100616656707719) (lf 113813078204559) (lf 3227907) (lf 16241279011)) (node (lf 97318524493969) (lf 47834326425623) (lf 3547567) (lf 827459))))) (node (node (node (node (node (lf 1138823) (lf 15704342595) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 119311441748167) (lf 3342661)) (node (lf 936845490254913678) (lf 12550815914) (lf 6375989279) (lf 3424627)) (node (lf 6107389983) (lf 7047028807) (lf 129207784521898) (lf 1277987)) (node (lf 127005338427527) (lf 113813011087502) (lf 3318163) (lf 102266258800686))) (node (node (node (lf 4764917767) (lf 13825409102) (lf 4764917767) (lf 4764917767)) (lf 8929043885775664726162) (lf 8120901717) (lf 3293523)) (node (lf 14161436819) (lf 35737953509409) (lf 827491) (lf 3383707)) (node (lf 18144022437905) (lf 50033081294923) (lf 1990771) (lf 16241623154)) (node (lf 1400875) (lf 114912656949392) (lf 3277083) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 15435874405) (lf 13624270987) (lf 13624270987)) (lf 101717107957927) (lf 6241869907) (lf 3440993)) (node (lf 30238650327047) (lf 1745097) (lf 1612345298024710182) (lf 13087408144)) (node (lf 811043) (lf 8043708269824413548682) (lf 2007157) (lf 15704342558)) (node (lf 8633913990596238000266) (lf 133604958691475) (lf 3244331) (lf 117660227125306))) (node (node (node (lf 96216999387271) (lf 15704457322) (lf 96216999387271) (lf 96216999387271)) (lf 101717107974297) (lf 121510733455517) (lf 3359083)) (node (lf 1253401) (lf 118211393167559) (lf 128108541542600) (lf 100065759117336)) (node (lf 1368103) (lf 1062970472298815690) (lf 2007277) (lf 14362001443)) (node (lf 96768768688294) (lf 6241820693) (lf 3473719) (lf 15435874368)))) (node (node (node (node (lf 1204363) (lf 16241279043) (lf 1204363) (lf 1204363)) (lf 11289920815357025861650) (lf 118761685926086) (lf 3293511)) (node (lf 172051) (lf 4362592303) (lf 1585318752055656480) (lf 3342709)) (node (lf 120957017759892) (lf 14027399367) (lf 1639371844329701452) (lf 12483526714)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 3482023) (lf 113261375242286))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 16443154611) (lf 5973286937) (lf 3473751)) (node (lf 117108525703317) (lf 614467) (lf 1876195) (lf 3506559)) (node (lf 2214846481) (lf 12175328513094859710530) (lf 1666395641519816786) (lf 11677319198)) (node (lf 102816082665643) (lf 63228026200147) (lf 3490079) (lf 119858981978166))) (node (node (node (lf 17043571204103) (lf 917605) (lf 17043571204103) (lf 17043571204103)) (lf 828762948696850582) (lf 121510733439179) (lf 3539297)) (node (lf 84022336846697872777953286) (lf 1026937276964864194) (lf 127558852821158) (lf 9664503824)) (node (lf 1859747) (lf 5436448843) (lf 16443662549) (lf 11677319203)) (node (lf 15906250925) (lf 133605361344659) (lf 3440943) (lf 126456320278586))) (node (node (lf 113811198697607) (lf 101717040758936) (lf 14832803997) (lf 3539307)) (node (lf 84122774184073) (lf 118210990497927) (lf 59930565173323) (lf 13087473688)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 16376496348) (lf 1335397)) (node (lf 1450033) (lf 14295916693) (lf 3244349) (lf 983104)))) (node (node (node (node (lf 1597587) (lf 117661569302606) (lf 1597587) (lf 1597587)) (lf 102816485367955) (lf 118211594469526) (lf 3342667)) (node (lf 417811) (lf 4228341791) (lf 63229100089443) (lf 3449251)) (node (lf 2214846487) (lf 14564335817) (lf 62129722695761) (lf 13825704014)) (node (lf 11342766217) (lf 62127843434513) (lf 3211535) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 14362280022) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 119311441764505) (lf 3359067)) (node (lf 17044108140563) (lf 1663171) (lf 1892455) (lf 9663922192)) (node (lf 4362346513) (lf 113813212455051) (lf 134706483716307) (lf 548894)) (node (lf 129205167038635) (lf 63228026183699) (lf 3227941) (lf 128655075131446))) (node (node (node (lf 25840603750407) (lf 983141) (lf 25840603750407) (lf 25840603750407)) (lf 101167352037526) (lf 14765744330) (lf 3342691)) (node (lf 100615582834823) (lf 56630687899719) (lf 1908841) (lf 9664593936)) (node (lf 1482915) (lf 7315529805) (lf 66528306077753) (lf 12482723875)) (node (lf 34637770711055) (lf 8929206034056095482002) (lf 3211569) (lf 12483231802))) (node (node (lf 927837190414786694) (lf 483379) (lf 778331) (lf 3285391)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 1630361895557480490) (lf 10201374744)) (node (lf 100617059377319) (lf 114912858300615) (lf 3187075) (lf 15704809578)) (node (lf 62126769446929) (lf 1761367) (lf 3473729) (lf 14362894422)))) (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 8120901719) (lf 3457359)) (node (lf 12013707411) (lf 35738356228129) (lf 133606435250403) (lf 3187075)) (node (lf 4228112407) (lf 14564270217) (lf 1657386792527921232) (lf 1876124)) (node (lf 12416524425) (lf 101553901283135817486237712) (lf 3211543) (lf 133052584837166))) (node (node (node (lf 84122371432583) (lf 128657491050586) (lf 84122371432583) (lf 84122371432583)) (lf 11437260579666835947558) (lf 119311374549144) (lf 3293533)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 56631493189671) (lf 100065222246416)) (node (lf 1335331) (lf 129207314800843) (lf 134156727894226) (lf 14630469662)) (node (lf 129204361715851) (lf 133605092925651) (lf 3162407) (lf 12482773050))) (node (node (node (lf 9961593097067841052678) (lf 133056342933606) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 66524816023607) (lf 6241869909) (lf 3457383)) (node (lf 118209782145159) (lf 56630687883271) (lf 66528037642313) (lf 10200793112)) (node (lf 1482925) (lf 15906480331) (lf 1693419988130267192) (lf 1597475)) (node (lf 11142112669538808283150) (lf 7852433491) (lf 3326259) (lf 14362001472))) (node (node (lf 114910844690577) (lf 12550815914) (lf 6376087639) (lf 3482023)) (node (lf 7969822190145161576584) (lf 8486466154191170060422) (lf 129207851638955) (lf 10201464856)) (node (lf 127005875314855) (lf 114363102478534) (lf 3252619) (lf 16241680498)) (node (lf 97318457409704) (lf 12617996333166656897094) (lf 3178821) (lf 1597541))))) (node (node (node (node (node (lf 1204359) (lf 15705071722) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 119311441748119) (lf 3162439)) (node (lf 7674638256168252850312) (lf 2588730) (lf 6241853521) (lf 3178869)) (node (lf 155037179789330) (lf 7047094345) (lf 1941613) (lf 1335452)) (node (lf 127005875298439) (lf 1712209) (lf 3326211) (lf 11677466670))) (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 8929061900174174208146) (lf 5973385241) (lf 3342675)) (node (lf 945853788350218387) (lf 11806208975238511067168) (lf 860261) (lf 3408255)) (node (lf 35736342749209) (lf 58829979623499) (lf 64329148555347) (lf 1278072)) (node (lf 58827831894059) (lf 1728595) (lf 3359007) (lf 13087719478))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 101717107957911) (lf 6241869899) (lf 3473761)) (node (lf 47830836371463) (lf 1876169) (lf 128108608643271) (lf 113259361976336)) (node (lf 1368227) (lf 8634004080183119200394) (lf 66528306159701) (lf 917534)) (node (lf 8633913991695749628042) (lf 133605361377491) (lf 3309867) (lf 119859250413626))) (node (node (node (lf 113809185431687) (lf 16241279088) (lf 113809185431687) (lf 113809185431687)) (lf 101717107875993) (lf 14832853197) (lf 3391851)) (node (lf 31338296188951) (lf 127007486189767) (lf 128108541542568) (lf 102264782405656)) (node (lf 30239724199943) (lf 1695823) (lf 2007261) (lf 14362632278)) (node (lf 96768768688270) (lf 14564368595) (lf 3506487) (lf 15704342592)))) (node (node (node (node (lf 1335435) (lf 16241942642) (lf 1335435) (lf 1335435)) (lf 102816619602099) (lf 118761685926038) (lf 3342663)) (node (lf 188435) (lf 4362592287) (lf 1585318752055590944) (lf 3252619)) (node (lf 14765260957) (lf 14564270279) (lf 15906726093) (lf 1278016)) (node (lf 8486322024707295297670) (lf 62127843434569) (lf 3514795) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 8120901657) (lf 3490135)) (node (lf 954862087250813074) (lf 680003) (lf 1908965) (lf 3539327)) (node (lf 4362346527) (lf 12175328519691929477186) (lf 1666395641519816754) (lf 12214255646)) (node (lf 96218878664843) (lf 63228026216531) (lf 3522847) (lf 12214640694))) (node (node (node (lf 25840603766799) (lf 1876080) (lf 25840603766799) (lf 25840603766799)) (lf 101167352135846) (lf 120960977617098) (lf 3162467)) (node (lf 84023517546404981246148614) (lf 1630279) (lf 1044962122311188646) (lf 15369109520)) (node (lf 19596607522) (lf 6241755211) (lf 16443662517) (lf 11678277678)) (node (lf 1433647) (lf 8043744303020015894674) (lf 3457327) (lf 128655343566906))) (node (node (lf 783705509597364358) (lf 101716906541208) (lf 14832738461) (lf 3178861)) (node (lf 119307280507029) (lf 127007083520135) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 10846928735012479320070) (lf 12322848423588720623630) (lf 778303) (lf 15435874339)) (node (lf 35737416622097) (lf 14832836821) (lf 3350935) (lf 13825065027)))) (node (node (node (node (lf 873787397950750854) (lf 119860592590926) (lf 873787397950750854) (lf 873787397950750854)) (lf 133603213615283) (lf 1777753) (lf 3359055)) (node (lf 679955) (lf 4228309039) (lf 106993846205060452603936802) (lf 3473785)) (node (lf 2214846479) (lf 15638077641) (lf 62129722695729) (lf 14362574934)) (node (lf 15637749927) (lf 7583965261) (lf 3244303) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 14630559834) (lf 13355901063) (lf 13355901063)) (lf 31339772796967) (lf 119311441666201) (lf 3391835)) (node (lf 17044108140551) (lf 1728707) (lf 57731273482311) (lf 9663963152)) (node (lf 88521223381137) (lf 129207314784459) (lf 134706483716275) (lf 1597470)) (node (lf 129204227498123) (lf 102157552558725185994768402) (lf 3260709) (lf 12214730806))) (node (node (node (lf 43432789794823) (lf 1876088) (lf 43432789794823) (lf 43432789794823)) (lf 100617260679318) (lf 120960977617098) (lf 3359079)) (node (lf 118207768879239) (lf 56630687948871) (lf 66528037642343) (lf 133050571571216)) (node (lf 1417385) (lf 7315628109) (lf 66528305946681) (lf 12483584058)) (node (lf 11142112670088899674150) (lf 1744981) (lf 3162419) (lf 548928))) (node (node (lf 927837190347636870) (lf 483371) (lf 778327) (lf 3375473)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 130307900334283) (lf 15369175064)) (node (lf 96218610196615) (lf 114912858300559) (lf 3195139) (lf 917539)) (node (lf 1369155862660497424) (lf 48934106587159) (lf 3506497) (lf 14630469699)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 133602945163411) (lf 5973401625) (lf 3490127)) (node (lf 14161191059) (lf 4362543153) (lf 8634112179769926238370) (lf 3219847)) (node (lf 4228112399) (lf 15638012041) (lf 1657386792527921200) (lf 15436316774)) (node (lf 15637881001) (lf 114912858316945) (lf 3277079) (lf 11677925422))) (node (node (node (lf 92919001391241) (lf 14630649946) (lf 92919001391241) (lf 92919001391241)) (lf 11437260579666835947542) (lf 119311240331416) (lf 3342685)) (node (lf 30238650327059) (lf 1646787) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 319523) (lf 120410416439435) (lf 134156727894194) (lf 827422)) (node (lf 129205167022219) (lf 118211795902611) (lf 3211559) (lf 12482797626))) (node (node (node (lf 9961593105863934074886) (lf 15436021862) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 66524279136281) (lf 6241869901) (lf 3539303)) (node (lf 819738705199775878) (lf 98530627489893313900199942) (lf 13282160193960349040712) (lf 10200834072)) (node (lf 1876141) (lf 14832771277) (lf 1693419988130136120) (lf 1335363)) (node (lf 97318524510351) (lf 6241853525) (lf 3359031) (lf 14630469696))) (node (node (lf 792721505079378056) (lf 1532082) (lf 6376087631) (lf 3506545)) (node (lf 7969822190145161560200) (lf 1646665) (lf 129758144512202) (lf 133051108442136)) (node (lf 127004935774343) (lf 936862535504150670) (lf 3260675) (lf 983075)) (node (lf 97318457409680) (lf 12617996333166656897046) (lf 3195205) (lf 1876163))))) (node (node (node (node (node (lf 1335431) (lf 917571) (lf 1335431) (lf 1335431)) (lf 63225610002451) (lf 119311441649815) (lf 3211591)) (node (lf 936845490254913672) (lf 4362592315) (lf 5973352481) (lf 3277173)) (node (lf 10738704532) (lf 5436416009) (lf 62129722712141) (lf 11678220334)) (node (lf 6715398561535624495238) (lf 5436465229) (lf 3350935) (lf 11677491246))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 12416622771) (lf 66526426865689) (lf 3359063)) (node (lf 86321931657363) (lf 1597507) (lf 893029) (lf 3441023)) (node (lf 2214846489) (lf 58829979639883) (lf 64329148555315) (lf 286750)) (node (lf 1342104577880973346) (lf 50033618231379) (lf 3440927) (lf 113261912113206))) (node (node (node (lf 111062084075659) (lf 15704342629) (lf 111062084075659) (lf 111062084075659)) (lf 101717107859607) (lf 6107586635) (lf 3490145)) (node (lf 47832447049751) (lf 1745101) (lf 127008828350631) (lf 117657408552976)) (node (lf 1400995) (lf 8634058123378647646346) (lf 1675403390463279188) (lf 16241279006)) (node (lf 11879686315) (lf 120410953375891) (lf 3359023) (lf 12483076154))) (node (node (node (lf 113811198713999) (lf 983152) (lf 113811198713999) (lf 113811198713999)) (lf 101717040857256) (lf 121510733389981) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 113812943986823) (lf 128108407095464) (lf 10201071640)) (node (lf 56628540203047) (lf 44535523106831) (lf 1941725) (lf 14630469667)) (node (lf 96768768655502) (lf 14832804051) (lf 3522871) (lf 917568)))) (node (node (node (node (lf 1597579) (lf 983107) (lf 1597579) (lf 1597579)) (lf 100617462112403) (lf 972895731106496662) (lf 3162443)) (node (lf 3422740499) (lf 4228341815) (lf 1585318751787155488) (lf 3375481)) (node (lf 14765236372) (lf 15638012103) (lf 15906726061) (lf 1278019)) (node (lf 11879653543) (lf 7583965263) (lf 3547567) (lf 119858445107246))) (node (node (node (lf 11208351879) (lf 14362214486) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 66526426767385) (lf 3539287)) (node (lf 954862087519248530) (lf 811075) (lf 1941733) (lf 83572547584016)) (node (lf 2214797329) (lf 120410416455883) (lf 1666395641519685682) (lf 12482723870)) (node (lf 129204361732267) (lf 50033618214931) (lf 3178789) (lf 15369420854))) (node (node (node (lf 43432789811215) (lf 16241279077) (lf 43432789811215) (lf 43432789811215)) (lf 101167352135830) (lf 120960977617098) (lf 3195235)) (node (lf 100615582834835) (lf 47834058006599) (lf 127558852591782) (lf 126453501706256)) (node (lf 1384611) (lf 7315497035) (lf 1103514964915290292) (lf 12214255651)) (node (lf 26941189316623) (lf 8929188018558074372242) (lf 3506479) (lf 12483166266))) (node (node (lf 927820697673220230) (lf 1531963) (lf 995415378645057692) (lf 3244397)) (node (lf 119307817394325) (lf 127008023109831) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 10847144907794593103878) (lf 12322848423588720590862) (lf 25636356158) (lf 15436374118)) (node (lf 62126769446959) (lf 16443449557) (lf 3375425) (lf 13826023502)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 133602810945683) (lf 5973401685) (lf 3408207)) (node (lf 5570453523) (lf 4228309023) (lf 106994141352965631956762658) (lf 3506553)) (node (lf 18144022421519) (lf 14027399305) (lf 62129722499121) (lf 14631010394)) (node (lf 12416589993) (lf 7583965257) (lf 3293455) (lf 128654538260526))) (node (node (node (lf 13356032135) (lf 15369715802) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 119311374647496) (lf 3490139)) (node (lf 30238650343447) (lf 1859779) (lf 57731273482279) (lf 10939924496)) (node (lf 10805805208) (lf 120410282221707) (lf 134706483585203) (lf 13825064990)) (node (lf 102816082649227) (lf 102158438020455122562727954) (lf 3309861) (lf 133053121708086))) (node (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 1515577) (lf 14698561738) (lf 3408231)) (node (lf 118209782161559) (lf 47834057990151) (lf 62129454243913) (lf 9664659472)) (node (lf 1482921) (lf 14027432139) (lf 66527500640313) (lf 524323)) (node (lf 11142112670088899674126) (lf 5973385299) (lf 3277107) (lf 1597504))) (node (node (lf 1187857) (lf 3959840811) (lf 778319) (lf 3441009)) (node (lf 7969822190145161576596) (lf 7896134315035445444742) (lf 130307900334251) (lf 126454038577176)) (node (lf 127005338443943) (lf 114912858267791) (lf 3219847) (lf 1335408)) (node (lf 97318524526737) (lf 48934106488855) (lf 3522881) (lf 14631329882)))) (node (node (node (node (lf 4764852231) (lf 13825343566) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 66526426882121) (lf 3539279)) (node (lf 12013723795) (lf 4362543137) (lf 8929260084949279064226) (lf 3416479)) (node (lf 86441664369572614550765582) (lf 8560262142083443769480) (lf 1657386792527724592) (lf 15704752234)) (node (lf 15637749897) (lf 114912858284177) (lf 3490073) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 133055537627226) (lf 110511187435657) (lf 110511187435657)) (lf 11437260579666835849238) (lf 1794139) (lf 3318163)) (node (lf 47830836371475) (lf 1745091) (lf 1612345848116297766) (lf 9664200720)) (node (lf 352291) (lf 129206509461643) (lf 134156727763122) (lf 1875998)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 3309863) (lf 13087752250))) (node (node (node (lf 96216999387275) (lf 15704391786) (lf 96216999387275) (lf 96216999387275)) (lf 66524816023577) (lf 1567303803656110156) (lf 3211625)) (node (lf 963853893275631750) (lf 98531217785703672605851654) (lf 13282196222757368004680) (lf 10939990040)) (node (lf 1876149) (lf 15906513101) (lf 1693419987324829752) (lf 1597603)) (node (lf 97318524477583) (lf 7852466261) (lf 3408183) (lf 827456))) (node (node (lf 936836693155233928) (lf 1532074) (lf 6376054863) (lf 3359091)) (node (lf 3959676947) (lf 5436416071) (lf 129758144512170) (lf 10201530392)) (node (lf 100617059360903) (lf 114363102478478) (lf 3285391) (lf 1335416)) (node (lf 97318457376912) (lf 12617996333166656798742) (lf 3227973) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422435c3c50815 0x7cc3c2486d894e 0x7bc35f486f83e2 0xdaa437c86f0d72) (w 0x21044118471071e 0x142428d447190ce 0x21ce23b836a90e3 0x129c4384875871e)) (q (w 0xabc25e48718a36 0x14dc20648778552 0x1ed441780d7049e 0x96c20a841b0df6) (w 0x156c2ac825704be 0x21e62a188670fce 0x21ee09e8143097d 0xcc443ec3130595))) (q (q (w 0xdfa43fc3830702 0xc2c1bf4881870a 0x35400a48838706 0xb8c20584110792) (w 0x221619f83310596 0x14cc25e82cd0815 0x1f6c44284fd0922 0x1f5c3f287590dce)) (q (w 0x221e2a585630962 0x2164444c86f0a41 0x222e33c865b097a 0xa24446c04d03ad) (w 0x1ec43a087950d9e 0x16442e38655097a 0x223e43785210cea 0x222c2c5869510f2)))) (q (q (q (w 0x222e351865490f3 0x7b415284c30bde 0x155c144812d02ce 0x1ed43a287990da6) (w 0x1692448c86710b2 0x40c3e548938d46 0x225e41c8741112b 0x1a4c2e5489989aa)) (q (w 0x59c26181d50cb2 0x21743dc879d0512 0x224443788991137 0xe141ce88791123) (w 0x1040dd81bd06fe 0xb3406b80d1002a 0x14040d182f105de 0x10342b2844d0922))) (q (q (w 0xb2c19884fd0a66 0x158c258854b05c6 0xe744484879882a 0x22460d1827d06c6) (w 0x135444cc42d0ded 0x227e35185ee913b 0x1bea450c89d0e49 0x2282451c867085a)) (q (w 0x224406c80ad021e 0xcc427e84910a02 0x40c3e940ad9146 0x2104450c7491123) (w 0x10b425e86f6914b 0x19d42c88655114a 0x229e451886f0a42 0x52454c04100d9))))) (q (q (q (q (w 0x223c45380d9037a 0x68c454837f070a 0xe741b1488f9146 0x13f424880ad111e) (w 0xdfa056c3310a02 0x229e033888f873a 0xa942fbc58f0bed 0xa3412d81f30cba)) (q (w 0x1b8c35784bd025a 0x229421686f70db6 0x226644c885c9157 0x16ac152858d0be9) (w 0x22ac26a88a4915b 0x5406c88a71132 0x228c05681bb0372 0x14d4206844d10f2))) (q (q (w 0x140427e84910a66 0xb8c17882cb0662 0x158c25882cd05de 0x10542a6854b0aca) (w 0x21e613e88a4815b 0x17c4455c6930d21 0x7cc152855b115f 0x1abc096828d04b6)) (q (w 0x135421686db0dc6 0x1a4c33b48b190f2 0x22d629088b38d22 0xe0444c839f1161) (w 0xcc06d802d09a2 0x221400a82cb1146 0x14cc27e833f0662 0x102c20883c90a6e)))) (q (q (q (w 0x12c420a80ad10d6 0x2b62a585630a86 0x14cc20583130879 0x152c2b184fd06f6) (w 0x22de2c786989163 0x5245cc49b0991 0x102c208802d0792 0x22ee18a83190702)) (q (w 0x5419880410a01 0x21fc06880d50596 0x22f62058413086a 0x221445fc4350595) (w 0x22f429984fd0662 0x22162a585630962 0x1a3c45ec6a30b8d 0x1354146855903ae))) (q (q (w 0x230637b86db0dc2 0x75c2b084d50f29 0x16442c485c70d22 0x230e15285ef0be2) (w 0x231614582890f01 0x2304098825f1185 0x231443788791183 0x47c449868e9187)) (q (w 0x96c05b812d0aba 0x1ed43a286fb08e6 0x23144618867107a 0x1ac032802f04aa) (w 0x12c443f84050092 0x1a4c32148c38a86 0x232624788c78d22 0x96c09688cb8aba)))))) (q (q (q (q (q (w 0x20f43da874508e6 0x11e424748cd90ce 0x7cc29048cf825a 0x233c3a086b309aa) (w 0x1582468c6430cee 0x1d0436d84d504be 0x235626a855891a7 0x9f446a88951071)) (q (w 0x23442c4869111a6 0xe141cf88cd10f2 0x104401380db063e 0xf2429b80151186) (w 0x132419d80ad0a86 0x152c19882cb1176 0x2214458833f0962 0x22562b184ff0346))) (q (q (w 0x27c461c02d0029 0x102c209854110fe 0xcfc2a584b1112a 0x190244ac8851162) (w 0x233c46bc11f1126 0x11cc098828d11b3 0x236e41c86f70e82 0x148403381ef0e55)) (q (w 0x190c33b88d1119e 0x135446a86910b12 0x237e355856e91bb 0x47c470c5ab0b1a) (w 0x4b423c828d11c7 0x239e350856e91cb 0x23ae34788e98b22 0x1cb446984730512)))) (q (q (q (w 0x239439d87450e92 0x2396351868e91a7 0xb400a80d911a5 0x104c43f80b10092) (w 0x225424d85330816 0x2214458833f0676 0x2b42a585430962 0x1624348855c90ff)) (q (w 0x21743d888d104b6 0x234445588d4912b 0x234635186409163 0x233444a88b11149) (w 0x190435186a0912b 0x234e24788cd8ade 0x12f4476c88b0d1d 0x2252477c4d511aa))) (q (q (w 0x22561bf8385073a 0x23c642c83990d9d 0x23ce3a283990d65 0xbbc44a837706c5) (w 0x180431f85b686ef 0xdda44ac2bb029a 0x159422685630a86 0x12c417182cb0662)) (q (w 0x157445782a486ef 0x96c0f7812d11eb 0x21743d887950e82 0x196a47bc8c510b2) (w 0x23ee26188f98b16 0x219c3ce81ef1135 0xdde13e837691fb 0x36412a8191049d))))) (q (q (q (q (w 0x6cc0de8161002a 0x5840d7818891ff 0x240612a824f0322 0x1f3c481c1030e89) (w 0x1343674905907a 0x23bc3ca874111b6 0xe141ce88a5120a 0x5402081bb06fe)) (q (w 0x240405880d701b2 0xb342a1837711fe 0x124428082f105de 0x1594226856309fa) (w 0x12c417182cb0662 0xcc427e85330a6a 0x2b443f82e30596 0x15342a585630962))) (q (q (w 0x51c0a584fe815b 0x21fe144856e86ef 0x1e3246dc21d0f52 0x1ea411081670372) (w 0x5b4145856e91ff 0x16f4483c8ff0466 0x130424c864f0aee 0x1fc43b1852311de)) (q (w 0x236c32a84d5104e 0x235434785910d42 0x126448384be9213 0x15dc2c1864f0b7e) (w 0x242416e86070c16 0x1a8446d8015002e 0x235434785910caa 0x1fc43b1852309aa)))) (q (q (q (w 0x87400a4583904e 0xe040d7802f030e 0x13240ca831502c2 0x20ac327c2e509a2) (w 0x15341b285430b06 0xcfc27f882f1066 0x2b419d882508e6 0xcc416582fd06ee)) (q (w 0x12c42a5856309fa 0x174445b85608b07 0x61c12781db04ae 0xe040d780490f1a) (w 0x654269831502c2 0xb9426884c902c6 0x15860d185430962 0x20ac45bc8eb11a9))) (q (q (w 0x9f43e182870ac2 0x15041e680050142 0x20cc2a685430b06 0xcc416584ff105e) (w 0x209423984b10a96 0xddc05684fd0676 0x1a3c2ad45618ac6 0x1ea4350825b0b22)) (q (w 0x1354480856f0b07 0x241e2a184b10966 0x76c152889f0b8d 0x95c3c6889f83de) (w 0x3e40d780490242 0xc740b0838101ea 0x13240b18195062a 0x241c41582e509a2))))))) (q (q (q (q (q (q (w 0x28413e87c3050e 0xf3429b809d000a 0x68c41788330a9a 0x152c19882cb09fe) (w 0xcec41284730962 0x158c1bb80ad09fa 0x8742c188da920f 0x236e47285dc8b07)) (q (w 0xa2412d823b0ab6 0x239610187a911fe 0x23fe3e181030e71 0x13542c188e50436) (w 0x241c2a0864f1056 0x158420a842d0dde 0xcc441282cb08e6 0x13f427f833f0676))) (q (q (w 0x15342a585430962 0xddc056882f1066 0x10446145618ac6 0x11322c1c4fb0706) (w 0x6e413d48c38676 0x96c475855a91cb 0x9f447f49078512 0x14cc29a88c3104a)) (q (w 0xddc2b280ad0ac2 0xadc27e40ad8ac6 0x158c05685618566 0xe1421688ce815b) (w 0x35c1bd86f90e86 0x105446e48ff8812 0xdec20888dd870a 0x58c26082cd0706)))) (q (q (q (w 0x242626a84b304aa 0x124098828d023d 0x35c1c186f90e86 0x195448480b10812) (w 0x95c12749098b4a 0x190434788ff0ab6 0x23fe26a89090b22 0xdec0bd831509cd)) (q (w 0x215c17784d10992 0x217c2a184b111fe 0x65427348ff90c6 0x13241bd83151213) (w 0x1eca485c2ef09a2 0x150c2a088ff120e 0x242c42b886309aa 0x11cc42f84b1105a))) (q (q (w 0x23741bd48ff815a 0x1eca46ec40b0706 0x96c20686f901ae 0x23542ad8415085a) (w 0x4b4245490789aa 0xaec211845b0e86 0x17ec3368871072e 0x12f424c864d0ae6)) (q (w 0x162432a86430cee 0x241c34786910b22 0xb3417182cb0692 0x11cc47f853711ba) (w 0x1dc42a585230a86 0x135442388051006 0x20b4485885710c6 0x19de056885f0962))))) (q (q (q (q (w 0x20ec438c3c50899 0x2b441685650cee 0x237601683808cef 0x23fe01680430029) (w 0xe04485c35710f9 0x104c04f88ff121b 0x21fc3d9490f8816 0x164410e86a110ff)) (q (w 0x241c199868f002a 0xb8c17888570596 0x20ec239890f05de 0x150c258854108a2) (w 0x20143b9854b0aca 0x2b4416886310be 0xccc00a49078cee 0xb8c178890f8596))) (q (q (w 0xe6445888569223 0x104436884d1082a 0xe040168065005e 0x1dcc1998357002a) (w 0x1a8c33a48b1900a 0x148448ac6a11227 0x215c48bc4d50ade 0x1b44264828703e6)) (q (w 0xe141cf83150f9a 0xb2c021838104fa 0x11cc48888b1068e 0xf141e485371076) (w 0x150c2588677120e 0x217c40287730a96 0x19de056882d10c6 0x10f422882c1068d)))) (q (q (q (w 0xe0402188ff01a2 0x22c6209840b1216 0x1d0c099828911b1 0xe7406b86d10f66) (w 0xc4c23982cb087a 0xdec41d8049070a 0x2c4458844d0706 0xbbc2058413082a)) (q (w 0x20b433b849d0a66 0x12c40568773100a 0x762056c54b0aca 0x58c0c087970516) (w 0x96c26987b3099e 0x23542ae855910ae 0x16442c485c70d22 0x7cc24786410c86))) (q (q (w 0xe7c16546778266 0x1b4446cc39d1163 0xdec02483850cee 0x20142a184b10706) (w 0x16de2db814c920f 0x15641d384db1129 0x1624313869107f6 0x123c32086430b22)) (q (w 0xd241ce86d10266 0x12c41c2830b0596 0x201440187710a86 0xb3423a841b108e) (w 0xb941b182ca9223 0x162434888d510ae 0x12c4099848f0c86 0x233a1b1c8050a86)))))) (q (q (q (q (q (w 0x1e5c3a1828b119a 0x106c1b186d100ce 0x874127436388ea 0x1ecc48dc0cf1233) (w 0x95c12f825b0df2 0x16442f782a5123b 0xa2c0f7812d11ce 0x1843cb8743002a)) (q (w 0xd8c1cc86d100ce 0x241c488837f0062 0x15942b1844d1076 0x217c40287730a96) (w 0x2b423a88630836 0x2446053811086c7 0x4d41658333002a 0x1c7c17282f30df2))) (q (q (w 0xe6442b825f0da2 0x1a3c24788d50aba 0x1dcc2a184b10c82 0x24643d9491f900a) (w 0x95248cc25704b6 0x21fc10e8541098e 0xbcc1658333002a 0x1264477885705ca)) (q (w 0xaec2fd85730c9a 0x150c2588397072a 0x200c3b987710a46 0x131e1668847100a) (w 0x246417282f3121d 0x1a4446a855d10ae 0x131c24786430b12 0xfec1ff83a70162)))) (q (q (q (w 0x247c2c886270d42 0x152c2b285430962 0x106c42f88050ee6 0xd8c056847510c6) (w 0x4b43a144c7859a 0x1594228883b098e 0x1b441cc8676898f 0x1eca43fc04900ca)) (q (w 0x215c12d84cf030a 0x162434888d50aba 0x1b44099848f0c86 0xd5c165839f062a) (w 0x12c443f8381070a 0x234a43fc8050a86 0x1f3436882870266 0xb2c13f8385073e))) (q (q (w 0x10c19980450702 0xd1a487c8050962 0x247e402835708a2 0x47c2ae80b11231) (w 0x16442c485a50d22 0x4b446786410c86 0x19c3cb87430516 0x169602486770da2)) (q (w 0x7bc096891d11e9 0x19c3cb87430516 0xe042d283990da2 0x21fc4878015123e) (w 0x15942a18363098e 0x217c40287730a96 0x2b423a88630836 0x164414388e686c7))))) (q (q (q (q (w 0x157413e868f0f9a 0x218c20d8543123a 0xd8c29b80ad08ea 0x169643f8906898f) (w 0x18b446a858d0d2d 0xb3417983fb10ae 0x11d420d85430b4a 0x19de19e84528b4b)) (q (w 0x131c1e685a5002a 0x217c4318363074a 0x152c2b28773100a 0xbea1b1c0ad07e6) (w 0x126c263c3831106 0xcfc28084fd0082 0x96c46545a58006 0x1b3c3d8887f8266))) (q (q (w 0x1ed443f86d29197 0x106c23a88cb11de 0x23f40dc88a490ff 0xe74461825510fe) (w 0x12442998535070a 0x140427e837f0346 0xd401882cb0662 0xb3417982e7006e)) (q (w 0x152c2b285430962 0xddc1f985a5002a 0x1ac44d487f8ac6 0x226e28083830346) (w 0x239e1ba83170071 0x22422d6c58f0b59 0x230c42084fb04f6 0x13fa448c5650a66)))) (q (q (q (w 0x1d2447e88910346 0xb2c473838100d6 0x158c258889b0662 0x95443381f30a96) (w 0x150419d83cc9123 0xcc4458489b89fa 0x22c603283830702 0x16cc473c68d0cdd)) (q (w 0x117447ec14d0a12 0x190433a848d0a3e 0xa1c2b786a10b22 0x142447385fe920f) (w 0x105c22e88e78576 0x19d4247848d0a3e 0xa12487c4750c82 0x5342d9857b0bd6))) (q (q (w 0x7cc1cc8907050b 0x1df442984750266 0x17ae0dc81e88af7 0x59c0ea490782fe) (w 0x24760d1827e9233 0x15ee19d857b1081 0xb4c0eb88bd121d 0x22443ce8841118a)) (q (w 0x1ac01788c304aa 0x124429985350092 0x13f41c181a30b06 0x7cc1cc857b0a02) (w 0x219c42e86d70266 0x22c42b2880f10a6 0xfcc2d2801510fe 0xd8c2b18377015a)))))))) (q (q (q (q (q (q (q (w 0x23522bdc4b10a96 0x13540f98399116a 0x96c12987b48b07 0x1e640f688f504ae) (w 0xdec47f806b005e 0x5fc12948918702 0xe1446948b581a6 0x150c2c1889111eb)) (q (w 0x2246099841b08ea 0x11d444888f111a5 0x13f2448c1330836 0x158c19d844d0a66) (w 0x1ac48348ff8aca 0x1e643e787b5120f 0x1e5448387ca921f 0x243c1cc85831196))) (q (q (w 0x224414582870512 0x22c42a184750836 0xfcc2d2801510fe 0x12c42a5856306ee) (w 0x224645e86748b07 0x6e4465c21b04f5 0xa2435c86bd0d76 0x1a842b7828b050e)) (q (w 0x13542ac868f0b22 0x1b4c36784750836 0x22c42a1857b0b06 0xfcc2d2801510fe) (w 0xd8c2b18377015a 0x139a2bdc4b10a96 0x13fc2a081950c9e 0x15ec24d84c909a2)))) (q (q (q (w 0x152c258887f079a 0x169447f83770a9a 0x158c05683f306c6 0xa940f787068af7) (w 0x16741cd80cb051a 0x18242b9857f0c42 0x8c16f83510c0a 0xfec1fe848b0552)) (q (w 0xe6e23a841b091e 0x1c822c1c1ef0549 0x123c1cd86098732 0x17c432184750836) (w 0x1a442c885890c4e 0x227a1cdc55b0d1e 0x219c3e9879d050e 0x38c07a81210736))) (q (q (w 0x8cc127825704da 0x6bc0248187021e 0x2740b0838104fa 0xc640b183a50142) (w 0x134c0ca8315063a 0x193c26484d10a82 0xcc416582fd05ca 0x12c4259849b09fa)) (q (w 0x152c2b283650a86 0xfcc2d283770a9a 0x68c04480050ac6 0x13ec02484c68737) (w 0x28406785411182 0x150c258821d1202 0x7bc47b81a3000a 0x15342a187950516))))) (q (q (q (q (w 0x217442c856306ee 0x1696475855c898f 0x1886067821d1201 0x97c12d86f70f62) (w 0x6e43e582870b4a 0x217423a841b098e 0xfcc2a685430962 0xe6c002856306ee)) (q (w 0x21fe10f827c898f 0x1bea44fc543116d 0x96c44f87b50c42 0x1534258841b04be) (w 0xe6c002856306ee 0x22921bbc475098e 0x19ec2d4439b84de 0x87c45244c78b9a))) (q (q (w 0x23fc1bb862190f2 0x21e623a856e86ef 0x21e244fc2cd0701 0x157434785910d42) (w 0xddc31088798836 0x1cba1bbc8ff0a86 0xa34143872b0372 0x93a1bbc3770516)) (q (w 0x96c37b87b1019e 0x23542ae825704be 0x11d4143841b11d6 0x23060b182548c43) (w 0x20f21cdc6210735 0x15621cdc39b1206 0x135420d828d11d6 0x1f4c3e7872f08ea)))) (q (q (q (w 0x14d413d839b0f96 0x15ec1bb84ff0936 0x23fc2b180ad0a86 0x158c1b1856106c6) (w 0x1eec147856e815b 0x240413e83638f42 0x226c2a080050142 0xdde27f87590fae)) (q (w 0xd8e10e821f06c5 0xe64247812b0e61 0xb9c458839b8d7e 0x190c1bb8363002a) (w 0x1a442c885890d42 0x150c3f188d50d1e 0x11cc3ac87e70a9a 0xb2c19f88ff0fba))) (q (q (w 0x1f942b184fd0662 0xfcc258854b0fae 0xdde05687eb0836 0x1e142e3829103b5) (w 0x6bc02487bb0b22 0x5841c0827d0d1e 0x65418a81630ab2 0x193c26484d109a6)) (q (w 0x150c20d837705ca 0xcfc3ac87eb0a9a 0xcc416584ff0346 0x1f5c3f2856309fa) (w 0xdde258854b015a 0x15861cc812f091d 0x541e483630a81 0x190c2b086bf1162)))))) (q (q (q (q (q (w 0x1a442c885890d42 0x1f8c21688d50d1e 0x22ec44284c90dce 0xb2c1bb87db05c6) (w 0x12c427e833f0662 0x1f5c2a585630a86 0x11cc3ac87eb0fce 0x2b43f288ff0fba)) (q (w 0x15bc148878486c7 0xe7c3dd838100ce 0xcc427d82cb04f6 0x23641bd43778fae) (w 0x190c1cd87d706ee 0xb342c885890d42 0x2354477868f0d22 0x124423985430962))) (q (q (w 0x1a9c14b856e86ef 0x35c2c487a10e62 0x221c373840d0cb2 0x105420d842d0fb6) (w 0x14d43f184d506ee 0x11cc1b1849b0a66 0x1f9c3f588ff0fba 0x2b62a580ad0fca)) (q (w 0xd8e3d082970e61 0xe0a1bbc0d50821 0x5ec3da439b921a 0x1354444456190b2) (w 0x11cc23c873a8af7 0x171e0d281d68b23 0x1e0a310c72b0e5e 0x234a327c28b050e)))) (q (q (q (w 0x1a463e187d30836 0x123c442c5570a41 0x17bc3208675054a 0x22260c184ce910f) (w 0x226e0a4821f0029 0x8ea2eac69b0ba9 0xc4c20848b184b6 0x2dc08f48bb8616)) (q (w 0x88247bc297024e 0x60426548ff844e 0x1fcc3b280149203 0x243632486469207) (w 0x19ec30d490f8bea 0x1876324861c8c37 0x1cba2c4c5890bc1 0x1a8c319428f851e))) (q (q (w 0x1fdc3b480148bc3 0x1f5c3ac80148c67 0x1efc3aa80148eb3 0x1da6177837a8eab) (w 0x114a48fc6a70add 0x22fa490c465065e 0x162c2e648bf8866 0x1cdc24088129247)) (q (w 0x120c23f8738924b 0x1a8c2ee4925924a 0x8fc2c685e4924f 0x1a4c31445e58b56) (w 0xffc494c5a70c53 0x24b635186269257 0x15741ff892f8d1e 0x169e2c485a69263))))) (q (q (q (q (w 0xa1e14382930e61 0x1d463d287510029 0x1734499c67b0d51 0x24d60ec85cd8ade) (w 0x18622c7c58f0ba1 0x96c41945d18c52 0x95249bc7db0f52 0x119416549398302)) (q (w 0x1ea420d87b89277 0x24fe4968640927b 0x16c22d5c58d0b55 0x17a60a685e90d3a) (w 0x16362c686470919 0x16d4105857f0bad 0x20a43b281608aff 0x1d962fd82ba8baf))) (q (q (w 0x161e0a685870b71 0x1cb22dcc1ab04fd 0x22f432049418512 0x11d43e1494383b2) (w 0x251e1e3840c928b 0x25260a2814904a9 0x104a4a5c1b903c5 0x14024a6c2b1056a)) (q (w 0x126c27f494f8372 0x254e351861492a3 0x255e1b789558c82 0x16a231ac69f0c69) (w 0x10c03649598c36 0xbea4adc38106f6 0x24ac08f495d8562 0x257e1ac80469257)))) (q (q (q (w 0xa4e39582930f05 0xa4c14c82910e5d 0x25860c084ce8523 0x1144b1c18103d1) (w 0x1a41c0837f05f6 0x1f741d687e892cb 0x1cc4145872a92cf 0xa3414c878492d3)) (q (w 0xadc268496992d2 0x1354260496b8562 0xa34456811e92db 0x214c2f48260915b) (w 0x17a60db827e84c3 0x25be3a687890029 0x25264a689490029 0x25c623a84790e71))) (q (q (w 0x1d1c4b9c4930e85 0x2ba4bbc47912eb 0x11e439f49798452 0x25f623c872892f7) (w 0x14ea4bfc4670211 0x7924c0c4ab0962 0x131c08f4983836e 0x1032263c29903b2)) (q (w 0x6224c2c433077a 0x19243554189828a 0xb1416484368d57 0x33c10c824e930f) (w 0x262e2c586789313 0x26363c6841b0f39 0x263e16182c70745 0xe024c8c6a30cc5))))))) (q (q (q (q (q (q (w 0x55c134499385e6 0x224428e426984d6 0x1a0e349868284d7 0x198a4cac04100f9) (w 0x1a8c33f46639226 0x244e10c827c8cff 0x20e24cbc2f10071 0xe0a4ccc7ab02ce)) (q (w 0xad422b499b85e2 0x1a3c2af499d8566 0x26861c28380933f 0x9f24d1c22704f9) (w 0x1a6c2b849a58406 0x53400085af134f 0x26ae2a2855c9353 0x15d62bb85750001))) (q (q (w 0x76a2bbc69f0d01 0x96c3f24681834a 0x15c400049ad90c6 0xc2c4ae45718ae6) (w 0x26be01a83808ae7 0x26c611f88db0abd 0x15ce1c1857306fd 0x9f24d9c1c70385)) (q (w 0x96c37f49b5813e 0x6943ce425984b2 0x96c3c249b78fa6 0x28c13e49b98f02) (w 0x52c255849e9377 0x178e2c585e2893f 0x26f60d1850509fd 0x140a4dfc33b0705)))) (q (q (q (w 0xa924e0c0410086 0x7c429049c384b6 0x162c2f949c58732 0x11dc23c87368b17) (w 0x271e2c8833b0be7 0x1b6a2c5c58b0cf1 0x96c39849c988f2 0x273610285309397)) (q (w 0x113449dc4611275 0x9ae13581d6939f 0x1cd24e8c3c708ad 0x25f64be801508f2) (w 0x11424e9c3ef0a9d 0x2f44d449d588d2 0x276623c872a93af 0x199a4edc4790e85))) (q (q (w 0x63c0f246678cf6 0x178e2f1865a93bb 0x114a332c69f0cc9 0xfa41e7469f9276) (w 0x278624984f293bf 0x183a448c89103ad 0xcec22b460f8d36 0x1e640f686d293c7)) (q (w 0x19d24f2c1cd03de 0x9743f549e7925a 0x27ae23c873093d3 0x115a4f6c2e30821) (w 0x1a4c32c49ef878a 0x27ce177838293e3 0x27d601980370825 0x10344fbc3ed0595))))) (q (q (q (q (w 0xdea4fcc35d1176 0xd6422849fb85c6 0x27fe0ad820093fb 0x95c12e82530f41) (w 0x280e17884129403 0x281616583ed08a1 0x9b2503c20304a9 0x5540fe4a0982aa)) (q (w 0x124c3f241fd83fe 0xf1422841ff8fc6 0x2246448851e9417 0x93c506c1910311) (w 0x52508c255141f 0x17ea36fc6eb0dbe 0x17ee15d8001134e 0x14f20a7c14f0029))) (q (q (w 0x86c12a49a78922 0x1e3423d878e9427 0x1276255849c942b 0x123a50bc4770f15) (w 0x192433e4a198732 0x286e10d827c8cfb 0x114a50ec3c50819 0xdda50fc465066a)) (q (w 0xfc429d4377917e 0x288e1df84511443 0xdea512c1bd04fd 0x13435d4a278676) (w 0x15fc0a64a298f02 0x27f64fe84568aff 0x93a515c21b0a81 0x23342454a2d841e)))) (q (q (q (w 0x112431a86a4945f 0xc8c2fd4a318ade 0xc5418584ce8647 0x8ac29b854e9467) (w 0x13cc13b8530946b 0x134c2a18558946f 0x123a51cc4c90a76 0x17ea51dc3ff127e)) (q (w 0x157a51ec3af074e 0x232626a842d1192 0x14fa51fc2ef0825 0x27740f44a41815a) (w 0x16142f6861293bb 0x1e0a195c0010656 0x143427e4a438436 0x191a523c331148b))) (q (q (w 0x28642bd86478cfa 0x1e1435c83990266 0x19f6197888e8af7 0x1e0a524c12d0e55) (w 0x25541b54a4b8206 0xe3c28d4a4d891e 0x29461c5848e949f 0x14ea529c18f0311)) (q (w 0x295e27a8a558a96 0xffc2b786ab0c59 0x1a96352856e8d57 0x29660bc826504a5) (w 0x1b82301c6030575 0x296e072812101ee 0x12f42b789330cb5 0x1b82499c79909aa)))))) (q (q (q (q (q (w 0x23b42af4a5d81ae 0x1e543cc84d5097a 0x177646885dc94bf 0x1cac081827f0f05) (w 0x1e3c2a5853b09ee 0x1a84468848889ef 0x18b6324862c91a3 0x1aae06382970d55)) (q (w 0x13da530c1bd1135 0xcfc00a44f788ae 0x102c20682f9013e 0x13de52b84f694c7) (w 0x135446a88b30a35 0x179a459c7950f32 0x8f435685e78bf2 0xd42064a578ade))) (q (q (w 0x4c45174a658816 0xdfc018837a94cf 0x29ae016838294d3 0x22ca536ca0305e2) (w 0x2952459c799071e 0xbe42054a6f8936 0x29a417d4a7194ca 0xe3c28f42fb86f6)) (q (w 0x10453081be94e7 0x93c019818894eb 0x14341654a77849a 0x1e4c3c484f714f3) (w 0x146c4f383fa89ef 0x296a4f3c38f05aa 0xff424782570162 0x1a5431586450abe)))) (q (q (q (w 0x296e28d86790cf6 0x279c3c582fb070a 0xfac1f2878d131a 0x135428682cb0776) (w 0x1e243c987990f3a 0x1e5427b83a50a0a 0x151c4774a7b88e6 0x194434482cd0932)) (q (w 0x1804032863f0702 0xe641ca82bb0d72 0x1d2c3c38385072e 0x296c3cc87950f22) (w 0x279c3c5833f002a 0x1e643ce898d09aa 0x141427485230e9a 0xf0c1ea8473074a))) (q (q (w 0xeec3c683e507d6 0x1e4c3c4835b0596 0x23be53d879509ee 0x23bc3c783bf14f1) (w 0x23be3c9878909ee 0x1a2248ac9150add 0xaec2a386010c7e 0x135425e49e7872a)) (q (w 0x29ee0cb825294b7 0x29f6321862907f9 0x95253fc0a1049d 0xd842294a81806a) (w 0x2a0e1df82cb06b6 0xaea542c17b0995 0x298411045ff8bfe 0x1e4c53c4a8782f6))))) (q (q (q (q (w 0xcfc17b4a898f12 0x13242658037002a 0x5540e484e70a06 0x84417981869517) (w 0x139c0b084c90996 0x132c1798a86951b 0x2a1e0ab849b0992 0x1324265803705ed)) (q (w 0x2a4617984d0951f 0x2a4e19f801502fa 0x4243208121091d 0x189c1bf86a3070a) (w 0xb3417983fb14ea 0x140c543819509a2 0x126c5468a930936 0x19ec31583fa8c4f))) (q (q (w 0x146c2688679059a 0x2a3c26984e7032a 0x1c1c313878b071e 0x1e344c6853d1516) (w 0xeec1f583e907ce 0x1e4c3a68a890786 0x13dc1d285050f12 0x11cc3cc88ef0936)) (q (w 0x132448484d08c4f 0x189c541878e8cf3 0x13de3c984f70f12 0x10f2313c2cd081d) (w 0x23be205841301ae 0x14ea300c6010575 0x235425e85430922 0x1a8c349868f0cb2)))) (q (q (q (w 0x196626a86a10d4e 0x13a43c48a611481 0x1a4c149856e8d27 0x196e32d867b0d52) (w 0xdec1c1839d1151 0x124432d84bd059a 0xcc4536850109fa 0x1e4c3c482cb09ee)) (q (w 0x19b4284467b88e6 0x19342a1869b1166 0x1e1c24884990a76 0x13a429187910e96) (w 0x123c14d87848a13 0x1954351856f0c82 0x135432c84bd14be 0x1e641c784730f2a))) (q (q (w 0x190446787848537 0x1e04395829711d2 0x142414d82cd11de 0x1e2c538838f082a) (w 0xb2c1a484730cf6 0x1e7426a87930f12 0x273a32ac7950f32 0xe742bd4659866a)) (q (w 0x1e543c4833105f6 0xb54284829a8af7 0x1e544c6857b0f16 0x1e3c3ce87990692) (w 0x1e2432c8a150f1a 0x19643c786550f26 0xa6e3c987890596 0x15ba284c8c70ab1))))))))) (q (q (q (q (q (q (q (q (w 0x255c247457b91a2 0x18de32486368cab 0x1e6232cc0c70479 0x24cc3ca467b916e) (w 0x19ee33d87948d27 0x193e327821b1189 0x1cac3c2812d145d 0x1a9e22c856a8d43)) (q (w 0x1e144c6864f0d42 0xd0a327c4f70a7e 0x22ce27f84fd008a 0x193e14d854b0c9d) (w 0x23163ca8a5b0f31 0x1e144dc825f14b9 0x231432d850091a3 0x102c53282cd14c6))) (q (q (w 0x13dc3c4874d14e2 0x12443ce853f0c9e 0x193e14d854b0a76 0x152c32783ed0ad5) (w 0x1e3a14dc29b09ee 0xa6c50b847313c6 0x11ce16a836a8537 0x1562327c2d510e9)) (q (w 0x2a3c4c6865b89a6 0x102a462c79d0f12 0x29bc14d490985de 0x26c08787069267) (w 0x1a3c46282f5002a 0xb3443a86150d46 0x1e243c9874d0cf2 0x14ec2a1878b0f32)))) (q (q (q (w 0xb2c1ac83310a82 0xc843c487931266 0x254424d84fd008a 0x127a14dc4f70536) (w 0x26c4bc449f856e 0x12760a5849c8c2b 0x61a112c1490449 0x5140c64187828a)) (q (w 0xf3615a83cc831b 0x12822a7c4b10a9d 0xac417b44a18296 0x88e0a4822285ef) (w 0x6fa1e8c2b507a1 0x51c0e141bf828e 0x7060a381c08387 0xf3a1a1c2b30685))) (q (q (w 0xad41e943cf856a 0x62e0a2818a87a7 0x88217cc2b105f1 0x51c0e242218292) (w 0xd1e1598346838b 0xd12288c4af0a21 0xacc48543458566 0x139625684e48d47)) (q (w 0x139a271c4ad09c5 0x52447f44e7895a 0x231615a89de8e9b 0x26ca47fc4b113a5) (w 0x12c451a490b828e 0x137625284dc9267 0xb822a3c4a90a8d 0xaac19642e18552))))) (q (q (q (q (w 0xca61558328865b 0x137a0d4c13f0351 0x12a42a444df894a 0x82e0a0820a8a93) (w 0x5b2104c1410411 0x129c285416d827a 0xede15683b68a17 0x69a1dac2ad0769)) (q (w 0x4f40b841a7827e 0x5be09e816e82e3 0xb7216fc2a905bd 0x50c24b42dd8552) (w 0x12560a18494892f 0x23da24cc1430931 0x3444c248f788f2 0x25e60698a5892af))) (q (q (w 0x982458c2891161 0x25344fc42618efa 0x26ce12f8a00930b 0x1882195c2ab0655) (w 0x3c4b246218522 0x274e09f89a892cb 0xc8a4efc4751475 0x11dc52643238556)) (q (w 0x28061568a3c93f3 0x22c0c5810001 0x15e400045858b0a 0x62be80008af3) (w 0x5322bec5af0299 0x16cc0a645af8b62 0x5362da814c8b63 0x15ba15dc5fd0575)))) (q (q (q (w 0x1aa42b745b38d5a 0x167e324859e8adf 0x19322d0c5f90b41 0x1a6c30245b58d36) (w 0x16ee34d85ba8bf3 0x16ba2e0c69b0b81 0x1a7415d45af8d3a 0x15e634685788577)) (q (w 0x17fa2d8c68d0b61 0x19cc00045fd8d1a 0x536339814c8003 0x182a2cbc63f0b2d) (w 0x18fc31145ff8c7e 0x182e31f863a8c0b 0x18022c0c63f0b01 0x17b42cc46018c7e))) (q (q (w 0x176e2f685da8b33 0x522c2c5ed0b09 0x54c00a4145828a 0x52e0a5801482a7) (w 0x5209dc13b0029 0x52400a4147828e 0x5460a880148293 0x522f6c75d0029)) (q (w 0x1ca400a46238ed6 0x18fe3b780148c77 0x52324c77b0029 0x1c1400a464d8eee) (w 0x1a363bf80148ce7 0x5234dc7730029 0x1c0b040158d6e 0x360068160800f)))))) (q (q (q (q (q (w 0x582008c01102c1 0xabc24b41618ebe 0x12561578494892f 0x125a24cc2af0931) (w 0x128c24a44978946 0x12662518498892b 0x128224ec2b70939 0xfa449944a18956)) (q (w 0x52e15b814a8d3b 0x17b209dc75b0275 0x1fec31145ed854e 0x5863fe81608c47) (w 0x18ea354c35f0a21 0x200431f463b8e6a 0x192640686488c7f 0x19ca326c8090c99))) (q (q (w 0x204434646738e22 0x1a6e402869a8d1b 0x259200ac6c30029 0x120435546ad8006) (w 0x1a464a286908d57 0x88235bc2cd06f5 0xc9c2394705830a 0x1ca6122874c88e7)) (q (w 0x1d7600680070291 0x284226cc4d91129 0x17ba3afc0050142 0x16042ec476b91d2) (w 0x1dbe0b182528bb3 0x1dce2ae892f07f9 0x15023bbc3e71441 0x292a3bdc53d07d2)))) (q (q (q (w 0x10c1a3477f84fa 0x20061c0837b0ffb 0x702497c0a30799 0x1dac15241c18082) (w 0xa94457855e9267 0x25162c28624915f 0x269a4b2c163099d 0xe9422849a78406)) (q (w 0x114250bc3fd142b 0x2ec3b94a21877e 0x28d633c87948ee7 0xc8a3b9c25d0ee5) (w 0x137251dc2d7059e 0x25ba26ec5af0cbe 0xcec229465f8086 0x29061908452947b))) (q (q (w 0x28d2525c3b908a1 0x28d63c982cd05aa 0x29362c2860d05bd 0x162e152858b0a41) (w 0x4223afc0a30ebd 0xc420940ed81da 0x2976193844894b3 0xb543ca849b1469)) (q (w 0x28d614d83a507f6 0x297e301808d0b09 0xb82518c3271461 0xe3c2bd4a63803e) (w 0x11ac23682ca94df 0x2a0e2c3867094eb 0xdb41b5860714c5 0x2a1e21484850576))))) (q (q (q (q (w 0x1232544c3eb0215 0x1caa545c38f1492 0x10a444a4a8d919e 0x117422d8a8d1527) (w 0x24341c787851516 0x1e1c3a5879d11be 0xe942054a8b8f22 0x112454ac2cd151b)) (q (w 0x2841e84a9790ea 0x1e6254cc4110816 0x29243c24a8b9516 0x233454dc48d1493) (w 0x2a7e3cc838f153b 0x298e1b68a6306d5 0x432550c49b09f9 0x29242474aa388b2))) (q (q (w 0x152c1dd853a954b 0x2aa62a38558954f 0x14f2555c0d70821 0x2abe1088aad8a9a) (w 0xdaa558c53311dd 0x1612559c351069a 0x117a55ac36f0036 0x2ad255bc5fd0c72)) (q (w 0xb3c1fd83ff0762 0x117c31c863d0bfa 0x1a142698aa88c73 0x1e5424b85b50992) (w 0x45c39546858922 0xedc55a86249573 0x2aee1fd83ff0122 0x2aea55ec35b0689)))) (q (q (q (w 0x1e1255fc38b059e 0x18e41aa851f0546 0xe3c3a587870f22 0x1e1c3c886389583) (w 0x2ae450b46398e96 0x18e422c834d06da 0x187448f86290f1e 0xe3c46f890d091e)) (q (w 0x95c07d86e0942f 0xff42af80b101ca 0xe94269831d0632 0xb3451a8a390992) (w 0x285c3cd8abb0936 0x22ac314874b0f0e 0x123c090861d123e 0x1e641c788df121a))) (q (q (w 0x2a2c3ce878d131a 0x2ae429283fc81cb 0xd541a6836d09da 0x18a456085a50c72) (w 0x18743528665123e 0x2434247856f1316 0x13b231cc38f11be 0x2adc1aa834d0d0a)) (q (w 0x2aec16687870f22 0x3943cb8639157e 0x18a43a587870f2a 0x1a94332891f1156) (w 0x1e641c788df0c3a 0x2a2c3ce878d131a 0xfec2928aba81cb 0x12cc16a88d50d26))))))) (q (q (q (q (q (q (w 0x1e743a5878701ca 0xe3c4c6878d1516 0x187448f88ab0c52 0xdb2072c79911be) (w 0xf641fe8ab91482 0x1874486848f01ca 0xe3c48f88df0c52 0x1e3c3c6898d0f32)) (q (w 0xed2072c4591516 0x25e296852b012e 0x2a921dac32d06d5 0x237c4868799071e) (w 0x1e445208a868a4b 0x108c1f984590f0e 0x16da31cc8df0c3a 0xd3453186858bfe))) (q (q (w 0xfcc3a587910c72 0x237c30e84850852 0x1e3c072879d0a4a 0xd5447346399516) (w 0x28d626a851b142f 0x1e1c3c884e90f32 0xb342084a398f3a 0xd541a684ec950f)) (q (w 0x1e5c2498895154b 0x19944c586391472 0x1e1c3c886a50ade 0x121421184290e96) (w 0x282c3cd879d0a4a 0x2a2c3c7845901ca 0x1496234870681cb 0x102a31cc5870cc1)))) (q (q (q (w 0x24ec228466185d2 0x22e418c840a9473 0x432545c29b05d2 0x39454f4ab988d2) (w 0x2a7e22c845081cb 0x114a55dc32108ad 0x11642294abf8682 0x8ac2a74ac18642)) (q (w 0x2b1630a80f89587 0x41600085a30209 0x168e268830f0995 0x9fa563c5650a75) (w 0x29f42454ac9808a 0x2b2e282856a94fb 0x126c55083591165 0x2b3e17a8410959b))) (q (q (w 0x8f2568c2eb0821 0x85429e4ad38406 0x17bc1524ad58a9a 0x354068896e95af) (w 0x2b6e05380a495b3 0x2b761a1800b0799 0x2a6256fc2d507f5 0x114a570c2c305d2)) (q (w 0x86c1264ae3868a 0x2b9e2c3868a95cb 0x2ba623384630595 0x183e1da860f0ec9) (w 0xe3c2c6c58d11bd 0x2bb601b818695d7 0x1322577ca150a61 0x892576c4cb15da))))) (q (q (q (q (w 0x2bc612a8253044e 0x1002351c3e50d45 0x2b3a579c3b1017e 0xd7443e4af581b6) (w 0xcd4522487d87da 0x2bde2de816e948b 0x2be609380b913bd 0xed402a85850c25)) (q (w 0xed616a8af306de 0x2bee2be85c1034d 0x2bf648f86830a55 0x17ea57fc4d30991) (w 0x952580c3a90762 0xf407d4b038432 0x2c1e090810c960b 0x150256fc3ad15bd))) (q (q (w 0x9d42794b098796 0x2c36323848c9617 0x2a5e4a985e1152d 0xd861b0835b0899) (w 0xb2a334c90d0cd1 0x24bc29e4b0f86ba 0xc8435b492f8a76 0x17841fd84490d6f)) (q (w 0x49c3954b11925a 0x2c5617784c89627 0x1ada58bc3e51185 0x12241fd8449070a) (w 0x237c320862d0c6e 0xeb4072878b11d2 0x2c6619882ca8d6f 0xcac30682b905bd)))) (q (q (q (w 0x1124011808d0b0a 0x6fa195c3fd07f6 0x255c4b74b1b8392 0x16bc2e949578596) (w 0x237420841f583ea 0x1841c145d385e2 0x194030896e91bb 0x2c7e01688a8963b)) (q (w 0x41a590c5490a55 0x27444b74b23826a 0x1e04103858493a3 0xe9406b860d0a62) (w 0x94205841105ba 0x12f425f82cd0602 0x2c963c6874b0f0e 0xe02292c52508a5))) (q (q (w 0xbbc3b485d30cbe 0xd401580f88cbf 0x26ec22b4b2792ba 0x2cae57484529653) (w 0x104c058811f0e55 0x16b42f08449074a 0x2c4c245864b0c82 0xcc402488bf0dc2)) (q (w 0xbbc3b483810642 0x3943c587930f12 0x8c16f4b13882a 0x1042596c3fd07f6) (w 0x2424177865f0142 0xcae1d6832a8cbf 0x2cbe16182e31531 0xcfc281804106fd)))))) (q (q (q (q (q (w 0x2c5e1f68b169663 0x1492599cae90e0d 0x2c4c32f45258676 0x263a589c0e50f16) (w 0x242454c83bd163a 0x2c408f4b3585de 0xb2c1de872b147e 0x1e4c3c4839d163a)) (q (w 0x1a742b54b378092 0x26e412784131673 0x1434152825711a2 0x1e1459b83a310de) (w 0x192c2fb85ad1492 0x105443e83130912 0x1e743c98789166a 0x3943c582ef0f32))) (q (q (w 0x2cee3c78b13070a 0x10b42088ad90dc1 0xcfc2bd8ad9882a 0x2c4c1c28b3b13e6) (w 0x1e74072878b05de 0x255c370457b8f1e 0x10542168b2f0ba6 0x2cc45238a490916)) (q (w 0x3943c587930f12 0x255e46f890d093e 0x24344ab83851535 0x15ee3ce857b11be) (w 0x255e59885d312dd 0x22ec1cf8b1f0a01 0x1e2451e893b0ace 0xcec3b489f30f26)))) (q (q (q (w 0x2a6e2bd80e50f16 0xcec5988a6913a1 0x146c5248b0c93a3 0x14143ca879909aa) (w 0x127c27e89d1070a 0x1e742bd833b1536 0x122a2bdc0e50f16 0xeb458886411492)) (q (w 0x28f24e8c0e50f16 0xcec1bd82e51666 0x1e4c3c489d10f1e 0x1e34072878b0f36) (w 0xcac292878e93a3 0x1224320892d0bc2 0x1d2c27484b3070a 0x2744072878b0f0e))) (q (q (w 0x28f2195c78d0f36 0x1e3c19d84fd0ace 0x2634195849f0d6e 0x3943c5857b0f1a) (w 0x36451f432b8f36 0xb2c4b781870772 0xc64197833d005e 0x1e2432f87690702)) (q (w 0x14960ca82ef0f26 0x197c2bdc3190cf1 0xbbc58a87930bc3 0x1adc18a86788d6f) (w 0x1ade3c982ef162a 0x1a82463c8c70915 0x3943c586b7131a 0x1ade19587890942))))) (q (q (q (q (w 0xaec012860705b9 0xe5c1ca8545097e 0x1e64349867b09aa 0x1e5407287870f22) (w 0x104a4e8c91f13e2 0x151444a4a49874a 0x19ec1cb83951537 0x1d2c3c387910f32)) (q (w 0x19044e884888cf7 0xaec30349d191d2 0x1e6426a8b24961b 0x1a0c4f8879501ca) (w 0x10b43708415123e 0x12224e8c3f313a2 0x19044e8898d0cf6 0x1adc3ca849311d2))) (q (q (w 0x1e6c3ce832b0f2e 0x1ade161846e8657 0xb724e8c3951129 0x2c4601286858d0a) (w 0xdfa589c0c7023d 0xf0c1654b1f8642 0xbcc172896f0536 0x25ba14dc7930f12)) (q (w 0x248416543c385ce 0x2cce1ac89f6964b 0xf2418a831912ad 0x126c54588b90cf2) (w 0x14fa4abc2ef0f26 0x1cac2a581031486 0xbbc484831311de 0xb1c14d86789487)))) (q (q (q (w 0xa6e24d87930586 0xb2a545c4d3099d 0x282a59dc93b1442 0xdfa59ec2e31276) (w 0x3642064b3f867e 0xe1454e4b418792 0x1e2c20a898d0cbe 0xcc44474b4381ca)) (q (w 0x47c0b5805c911f 0xb3439587810982 0x103420580b101ae 0x112458e8b1e82d7) (w 0x16640b583a50792 0xe641ca86b90c06 0x1e4454e8385090e 0x108c3ca84d50f0e))) (q (q (w 0x18dc2d587990852 0x1b8448f89f111be 0x1e2c20a898d085a 0x21aa0b5cb4301ca) (w 0x16663c98789167a 0x26342cc816b0f1d 0x1e2c35084150f3a 0xdea0b5c32b01ca)) (q (w 0x14cc58a432b8662 0xf2420645999212 0x1da43fe83808d43 0x80c29847fd85de) (w 0x2cf63008688953b 0x146c5a1c647091d 0x2d1e18284bc968b 0x5ac5a4c4591479)))))))) (q (q (q (q (q (q (q (w 0x2a425a5c0e50f16 0xf2c2284b4d830a 0x61417984ce969f 0x2d4e1cf886e96a3) (w 0x28fc5aac3e507a1 0xe04021896f005a 0x2d5e17787690cbe 0x43c08680ef0879)) (q (w 0x2cd458e8313131e 0x2d5c177833f0706 0x13d627a856a81df 0xc4c1cd867907de) (w 0xe0c22c87930f12 0xfa427a4b5985de 0x2cbc5328a990cf2 0x2d5c3c9838316b2))) (q (q (w 0x1e2c0b5845905de 0xf4453644f581ca 0x13d458e8375131e 0x1c1c5ab80ef12de) (w 0x3943c5816b08b2 0x1e0410c877e81df 0x13d608188f70f06 0x1caa3c1c5430ad5)) (q (w 0x22fc02486e109ea 0x1da432f83810662 0x1e2c17787930f12 0x284484496f81ca) (w 0x1b2536c2ef0822 0x29b41898b59166e 0x3bc002800b12de 0x1e340b5864b0b5a)))) (q (q (q (w 0x3be3c780e50f16 0x22fc37088e109e9 0x2d5c19880490e56 0xe143b4865f0702) (w 0x1e4c3c480ef091e 0x3943c5878d05de 0xe142f040ef8f1e 0x13244748641091e)) (q (w 0x1e4c3c480ef0942 0x1e34072878b05de 0x13d609a810a81df 0x19ec3ce45e1814e) (w 0x19ee4748641091e 0x2b62077c79b01de 0x2cd41c1879d067e 0x197e20a82ef0cbe))) (q (q (w 0x1e7424284291469 0x1e543cc88e90cea 0x1e1c3c884e90cbe 0x1e2c0b5878f08b6) (w 0x2b8433c465f81ca 0x238620a879305de 0x1e5424986930f39 0x13545468b2092df)) (q (w 0x1a2416e8025097e 0xc043b286010bf2 0x1e443cc896f059a 0x5ac22d845d0f0e) (w 0x124c20a80e50f1a 0x247c4f886a50aee 0x1e5c25088e10f2a 0x1e243c680ef0cbe))))) (q (q (q (q (w 0x1e3c3cd80e50f16 0x15ee2bd84c881df 0x2cb2284c509091d 0x297a32fc7650bf2) (w 0xff41fd83970046 0x237c320862d091e 0x1e1c3c8879911d2 0x5ac22d845d0e96)) (q (w 0x1e3c3cd80ef075a 0x123c1cb865e91c3 0x23a446f86410c5a 0x3943c387910f32) (w 0xfcc4c688e08cbf 0xee459240ef81de 0xc543c9878908a2 0x128458a84d10a4a))) (q (q (w 0x11643c482ef1696 0x3943c580ef02d6 0x23865a580ee8a4b 0x5ac4b7c4591429) (w 0x151432d4a5f81de 0xd44166865f0992 0x1a3c316848f07f6 0x1e7447488df0c82)) (q (w 0x1e34259816b14be 0x23843c484a10a4a 0x1496292898d0f36 0x1e2a32dc79b0cf6) (w 0xb2a33dc0e51692 0x19dc56c48e186be 0x1e5c2498693059a 0x11643ce898d0cf6)))) (q (q (q (w 0x3bc072878b0f36 0x5ac32d85250f2a 0xd7c1ad876881df 0x2d4c28f45258ad6) (w 0x15ac1dd85050596 0x123c322898b1486 0x1e2429287fd070a 0x5ac3c784590f26)) (q (w 0x1e2c07789570f32 0x2ac433c452581ca 0xc4c18a85988cb7 0x152c32d82c10ffa) (w 0x255c17787930a4a 0x1496072878b01de 0x123c2af85190549 0x23a448688ab0bde))) (q (q (w 0x26e42ccc8df123e 0x1e643c2879d0a4a 0x295c101877e8a4b 0x234406b872b0f02) (w 0x10b420886e10162 0x1e2c1778525082a 0x14963ce878f01ca 0xa6c27b833f1541)) (q (w 0x126c056892f0586 0x144c276429b89d2 0x16d434484971552 0x123c1cb87650c02) (w 0x110448688ab0cca 0x197c46f891f0d4a 0x1e344c6829b0f2e 0x1e1c3c884b30a4a)))))) (q (q (q (q (q (w 0x3bc29180e50f16 0x5ac3c7845b08ba 0x2aa214dc7990f3a 0xe5c300868911d6) (w 0x2a4a27bc8cd091e 0x135427b845b08ba 0x1e743cc829b0f2a 0x1e443c7845d08b6)) (q (w 0x148c0b5874b0f0e 0x1164505429b81de 0x13de14d80ef02d6 0x286435c8b4f1639) (w 0xb2c1728381119a 0x11643c987891242 0x1e2c14d80ef02d6 0x5ac22c8a2101ca))) (q (q (w 0x23d414d80ef0f32 0x1482292c4f7131a 0xe6450c86478c8e 0x197e35c886f0cb7) (w 0x220c1c0833d0785 0x2c7433e82cb073e 0x1e4c3c483bf0796 0x1e6426a865f08a2)) (q (w 0x3bc0b584590f3a 0x1e54072878b0536 0x39627b898d0a4a 0x42a077c3ad07f9) (w 0xeb41fd429b8156 0x1c1c0908aa28787 0x9f2072c0e502d6 0xb8c205416b9136)))) (q (q (q (w 0x176c30144f7878a 0x17562ea820a8a4b 0x14822edc8c508a1 0x126c33c465f89a6) (w 0xcc05081448cf7 0x1a2617884108cfb 0x221a349c1bb0a01 0x97c3dc46b991d2)) (q (w 0x105416686548dc3 0x195623b840d0826 0xe6a3a5c49b0a05 0x280c178841107ca) (w 0x1e0607f85848eff 0x229a3c4c1010b01 0x343a8478f8662 0x1e4600387af0022))) (q (q (w 0xfbe1f783e50a75 0x79a3c9c4fb04fd 0x6e413f479580c6 0x1e6624d83ee8f2f) (w 0xf32462c0690705 0x62c0f448d187ca 0x40c3d548eb93ba 0x24fc46748f58f3e)) (q (w 0x79c48581e8919f 0x24ae05c892a9217 0x267a4abc1770995 0xd5c1a3498d925a) (w 0x288657385469373 0x140c27f835b0685 0x297e4aa836c9487 0x10e621c82c30875))))) (q (q (q (q (w 0x1e4221dcb3d1551 0xa3446f47918f5e 0x2ac603381e69527 0x22be0f784d5115d) (w 0x23b62af88ed0981 0x2b6603280610ea1 0xb2a590c17703c5 0x22ec4704b2f85ca)) (q (w 0x114a59aca2709fa 0xee422b4b3790fa 0x25c42c887350596 0x21f42284b3d92f6) (w 0x17cc59e83730816 0x1cd44bd82cb0772 0xe741cf859112e2 0x25ec4e74b3d8be6))) (q (q (w 0x25c44fd87350b22 0x2c924fdcb3d0be6 0x1841be8b2585c6 0x2cf42f9873512f6) (w 0x25c42c889fb0772 0xbc4032837c9697 0x16441e389fa96a7 0x2d2c4be49fb92e2)) (q (w 0x17cc4b88b5313f6 0x1941c049fb967a 0x11a43804b4b85e2 0x2d5e2c8845116a7) (w 0x2d5c1e38b4b12f9 0x164419e8b3d12e2 0x292a4fdc9fb0be6 0x27c425f4a4b9276)))) (q (q (q (w 0xdec43e844e967b 0xd7c5984b59867a 0xbc4171897d0596 0x17cc27e897112f6) (w 0x21f42054b5b938e 0x273a5aec8c3144e 0x25f25aecb5d05c6 0x2cd41c1802d0082)) (q (w 0xee424f850316b6 0x271c5ae83c7078a 0x16442f9897112f6 0x2d6e1158222966b) (w 0x2d762c88b5308a5 0x16c619485b10c21 0x135427986630a41 0x79c3a481a303d6))) (q (q (w 0x22ec3a2867d03d2 0x276c0358381070a 0x12cc59a83c512ee 0xf1c19e897d0642) (w 0x25ec1dc82cb05c6 0x17cc5ae832f0e6a 0x22ba331c9710b22 0x1d244f5825f085a)) (q (w 0x198c4ec856d0e8a 0xb8c1bb89c9025e 0xcbc19e82cb12fa 0x25ec1e383b916ba) (w 0x27ec35985f312e2 0x1642331c7350b22 0x16445a9866308a2 0x271c250857a8cc7))))))) (q (q (q (q (q (w 0x1d04177873512f6 0x25c41e285f30cc6 0x2cdc3b448bb8b22 0x17cc4b8897b1176) (w 0x164433187410e6a 0x19f42d148bb96ae 0xcbc19e84a10596 0x22ec2088b5d138e)) (q (w 0x25ec5ab83c50772 0x1d0417787350b22 0x16464b885f30cc6 0x17ce205867d0821) (w 0x1642331c5e30985 0x924141459188f2 0x25c65aa84109177 0x2c3a4bbc09f0291))) (q (q (w 0x25ee22b845307ce 0x5540e1497d8616 0x14ec1158220938f 0x26e41c049c98a82) (w 0xe0435184109373 0x103418682f88d47 0xf142a049d98826 0x14ec115854093b7)) (q (w 0x8842a0422b878a 0x2c2a115c3c50456 0x27f450249eb8642 0x28160c0825293f7) (w 0x2c2e0a3814503d1 0xdfc177804511d5 0x6540c34b0f8702 0x10420c3c4c909a2)))) (q (q (q (w 0x2cd61788a0307ca 0x2c6e2818b1b09f9 0x1d5259bc319099d 0xbbc2684b53840a) (w 0xe0c4be837e96af 0x2d7617482ca92fb 0x14c25afc2ef030d 0x8941274b61874a)) (q (w 0x2bc40c481570322 0x2d960b489a896c7 0x15f25b3c1f10d79 0x2c3416e45c18b82) (w 0x15dc2974b0d8552 0x2da62c781d48a5f 0x21125b5c2050475 0x2db625584ad162a))) (q (q (w 0xbbc4f986a3147d 0xabc25189a88d47 0x2dc617784ce96df 0x130c27986650cad) (w 0x2a1e20a8a8696e7 0x2dd6017803109a1 0x104c20682e913f5 0xba420849fb929a)) (q (w 0x2de621e840c96ef 0x13425bdc46908a5 0x286c1e74b7d806a 0x2dfe22b845307ce) (w 0x114a5c0c33d12f9 0x2e0e22b83cf07ce 0x25dc13e4b85867a 0x2e26050853e970f))))) (q (q (q (w 0x14b2503c163140d 0xd6c2814b8b8926 0x7bc1354b8d89fe 0x14402c86b284d7) (w 0x1cdc02686c480a3 0xe4c2904b8f80a2 0x2d161c78b449723 0x123a5c9c05911c5)) (q (w 0xff252fc38f14be 0x4ac35f4b95818e 0xe3c1b64b978e62 0x1f6402c87309733) (w 0x13040e988e89737 0xb544a9888b06de 0x69c2c085c483a7 0xa3e147872c973b))) (q (q (w 0x25025cfc1b104fd 0x18ea1b1c363051a 0x250639f8007001a 0x25025d0c1c704fd) (w 0x16e44a0c73f0022 0x98c4b482870e5e 0x1d625d1c36304ca 0x6dc0038ba58022)) (q (w 0x2e9e13f87e10356 0x25a41b1826304ca 0xa1c5d1828d0f76 0x1c0068ba49747) (w 0x90c1334ba58fc2 0xe25d4c191044e 0xbab85e6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(40,79170139185167),(75,916177787583101432530488442964),(86,134706483552362),(114,95663820357678),(118,8117544761522809675927),(119,103367400751576146292432918),(130,3320711202731244797958),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,26911473698),(167,873791246241448070),(168,873793445264703622),(169,873797843311214726),(176,107214464712872),(181,1094481374629412998),(182,1324087980348203014),(183,1324114368627269638),(184,1324114369164140550),(195,8523413684433464967302),(196,1035923583082487942),(197,1035927981128999046),(198,1035927981531652230),(211,163831125229611),(212,163834346553387),(223,837765199746654346),(224,1053937981860438159),(225,1053944578930204810),(226,1053944579064422538),(233,1022569908321486752808484593711),(250,4132521059414798778384),(254,11879694480),(255,1053968764360220736),(260,1378133375436873746),(261,1378164162030886930),(272,837769598330101906),(273,1089971177462849682),(274,1089973376486105234),(277,73450582456316567458594962),(300,83567246254135),(304,65974523314200),(308,12416630936),(309,279807093712841072510299881486),(322,6711361570),(323,516155),(327,102266795712542),(328,12483674175),(329,102266258841646),(333,990909026748571801),(349,14499591248083033849922),(366,12027664488512367419398),(367,12027736546106405347334),(368,12027736550504451858438),(379,963883583378350214),(380,1035941177416278150),(381,69521130771167260737863874),(401,2028466290842674116885172300431366),(404,1486237360290627659),(405,1058460275534569670),(406,1486246157188956235),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(432,130306826453197),(433,1491007),(443,68916704736828746720551047),(461,68916778559838786648817806),(474,255945292832306852942358054504686526229012144997023775),(475,12470512453668838203410),(481,103367400751576146292432966),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(503,133605831155925),(540,14564376728),(541,62476170255734852596722090179832643650),(568,12323406939214498578502),(569,826976288808761382545797021775),(586,194620672491619),(587,194621209362531),(588,194621209395299),(590,15705358563),(591,16242229475),(592,133056612294850),(611,232747236229651964539936358414),(620,299613227610306595872917962786),(622,4132543606553617956898),(623,1621361843598311496),(625,15638249672),(626,15638249640),(627,15638003880),(634,990878239953158289),(635,8966104026902922125513),(644,36574286156393677350109216),(645,200118633341004),(648,130307833036972),(658,11326751267404990971970),(663,1878064824006098994),(675,204517015437396),(676,204517216788564),(679,134706416484532),(688,761200153763561526),(695,28454928446),(696,1751936541212688390),(697,8486466158039661658246),(698,1769950939722170374),(699,3416435),(700,1787965338231652358),(701,1040456873416532166),(702,26039058466),(703,4206308040657774854162),(704,1823994135250616326),(705,96718234826099056733184032),(706,1842008533760098310),(707,27448344610),(708,3449143),(709,279805883901577742343670726688),(710,423388947876921376),(711,3547439),(712,95),(715,3318031),(716,299615645129850378162666930208),(719,3514649),(720,3547417),(721,127008761258150),(722,4464634535077439062072),(723,2547999),(725,3514655),(726,3547423),(727,26374602786),(728,3689754181594428039202),(729,28991799358),(730,3187043),(731,27112800290),(732,12550791341),(733,3186983),(736,20066369570),(739,91277847263391892245962766),(742,20334755902),(744,2810191),(745,972895730972352647),(746,1751962931102638098),(747,963869287847886934),(748,1382641371768307718),(749,9039994588188481601682),(750,2892087),(752,990878239953150097),(753,2941239),(754,10588710352276196474902),(755,3547447),(756,12550791307),(757,1058448728514674830),(758,80273610948675),(761,7969961822627082592394),(763,3547457),(764,3187015),(765,247613398103517356855681761286),(766,14647165200672710262850),(767,3318087),(768,14942313105852063088706),(769,15052993570294320398402),(770,3318099),(772,10469646353),(773,3318109),(775,3724368744495445259213762556098501381221564482),(778,116560246309013),(781,3481935),(782,3514703),(784,91280762353385084899541006),(785,80273610948709),(787,972895731106103367),(788,3449175),(790,3514711),(793,981864992377716826),(794,3416411),(795,3514715),(796,24227119138),(797,80273610948638),(799,1035908187906162790),(803,1589832797848731696),(804,1089951383434608754),(806,80273610948720),(807,12322934004626561294410),(810,64987511112381206024683534),(812,93694961032856553415655455),(813,34155991750267352478122001),(815,1657452763560935472),(816,1040450275608510665),(817,1400676115538296870),(818,3416427),(819,3481963),(820,2974049),(825,85771705991302),(827,120960977592459),(828,1040456873416392902),(829,8966176092744169619654),(830,950366185211486346),(831,3383667),(832,91277847263391892178780174),(833,3449203),(834,30226318681666765529038854),(836,972895730904776839),(838,80273610948728),(840,7896044177063005339680),(841,1062978718233125003),(845,1053922586415644778),(846,16443400371),(847,1026941125121343682),(848,1094493471136465043),(849,8523422700980246069390),(850,27918057534),(851,16376496221),(852,130307833077932),(853,396364600662482975),(854,64685206127272410331078795),(859,995415378108162204),(860,299615645129814349365647900704),(879,684627416971264024),(880,819690870134980633),(898,69822329082286605218234503),(916,837771247530205330),(933,1094503917571096746),(934,837771247731761298),(936,819735405792378934),(938,837749804301860922),(940,80273610948672),(942,68915929865480813025755282),(943,1035943925054292115),(946,14315123807345938333762),(948,1040449725382910154),(949,21542715454),(951,101167351906343),(953,299616551824215101230518034457),(955,133605831188693),(957,133605831123122),(959,68916704750337343626526855),(960,15089733922307694649350),(961,15839494261),(964,14942272563556993196038),(967,1058459725644292241),(968,819754099772031030),(969,129207851638971),(970,792729752825897095),(971,15772115119),(972,1094503917571219669),(1022,70730683825120790760251596),(1024,8634058125577939419334),(1077,1094495120471548102),(1078,200118431989836),(1079,95667176218673),(1080,1094495670428688586),(1081,1504246261309063238),(1082,1504264403250921542),(1083,196819561537603),(1084,544999332425220152),(1085,196819561537571),(1086,1026942225639678146),(1087,16308986003),(1088,113813010628689),(1089,113813011112078),(1090,111225640025567413313937456),(1091,8356652372349618029015633177739296),(1092,1044962120431952007),(1093,3383655),(1094,91276186993368266130579473),(1095,1058459725644046478),(1096,279807092827383838476777897998),(1097,3383583),(1098,3689727158896883679266),(1099,126458468450406),(1100,126454038577241),(1101,8965991420966902775942),(1102,8486186887577791701081),(1103,114363101986887),(1104,12483231835),(1105,10201464921),(1106,14631256184),(1107,932357836364963985),(1108,783720353071489158),(1109,3449209),(1110,232752374496471756036974493710),(1111,2454451367623817392041483135475744),(1112,11437526296992653131814),(1113,71335294344911141176180930),(1114,828762948495417479),(1115,36574286196931022201487422),(1116,1094503917638443206),(1117,842273747042099351),(1118,3383599),(1119,8412692696941886718105),(1120,100617260548135),(1121,1058466873409683663),(1122,932356186829086859),(1123,1697908742739918880),(1124,299615645461918801333137440793),(1125,133603213631658),(1126,23690199102),(1127,1544783056068943903),(1128,981904030141407378),(1129,423386748853665824),(1130,13872496542763753201752),(1131,106691171848117653227094030),(1132,8412670175645416308881),(1133,3088695),(1134,932356186828841099),(1135,28723363902),(1136,8744783628215627874498),(1137,3468267126628559273998),(1138,129205167079599),(1139,32947139744648418761965634),(1140,27716730942),(1141,8486322025257252274310),(1142,36573843430029008950460454),(1143,7933054830278254051511),(1144,126453501706321),(1145,9664339998),(1146,981886985562406943),(1147,1288059732078305294),(1148,3481959),(1149,1914086473058533414),(1150,490950640211165218),(1151,134706416525492),(1152,1044962122311065775),(1153,963850593868234838),(1154,14631256176),(1155,8670902062582974505095),(1156,1040450275608510671),(1157,8633913992245169733770),(1158,3514721),(1159,2892097),(1160,990879889489076371),(1161,12550856851),(1162,24763940926),(1163,36574175471425634928410672),(1164,91277699689437103546294314),(1165,1094475876802961555),(1166,1531947),(1167,28186492990),(1168,14698537165),(1169,3481903),(1170,14362984543),(1171,3383607),(1172,2810143),(1173,1906764406486890646808698917429262),(1174,3383639),(1175,9003105606939157643476),(1176,299616551824215101229712736278),(1177,3468280653921793736736),(1178,3468267135425726169102),(1179,117659958689849),(1180,1040432131183337622),(1181,1026942225773822146),(1182,117659958714422),(1183,2892119),(1184,98967590600734),(1185,13023680565607273906190),(1186,1526756559844163590),(1187,986407080079573139),(1188,7932924192900087103622),(1189,1058448728581857446),(1190,14430003350),(1191,1062978718233223343),(1192,1094504467595583658),(1193,3383631),(1194,2892111),(1195,1044962122311000233),(1196,2744607),(1197,7674777888649368436870),(1198,1035945575462789254),(1199,995408229000396939),(1200,1044962120432017583),(1201,1040432130981970062),(1202,127558852591655),(1203,1089990962430238784),(1204,1425471),(1205,15503745190),(1206,13208413754460270542886),(1207,14697603155),(1208,73148055835491134084399250),(1209,1053905541636317214),(1210,1089999759597133854),(1211,873796744135131270),(1212,100616656593031),(1213,8412701700842472407234),(1214,8412701699742960730254),(1215,986401029074690196),(1216,16309330130),(1217,842269899086741643),(1218,8412710711340798976150),(1219,15369707734),(1220,842274297670213779),(1221,3481969),(1222,1544801199621603384),(1223,14295900304),(1224,3383659),(1225,1040445877024571527),(1226,6494024117452704669832),(1227,64987400504012844940984455),(1228,8486484158686758821927),(1229,968387732895285383),(1230,1794243),(1231,1855549573910167608),(1232,113812742193233),(1233,12550873269),(1234,1531955),(1235,134156726853683),(1236,450396248902615046),(1237,13872496542212319518776),(1238,128649974456375),(1239,936862532081139847),(1240,299612924825278217823925354518),(1241,747680009636225049),(1242,12550594707),(1243,837765196256469035),(1244,70730204160228680669446282),(1245,14161502355),(1246,129207783759915),(1247,1058466322848465038),(1248,129207784038539),(1249,96718529974004236018909216),(1250,1657386792259018769),(1251,1053944578863079562),(1252,8966135548799832473746),(1253,66524279136286),(1254,13651108582383788974135),(1255,8412701701392228221122),(1256,34155844131274919848198178),(1257,450396249506594822),(1258,14698561693),(1259,30225580708300132312080390),(1260,8486470663288824971398),(1261,1094498968963571890),(1262,96218677321870),(1263,3247018814125625311254),(1264,13355960682153647882282),(1265,129207314825423),(1266,79169199677487),(1267,289712427748052568063894683714),(1268,35188197744665),(1269,1630414672719790139),(1270,972895730905194646),(1271,133605361377482),(1272,3449191),(1273,1040449725315760270),(1274,118211594215559),(1275,8412710712439907877058),(1276,3246987288378746650656),(1277,8523422703179806687382),(1278,14698561741),(1279,99517681959056),(1280,247615514129579597174357114886),(1281,968389382498336903),(1282,1040432681274695830),(1283,100615380688935),(1284,101716906582168),(1285,133605428519127),(1286,1035929630799093894),(1287,69519986937908557633470598),(1288,8486326530506415587462),(1289,1094477526070509718),(1290,14765744211),(1291,32947139744653367101161538),(1292,12987016786332369551377),(1293,16308986039),(1294,1094495120471548054),(1295,15772377293),(1296,526983835276705826),(1297,133605831172309),(1298,15772115083),(1299,1058466322915647686),(1300,6715398548333900587023),(1301,1094498968359362743),(1302,828762948898046099),(1303,423388948413792288),(1304,32342234076958386819817534),(1305,127007620407462),(1306,500915750973232424705161973518060919259202),(1307,916185041101089603360561643579),(1308,1026941125658214594),(1309,2028466291749552967052931537059858),(1310,129207382008015),(1311,1040449725517127830),(1312,14765744203),(1313,8670987648019868237962),(1314,129207784661197),(1315,129207784562893),(1316,118210788769875),(1317,8412701704141745488066),(1318,252563344724350999822212415494),(1319,1657386792527921231),(1320,12986931214640310984736),(1321,1035925232752582790),(1322,133605831123154),(1323,3468267139824309649430),(1324,968389378673074311),(1325,13208413754460270772294),(1326,104576031423286146071412815),(1327,34155622788359334465372174),(1328,73450914385104509913620614),(1329,6775131975356348764950071230414920),(1330,118761685926023),(1331,3468402265405987995673),(1332,114363102478471),(1333,932356186828890247),(1334,1040450275608486035),(1335,4169387549606772596798),(1336,69521204589670402503540930),(1337,1657386792527716400),(1338,1026942224498704541),(1339,8486331036855090659496),(1340,8744815162209313816770),(1341,824256049930616982),(1342,28413151358217949630693398),(1343,950360688727310483),(1344,896316943107408007),(1345,24495554594),(1346,1044962122311065769),(1347,118207567044679),(1348,990909030171148445),(1349,127006881923177),(1350,118761685827667),(1351,70126220951341723301773506),(1352,1040455772629418119),(1353,235301797109791),(1354,118761684885575),(1355,8377170021389043361204896317169738),(1356,8929206035155875692742),(1357,299616854830487293131156373538),(1358,1666430276136091730),(1359,14698561629),(1360,1094504467595583690),(1361,10738704477),(1362,1630361895557636173),(1363,133605831139541),(1364,113652751966364216383438932),(1365,972895730301067417),(1366,133605830860978),(1367,133605830877365),(1368,932341891634348177),(1369,12322848430735546228806),(1370,67963555842068352477073370509482319890),(1371,30226576990133590396829762),(1372,14698152093),(1373,14698561611),(1374,1067481768373346442),(1375,129207382007947),(1376,14697603147),(1377,134706416484531),(1378,534854176828931903333271257224),(1379,133605831188690),(1380,13624631435),(1381,16376365165),(1382,601710194387062244390360170690),(1383,1040450275608019079),(1384,972895730502123655),(1385,11437787504121840328726),(1386,133605830910133),(1387,15200409884801068564512),(1388,7637771781922016583734),(1389,7748434238013615292563),(1390,65894353330339971014951115),(1391,846785747288966696202599587919),(1392,8929264583050610270409),(1393,8634067138824441004170),(1394,1094477526137757862),(1395,25032425506),(1396,8412710713539151020189),(1397,4169387549606168477728),(1398,8560329705972183711912),(1399,13651581526867331268658),(1400,8929061901822569136274),(1401,103367400751573946060759059),(1402,1040450275608289415),(1403,1765467132109578246),(1404,3247018814125625303065),(1405,450391851661615138),(1406,4280162592940142247998),(1407,127008761233513),(1408,2332724718724998253256492586385414),(1409,842273746773524627),(1410,65288783422205408773849233),(1411,14765236257),(1412,1094498968963268755),(1413,7158124910807975280774),(1414,247614002861602096447494873094),(1415,532377088673105276788441964678),(1416,30226318681666765529079842),(1417,708130115438011183268981104654),(1418,1044962122311327951),(1419,1058466323519676623),(1420,71032804572534009650282690),(1421,8670987639222433071242),(1422,7637735753124997619758),(1423,114363101986891),(1424,1040428282691272873),(1425,86321931649169),(1426,68916852360328629752225986),(1427,569517707961641409315949715604),(1428,120410080764051),(1429,8412701696994047443101),(1430,6937391252185562137352696987500616),(1431,69823878752919380542677186),(1432,1058470171206344843),(1433,8412710712439840768194),(1434,968391031765778567),(1435,1040450824424702118),(1436,129757137756339),(1437,8966144560948097646786),(1438,1896072624640639014),(1439,1058460275534053515),(1440,1094493471136735379),(1441,1661879945452453920),(1442,34156139369259239647862816),(1443,13208332681419164295238),(1444,129207314800733),(1445,968388282986668167),(1446,1040455772629557383),(1447,133605428519059),(1448,1044962121035997319),(1449,56220437682920203387068467),(1450,1089990971155439762),(1451,1040455773166624934),(1452,564566854609590104025751634059),(1453,1103514961828012178),(1454,69823878766432928203858114),(1455,69823804979453883109982342),(1456,1666447868322136114),(1457,599232499111764944048062873734),(1458,31133529501154859706236946),(1459,6862837375892594237487),(1460,15975159617400802197542),(1461,93695994050526330485137446),(1462,125908511481958),(1463,54428107423750),(1464,1044962121573064870),(1465,32342566145363964701524006),(1466,127008760782983),(1467,1040450275608436886),(1468,7933054830278253674646),(1469,14698496157),(1470,1040455769877831815),(1471,8080637785668266156178),(1472,8412701699742423433355),(1473,1089991520709853330),(1474,8929210537655454023819),(1475,873801142181642374),(1476,1099011911687790739),(1477,13651113095330943262770),(1478,129207784546474),(1479,113259361722383),(1480,13577312602188029493265),(1481,28412671625756449282711574),(1482,103366625961301253300871199),(1483,9664200737),(1484,12322933999678222057486),(1485,113253993013263),(1486,19949416053143156331528198),(1487,12550774923),(1488,12550807725),(1489,12416393279),(1490,98967590600768),(1491,842272098110210112),(1492,12416606375),(1493,69823103782471361639809159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13425d6c5a305ed 0xb543ed4baf8936 0x126c2654bb18fc6 0x65c0c881e29767) (w 0x2ede44584be976b 0x13fa5dcc3e70799 0xe6440f4bbb8a1e 0x10b436c4bbd8722)) (q (w 0x10b43784bbf8e4a 0xe644644bc19082 0x194c24b4bc3825e 0x2f1e193836a978b) (w 0xd125e4c3c913b1 0x9521a2c45713fa 0xf445bc4bcb82fe 0x1ec25bcc2c1058e))) (q (q (w 0x2a40834bcd8926 0x290e0dc8a42979f 0x2f4638482890e19 0x79a5e9c1b90a05) (w 0x2f5e5ba8bd58306 0x18ea5ecc1750f29 0x79a5edc06300be 0x13f25eec02d0066)) (q (w 0x18ea5efc4ff008a 0x12325f0c06100ca 0x1040e14be3871e 0x6440aa8bb503ce) (w 0x135428e4be5832e 0xdaa5f4c1ef17cf 0x14c21b5c3fb0ba2 0xa245334beb8d06)))) (q (q (q (w 0xc9c39d4bed8b22 0x67418c84e697df 0x2fce0d284ee97e3 0x2fd618c830d1171) (w 0xa3c2b7861b10e9 0xce423e863b043a 0x2914550873b0642 0x2e342a08a610a1a)) (q (w 0x2a82530c7350936 0x1c025fbc3310a1a 0x126c3bb83eb021e 0x6bc2738aec97f3) (w 0x2fe452a4bfb82aa 0x1cd41728bf70596 0xd0a52ac49b0e7e 0x1cdc166843f14c2))) (q (q (w 0x27ec39d4a6194aa 0x168c17b874514c2 0x1cfc4a081bf02ee 0x29860228a550936) (w 0x6bc576830f17f5 0x87404f8a6102aa 0x126c00280a3042e 0x139c0ce825294c3)) (q (w 0xb1c497854d0442 0x2a3c01a80370686 0x298431d82ed05ea 0x126c39a8a55008a) (w 0x2fe651182ca97ef 0xbb45fb8bfb866a 0x1cfc39a8a610c76 0x2fea530c0450936))))) (q (q (q (q (w 0x2fde24d873f0e6a 0x4cc1cc841b13f1 0xd5c04086b30e62 0x6643a28bf70686) (w 0xac4a08739151e 0x6cc17a82ed16ea 0x1cd453082151136 0x295439b82cd0936)) (q (w 0x27e602283210e92 0x298617b80050799 0x2fde17a83c90c75 0xcd6165833514c1) (w 0xbb445983cb0c75 0x1dec5fb83350582 0x13e402289f90a82 0x295424d873f0e6a))) (q (q (w 0xf2c1a0863a866b 0x14ea530cadd13f3 0xba41768a610ac6 0x2e3427f8a550586) (w 0x2fe4530c49b066a 0x1cd439f8335171a 0x2a9c17b4add8936 0xb2c56e83430006)) (q (w 0x1cd419a8b8d14c2 0xcd652a849b0e7e 0x1cd453c849b154d 0x298619a8aa10e7e) (w 0x146c1c683890875 0x18ac496898b0d1e 0x3e436d842107f6 0x14ec0ce83a507d6)))) (q (q (q (w 0x1e642a5874509ce 0xac01a8a7907aa 0x1ce454782f709a6 0x1cd439d847d14c2) (w 0x148c39e87330e7e 0x295439b82cd0936 0xcd455085050e92 0x1cd45118a788713)) (q (w 0x126c19a8aa10e7e 0x7ac04043898712 0x29860ed81d5171e 0x1441b783930e89) (w 0x2bb2028c0810d66 0x1440c78941155e 0xa4453085cf0c3a 0x27040dd81bd0e56))) (q (q (w 0x2a840e48737059a 0xc2c19a85030346 0x29544928311061e 0xe242d1816305d2) (w 0x15a422a40518936 0x1dca22ac3cb0a76 0x27407c86db0842 0x87c2a083a50cfa)) (q (w 0x5ec0bb872d1636 0x1cd42a689410322 0x126c2818aa10392 0x18ec22a892f0a86) (w 0x168c39c892500a2 0xc3417482ed0622 0xcd455083890586 0x14652a849b0e92)))))) (q (q (q (q (q (w 0x6d40c38aaf1281 0x13440ca80030376 0x6d602888b90936 0x85431d8183037d) (w 0x153429d853d0146 0x6540e4894105db 0x14445c849b09a2 0x56c1764335836a)) (q (w 0x6d4028849b09a2 0xe26382863a85db 0xe24002821d030d 0x2b4459438989a2) (w 0x13a439a84e70582 0x15041e5853d066a 0x6cc0da81af0712 0x13440ca82ed1282))) (q (q (w 0xcd602888b90936 0x22f433a83990a41 0x20435981f103aa 0xc5418e863b16ea) (w 0xa443a284e7066a 0x71c0d781b30e56 0x68c0da82ed1282 0x13440ca816309a6)) (q (w 0x6d602888b90936 0x161c213868b0a8d 0x249c347855f0ab6 0x3e436d825d0476) (w 0x1c9c0e681870066 0x1cb426881630e7a 0xe4c04086b28523 0x19d428e851b03d6)))) (q (q (q (w 0x1cec39b847d11d2 0x18ec4fc89c1067e 0xa3c148872b0306 0x84410a82270452) (w 0x153429d853d0406 0x15ec4a08315063a 0x143c3a4874509ce 0x65426985230e7e)) (q (w 0x140c02888b909a2 0x126c0da84ff0a0a 0xa462878940851f 0x22e42688195042e) (w 0x126c0da84ff00a2 0x15341484217851e 0x6d427f82170a7a 0x14445c84d1032a))) (q (q (w 0xcec1bf40518936 0x124c47d856e836b 0xa3e18a84e6842f 0xa4620d841d0dfd) (w 0x1b6a176c42d0ddd 0xbb44194335885a 0x252448142ed8522 0x102c1878a708713)) (q (w 0x115624e8540884f 0x8922a6c04103c5 0x15a6129824d013e 0x79a2e7c069161d) (w 0x1443a3454d8a9a 0x6640ca81e68e0b 0xb041a388828e57 0x9fc0db89768ee7))))) (q (q (q (q (w 0xa243ed48b384fa 0x4cc35948fb8f52 0xe3c3d34133825a 0x2a407e49258f6a) (w 0x27e602c87a69293 0x128252ac4690e11 0x72c35444a1856e 0x19f615a867c8d53)) (q (w 0x2e5a530c0671639 0xacc59941338266 0x1d76008875c94f3 0x3ba547c4811729) (w 0x36c5e540ef88f6 0x11ce23e847295bb 0x2bca56fc47d15bd 0x243bf4aed8902))) (q (q (w 0x2bce2408b128eff 0x2d1223cc4791525 0x50c5b74a9388ee 0xdde0048376961f) (w 0x173a57cc41d15f1 0x26744bd45cf8006 0x2c4e09f8b9c92f7 0x2d62135c28b04d5)) (q (w 0x4f45b24b1d801e 0x136625284d89667 0xdaa240c4811255 0xa2c457436b88fe) (w 0xed624183b4915f 0x1c6038800300e5 0x13f427f80450685 0x1d760b0875c80e7)))) (q (q (q (w 0x2bca1e1c47b0785 0x11dc5cc447b852e 0x2bce23b8be29257 0x29ba52fc47714bd) (w 0x11f45184a6f88ee 0x74e23f81d29463 0x8225a2c1c90a21 0x165402e4b598bb2)) (q (w 0xb452c405d8af2 0x29660bf8af08b2b 0x25f25b2c493097d 0x940b64b6f8676) (w 0x15340e481c2971f 0x4c3ac4b9583c6 0x58c0f34b97801e 0x12bc0394b998092))) (q (q (w 0x2e940d68150973b 0x6b65cb8211043a 0x139a5cbc77312b9 0x25825e5c4cb0b46) (w 0xdba5f1c4d3059a 0x26341ff4bf7871e 0x137e31c84de931b 0x18e603580690c75)) (q (w 0x26ba5fcc03512ed 0x25dc1264bfb80d6 0x2ffe107824c97fb 0xb3416a89610e81) (w 0x216c26a88689803 0x215c26a88629807 0x301e0088b0a980b 0x1c00680110d19))))))) (q (q (q (q (q (q (w 0x2eb42684c0990aa 0x302e19384f2975b 0x5b42dec5af0b79 0x231e463855e82db) (w 0x93a606c3e90819 0xeb42954c0f81ae 0x304e106875c9823 0x3ba60ac0110289)) (q (w 0x13542ad4c178172 0x306e1e2853a9833 0x18ea60ec3c514c9 0x7a245ac989116a) (w 0x6141264c1f80c6 0x94a610cc1314ee 0xcc1274c23806a 0x93a612c21b15ca))) (q (q (w 0x309e01981791826 0x932614c21904f1 0xb344984c2b8432 0x6743a489610842) (w 0x268c2a1849d1282 0x28439c853f0a82 0x2c45ee863b01b2 0xd8c2b6821b1426)) (q (w 0x25a40db81ab0372 0x1b6c12b82870e5e 0x10844c649319746 0x3643a480b10e72) (w 0x134c31d82cd1606 0x15b42658b7509a2 0x1b6c12b82870e5e 0x268c4a0498d9746)))) (q (q (q (w 0x25a4143872f0356 0x157c26a8744985b 0x24b4618c68f185f 0x244c1b14c338e92) (w 0xd1261ac2870e5e 0x2b7c1fd873b074a 0x6e41b1856d1802 0xa1c3978969036e)) (q (w 0x19fc6184adf8e6e 0x80c0188a490a62 0x2f740bf8add03ce 0xa1c39781b70c76) (w 0xd8c3a4825712d2 0x1d2412b8c2e9493 0x8242a28524985f 0x82614385310a56))) (q (q (w 0x2922292c3830e6d 0x24043a04c31986a 0x148c25083631862 0x25a4143872f0372) (w 0x30de0ce8c2c9863 0x250424e822f0a79 0x86c49881730302 0x25a40d581b906c6)) (q (w 0x30c2117c2870e5e 0x6043a08975186e 0xa1c39781b906c6 0x822498c52312d2) (w 0x1cec32b83250aee 0xe941e384c316e6 0x10bc208840d059a 0x25d43a48931082a))))) (q (q (q (q (w 0x91c31d87410112 0x1ccc0b1817f0302 0x68c39882890e7a 0x1cbc0dc8743036e) (w 0x2e8c36d8969050e 0x1042104c3630a46 0x29245ee8031082a 0x1d044ba8c350c76)) (q (w 0x82425081e7131a 0x1cbc0dc8363036e 0x8262918969050e 0x67431c8c3315bd) (w 0x1d246168c350842 0xd8c0f3898d0e82 0x2e8c36d8257036e 0x1cbc0dc85230942))) (q (q (w 0x82439c8969050e 0x30041908524864b 0x264426184f3059a 0x30dc617868f1116) (w 0x1d044ba87490842 0xc940b1818103c2 0x6e43a181a306c6 0x1b6c4b482870e5e)) (q (w 0x82439c85231746 0xc9613f872e8413 0xc344fb442f850e 0x14962068413129a) (w 0x82611782090e8d 0x25a439f85b91825 0x1cbc13e82870e5e 0x8240f1422f850e)))) (q (q (q (w 0x8bc4b481970322 0x8be17a84ce8413 0x94a104c20906c5 0xdf22dcc02f005a) (w 0x5fc0f4465785ce 0x25d606b86da9263 0x5b24c6c1f10d65 0x2f2a4fbca5b004a)) (q (w 0x1cac6094a498332 0x2b7e0bf85b9049a 0x1cfc56f89130c75 0x6dc0d583630412) (w 0x10bc143872f12d2 0x1d2412f8bc295bf 0x304c0fc87450d66 0x5fc2dc824d03ce))) (q (q (w 0x24043a08c350c76 0x1cfc45a86db15be 0x1cc41b182090ada 0x6e425081b70356) (w 0x10bc143872f12d2 0x22d606c824e8adb 0x115256fc1810499 0x2b9412781810cfa)) (q (w 0x6dc0dc856d0436 0x824143872f12d2 0x304a104c42f06c6 0x10be127825302f6) (w 0xbea22ac0db04a5 0xbee19d8a270562 0x1463a380510e85 0x97421080bb1361)))))) (q (q (q (q (q (w 0x26c6102823c8adb 0x10bc5b9cbf90499 0x132c268896b033a 0x18741b84bf982f6) (w 0x1144f74c0191be 0x3400886de985b 0x30be37a80070dea 0x30c60088007028d)) (q (w 0x30ce40d81670f4d 0x1c5a149c29301c9 0x2dc3774c358206 0x6943d94c37818e) (w 0x10b45174c398f3e 0x2daa61dc5910dfa 0x40c3804b6b850e 0x2e43d44c3d8e16))) (q (q (w 0x1bda61bcc370dc6 0x5261fc167016e 0x1c31f4c41801a 0x310e422800d0022) (w 0x2dc0268167098d 0x1b9435e87cb0e5e 0x311e19084f0988b 0x21725b4cb690b65)) (q (w 0x1142624c7b902ce 0x312e1e289fd0a4a 0xc3e187831910d5 0x3136185831310d5) (w 0x27c0a4833d084d 0x3074435853f098a 0xb2c53c83f10eee 0x267462589ef061e)))) (q (q (q (w 0xc3e1e2845113fa 0xfc616a805906e1 0x269a213c0c7047d 0x156c45884bf0a86) (w 0x1dde455858913e2 0x12fa4d3c1b31775 0x309c12945e38bc6 0x2e264bb8b8894f3)) (q (w 0x51a5ddc4a90b6d 0x131a613c0d101aa 0x1344564c4f80b2 0xa341044c5183da) (w 0x315614c820898a7 0x315e4f2886f0fcd 0x316637b81250e81 0x14fa499c25b1265))) (q (q (w 0x27c2064c5b8436 0xb541b74c5d8146 0x28260ad8a0898bf 0x20b2630c04d0e71) (w 0x124428284eb09fa 0xeac24c4c638642 0x16d42fe845b0892 0xcec336866f104a)) (q (w 0x318c40984fd10da 0xe5c1ca838f0a0a 0x262c31b85210a3a 0x209c3f8856f11be) (w 0xeae2c8882d0922 0x1482336c12d0e71 0x1e5c3e1466f93a2 0x20cc26a83aa98c7))))) (q (q (q (q (w 0x25e461043ab905e 0x2f7c0d98c219206 0x2f7e4c4882909fe 0x1232632c0d314f1) (w 0x10a43018395146a 0x22ac2af85870846 0x237c48f898b121a 0xa8414e85910ade)) (q (w 0x319e3b188270fe2 0x20bc1d5883309aa 0x108c21486008757 0xeae1d587da98d3) (w 0x1f6c14587970f19 0x20b41d582870f86 0xdfc0d18c468757 0x28ba623c06703ca))) (q (q (w 0x19bc21188d507c2 0x1d8c41387f10cda 0x14841cb891f1156 0x15bc4c5883309aa) (w 0x31b62c887db18d7 0x157c2ad84231441 0x234c2838c689443 0x31a62b7898b0a36)) (q (w 0x145c1c78c471025 0x19b42db8c69070a 0x7bc0f9878d0d8e 0x15bc3338c6d03d6) (w 0xeac3b188270fe2 0x1f6c2c8883309aa 0x31b633682a48a2f 0x20ba637ca1b126d)))) (q (q (q (w 0x286c47d45178a2e 0x20c428b82870f86 0x311a1d5c3ab0926 0x140a28bc813070a) (w 0x6a40ea4c478682 0x29462148a5098e3 0x31ce0c280d304a5 0x2a4263ac5230ad1)) (q (w 0x15344e34a918306 0x2fe24e3cbcb03c6 0x6045e5854d02aa 0x2f742a6890297f3) (w 0x123263bca050302 0x292228bcaf30a2e 0x29265fc89010302 0x7540eb801d02e1))) (q (q (w 0x281404f824c97f3 0x2f2c0cc819d18ee 0x20ac24889010302 0x209c2c34c798756) (w 0xeac24a86530ec6 0x31f6010816e98f7 0x58c2c38b6b1789 0x24cc2c481eb138e)) (q (w 0x24dc63d84e9123e 0x209c3368c790f52 0xeac41584910ec6 0x271e3e188330b22) (w 0xe141cc80810d8d 0x134c0cc819f0a42 0x1240b184cb1796 0x19d42c785c703aa)))))))) (q (q (q (q (q (q (q (w 0x31ec0d288e90b66 0x1f0c4e3878d03de 0x16441d5882b0922 0x24cc3d449c7905e) (w 0x20ac24888291492 0x19b441985910756 0x16444744bc5938e 0x108c2a2855898ff)) (q (w 0x24740ea466f8cde 0x19bc26984cb02c6 0x31bc41885b30b1e 0x1a3c4438c6d072e) (w 0x1e3463f85ef0cea 0x1d8c41387f1178a 0x16441d5882b0922 0x20bc4e3866d1066))) (q (q (w 0x8f42dd8c7c978b 0x156c293857d1162 0x2252640c1ef1442 0x13c4469834d0846) (w 0x136c28a85190a2e 0x15bc2f386671902 0x1d8c41387f10b66 0x1ea463d866d0b22)) (q (w 0x9fc0d1868f0c82 0x292449b883318fe 0x20a424883ab1056 0x271c0f581f30d8e) (w 0x20bc5e281ef0f1a 0x132c3958bca8757 0xeae1d587da938f 0x1e32524c4230c01)))) (q (q (q (w 0x1f6c47d828b18f2 0xc44bb43ab8756 0x1cac2a68a05049a 0x13445e58199033a) (w 0x209247dc9010302 0x1644635444d889a 0x1f6c3f988fb1056 0x19b42c88932978b)) (q (w 0x1f6c5e287a91066 0x31ae02481b4978b 0x2094211845b145d 0x2c6c2c3833b0c06) (w 0x31e63b188270fe2 0x2f7c4c4850f1841 0x204c3778b3118f2 0xe5c1c7825704be))) (q (q (w 0x221c1528385072a 0x20cc2c888290cda 0x19b42c14b318bde 0x31fc2f78b31126e) (w 0x20b45e2878d0fb6 0x15f42dd8bf89663 0x2fe41f088d497bf 0x163c21185bb145e)) (q (w 0x161c2d986030afa 0xc842264bf9834a 0x13b422c83a50882 0x199c2bb8a2f0a56) (w 0x1a942ab85530a26 0x31bc418866f0ade 0x209c3f88bf90f86 0x160c2c883ab0ec6))))) (q (q (q (q (w 0xe5c1ca88330cda 0x20cc2c8866d110e 0x110634786750bde 0x17bc220825b18d9) (w 0x1e344198b3118fe 0x2392220c7db178a 0x13ec1bf444d8432 0xe64363806712c6)) (q (w 0x19c363452b870a 0x2cc61c283990702 0x204a5e2c0670369 0x264a295c38f0a56) (w 0x1ab44854c2180ca 0x604598806705ca 0x1b1c1c78813070a 0x12458f4b318732))) (q (q (w 0x2bf41ec8a2e963f 0x16dc2a985570c02 0xa941ca83970cde 0x209c3f8866d110e) (w 0x19d42f783ab0ec6 0xe5447e45578d1e 0x20ac26a85210a3a 0x209c2ab88310936)) (q (w 0x19d422087db0ec6 0x20b4419859118fe 0x19be0308b3e8aaf 0x24dc5fc8b310f19) (w 0xa944998395072e 0x1fc43e1866d110e 0x1a3c2f78763104e 0x1104274849d18fe)))) (q (q (q (w 0x16443ed85571066 0x2cc46378c6c9663 0x128463f85ef0fb6 0x1106220855709d2) (w 0x135452d8b8f097d 0x58c55888128aaf 0xeac52d84bf05a2 0x16ec0b74ab189aa)) (q (w 0x179c5b580210afa 0x2cc610285b314ae 0x2acc29e80ad1025 0x108c45886030406) (w 0x234c2c682cd02c6 0x136c2c384c90996 0x22ac51084d30a32 0x15bc48f85e70c36))) (q (q (w 0x20c441987f10b66 0x23ec3d489371662 0x1e3433684b30fe6 0x1f6c22081ef0b22) (w 0x7925c7c8270ec6 0x319c2204bf98376 0x20ac41984d50fb6 0x24aa5c7cb8f18cf)) (q (w 0x10a44098603069a 0x163402480670846 0x14ac2c381e711a6 0x1fc459887a90302) (w 0x1b1c0f58763104e 0x7bc3c6866d03e6 0x186c25987db0882 0x14ae24d88310ade)))))) (q (q (q (q (q (w 0x31dc50280cf0ddd 0x14ac12b893704be 0x11040f7878d03d6 0xb72295c8330fb6) (w 0x14ac63346ef871e 0x318c4168591171e 0x1f6c22081ef0f1a 0x19c17b452b905a)) (q (w 0x79c2d184d116ea 0x17fc3778c6885ef 0x155c25f80250b7e 0x19b447c8a5b1562) (w 0x209c3f885910ade 0x7cc36381eb0756 0x20ac26a82330a56 0x11040f7878d11f6))) (q (q (w 0x155e41987f30fb6 0x2884138851509dd 0x199c4558b311162 0x16cc2b7891f0bce) (w 0x20ac17b81630b22 0x7ac1d58763104e 0x7cc36381ef0f1a 0x1ea441987db0882)) (q (w 0x1bbe2958557126e 0x16dc301839518d1 0x28842ad85450b0e 0x20b647c88ab1562) (w 0x16442b7891f0cda 0x209c3f886ef09aa 0x7bc3c681eb0ec6 0x1f6c22081f30d8e)))) (q (q (q (w 0x155c49b88330a56 0x179c4d288b08ddf 0x155c3d488330b66 0xbdc0b186ef0f86) (w 0x16440f581f30d8e 0x1f6c22081ef0f1a 0x15bc416891e85ef 0x7ac3b188270fe2)) (q (w 0x24dc29581f30d8e 0xbdc41584d50aae 0x1e3433685911066 0xbde3ed844103de) (w 0x145c4698aa51491 0x145428c84db0b6e 0x1d8c41387f11442 0x7cc36381eb0756))) (q (q (w 0xbdc25085231066 0x7bc3c6866d09d2 0x15bc33387db0882 0x237c486891f1156) (w 0x110414e852b0b22 0x17c4c142f78fb6 0x110633384ee8757 0x2eb228bc06903c9)) (q (w 0x1ac485452b96ea 0x16e40bf81e68aaf 0x1bbe19e867c8cdb 0x1f6a17bc2f7105d) (w 0x140217bc2f718a6 0x7cc5c847638662 0x15043bd83cc8f1b 0x20b602481e68f53))))) (q (q (q (q (w 0x15c249bc0c30ae1 0x41a4c1c0ff00aa 0x30c4eb4a49814e 0x15261ed854893af) (w 0x2c3a558c9c112f9 0x3fc2b84b3182ca 0x24da631c57d171f 0x126425f4937817a)) (q (w 0x31a6214848898cf 0x152629685490a61 0x161c2da868b092a 0x14c2c04c6d8afa) (w 0x31de61b873898df 0x10c263ccc6f0b6d 0x1402218c2bb0c62 0x25da318c1c70396))) (q (q (w 0x2814126854d17ba 0x124c2984c7b8302 0x320e06789029903 0x2a12642c459145d) (w 0x126c5574a85833a 0x142e541850a990f 0xdf2541c1350219 0x19942794c898642)) (q (w 0x2c22645c4930d4a 0x5cc2b44b09843a 0x2c7e58f84f0991b 0x1c22647c31701e9) (w 0x17641054c9184b6 0x176646b848e8417 0x100246bc06b03cd 0x82a649c2a9055a)))) (q (q (q (w 0x2f52105c1410126 0x1a44ee4bd580d6 0x325601e80f893bb 0x238a60fc1b9183d) (w 0x325e39880e51736 0x1b4a64cc06b03d1 0x2ef65de86c5071e 0x122c1cc841b10cd)) (q (w 0x13c4714c9b891a 0x327e0fb81e4993b 0x27e43964ca18356 0x96437086e293f3) (w 0x9644f486e68dc3 0x30dc05d86da93d3 0x16408f4ca387e6 0x7e40b981e6994b))) (q (q (w 0x5840068c30994f 0x1d8e28687629863 0x2c6627e82b31631 0x190249ac1671269) (w 0x110c1fe4bb7976e 0x32a646f8a2f0c5a 0x32ae36b825b0d75 0x13e602284f91579)) (q (w 0x932539c1ef14e5 0x191c5794abd828a 0x243c2c14647871e 0x1cf4142490f95e6) (w 0x20d455b4cad8e4e 0x30406489a8995f 0x32ce61a870a9963 0x1f7465ac1030e61))))))) (q (q (q (q (q (q (w 0x32e608186c8996f 0x32ee3e387530509 0x156265ec17b0ad1 0x1f7265fc4a9094a) (w 0x95c1294cc18206 0x330e0ec82a502c6 0x1eaa662ccb70f75 0x17ea663c825018e)) (q (w 0xec03e4cc98202 0x333618082de9997 0x34c03281851755 0x1dac2c14bab8076) (w 0x333e609827c8ed7 0x310600380111881 0x422668c1030ea9 0x2a40794cd394ea))) (q (q (w 0x2af60a48abc99ab 0x218a66bc1031081 0x16d463349b7936e 0x2c161328b0498cf) (w 0x9bc42587750509 0x3362cd80cc99b3 0x318a2cdc84f0509 0x40c65d4cdb8186)) (q (w 0x337e0f7893299bb 0x33862be85bb02e1 0x52a671c0cf0c75 0x31a2672c49d030a) (w 0x106c2af4c698716 0xb542614ce784b6 0x3246648872499d3 0x33ae3d3825b1045)))) (q (q (q (w 0x1e463c8825b1811 0x3da676c41b0e29 0xe2c4694cef8156 0x443264cf18832) (w 0x2252679c00d000e 0x33d641a87670fea 0x3ea67bc03f00fd 0x2bfc5274cf984ce)) (q (w 0x143458c4aff859a 0xbfc44a4b198596 0x111c4d2853099f7 0x33f608187ba934b) (w 0x71c6184cff8436 0x340e0b38b649a03 0x1cda682c4470a61 0x4ac3584d078206))) (q (q (w 0x26364c687449a13 0x342e3e781a510bd 0x2b1606b8ac5181d 0x1cba684cd090e01) (w 0x1f3a686c7c100b2 0x30d43804b6796ce 0xd5c01f83a0986b 0x2242687c08300fa)) (q (w 0x1f4a448c1a30a0a 0x4c43f34d1199ae 0x49c3734d138df6 0x4c436d4d15825a) (w 0x40c36d4d17825a 0x107405c8ca89a33 0x346e02688e29953 0x208a679c84d19e5))))) (q (q (q (q (w 0x1c8268ec6ed085a 0x32e435e4d1f871e 0x3486081883c9973 0x10b43e94d238f9e) (w 0x1f0408188149a4b 0x34a667e87dc9a4f 0x3102695c2cd099d 0x72455046cd8d9a)) (q (w 0x349437241c98e96 0x195e1a386569883 0x123468e838f1145 0x4bc36d4d258916) (w 0x49c357412f8256 0x10ea097c12f0d66 0xb45094d2d87c2 0x34c61c788d29a5f))) (q (q (w 0x32e2699c10f1965 0x104269ac11f009a 0x1840404d378af6 0x10f6163843c9a73) (w 0x34ee06c80db0295 0x341e3e08d071029 0x1c4a69ec373089d 0x16452f4d3f871e)) (q (w 0xbbc5b68d3694bf 0x237619f88dc9a6f 0x1da26a0c28f0701 0xa3c4848ae10dde) (w 0x2db458a857b0cf2 0x1bbe5e584b305de 0x2d8a69bc4b31a6d 0x350e3af8af1006e)))) (q (q (q (w 0x176265ec1571979 0x12b426445d9871e 0x351e17784109a8b 0x30526a4c1bd0a05) (w 0x30560068161000e 0x1c824cfc8e9133d 0x26046254d3f9a7e 0x13544cf4d4b878a)) (q (w 0xe6e159839a9a9b 0xb2a6a7c1030fa1 0x30342a74d51863e 0xe5c69648ff91fe) (w 0x28bc45b868f072a 0x303626a88e911a6 0xe3c24781d30c81 0xe6e1cd838283a7))) (q (q (w 0x28b2696c62d01dd 0x13544e24a2d819e 0x196e0f8865a938b 0x132a4f0c1a513c1) (w 0x20ba6a9c17b0332 0x1ac26aac6fb083a 0x29bc38946098c12 0x73462b4d578e42)) (q (w 0xc3e256830e98af 0x328a5ddc13d1775 0xa1c2e34ca38466 0x317e23f8c5e8b8f) (w 0x23a25e3c47d178d 0x11fc1f84d59850e 0x11fe2418c4e87e3 0x2e22528c47714a1)))))) (q (q (q (q (q (w 0x129426f4b89800a 0x2bee09f8afa89bf 0x24d250bc4a7142d 0x1fd46574935852a) (w 0x31460948c50989f 0x142a657c29519bd 0x2674595450b894e 0x24ce14489329657)) (q (w 0x326a241c4831725 0x11f4600447588ea 0x10ee65f843a88fb 0x109a5c9c49b0a75) (w 0xa1c4d84427852e 0x160e14585829363 0x31a25c4c0131711 0xa5c32c447788ee))) (q (q (w 0x243e145890e8cb3 0xdb2241c2990905 0x10c5c14c018722 0xf9c1638ae298d3) (w 0x25c2571c345079e 0x92a4b8c5950062 0x186c62f4c9b82c6 0x34b669688de99bf)) (q (w 0x252a649cc930fe1 0x8640a4494b82e6 0x35760c08bca9ab7 0x31ea3e1c41b0f85) (w 0x1f4a6afc18112d6 0x9458648c7918e 0x184c1944d61897e 0xac415f88ee9ac7)))) (q (q (q (w 0x10b41cc86ae857f 0x32360ab8c8c91df 0x2d5c69b81950ddd 0x19841654195962a) (w 0x188631087428cc3 0x175e2eb841b1811 0x1bbe433841b105d 0x25b23e1c7c30fa5)) (q (w 0x35961668c0982c6 0xb342988a070985 0x281e2068411074a 0x28626b3c2191169) (w 0x4c4594d698256 0x6ac6184d6b81be 0xaf415a82be9adb 0x35be0858d08857f))) (q (q (w 0x22d26b8c04503c9 0x17c5fc4d73843a 0x35d612f88ae97f3 0x345e68a8d170e61) (w 0x1b920c4c1930311 0x284a0c9c7bb0262 0x2842507c21b141e 0x2c0a6bbc21901b2)) (q (w 0x28360678989141a 0xbda581c0d70711 0x35e605880d707fe 0x21ec45b83e11129) (w 0x2bc26bdc4d510ee 0x1d026bec2550146 0x121c0968d7f922e 0x244c3ac4d8183de))))) (q (q (q (q (w 0x25a46298d838bd2 0x361462987ba9b0b 0x244c3264d85850e 0x24ec1cf837c9b0f) (w 0xcf422b84530812 0x1f8464b8d8980c2 0x33226c5c0b10fae 0x151422e839700a6)) (q (w 0x22dc51788d311c6 0x1f546c587dd1993 0x196c35f87570fbe 0x1cc405880e509aa) (w 0x37c3ef87d5181a 0x244c373842d0eb2 0x62469c4d8b8fc6 0x26cc3ec838514a6))) (q (q (w 0x1afc6a68d3111a6 0x10b43f184d50cb6 0x362c3ac80e50dce 0x4320c4cd171226) (w 0x1c344d9c135190a 0x1f8c26a865b0d7e 0x1c3422c8a8294a7 0x294e52980e4990b)) (q (w 0x39435f89151389 0xfac591870c922b 0x99464a4d3987a2 0x9fc0d88cce992b) (w 0x2c1409a8ac4999f 0xee46678265007a 0x1d6450789151a72 0x1f6c50680d7081a)))) (q (q (q (w 0x1f8452984150836 0x220c3ec49158fc6 0x43422c8a7514de 0x8640a480450082) (w 0x1f84386827f04fa 0x333a529c1210fae 0x283406b8759160a 0x4cc20a841b0fb6)) (q (w 0x62448a812114a6 0x1aba0c4cd850fc2 0x1354457865b04be 0x283619e881a922b) (w 0x1b3c3a0825f18a1 0x362248ac9150dee 0x224c08f4a53801e 0xe3c02c8887158b))) (q (q (w 0x332437e4d3983de 0x1bc437486dd0de6 0x11645658be89993 0x22dc51786750a86) (w 0x1b7437982849b13 0x362e13788af04be 0x362c37b825f0ed5 0x362e0c48d8501ca)) (q (w 0x124c1ca8b0d0979 0x1be444389f100a6 0x2894474891f11c6 0x34e437981ef0dfa) (w 0x10b420d8a1b0db6 0x363605884290846 0x1abc443804d1589 0x1abe21681ef11de))))))))) (q (q (q (q (q (q (q (q (w 0x23be13f8b450ad5 0x2de41e88a2507ce 0xdbc4a98886958b 0x2c9468e838f00b2) (w 0x7bc36d8ac50772 0x103421686f50dd6 0x10541768411059a 0x283c2068a110d3a)) (q (w 0x22746bb86df1b1a 0x105421682ed1132 0x6246c280e51b16 0x34b4364489d9a2e) (w 0x1cea507c6d50d8e 0x28463a387391a5a 0x10446985731a7d 0x35c6c2827f008a))) (q (q (w 0x361450789b3113a 0x227406b8a1b0162 0x15cc5648b828ae7 0x361407284d50cb6) (w 0x227406b8a1b0016 0x39468d85729367 0x26cc6c287410162 0x1d0469c881b170a)) (q (w 0x2c406b8a1b1366 0x36140c4889d01ca 0x1dbc5b445738016 0x95c3b7c27f0346) (w 0x1dba4d9c1ef115e 0x26cc4228ccf04ca 0x22742b980e503de 0x20322b9cd850312)))) (q (q (q (w 0x9f40a3821b1a5a 0x25dc14149b384fe 0x18cc4ce8147141f 0x35c06789031366) (w 0x4640eb4ac58162 0x18cc2d989b30b1e 0x9f40d182190712 0x7bc1378cad04fe)) (q (w 0x51a1c4cac501ca 0x26ce13f827d0432 0x6242b98389133a 0x36221c4c89d1b0a) (w 0x86c3d4457391d2 0x2b1606b82f68f53 0x7bc3b782570ed5 0x36140728189158a))) (q (q (w 0xe261c4841b113a 0x26ca3b5c0d71905 0x29bc39b476f8026 0x116453a88831b02) (w 0x26cc0228041021a 0x1c0439f873504fe 0x4b40908d8501ca 0x62666c81890712)) (q (w 0xe263ec84590ced 0x30320e9c1d3145e 0x22bc12f86f30dd2 0x1f645cd85d88cef) (w 0x1afc08187dd14a6 0x1cc426a842d0cb6 0x1f843f187bb0dce 0x332436d45d98162))))) (q (q (q (q (w 0x22bc33b825f0a46 0x310468c8bc08cb7 0x225c32d842d0cef 0x294c69c86ec8cb7) (w 0x22bc12f86f50db6 0x3472379c0b1122a 0x1b6c3578d3914a6 0x1abe058842d0dea)) (q (w 0x1d045298d391035 0x1abc48a86f3108a 0x39406f85d90cb6 0x2c400581891b0a) (w 0x40c0e987dc8bb3 0x1f8c3dd873109aa 0x15cc44b41d38836 0x116453e465b8836))) (q (q (w 0x1abe22b8453074a 0x206a379c41b0ae5 0x1abc19e86f31a62 0xbdc20d81d30cb6) (w 0x39405885d901ae 0x14820e9c1891b0a 0x129c44a45d99686 0x2fa41ca887710f6)) (q (w 0x247c33a888713e2 0x10a426a81ef11d2 0x43232dc5730846 0x1fc01f86af94ea) (w 0x1ae60f786b88de7 0x394662865b112d 0xe2237ac1891b0a 0x2fda1c4ca2f1a62)))) (q (q (q (w 0x237c5cd87d90c3a 0x10441dc82cd164a 0x105420d82f7081a 0xe2600787e10712) (w 0x103420883c51a85 0x15cc20a841b05ee 0x11a438e457381ca 0xcf452f881a913b)) (q (w 0x245644e84530642 0x2c9440d838f0d71 0xbdc20684110772 0x1d0448a84150836) (w 0x1bd41c48573108a 0x6246c280e503a6 0xa6c16541d3801e 0x1bcc1cf839d14ea))) (q (q (w 0x35fa14dc00f00c2 0x1cfc14d8737071e 0x4b468b81330e02 0x394662838983de) (w 0x7ac48b45738242 0x1f640218d0f071e 0x1c34234829b08a6 0x1f843f18d170266)) (q (w 0x4841c485730242 0x6246c280e503a6 0xcec4f087e483a7 0x303422c84530642) (w 0x19043ef87d50916 0xa6e352866511d2 0x1b9c1c4c0d7128d 0x105420d842d05ee)))))) (q (q (q (q (q (w 0xa6c69887d88ae7 0x1cc408187dd0ae6 0xa6e3ac87bb01ca 0x1c322b9c03f19a5) (w 0xa6c0908d171492 0x6246c287e30eb2 0x4d4079429b83a6 0xcec58d40f3814e)) (q (w 0x196e32d80e48d73 0x42c12f81350ded 0x17bc38e88f10b06 0x114404e88e911a6) (w 0xe2417b46f3913a 0x1bcc20a841b1132 0x62432d863f112e 0x3614072829b03a6))) (q (q (w 0x15ce05385728713 0x1cfc38080cf01e6 0x18ec0098d170266 0x1354090899f04ae) (w 0x4b43a08917090e 0x74c14d81ef0712 0xbda0e9cd8501ca 0xa6e20a841b081a)) (q (w 0x1640ed84bb06e1 0x217c685881f09e6 0xe261908341067a 0x114c32dc4690e41) (w 0x19943a28d230712 0x16cc352861d0b1e 0x6246c280e511be 0x322a1c4c1d310b2)))) (q (q (q (w 0x207c513885f1a16 0x21941fd83f1059a 0xe941e383cb05ee 0x116422984510642) (w 0x18744698a2f070a 0xa6a1f8c8df0c5a 0x228c377876b078e 0x24143a283f10836)) (q (w 0x361407283890c9a 0x6260e988590312 0x6241c4c12d0e89 0x35ea0c4c1d30fce) (w 0x1a3c65f891f13e2 0xe5c44b81d391d2 0xfc64698a2f072a 0x19da379c0d7177d))) (q (q (w 0x95c510467781ae 0x128c57882530a46 0x21ec4b68a5b02c6 0xb3444b86f589aa) (w 0x10b417b86770822 0x2c1f884150836 0x247c4f888e90d1e 0x74c50684528cef)) (q (w 0x28bc1ca839708b2 0x28da44ecd3111a6 0x1be437e89058926 0xc841a083a5078a) (w 0x3104234845308a2 0x15dc33280d70de6 0xb3437a46f38d4a 0x1a3c00586f30822))))) (q (q (q (q (w 0x105448f89f111d2 0x1bd620d82f7085a 0x206c5798ac110e9 0x10441dc82cd164a) (w 0x211444c80d70536 0x105420d82f70dea 0x190430e8677113a 0x17a400788e911be)) (q (w 0x1bd60dd8c468cef 0x19de0c48d850ced 0x28bc1ca839703a5 0xeec29f41d391a6) (w 0x22763f989b28a7f 0x106c44e82bf1365 0x1dbc31f42bf83a6 0x35946be42bf857e))) (q (q (w 0x3645a0829b0822 0x1dbc58186de8edf 0x105420d842d05ee 0x74e48f89f103a6) (w 0x1d943a080c5171d 0xb341ff83fb07b2 0x23c440d80670702 0x18b41c28395072e)) (q (w 0x237c4698a2f1a62 0x210c3ff876d05ee 0x97c2d2476f8f96 0xfc41e38a38913b) (w 0x206c033838105c6 0x234c698838511e2 0xfc63b78013108a 0x1c740f98b230d9d)))) (q (q (q (w 0x22d42f78257054a 0xa6c04e80a311d2 0x106c44c82f701ae 0x74c3f1863f07e2) (w 0x19dc0c48d85057e 0x1c34096870083a7 0xfc6096863a857f 0xafa33bcd830bd2)) (q (w 0x8a43b7c121020e 0x4b44b348b5844a 0x23c620d83fd1422 0x24563ec812d0e6d) (w 0xff447883a513a9 0xafc45a824f0162 0x28d245ac2f70836 0xe542488489154a))) (q (q (w 0xe941ed843b0a76 0x2c46bc83fd05a6 0x150c20d8cbf09aa 0x234467748f18a46) (w 0x124455c853b125e 0x23c41298163097e 0x48415f8d17116a 0x23a434786750c82)) (q (w 0x1a9433288df0c5a 0x135448f89f110ee 0x22dc2a18d4d04ae 0x1aba43bc2f70836) (w 0x1cfc35748b58fc2 0x104421a88b5025a 0x4840b184c1059a 0x1abe68b80d7057e))))))) (q (q (q (q (q (q (w 0x121c29081eb0a99 0x1abc12982571a9a 0x19d44f8887701ae 0x19dc26a88e9123e) (w 0x1d0233bcd17001e 0x19dc43bc7e3025a 0xfc61f887588cef 0x261c66946778cee)) (q (w 0x95c07980f7007e 0x4c17b841b1a9a 0x1abc12940f7814e 0x22d668b80cf0026) (w 0x105414d8b411af9 0x22d412b8d4d0d5e 0x135448f89f101ee 0x33c15f81330026))) (q (q (w 0x26cc43b81211a2e 0x361433b80130016 0x1bea07bc1d30312 0x2adc6bc83e1113a) (w 0x28bc469835106ce 0x18b442588070fce 0x23a43208a5111be 0x10b437986ee8cef)) (q (w 0x114c19e881f0cee 0x40c390883d08d2 0x16ac3a280b1023e 0x348a33bc7cf11be) (w 0x4d467b46af8bd2 0xb2c2d2825f0df6 0x1c8455b83d507c2 0xcdc40f8bbd14a2)))) (q (q (q (w 0xd442298043067a 0x28bc4698459070a 0x3c426884b100e 0xcde21f88e90c82) (w 0x281c24986f510bd 0x1bbc625849f10ca 0x19dc3578337082a 0x247c2bb89f10bd2)) (q (w 0x216442687e70d4a 0x3dc6c343378e8a 0xcec482885e8cef 0x21941fd82d5103e) (w 0xe941e383cb105e 0x348422984510642 0x237c3168a2f08b2 0x1abe35285770cca))) (q (q (w 0x1dac14d83c71a41 0x1abc20d88a30dde 0xcdc33b87cf0c9a 0x62407b88590e8a) (w 0x3dc3f383891b0a 0x124c573854881ef 0x86c0de886910c6 0x15dc13e827f0406)) (q (w 0xa2c429877d0d4a 0x20444d9879d10ba 0x13cc25d8b688313 0x208c43189b710ea) (w 0x114c190833d0682 0x199439288a508d2 0xa2c46f86a50c3a 0x1fac433879d03de))))) (q (q (q (q (w 0x3dc3f5818910ba 0x218c4db8c8a866f 0x20cc32788230676 0x2d3c19083c710d2) (w 0x2104234845308a2 0x237c30e87251142 0x1a343f5879d0516 0x21744338189066e)) (q (w 0x17a40c4c0f70fd6 0xcdc40889b2866f 0x3dc452833781ee 0x21540348b808977) (w 0x12ec07b81891022 0xb545598ab68a93 0xf7446f861d19e2 0x34c4474864115e6))) (q (q (w 0x135c55b4677850e 0x1abe28f852106aa 0x1b5c02f8d7108a5 0xf7435781eb03e6) (w 0xe3c6988af308b2 0x12ec21f85491046 0x203c47486410cea 0x219c42e87eb10a6)) (q (w 0xcdc3e982870312 0x11a4392454981ee 0x85c58488688de7 0x218c48582cd02c6) (w 0x19c0da8381093a 0x163423a83850dae 0xa1c42e88e90c82 0x28541fd479d8fa6)))) (q (q (q (w 0x1b5c0338381059a 0x11641c28399090a 0x7cc27a86d6913b 0x105c39286af014e) (w 0x116444e88d305da 0x1fac429880f0f3a 0x20cc2a4868d0312 0x237c31688e90cea)) (q (w 0x217419b87d3050e 0x12ec21f80f710ce 0x1abc33b88228d5f 0x203c41984bb087e) (w 0x1f4c433885d10a6 0x9b225dc0f7066e 0x2940b9822d01e2 0xf246b98b4104aa))) (q (q (w 0x28e2078c0d9043a 0x21041e3841305c6 0x204442a87490206 0x154191467781b2) (w 0x1d241b7847105fa 0x210454c82cd05f2 0xf1c1de841507ba 0x27641c78d3115e6)) (q (w 0x190430e86771046 0x36407888e911be 0x152434680890976 0x62419b87d3050e) (w 0x3dc43388530efa 0x626379845281e3 0x3c4191c12d0e91 0x3202078c0f70fd6)))))) (q (q (q (q (q (w 0x33ec1e140f7875a 0xef60058b82866f 0x28da238c5e91365 0x114c25dc3a50642) (w 0x19de0518a7e8a93 0x1f62357c75f16c5 0x33c56d46f39762 0x1cfc09687e08ebf)) (q (w 0x227612b8c9a8f3b 0x228619d897b144d 0x35b22abc17f0aad 0x22d60f381e9032e) (w 0x554128842f0449 0x12b42738bf102ae 0x2cd41e88a0284a3 0x144b8442f800a))) (q (q (w 0x14fe2a5853e91a3 0x152e15882b306f5 0x23c615a82b10815 0x2d5a2bdcd450af5) (w 0xbbc53685f30296 0x24be5428cbc920b 0x31da1dec33d0779 0x59c45849479946)) (q (w 0x2f2a4b3c7b510b2 0x2d724b8c145029e 0x23aa4bdc86b11e2 0x4c4e44987836e) (w 0x26fa4f0c2b7056a 0x27a43d04a0785e6 0xc40168410941b 0x1cdc51887429423)))) (q (q (q (w 0x4b43f24a538e76 0x1cec09687dc94bf 0x297e52f874294db 0x2e7253ec1250db1) (w 0xe945184a7f8956 0x59c2e681da958b 0x260433045cd8b22 0x294a56dc3a50cc3)) (q (w 0x27c3944ae78206 0x2a5e2c88a968e53 0x20f252eca5d0e85 0x2c8e40a8b03871e) (w 0x1bb2175c2eb06ed 0x27c2a04a6794ce 0x297259ac40d1392 0x35c59a4a5d8206))) (q (q (w 0x2b9a5a1c3a5081a 0x127459a4ae7850e 0xe94206866101ae 0x237c4868d2515ce) (w 0x2cd62c8826f050e 0x2cd252ec59114b9 0x2cd6235846d08b2 0xe9452e86350d49)) (q (w 0x11b414384590cc2 0x345a52ec59108d6 0x12741378ae71686 0x116459a891514ba) (w 0x29b45754a5d986a 0x116452e8815107a 0x3d252ec591050e 0x2b32573c0a701a2))))) (q (q (q (q (w 0xb0435b4b358ace 0x1cdc1c787448d6f 0xa1c2c681031687 0x2c0c2c64b5d8b22) (w 0x20542c8828708b2 0x2b42581c45916ba 0x239c5274ad181b6 0x11dc53784d50846)) (q (w 0x1c6438787210e3a 0x190433a87130e4a 0xd242c8828711d2 0x1adc53883e708de) (w 0x29742748459166a 0x11de3ce8a7488df 0xb345fc837707e1 0x7ac0f78a5b0526))) (q (q (w 0x19d44f885210922 0x23a448f84d500e6 0x1d243a28b430ace 0xfc5738cb5025a) (w 0xa1c0998d1710ee 0x2cd4162846d0242 0x2c0c237826f08ee 0x2c0c536859114ba)) (q (w 0x1044019818688df 0x11de24d82e90b46 0x1ade110874d1291 0x1f643d38bed0dd9) (w 0x260456288488e9b 0x11646ab48e79032 0x23a62378415050e 0x344c5378a670fb1)))) (q (q (q (w 0x239c51788bf1293 0x28ba4c0c591082a 0x25262c884151292 0x22fc40c8a6f1099) (w 0xa1c22c84151292 0x11be474846d08de 0x1cd2474c9610525 0x11bc3fb89498206)) (q (w 0x1c3453e870088df 0x299e237870a94bb 0x29c636781670d75 0x2e6c3f185cd0f41) (w 0x6ac3ae4a7d98aa 0x17a40b54ac5842a 0x2c0e06a8ace82d7 0x120a3a6cd1d0e99))) (q (q (w 0x2b1413e4b5d816e 0x60c3ca4ac584fe 0x189e1d286268f2b 0x2d8e3dd812d0e5d) (w 0x217a5bcc1a30501 0xbd44444b81871e 0xdbc1938b80970b 0x191a5c0c59106e2)) (q (w 0x2a541b8464783de 0x2a562c883271462 0x290a5cec1b7028d 0x17a413d8a650a72) (w 0x1dda5f6c1b902d6 0x30fc3a0477784b6 0x59c3da4bf782ce 0x6ec69d4c3590b2)))))))) (q (q (q (q (q (q (q (w 0x311e2378cba987f 0x20da23bcbf508ed 0x186c54a48e791ce 0x17946524a958ade) (w 0x2c456945e58b22 0x16cc29285410bce 0x164422c8a31074a 0x164468f858c95a7)) (q (w 0x2f4422c8713057e 0x160c3bb85f098ef 0x206c26a87a71866 0x32064118ceb103e) (w 0x191a641c25b121d 0x191e3d887b509aa 0x217c51889811519 0x260612d890f107a))) (q (q (w 0x5aa546caeb10cd 0x32043a6878b05d6 0x11644668d248e9b 0x2b4c42f478b8b22) (w 0x116412d8c83107a 0x198c4b348cd893a 0xa0432882030932 0x193416681bd0b02)) (q (w 0xf2421a82eb0822 0x30c05e85250df6 0x59c2f280b1016e 0x1dd440388590e8a) (w 0x148c22c825b1906 0x1644a145e589d2 0x31243a481ef15e6 0x1794323466390ce)))) (q (q (q (w 0x10d456d45e58cc6 0x11640968d1714a6 0x250e096872c8c8f 0x5ac5c284e11589) (w 0x2604657881e89c3 0x2a3441149678b22 0xba427080e512ce 0x11b422c88e714ea)) (q (w 0x13862c88567159a 0x13843d38aeb0f69 0x164463b8c4708b2 0x394466866289c3) (w 0x1d343c582eb02d6 0x11b427088e714ea 0x164422c8c4718ee 0x1eac51887b28cc7))) (q (q (w 0x29d41d2874d0cc6 0x116424e88e70a76 0x159463b8c4708da 0x1794640466389c2) (w 0xd0c53a894f01ca 0x13843318a2514fe 0x31dc623846d08b2 0x29d2270c5910ace)) (q (w 0x116456688e70c8e 0x13842b3846b08da 0x4b452945e598ee 0x116424e853b074a) (w 0xfc57383f08c8f 0x29d468b843505d6 0x17943238a2514fe 0x159427081210266))))) (q (q (q (q (w 0x138663b8c4708da 0xe9451784150cc1 0x16443ec87e51462 0x2fd45f684768bcb) (w 0x325a23bc7dd0bca 0xbac292816b0162 0x2b4c51889e9074a 0x1f8422c849d0fca)) (q (w 0x253a2f2c5910fb2 0x11b42f485670686 0x13542488bb68687 0x159c3f3807315e6) (w 0x17941a180e502ce 0x11b422c84770fc6 0x1f643ee8c4708d6 0x1f8453a87a10fd6))) (q (q (w 0xd0e2c88c7709c2 0x1f92235c5911529 0x1d645cd846b144a 0xfc0b58ae701ca) (w 0x4cc68b843505d6 0x1f6453a83430242 0x116427087e10fba 0x164463b8c4708da)) (q (w 0x2fbc3a1434386c6 0xba4555819288d7 0x2b4432080f1091a 0x11de2c8838f152e) (w 0x232448788e90f95 0xc6418686e504be 0x1f3c1c78477086a 0xc9c5338a7516c6)))) (q (q (q (w 0x1f043e987bb0f9a 0x11bc22c87c90f8a 0xd0a23bc5910686 0x231a23bc4771436) (w 0x64c3e7825f09aa 0x2b4417584150dca 0x29d459a80f10f96 0xd0c22c8a6708da)) (q (w 0x1f4c3dd87c908ee 0xd0c50d859108de 0xadc15a8ac68327 0x3640a341938326) (w 0x47a1a1c25515ba 0x16441fd411f8b22 0x11b62c8848e87f7 0x1122237c5910915))) (q (q (w 0x164424644498b22 0x12262c8848888ef 0x10021ffc59107fd 0x16441fe44018b22) (w 0x122e2c8888687fb 0xdba1b6c59106d9 0x16441b8436f8b22 0x12362c888e286e3)) (q (w 0x22b2247c591098d 0x164451744c78b22 0x159e2c88a1889c3 0x295a2f2c5911191) (w 0x16442d246478b22 0x16ce2c885b28b4b 0x1a92330c591123d 0x164446f46638b22)))))) (q (q (q (q (q (w 0x15be2c8856e8d4b 0x2ad23a6c59114c5 0x1644559478b8b22 0x183e2c8860e8f93) (w 0x392443c5911ab1 0x164459640e58b22 0x231e2c888d2915b 0x2bf210bc591042d)) (q (w 0x164428448c98b22 0x23362c88bc28a13 0x22da2c6c5910b19 0x164414948b78b22) (w 0x234e2c88c448527 0x322a46fc5911265 0x16445b448e38b22 0x23a62c8893491cf))) (q (q (w 0x3142487c591192d 0x164464e491f8b22 0x24d62c88ca89267 0x30324b3c591195d) (w 0x16446a649818b22 0x28662c88c0093d3 0x267a517c5911a69 0x1644649499f8b22)) (q (w 0x17662c885d89463 0x74a078c59101e1 0x164469841d38b22 0x16662c8859894a7) (w 0x329248bc591122d 0x16446b44a578b22 0x52401681e88b23 0x24c2531c2190492)))) (q (q (q (w 0x7940724931805a 0x29fe31683fe94cf 0x251e61b89470e59 0x308a469c8d30f3d) (w 0x79c0724a8d806e 0x2a5e06886a0952b 0x1b1a494c9290801 0x13c08f46c798c2)) (q (w 0x234601688d09567 0x180a55aca111209 0x1282212c4250856 0x1e540f18bad035e) (w 0x34ac1b7442b83ee 0x2a144a584a0958f 0x9545048c13032e 0xe02566c181140a))) (q (q (w 0xd5428f4ad380c2 0xe54320867508ee 0x2bae06d868895b7 0x11da57ec05906dd) (w 0xe82596c38708ba 0x65c6464b3586ae 0xc00580de96d3 0xf6404a85fa970b)) (q (w 0x2f0e080883e976f 0xf8e1f1808b0bf5 0x76404680211351 0x17ee2d6858f023e) (w 0x11da5f6c3c7147d 0x6944364bef92aa 0x2cc04580e690db 0x17dc2c78cc28117))))) (q (q (q (q (w 0x300609687468167 0x106c352890d0911 0x42443e80fc981b 0x300660087e8986f) (w 0x311607a887d010d 0x15aa623c06100fd 0x16b408f4ac39586 0x166a630c62f18a3)) (q (w 0x279a2cdc26f0ef2 0x11b423784db07c2 0x22ac486855f0aba 0x97c2c185f10bea) (w 0x11b44aa836e8beb 0xe5c44a4955871e 0xc4c1868a26912b 0x31540f8888c93cf))) (q (q (w 0x31de09a80f4911b 0x5cc1268a6304a5 0x4741b84a638372 0x46c200862b0c36) (w 0xb541938731023b 0x320e4d188b49903 0xa1c3dd89690fc2 0x324e07787dc9917)) (q (w 0x25a40bf89130289 0xa1c3dd83630fae 0x25a414387bb036e 0x19fe33f8530992f) (w 0x326e64c80690291 0x327616689611761 0x1afa2e8c5d106e1 0x252c0fc87e70726)))) (q (q (q (w 0xdc41b783270fca 0xd8c4b482870f76 0x18a408d84009947 0xeb43988ca30c32) (w 0x25a40b98ae50fd2 0x46e14387bb06c6 0x2ec464e819918f5 0xc9c08e46198fae)) (q (w 0x46c02485eb0fca 0x1f6c1d687310c32 0x25a40b98ae50fd2 0x46e14387bb06c6) (w 0x1d6208ec9b90705 0x5cc64c89dd1852 0xa1c3dd836312d2 0x1ac61587588c33))) (q (q (w 0x1eec4b481b706c6 0x308c4ae49b9850e 0x1cac3b9811d1202 0x6dc0dc84a11372) (w 0x10fc08d87d90c32 0xd8c4b4817315ca 0x94a08dc2870f76 0x1cae4b4836302e6)) (q (w 0x25a40b987d716e5 0x1eec0db872b06c6 0x1faa395c969050e 0x19d44aec52109aa) (w 0x1f9c19084f31322 0x2fec0f5897d070a 0x27c0a4866d00d6 0x1f5c3f0824d04a6))))))) (q (q (q (q (q (w 0x1fa424981b70346 0xd8c4b4817315ca 0x13443f182870f76 0x1f9408d87dd0e56) (w 0xd8c0b98ae50942 0x19b64b482870f76 0xd12395c21915c5 0x1cac12649b98142)) (q (w 0x5cc57281b70cda 0xa1c3dd836312d2 0xd8a336c11b0fba 0x7a2498c9691262) (w 0x30a4498875918d2 0x46c3ee817315ca 0xd8c33682870f76 0x25a40b9825312d2))) (q (q (w 0xd04531466d86c6 0x19d428f8505129e 0x1afc1c9836f12a6 0x7e43f387d9193a) (w 0x186402481eb0332 0x19b40dc85eb1296 0x1eec3eb811b0fba 0xd8c4b48173050e)) (q (w 0xa1c6c187ba8237 0x94c06d836312d2 0xd8c4b481730236 0xc6c183628237) (w 0x5ce4b482870f76 0xd0614382790f75 0x19f4515844d0939 0x309457287590302)))) (q (q (q (w 0x19b61d68c808c33 0x359c52187db0fca 0x6043ac87e3093e 0x25a414387bb02fe) (w 0x10fc0b9836506c6 0x36c3ac49318fd2 0xa1c3dd8d67129f 0x19b426887e293bb)) (q (w 0xd42f587e50942 0x25a414387bb005a 0x27743ed8bfd0fd2 0x1eec3eb86191262) (w 0x5cc1b18969050e 0x19b412783628cdb 0x86c498825294c7 0xa1c3dd866d14c6))) (q (q (w 0x94c1b1466d86c6 0x24c40bf84709263 0x24c614387bb0fae 0x26e2531c36312d2) (w 0x17ac395444d889a 0x11343ac817f005a 0x1eec4b4836306ca 0x1d640bf824d050e)) (q (w 0x298c30c89dd089a 0xd940b9866d0fba 0xd8c4b482870f76 0x6ac609824c889b) (w 0x46c3f0817f1932 0x25a41b1844d0fb2 0x1f5c5c382870f76 0xd0208dc2870f76))))) (w 0x6dc03481e90492 0x25a414387bb0236 0x24c422687d906c6 0x8dc36312d2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(40,127001244287006),(46,193138595101796551330933891078),(56,113261375783055),(57,8707921672962785788108),(69,84628054252200188509888531),(75,916177787583101432530488442964),(86,134706483552362),(89,8782736489772668334277517509918734),(102,118477903405421912725274630),(114,11677450286),(118,8117544761522809675927),(119,12618090910408166268950),(120,15436537990),(121,55616380669045303061651592),(123,111829881547431942942285874),(130,3320711202731244797958),(141,12348555327),(142,8634058125027579117706),(143,10551816850933027094542),(151,10201727009),(153,1179681),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,26911473698),(167,873791246241448070),(168,873793445264703622),(169,873797843311214726),(176,107214464712872),(181,1094481374629716102),(182,3689592034413173293062),(183,1324114368627269638),(184,1324114369164140550),(185,9328656447),(195,8523413684433464967302),(196,14698496120),(197,1035927981128999046),(198,1035927981531652230),(201,1094496220117393614),(202,1089998118585032911),(211,163831125229611),(212,163834346553387),(214,601694174053664785228046057536),(218,1058466322915647630),(223,837765199746654346),(224,1053937981860438159),(225,1053944578930204810),(226,1053944579064422538),(228,1094503917571096749),(233,8486326506313602703392),(250,4132521059414798778384),(254,11879694480),(255,1053968764360220736),(260,516126),(261,513446645296685062),(267,4243233078742872473638),(272,837769598330101906),(273,1089971177462849682),(274,1089973376486105234),(277,73450582456316567458594962),(279,1044962121572728967),(296,4908920073965484100296704517128338),(300,83567246254135),(304,65974523314200),(308,12416630936),(309,34156139369243293977493518),(322,6711361570),(323,516155),(327,15638077608),(328,10201276503),(329,12483674158),(333,115458788237401),(349,14499591248083033849922),(351,1277985),(366,12027664488512367419398),(367,12027736546106405347334),(368,12027736550504451858438),(373,8412683683695116361863),(374,14362542169),(379,1753174),(380,1035941177416278150),(381,71032878391039350506381512),(391,133606300934359),(401,8053596193),(402,11408982046),(404,1486237360290627659),(405,1058460275534569670),(406,1486246157188956235),(410,83571004612638),(411,465525387628749518235464580135478538813474),(416,97867943903295),(417,532372856547274895651708911754),(418,1053962723422486666),(419,1053962173263995018),(432,130306826453197),(433,1491007),(437,26599578134329822517215302),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(443,8412683683694915035271),(452,7516725281),(461,8412692695292820635790),(469,842269899086766219),(474,31243321878943707634555287773012210295862385197087),(475,12470512453668838203410),(478,1089991520709894283),(481,12618090910408166268998),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(497,247616118186611489771324874758),(503,133605831155925),(504,80273610948641),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(530,15052993573043099418649),(531,11437373169657520111647),(533,599232802376341099175820443793),(535,8929206034605582499975),(536,2434136767347830231678982132613144),(540,14564376728),(541,7626485626920758319577906935300162),(542,119310770569368),(544,1914089222441812010),(548,1558296054712647754),(554,968375087236694151),(565,1053962164874338334),(566,193519952724000),(567,193520221224992),(568,873801144329429126),(569,100949254004974105169363023),(570,1585317652208025617),(571,193520221159456),(572,28723126303),(573,10551929453568162258958),(574,3357663246472329019406),(575,23878056036510077672480790),(576,217903743633626957657296543758),(577,355810211233259542),(580,193520221225040),(581,1020099166546521173416250572832),(582,279240771163570190),(583,14508844000472858901004302),(586,194620672491619),(587,194621209362531),(588,194621209395299),(590,15705358563),(591,16242229475),(592,16242262243),(605,916185044643296820424549875771),(611,19647110820264355939139598),(620,36573880323514957749043234),(622,4132543606553617956898),(623,540489686490611746),(624,50583440965664),(625,15638249672),(626,15638249640),(627,15638003880),(634,990878239953158289),(635,8966104026902922125513),(636,130305953980587),(644,4464634540574997348384),(645,61579966644258),(648,130307833036972),(651,932341891634380939),(658,8412710711340798935190),(661,8523413693231168536719),(663,1878064824006098994),(671,133605092925618),(675,204517015437396),(676,7505387888438561375211149809434683),(677,13960339651),(678,96768768655499),(679,134706416484532),(683,70729798237272470224715911),(688,761200153763561526),(691,1585329197147226129),(692,8929061902373466046630),(694,36573843357957120254591001),(695,3473470),(696,1751936541212688390),(697,564559296720049967720033296521),(698,1769950939722170374),(699,3416435),(700,1787965338231652358),(701,127008761389254),(702,26039058466),(703,4206308040657774854162),(704,1823994135250616326),(705,11806425149669892284448),(706,1842008533760098310),(707,27448344610),(708,3449143),(709,279805883901577742343670726688),(710,50582904094752),(711,3547439),(712,1585329197147217937),(714,118211594018951),(715,3318031),(716,36574175403855696391241760),(717,16241877106),(719,3514649),(720,3547417),(721,127008761258150),(722,544999332492329016),(723,2547999),(725,3514655),(726,3547423),(727,26374602786),(728,3689754181594428039202),(729,3539006),(730,3187043),(731,27112800290),(732,101167351849095),(733,3186983),(734,19797934114),(736,20066369570),(739,11142315338119512449038),(742,3800308532600788828174),(743,7933036814229268979851),(744,1544778107864006670),(745,972895730972352647),(746,1751962931102638098),(747,963869287847886937),(748,4169432583403485921312),(749,9039994588188481601682),(750,2892087),(752,990878239953150097),(753,1400676665629884454),(754,36574175471417936736157721),(755,3547447),(756,12550791307),(757,1058448728514674830),(758,80273610948675),(761,7969961822627082592394),(762,20106885910746344139008949915526365209),(763,3547457),(764,3187015),(765,71946493676245762094934293854143373326),(766,14647165200672710262850),(767,3318087),(768,14942313105852063088706),(769,15052993570294320398402),(770,3318099),(772,10470162513),(773,3318109),(775,454634856505781752285016908601761049657410),(778,116560246309013),(781,3481935),(782,3514703),(784,91282533294896190184472590),(785,80273610948709),(787,972895727079022663),(788,3449175),(790,3514711),(792,129206173704365),(793,981864992377716826),(794,3416411),(795,3514715),(796,932341339932188702),(797,80273610948638),(799,1035908187906162790),(803,279253966913945622),(804,1089951383434608754),(806,80273610948720),(807,12322934004626561294410),(810,64987511112381206024683534),(811,4746623651983399795855580090941575),(812,11437373169657520209951),(813,14832853104),(815,1657452763560935472),(816,3440702),(817,3407934),(818,3416427),(819,3481963),(820,2974049),(823,1058460275534078091),(825,85771705991302),(827,116010826260627),(828,1040456873416392902),(829,8966176092744169619654),(830,116009685147786),(831,1860049874599952434),(832,91277847263391892178780174),(833,3449203),(834,30226318681666765529038854),(836,972895730904776839),(838,80273610948728),(840,7896044177063005339680),(841,1062978718233125003),(845,1053922586415644778),(846,16443400371),(847,1026941125121343682),(848,1094493471136465043),(849,8523422700980246069390),(850,3506238),(851,16376496221),(852,130307833077937),(853,396364600662482975),(854,64685206127272410331078795),(855,599232500034115663481835536518),(859,4381461043096104420541146531512456),(860,71032730817082911062605962),(867,963849490866233359),(870,810742502202146832),(879,684627416971264024),(880,100065759207481),(887,14362214489),(889,1035945575864393792),(890,1058470171944280203),(898,129208119345182),(916,102266997989527),(917,4908922546218674558772722462515338),(933,1094503917571096746),(934,827042477460455760500823244872),(936,819735405792378934),(938,837749804301860922),(940,80273610948672),(942,1026919683100868776),(943,7748456767556892696723),(945,129206509478058),(946,14315123807345938333762),(948,1040449725382910154),(949,6752197464743073595478),(951,1212449),(953,8634058125027780444298),(955,1042418959786412277015595376678),(957,133605831123122),(959,8412683685340961161351),(960,15089733922307694649350),(961,15839494261),(964,14942272563556993196038),(965,8296332496021207130562548075782162),(966,13577312602188029632529),(967,1058459725644292241),(968,6715425585332478287929),(969,129207851638971),(970,1040428282691068039),(971,15772115119),(972,1094503917571219669),(974,1876001),(980,73450582451812418142527634),(993,117660227149882),(996,1504253408134668358),(1022,70730683825120790760251596),(1024,8634058125577939419334),(1046,96768768655375),(1077,1094495120471548102),(1078,13429720619805338624043),(1079,95667176218673),(1080,1094495670428688586),(1081,1504246261309063238),(1082,1504264403250921542),(1083,15435874337),(1084,544999332425220152),(1085,196819561537571),(1086,1026942225639678146),(1087,16308986003),(1088,113813010628689),(1089,113813011112078),(1090,111225640025567413313937456),(1091,3383355),(1092,1044962120431952007),(1093,3383655),(1094,11142342353119804121105),(1095,1058459725644046478),(1096,586835264369383258416033947662),(1097,3383583),(1098,34155844131274920116633634),(1099,126458468450406),(1100,126454038577241),(1101,8965991420966902775942),(1102,824256598410469415),(1103,114363101986887),(1104,8670996655768946147526),(1105,10201464921),(1106,14631256184),(1107,932357836364963985),(1108,783720353071489158),(1109,3449209),(1110,846849518089030855946956030024),(1111,299615645461891771489036132384),(1112,11437526296992653131814),(1113,873801143792361606),(1114,68915671633582329186009230),(1115,4464634545523806371902),(1116,1094503917638443206),(1117,842273747042099351),(1118,3383599),(1119,8412692696941886718105),(1120,100617260548135),(1121,1058466873409683663),(1122,932356186829086859),(1123,48383880839200),(1124,522480785270915134),(1125,133603213631658),(1126,4464621029224211488785),(1127,1544783056068943903),(1128,1089990971020664967),(1129,4665414777546231610184400822984736),(1130,13872496542763753201752),(1131,932341891634348167),(1132,8412670175645416308881),(1133,3088695),(1134,1058459725174284427),(1135,544971292731113504),(1136,8744783628215627874498),(1137,4243233078743140909098),(1138,129205167079599),(1139,279249568330498086),(1140,463901001410535438),(1141,8486322025257252274310),(1142,36573843430029008950460454),(1143,1099006966704472251),(1144,14497276099),(1145,9664339998),(1146,981886985562406943),(1147,1288059732078305294),(1148,3481959),(1149,1040455771757142191),(1150,490950640211165218),(1151,1103514964042612886),(1152,1044962122311065775),(1153,963850593868234838),(1154,69823436044572409723961478),(1155,8670902062582974505095),(1156,1040450275608510671),(1157,8633913992245169733770),(1158,3514721),(1159,7600842219892030832662),(1160,990879889489076371),(1161,12550856851),(1162,13825064993),(1163,4464621029225822404656),(1164,91277699689437103546294314),(1165,1094475876802961555),(1166,1531947),(1167,2398328957001978265617),(1168,14698537165),(1169,3481903),(1170,113261912137782),(1171,3383607),(1172,1292580927314640918),(1173,1504264403250921486),(1174,3383639),(1175,8929264587446643253417),(1177,2914864804417272725521),(1178,3357699268669727825945),(1179,14351864157160289329175),(1180,1040432131183337622),(1181,1026942225773822146),(1182,117659958714422),(1183,2892119),(1184,98967590600734),(1185,100059920646177),(1186,1526756559844163590),(1187,117659959230487),(1188,13086974011),(1189,8670811988390934077609),(1190,14430003350),(1191,7932924193449842917440),(1192,1094504467595583658),(1193,3383631),(1194,4169360520860974448654),(1195,1044962122311000233),(1196,2744607),(1197,7674777888649368436870),(1198,13577312601638340919344),(1199,995408229000396939),(1200,1044962120432017583),(1201,1040432130981970062),(1202,127558852591655),(1203,4464621008333423632416),(1204,1425471),(1205,15503745190),(1206,13208413754460270542886),(1207,14697603155),(1208,8523413682232025497734),(1209,1053905541636317214),(1210,968374535332282392),(1211,873796744135131270),(1212,100616656593031),(1213,601708682971479263127449272524),(1214,8412701699742960730254),(1215,986401029074690196),(1216,2454453846526764071801098437378080),(1217,117570950840356346630758415),(1218,8412710711340798976150),(1219,69520134529876093897367686),(1220,842274297670213779),(1221,3481969),(1222,79168125919262),(1223,14295900304),(1224,3383659),(1225,1040445877024571527),(1226,6494024117452704669832),(1227,64987400504012844940984455),(1228,8486484158686758821927),(1229,968387732895285383),(1230,1794243),(1231,544992735422562360),(1232,113812742193233),(1233,12550873269),(1234,13651432850903882489931),(1235,129207784399021),(1236,450396248902615046),(1237,13872496542212319518776),(1238,128649974456375),(1239,936862532081139847),(1240,11437499272096421175318),(1241,873801144329126022),(1242,12550594707),(1243,1053944579064004651),(1245,14161502355),(1246,129207783759915),(1247,1058466322848465038),(1248,129207784038539),(1249,96718529974004236018909216),(1250,13577348635934461386769),(1251,1040455770481934478),(1252,8966135548799832473746),(1253,66524279136286),(1254,13651108582383788974135),(1255,8412701701392228221122),(1256,34155844131274919848198178),(1257,450396249506594822),(1258,14698561693),(1259,3689646082556168495127),(1260,8486470663288824971398),(1261,1094498968963571890),(1263,3247018814125625311254),(1264,133603750527158),(1265,129207314825423),(1266,79169199677487),(1267,1058466323519627465),(1268,4464621029226359275576),(1269,1630414672719790139),(1270,972895730905194646),(1271,133605361377482),(1272,3449191),(1273,1040449725315760270),(1274,118211594215559),(1275,59485407262742609572707879588695695394),(1276,927841582420713487),(1277,8523422703179806687382),(1278,14698561741),(1279,99517681959056),(1280,247615514129579597174357114886),(1281,968389382498336903),(1282,1040432681274695830),(1283,8671010166567827783815),(1284,12416557208),(1285,133605428519127),(1286,100065759199289),(1287,7158178967198247239814),(1288,118761685377159),(1289,1094477526070509718),(1290,14765744211),(1291,4021867640762111950914),(1292,1504245711217238030),(1293,16308986039),(1294,1094495120471548054),(1295,15772377293),(1296,113643491669308518970097698),(1297,133605831172309),(1298,15772115083),(1299,1058466322915647686),(1300,6715398548333900587023),(1301,1094498968359362743),(1302,828762948898070675),(1303,5801308944721869720671272428625942),(1304,188030850195478),(1305,127007620407462),(1306,500915750973232424705161973518060919259202),(1307,916185041101089603360561643579),(1308,1026941125658214594),(1309,2028466291749552967052931537059858),(1310,129207382008015),(1311,1040449725517127830),(1312,14765744203),(1313,71032730812578761746538634),(1314,129207784661197),(1315,129207784562893),(1316,87971467567251),(1317,8412701704141745488066),(1318,252563344724350999822212415494),(1319,1657386792527921231),(1320,1585333594590093344),(1321,508955141706596384),(1322,121510733201462),(1323,86441110967258649668608022),(1324,73146875099735434166681735),(1325,13208413754460270772294),(1326,10470228001),(1327,15704342561),(1328,932325396946477102),(1330,118761685926023),(1331,792727002435534894),(1332,114363102478471),(1333,932356186828890247),(1334,14630469665),(1335,508957341333971006),(1336,8486322008206566809616),(1337,13577312604387052888111),(1338,1026942224498704541),(1339,8486331036855090659496),(1340,68915671629080378624622727),(1341,824256049930616982),(1342,8486430115489485545514),(1343,1932092624492609558),(1344,896316943107408007),(1345,120956816400529),(1346,1040455771153162409),(1347,118207567044679),(1348,990909030171148445),(1349,127006881923177),(1350,109413756493959),(1351,12617969311018801094687),(1352,1040455772629491847),(1353,4169450606598625550368),(1354,792724803412279342),(1355,1094493471136489619),(1356,8929206035155875692742),(1357,299616854830487293131156373538),(1358,1666430276136091730),(1359,14698561629),(1360,1094504467595583690),(1361,10738704477),(1362,1630361895557636173),(1363,133605831139541),(1364,113652751966364216383438932),(1365,972895730301067417),(1366,133605830860978),(1367,133605830877365),(1368,581900735574761486513669161099),(1369,86441110967250403264217105),(1370,69823436044572409724002442),(1371,30226576990133590396829762),(1372,14698152093),(1373,14698561611),(1374,7158165463545855164550),(1375,129207382007947),(1376,14697603147),(1377,1090000866961424563),(1378,1094500066327388328),(1379,100953866267494516076961806),(1380,13624631435),(1381,16376365165),(1382,599232802892764369244948463766),(1383,1040450275608019079),(1384,972895730502393991),(1385,936862535235281035),(1386,133605830910133),(1387,15200409884801068564512),(1388,7637771781922016583734),(1389,1855545174051389472),(1390,968374537145409671),(1391,1040432681274720431),(1392,8929264583050610270409),(1393,73148646149317541103812746),(1394,1094477526137757862),(1395,65289927079803932852248712),(1396,8412710713539151020189),(1397,972895730905047175),(1398,12618090908207934595091),(1399,13651581526867331268658),(1400,8929061901822569136274),(1401,1585329197416046624),(1402,1040450275608289415),(1403,1765467132109578246),(1404,391857152744218649),(1405,54979474079787),(1406,12322785372643577421855),(1407,111229698818183583326920775),(1408,2332724718724998253256492586385414),(1409,1040450275608043655),(1410,65288746528717261354746001),(1411,14765236257),(1412,1094498968963309715),(1413,7158124910807975280774),(1414,247614002861602096447494873094),(1415,6643924998),(1416,30226318681666765529079842),(1417,2435231451799701569542),(1418,1044962122311327951),(1419,1058466323519676623),(1420,71032804635587153480974530),(1421,8670987639222433071242),(1422,68916852369334729495330955),(1423,109415461452963107158966287),(1424,1040428282691272873),(1425,119860592590929),(1426,68916852360328629752225986),(1427,569517707961641409315949715604),(1428,120410080764051),(1429,1026941125121343645),(1430,1585317101915709472),(1431,69823878752919380542677186),(1432,445886602833879058),(1433,3800479675433942835218),(1434,114912791191752),(1435,1040450824424702118),(1436,129757137756339),(1437,8966144560948097646786),(1438,1896072624640639014),(1439,1058460275534053515),(1440,1094493471136735379),(1441,13825089566),(1442,130307833036971),(1443,13208332681419164295238),(1444,129207314800733),(1445,968388282986668167),(1446,1040455772629557383),(1447,133605428519059),(1448,1044962121035997319),(1449,56220437682920203387068467),(1450,1089990971155439762),(1451,1040455773166624934),(1452,19949416089176351397003270),(1453,1103514961828012178),(1454,2914833287466285522969),(1455,69823804979453883109982342),(1456,1666447868322136114),(1457,12482723873),(1458,13208386729564038815782),(1459,837748699420827695),(1460,8929061901823307538601),(1461,11437499272096421175334),(1462,125908511481958),(1463,8670996655768946098318),(1464,1044962121573064870),(1466,127008760782983),(1467,1040450275608436886),(1468,12550815787),(1469,14698496157),(1470,1040455769877831815),(1471,8080637785668266156178),(1472,12323478933583866413070),(1473,1089991520709853330),(1474,117657945956491),(1476,1099011909875818634),(1477,13651113095330943262770),(1478,129207784546474),(1479,14351864159359312584710),(1480,13577312602188029493265),(1481,1099011915513651410),(1482,8744810635517526139046),(1483,4746653365566915461945481910894726),(1484,96768767614991),(1485,113253993013263),(1486,7158178969948368552070),(1487,12550774923),(1488,12550807725),(1489,12416393279),(1490,98967590600768),(1491,842272098110210112),(1492,12416606375),(1493,8523328107792261324935),(1494,8523413693231168536710),(1495,1094503917571063974),(1497,1094503917638443174),(1498,101716571013289),(1499,247616118444883924502450552838),(1500,995415378779332754),(1501,27112939559),(1502,13825605713),(1503,10470228057),(1504,119856968712281),(1505,1089990964241752083),(1506,8670956117324985655441),(1507,12322906976431257542726),(1508,73450730012249808406995078),(1509,127008760987814),(1510,8486321992267675230262),(1511,99516541018265),(1512,12215091263),(1513,1058470170803527855),(1514,1040445325188653191),(1515,1040455770549117063),(1516,792729753027223687),(1517,788210208870621214),(1518,96768768532615),(1519,6125540270296251815459789973307426),(1520,932325396946477086),(1521,1040432130981437511),(1522,1053944579802652841),(1523,13577348635934797389872),(1524,111225640025577860217970735),(1525,1896078671618916402),(1526,8523382168583599734931),(1527,184174372323360),(1528,15638143161),(1529,13355929156955920621615),(1530,1094503917571219657),(1531,8486186851289478258711),(1532,1058442681200550027),(1533,936862533691826311),(1535,828762948898177171),(1536,16241279009),(1537,1089997561312190569),(1538,1053968764226060393),(1539,4624869764775942602002249773301894),(1540,13208620924441847455814),(1541,13355924648408021327914),(1542,544986138285834302),(1543,968375087236792473),(1544,13651113095330339184727),(1545,8412557571359201657000),(1546,1026919682631073959),(1547,103367400738063698075312153),(1548,13872496542763753201720),(1549,1099011914909573335),(1550,1094495120471548039),(1551,8670811983992216232071),(1552,1040445877024596103),(1555,7932973744041330139274),(1556,102816619511955),(1558,1094495120404078731),(1559,810742502202212376),(1560,1026919682631098536),(1561,8486430115490425069607),(1562,1035927977369919527),(1563,4624906907208693519405783526310024),(1564,8633913996085943459883),(1565,73145620441881706022551584),(1566,12483526747),(1567,71032767692543465094471831),(1568,102264782659642),(1569,1035926881885814886),(1570,37887480772766443279360020708420886664),(1571,7674777867756701311112),(1572,1035927977906790439),(1573,1094500068475199638),(1574,1094495120404390089),(1575,8043199300386370977864),(1576,15975159608603635269646),(1577,532543),(1578,516143),(1579,9664077871),(1580,1035911484024561697),(1581,1099011913835569335),(1582,118761685672083),(1583,12322888959833724805134),(1584,12654745675335915978766),(1585,3689646084755191750662),(1586,68915671629080378624647303),(1587,117581244339748101895807014),(1589,1058466322915647503),(1590,916111901088998416896095567906),(1591,122406174417886809864421391),(1592,747805852612919974604967370790),(1593,1040432681274515591),(1594,6863017558368784269427),(1595,65287787225962336526409864),(1596,30225580672271335293075471),(1598,1324114368627269655),(1599,3383358),(1600,264950301604625735197659758655),(1601,8412557572458444800142),(1602,84122371072064),(1603,1094503917570941109),(1604,936862535235256395),(1605,833257200058630207),(1606,8929061902373466005673),(1607,65289705903524282327285908),(1608,100066027642937),(1609,103371200875429273300107286),(1610,65288746528713412862705809),(1611,94019451879487),(1612,932341341542989959),(1613,512565815771121345115649622159),(1615,788225053955334286),(1616,842269349196734606),(1619,824254950418817166),(1621,819734301381173264),(1624,3689740664197066539031),(1625,119859250954271),(1626,6107430971),(1627,14630256699),(1628,981886983012081680),(1629,1523770),(1631,206716307021912),(1632,119851062878239),(1634,14631256128),(1635,8043744286519219970071),(1637,6493974574008512921735),(1638,12027736552154121953286),(1639,1026923531659968651),(1640,6862846396840844943391),(1642,55617266144289887205113992),(1643,119854820974623),(1644,1532016),(1645,30225580726326075895046167),(1646,12482994207),(1647,15680196381248863199246),(1648,3763586180688917053446),(1649,6752197464743073595422),(1650,8634098644228005576842),(1651,13872496536164938293303),(1652,13208332681419566997542),(1653,927841584031473721),(1654,117658214146137),(1657,98967590600816),(1658,981834202427785288),(1659,7674750846159474008206),(1660,534845109737661303627906728072),(1662,102260688814111),(1663,8965941876967049003039),(1664,1026919682966642856),(1665,108203104088588605979025455),(1666,13651108582384393084978),(1667,119860593377358),(1668,10470162465),(1669,1053944574902657067),(1670,927843781712404495),(1672,119859250659359),(1674,10200817695),(1675,1245217),(1678,113259898937422),(1679,10469646415),(1681,119859250593823),(1683,981897980947316767),(1684,119859250200607),(1687,8965959893569615552647),(1689,990911777272397855),(1691,1040455773166624918),(1693,1022435325195247754),(1694,8117553796213345214663),(1696,1049452525919731854),(1699,1040450275608486038),(1700,1058470170803527819),(1701,133605361377430),(1703,1089973372056199199),(1704,4706083593994918287299230551261320),(1705,1040455771018895529),(1706,117657945636953),(1709,7158178974346951868550),(1710,1040455771018879144),(1711,1040432681274704047),(1712,487301631484064890391735115939970007236679),(1713,1837518131225526347),(1715,968376736571383955),(1717,7896048732895475589254),(1719,990879888885022753),(1722,299615645461891771488432029721),(1726,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c0bf82190289 0x325c1a0444d84a6 0x1f921a0c36304aa 0x10fc1d68c811486) (w 0x18663ec82870f76 0x18643ee87970e55 0x1f8c24f8c8b00d6 0x52408d824312d2)) (q (w 0x86c3f482190fae 0xfcc14387bb06c6 0x2e8c1a0821b159a 0x1eec4b483630236) (w 0x1f9a30cc7e1050e 0x46c12b855f09aa 0x124c33f868e8cdb 0x252c3f587e50cda))) (q (q (w 0x10541d28ba7032e 0x1fa41018a110b2a 0x1f5c0a48acd0fc6 0xd0410d820d0432) (w 0x25a41b1811b1746 0x1f6c3f082870f76 0x25a43f088b50c32 0xd0408d8243041a)) (q (w 0x5cc14387bb06c6 0x46c122827c82e7 0x5cc14387bb06c6 0x5ce4dd83448237) (w 0x9b2121c18109a1 0x98c12743419346 0x19b631683c28c33 0x39233fc49310c5)))) (q (q (q (w 0x1c603472b83b2 0x8143e74931801a 0x25a63708a0c9297 0xdb23f9c8f10fe5) (w 0x31fc56b49b99482 0x2836629811a93bb 0x1ca531c41d118d 0x142a566c4fd06ae)) (q (w 0x198256bc4f3069e 0x7bc2c54b738d06 0x2e8e4c5856e970f 0x1f625d3c1af1861) (w 0x262c4424bb199d6 0x1232442c56f13ba 0x6bc64f41238246 0x14be297866297fb))) (q (q (w 0x301e09f814309e5 0x1a92611c6670add 0xcbc5974c258b56 0x2cbe46c837f0702) (w 0x11da615c0a30445 0xe3c2364c538732 0x31ee0c18c9898d3 0xdb4640c61d0d49)) (q (w 0x325e491856e9917 0x180a64eca5b0fc5 0x11ca64fc4170832 0x29fc35244739902) (w 0x231a651c2d514ff 0x644d44ca5850e 0x6608f80e90116 0x2162045ca0107f5))))) (q (q (q (q (w 0x20242384a018926 0x32a6129847182fe 0x32a44268bb5199d 0x2b5c2774cad836e) (w 0x15bc42c86670926 0x6e442f84a116ea 0x1dd445a827f0346 0x8345068865109a)) (q (w 0x32a465682190c9a 0x33ca56bc4711426 0x952654c26304ca 0x62238c47115ae) (w 0x494352859f0b56 0x1dd44038745141a 0x153256bc7e71096 0xd0c6b54cad832e))) (q (q (w 0x65c4048bb517ba 0x11c41238245195a 0x802654cca919e6 0x32b62a681e900be) (w 0x9e2654c9a31951 0x32a40d58471048a 0x1f9c12f8ad6848b 0x2b5e37d882f0842)) (q (w 0x9344bb80d301b6 0x20240db88670162 0x32a613f8471048a 0x19340678d6715ad) (w 0x219c0588ca902fe 0x9fc2388245036e 0x11c65068662848b 0x13ca56bc62d0d49)))) (q (q (q (w 0x331c39d4c239846 0x1eea654c3c307fe 0x1cc2657c7d304b6 0x76265eca0d13ba) (w 0x1e82661c163192e 0x7bc0ea4cc9818e 0x33ae18983a299a7 0xaac15784ed1005)) (q (w 0x10041eb83b699df 0x1546314cf187fe 0x336e66d848c99e7 0x336a025c04b18c5) (w 0xa5c1044cdb99e6 0xa5e19d8ab08413 0x5ca558c35700fd 0x24fc23641738016))) (q (q (w 0x2d1413f493f87fa 0x220e19d888299e7 0x15aa67dcc4118d1 0x11a42288ac307d2) (w 0x1dae069876a87d3 0x1792687c5c50351 0x1ec08845e5871e 0x344e02c837080f7)) (q (w 0x2a5268cc04d091d 0x15aa54ac1eb03de 0x11ea68dc4b1095e 0x1982494c0c71252) (w 0x25bc1fe4b3d967a 0x25be330862909c2 0x1f6a690c585193d 0x2e2c41d4c939926)))))) (q (q (q (q (q (w 0x349662a86a49717 0x256652b89591a25 0x34ae0908109057d 0x4ca59ac3151669) (w 0x1282696c12100fa 0x34c65ab89f3067e 0xdba69acaf30e41 0x268c6184d398726)) (q (w 0x1246284d3f8322 0x260e4c1848c98a3 0x350e15882b30705 0xd5e1c183570701) (w 0xe026a2cb7500d9 0xe941fd4d4d80ce 0xf2406c84129aaf 0xbc6974d5985de))) (q (q (w 0x52c15a8a2a9a5f 0x3dc3ee4a2b828e 0x1f943f187db0fd2 0x21e09b80869acb) (w 0x168a6b3c41b11a9 0x22ac6734d698306 0x35b610582409ad7 0x11b26b8c41b08dd)) (q (w 0xb0c5254d738836 0x15ac1ad85109497 0x114422981ab0d3a 0x4da288c27f04fa) (w 0x20e04180810076 0xafa09bcad312b5 0x29041b84d7793aa 0x2e226bcc62b0c36)))) (q (q (q (w 0x34c6714b898016 0x34560718d1499c7 0x295a516c2631459 0xa5448c4a578532) (w 0x17ce47885f29233 0x334a175c2c105d5 0xb245254cd38516 0x28be14c8a2e8593)) (q (w 0x24c2525c2b11649 0x129426e416182c2 0x4de001813689bb 0x2eda093c1271269) (w 0xfcc6544931855a 0x2c061568b00926b 0x17ea487c11b121d 0xa2c059428d851a))) (q (q (w 0x17d621685f48167 0xbaa2fdc1b903c9 0xa542e642eb858a 0xa5e0078296852b) (w 0x9422e6c28b170d 0x9c0d042518632 0x6640358d408633 0x2226179888917aa)) (q (w 0x20b24e5c9cb0e59 0x23645a5482d83d6 0x1045088150964b 0x150c2d241c18382) (w 0x2ede5518448970f 0x2f56372825f0fa5 0x2c864ab81991641 0x32a61e4821f0a81))))) (q (q (q (q (w 0x1ba53dc18f14f5 0x16326a0c0050016 0x322a6bdc12b0722 0x43415f4c8b864e) (w 0x7cc4424d7f8242 0x360e19187ea9b03 0x1e7a6c2c9cb0e91 0x96c4334caf995e)) (q (w 0x1d226c3c7b50fce 0x1f9a6c4c7411832 0x1f8c3f586e70bca 0x9744664d8b8fb2) (w 0x1d2436d87450d66 0x219a6c6c7410e5a 0x24343524d8f94a6 0x1d140f986b29b23))) (q (q (w 0x3ce06880f29b27 0x207a6cac8bf15cd 0x17926cbc74500b2 0x344052425d84ba) (w 0x36660858cb28bcb 0x7a26cdc2d507f5 0x33c4bb81bb1936 0x326e5028adf0302)) (q (w 0x1f626cec33d1655 0x32b26cfc7e7071e 0x97c3a44cad8376 0x95c60786db8db6) (w 0x7dc0fc8940981f 0x332e0318cca9b43 0x1f943d989c310c5 0x1f9c4ae87e29387)))) (q (q (q (w 0x368e193836c92bb 0x369616a849314b5 0x8b607d822d01e9 0x315c36981290519) (w 0x1f9c3ba884b100e 0x36a60f7851e9b4f 0x20ec4128da51071 0x1fc0fe48259082)) (q (w 0xe0402189049b57 0x12f26d6c5d30ed2 0x97c3864d619ac2 0x363e6c788229b5f) (w 0x1b625e4c0051791 0xc043014daf9b5e 0xf7c52d85071b63 0x135460c84930a36))) (q (q (w 0x15f42dd816f13d2 0x2dac4d880210b0e 0x27c445585b30bce 0xa2463f86750cc2) (w 0xd2c1a984ec8513 0x36ce5428bca8697 0x36d61dd84330819 0xba45fa85f30b45)) (q (w 0x124c3e54db78936 0x2f343d94db98f9a 0x36ee20d88c6979b 0xe440278cdf0b51) (w 0x279c16545a99566 0x46c2d94b17962e 0x7418383e299bf 0x23dc07480e7047e))))))) (q (q (q (q (q (q (w 0x337c2d685a10bce 0x46c236846f06a2 0x10b43ab87d50fbe 0x46c6c880b71a2a) (w 0x25a43d087eb0dce 0x34406a875881cf 0xc1e5098cfc81d3 0xa543c481031a1d)) (q (w 0xf8c18387a087c7 0x12407287570faa 0xb400b811b09d2 0x2ebc3f187dd0e62) (w 0x3322183c02f0062 0x4ac69485a91a5e 0xf8e3ec86bf0236 0xf8a2d0cad70801))) (q (q (w 0x1f6c183806300d6 0xbc0188baf0fc6 0x14e447243078e62 0x1ac08187bb1486) (w 0x16543ee87310006 0x25a46c543e3860e 0x1c346bf810d026a 0xc1c0c983e300e2)) (q (w 0xbc0188baf1a5e 0x1c63ee873119fa 0x76a2d4c3990fcd 0x192c2e2858f0352) (w 0x59c2d4846d0f12 0x40c3dd8d2f0f42 0x1c403286bf0266 0x104420a83e301ca)))) (q (q (q (w 0x13a402487dd060e 0x5c3ab87d50236 0x2ebc39887e3005a 0x1632038c02f0062) (w 0xe1419d845308b2 0x1c4018811b144e 0xf8e1e28594860f 0x327c19685d11b35)) (q (w 0x320462f432d8c26 0x1eec3c0832d070e 0x46c49487a11426 0xcb63ab87d50fbe) (w 0x190408f83f508dd 0xdc430f89530b5a 0x115c228832108b2 0x13a4024832d074a))) (q (q (w 0x1cc401680170236 0x1f643f187db087e 0x2ebc03883e30de6 0xc1e183802f0062) (w 0x106c0898d7907fd 0x1bcc3ec87db0fd6 0xf8c398813300ca 0xbc0188baf00e2)) (q (w 0x2e92196c3070092 0x11a419643e384c6 0x1c60388307057e 0x2afa183c89b11c9) (w 0x27541e5875908d2 0x340a038c70d00e2 0x2244281432d89aa 0x4a43a243f589fa))))) (q (q (q (q (w 0x23122d4c7e70da6 0x241417785d1867e 0x22465b787dc8c27 0x1e663cc8bf50595) (w 0x13cc20e866908d9 0xe1419081a51a2e 0xe0c3dd890b01ca 0x12445068a1b1842)) (q (w 0x2eac373806509a2 0xbcc0c28baf0fca 0x1b9c68b8a628cd3 0x298a47bca0d01a6) (w 0x14544ae49539a2a 0x124c0b184ed097e 0x2eac01d87e30072 0x23e433389530dce))) (q (q (w 0x283463f856f0cea 0x1943f388f70642 0x18dc642844891ef 0xeb409386a50dce) (w 0x23dc3f2833b0fba 0xe143f48321141a 0x1d6403283830702 0x1c340558c7691ef)) (q (w 0x100420a80b90dce 0xeb4352862d0786 0x19450681b50fba 0x32541f14a638fd2) (w 0x13f41f5850f01f2 0x1f841658b17139e 0x106c3f54bf58fae 0x31dc56b83c298ef)))) (q (q (q (w 0x2be43738bf50fba 0xb2c531838506e6 0x1f6c3eb87e1111e 0x2834032849f0fd2) (w 0xbcc173802b006a 0x296c3f54a63859a 0x1f94249856f11f2 0xbcc3f187e714c6)) (q (w 0x1d6450688f7059a 0x23de39887e90fb6 0x298e3ee8cff0e61 0xafc05583ef01e9) (w 0xec63b846d0242 0x254c24e86e701a6 0x31fc32087310cd2 0x23641c28a0d09d2))) (q (q (w 0x230a334c7d70fc2 0x1c3469483bf15d2 0x236433487e50e62 0x286c3eb87e1073e) (w 0xbec65b46698eb2 0x264c1738a1b0f76 0x1943ed86690702 0xd1a17dc8f70eb2)) (q (w 0xb1c17d849d1446 0x23dc3348a691326 0xbee3ac80650fb6 0xbec165832f14c5) (w 0xb9c01b803504aa 0x23dc3348a690702 0x1943ed87d70fc2 0xc845c142fb8eb2)))))) (q (q (q (q (q (w 0x3302334c7e311c6 0x1f7247bc7bb0676 0x3924a9c10312fa 0x22343984a238aae) (w 0x694506856f1246 0x1afc3dd87e70fca 0x288e3ac8a0d1446 0x1f5c3f08cb51121)) (q (w 0x288c3dd875900d6 0x134c5a8895c9123 0x315c63f86750a42 0xcec53483850fce) (w 0x22446628a0d01ca 0x2f9a448c7591446 0x1f9c62b888d137a 0x19d450680e50d7e))) (q (q (w 0x31fc2b789230fd6 0x283450d87e3093e 0x288e5b98530937b 0x9542488a638406) (w 0xbc39889bd1a8a 0x1fa41d68759005a 0x26f64488a0d1436 0x315c57ccba30a41)) (q (w 0x264c26983850fce 0x25725faca0d16a2 0x31fc33a86bf0732 0x2fd462b87e7141a) (w 0x1d6450680e5137a 0x25763ee87db05f6 0x25744dec33b16fd 0xbec4488759120e)))) (q (q (q (w 0xfe4599821692bb 0xec43ea87df091a 0x13450687310266 0x9f410185310e62) (w 0x124c33185770d7e 0x1d642508b4d0fc6 0x28340728a1b0fd2 0x1f943ed82fb1122)) (q (w 0x24c5ac43f992ba 0x1d5c3ea823316b3 0x35925fac26f002e 0x286c2508b4d16e6) (w 0x19a25faca0d17ea 0x286c3f484a1169a 0x5fc64c81a317ea 0x22444ae87e507f2))) (q (q (w 0xbee506875905f6 0x1bdc62c825f13b9 0x148460288e310ba 0x29e40698bfb070a) (w 0x28341228c7f0cea 0x7ac64c81ab0346 0x12845a6806b03ce 0xfe60bf8a1b120e)) (q (w 0x277412f8c650df9 0xc841fc8c0110d2 0x6ac5068c8316fe 0x5fc0f381eb1932) (w 0x2dfa1fcca1b00d6 0x211442488e30642 0x32640d18a0d10a2 0x241c2508b4d02fe))))) (q (q (q (q (w 0x16c21fcc3f91436 0xa322d8c4a7069e 0x1d1c36a8669809a 0xec454e48459016) (w 0x238c0d189d304f6 0x211433185770926 0x1b1c25382af17be 0x68c0eb84f11846)) (q (w 0x163c072823304fe 0x15bc3338c070b66 0x5c5c183210266 0x286c50682fb07f2) (w 0xbec1fc80e513ca 0x7b433446c7941a 0x1b443a181290cd3 0x1b1c40188470ee2))) (q (q (w 0xbec1fc80e50b66 0xcec5c143f9941a 0x1a7a1fcca1b07f2 0x834136469f8012) (w 0x954129803b0336 0xa44463419b8072 0x231a148ca0d1a2e 0x34b46d486c78dde)) (q (w 0x3942b585050d52 0x34c01d819b02fe 0xe1403282f70522 0x176c5068c7f0cea) (w 0xe7c4de893b1436 0xdcc34f419b8012 0x231a0cdc39f0336 0x57439f812d0bae)))) (q (q (q (w 0x28340cd815f02b2 0x95c546419b870a 0x19417d819b0702 0xa46001800507f2) (w 0xafc4ee81eb0105 0xbec0cd829100ca 0x20e0028a0d0006 0x9f413f8b4507d1)) (q (w 0x248400289bd0106 0x1400183f91436 0x12843c98a688107 0xd5a0cdca1b169a) (w 0xa3c1d1819d0b72 0x2d4417981851466 0x674272419b8336 0xc5432b428f8336))) (q (q (w 0x209a148c0030582 0x128c41a884f1822 0x106c1fd43738952 0xe0418a84e287d3) (w 0x66c14785b9151a 0xe8c1628c12851f 0x66c24f8a77134e 0xd1c48383811436)) (q (w 0x2a341c1808306ae 0x29e20cdc0030b72 0x5540ac81790632 0x241c14781fd0336) (w 0xe0c0418357068e 0x55600185b9151a 0x22d408e820d1501 0xc035817f120e)))))))) (q (q (q (q (q (q (q (w 0x315c09989dc82f3 0x564100419b941a 0x32640bc81e70356 0x3920bcc06b02fe) (w 0x55412b81790336 0xc00282fb141a 0x3dc3a141558106 0x1d1207bc7410e76)) (q (w 0x21720bcc6d3009a 0x304a0cdc82b1ae6 0x12b41298255033a 0x1dd41f084d8851f) (w 0x157c6ba855d100e 0xd4463f868f04be 0x1d22162c8c709c2 0xb144198841024e))) (q (q (w 0x20c001800505f6 0x116c44a4127941a 0x1bc436e86e90df6 0x231c2708351024e) (w 0x2834331857706e6 0x49e1768d170106 0x1bdc162c25f0b31 0xbb4093885d10b2)) (q (w 0x1417d8a0d1a2e 0x305c3a441278006 0x20cc43488410dfe 0x283409380e48633) (w 0x36ac04241279436 0x23f21d1c0650076 0x95c63243f986a6 0x1417d81eb054a)))) (q (q (q (w 0x28342d985f70006 0x49c0aa83a30242 0x2045d081fb02b2 0x49c0aa80650076) (w 0x160c48b82608103 0x8cc0cd86c703de 0x16cc2fb8d25121a 0x7bc48b887683f7)) (q (w 0x7ec130c3890646 0x49c0718081070a 0x394001800505f6 0xbb44634081941a) (w 0x2eac50683851a2e 0x2044c981550102 0x139a040c15500ca 0x97c61741278522))) (q (q (w 0x95c1268319041a 0xbec68b82ed13ba 0x7ac6508003000a 0x329c352862d03ce) (w 0x554032808102fe 0x143d48a0d0106 0x329c0938b51093a 0x55460f808300ca)) (q (w 0x92a093c08102fe 0x7ee6808c1304c6 0x214441b85d70785 0xb340fd815f1052) (w 0x34c01d8a130072 0x3284352862d024e 0x5fc64c8ca703ce 0x1940418a0d0102))))) (q (q (q (q (w 0x19a42d9408182aa 0x5560028a58824f 0x33520fdc02d135d 0xfb403d420d84c6) (w 0x1fc46c80ab01ea 0xb9c21b407b80fa 0xafc3ce807a849b 0x48409980650076)) (q (w 0x1f9a03dc0d30012 0x155a148c6bf0ace 0x7bc2ec42e78006 0xc8e06d8a028633) (w 0x52a03dc07b1a2d 0x1a4a1c4c5031852 0x2844f143a3867e 0xc034898687db))) (q (q (w 0x13661c08712886f 0xe3c3048b4b0e25 0x1c4a271c721070a 0xe141c786091842) (w 0x7bc53345578e42 0x7bc4ee45d983d6 0x195e5c486a08bb7 0x27fa334cb030ce5)) (q (w 0x2214463415782ae 0x1a7e0f78c550d27 0x1a861c78725057e 0x1c2439282bf11bd) (w 0x21c422e87168d53 0x10a422c860305ee 0x161c39184230836 0x11414488c70b1a)))) (q (q (q (w 0x2fe42ec870b0e3e 0xa84358805f0756 0xe3c35481eb03e6 0x1c643848bd11922) (w 0x1c1c392870f0e06 0x7ac34942898d42 0xe3c07881810a9a 0xc3928a0d057e)) (q (w 0x1c3414486a10e0e 0x3424304869e8513 0x1c94034806101ca 0x1c341448713141a) (w 0x23e46048a948d27 0x324415f856f13ba 0xc392871d01e2 0xe0c166870d141a))) (q (q (w 0x231a350c2890e26 0x27cc38a841b057e 0x1c941bf83850d42 0x1a4c1448713141a) (w 0x14842ec870c8d27 0x59c07887088d43 0x25b40b181e901ca 0x1a841c28381059a)) (q (w 0x31fc2b7867511f2 0x1a86392871d09aa 0xffc04580c50e01 0x1c641ca83970836) (w 0x18a438b87250e06 0x1c541c082cd0cc2 0x1a8419e83850ffa 0x28340228043067e)))))) (q (q (q (q (q (w 0x1c4c34983330006 0xafc24542898512 0x31fc144870d0bb2 0x10c0228a0d0e4a) (w 0x24a2144c7210d26 0xbda349c2cd0092 0x169420a841b18ba 0x14ee29d85410a86)) (q (w 0x14f438a854310f1 0x324429d80a30792 0x14ee392870d17a2 0x106c350ca0d0b49) (w 0x19dc64846a98e4a 0x1aa438a467784ae 0x28c29e85430792 0x1c2a33bc70d0cee))) (q (q (w 0x87429d46a990fe 0x2df229dc6770a82 0x286c38546778066 0x1b62363c28717a2) (w 0x25e43588daf119a 0x79c0f48d0103f2 0x1b760bf87250e36 0x1824374c1f30b15)) (q (w 0x18c12b86f18d62 0x2abc15f86dd0b72 0x1c4447d871d09aa 0xa2429d86730e4a) (w 0x1ba236ec6c70e42 0x1c74358860909aa 0x1c843928b7500c6 0x1bc439046e9857e)))) (q (q (q (w 0x17c46b587148de3 0x1c242c582a509c6 0x1c8426a82bf1922 0x1ddc33046f78e4a) (w 0x135437b8a9502c6 0x1ba438487210e4a 0x19cc36386dd1922 0x271a37bc2890a76)) (q (w 0x1bdc38e81838306 0xa2429d86730dd2 0x1b7636e8c910d8e 0x33b20c1cb750305) (w 0xafc34f898109c6 0x148c392870f0e32 0x394144853b0ce6 0x1ba639086c70dba))) (q (q (w 0x1bde0c28db304a5 0x1c7e265819d1795 0x5f45d48aad04cd 0x8c429e473f8e3e) (w 0x1b6407c80af0c2a 0x2b3c26987150ada 0x19e42bd84c90586 0x1c6c0b18029006e)) (q (w 0x1cfc38486c70e4a 0x1ba438e86770dee 0xa6144853b0ce6 0x1e34090807d0d61) (w 0x1a542fb898b0b06 0x1c4c38a8ce70d32 0xbcc17a84d30332 0x13442658bcb0056))))) (q (q (q (q (w 0x1bdc3848c910052 0x1ba438e8b750cee 0x1c9436386dd01ca 0x1c84144853b0ce6) (w 0xe141c784d88053 0xa6014870c815f 0x3e618e819f09cd 0x1b620cfc2870d51)) (q (w 0x2f2406882bf04ba 0x8c638e87250e26 0x2b432b841513d1 0x1c240cf8c910462) (w 0x1c84392800501e2 0xa424e84e90e3a 0x94c648419f8e1a 0x246c339423184ae))) (q (q (w 0x95c6d78c9118e6 0x19ca12ec2890e4a 0x2844339431d81a6 0x105420d82f7033e) (w 0x1bc226cc2890e4a 0x1c1c3898067057e 0x1c2438a816705aa 0xa2433980f1033e)) (q (w 0x1c4a0cfc4b30e1a 0x31a437888af14c2 0x12fc0cf8005057e 0x1a5c445890d14b6) (w 0x135426c855f0d1e 0xa424887250966 0x18c358419f8e1a 0x1a7c245870703e6)))) (q (q (q (w 0x1c343928557057e 0x2efc54b82f689b3 0x14ee39284150836 0x19cc29d82bf0b31) (w 0xa243928c7f09b2 0x67c38e44d98e1a 0xdc54a419f89b2 0xafc06a858b0822)) (q (w 0x14ec17b867309c6 0x1c9420a841b177e 0x148226cc70d0512 0xb340b180af152a) (w 0x222c4c58a5b097e 0x13642af868f0d2a 0xa4248872509aa 0x1c92014c19f0e1a))) (q (q (w 0xafc386819f8b32 0x14ec33482f689b3 0x136420a841b177e 0x1c7226cc2890e4a) (w 0x245a014c4d90052 0x8c40bf870703de 0x34c38e85b9015e 0x324412e80f1151a)) (q (w 0x1c3401482571b5e 0xa639086c70e4a 0x97606880d50ce5 0xf1c38b827d1879) (w 0x1366144867318ba 0x79c0f58a0d0b15 0x1c3411885cd0e0e 0x97439284d5071e))))))) (q (q (q (q (q (q (w 0x1c7439087130512 0x2844567803705e2 0x97414d841109b2 0xa2420d8bbf05ee) (w 0x8c615f84150e4a 0x97650685db0e41 0x1c845068231033d 0xc74226419f8e1a)) (q (w 0xc7614487111312 0x3c2226c0d302a9 0x113433980cf140a 0x95c6d78c91063a) (w 0xa41448725033e 0x2cc2d9431d8e1a 0x16dc637872103de 0x1c643398089019e))) (q (q (w 0x2834144870f0e06 0x32443928daf0e02 0x5c63144d98e1a 0x1c6438584d909c7) (w 0x1c1c380870f0e06 0x231c057872089b3 0x19cc5468a0d0462 0x13646d782891312)) (q (w 0x1c946488257063a 0xc74383825d0e1a 0x60407840af8e1a 0x26242b484d90463) (w 0x32442dc8673145a 0x2bc0cf82571b5e 0x1c3401482890e4a 0xd5c1654029857e)))) (q (q (q (w 0xeec057c2ef16da 0x77c563419f9212 0xe5c4e841df8092 0xa26166896484bb) (w 0x2c7a14bc2970d71 0xc762b7848d0cce 0x1e6c26cca0d0bb5 0x21943f4825f0262)) (q (w 0x2252098c8690dfa 0x1384463845b08ba 0x116c1c586028a77 0x2cb421284e1118e) (w 0x33da212c6a5121a 0x2a0c2318ae911b2 0x20344288723026a 0x16441080490262))) (q (q (w 0x202c50685b3051a 0x213c3bc8c0103de 0x31e2098c79b0fd2 0x16cc14681311786) (w 0x30040f7880b141a 0x1de43cd87e9109e 0xede4a283b68263 0xdb2098c13110c9)) (q (w 0x1144190845917de 0x1de4093446388ae 0x1e6c506884f1016 0x4c436a87e91802) (w 0x155e06a8d468263 0x21a2098c1310e8d 0x3604434458b8852 0x17361cc8a0d118e))))) (q (q (q (q (w 0x166230ac7970261 0xb143f44657885a 0x184a162ca0d085a 0x105420d88310aae) (w 0x231a2abc131101a 0x19de6008669941a 0x19c1c082cd0d55 0x19dc1c283990daa)) (q (w 0x155e09888690aae 0x19de506841b14a5 0x21a460085571042 0x1a5660086768aaf) (w 0x222464d82570b31 0x1fa420d86951042 0x283440685570f6e 0x21a43a38c0110ca))) (q (q (w 0x173436a45578262 0x222430988bf0f1e 0x3004432880d10a2 0x4c42ab88310fd2) (w 0x1c8c2f086488aaf 0x11640f58bf90f2a 0x294c2c686d5110a 0x155c410838f0b9a)) (q (w 0x21a46008a0d0fd2 0xb122abc8650262 0x21a42ab86fd1802 0xa7451042c590ca) (w 0x14822abc84f0ef2 0x25dc47243f987f2 0x19261c288c68bc3 0x20845068a5310c9)))) (q (q (q (w 0x4c440688b28d2b 0x21941c2865e8d2f 0x38421b85cf162a 0x31fc33a81eb0942) (w 0x2c09881b70a2e 0x22ec30a8a0d0006 0x4c40db806903d2 0xe3c44288688a2f)) (q (w 0xeac43281eb0fd2 0x208449986950daa 0x2c46008a0d0a2e 0x283a1d5c1310e8e) (w 0x123402481e90066 0x2c40988a0d101a 0x208457988648a2f 0x4c42c6838517f6))) (q (q (w 0x283463f86411802 0x173c22c85108b9f 0x2f1a288c1310d2e 0x1d9424b838b05a2) (w 0x20842b886511846 0x11743c4845b088a 0x1de441f811d0202 0x1874430884f1016)) (q (w 0x173c2888a0d0d4a 0x1a5c00b8035005a 0x1d1c1d585170346 0xb42f545119802) (w 0x14442f085178066 0xeae098880d0756 0x2834058811f0e8d 0x213c3bc857c8a23)))))) (q (q (q (q (q (w 0xe3c1fb836e8b9f 0x89c49c45e194a6 0x231c21688688c2b 0x1612328cc01141a) (w 0x186c6d180550202 0x186c5e38db10ade 0x11408e465f8ade 0xc2421846958706)) (q (w 0xbbc42d84c112da 0x19844f888310ca2 0xf7422e865f1042 0x283460088c70b1a) (w 0xb343bc880b109e 0x130420d88688983 0x10fc0f381630d2a 0x1d1c430865f1042))) (q (q (w 0x231c2c683dd08ba 0x202c4278a0d1802 0x19c0f281310ef2 0x1de4430865f1042) (w 0xf74098884f1016 0x231c2c6874708ba 0x353a260cc01141a 0x17ee09880670bf6)) (q (w 0x194609881b91a9d 0x79402484451255 0x13042fd88210ca2 0x15bc30d81310e8e) (w 0x13066008a0d0b1a 0x1b5460085cd0fd1 0x12d452744c18982 0x12d628387c9154a)))) (q (q (q (w 0xb341b485110821 0xda660084eb097a 0xeac3e889830e8d 0x21d416684110162) (w 0x12d4527876506d2 0x202c3bc885b1806 0x19d433089f1109e 0x15bc333861b18fe)) (q (w 0xf7420a86a50b56 0x106c41884290b1a 0x300450688c710d2 0x1d342fc85ce86d3) (w 0x10a420d856f0c36 0x29045068c01118e 0x163422c83690966 0x21a4260883f10c2))) (q (q (w 0x2ada1b4cc01141a 0x654601851b0a0e 0x10a441883691042 0x213c40588690836) (w 0x16341ee8c7f0cea 0x13046008a0d118e 0x216a1b4c8610942 0x202c4348a35058a)) (q (w 0x283463f8675109e 0xf741b4858b09d2 0x300450688c70b1a 0xdc07842c590ca) (w 0x35c2088a0504a6 0x237c4ee87b704ae 0xb140f584150262 0x10b437e841b1062))))) (q (q (q (q (w 0x1fa46008a0d118e 0xf641fe42c590d2 0x35c081883108be 0x11340788a050162) (w 0x1bf42db860b0e8e 0x21a446f825f0f6e 0x13841a8859b0fa2 0x18a4098884f0ef2)) (q (w 0x277412b82c50cc2 0x20c21b4cc01141a 0x283461d841b01ae 0x21a416284851802) (w 0x113407843ab86d2 0xeac50288691876 0x12144ee82570262 0x300450682c506d2))) (q (q (w 0x1edc46f88688263 0x4c62cd8c010262 0x22ac43285190aad 0x4c41628a0d0cc2) (w 0x5fc118413190d2 0x4c609887e88463 0xcec178806b0705 0xda61398646858b)) (q (w 0x6040f186310401 0x10c02f8adf176a 0x134c0ef43ab92c6 0xeae1d5875883bf) (w 0x1e40838a5d0919 0x1cc466089e300de 0x2c05080cf0132 0x258c0f180490756)))) (q (q (q (w 0x1e5c3dd81810236 0x115a037c9390162 0xd0c4f18bad09f6 0x6ec3ac80a10302) (w 0x330449c806f0fae 0x1be39887970f76 0x134c3f58421133d 0x2b7426786e70fb6)) (q (w 0x95c037803501a6 0x60408d893915be 0x1d5c271875880df 0x1e5c3dd87df0faa) (w 0xb3468a848080f3 0x6740f389610092 0x27c2b4826d14f6 0x1e5c0c0811b041e))) (q (q (w 0x1e204cc0e300de 0x60404c8af1170a 0x1e607187db0f2e 0x1cc204ccc811a71) (w 0x77c290407980f2 0x221c2b786750c36 0x32da0efc1eb0726 0x1afc0ef87d913c6)) (q (w 0x1f6c20e80788757 0x258c0fb83aa80f3 0x28c6808ba50fce 0x1eec3f0811b041e) (w 0x1e143cb8b6900de 0x10760ad8cac8757 0x2da41d582250292 0x113403781810fae))))))))) (q (q (q (q (q (q (q (q (w 0x1e143cb80790dce 0x89c1328ba68757 0x1b9c1d58d5f03c6 0x1bc0c087e100f2) (w 0x6740d640798f0a 0x6046af81e317ae 0x2e940e58950835b 0x8440d681991a02)) (q (w 0x6043f08bb30936 0x32b44bb41ad80de 0x83c1138af10b72 0x6043f087d70eba) (w 0x72e3cb81ad00de 0xeae2628bf1081d 0x28c51f81df0fb1 0x8943f386bf0e52))) (q (q (w 0x72c0ad81f70ad2 0x1eec0c0811b12c6 0x1e5c0d68b6900de 0x83c4a78af082b7) (w 0x2da40ad81bb1a02 0x1bc3cb81810fc2 0x15dc682415b835a 0xb343ee866308fa)) (q (w 0x1f64248896113f6 0x1d7451f8a85033a 0x89c0d780491afa 0x357c0f181e70e52) (w 0x6b4098807902b6 0x46c3cb806f0406 0x1be3c281810fc2 0x2f2a03cc1810e3d)))) (q (q (q (w 0x1bc2508181125e 0x354c5ee415b8f0a 0x6ac609828f1166 0x6043f087d702b6) (w 0x1e1403784a11202 0x5440678a0882b7 0x1c7c56f41ad8386 0x60403784a102b6)) (q (w 0x2c846ae415b8f0a 0x1e140ad806f0942 0x33c09186e682b7 0x1d6410e89390162) (w 0x1cc40ad806b00d2 0xffa091c11b0f0a 0x30343f541af97c6 0xeac3ed856b08b2))) (q (q (w 0x25845ca85350a72 0x2f5c0188d2f1272 0x46c2a6875917ba 0x56c03787850302) (w 0x134c5d18b908063 0x6ee35f87e70236 0x6ec4b082cd0131 0x1f9c3c2811b03d6)) (q (w 0xc435f81230fb2 0x1f643f383931a82 0x24ca018c6bf0246 0xc450280b10266) (w 0x46c09187d90e62 0x262018c6bf0f0a 0x1faa04cc2cd0236 0xe6409981239b76))))) (q (q (q (q (w 0xbbc3ed86bf0236 0x6644b080990fb2 0x71c35f87e70402 0x60401881e712c6) (w 0x320c57240318f0a 0x26602487e11216 0x1f620ddc19707c5 0x1f5c398804f12a6)) (q (w 0x6dc3dd80450fc2 0x6040ad86bf0132 0x1e14018804912c6 0x30b4660403180de) (w 0x1cc402f87bb12c6 0x1c7c49c8d3b1436 0x56c1088adf0302 0x1e140fb81f9174a))) (q (q (w 0x18b40d740998062 0x1f6c21086a5133e 0x6ec37387eb0132 0x24e456f80b104ae) (w 0x7dc0fc8ba50422 0xc40ad87850236 0x357c1a081ac8133 0x87449c80cf00de)) (q (w 0x78c2a6815b0eb2 0x2643ca81810fae 0x2e1a0d6c7850062 0x2f943f58c5b0842) (w 0x33c3ed86e7035a 0x87449c83430142 0x15343ca82570eb2 0xc404c8d5f03c6)))) (q (q (q (w 0x1e140c0806f02b6 0x1522018c7d70236 0x142a037c9d508d2 0x23e45b288e70a2a) (w 0x124c611834f0ade 0x6b61778dac8133 0x4c20d7cc81178d 0x11743b241bb975e)) (q (w 0x276c09841c388b6 0x81450a852e838f 0x1b5c02788228397 0xadc1598bd283bf) (w 0x1d2409586d68403 0x89623a86d6841f 0x2ee37d80bb0f69 0x89e39085670d61))) (q (q (w 0x234a147c5410261 0x40c5b3434196ce 0x218c64588408687 0x17f45a381ae8757) (w 0x69c58985c305b2 0x19844f883271846 0x5ce3cb8172834f 0x18e031805f0d19)) (q (w 0x116430d8a411431 0x2834024856f1af6 0x18c36b88230e92 0xe3c433406382e6) (w 0x208c50680490756 0x1a32031c79700c6 0x18c034806b10fe 0x9941318c3082e7)))))) (q (q (q (q (q (w 0x1ee437f82190496 0x2c442a80c70172 0x115c22388408497 0x9f410180a30a62) (w 0x198461186830642 0x20cc5ab885d0926 0x1d2450688630496 0x9fc0f081ab0346)) (q (w 0x18c034806b0d1a 0x1e5c0b984a10262 0x1d24107848c82e7 0x2834031806702e6) (w 0x364c65e40638092 0x7866c281738e62 0x3e4273819d01f9 0x1484151899e81fb))) (q (q (w 0x31fc33a84db071a 0x357c1088da0833b 0x32743f3420f95be 0x1f3c52d87ca8497) (w 0x2bf451d836c8547 0x2544098438d80b2 0xcd619a87488757 0x4c21e2c3c50261)) (q (w 0x85409842118422 0xf8e29e8130842b 0x153a207c49b0261 0x226c09844218a46) (w 0x120629184a088eb 0x4c224dc5390261 0x148c11144a18a66 0xf4629183d08447)))) (q (q (q (w 0x4c2056c0ad0261 0xefc09843bb8776 0xf3e29183ce877f 0x4c21e9c52307a5) (w 0xf2409843cb8796 0x12d629b81308793 0x4c210dc21b0261 0x874098421f843e)) (q (w 0x13064f78130843b 0x4c224fc523093d 0x148c54c44c59426 0x139e553813089c7) (w 0x4c2275c8b90261 0x2a84098450b8ef6 0x14662918ae08a23 0x4c2299c86b0261))) (q (q (w 0x19ec09845359682 0xfbe1f781308a6f 0x4c227bc4f70261 0x8ac0984539969e) (w 0x14f62918af08457 0x4c22a0cb3b0261 0x306c0984549983a 0x155e46581308a9f)) (q (w 0x4c22b4caad0261 0x30b4098458b9392 0xc3e18781308b37 0x4c22dccc4d0261) (w 0x2b5409845c39896 0x173e5c481308b9b 0x4c22fdcc870261 0x72409845fd8e96))))) (q (q (q (q (w 0x65629181948393 0x4c2305c52311fd 0x352c09846319726 0x197e2918c8c8ca3) (w 0x4c233dcb090261 0x148c357453f8a7e 0x1aa629188d08d2f 0x10ba357c5231af9)) (q (w 0x148c128442f8a46 0x1b1e291892e84a3 0x4c21dec5230779 0x5ac09841938326) (w 0x1b5650d813082d7 0x4c236ccac50261 0x1ddc09846dd92f6 0x1bc64f081308dd3))) (q (q (w 0x10aa37bc52315c5 0x148c561442b8a46 0x1bfe2918b5a8dfb 0x4c2383cbb30261) (w 0x148c5aa47119456 0x1c6e2918d308e2b 0x2e0a38ecd590261 0x282c09847238a46)) (q (w 0x1cfe65481308e53 0x4c23a3cdb70261 0x1c4098474b8f32 0xdce291837280e3) (w 0x11320aac52302a9 0x67c098444d8a46 0xc1e1838130833f 0x4c23bbca1d0261)))) (q (q (q (w 0x148c61547799b6a 0x56e291815a8ef7 0x1caa098c20f0261 0x32ac35f420f90de) (w 0x1cae09a897e8a47 0x20f441d81a519a5 0x124c605478d8f8a 0x1f8c3ee87d90f1f)) (q (w 0x1e561e283448f27 0x7de0fc81f70019 0x1102370c6e113b9 0x2102220c56f0926) (w 0x23cc28f47998836 0x13545b2479b8e8a 0x1f743c682928f53 0x2682149c1630302))) (q (q (w 0x294c3e0478d8092 0x2b641c047b78f9e 0xe643d386bb05de 0x10f23e8c38514a6) (w 0x294c3da443d8582 0x1fa656b80ee8fc3 0x70a3fec12d0f41 0x138417f880b8ae2)) (q (w 0x1fa405f80c5118e 0x1ff455184e0901b 0x1cb41b18709082a 0x12440ca82f68ffb) (w 0x180c1ec88c9115a 0x1e9c2d785870c0e 0x1ed445b8c690f62 0x19043d1874f0f5a))))))) (q (q (q (q (q (q (w 0xd44352862d18fe 0x154c182841509c2 0x250c3d043d98f72 0x209e024848c9043) (w 0xc9c30b8635176d 0x20a602688e88c2f 0x20ae2138b6b0e5d 0x1222418c64108ed)) (q (w 0x31f411d4489872a 0x3c1f84833847a 0x4c6ca48378012 0x21160958014907f) (w 0x2cda424c41b13d1 0x133c3f1430d861a 0x134c1078d390972 0x1a9457c858f0c3a))) (q (q (w 0x1e1462b811b0b66 0x2be2107c6bf0726 0x27c2e143939516 0x1ca2115c22b038e) (w 0x1f2430744b994aa 0x1064352858d0c3a 0x1e8c3d68ca5082e 0x12e417b843f1042)) (q (w 0x13a41c7879f050e 0x112c2b545c38f6a 0x14142a185110c62 0x1ee41c78a930a12) (w 0x134c1fb88210f6a 0xbdc16a87b109d6 0x13ae2e182cd0972 0x142620a88210c91)))) (q (q (q (w 0x170e1d483e11191 0x183e18282d30979 0x1ec45e685c3156e 0x13841a887a30f5a) (w 0x27c420a8821118e 0xeb445646318cc2 0xf841ec85588c93 0x22ac3d187ad156e)) (q (w 0x16641cb83510cc2 0x1ee427088c70f42 0x10544108a0d0f6a 0x15662fc864887b3) (w 0x1eb417b83d90386 0x198431484e10f46 0x105441088c7072e 0x202a1ecc7b5141a))) (q (q (w 0x2c5c24687ab016a 0x120404480490e5a 0x6543e883810dc6 0xe5c1ec82ef117e) (w 0x105427088c70a12 0x1e8c3a787ad0966 0x28343d787a51042 0xbda05ac7b50f4e)) (q (w 0x1eb44b488bf066e 0x1ebc3d287a30e9e 0x18a422e845b118e 0x105450684e10cc2) (w 0x2a6a19bc7ab1042 0xcdc4cf85a5060a 0x231c3d1874f0f5a 0x283427087b908ba))))) (q (q (q (q (w 0xcde3d58821082a 0x26ac4cf8305156d 0x22ac3d187ad12d2 0x138446383510cc2) (w 0x22fc3dc8821082a 0xcdc21f87af0f4a 0x2d458b8630860b 0x4d435d83910f4e)) (q (w 0xc1417b84390ffa 0x10fc38487af0f4a 0x105441088c7066e 0x1ed205ac43d141a) (w 0x208420a88c70732 0x2d409a86bb06c6 0x34e205ac7fd0e12 0x26c1114305859a))) (q (q (w 0xcde13e810b0452 0xd8e41087e10f4d 0x2ca14fc29f1361 0xb9c07840b38162) (w 0x96c20d85988723 0x3c406d815487b3 0x10e612e858c82ab 0x237a22dc0db085d)) (q (w 0x74c0c587af152a 0x1b3458a80670ba6 0x314c20a8819070a 0x12b42708af308ee) (w 0x11e44868855141a 0x57c0ac8ba51282 0x1e7442684ab02ba 0x142622c8d1a8317)))) (q (q (q (w 0x2bac0e9418b8316 0x206458a88550f22 0x12ac2708af3082a 0x5645d285db095a) (w 0x19043ce815d02be 0x21340c580e518fe 0x12bc25886a7141a 0x5640af85d68317)) (q (w 0x2834270818b02ba 0x20a20acc79d0a12 0x1841f8415d83e2 0xef41e9415f8266) (w 0x2b5c1fe418b8daa 0x74e39c87490836 0x12ae1d280b1141a 0x1d143a486db0cad))) (q (q (w 0x345c4ba8731141a 0x1d22255c4ab01ae 0x23641be44ad8d3e 0x49424644af80c2) (w 0x12403087590dbe 0x2840588a0d0706 0x49606b840515d6 0x1232258c3850a3d)) (q (w 0x2c40998509941a 0x49602484ab024a 0x131a2d2c1211add 0x2af40f1825703d6) (w 0x49609283828c63 0x404611805313a5 0x1b4436a8493091a 0xcf419f86c91972)))))) (q (q (q (q (q (w 0x1b2c36080150d9e 0x142232bc321141a 0x123232bc657009a 0x283435f86a7809a) (w 0x1b3605884ab0266 0x12cc38d8a33033d 0x7b60f68d188dbf 0x7b4384c2791971)) (q (w 0x1b3436f81630492 0x195c482833d008a 0x4941c08133056a 0x284255840515d6) (w 0x18d423841ed8162 0x32cc09c8bb68caf 0x47a09cc657074a 0x1f142d985ad0096))) (q (q (w 0x4e43fa8767106a 0x1c240998a0d04f2 0xcf402281e90492 0x101457582b51616) (w 0x28340f680e50142 0x12ac092832101ae 0x18c4036404b8162 0x10c33e81470eb2)) (q (w 0x2c4099804b0092 0x2bac25580a1056a 0x9b2025c125080a 0x28415a814f02a6) (w 0x4e606b840515d6 0xad41c086df01e1 0x184123840515d6 0x3c209cc1390096)))) (q (q (q (w 0x12042028aeb032a 0xad41c088d90776 0x49419f804b00c2 0x2bac09c8abd02b2) (w 0x12e05082b5080a 0x198431482ed07f9 0xe940588a0d05ee 0x175c1fe41258096)) (q (w 0xe9450686610c52 0xad40a98151029e 0x2c409280d30ed6 0xb2a092c04b0142) (w 0xd5c2408a33077e 0x134415a89bf03f6 0xe0a09cc159005a 0x7b6001833d02be))) (q (q (w 0x2ee41e683eb1a55 0x34cc25541ed83da 0x62c1e683eb1772 0x62e050804b024a) (w 0x231409b838508ed 0x9260ac84ae848f 0x91c3258c510705 0xcf4506845308b2)) (q (w 0x28425581ed0162 0x12e092818b0096 0x25f4200804918c1 0xb341d282b5141a) (w 0x4960ac82f7067a 0xc2c1888c470265 0x49409082bf1b3a 0x102425580b102b2))))) (q (q (q (q (w 0x1b5465941258096 0xf4c1e683eb09ea 0x4b43f3418b9772 0x3946128a2e83db) (w 0x263c50686ad048f 0x62c36a81330586 0x2c409283cd07a6 0x28401a80df0956)) (q (w 0x168206fc04b0812 0xe944818125941a 0x102401a80df059a 0x12e05880a10096) (w 0x7cc20b8adb156d 0x106c36b8853044a 0xff451886ef0246 0x1a9463f862d121a))) (q (q (w 0xb2c17e813305ee 0xad40588a0d077e 0xe141ab843f074a 0x384016803503f6) (w 0x37e0ac804b0142 0x7ec06f898f079d 0x37e02580a101c2 0x62e431841b127d)) (q (w 0x1a42112ca0d0d49 0x68c298820504fe 0x62c0cd88e30926 0x1a0c1fe893d1a56) (w 0x1a9433086410c5a 0x23641f583bf18fe 0xad40588a0d01be 0xe144df82f7074a)))) (q (q (q (w 0xe0c225832103f6 0x284070802d006a 0xcc09c81590096 0x12c05080e1006a) (w 0x4e61f3810881bf 0x74a0c5c1f11a31 0x233c1fe419b8162 0x214c69041d38836)) (q (w 0x106c22e81010efa 0x18dc1fe8a310892 0x5c05886a50c5a 0xd41c183210336) (w 0x12c07082f7005a 0xd60508a0d074a 0xd442081d30fb9 0x7ec1c2819b0162))) (q (q (w 0x28407082f701be 0xd650683a50096 0xb2c01f84e5063d 0x2b4c19580dd029e) (w 0xad446c8b25035a 0x1024202804b0142 0x37e0ac80350776 0x2e3427283751aa1)) (q (w 0x51c0a7814b0a06 0xd0c4c640e182b2 0x76428f8c348337 0x123409586c8835b) (w 0x163c0d6898d0336 0xa0463f85b30cea 0x62a0cdc5010a0a 0x1b2441e89990256)))))))) (q (q (q (q (q (q (w 0xe140cd418b8e76 0x1041bd849b01ca 0x38419f89c100d2 0x1241dd82b5141a) (w 0x184c207818681c3 0xc5c47085008337 0x1b44ad88a9067e 0x158c1f141ad82b2)) (q (w 0x51c0a5897709fe 0x74e05082b500d2 0x2c40e981ad01c1 0x66c06f83bb0142) (w 0xd4202840901aa 0x1d52070c2b50096 0x25dc31981030502 0xe0c19f863b028e))) (q (q (w 0x28415a80d501c2 0x62a070c0350812 0x363409783410206 0x6844d380068317) (w 0x62c2e681fd04d2 0x126c141400782b2 0x1c0c584fb0337 0x37c0588a0d01ca)) (q (w 0xe0c01981bb004e 0xb41ab82cb062a 0x174c15a83bb0812 0x28402580e101ba) (w 0x1e0ac8035080a 0xf8a0c5c4fb1931 0x13a40ab8221015a 0xcc06f818b11ae)))) (q (q (q (w 0xd4204802d0706 0x38406e80070a2e 0x174a003c0a10096 0x28402580dd131e) (w 0x1014204800709c6 0x209c1c040ad806a 0x124246863881bf 0x4cc4c7838112b6)) (q (w 0x2c450680ad01aa 0x102400384e30142 0x146a056c035080a 0x135433a80491342) (w 0x1a3463f848d0a0a 0x52c506864d09fe 0x5440a989051886 0x354613863b029e))) (q (q (w 0x102405082b50162 0x231a070c035080a 0x1cc20a7ca0d1782 0x26c4396415181ce) (w 0x145c62089690206 0x176c07341538162 0x54c072833512d2 0x231c45185b30bce)) (q (w 0x2d2c1c2814f141a 0x28402580e101ba 0x1e0568035000e 0x1c68b80d507e1) (w 0x2b446e80a1006a 0x1e6a003c0350812 0x16b44c5811f131a 0x342423b864b0c8a))))) (q (q (q (q (w 0x140422c850508d2 0x174402080e508a6 0x26fc024833b141a 0x140a056ca27070a) (w 0x236405681470296 0x26fc19d8a27005a 0xad405880070772 0x56401a84090142)) (q (w 0x14c413f8b52800f 0x51c3a8863f0926 0xe9415a802d0d36 0x57400a40ad8142) (w 0x18ec3a8864d0c7e 0x1a0c0568382802b 0x283433e8b570cc2 0x1c1e284810096))) (q (q (w 0x1d22070c0350812 0x1acc3a28741138a 0x1b443d486d681cf 0x59c33089f102ba) (w 0x5e4095811e829f 0x4ac35341538da6 0x28a4246412b8d9e 0x4ac0a7882102bb)) (q (w 0x19d42d580e702a6 0x3945af8c7f0d4a 0x3840018249118a 0x12c15a80b1141a) (w 0xf1424083b90812 0x572070c007006a 0x54c06a814f025e 0x2c407280150256)))) (q (q (q (w 0x5635285ab0142 0x5c2988a3716b1 0x1e8c3a887b3179a 0x199433086830e9e) (w 0x68c0f440e78cc6 0x200c082412b89e6 0x50410382050256 0x199433086830a62)) (q (w 0x10b443141058cc6 0x124c44c412b8df2 0x4bc082846d0256 0x31fc320801701aa) (w 0x416506848116ae 0x39c082814703d1 0x2b400a8381070a 0xe9450686610d06))) (q (q (w 0xc8421f84090142 0xcf433e8b57056a 0x12c003848101c2 0xe0200ac035078a) (w 0x23643308683015a 0xee42048a0d002a 0xcf433e8b57056a 0x12c003848101c2)) (q (w 0x560ac8035078a 0x13cc10281a30649 0x25cc34186650a62 0x1d0c3a086610cc6) (w 0x19f45ab80150e5a 0x12040708321067a 0x12c1d28a0d078a 0x47200ac007006a)))))) (q (q (q (q (w 0x1024050863b005a 0x2b60038035002a 0x1a3c3a489cb1b11 0x386506874518fe) (w 0x394073c69503d1 0x80c120816302ce 0x38602580e0820b 0x2c4506810507c5)) (q (w 0x102407085430e5a 0x1d042d985e7093a 0x283400380150096 0x263447440e1806a) (w 0x1240348be101ca 0x1ea43a44105941a 0x10dc072812b82ce 0x25cc29882050e5e))) (q (q (w 0x1d14056810501c2 0x27c43a180a1074a 0x1cb43a086610d06 0x2b650680070096) (w 0x19f455a8a33015d 0x10242028dad0966 0x9dc2ea40e1856a 0x112412080930386)) (q (w 0x16cc61186370bce 0xc5458a84910d4a 0x2bc0b1832105fa 0xe9450686df13e6) (w 0x12cc39d87330e7a 0x392082c2b50776 0x3944c683931986 0x38408280490c72)))) (q (q (q (w 0x28341dd88d90e8a 0x1cb400a80a10162 0xe1400387430096 0x2b420484051b5a) (w 0x4160ac8035056a 0x2b408284810329 0x23aa056c007006a 0x2d7c0c641058d2a)) (q (w 0x13d465980330bd2 0xcc06e8801131e 0x284056804b0be6 0xfac16380070902) (w 0x101420484e307ce 0x39a019c015006a 0x13d465940e780d2 0x4846cc4141945e))) (q (q (w 0x39435285ab0282 0x283400180dd01ce 0xfac05080ad0162 0x101420484e307ce) (w 0x1c01a8033002a 0x8145f540e78096 0x18fc3aa84930cc2 0xd1c53587510d36)) (w 0x2841d28a0d01ce 0x101420484e3058e 0xd40198b57002a 0xce02580070902)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134342),(3,129206777929879),(6,1026919682631073931),(8,1026919682631073939),(10,120410684907671),(12,3189387696257965523102082052906634163328851990),(20,156),(24,127005874454574),(25,950373333312135283),(26,117661905838231),(37,116012369764503),(40,127001244287006),(46,193138595101796551330933891078),(49,102816082419832),(55,916185044938237560021043658811),(56,1058466318552809536),(57,8707921672962785788108),(60,1040455771153162415),(61,113811735502881),(64,963884132261617799),(65,8080637788417045225607),(67,7674638253969699381384),(69,56826525286097205461726660409856114694),(75,916177787583101432530488442964),(76,2332747007691072294873394737102882),(86,116012369502238),(87,571993285735001815661434486886),(89,1072111384775679615552410804238),(90,119309226369078),(93,819738702582046743),(102,118477903405421912725274630),(111,62871780463754046066647062),(112,69823399137575663318524042),(114,11677450286),(116,968358042658750528),(118,8117544761522809675927),(119,12618090910408166268950),(120,15436537990),(121,64986551913254707258335368),(123,916146359718112981084990226462),(124,1908873),(126,8597155625830064529556),(130,4746653365566657166986709696626822),(141,524351),(142,8634058125027579117706),(143,10551816850933027094542),(145,391857152341819424),(146,47834259308566),(147,2028404388097684889281752218198033),(149,886399828915092299863573258270),(151,10201727009),(152,69822255308818908762226718),(153,1179681),(155,936862535235518603),(156,959382729845350548),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,26911473698),(168,12215058496),(170,8486470650093142138995),(171,12148154512),(172,229),(173,1040432126954569774),(175,932325396812185633),(176,8412526041763293757582),(181,873801143792222322),(182,3689592034413173293062),(183,1324114368627269638),(184,1324114369164140550),(185,79168595558430),(188,79172353777679),(193,127008761045127),(195,8523413684433464967302),(196,14698496120),(201,995415378846400626),(202,1040455773166624883),(205,1022433126440583282),(206,299615644908448921279753863201),(207,4685771473527907809369992995946598),(211,9774940824157369249809953751065190918939457470482),(212,163834346553387),(215,3948013103325702045758),(218,1058466322915647630),(221,1058472919313989746),(223,837765199746654346),(224,579421228312790904320029769871),(225,14315123812294747291714),(226,1053944579064422538),(227,1017933926738837618),(228,1058472919582482546),(229,66499000275189672247255095),(239,927820696128839695),(240,100065222066206),(246,7516463135),(250,4132521059414798778384),(251,8412526042863006523531),(255,1053968764360220736),(256,129205704024239),(260,516151),(261,513446645296685062),(262,55315034689386229911437448),(263,490276849955131438174774493198),(264,100617462112370),(266,102816485367922),(267,4243233078742872473638),(269,102816619585650),(270,100617327632498),(271,102816350888050),(273,819754100241612915),(274,428),(275,1585352840405778464),(277,68917110632761708053446770),(278,7969808679346279465096),(279,1044962121572728967),(280,12282355879),(289,1040455772025577647),(290,102816619552880),(291,539798078599153370196915511318),(292,64080706301457851414093963),(293,13208904651217364893760),(294,8006850814872328396935),(296,576949881779781130929118003315),(300,83567246254135),(302,4169414566806020440098),(304,8485862597614872420385),(309,34156139369243293977493518),(322,6711361570),(323,516155),(324,127558851551271),(326,71946493676246668789299004826024402958),(327,124258908258418),(328,1585346239577718816),(329,747786514412194790885234630746),(330,463901001343385614),(331,71032804635591001771557038),(333,115458788237401),(335,93695994064037129299959830),(337,108207347195519275251580986),(349,14499591248083033849922),(351,1277985),(354,8670956121173276352647),(356,120410953392322),(366,12027664488512367419398),(367,12027736546106405347334),(368,12027736550504451858438),(371,8634008573885799587975),(373,118210990121095),(374,14362542169),(379,1753174),(380,1035941177416278150),(381,7896138809285666750528),(386,12323321319691535917070),(387,71031550081329410167849074),(390,127008157278374),(391,128107803238514),(396,34155991723241357808361504),(398,4219253737380756607687866854924310),(401,968389382498607239),(404,1486237360290627659),(405,1058460275534569670),(406,886401642377635721902182293551),(410,10201276446),(411,8117409665628817825907),(418,1053962723422486666),(419,1053962173263995018),(421,1630361895557537869),(432,130306826453197),(433,927841584702537782),(436,279255616248537110),(437,26599578134329822517215302),(438,1504246261309063182),(439,1504246261309030414),(440,1504245711217672206),(441,1666451723256750181),(443,8412683683694915035271),(452,71031845229238989714702470),(454,454633859402235799525011484633345714020370),(456,8634112168222302593199),(461,8412692695292820635790),(465,1062978718568669323),(469,1062978720179241074),(474,31243321878943707634555287773012210295862385197087),(475,282277532887434871271873200134),(477,118211795902578),(478,986405980030984307),(481,12618090910408166268998),(482,120410953375858),(484,118211661160562),(485,120410684416114),(487,963886882650996851),(488,981901281160478835),(492,36574175399352096763863072),(497,134155586650226),(500,1540297598853333062),(502,1058466322848080019),(503,124259378307186),(504,80273610948641),(506,4766925866810822756533348409401358),(508,911158025090311642410440327202),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(519,129208120270962),(526,8670784962394586398859),(528,134704402956403),(530,1010189298560023912120798412825),(531,11437373169657520111647),(533,571992983282041853086264336499),(535,8043748803866770071667),(536,2434136767347830231678982132613144),(539,8486434621845811880075),(540,279804675418565556075871092768),(541,7626485626920758319577906935300162),(542,14564303000),(544,4243237584543737692202),(550,6863013050369298194547),(554,968375087236694151),(557,8043748803868984664179),(561,8080619704192298385422),(565,1053962164874338334),(566,193519952724000),(567,193520221224992),(568,416),(569,32342566113845914806902846),(570,7158178972145177116786),(572,28723126303),(573,10551929453568162258958),(574,3357663246472329019406),(575,23878056036510077672480790),(576,15705333875),(577,355810211233259542),(580,1585329197416120397),(581,1020099166546521173416250572832),(582,279240771163570190),(583,14508844000472858901004302),(586,194620672491619),(587,194621209362531),(588,194621209395299),(589,124808731189362),(590,15705358563),(591,15436898419),(592,134705409843314),(598,4169324484365830586398),(600,1657439569421631536),(602,134704335839346),(604,986406528108871734),(605,916185044643296820424549875771),(608,120410953302130),(610,842273746773524594),(611,19647110820264355939139598),(620,508942495779250208),(622,504460889471647778),(623,540489686490611746),(624,50583440965664),(625,8043753311868605218931),(627,124259244089458),(629,581898014015761143379503005719),(635,8080646800015688802418),(636,130305953980587),(644,17594266599438),(645,124259109585010),(648,1062978720179503218),(651,1058448728514551943),(652,8523377665534265466995),(657,100065222270992),(658,8412710711340798935190),(661,8523413693231168536719),(663,522480784197009458),(665,986407080079966322),(666,972895729294139506),(667,8671010171515160805490),(668,120960977100914),(669,279804675381690082326961471520),(670,6863013045421294633075),(671,118211795632242),(672,8412701698093559070834),(675,204517015437396),(676,986407080079450226),(677,13960339651),(678,96768768655499),(679,1099002568590942322),(683,102816619511922),(684,7890704121567751854611087714009160),(688,761200153763561526),(691,1585329197147226129),(692,124256962101362),(694,36573843357957120254591001),(695,3473470),(696,1751936541212688390),(697,564559296720049967720033296521),(698,1769950939722170374),(699,3416435),(700,1787965338231652358),(701,127008761389254),(702,26039058466),(703,4206308040657774854162),(704,1823994135250616326),(705,11806425149669892284448),(706,1842008533760098310),(707,27448344610),(708,3449143),(709,8338874179505261527154),(710,50582904094752),(711,3547439),(712,1585329197147217937),(714,118211594018951),(715,3318031),(716,36574175403855696391241760),(717,986406527370879090),(719,3514649),(720,391858252256100374),(721,127008761258150),(722,120956212346913),(723,2547999),(724,9664593953),(725,3514655),(726,3547423),(727,26374602786),(728,490941842641739810),(729,3539006),(730,3187043),(731,27112800290),(732,986406529921523826),(733,3186983),(734,19797934114),(736,20066369570),(737,4243192540849809039422),(739,11142315338119512449038),(742,124257364779122),(743,134150553231474),(748,6272532558335103713329),(749,4169256928722756689952),(750,2892087),(752,826978101607127424189832814606),(753,1400676665629884454),(754,7933045805483658739859),(755,3547447),(756,12550791307),(757,1058448728514674830),(758,80273610948675),(761,972895730300936330),(762,2454453846526653238201623190437913),(763,3547457),(764,3187015),(765,1058472918307479666),(766,1058472919582457970),(767,3318087),(768,14942313105852063088706),(769,15052993570294320398402),(770,3318099),(772,10470162513),(773,1103500118286581875),(775,13208332681419567013961),(778,8523229028602338467990),(779,101253441057952751914991695),(780,824258249557745814),(781,3481935),(782,3514703),(784,91282533294896190184472590),(785,80273610948709),(787,972895727079022663),(788,3449175),(790,3514711),(793,981864992377716826),(794,3416411),(797,80273610948638),(799,1035908187906162790),(803,279253966913945622),(804,6937391256114866212516770131591240),(806,80273610948720),(807,12322934004626561294410),(808,120410952876146),(810,64987511112381206024683534),(812,11437373169657520209951),(813,14832853104),(815,6863017558368448749683),(816,3440702),(817,3407934),(818,3416427),(819,3481963),(820,5906235424),(822,15827824379233628250182),(823,1058460275534078091),(825,85771705991302),(827,544997683157917728),(828,1040456873416392902),(829,1017933924591100018),(830,116009685147786),(831,1053908291220725859),(832,91277847263391892178780174),(833,3449203),(834,30226318681666765529038854),(836,972895730904776839),(838,80273610948728),(840,7896044177063005339680),(841,60149335686491133622616095),(842,8634058125027579355278),(843,569516195771272647961903939699),(845,1053922586415644778),(846,16443400371),(847,4464621016580431929376),(848,66528238829624),(849,8523422700980246069390),(850,3506238),(852,981902925864427635),(853,396364600662482975),(855,7785363769252576936051),(859,4381461043096104420541146531512456),(860,71032730817082911062605962),(867,8523413677836462268531),(874,12550856818),(876,1026923531123097714),(877,83567246254110),(878,571997215002210520882378014834),(879,4685771473527981627871486836588683),(880,6715299425711926149152),(884,1042382087290659613793833115686),(887,14362214489),(888,107214867447922),(889,1035945575864393792),(890,1058470171944280203),(891,70730241085243671257890931),(894,1062970472567038067),(895,1103481976277581939),(898,129208119345182),(899,1058473471284396146),(904,56524034345510701504708722),(906,981904029939548275),(909,69823399115032921807872115),(910,8523364149785433104498),(911,127008761127078),(913,986405979695497331),(916,120960977657970),(917,8080597228530326208657),(927,1017931725836279922),(931,8671010164368401842290),(933,71032915325061543570718834),(934,827042477460455760500823244872),(936,819735405792378934),(938,837749804301860922),(940,80273610948672),(942,1026919683100868776),(943,7748456767556892696723),(945,129206509478058),(946,14315123807345938333762),(948,1040449725382910154),(949,824242854582894678),(951,1212449),(953,8634058125027780444298),(955,986407080079573106),(956,968391028141899890),(957,950359589014364275),(959,8412683685340961161351),(960,15089733922307694649350),(961,15839494261),(964,14942272563556993196038),(965,8296332496021207130562548075782162),(966,113812741693455),(967,109412029908202684592807978),(969,896338109720951381094214139946),(970,8634062633025789837426),(971,15772115119),(972,119852807954519),(980,108203325485551235583762470),(987,7600896276281699024928),(993,117660227149882),(996,1504253408134668358),(1012,4243161012903638188054),(1017,14497112150),(1030,156546505979496182317536164062762849533983),(1040,12214255649),(1042,7261682063566961941832633420562511),(1045,93698613726890970654892070),(1046,96218407903247),(1048,226505569992736),(1049,767611684168092490685460398126),(1051,13087424545),(1055,564565645203929936007949082760),(1058,5387097863744825597983),(1060,4464621029226292166712),(1078,13429720619805338624043),(1081,1504246261309063238),(1082,1504264403250921542),(1083,15435874337),(1085,196819561537571),(1086,1026942225639678146),(1088,113813010628689),(1089,1058466322848489614),(1090,299615644945346908628552384544),(1091,3383355),(1092,127007485976711),(1094,11142342353119804121105),(1095,1058459725644046478),(1097,3383583),(1099,126458468450406),(1100,126454038577241),(1102,824256598410469415),(1103,114363101986887),(1104,8670996655768946147526),(1106,14631256184),(1107,932357836364963985),(1108,783720353071489158),(1109,3449209),(1110,846849518089030855946956030024),(1112,11437526296992653131814),(1113,873801143792361606),(1115,4464634545523806371902),(1118,3383599),(1119,8412692696941886718105),(1120,100617260548135),(1121,1058466873409683663),(1122,932356186829086859),(1123,48383880839200),(1130,13872496542763753201752),(1131,932341891634348167),(1132,8412670175645416308881),(1133,3088695),(1135,544971292731113504),(1137,4243233078743140909098),(1138,129205167079599),(1139,279249568330498086),(1140,463901001410535438),(1142,36573843430029008950460454),(1143,1099006966704472251),(1144,14497276099),(1145,9664339998),(1146,981886985562406943),(1147,8670902071379267944479),(1148,3481959),(1149,1040455771757142191),(1153,963850593868234838),(1156,1040450275608510671),(1157,8633913992245169733770),(1158,3514721),(1159,927837185045168150),(1160,990879889489076371),(1161,12550856851),(1162,13825064993),(1163,4464621029225822404656),(1164,11142297321521979711530),(1166,1531947),(1167,2398328957001978265617),(1168,14698537165),(1169,3481903),(1170,113261912137782),(1171,3383607),(1173,1504264403250921486),(1174,3383639),(1176,30226576958603994689978374),(1178,103371201177185291808202822),(1179,14351864157160289329175),(1180,1040432131183337622),(1181,1026942225773822146),(1182,117659958714422),(1187,117659959230487),(1188,13086974011),(1189,837732760126152755),(1190,14430003350),(1194,4169360520860974448654),(1195,1044962122311000233),(1196,195616893917576373410698878998),(1199,995408229000396939),(1201,1040432130981970062),(1203,4464621008333423632416),(1204,12215058489),(1205,15503745190),(1206,13208413754460270542886),(1207,8080070268884909031446),(1208,8523413682232025497734),(1209,1053905541636317214),(1210,968374535332282392),(1211,873796744135131270),(1214,8412701699742960730254),(1216,2454453846526764071801098437378080),(1218,8412710711340798976150),(1224,3383659),(1225,1040445877024571527),(1226,6494024117452704669832),(1227,64987400504012844940984455),(1228,8486484158686758821927),(1229,968387732895285383),(1230,1794243),(1231,544992735422562360),(1233,12550873269),(1234,13651432850903882489931),(1235,129207784399021),(1236,450396248902615046),(1238,128649974456375),(1240,11437499272096421175318),(1241,873801144329126022),(1242,12550594707),(1243,1053944579064004651),(1244,12323415953557894586382),(1245,14161502355),(1247,1058466322848465038),(1249,96722699465110240505495584),(1251,1040455770481934478),(1253,100063678767134),(1254,13651108582383788974135),(1255,8412701701392228221122),(1257,450396249506594822),(1258,14698561693),(1259,3689646082556168495127),(1260,8486470663288824971398),(1262,292768064398032928),(1263,3247018814125625311254),(1265,129207314825423),(1266,79169199677487),(1267,1058466323519627465),(1268,4464621029226359275576),(1269,1630414672719790139),(1270,972895730905194646),(1272,3449191),(1273,1040449725315760270),(1274,118211594215559),(1275,59485407262742609572707879588695695394),(1276,927841582420713487),(1278,14698561741),(1280,1035891143730880611),(1281,968389382498336903),(1282,1040432681274695830),(1283,8671010166567827783815),(1286,63),(1288,118761685377159),(1291,4021867640762111950914),(1292,1504245711217238030),(1295,15772377293),(1296,113643491669308518970097698),(1297,517967838720802866),(1298,15772115083),(1299,1058466322915647686),(1300,6715398548333900587023),(1303,708167595791243854139286085654),(1304,188030850195478),(1306,500915750973232424705161973518060919259202),(1308,1026941125658214594),(1310,129207382008015),(1311,1040449725517127830),(1312,14765744203),(1313,71032730812578761746538634),(1314,129207784661197),(1315,129207784562893),(1316,87971467567251),(1317,8412701704141678436551),(1318,252563344724350999822212415494),(1319,1657386792527921231),(1320,1585333594590093344),(1321,508955141706596384),(1322,121510733201462),(1323,10551893420373096783894),(1325,13208413754460270772294),(1327,15704342561),(1329,806207561795256382),(1330,118761685926023),(1333,932356186828890247),(1334,14630469665),(1335,508957341333971006),(1336,8486322008206566809616),(1337,13577312604387052888111),(1338,1026942224498704541),(1342,8486430115489485545514),(1343,396364600662540310),(1345,120956816400529),(1347,118207567044679),(1348,990909030171148445),(1351,12617969311018801094687),(1352,1040455772629491847),(1354,6124958605745427300401),(1358,1666430276136091730),(1359,14698561629),(1362,1630361895557636173),(1364,113652751966364216383438932),(1365,972895730301067417),(1368,7564079388915934544008),(1369,86441110967250403264217105),(1371,30226576990133590396829762),(1372,14698152093),(1373,14698561611),(1374,7158165463545855164550),(1375,129207382007947),(1376,14697603147),(1380,13624631435),(1381,16376365165),(1382,8707921672962785812686),(1383,1040450275608019079),(1384,972895730502393991),(1385,936862535235281035),(1388,7637771781922016583734),(1389,1855545174051389472),(1390,968374537145409671),(1391,1040432681274720431),(1395,65289927079803932852248712),(1396,8412710713539151020189),(1397,972895730905047175),(1398,12618090908207934595091),(1399,13651581526867331268658),(1401,1585329197416046624),(1402,1040450275608289415),(1403,1765467132109578246),(1404,508963937866727472),(1405,54979474079787),(1406,12322785372643577421855),(1407,111229698818183583326920775),(1408,284756435391235138336973930502),(1409,1040450275608043655),(1410,65288746528717261354746001),(1411,14765236257),(1414,247614002861602096447494873094),(1415,6643924998),(1416,30226318681666765529079842),(1417,2435231451799701569542),(1418,1044962122311327951),(1419,71032804604064704868483266),(1420,71032804635587153480974530),(1421,8670987639222433071242),(1422,68916852369334729495330955),(1425,119860592590929),(1427,569517707961641409315949715604),(1428,120410080764051),(1429,1026941125121343645),(1430,1585317101915709472),(1431,571997215002192502084613578894),(1432,445886602833879058),(1433,3800479675433942835218),(1434,128107132076235),(1436,129757137756339),(1438,468430992672538662),(1439,1058460275534053515),(1441,13825089566),(1442,130307833036971),(1444,129207314800733),(1446,1040455772629557383),(1448,1044962121035997319),(1451,1040455773166624934),(1454,2914833287466285522969),(1455,69823804979453883109982342),(1456,1666447868322136114),(1457,12482723873),(1461,11437499272096421175334),(1463,8670996655768946098318),(1464,1044962121573064870),(1465,3039294),(1467,1040450275608436886),(1468,12550815787),(1469,14698496157),(1472,12323478933583866413070),(1474,117657945956491),(1477,916146359274931756155043266610),(1478,129207784546474),(1479,14351864159359312584710),(1483,4746653365566915461945481910894726),(1484,96768767614991),(1485,113253993013263),(1486,7158178969948368552070),(1487,12550774923),(1490,98967590600768),(1494,8523413693231168536710),(1496,113261912113209),(1499,12765867561265159356490),(1500,995415378779332754),(1501,27112939559),(1502,13825605713),(1504,119856968712281),(1506,8670956117324985655441),(1507,12322906976431257542726),(1509,127008760987814),(1510,8634112154473641828406),(1511,99516541018265),(1514,837753097937174585),(1516,792729753027223687),(1517,788210208870621214),(1518,96768768532615),(1519,6125540270296251815459789973307426),(1523,13577348635934797389872),(1524,111225640025577860217970735),(1526,8523382168583599734931),(1529,13355929156955920621615),(1531,8486186851289478258711),(1534,1058442131310518414),(1535,828762948898177171),(1541,13355924648408021327914),(1542,544986138285834302),(1543,7932924208287813410846),(1545,8412557571359201657000),(1546,1026919682631073959),(1548,13872496542763753201720),(1552,1040445877024596103),(1553,481939041164967978),(1560,1026919682631098536),(1561,8486430115490425069607),(1562,1035927977369919527),(1563,4624906907208693519405783526310024),(1564,8633913996085943459883),(1567,71032767692543465094471831),(1568,102264782659642),(1570,37887480772766443279360020708420886664),(1571,7674777867756701311112),(1572,1035927977906790439),(1575,8043199300386370977864),(1577,1585329197415661585),(1579,9664077871),(1582,118761685672083),(1583,12322888959833724805134),(1585,3689646084755191750662),(1587,117581244339748101895807014),(1588,1585329197147611168),(1589,1058466322915647503),(1590,916111901088998416896095567906),(1591,122406174417886809864421391),(1592,747805852612919974604967370790),(1594,6863017558368784269427),(1596,30225580672271335293075471),(1597,1040445325121503367),(1599,3383358),(1600,2744382),(1604,936862535235256395),(1607,65289705903524282327285908),(1609,103371201321300479883870230),(1611,2482238),(1613,4766938247725361725835215040094342),(1615,15052993573043837698114),(1617,3800425643785434152982),(1619,824254950418817166),(1621,819734301381173264),(1622,8670757939147554734219),(1623,102266795671609),(1624,3689740664197066539031),(1629,1523770),(1631,206716307021912),(1635,8043744286519219970071),(1637,6494042131851751071879),(1638,12027736552154121953286),(1639,1026923531659968651),(1640,6862846396840844943391),(1641,11142342363015744405542),(1643,119854820974623),(1644,1532016),(1645,2028436574840937818127297423867935),(1646,12482994207),(1648,3763586180688917053446),(1649,824242854582894622),(1650,8634098644228005576842),(1651,13872496536164938293303),(1652,13208332681419566997542),(1653,119311039037584),(1655,199027308986435),(1656,846853145309220564801958363154),(1657,130307833036987),(1658,981834202427785288),(1659,7674750846159474008206),(1660,534845109737661303627906728072),(1661,106392334999492058396704800),(1664,1026919682966642856),(1665,108203104088588605979025455),(1666,13651108582384393084978),(1667,119860593377358),(1669,1053944574902657067),(1670,927843781712404495),(1671,222108462825515),(1672,119859250659359),(1673,12322780866295170981919),(1675,1245217),(1676,14508844000472858901004305),(1678,113259898937422),(1679,10469646415),(1681,119859250593823),(1682,3506223),(1683,981897980947316767),(1684,119859250200607),(1685,14765162529),(1686,96766553817121),(1690,1585352836916043808),(1691,1040455773166624918),(1693,1022435325195247754),(1694,8117553796213345214663),(1695,8412557572458243514535),(1696,113259563843727),(1697,13893132430),(1699,1040450275608486038),(1700,1058470170803527819),(1702,936862535235526801),(1705,1040455771018895529),(1706,117657945636953),(1707,1540347076943732806),(1709,7158178974346951868550),(1710,1040455771018879144),(1711,1040432681274704047),(1712,59485062437019639940397353020015870024),(1713,1837518131225526347),(1715,13872496542763753201751),(1716,1040455772226838663),(1718,6287829247410538579271863773609990),(1720,1585333595462623264),(1721,1585333595127021600),(1723,14698561569),(1725,414374600588386321),(1727,1802273),(1728,299615644945346908628552253457),(1729,983073),(1730,12214280222),(1731,12214730809),(1735,927807499842076704),(1739,113257214238735),(1741,12618036865563303231567),(1743,13825089600),(1744,810745251450986526),(1746,886401642377635721902182555727),(1747,15975528947754618576910),(1748,13577312604387119996975),(1750,69823436044572960352682178),(1756,8634112156672665083962),(1757,544983389036855328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283424680490705 0xb1c1a380ad0162 0xd4202840909c6 0xfc2073c007002a) (w 0x2841a380e714d6 0x101420484e3058e 0x39e0038035002a 0x12340248ac90705)) (q (w 0xcc0738d2b141a 0x2c427183eb07ce 0xd400a8409080a 0x29c46b64033815a) (w 0x28a402680530d82 0x9bc506843701ca 0x28342d9848d0bce 0xad446c8ad2809b))) (q (q (w 0x66c58a40e782b2 0xe0c0cf8045062a 0x50615a8dad0966 0x1a4020819b16bd) (w 0x39c02680030282 0xeec05684050162 0x12c01a84090066 0x2c450680de809b)) (q (w 0x28bc08280e481bf 0x1a9424685ab0092 0x308a073c003141a 0x8fc65789ad04ee) (w 0x12442d985e70482 0xc540b188f5162a 0x231405786df0642 0x39c2598a0d00d2)))) (q (q (q (w 0x5641dd82b511b2 0x13406f88d9048e 0x5420280b1141a 0xcc1dd80ad000e) (w 0x12c15a80350812 0x2364099404d82b2 0xad401a80330776 0xb2a057c159009a)) (q (w 0x184124833319ee 0xeec057813301cf 0xad401a84090066 0x484050800301ba) (w 0x1360ac804b009a 0x2be0ac88d901cd 0x39e42280d5025d 0x283424680490239))) (q (q (w 0x102405080b101ce 0x1340568007002a 0x102406f40e7806a 0xad407388d9015a) (w 0x56401a80330776 0x19cc0758110815b 0xd64558802701ba 0x12c050837d068e)) (q (w 0x1c02680150812 0xeec15a80e711b2 0x2b409080350066 0x9fc3aa402782b2) (w 0x1a6c31f8295034a 0x9c024802d0382 0x28415a8a0d01ca 0x1340708007080a))))) (q (q (q (q (w 0x208401a80330776 0x472013c04b015a 0x134073802700ce 0xd42048007002a) (w 0x1cc46c285da800f 0x69414a40158e8a 0x101c219839a804f 0x1c205402d82b2)) (q (w 0xd61e881928067 0xd2025c95f0219 0xb2a026c2c708ce 0x56445f40ad82b2) (w 0x37e0ac898481bb 0xdda070c1591275 0x56433c40e782b2 0x4160ac839a81d7))) (q (q (w 0x32008c1590021 0x56443e400d82b2 0x5060ac8ae88223 0x1dfa0a7c1590a6d) (w 0x56453a415382b2 0x62e0ac8b1c82bb 0x25f20c6c1590d45 0x5643ae419b82b2)) (q (w 0x6860ac8540833f 0x28e20d6c159139d 0x56460941c182b2 0x7c60ac852483a7) (w 0x2caa0fdc1591861 0x56466741fd82b2 0x91e0ac88a08443 0x1b62124c1591495)))) (q (q (q (w 0x56436e426982b2 0xa060ac8c4484db 0x30da0b0c15902c1 0x56468042c382b2) (w 0xbf60ac88d88597 0x3052188c1591631 0x56469f431782b2 0xc960ac8b2e863f)) (q (w 0x1d2a199c15916dd 0x56414b434182b2 0xd0e0ac8b16852f 0x15ca0fbc15903ed) (w 0x56441f434782b2 0x5660ac822a86af 0x16841eb8095076d 0x123402a82d51946))) (q (q (w 0xdd613f87bc8457 0x8dc4ee43778b8e 0x68c0d28374846f 0xaac2e4866509e6) (w 0x68c1bb4375855e 0xa6614c837503ae 0xdd63f880c71461 0x351a1bbc1030fe9)) (q (w 0x42a1bec909000e 0xabc4e643938282 0x3204689439b855a 0x1cca1dbc2ab0552) (w 0xf363de83bf8206 0x308a1e9c3c513c5 0x4b439943d795f6 0x201c3ea880f12ce)))))) (q (q (q (q (q (w 0x5f40dd43e78f0e 0xe6e5b9839a8377 0xfa615682a907d1 0xf4c1bb44058fe2) (w 0x145c34443d38f7a 0xa9c1e98437060e 0x4721e9c3e70466 0x17b450882f10a92)) (q (w 0xf9c11984370e7e 0x5641bb4407893a 0x127420383778f7a 0x4121e9c23307a6) (w 0xfbc2f6806b05e2 0x12741bb84370e7e 0x4161e983e70466 0xc1c28b806b02a5))) (q (q (w 0xf9c11982a7086e 0x1fd41e489e2860f 0x41418387bd0206 0xe8c16285ec86ef) (w 0xd0c1bb83c506c2 0xc1c3de81030fea 0xf9c15383d3020a 0x296c40741058e66)) (q (w 0xdd431588f9058b 0xabc15481050e66 0x200a082c8070ffe 0xaac137879707ae) (w 0xf9c0e687f9055e 0xe6c3de4307941a 0x4165068105060e 0xb12183c2870735)))) (q (q (q (w 0xabc154866113e2 0x1ef440387ff050e 0x144c2f58cee858b 0xdc443981630092) (w 0x186c33384bd0986 0xaa4330856f13e2 0x1ffc1f382af0556 0xb1408287ed100e)) (q (w 0x11a438741058412 0xd861e589e2858b 0xaac104891d1845 0x150c2e74371855e) (w 0x10540c5855d0bda 0x31ec1be82ef147e 0xaac15488750fda 0xf9c3ea825b100e))) (q (q (w 0x203c20283c5020a 0x187431688ab0346 0xa1c35286611846 0xabc15583710f7a) (w 0x824352418b9006 0x200c5bc8c2286e3 0x82415782ab11ca 0xab41578a6307ce)) (q (w 0xc1c3de43778412 0xdd4399430786ee 0x18b41df87f502b2 0x1e5c3de840f06e2) (w 0x8cc1f38105060e 0x31ec0b583cc86eb 0x62c3fa88750fda 0xdd44018c230346))))) (q (q (q (q (w 0x4141b8861d060e 0xabc15382ab0552 0x41610483e7100e 0x62e207879702b1) (w 0x82608286d50f45 0x198431483e9101d 0x8243de8287060f 0xb1422842878fe2)) (q (w 0x1fd2143c287078a 0x8243de8287077e 0xab41578a228413 0x36c07842878412) (w 0xaa42d087f1058b 0x4143d18a0d055a 0x230426143718162 0xa1c330820313e2))) (q (q (w 0xabc15487ff06e2 0xabe08287a3141a 0xdc65068273050d 0x1ef21bac00713c5) (w 0xedc3f6437186e2 0x1ccc50683b686ef 0xdf408887688737 0x20c1de89b28747)) (q (w 0x82415384530746 0x1fb419d81050f46 0x20e1b882af0736 0x10bc38a800b1365) (w 0x824153837d147e 0xe6e08287a3055e 0xaac154805908f9 0x20c3fa8733141a)))) (q (q (q (w 0xa9c51289b2876f 0xe6c08287a30102 0xdc404183b70fda 0x4dc0308cea8107) (w 0xbbc19f87630706 0xa9e0de82af06fa 0x283415582a912b1 0xe6e3ea8733025a)) (q (w 0x36c06c82a70bd9 0x1fc2153c1050f46 0xab415482a70b42 0x1fb41b881cd141a) (w 0x20e04180b10736 0xa9e15682a90b41 0x134c1c28319100d 0x2c542f68415026e))) (q (q (w 0x1fc406c837d05de 0x4b450680b1054e 0x2d340e687d50e66 0x120415781050f46) (w 0xa62156c2090106 0x201c3ea873303de 0xabc401818d0092 0xa6418387f08533)) (q (w 0xddc0418a0d055a 0x47a041ca0d0e66 0x17dc2d682a5105a 0xab650685b28533) (w 0xaac1548875100d 0xa1a154ca0d1902 0x1e1c50689390406 0x4143d182af0106))))))) (q (q (q (q (q (q (w 0x2d5c38d8d3a850f 0xa9c08f87f10092 0xaa43f682870162 0x1e1c0c082ad0b5a) (w 0x4b450682090106 0x4143d187d50e66 0xcc40564083855e 0x308a082c2b105ca)) (q (w 0x46e274811b03fe 0x4a60f9812913b9 0x82625e86270a61 0x7c2143c2450f9d) (w 0x24c41fe42a78896 0x20c2f38d6c8553 0xabe00988368557 0xc1e39a847b0f49))) (q (q (w 0xa8604182a10871 0xb3417786ab05ed 0x36606c8bec86e3 0x308a1bbc00516be) (w 0xe6e50684931482 0x2534056834116ed 0xbd43a3814e876f 0x43c014414f8006)) (q (w 0x51c1e4828f0136 0x1434288833906b2 0x253427383b7171a 0x104a147c14f081e) (w 0x2b3c17a857b0936 0x207c5d885da86b3 0x8dc3d6828c876f 0x120c02c81d9027a)))) (q (q (q (w 0x20c2b789230b66 0xedc2ed81ef1b0a 0x20c02b8570877b 0xf360418936877f) (w 0x68c13882790f9d 0x23c2be83bf03b6 0x361c11f823b0406 0x212c3ba87b5186a)) (q (w 0x19842c483b7077a 0x5213cc56f1246 0x162411f857d126e 0x1dd44258c350cc2) (w 0xef60418d870f6a 0x193419584810791 0x374030806505fa 0x351c0c682ef07ca))) (q (q (w 0xbdc51f8d370df6 0x123423d80b1016e 0x1a942d587b51012 0x73c4eb823e877f) (w 0x237c2c489e5077e 0x1ed43ba884b0cc2 0x20c1de8d8710ce 0x14c0e782aa877b)) (q (w 0xa2c24685b313ba 0x7c526428b818e 0x12342d084190202 0xaae04183ad0fd2) (w 0xefe101854307c5 0x1db21e9c3490159 0x50e09e814319d2 0x1d221ebca0d1679))))) (q (q (q (q (w 0x70a1f1ca0d1b76 0x231c270838b126e 0x6ba1f2ca0d0106 0x283424281c30602) (w 0x2ffc63a43e78106 0xfbe1c584dc87d3 0x101657e861d1a49 0xf2c203c9d50e41)) (q (w 0x29fc1b388c68813 0x12346aa842f941a 0x4b441786fb0172 0x28c2034433941a) (w 0x112627d81e28873 0x2a3a03cc0791409 0x119e41783a50dde 0x1b223bc43904f9))) (q (q (w 0x141728a27073e 0x7f4390447d8016 0x112c0cd847d0957 0x2cc4298447d8026) (w 0x198c49185770d02 0x12423e885f0ade 0x4c1d2844b0336 0x10243e782050112)) (q (w 0x61a257ca0d01ca 0x10244f18481000a 0x1f3a26ec45706f2 0x13440b186811226) (w 0x394024837909ba 0x248c240885f08ae 0x283420489e30ade 0x6041bc890a89bb)))) (q (q (q (w 0xe1460643798486 0x704172838110ce 0x4c228845909ba 0xdde5068377105e) (w 0x150c1908acb09e1 0xe94257852f08a6 0x342c2b7866706ee 0x1f3c102885f0902)) (q (w 0xdde50680e50812 0xddc51e847d13c5 0x11f6266885886ef 0x11f2225c44b0335) (w 0xe042498163062a 0x162416685310482 0x198c33085a10aee 0xf1c41783a5018e))) (q (q (w 0xccc240885f0e8a 0xc5650684090026 0x1e442c84931445 0x2841d283150f6a) (w 0x1024199848110be 0xf04009832f015a 0x9c44714315941a 0x28403c828710b2)) (q (w 0x4c199848110be 0x12418a83210812 0x1bbc2364079941a 0x24b41c286410b4a) (w 0xc9417284670702 0xa0c0d188e310b2 0x1e43da82050f9e 0xc8419780ad062a)))))) (q (q (q (q (q (w 0x28c04e83c1078e 0xccc42f844b0e8a 0x283420480130092 0x4c024844b08a6) (w 0x112c18a845280f3 0x169423d43158026 0xc94233862f0b5a 0xc840d188e310b2)) (q (w 0x8143e784530506 0x20bc051809d0782 0x112c03c8745078e 0x1024009833310be) (w 0xe6a141ca0d062a 0x24e4143885904ee 0x217c18a82830f6a 0x102400983330896))) (q (q (w 0x1ba13bc0a10146 0x198c39086670aee 0x283442c84930ade 0x217c32d8a3c80df) (w 0x102449c828700de 0x1232037c0a10146 0x9dc03380790b52 0x1d1403787b5018e)) (q (w 0x1be50683c7105e 0x1e61998693144d 0x2834037817901c9 0x217c64b85c682f3) (w 0xcca13bca0d01ca 0x1462b827700da 0x1bc072800b0026 0x28340bc89bb0f9e)))) (q (q (q (w 0xc94024868082f3 0x1412a869702c6 0x28c1e080a10026 0x1a02050ca0d01ca) (w 0x20c2b7892318f2 0x2840bc4277941a 0x15bc49187cf10be 0x283420489bb00de)) (q (w 0xddc50085308143 0x15dc05087b5040a 0x1bc1d2885f0cc6 0x283420489bb0f9e) (w 0x127c17284aa8143 0x28419d86b9144e 0x1bc4dd817905fa 0x102400580130782))) (q (q (w 0x3440f8406f880e 0x5e6249885e8143 0x1d1440f84330fcd 0xb543e4858c83e3) (w 0x16fc64f816f070e 0x15421785810b0a 0x1a9430e8483091a 0x9040f68083141a)) (q (w 0x1dd404486610b12 0x814037881f1096 0x31c20484770f9e 0x5be5068745105e) (w 0x4d401f81eb00f9 0x1d46cb8da7051a 0x1dd4005800501ca 0x20c3f387451096))))) (q (q (q (q (w 0x24e40784075941a 0x365c3958da68507 0xf040728075015a 0x1c8405380a50506) (w 0x33c3f3812d0b66 0x140f8816f0f6a 0x10e43a2806f0026 0xf1c2034075941a)) (q (w 0x1abc32a407580ea 0x5be068840c814b 0x1a420f8c3c90bc9 0x28340ec4283941a) (w 0x75e50681d683b3 0x76a0eaca0d03a9 0x283415241db941a 0x47e506811e850f))) (q (q (w 0x8fa11eca0d0479 0x2834245423f941a 0x8ee506823a854b 0x274a120ca0d0481) (w 0x283427043158106 0xdde5068646865f 0x29ba1cdca0d18fd 0x28343304407941a)) (q (w 0x10be506856e8813 0x2219c0830af1 0x20c2c040018106 0x112e04185848873) (w 0x2ada233c0831469 0x20c300446d8106 0x11f6041876488ef 0xaea245c0830c05)))) (q (q (q (w 0x20c2b842bb8106 0x12ae0418574891b 0xed2257c0830f15 0x283407243b58106) (w 0x1336041878881cb 0x2c4a26ec0830f01 0x20c21d44e18106 0x138e0418b328877)) (q (w 0x163210bca0d042d 0x283445b44e5941a 0x13d6506856c89e3 0x26a227fca0d18e1) (w 0x20c637450d8106 0x145e0418b8e8a23 0x285a292ca0d11c5 0x283447345378106))) (q (q (w 0x82e041820a8a83 0x15260418a0d1301 0x2f7a2b1ca0d13d1 0x28344cf456d941a) (w 0x15c65068a528adf 0x245a2b9ca0d0b31 0x20c1464575941a 0x15e65068ab2851b)) (q (w 0x27722c0ca0d1819 0x20c2fa4585941a 0x16660418c628b1b 0x6650680830031) (w 0x328a2d0ca0d1109 0x283466d45a5941a 0x20c21845a98106 0x16ce0418c9e8863)))))))) (q (q (q (q (q (q (q (w 0x11ca2e4ca0d1845 0x28344b74473941a 0x17465068a7e8b9f 0x14ba02ec08300b9) (w 0x28346c7452f941a 0x17565068d808ba7 0x9722ebc0831961 0x28344e1425d8106)) (q (w 0x283404181268bb7 0x9865068260824f 0x10922f2ca0d1af5 0x2be2212c083141a) (w 0x28342ec45eb941a 0xfd650683f48bb3 0xc722f6ca0d1529 0x283404c431d941a))) (q (q (w 0x20c50681a68133 0x70e04181c2834f 0x72a1b4ca0d06d1 0x28340d741cb941a) (w 0x178650685e0835f 0x6722faca0d1b75 0x2834091419d941a 0x5650680148247)) (q (w 0xf62300ca0d0dc1 0x283442443d9941a 0x184e50687e88c07 0x1102313ca0d0f6d) (w 0x28343404441941a 0x18be50688328c57 0x20321b1ca0d06c5 0x170a318c083141a)))) (q (q (q (w 0x283429d45c3941a 0x2834115453b8106 0x283411b40838106 0x8de50682988457) (w 0xa82094ca0d0251 0x28341db4299941a 0x9e650682788543 0xaaa1dbca0d0779)) (q (w 0x179c11f42ab941a 0x1ed40728c35055a 0x5ae0b580e4877b 0x19322f4c5e901c9) (w 0xd45dc463780d2 0x1c643818126806b 0xafc38687010d62 0x9d40eb463981ca))) (q (q (w 0x66a13ac2ad0b1e 0x2dea322c33d001e 0x1a431c433d867a 0x18619e864500c2) (w 0x20c219ec5a70481 0x1e423d83851126 0x169e103824080f3 0x15ba1b3c36707fd)) (q (w 0xfbe09685f507de 0x122a270c4e11815 0x1e5c07246398b0e 0x191e3e485b28c8b) (w 0x195617f83511261 0x96c2ae85290479 0x157606d81528a53 0x3aa32bc48d0385))))) (q (q (q (q (w 0x162a15ec2bd0562 0x7b43a2465b881e 0x10242c4829e83db 0xad40a5858a853f) (w 0x31c39a458b828e 0x19844a682f68cc3 0x10242c482410162 0x13440b18755040a)) (q (w 0x19860a581470562 0x1e941218b1b0389 0xacc158814b0cc2 0x7240df4661828e) (w 0x19842c58243038a 0x51c15982b10296 0x188c09d8284837f 0x11020dfc1bf04de))) (q (q (w 0x7bc3eb40998132 0x3940b380e50a82 0x18fc0d187510c9a 0x6fc0788147037e) (w 0x40c22b87f6838b 0x51c31d82b3056a 0x253448141c98eaa 0x16ac28483070162)) (q (w 0x1c44422863b044a 0x350c02480670392 0x7140a387ef0c76 0x124c4d285c88393) (w 0x1efc34182010d36 0x68c31981030812 0x6fc31f81c90c76 0x51c4ce8147038a)))) (q (q (q (w 0x20140dc8cd08393 0x68c21786670f1e 0x18fc0e481c5028e 0x2762183c633037e) (w 0xad40c988f101da 0x31c2d985a4856b 0x1bac09a82b51206 0x404339844b084a)) (q (w 0x188c09d87110ea2 0x8944868b2d06ca 0x7240df863f028e 0xc1c3198cd10c66) (w 0x72402780550d86 0x4ee0a38735028e 0x267409d81150c75 0x26740a34115828e))) (q (q (w 0x187449588088277 0x4540e48327044a 0x7140a382010d36 0x1d5208ac13b0c66) (w 0x4ec31981151292 0x111c0924115828e 0xadc21e83428277 0x1ed20dfc19506fa)) (q (w 0x35c36d41c59296 0xad650280e48403 0x1904634830909bd 0xd0e30a8a04860f) (w 0x139221ec4cd0b6d 0x18741c3836d069a 0xc1c2904387844a 0x11066af80e4860f)))))) (q (q (q (q (q (w 0x111e5c08b2306dd 0x195a266c4230c71 0x21cc1b6801f0602 0x3321b6c101088a) (w 0x7d446f40cd8956 0xf94211847c83eb 0xec11643e5879a 0x2ac056422d81aa)) (q (w 0xf405481fa89bf 0x48469681e50212 0x2a615f813300be 0x16da0f2c88901c9) (w 0x12ac30345218a22 0x14cc17481c08b17 0xb41be4615878a 0xba4056402d831a))) (q (q (w 0x18fe026810c8c47 0x195e20887150825 0x1fa330c90b01c9 0x4cc090803b1422) (w 0x18fc2ca46639a2e 0xec03f800500ca 0xafc00480dd0242 0x19668b86630266)) (q (w 0x1656099803b1a2d 0x79c0f481970595 0x12d412a826683d3 0x1f40cb856b0842) (w 0x2b4026803706be 0xbac5328a110822 0x3ec07a80ab05fa 0x240028121045a)))) (q (q (q (w 0x4cc15f859500ca 0x35fa026cd1701aa 0x13403280090222 0xafc0908ab8809b) (w 0x3d617e837e80cb 0x140a116c41506f9 0x24441e84115822a 0xe82133c2c706ba)) (q (w 0x2b9a163c3d1058e 0xb1c1474347868e 0x297c30b8bc6851f 0xe942018347051e) (w 0x4cc15f83850242 0xb3448a806514da 0xc2c02682f90562 0x35fa147cd1701ae))) (q (q (w 0x345c06b828f01be 0xa3e1af83a081bf 0x18743418d0510e5 0x103c10282250812) (w 0x297c1478acd0922 0xbe406f8821035e 0xe1402682cd0616 0x24540328a6d16c6)) (q (w 0x6040fb854c81bf 0x1e0c35041af8686 0x12842b5428f84b6 0x13407842b18af6) (w 0x99c14788210562 0x105415f81210826 0x3741af81111b06 0x19409080ed1a2e))))) (q (q (q (q (w 0x345c08880df057e 0x4461dd840a81db 0x4e609081390815 0x3b420580351afd) (w 0xd603280df055e 0xafc01a80ab0271 0x345c06f82af01da 0xd40688410806b)) (q (w 0xabc68b80df01da 0x1cc40328d28806b 0x15aa01ac03501bf 0x3064282854302ba) (w 0xe6c33a868f0a36 0x360c0788d8509aa 0x7b409682bf055e 0xdf402680ed90ee))) (q (q (w 0xe741cf80dd01be 0xe1468b8133055e 0x19c0724035806a 0x158c24380ec8273) (w 0x40c0788d8503da 0x1945368b63009a 0x37e06f88771b06 0xfc623835707e1)) (q (w 0x48415f80df0582 0x345c01a8133009a 0x14b42a28638806b 0xb445558821040a) (w 0x124c2838a5b059a 0x10244f884d510f6 0xd1c1f840df894e 0x48427e80730672)))) (q (q (q (w 0xabc09982bf009a 0xc9c06f84ec80e7 0x141452740df8926 0x135406f8a5f00e6) (w 0x19d46c18a6d093e 0x11c42bb86650736 0x345c5b1891510ee 0x1ce0f68065006a)) (q (w 0x37e21a815d1afd 0x345c15f82af00e6 0x1940c98b0680e7 0xd603982bf006a) (w 0x1fcc0c9851902b9 0xdf403282bf07e6 0x37a01acd7f006a 0x345c01a82bf055e))) (q (q (w 0x16e4021807e806b 0x2840a083f1007e 0xf1439484c113fa 0xafc68b804d0242) (w 0x7c201fc2af0266 0x1341f88475014e 0xabc15f8d17006a 0x2860c98d7e80e7)) (q (w 0xfc026804702be 0x282005c0730016 0x65c16180ab05fa 0x3401e899500fe) (w 0xfc15781b10082 0xafc0398133179e 0x11e09080351a2e 0x2ac05782e30159))))))) (q (q (q (q (q (q (w 0x434083804b0326 0x1cc023800b0086 0xafc68b8121007e 0xfc2005c2af0266) (w 0x1340908a49173e 0xfe15f8d17006a 0x2c12023c27f0069 0x2dec28c404b81ae)) (q (w 0x20842a0816710ee 0x345c09083130096 0x2e0058133057e 0x2c056835d1afd) (w 0x7ac0cb82c30156 0x1044ca80e500fe 0x11c0d181b7008a 0x4845e7800d007a))) (q (q (w 0x4cc15f8d17006a 0xa02005c03f055e 0x4401e80f3032e 0x3440538bcf0212) (w 0x134090800b07e2 0xabc09982bf1a2e 0x138c2a0400b807e 0x4614682ac801b)) (q (w 0x664267403583de 0x10a4233403f831e 0x11606a8a028083 0xdb2023cb2d07c9) (w 0x1372025c4e50c3a 0x146c42f404d80aa 0xe6c33a85510a6e 0x1ce24284230852)))) (q (q (q (w 0x25c5b584b70929 0x11dc329845d050a 0x1fe2db85870c0a 0x211c3b880730ab6) (w 0x11c42bb839b0d1e 0x108c21482ad0bce 0xa6442f40738836 0x108c3f285db00e6)) (q (w 0x17bc11988470ee2 0x7c10b40738736 0x8141204097803a 0x2fc1fb84ae8143) (w 0x2be0d580e48157 0x39206fc0ef1081 0x9a407240ed8306 0x1424316836681df))) (q (q (w 0xff2079c669044a 0x22ac2c486290a52 0x11e4318866c820f 0x7c1a882a88213) (w 0x1424197862d05fe 0x20d433482250ba2 0x1952086c6130ece 0xcbc33488170ec2)) (q (w 0xff4284801f01e6 0x18b41ff82250c5a 0x17e40e1401f844a 0x18b41e182ff0c92) (w 0x57e112832f0cd2 0x2bda0c1c459065d 0x64e120818f8956 0x1f241c58b011b35))))) (q (q (q (q (w 0x19a406286290c36 0x1694204842f065e 0x10e42df419785aa 0x179c10281928357) (w 0x41c06f4193855a 0x37e3148c930c52 0x2820d8c6c71ab9 0x1f241da40a1818e)) (q (w 0x70e579838f05aa 0x7c620d86ef10ba 0x15c2133c0750c99 0x18b430e814303e2) (w 0x9a620489f1044a 0x7c442c884b032d 0x18b430e814304d2 0x7c620489f1044a))) (q (q (w 0x4e00982b30229 0x1d246c285730e89 0x1f0c0cb41158e62 0x1cbc3e087c70ea6) (w 0x106c452426985ee 0x1f24580428185ee 0x2bcc16a8055024a 0x1bbc411877d10a6)) (q (w 0x89430e839b0c82 0xa3e28484190836 0xaa640d857110b1 0x10244f88143032d) (w 0x2ac3238af28287 0x1df4429838f07ee 0x1904377828f1046 0x106c112861d0736)))) (q (q (q (w 0xa3e23b8bba8157 0x20ec3b881090fc9 0x1dd4084883c8563 0x2eec3d442b38fce) (w 0x183c23b82b309e2 0x27c415884930b86 0xcbc33483510812 0xb060af88388563)) (q (w 0x83a161c3970cd1 0x369c14686bf060a 0x7640b182250c3a 0xab42c780e518ae) (w 0x4fc09e81da841f 0xb4649e8362858f 0x281217cc41b0a91 0x15243dc41e983d2))) (q (q (w 0x2172182c7b10f5a 0x23cc2fa430b87b2 0xd1e1c784728673 0x2104433885d10c6) (w 0x15e436b43579046 0x17d42d587491046 0x77c1b7435d844a 0x18741fb87491046)) (q (w 0x8941ae86690bea 0xf2c10e875e83bf 0x31c27587a686bb 0x2174041882286bf) (w 0x16f431740838efa 0xe2e65f885286cf 0x7a60c0834303d1 0x14321d0ca5107c9)))))) (q (q (q (q (q (w 0x350429e43b58042 0xa6e357829a8777 0x1f0c08443f781ae 0x8b417b440385ee) (w 0x208c1fb8d1c845b 0x104e0a28b5687ef 0x1a6034869512c5 0x24e42a6821d0291)) (q (w 0x8dc14380b103d6 0x52a10ec1810bee 0x1a6173824300d2 0xe040b180490c55) (w 0x1c74034442189a2 0x12c112406985de 0x1f3c025c38f0ae2 0x1f143e387530f82))) (q (q (w 0x11ce058893888bb 0x11de0f48c3f12c5 0x12402f8d3b0149 0x6044b588fb08ee) (w 0x35c0c0829a80bf 0x17d45e080e505ee 0x20f41c785710d3e 0x117408188151082)) (q (w 0xa6e1e6857c814b 0x10344888a8907a1 0x116405883d1826a 0xddc38b82f70d92) (w 0x7cc27284151782 0x15c4102825b07b2 0x20f43d588df071e 0x337440a87c51082)))) (q (q (q (w 0xe6415240a5814a 0x310400c445d83e6 0xbdc01686e517aa 0x12cc28482ab0092) (w 0x167c3a987c706ca 0x7a200cc2250b56 0x46401a80e500ce 0x1d4c3e380190162)) (q (w 0x1f4c1cd845d0d7a 0x10541be87c28033 0x6600c87ce88f3 0x6046af815718e9) (w 0x49c09480e504ae 0x1f3c3a987c70d7a 0x29400c87c482af 0x27cc19f8d3a8033))) (q (q (w 0xbda242c195031a 0x121e20a841b06fa 0x40c00c44a18ae6 0x16142aa810c895f) (w 0x17b429680b105ee 0x120413981e908ee 0x6040d880670922 0x4161ea8104821b)) (q (w 0xe041bf8cf51076 0x2b6c1c28397034a 0x7bc34f80490ada 0x1b2408680e5006a) (w 0x11c42c7845d0aee 0x29425982ad0736 0x20d43b380190466 0x66257883d1082))))) (q (q (q (q (w 0x4363e98caf0ae5 0x8b42b9427388f2 0x348c0818272845b 0x8b223bc019014a) (w 0x20f43d583d904b6 0x6405284771082 0xc1a00ccd29025a 0x103c47d40a5871e)) (q (w 0x1f1c3a9804a845b 0x18ca025cd070206 0x14d406b86c9035e 0x175417b80e515ea) (w 0x17d434f84151782 0x2c8c42088150ae2 0xb343e4404b8096 0xbdc0588411189e))) (q (q (w 0x187420a84290846 0x15c41ec84e506d2 0x2c8c12d87c5044a 0x337440a88410f56) (w 0x12e69180190096 0x35e0c0896b0459 0x1f1c3a984790a75 0x6be0258d230206)) (q (w 0x11de25284a70a39 0xe041bf810519e9 0x1241c28395072e 0x3940f782750d3e) (w 0x41641e884101ae 0x95c0fb821115bd 0x19c10e81e71216 0x6942b6421d85ce)))) (q (q (q (w 0x394257c1ef08f3 0x117414986c9043a 0x20ec156839b0b1e 0x8cc00c84b3020a) (w 0x1fdc41a87670096 0x6bc41e88410f8a 0x41613987ce8033 0x18da10ec93d0ae5)) (q (w 0xf6417b427380d6 0x1b24033818c8527 0x4a407280b1198e 0x1eac12d896706d2) (w 0x6bc3e28841107a 0x66694804b0032 0x2f3c5c2404b96c6 0x79c48581e903ee))) (q (q (w 0x40c02541298302 0x3f200cc01914da 0x103c38385a309be 0x143c1d5404b8682) (w 0x5ec66983170346 0x4a207ec5fb02c6 0x2b0450c418d80ce 0x1f0435e804f0bca)) (q (w 0x7a20d7c2250c3a 0x17120f4c1810776 0x17c07241f78872 0x6bc34f87c300bf) (w 0x1f041c787d30ae2 0x154403f41af8f9e 0x179c2bb8537149e 0x17d421484230cea))))))))) (q (q (q (q (q (q (q (q (w 0xe6c156847109ca 0x1f4c3a987c7021a 0x6bc657879f071e 0x1f3c3e084e90032) (w 0x29633a80a480ff 0x219c3be84b3110e 0x78c27d8188835f 0x7bc07281b10302)) (q (w 0x6be43381af03d6 0x19340f1c0170a19 0x3fc3908469157e 0x6403a884b0eea) (w 0x112422943ab80fe 0x11640f581b10302 0x1a7c27285a101ca 0x6bc1d5838f0ae2))) (q (q (w 0x1ee20d7c07f0032 0x214c3be83ab8b52 0x14c42bb84708777 0x5c26e8653092a) (w 0x11a455f83a50c9a 0x1dd4274872113aa 0x12cc00c81c500ea 0x72c3a785ae8893)) (q (w 0x1f2402a82e10c0e 0x12942a8846d070e 0x19d430e8537149e 0x17d4214842308b2) (w 0x15c42728887044a 0x6bc1dd8449071e 0x64274843f0966 0x1134376405580fe)))) (q (q (q (w 0x97c1f48abd035f 0xfdc17b41cb84ae 0x1072170c8230836 0x95c0e58c750cbe) (w 0x207c0c082e10ae6 0x14c2cc41cb9046 0x15dc57742e1806a 0x16ec24a862f0bbe)) (q (w 0x1c4c2be84690b6a 0x72c3d38bb1040a 0x205c3b082e101ca 0x12cc4ce8055103e) (w 0x15603f801909d2 0x39203fc38f0d3d 0x187c49541cb8362 0x7bc1fa828d0642))) (q (q (w 0x1d4c3e38d0d07eb 0x62c14143f7871e 0xe3c1fb80e5045a 0x103c00c87bf0f9e) (w 0xb1c2cc418b80aa 0x1a3c2c7838b045b 0x3cc1cd82ad018a 0x3ca1fbc41b00b2)) (q (w 0xe3c1fa441d8836 0x164429877d10ce 0x1126273826c87eb 0xd0422483f705ed) (w 0x64207899d148a 0x3941fa80d701ca 0x62c02a840f01ae 0x11a429c868c8317))))) (q (q (q (q (w 0x1bd40d087251ad2 0x103c52283f501ca 0x56417b86f1083a 0xbdc1af8019081e) (w 0x103c00c818b02b2 0x16401a418b80aa 0x4d407e804a8343 0x1c4c2c78a450dda)) (q (w 0x2ef42c282ad04be 0x7bc411840f0d3e 0x1fbc40f80d701ca 0x35e02a818b0032) (w 0x35c3d381590525 0x103c0c58823103e 0x278a02ac01900aa 0x1a3206bc1810d5e))) (q (q (w 0x18406b888907da 0xbbc21a824681fb 0x6fe0df818b86fa 0x39401a80490335) (w 0x20443be88530676 0x15400c886701fa 0x22241f6814a81fb 0x35e03081b101ae)) (q (w 0xd434f80491101 0x91e3e387530f9e 0x1d619d80750e45 0x1a7c13a838518d5) (w 0x6fc123807503de 0x35c07280fd0676 0x1e203ac01900aa 0x220c22b8049074a)))) (q (q (q (w 0xe8c17b87250282 0x20443dc8a3d08b2 0xadc1d140798676 0x31c08340d7832a) (w 0x35c43218a5501fb 0x116406b82f70836 0x1d403c8a3d0676 0x72203ac01900aa)) (q (w 0x17f414b8a9106c2 0xcec0308075081e 0x15600c805506ca 0x103456783c70eb1) (w 0xbdc3738abf01d2 0x48c20a842d08b2 0x1fac00c857109ca 0x1543ec87e71b3e))) (q (q (w 0x106c0c18a3c80eb 0x1d43f581bf05ee 0x66a03cc0550032 0x1d419d807900e2) (w 0x15600c80550fae 0x1d641183bb0fa5 0xafa03cc25b06d1 0x4b402a40d788d2)) (q (w 0x60e0a08a3c820f 0x66e172839f06f5 0x12a0dfc33b0306 0x7262078185148a) (w 0x19f40be856919f1 0x29141a0804b0d6e 0xec0e4865b081e 0x18745cd89b88097)))))) (q (q (q (q (q (w 0x64a0e4c7d9044a 0x1aac54782d70762 0x7240ad8821018e 0x11a46cf82250c5a) (w 0x1d5c00c84b30fb2 0xbdc20d870d0f76 0x15408387eb0016 0x1c343eb8019037e)) (q (w 0x64e02a8133020e 0x2afc29c804b07e1 0x1f5c090801908d2 0x1540998d170e1a) (w 0x1392025c193020e 0x1563e087cf071e 0x221c3208d350e25 0x1f4a083c45900aa))) (q (q (w 0x11a408341939ae2 0x35e00c80d70032 0x75a083c1ab02e1 0x1640f780a5117a) (w 0x1df44118867136e 0x1fc3e740a581ca 0xed431541718f82 0x3fc0f7884b10be)) (q (w 0x1642418275058e 0x207a0d5c2ad0b1e 0x6ac40b876105c2 0x6c407280a502e2) (w 0x6ae02584810966 0x117435e8a830e15 0x19043e087cf19f6 0x30c2cc41bf8736)))) (q (q (q (w 0x212c3da8d8706d2 0x2bfc3e441c98eea 0x129c527424786aa 0x91c236825f894a) (w 0x2944579857107ba 0x19042408019087e 0x89430e839b0cea 0xd9a149c04b0392)) (q (w 0x2ec43d382a1040a 0x162414988170ec2 0x1d40df84b30812 0x1d609680d70356) (w 0x2bcc211824708d9 0x10fc52887e70ae2 0x1fac3ef84810032 0xe6c33a86410fb2))) (q (q (w 0x12c03a82250c3a 0x14ac015807c81af 0x7ac0b184d1175a 0x56c5cd85c70c56) (w 0x163c3f287bb0902 0xe946bb402b855a 0xbdc112862d151e 0xac410407d8016)) (q (w 0xbdc099841b00fa 0x1fac06b81210016 0xae025801900ea 0x1845ab80d90289) (w 0x148413a4075969a 0xb346ab844e80fb 0x18b4030824306f2 0x338413b40d7844a))))) (q (q (q (q (w 0x1df44db856c81b3 0x11b20a2c0e510a6 0xe5c024832507aa 0xa0c0c9803515b6) (w 0x1efc3e3875302ae 0xe6c32082f7087e 0x1845a6826703de 0x39401581950032)) (q (w 0x55e02584810362 0x11b416683a907f5 0xe141cb838b0702 0x17d46b8841b15b6) (w 0x18b41cd868f0c82 0x9d40248193844a 0x3940f7814502ae 0x8cc5a681b104ce))) (q (q (w 0x64030843f0966 0x654156858f05ee 0x51602584810056 0xe9420c82df0801) (w 0x13744ea85cf0c1a 0x31c050847b003a 0x16ac3be87b90e4a 0x10242c482250c5a)) (q (w 0xc941ea825c82af 0xe6c347841b0716 0x6ae2fa83850a96 0x124033803501c9) (w 0x1ed422e86bb0356 0x106c1c580fd0e9e 0x55c1cd868f0812 0x65417b8145020a)))) (q (q (q (w 0x12c24080190966 0x2af207ec02b06ca 0x3f2082c18107d2 0xb941c940fd825a) (w 0x56c156858f0842 0x2c020a2c1210902 0xb341ff83fb018a 0xe141cb83950842)) (q (w 0x106c3ef87570246 0x56c112862d0fd6 0x5041e08d3c82af 0x5141cf82fd01d6) (w 0x55c68b82bf014e 0x6543eb806105f6 0x1afc156858f0902 0x19043f5841b0b22))) (q (q (w 0x3ae3f287e70736 0xdc4050816309a1 0x106c2f380eb0f42 0x1fac0ca82f7055a) (w 0x120401580fd0f76 0x114a015c04b0032 0x31a4320899113d6 0x3f6552846c81d7)) (q (w 0x105c23884e50cca 0x1ca417b80eb0832 0x1c9447d84690922 0x208c43380a5071e) (w 0xac00c843f0966 0x1f4c6c1881110a6 0x28fa052c04b10c6 0x1841e280751a76))))))) (q (q (q (q (q (q (w 0x19ec5a6868c80eb 0xf2c4ea40eb80c2 0x51603082e70296 0x19ac26e8d6309e5) (w 0xbb418c4157851a 0x264c01c838501a6 0x56e5a884d305e6 0x124135850702ad)) (q (w 0x2d4426980f902b6 0x14e43468ce5002e 0x3944db81ef08d2 0x12444338725028a) (w 0xd94030807501d6 0xac00c843f014a 0x360c408877d10a6 0x29602588630fa6))) (q (q (w 0x16a2075c4690e51 0x1f4c6c1877d10a6 0x3e641180a50f72 0x51619784590e51) (w 0x189420c82df19e1 0x3fc26e85cf0c1a 0xbdc34680c7002e 0x11a4075862d0a72)) (q (w 0xd940308725044a 0x1f4c05287b901f2 0x10fc259877d1b06 0x242a052c0190056) (w 0x3940c089630b36 0xf1423180491a1a 0x1f3c1c782830f82 0x64015804b0f82)))) (q (q (q (w 0x55e058865081f3 0x384230830d04d9 0x56e1e2845108ca 0x11442e7849b08e5) (w 0x106c0d5c32f08b2 0x60447d815b05ee 0x347c231415b933a 0xf14075871300b2)) (q (w 0x207c2c784ae8363 0xab440b8761103a 0x3940d882f707ee 0x12c00c84b302b6) (w 0x3e4052802b0466 0x11a452085c881f3 0x3e609680f882b7 0xbda03cc0c700f1))) (q (q (w 0x105430a41b18ca2 0xe3c14186f1021a 0xac00c87c10f9e 0x55c1b441bf81f2) (w 0xb420abc4b904b6 0x6fc0ab82f700f2 0x3e4052802b0032 0x14e43aa4079825a)) (q (w 0x1f3c2b386bd1842 0x19042fa838500c2 0x106c19784590736 0x35a07cc07505ee) (w 0x35e19784590356 0x217c3b881ef00f9 0x4f4669877480fb 0x1f40d280d902af))))) (q (q (q (q (w 0xe2c07c80d701ca 0x1a3c2c780bf018a 0x106c1cd82ad0b9e 0x12c259807505ee) (w 0x1e44ce82330032 0x1f605280190056 0xafc03d835d07e1 0x184015807d1a2e)) (q (w 0x8fa03ec01900f2 0x11640b1846f0bba 0x2c4187872916e2 0xf1420a825b147e) (w 0x1d4205fc37d0972 0x1aec06bcc210a72 0xcbc22e838508b2 0x1843da839b0cd2))) (q (q (w 0x1f405f82f70836 0x29400c802b00f2 0x3e620d85ce81b3 0xbdc06c81ab818e) (w 0x29403e8079017e 0x1e609680190056 0x48c23183c505ed 0x1f6400c802b1b3e)) (q (w 0x1f603c80311736 0xffc07f82d7020d 0x18b42c781db0226 0xbdc20d8d25055a) (w 0x1f645cd807d0016 0x8cc3f587570966 0x1f943dd8031034a 0x172203ec04b00f2)))) (q (q (q (w 0x19ec24880a59576 0x18403a82fb0796 0x267401881a500fa 0x1f943dd80190056) (w 0x1422018c0790096 0x2f4225404d809a 0x3f203ec04d0186 0x15c457980bf8846)) (q (w 0x10fc0ac84910fce 0x11c433287e50fbe 0xe6c32087d914a2 0x106c06380f281b3) (w 0x1f643d080d905ee 0x1f9c54f840681b3 0xbdc20d8a8f074a 0x89431680d90016))) (q (q (w 0x1fac00c802b0fb2 0x1e401887a10096 0xdf420a814481b3 0x3f60d582f681e7) (w 0x1e843f5802b01e6 0x6406c80790062 0xe946bb80188057 0x106c112862d151e)) (q (w 0x1e843f5800b05ee 0x6603c80310056 0x1df441181a110cd 0x1ca417b402b90a6) (w 0x1234429857c8063 0x17941c3846c80f3 0x7d45288545009e 0x20d442088391716)))))) (q (q (q (q (q (w 0xe6c32081030ece 0x13e10284090d06 0x20e441d8059004d 0x32ec6938103009e) (w 0x157407840278032 0x1d4c3e38402809f 0x341c03f8d2281b3 0x15c43b0810880ff)) (q (w 0x17d420d8b230566 0x102434182f706e6 0x108c1c78466820f 0xd8c3da8af314a2) (w 0x5543d887a70f5a 0x344403f80e5020e 0x641cd86750c82 0x145c12f857c8227))) (q (q (w 0x4f40108d071a46 0x335c12d88b106d2 0xe6c33a8113040a 0x11b2089c4090b12) (w 0x23541cb85450206 0x35c41a882b30582 0xbdc1b985f50836 0x1a3c32080f108b6)) (q (w 0xd9420486830736 0x145c41a857c828b 0x4f401081ab8206 0x81412d88b106d2) (w 0x34440a288f50043 0x44c00c84090b12 0xeaa0a2ccbb09d2 0x70c07282f702aa)))) (q (q (q (w 0x1df442988230056 0x190443387d310ba 0x894316861d0736 0x6fc19d8188837f) (w 0x1020dfc43f09d2 0x15c4020c6750846 0xe3c3e3839b00aa 0x6fc27487cf0f82)) (q (w 0x70e00c87cb028a 0x146c35e83851789 0x14141cd867508ba 0x70c14b833b09fa) (w 0x127c3e787cb09aa 0x70e00c8145037e 0x8b20f8c1f105ed 0x5c0aa80e51b2e))) (q (q (w 0x212c156858f01e2 0x207c0f881c903eb 0x90e00c88870c82 0x106c00f80b9035d) (w 0x3c40aa82f703e2 0x205c3b082e0803f 0x1ec205cc69f071e 0x206c421876d0b52)) (q (w 0x29442118466835f 0x97c1c7857115e6 0xa6412e846683e3 0x237c2b984230852) (w 0x7c440b87a71762 0x7c0d784d510f6 0x13a412180b901ca 0x19040a281bf087e))))) (q (q (q (q (w 0x10244f888870cea 0x355a00fc0190386 0x6b416682f70dde 0x193444189bf1336) (w 0xcec030806f04e6 0x1b3c0338332835b 0x19c23486088487 0x146c1c281b5147a)) (q (w 0x6b422e824309aa 0xa5c19d84fd0a0a 0x89433a862d003e 0x267424f81c3110e) (w 0x7e00c8145037e 0x41c0aa807f01c9 0x1ed203fc0191a22 0x132013c01f004e))) (q (q (w 0x11f4245816d079a 0x4f425e8aa505b2 0x1ea421184d50926 0x97c2b88af3035e) (w 0x294465d8113004e 0x1fc13c8d271a22 0x27c41cd86750c82 0x6423886650812)) (q (w 0x13606c87c4804f 0x13408182b11081 0xbdc1b988970502 0x102434180f108b6) (w 0x23d40138019003e 0x13606181aa804f 0x32ec6888021004d 0x392010c4090b12)))) (q (q (q (w 0x5c4134802782aa 0xbda03fc7d30f96 0xac07281550156 0xbda015c85d0ba6) (w 0x21640fa86ef0286 0x36603f881f1096 0x2e407281550ded 0x1403f802b01b2)) (q (w 0x6400f80f10006 0x294405f402b8042 0x36e43e080550c4e 0x19043e387d30f9a) (w 0x1f431e40558736 0x2bcc1ee8aa508be 0x208c2e987b90926 0x1df442e886310ce))) (q (q (w 0x1ea203ec39b0c82 0x1ecc3d68bcd13ee 0x10244f884d510f6 0x1cc249820880ff) (w 0x15cc17b80b1082a 0x96c1ec823d00e7 0x6bc26a807f040a 0x9e402a807d0392)) (q (w 0x1a0c4f885890056 0x7c23886650812 0xae010843f0032 0x74402ac5b10b91) (w 0x36e401a8be90f52 0x1f4c3e687cf0f96 0xe6c33a87c70ea6 0x1f600c840913e2)))))))) (q (q (q (q (q (q (w 0x124c2e485b109dd 0x1df442e8863136e 0x342c249815a80ff 0x2e642c885f0e42) (w 0x215c421876d08f1 0x21ec2538598817f 0x7bc05f84d517d2 0x39403e807f0172)) (q (w 0x8cc078801705ce 0x10244f8839b0cea 0x11c433282ad0b1e 0x1f61b2843f0032) (w 0x1ea41ec84291621 0x36e43cf810d0546 0x1f4c3e687cf0f96 0x10244f887c70ea6))) (q (q (w 0x8142348aee80ff 0x218c3dc87250926 0x2e6204868310ba 0x81412d896706cd) (w 0x2164421876d0f62 0xbda05fc4090b12 0x196403580b102a6 0x1ed432680e506d2)) (q (w 0x1bc1db8d87038a 0x1be03084090b12 0xf542148aa51619 0xbf433485f509ca) (w 0x2fa206cc365070a 0x35340728c3900aa 0x296c166802501b2 0x1eb435d8bcd0f52)))) (q (q (q (w 0x11c433286750f66 0x21ec1cd845d06ca 0x10244f880bf09aa 0x1cc1b440258032) (w 0x94102825b07b2 0x2e405f806f09aa 0xac1b2807d00fe 0x7c204868313e2)) (q (w 0x844ce843f0032 0x861c880e4803f 0x135414e83f917cd 0xd2c283851a804b) (w 0x1562298d288057 0x34a41998067052d 0x146c1cc86bf0fae 0x23dc27e406f89aa))) (q (q (w 0x1cc282806e80e7 0x1f9c24f81f10fb2 0x19d432087e30fd6 0x7c27480190736) (w 0x275425d805480df 0x1eec694870d08d2 0x11c433284090d06 0x7c03781ff0fca)) (q (w 0xdb4579401f8032 0x1341b44055871e 0x136081876704b6 0x11f43bc82eb07a5) (w 0x10a45e082f70ed6 0x20f42a4841b0846 0x3c400180170a2e 0x23d441a87670fee))))) (q (q (q (q (w 0x40c4208839009a 0xe00f80191976 0x11641248af30f81 0x1f0c39485330592) (w 0x1f1c4ce8549082a 0xe6c32087cf0fa6 0x13600f80190f96 0x3944db81ef0019)) (q (w 0x7cc56d400d90a6 0x2a3c23d85b300ba 0x340e682e70f72 0x184346801709ba) (w 0x3fc32788230676 0xe6c190877d10a6 0x894316861d0b56 0x14e41d282f710ce))) (q (q (w 0x1c9423489d50e52 0x1c4a006c85d0312 0xcbc579841509ee 0x27540e084590e42) (w 0x19044ce83c50e52 0x8c4129405d8736 0x1bc1828d8680df 0x1a8412b822d01ca)) (q (w 0xfec17f846d07c2 0x31c0628451074a 0x11641a880b10232 0x17d46b8838b0b9e) (w 0x10fc02e82f70836 0x18b41cd868f0c82 0x34156858f044a 0x6400f8003009a)))) (q (q (q (w 0x255408c89de8007 0x6c2006c41b071e 0x35ca026c0b1018e 0x84430c405d924a) (w 0xc8c0a481c680df 0x1ce33d8061078a 0x13a03ecb491ae1 0x2b2027c0f100d6)) (q (w 0xcca03fc0dd13da 0xc69440b98092 0xbdc379800c817f 0x3638680eb0fb2) (w 0xe6c2b8804109c9 0x7c00687e68083 0xc05f80190fd6 0x1c43eb8332801b))) (q (q (w 0x2fc001801f001a 0xbdc20d8d9a801b 0x11a44ea8729074a 0x89431687e30e1a) (w 0xc00f80bf0fd6 0x1cc0ac40d98032 0x1e8433d82fa80e7 0xbdc20d85cf018e)) (q (w 0x3643ec806100e6 0x7c05f87eb0fae 0xc0068019093a 0x119a006c12d0007) (w 0x146a00fc2b906a2 0x672039c50706a2 0x2fe00582f7083e 0x34a206cc07b01e1)))))) (q (q (q (q (w 0x367c62f40eb801a 0x8942d2861d022e 0xbdc3f5841b0fc6 0x3400c800b0fb2) (w 0x26fc48540ff8006 0x58c0b380e500ce 0x4cc3f187bb0142 0x1e84030800b05ee)) (q (w 0x3400c800301b2 0x1cc3f24067859a 0x11a421d88c30912 0x1f9c26a84f107b6) (w 0xb4c54783a500ce 0x19d4347862d0b12 0x89420486ab0c82 0x106c3f1870d0736))) (q (q (w 0x3ac00582f70fd6 0xc07f80d90f42 0xa32001c00d0032 0x344a006c58f058e) (w 0x329c0b0406785b2 0x614117407397fa 0x18742f085088143 0x19d418340eb844a)) (q (w 0x38452040ff8736 0x40e16682e91a26 0x103420883b90c45 0x5f418b410781ba) (w 0x44e0a58412821b 0x45e284878d0cd1 0x51620d814386e2 0x34606880d50225)))) (q (q (q (w 0x323a06ac2b70579 0x278c513812f013a 0x50417289e70336 0x2761f6833b0242) (w 0xec0cc8b350109 0x14ac2658bcb03fa 0x24c2097c5a3175a 0xb3c16b8a8f069a)) (q (w 0x89431686ab080e 0x404495838d082e 0x35820a0c2250c3a 0x7c27241538846) (w 0x24f4182401f872a 0x56621482c282ab 0x16242848b990481 0x162c16e415b8812))) (q (q (w 0x58606380c3017a 0x90402982070629 0x5b620485890a12 0x59c12080530415) (w 0xa5421c8d0e82e3 0x62605e80c30232 0x7e1cd8675003d 0xb8c06e803300fd)) (w 0x291c2738033815a 0xff 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363217926),(1,1523743),(3,14161666199),(5,1761313),(6,1072086299564922611997035716622),(8,247607654672743911656362598414),(9,1058470170333364358),(10,100058712506398),(12,15503671327),(15,299615645572639809169036779552),(16,8634112168222302593070),(18,7464226349789387355821756234801186),(19,8486470650093141647406),(20,156),(21,111234531356220838533414989),(22,1040449725315358862),(24,120960976830550),(25,7933054828629255012505),(26,279804674422274725315143262222),(31,127006882013353),(32,299615645572639809168768360480),(34,968389382498361479),(35,479137679226583892740267615202686877818903),(37,129208119935007),(38,986350994248163351),(39,1035946125688234159),(40,127001244287006),(42,58492806419148593447383702105800048671),(46,106393073004367394183233568),(47,319903810725239078894831852134252641894432),(48,14698537099),(49,102816082419832),(50,1794081),(51,100949106322925775902466055),(52,4746655841447030926187035054432370),(55,824258247879999602),(56,1058466318552809536),(57,8670793972343089799310),(58,69823546725036851981639794),(60,65972979515398),(61,113811735502881),(62,106394143082204136831901728),(63,71032730799068513089822834),(64,963884132261617799),(65,4665464276408050625640604620808214),(67,7674638253969699381384),(69,56826525286097205461726660409856114694),(75,517972787932028935),(76,34760565381048965578145826),(78,4766938251957524535278940164612129),(80,1044962121572868231),(82,986403774296506410),(84,66497414120943053429628961),(85,529900600737067967708244738079),(86,116561924391106),(87,102815948431406),(89,1072111384775679615552410804238),(90,119309226369078),(92,1058466322848432143),(93,819738702582046743),(95,4464621016031213133857),(102,25993897523210070901538822),(104,69823399115048315708956810),(106,1892547),(107,38385921050682858184978999755569774646),(108,126457730228257),(110,977399330331181209),(111,1042411407431183614644270325782),(112,121510733349058),(114,1425454),(115,968386083359498375),(116,968358042658750528),(117,4169356017258796933134),(118,127008760717358),(119,102815612420142),(120,15436537990),(121,8523382168583599439904),(122,7822351843439410290830),(123,916146359718112981084990226462),(124,986354844686352406),(126,8080637741129185624095),(127,297139765346391501690844233760),(129,6774896802114429387461011523887135),(130,4685716995400618433632805984452723),(131,69823546725035202713952406),(132,2332724719934108589847604319485983),(134,1040430481513177223),(136,972895731307823218),(137,69823399115048315239088262),(138,100061463969822),(139,7637843807622633086998),(141,8486020246692380016682),(142,8634058125027579117706),(143,1288047087694561294),(145,47834125041696),(146,47834259308566),(147,30225543778783187941187601),(148,38884604643221791435355675125649383566),(149,886399828915092299863573258270),(151,38386042745142293446765427888995115153),(152,69822255308818908762226718),(153,1179681),(155,936862535235518603),(156,113809185431598),(157,409875399880261654),(160,153824247044126196614425510474494964391950),(161,69823103431138356519755798),(162,571990864525514653307196661782),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,26911473698),(167,1058472920454586482),(168,12215058496),(169,487304456113845771186758073423049683206216),(170,69521130654022537161654304),(171,1360122824748253219),(172,66528037380128),(173,53199192671194951473946646),(174,121509458231453),(175,284757040333796326963105349664),(176,23576710133417695477227543),(181,873801141040594990),(182,2332724709052263382128670418395158),(183,972895731106128019),(184,6287829258592954823239396564844559),(185,79168595558430),(188,1053905542240329827),(193,8670956116774760235165),(195,8523413684433464967302),(196,262474420308425731350481592343),(197,8671010166568365187225),(198,38884604643228138406625153414631497873),(199,3763342978062366162950),(201,4198810399501302129190879854198816),(202,1040455773166624883),(203,2332732150294427396269865938714655),(205,1040445326933696657),(207,98968060395688),(208,279804674938864631319263182879),(211,145657968881091017273216750488656086941714),(212,163834346553387),(221,8671010155020405497970),(224,120410617741506),(227,1017933926738837618),(229,8523413677836461826094),(233,842273747646120104),(234,1360113478899417126),(235,1360113478899417102),(236,1360113478899384334),(237,1360112928808026126),(239,927820693914648608),(240,100065222066206),(241,74223746039826),(242,127007485648942),(244,571990564692568890774989701235),(246,917537),(248,911230258850787000569763061792),(251,164379270201350),(253,98967590625448),(255,1053968764360220736),(256,7932924193444406435870),(260,61484056442545548688442607980019204146),(262,55315034689386229911437448),(263,430846658690523080121502654478),(266,102816485367922),(267,517972787932479526),(269,102816619585650),(270,529893347403556231617765097504),(271,102816350888050),(272,102816619495563),(273,819754100241612915),(274,428),(275,1585352840405778464),(277,2398324453952643661847),(283,1072108970650359255324858507286),(285,1396146674501828646),(286,1396146674501828630),(287,1396146674501730326),(288,1396146124410372118),(290,102816619552880),(292,986406530122899655),(293,13208904651217364893760),(294,8006850814872328396935),(296,576949881779781130929118003315),(300,83567246254135),(303,202317723639887),(304,1035871899122786337),(316,8486430115489552654368),(322,6711361570),(323,1441187618644951072),(324,127558851551271),(325,2312410116030310727779912348074015),(327,4316988519395361357863),(328,1585346239577718816),(330,463901001343385614),(332,34155844167305365664702498),(333,450390201588768791),(335,4243043903368260231190),(336,7600878256385832640544),(338,124523824041323385426673696),(339,8154447287109207810198),(340,1035941170838700064),(341,2332729671694228797331117286088726),(342,432),(343,1597473),(346,1040432681274490926),(349,1769969634775760968),(351,1277985),(354,126458267099287),(355,166029410197518),(356,120410953392322),(357,98967926169768),(360,117661570089014),(373,118210990121095),(374,14362542169),(379,1753174),(380,36574212409954727765925920),(382,954878033860771985),(386,69519949756156493655621664),(389,69517404051416831014395936),(392,8670987644721400709314),(394,54978467217414),(395,98967590600871),(398,515045622238861879591110434838),(399,842274846687977639),(401,968389382498607239),(404,1486237360290627659),(405,1058460275534569670),(406,886401642377635721902182293551),(407,6174736416),(409,1058466322848432270),(410,10201276446),(411,8117409665628817825907),(412,648584872633565214),(414,1292563332980850710),(417,1040432131384664214),(418,1053962723422486666),(419,4169446102449443758159),(427,8634112174270958207063),(428,8523364134390055624818),(435,767553655654936990042380681250),(437,26599578134329822517215302),(439,1504246261309030414),(441,1666451723256750181),(442,129207314800791),(443,30790016974870),(446,127008090284239),(451,43435876941838),(452,71031845229238989714702470),(461,413),(464,479137679226583892740415189155276554231831),(475,62568626284338785615609887),(478,8486322024703603441686),(479,124252666609715),(481,12618090910408166268998),(482,120410953375858),(484,118211661160562),(487,963886882650996851),(488,4462669919950422985359186046623859),(491,57181517660198),(497,47834124779550),(498,164713282785576419195440857789105092943895),(499,117269752556261899925921871),(503,20106845318688829157095950734059651103),(504,80273610948641),(509,1540279456911474758),(510,1540279456911474710),(512,1540278906820018198),(514,360331405596942367),(515,62128581705807),(516,420),(519,129208120270962),(530,15052993574142812094489),(531,11437373169657520111647),(533,571992983282041853086264336499),(535,424),(536,297135835857889432578000748568),(537,218255339962374),(539,8486434621845811880075),(540,222653386473478),(542,450409992798068742),(544,1040432681274703918),(547,100953939995946005924724750),(549,224852409729030),(550,6863013050369298194547),(554,968375087236694151),(557,8043748803868984664179),(558,15200662114418351669265),(565,1053962164874338334),(568,416),(570,7158178972145177116786),(571,202317723639856),(573,10551929453568162258958),(574,1747451636638908488),(575,23878056036510077672480790),(576,15705333875),(577,355810211233259542),(578,71032915266509249447051379),(579,127007485534297),(581,1837523629186318408),(583,14508844000472858901004302),(586,194620672491619),(587,194621209362531),(588,194621209395299),(590,15705358563),(591,15436898419),(592,69823103579789032274984992),(597,216056316706822),(598,4169324484365830586398),(599,50180649018115786545989755594252607522),(600,1657439569421631536),(602,134704335839346),(604,986406528108871734),(610,842273746773524594),(611,19647110820264355939139598),(614,4464562474733816840226),(620,508942495779250208),(624,7342497225312352008643822783447046),(626,6174670880),(627,124259244089458),(634,4464580488031405129753),(636,130305953980587),(639,91284894117785883143168038),(644,17594266599438),(645,124259109585010),(646,54977863237638),(648,14942074387581001416719),(656,3689560502618174930959),(657,100065222270992),(658,517972787932512298),(663,63779392602162),(667,490950639741468744),(668,120960977100914),(671,118211795632242),(672,26391433527334),(675,204517015437396),(676,36574212409954727765934112),(679,1099002568590942322),(683,102816619511922),(684,7890704121567751854611087714009160),(686,968387731620216967),(688,761200153763561526),(689,544997684231733304),(691,1585329197147226129),(692,124256962101362),(694,747746615026361894596247896098),(695,66527433523256),(696,62128313196576),(697,4464621020978478514208),(698,544997684231667760),(699,3416435),(701,127008761389254),(702,26039058466),(703,4206308040657774854162),(704,66526628208720),(705,11806425149669892284448),(706,35737886392352),(707,27448344610),(708,3449143),(710,299615948062335599815445184537),(711,3547439),(712,1585329197147217937),(715,3318031),(721,127008761258150),(723,11437499269896189689875),(726,3547423),(727,26374602786),(730,3187043),(731,27112800290),(736,20066369570),(737,517967839459205205),(739,11142315338119512449038),(740,58830449360938),(742,124257364779122),(745,113257751445536),(746,36574175408367542556950545),(747,450407795184123927),(748,765690009562390577),(749,11806970149549589790752),(753,1400676665629884454),(755,3547447),(756,12550496302),(757,62129386946608),(758,747675611052908593),(761,972895730300936330),(762,66526292607008),(763,3547457),(764,3187015),(767,3318087),(768,819738699427610656),(769,544997684231725112),(773,1103500118286581875),(777,517963990832963606),(781,3481935),(782,3514703),(784,91282533294896190184472590),(788,3449175),(790,3514711),(794,3416411),(796,450406147326279714),(797,80273610948638),(802,15772114990),(811,8043748798918967836787),(816,8633913987295756763182),(818,3416427),(819,3481963),(820,5906235424),(823,1058460275534078091),(827,544997683157917728),(831,1053908291220725859),(833,3449203),(834,30226318681666765529038854),(846,16443400371),(847,4464621016580431929376),(848,66528238829624),(852,981902925864427635),(853,396364600662482975),(874,12550856818),(877,83567246254110),(884,1042382087290659613793833115686),(887,14362214489),(889,1035945575864393792),(891,70730241085243671257890931),(894,1062970472567038067),(895,1103481976277581939),(898,129208119345182),(904,56524034345510701504708722),(906,981904029939548275),(911,127008761127078),(913,986405979695497331),(916,120960977657970),(927,1017931725836279922),(934,827042477460455760500823244872),(940,80273610948672),(945,129206509478058),(948,1040449725382910154),(951,1212449),(953,8634058125027780444298),(955,986407080079573106),(956,968391028141899890),(957,950359589014364275),(967,109412029908202684592807978),(969,896338109720951381094214139946),(970,8634062633025789837426),(972,119852807954519),(980,108203325485551235583762470),(1040,12214255649),(1042,7261682063566961941832633420562511),(1045,93698613726890970654892070),(1078,13429720619805338624043),(1083,15435874337),(1089,1058466322848489614),(1091,3383355),(1094,11142342353119804121105),(1095,1058459725644046478),(1097,3383583),(1100,126454038577241),(1102,824256598410469415),(1103,114363101986887),(1107,932357836364963985),(1108,783720353071489158),(1110,846849518089030855946956030024),(1113,873801143792361606),(1118,3383599),(1131,932341891634348167),(1133,3088695),(1135,544971292731113504),(1140,463901001410535438),(1142,36573843430029008950460454),(1143,1099006966704472251),(1145,9664339998),(1148,3481959),(1158,3514721),(1159,927837185045168150),(1161,12550856851),(1162,13825064993),(1164,11142297321521979711530),(1167,2398328957001978265617),(1168,14698537165),(1169,3481903),(1170,113261912137782),(1171,3383607),(1173,1504264403250921486),(1178,103371201177185291808202822),(1180,1040432131183337622),(1182,117659958714422),(1187,117659959230487),(1195,1044962122311000233),(1203,4464621008333423632416),(1204,12215058489),(1205,15503745190),(1206,13208413754460270542886),(1208,8523413682232025497734),(1209,1053905541636317214),(1210,968374535332282392),(1211,873796744135131270),(1227,64987400504012844940984455),(1228,8486484158686758821927),(1233,12550873269),(1235,129207784399021),(1240,11437499272096421175318),(1241,873801144329126022),(1242,12550594707),(1251,1040455770481934478),(1253,100063678767134),(1258,14698561693),(1260,8486470663288824971398),(1265,129207314825423),(1267,1058466323519627465),(1272,3449191),(1274,118211594215559),(1276,927841582420713487),(1278,14698561741),(1281,968389382498336903),(1283,8671010166567827783815),(1295,15772377293),(1296,113643491669308518970097698),(1298,15772115083),(1310,129207382008015),(1311,1040449725517127830),(1313,71032730812578761746538634),(1315,129207784562893),(1320,1585333594590093344),(1323,10551893420373096783894),(1325,13208413754460270772294),(1327,15704342561),(1334,14630469665),(1336,8486322008206566809616),(1337,13577312604387052888111),(1342,8486430115489485545514),(1347,118207567044679),(1351,12617969311018801094687),(1352,1040455772629491847),(1358,1666430276136091730),(1364,113652751966364216383438932),(1365,972895730301067417),(1375,129207382007947),(1381,16376365165),(1384,972895730502393991),(1388,7637771781922016583734),(1389,1855545174051389472),(1390,968374537145409671),(1397,972895730905047175),(1398,12618090908207934595091),(1401,1585329197416046624),(1402,1040450275608289415),(1408,284756435391235138336973930502),(1409,1040450275608043655),(1414,247614002861602096447494873094),(1415,6643924998),(1427,569517707961641409315949715604),(1428,120410080764051),(1436,129757137756339),(1439,1058460275534053515),(1441,13825089566),(1442,130307833036971),(1446,1040455772629557383),(1454,2914833287466285522969),(1456,1666447868322136114),(1461,11437499272096421175334),(1469,14698496157),(1478,129207784546474),(1483,4746653365566915461945481910894726),(1485,113253993013263),(1486,7158178969948368552070),(1490,98967590600768),(1494,8523413693231168536710),(1496,113261912113209),(1499,12765867561265159356490),(1502,13825605713),(1507,12322906976431257542726),(1509,127008760987814),(1510,8634112154473641828406),(1516,792729753027223687),(1517,788210208870621214),(1518,96768768532615),(1529,13355929156955920621615),(1531,8486186851289478258711),(1543,7932924208287813410846),(1552,1040445877024596103),(1561,8486430115490425069607),(1562,1035927977369919527),(1564,8633913996085943459883),(1572,1035927977906790439),(1577,1585329197415661585),(1582,118761685672083),(1587,117581244339748101895807014),(1590,916111901088998416896095567906),(1604,936862535235256395),(1613,4766938247725361725835215040094342),(1621,819734301381173264),(1622,8670757939147554734219),(1629,1523770),(1637,6494042131851751071879),(1638,12027736552154121953286),(1641,11142342363015744405542),(1644,1532016),(1649,824242854582894622),(1651,13872496536164938293303),(1657,130307833036987),(1665,108203104088588605979025455),(1675,1245217),(1676,14508844000472858901004305),(1691,1040455773166624918),(1700,1058470170803527819),(1705,1040455771018895529),(1709,7158178974346951868550),(1710,1040455771018879144),(1715,13872496542763753201751),(1720,1585333595462623264),(1721,1585333595127021600),(1723,14698561569),(1729,983073),(1730,12214280222),(1731,12214730809),(1739,113257214238735),(1743,13825089600),(1744,810745251450986526),(1746,886401642377635721902182555727),(1748,13577312604387119996975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b42f38171023d 0x240078012823f 0x12ac2c94009856e 0x2d0c1f1400f80b6) (w 0x5be1e3816e8027 0x5be0b78abf0c75 0x6661f385f90e99 0x89430e873b08d6)) (q (w 0x1cf4020419d8e7a 0x14627480510e82 0x11f20d5c2f905ed 0x5642a48423003e) (w 0x17d422c8030835b 0x5ba018c74909ca 0x10417b87411606 0x105439e87490026))) (q (q (w 0x116439b87450ae2 0x1062748b4309ca 0x1a0c29883a50149 0x2c410440a58812) (w 0x179c4b982051362 0x102434189f1055a 0x6be26a84f482df 0x3920a5c14b12e1)) (q (w 0x5fc07241b18372 0x1ae03580e482ff 0x1b20bac17501c9 0x734454406d839a) (w 0x6e60f380e4836b 0x3920dbc1b701c9 0x77407241818302 0x5de0bb80e4837f)))) (q (q (q (w 0x3920e1c1f901c9 0x7340c341c5914e 0x72652180e4830f 0x3920eecadd01c9) (w 0x2f7407241e79166 0x7d60e6890e83e7 0x18820fccd5d01c9 0x10ac07241fd839a)) (q (w 0x82e49c80e4840f 0x392108c24501c9 0x73409b422d92ae 0x8be64d80e4826f) (w 0x392118cbdb01c9 0x332c0724243995a 0x91e5ec80e4848b 0x39212ecda101c9))) (q (q (w 0x10dc0724267889a 0x9ae46b80e484d3 0x392031c06301c9 0x2e7407241318262) (w 0x9ce4e380e484db 0x39213aca9101c9 0x7341de4237846e 0x7360e6820e84ef)) (q (w 0x392107c34301c9 0x7a407240a98152 0x56e0ad80e483d3 0x392039c07301c9) (w 0x1a40724105820a 0x13e02780e480d3 0x3920c6c18d01c9 0x2c17b40e58252))))) (q (q (q (q (w 0xa06060850c8253 0x108c214801f0c71 0x1c9c30185630252 0x8cc6c287450e7a) (w 0x13a400187490e82 0xa0e37485f0803f 0x10240d689f118cd 0x1a3c51041ad89aa)) (q (w 0x22b2146c25b0736 0x1a1c303854707b6 0xca149c14d0b5e 0xefc11d42978ef2) (w 0xac608085208547 0xace25484a30a59 0x4fc0d4808f03ed 0x2dac11d823f0036))) (q (q (w 0x7bc0b388e91232 0x39e17880e68037 0x4520d4c1670481 0xbdc0fbc7490836) (w 0xdf420a8114856f 0x57e20d815e8573 0xada15ec7eb0fba 0xade119801f0096)) (q (w 0x7c02582330572 0xb06025872e8573 0x1c0422c804107a1 0x139420a83350162) (w 0x2d0c08a817306ee 0x12c11987491396 0xae41608205003e 0x19dc3ec4041803e)))) (q (q (q (w 0xada0b9c7eb0fce 0x4f41b340418082 0xacc15685e716d6 0x4f610284090d06) (w 0x324060818f1055 0x81415683770bce 0x27604e8a3c831f 0x10409484b3031d)) (q (w 0x1cbc11987491396 0x10600f804b0e4e 0x8141bb85d70251 0x1cc4393873d09b2) (w 0x1d244e587450e5e 0x1f415e418f8466 0x1f7c20d81730ae2 0x63a03ec7e70fd6))) (q (q (w 0x106020801f0096 0x63e06481650481 0xab435085e70545 0x6460c883168547) (w 0x7c02580410e09 0x1060f7851c803f 0xbdc20a84d502dd 0x36140fb81150e8a)) (q (w 0xc3a487410e5e 0x1d12025c01f0466 0xc6c18d850c06 0x8cc025812910ee) (w 0x20740f888568097 0x19d4320885f10c6 0x5e442c416f8736 0xf6c1d981a682f3)))))) (q (q (q (q (q (w 0x102434185310a5a 0x199419384ed0a0e 0x1e3c3b041a788e2 0x1cba0f8c13f0ece) (w 0x361215bc04b0032 0x12cc09e82330032 0x1cc209ec04b056e 0x6400a42b98006)) (q (w 0x66119804b027a 0x176a025c13f02ad 0xf3a160c85f03de 0x275408583eb014e) (w 0xa0414f40a788d2 0x63c20486830566 0x4a415685e7040a 0x163c15c804b056e))) (q (q (w 0x6600c813d055a 0x1c9c39e84d50519 0x6439887410e92 0xc3a2410b8006) (w 0x180a085c10b027b 0x4a43a08d831b0a 0xa64018819c831f 0x108c2c287371686)) (q (w 0x1c9c39e8159090e 0x1d0c08a8d850e92 0xc00f873103ee 0x64119810b0966) (w 0xa8a018c0030e8a 0x68c0b184ef0922 0x199428a85d90bda 0xd94149411588e2)))) (q (q (q (w 0x136c112862d0966 0x14e4235419d8d42 0x81602482311256 0x81408a8acb0a3d) (w 0x24545a1840708b2 0x106c3508543033a 0x3614393873d19ce 0x8cc39881331b06)) (q (w 0xe6c34786750252 0x42c52f82250c3a 0xc00f80310032 0xf842898580822b) (w 0x1a1c24b854717e6 0x1a842be814d0b6a 0x1c9c39e8ce70836 0x8cc3988d831b0a))) (q (q (w 0x19941cd868f0252 0x4542598a5f08e2 0x6408580031976 0xc3a2801f0062) (w 0x7e20a85908033 0xbdc33a80250c05 0x1cf43978027110e 0x1d043a487310e4e)) (q (w 0xc00c872d0e8a 0x84396403189d2 0x8601880030032 0x1d2439e804f0355) (w 0x6439687450e82 0x8ba010c0210006 0x95c36d82b501a6 0x1d2439a87310942))))) (q (q (q (q (w 0xc00c872d0e8a 0x72c39640318042 0xc00c80310902 0x4e419c40318042) (w 0x18403a866105ee 0x13e00c872d0302 0x128447982570261 0x13c03482f70bea)) (q (w 0x1cb43a287490e62 0x84018870501aa 0x1a2a010c0190006 0x36441040318896) (w 0x8ba027c0210032 0x345c09c807304c6 0x6044b5807b0266 0x4cc0c682be80d3))) (q (q (w 0x2084034800b0242 0x86010804f0032 0x72a027cb970239 0x19d401240698902) (w 0x1cb2039c4d90736 0x1d0203ac0030032 0x1c9c39e873100e6 0x8400187450e92)) (q (w 0x35603a80d909d2 0x171c2cb845d00b5 0xab40b4858f0b6e 0x1ecc0f785410736) (w 0x1ed461c87b90f62 0x1e7c3a787ad1042 0xc1b280190f42 0x932085c0d50042)))) (q (q (q (w 0x122c01c80fb07aa 0xec0698997026a 0x12407888f302b2 0x161c0b185c70a0e) (w 0x19d42c780410e02 0x15d412b86db0a82 0x6941cd82ad09aa 0x1cc43a081ef09b2)) (q (w 0x1cbc393873d0e86 0x8400187450e92 0x334a01cc10b01aa 0xe206ac4d9113a) (w 0x21b201cc10b01b2 0x154c02085eb06a6 0x194c33884950a5a 0x1a0c2b6858704e2))) (q (q (w 0xab420486750b1e 0x1d140f784d90736 0x1c9c39e84e90e0a 0x1cc400c80210966) (w 0xc01c87490e5e 0xab42c7856c81b3 0x4dc08940fb83de 0x1a7c1c288f31842)) (q (w 0x42e17787450e6a 0x1c9c25980fb0e89 0x3643a181a50e7a 0x64010872f0e62) (w 0x11f206cc0030072 0xd5426d873b0ab2 0x16042f5818307aa 0xe141cf82fd1b52))))))) (q (q (q (q (q (q (w 0x7bc39a873d06ca 0xe6c33a82250c5a 0x32c000859c81f7 0x1cec30983c30046) (w 0x19bc31d8089013a 0x4cc071848701f6 0x12cc68b82bf00f6 0x4a439a87270e92)) (q (w 0x18b439880390e0a 0x1cb406c8021044a 0xc3a280030032 0x2141c285ea8003) (w 0x132c6a9803d09a6 0x136c15d40239796 0xe141ea85930bd6 0xd3c1bf80f500b6))) (q (q (w 0x12442e48bf30642 0x345c09980770046 0x1cd439e874906ca 0x7bc23886650242) (w 0x334c00e804902c6 0x163c39881a50e8a 0x1d140f781fd055a 0x163c398872f0072)) (q (w 0x840008743055a 0xc00c872d01b2 0x220c0cd806c8003 0x18419d8a3d01c2) (w 0x46415540098012 0x9c02f86b2803b 0x15c41c782f70baa 0x1cc439b87450026)))) (q (q (q (w 0x6400187490e5a 0xe3c02840218002 0xc3a487370e8a 0x67a010c0210002) (w 0x7a4105820f040e 0xdba011c1810002 0x12b201cc1d90512 0x1d1401ec737071e)) (q (w 0x401082b90006 0x72c01382f68043 0x1d400180010026 0xe3c25680210902) (w 0xae400187370e8a 0x2f1c39d40138002 0x25d45558777059a 0x187420a842d066a))) (q (q (w 0x1d241c782250ae2 0xe3c3a485f505ee 0x1d439b87450e86 0xc00080210026) (w 0x1a7c3be80fe8027 0x912010c38f03de 0x34c01d820d04ba 0x98409080191042)) (q (w 0xafc0998b4301e2 0x4c00c88211a2e 0x9e00180010e62 0x338c08282650045) (w 0x6441082670016 0x2a40e182428047 0x40c082070046 0x345c00c88210016))))) (q (q (q (q (w 0x14da011c7050026 0xb3426484910b86 0xe402b8b0107f6 0x29cc2f5835509a6) (w 0x18b422c802303de 0x160433a89230c36 0x221c2178225017e 0x1c9c39784e90e0a)) (q (w 0x2d0c39b87310e7a 0x4c094841b0002 0x39403482048047 0x6441087370242) (w 0x1164005842f0c36 0xc5a187490b02 0x12bc00981290002 0x8c52f842f1246))) (q (q (w 0x4c3a48019057e 0x1cc439e87270e5e 0x601384b30006 0x600081330025) (w 0xe28283851b51 0x2a72000c0010279 0xabc00940198922 0x4e13780018002)) (q (w 0x2011c6450001 0x54c334402784fe 0xac1bd83850246 0x56426a8321059a) (w 0x1f8c0ff811b0496 0x1f943f587df0fce 0x199c47c839b0cea 0x23ba015c365085e)))) (q (q (q (w 0x11a44ea89210d3a 0x104201cc00104fa 0xcbc20a840b000e 0x92413e86fd08b2) (w 0x218a003c0010592 0xee22c85251ae2 0x2ca405184510642 0xec2b540518002)) (q (w 0x14439186ff0642 0xee000827d05ee 0xbdc01d830b0f61 0x19044908cf3000e) (w 0xac00081a30736 0xe439080230346 0x13e459c40078046 0x2dec13e846913aa))) (q (q (w 0x1c014803b8002 0xafc01c803a800f 0x1e0138023000e 0x201cc1a3004d) (w 0x85400040578426 0x17e0d9800080b7 0x2034c1bd0001 0x11d4000406d8362)) (q (w 0x1ee13d800080eb 0x2042c27d0001 0x2bc00040898436 0x2a60db8000813b) (w 0x2057c21f0001 0x131400040bf8432 0x36651280008197 0x2070c5e90001)))))) (q (q (q (q (q (w 0x268c00040e58392 0x3fe0f3800081f7 0x2082c1d30001 0x2ca400041138aae) (w 0x46e00984fe822b 0xa12091c5cd0001 0x88400041318026 0x4f64d98000826f)) (q (w 0x20a6c16b0001 0x3bc00041538daa 0x5a66a4800081df 0x20b5c9130001) (w 0x26d400041838422 0x66e6798000831b 0x20cec9a70001 0x1c4400041a5863e))) (q (q (w 0x6c6009857e8357 0x20d9c73f0001 0xe2400041b784d2 0x2060408000837b) (w 0x2031c0630001 0xcdc00041c984da 0x74e6ad80008397 0x20f3c0130515)) (q (w 0x4c270400199b2 0x5c6009817083d3 0x47a0c4c0130311 0x4c0d3411f8026) (w 0x2445e685308027 0x15aa047c0bd011e 0x24844ea8b45096a 0x1ca2048c08508d2)))) (q (q (q (w 0x1c920d3c54f0aca 0xbdc0aa80c701f2 0x1c84048849d034e 0x1c04887010122) (w 0x3e404141558046 0x10fc16881f7018e 0x70c123408385ee 0x5543ca8082834f)) (q (w 0x9c01180070152 0xafc04880268107 0x1e0118083000e 0x1c041803b057d) (w 0x1ac2ae4007804e 0x2a409e80838102 0x124c44c82a88123 0x80c082853104ca))) (q (q (w 0x77406d83a504a6 0x2a404e86f7068a 0x1a0c078817f000a 0x2440a9816f0812) (w 0x1ea048c0070046 0x416030808303a6 0x412048c091004d 0x369405289150346)) (q (w 0x21410180890926 0x23e452f81831b06 0x24443b8129085e 0x2172003c023000e) (w 0xcbc320841b00a2 0x28c22884590736 0x31c0ad405185ee 0x29633f885c8123))))) (q (q (q (q (w 0xd6c0e2810f044d 0xcbc22c856b0336 0x182c20a839b0c82 0x15c4bb809b18ba) (w 0x72401180e1010a 0x24f42b386ba820b 0x12409c847b0f6a 0x41417b804f03ee)) (q (w 0x16b41cd864101c2 0x4160038023055a 0x1ac13580370239 0x4cc09c804e821f) (w 0x38408781050016 0x32aa082c0070046 0xb2c0e18c5d003e 0x19040e4804f00ae))) (q (q (w 0x2c9a00fc1bf0736 0xbdc1148935082a 0x7c00282f10446 0x95c6c38d85010a) (w 0x17dc0158601050e 0x68c15682250c5a 0x474166877303d6 0x1c0118105037e)) (q (w 0x5740e5401f81c2 0x1dcc00f8121057e 0x8c0708105037e 0x7da00fc027000e) (w 0x13e17b82d10122 0x72407f80a313b2 0x24600f80850406 0xdc2f9871513e9)))) (q (q (q (w 0x13c00286a90372 0x38404282030122 0x10c201bc007003e 0xa941ee830906ae) (w 0xe3c2b88af30bd6 0x38c6c38bb115b6 0xdc0f58601050e 0x1e4c04282030566)) (q (w 0xe6c32085f702de 0x1024341842f0cce 0x127c00f80e5055a 0xde0d1800701c2) (w 0x245443b878f14d9 0x199c0d1803714be 0x127c00f80e5085e 0x7e013800701c2))) (q (q (w 0xc1201bc2030109 0xbc417b841b0d56 0x69c08e81e1059a 0x6dc0a680ef00d6) (w 0x1002027c06d0002 0xbdc62980c70886 0x3bc0d382f10dae 0x190431682cd029a)) (q (w 0x21041cd8225023a 0x219c3a480630f72 0x13e03681b7009e 0x4cc0a681a701dd) (w 0x1ac003804e80d7 0x1522027c027003e 0x1d5c39887e300aa 0x19043ef87d90fba)))))))) (q (q (q (q (q (q (q (w 0x1ae112861d0736 0x1b2c3628047046d 0x32ac35a86bb0d92 0x190415681a703c2) (w 0x1ac22e81750736 0xe6c0ac814d01de 0x13c00f80070002 0x208c02a8840803f)) (q (w 0x1df443387490ba6 0x190430e801f10a6 0x13c003839b044a 0x29b41a381ec803f) (w 0x4a452f891510ee 0x1b40278007003e 0x97c40b401f804e 0x13e08081e8808f))) (q (q (w 0x124c0274055814a 0x7c04180f0809f 0x1054101820880d7 0x124c26a82c503ba) (w 0x210441c88250ae2 0x1a0c21788f9102a 0x20e07881830812 0x422048c2c50cad)) (q (w 0x13c3ec88130156 0x7c452d82cd0122 0x10bc33388f90926 0xe6c33a8183008e) (w 0x13e0788017000a 0x2bcc1c7841b0331 0x13c40d82a9064e 0x89430e864102b2)))) (q (q (q (w 0xe6c33a8183008e 0x13c02a8822809f 0x3c400b842f0cce 0x80c0ee404f8106) (w 0x25cc6d280130e72 0x13c3a087490e6e 0x10bc47c816f0106 0x19d40c1804701e2)) (q (w 0x36946c140138736 0x4a452f8877122a 0x10bc47c81830026 0x11e20d81088027) (w 0x13e3b087d91026 0x8c00f80070025 0x1e00f815300d6 0x902009c7930fc9))) (q (q (w 0x69c0fd401f8bc6 0x95202ac09d0392 0x31c092406b834a 0x24d43cc893d075a) (w 0x20e112862d05ee 0x120400380ed0391 0x1c13a81c88123 0x242052c06d0902)) (q (w 0x704041409180da 0x13442d181f7059a 0x1b4240819505ee 0x15c0fd81770146) (w 0x1c04e8085014a 0x15bc2238bb08107 0x12403182cd082a 0x9cc2688c5d09a6))))) (q (q (q (q (w 0x7ec0bb8bad045a 0x140518057068a 0x2a404e80070122 0x1b4112861d0902) (w 0x20e042808300c7 0x4cc0bb813904e5 0x244031805703f6 0x1204042809d000e)) (q (w 0x7ca031c08300da 0xfe1ac82f5007e 0x4cc5de81df05ed 0x3bc0f28055007e) (w 0x18c03a805b015e 0x9c04280070152 0x1c7c6a98440807f 0x120202ac18103f2))) (q (q (w 0x1c01f80550046 0xdda003c03f02a6 0x10242c4823b17ee 0x29f405c82948047) (w 0x9e400387e30f42 0x1dec6bb89e3000e 0x8a01fc1a3010a 0x2d452380dd12d2)) (q (w 0x127c0038c5d13b2 0x16002809f0406 0x1e8420d80c701bd 0x2662011c2f70fd6) (w 0x334c0258c49008e 0xacc00282f70046 0x21410182230ef6 0x248c23885770346)))) (q (q (q (w 0x1c00a8409085e 0xedc13c4005807e 0x1c00a80050fce 0x80c06381a8800b) (w 0x1624042818f10ee 0x208409480070812 0x361c2134023800a 0x8c01fc745186a)) (q (w 0x162400281291042 0x142002c0070812 0x45422889fd054e 0x214111877b013e) (w 0x4a011c0650346 0x12c09840138056 0x248c23886650026 0x26c159876f085e))) (q (q (w 0x8c04282030446 0x1c00284710aee 0x9e453e40058346 0x8e0c485088027) (w 0x1f92002c005004d 0x1f8c3f587a1065a 0xf5c2938d668057 0x31c0b384d50482)) (q (w 0x1a3c39887e30fd6 0x1c20485890736 0x1d244e5801a80a3 0x1624028812d0e82) (w 0x1c21784091246 0x46a00dc8210252 0x29c68b40558b82 0x30c18a405b857e)))))) (q (q (q (q (q (w 0x59c04c816d011e 0x1e843ab87df0fca 0x102434187310fc6 0x1b614d823e80c7) (w 0x10bc49182c70045 0x205c3b0806c8047 0x16420485891762 0x291c073896880db)) (q (w 0x15c00981490476 0x2140d180690406 0x1624002849f004e 0x1600381670812) (w 0x904049804b00f1 0xfc063805112ce 0x59c029800505ee 0x162421789230046))) (q (q (w 0x1627480070812 0x21643f1896710b9 0x152002c007000a 0x1cc40b3801383de) (w 0x1c9c39e87410e8a 0x1c2178923000a 0x943dc400589d2 0x1e842c187ad0e9e)) (q (w 0x13a400287b10f6a 0x1c1cd86750bde 0x85c1818160800b 0xd9423b816d1a06) (w 0x12c1608cd3053a 0x18c13c83b70b06 0x248c1cd86750bde 0x8e0b3842f11f2)))) (q (q (q (w 0x1f8c2c1825b10b9 0xe6c2f7802310b2 0x1d1409587428047 0x10bc47c80230e82) (w 0xe1464485c88047 0x296c2ba81d1059a 0x12421788f90f52 0xd40f789f90f72)) (q (w 0x1ed45e687b30f42 0x1d3c3d687b10e5a 0x1600380050046 0x1422011c0bd0b4d) (w 0x6c01f40518536 0x1427488210252 0x15600384090b12 0xb6c3a480230871))) (q (q (w 0x1ea402584a50b6e 0x6c0158d03042e 0x162443b8167007e 0x10bc204892311f2) (w 0x14094882100aa 0x55c3ab4005800e 0x11dc286401b827e 0xae1cd867503de)) (q (w 0x144401587df0b6d 0x6c2f380530046 0x4ea011c2ad0b1e 0xd3c1c18329059a) (w 0x19942e484ef0642 0x12c418e402b88e2 0xaa01fc39b0cea 0x1242198611161e))))) (q (q (q (q (w 0x74408c805900a6 0xc04147402b800e 0x2bb41fe852f07be 0x141c0158093012a) (w 0x73c0e88477007e 0x18b41cd86750046 0xab42c7801b044a 0x1f9a011c119000e)) (q (w 0x65417b8023076e 0x8e00380050902 0xae02c82a10fb1 0xac01182c10fc9) (w 0x8e1cd85ef000e 0x208c03681cf11bd 0xc52015c0590fb2 0x142406180bd0fbe))) (q (q (w 0x7bc42585b6807f 0x76c0ec8439007e 0xb1c28480c3017a 0xfe00382ad0b1e) (w 0xab42c782c700a1 0x1c20486830566 0xfe284803f0472 0x1c1668103088d)) (q (w 0x14611581d88097 0x1c00a8023007d 0x1d3c01a87a08047 0xfe3da80070f5a) (w 0x64a02ac0230e5a 0x1eb43a787b9008e 0x15e3da800703de 0x27e41be82f70f42)))) (q (q (q (w 0x2d439680550092 0x8e00280070046 0x1a0c009823518d9 0x161415684090b1e) (w 0x12cc00381ef11be 0x1cc439e872709d2 0x1563a280050046 0x41a031ca070011)) (q (w 0xf9441e806d943e 0x219c37d838714a2 0xb1c17b81ef1096 0x2c405b80c700a2) (w 0x142415086410b1e 0x8c003839b055a 0x1f7203cc055000a 0x30c373806d087a))) (q (q (w 0x1c2848b5d0162 0x1f6402a87df0eae 0x1b6002802300f2 0x224c3208d9f1ae5) (w 0x1fac03682f708f6 0x154015805500f2 0x3334547402b800e 0x17fc28883b115da)) (q (w 0x19d400d84770b6e 0xab41cd862d0b1e 0x1b602981ef044a 0x1d8c195839d0369) (w 0xb406e818b0d52 0xbbc011800702a2 0x1e6015800506fa 0x1424156858f00a1))))))) (q (q (q (q (q (q (w 0x1362028c3b703de 0x12401683b704b2 0x14003807900a2 0x1422028c02b00aa) (w 0x18c15e4079818e 0x12cc00380790092 0x1401187df06ca 0x15402882f70056)) (q (w 0x14403c82f68047 0x1b41db406380aa 0x14259800700c6 0xbdc015836500aa) (w 0x1a011c02300a2 0x27e401f402b806a 0xfe011872d000e 0x1eb43a7802b0e59))) (q (q (w 0x8c3da80230f42 0xac02480568057 0x1e8401f837d05ee 0x1401180b50e5a) (w 0x2bd412880a0800b 0x2fc0e9818501b6 0xae01d80268047 0x36401140298052)) (q (w 0x2052011c005010a 0xdcc0d08823009e 0x20f201dc4090d06 0xec01fc867008e) (w 0x163c341801b06e6 0xbdc0b982ad0812 0x8e00380290046 0x15c420280b1150d)))) (q (q (q (w 0x120a014c38f0906 0xee02c82ad0166 0x3ec0bd805f062d 0x13e127825500f6) (w 0x1d14398803d000d 0xa43ec40238046 0x208a02ac7e700a3 0x11dc012c81b004a)) (q (w 0x163c33a803b0036 0xab41cd84d903de 0x14274800700aa 0xbac04340558046) (w 0x2b456883130636 0xae01582c9143e 0x23422584250199 0x15c015883c80af))) (q (q (w 0x73407881eb002e 0x207c3f385090022 0x15442587751b2e 0xfcc00380050466) (w 0x3ac3ed40118046 0x5e3f387d91736 0x7bc23b81a10049 0x961cd867509b2)) (q (w 0x20bc377819710b1 0x6c012884b103e 0x1c15680170b1e 0x46011801109d2) (w 0x8c3a085750e91 0x1c398874503de 0x5a008c0111686 0x192a011c7d90052))))) (q (q (q (q (w 0x7bc01d400d801a 0x1d8440b8130804b 0x1c0028023004a 0x12c2bd84108047) (w 0x1424058861d0902 0x4da012c81f044a 0x95c37b82530ac2 0x1bbc02383ef107a)) (q (w 0x8cc2598025105e 0x219c3f387751096 0x207c0b585090162 0x940f180f0804b) (w 0x1dd46cb8509011a 0x1c00280231096 0xf439840118022 0x4600380110e8a))) (q (q (w 0x212a00ec01d1079 0x8e25284a70082 0x2d82012c0610279 0x13c51f84910406) (w 0x24003402b9a6e 0x1f401a803e8013 0x163c00d8225121a 0xbdc0048373055a)) (q (w 0x1a0c058802b0102 0x12cc00384090a12 0x1f2015c011000a 0x93a01dc225121a) (w 0xf60a581d3031a 0x1a459f80030a01 0x136412b803d067e 0x741cd8675000e)))) (q (q (q (w 0x242c7801b0076 0x121404082f7055a 0xd94003802b0092 0xe00880050966) (w 0xdcc1b282bd0fb5 0x10f2004c4090d06 0xd4417883d018a 0x142401283730012)) (q (w 0x163c00d84090d06 0x15b2015c007055a 0x7401381ef0346 0x6c1b2823305ee) (w 0x1a0c1b982ad0b1e 0x1c01280090812 0x12040ca8b4d0056 0x1400880030966))) (q (q (w 0x2619f81688007 0x68c0a3818d01a9 0x760e9800700f6 0x116c1dc89e70621) (w 0x3c4040832315d6 0xc0784027893e 0x95c22a402b800a 0x1f9c3d4856302c6)) (q (w 0xee3f587e50fc6 0x11540b1803903a9 0x163c26c81ef04ae 0x14c201cc081055a) (w 0xec01c8179006e 0xc8c57583a5082a 0x1a0c013802b0102 0x1c001840913e2)))))) (q (q (q (q (q (w 0x93a001c0050022 0x6f40e9805f00d6 0x9e19d806106ea 0x15cc08580bf181d) (w 0x441be8749082a 0xc3a280050e62 0x64004402b800e 0x1cec00e8085075a)) (q (w 0x1024013858f0d06 0xac39c8081055a 0x4400187310e8a 0xbc22a4019800a) (w 0x7412b80810aba 0x163c3a2800709b2 0x6424f8009055a 0x1400187310022))) (q (q (w 0x1cec0af87488033 0xd940158739004a 0x2d3425980030e7a 0x1400c84810022) (w 0x135c04b8684803b 0x7bc25f84c303b2 0x58c1008252804f 0x1cf439383f3004e)) (q (w 0x3da013c2570e62 0x1ce40408025006e 0xd943a284d9004e 0xab42c789730e62) (w 0x1d04204868313e2 0xc00c8743003a 0xe0028011000e 0xc005812100b5)))) (q (q (q (w 0x6c1b98130800b 0xab4204858f0d06 0x1400180070016 0x1cf439381308007) (w 0x12cc01082a0800b 0x66003801184f2 0x61a00ec00302a5 0xc003840f05d2)) (q (w 0x960fa80068043 0xa84013c483000d 0xc3828007004a 0x1cc405b8026804b) (w 0x345c37387d90f42 0x1c0088000804f 0xab2013c0271a2e 0x74013402b823e))) (q (q (w 0x7bc0058584804f 0x2ec13b402f800e 0x4340c3403789b2 0x67418882e50b46) (w 0x1c20785690a16 0x6ea01cc00302a6 0x67403a819f05e6 0x103c01c81230012)) (q (w 0x59c0d740098006 0x1e843f387e30fd6 0xde4b480370dce 0x1b9c3d080b7022d) (w 0x105417781530e62 0x25a4000802f06fa 0xbe001802702a6 0x135421686990abd))))) (q (q (q (q (w 0x1f8c3f580b7023e 0x1c39886e70f42 0x1364001815312d2 0xc0a98969000e) (w 0x1e82017c001005e 0xe60a987310286 0x1b8c3da858d0f71 0xee00180070f5a)) (q (w 0xec0f384d90e89 0x251c17b82ed0072 0x54c0178969000e 0x1c01b8003004e) (w 0xc0a9802f05ee 0xe1c1d040279a2e 0xc0158006805f 0x8c00d86388057))) (q (q (w 0x2b6c4918419082e 0xe6c21781430cea 0x5c201bc0c703de 0xc00385cb0b12) (w 0x1a45c64039818e 0x139c010814b015a 0xc207814f0366 0x1c1406380248043)) (q (w 0x8417b80090006 0x1d3c3d681308043 0x59c0d640218042 0x1f7c3d087eb0fc6) (w 0x8400384e90006 0x312423f8822804b 0x249c619823e8077 0x160c26385ef00b2)))) (q (q (q (w 0xee0f7803b04b6 0xb3406e81110065 0x1b5c02484c3111e 0x47c68c848f0cba) (w 0x9c003885d1892 0x14fc019403d8006 0x8f45388203111e 0x17bc0248927047e)) (q (w 0x96c2c1891f098e 0xec03f8491007a 0xc00381ef004e 0x12fc26b81608077) (w 0x24642e589f10986 0xd9442e877d1892 0x12407a8a70807b 0x22f466981d7111a))) (q (q (w 0xf412d85830bde 0x12443b183310346 0x1de400c807f052e 0x9c001803b0162) (w 0x1c01281ef0042 0x123c01c80128033 0x214c42e877d1892 0x259c063800703de)) (q (w 0x84274801905ee 0x1ee2009c007004a 0x1d3c3d687b100e6 0x1c27480250026) (w 0x135414140138042 0x1d043a4858302ce 0x4c398872d1b0a 0x400380210006))))))))) (q (q (q (q (q (w 0xfc2009c00302a6 0x2afc097853902fa 0x2c090802708d2 0x103c00982bf0266) (w 0x29b200cc0090006 0x7b45d280190282 0x48c48a8d9f1736 0x1c2078009033a)) (q (w 0x1d5c00981290006 0x1bcc1b540098fbe 0xe9419089151b3e 0x11a42288b7b0666) (w 0x4a420d800b00e2 0x4c00182bf1b06 0x157c46d823e8017 0x7c08081b08033))) (q (q (w 0xc2c386530932 0x31c003816709aa 0x2443b800b14da 0x4a427487570fbe) (w 0x4b400981ed1b06 0x762004c0131042 0x30416a858f001e 0x6447686990192)) (q (w 0x106c0b384d519ce 0x1c143a08d8503de 0x7b400487270e62 0x1dc00180071b06) (w 0x4c09488210266 0x33c06981aa8013 0x642005c0270006 0x2c065824f00de)))) (q (q (q (w 0x224089806900be 0x2600480270006 0xc00380f300a1 0x2e3f587e701fa) (w 0x1c00080f30021 0xdc150400f8006 0x31c0f384831b0e 0xc003800f05ee)) (q (w 0x4d45db400b8016 0xa443868443088a 0x1f641be8415065e 0x1f9c3ee80270052) (w 0x3e003839b0c82 0xbdc00b80c70289 0x1fac2388635001e 0xac4420400f800e))) (q (q (w 0x19d40118967006a 0x10bc491801b0736 0x2c00780070002 0x27e4006805c8017) (w 0x363da81ef0f5a 0xe14291845901ad 0x1a7c10e8127065e 0xbdc49e800d00c2)) (q (w 0x1d3c00380030972 0x1ed43dc87a10f5a 0xf2451f400d8016 0xb40218ad901a2) (w 0x3e01380030ed2 0x124029889f0115 0x24f420480350c52 0xe5435d800f05ee))))) (q (q (q (q (w 0xe144928399072e 0x1ed400687ab0d3e 0x1d3c3d687a10f72 0x7d2005c0070016) (w 0x1d5c5cd87d9005e 0x361cd86410fbe 0x1c026833d14ad 0x1d62007c2030006)) (q (w 0x1f6403080e91406 0x1c3f18167001e 0x9e400183c5004e 0x127400181b3038e) (w 0x3e0058009000e 0x3c030804500e9 0x9c00183c5038e 0x3e004800b093a))) (q (q (w 0x31c07c802b10b9 0x3e005800f05ee 0x4649e85490f69 0x1eb43dc84b90f62) (w 0x3e0058003001e 0x5644b684231619 0xa5c00083490a92 0x2c406380c305ee)) (q (w 0x1024015836513e2 0x1f8c3ee8167001a 0x9c00187df0fd6 0x36007800b000e) (w 0x259c42e829b0055 0x19d400080230036 0x1c21789230736 0x15a006c00b001a)))) (q (q (q (w 0x1e9c284832700ce 0x186c3d6874f13f2 0x13341824013885e 0xcc000834902b2) (w 0xc1f984e70026 0x1eb43a7849d004e 0x1ec43d587b90f66 0x1ee43d88011000e)) (q (w 0x24001800d0f5a 0x1c00a800f0016 0x260328001803a 0x133c26980311551) (w 0x1a3c003816302ca 0x902005c0030736 0x1624005800d8362 0x1aac16687df0eae))) (q (q (w 0x2453683a7075e 0x106c2048629151e 0x208409480c70006 0x32005c0011b06) (w 0xebc005887702ce 0x1d5c3ef841b151e 0x18a42c480c71b06 0x4a441080070812)) (q (w 0xc000800914da 0x54c0028001025a 0xe3ad80018006 0x4c2000c7fb0001) (w 0x10006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h48 h55 h59 h61 h62 h79 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4092,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1234 u96 96) u120 120),(R Z2196 u59 59),Z3639⟩,⟨(R Z402 u70 70),(R (R (R Z1498 u77 77) u94 94) u125 125),(R u63 Z2401 63),Z3835⟩,⟨(R u13 Z631 13),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),(R (R Z3940 u14 14) u79 79)⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),Z3325,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,Z2233,Z3689⟩,⟨(R u65 Z447 65),(R u30 Z1620 30),Z2539,Z3880⟩,⟨Z777,Z1852,(R (R Z2884 u55 55) u64 64),(R (R Z3957 u14 14) u120 120)⟩,⟨Z1021,(R (R Z2058 u112 112) u120 120),Z3439,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4131 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1367 u59 59),Z2281,Z3758⟩,⟨Z528,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R (R Z2964 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z1072,Z2097,Z3517,Z4053⟩⟩,⟨⟨⟨Z330,Z4159,Z330,Z330⟩,(R (R Z1418 u20 20) u26 26),(R u126 Z2361 126),Z3800⟩,⟨(R Z564 u79 79),Z1770,Z2683,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R Z3097 u64 64),Z3993⟩,⟨Z1167,(R u34 Z2134 34),Z3575,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4096 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1256 u26 26),Z2211,Z3647⟩,⟨Z406,(R u63 Z1560 63),(R (R u48 Z2456 48) u64 64),Z3848⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1813 34),(R (R Z2778 u22 22) u62 62),(R Z3944 u14 14)⟩,⟨Z966,Z2014,Z3333,Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1322 82),(R u48 Z2240 48),Z3719⟩,⟨Z497,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z785,(R Z1874 u5 5),Z2922,(R Z3962 u79 79)⟩,⟨(R (R Z1048 u5 5) u22 22),Z2067,Z3464,Z4039⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,Z1381,(R Z2297 u61 61),Z3763⟩,⟨Z532,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R (R Z2991 u26 26) u62 62),(R (R Z3979 u79 79) u124 124)⟩,⟨(R u82 Z1109 82),Z2106,Z3538,Z4058⟩⟩,⟨⟨⟨Z342,(R Z4165 u124 124),Z342,Z342⟩,(R (R Z1443 u96 96) u124 124),(R u126 Z2365 126),Z3808⟩,⟨Z590,Z1780,Z2700,Z3926⟩,⟨Z936,Z1971,(R u126 Z3220 126),Z3998⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3582,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4100 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1265,(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨(R u1 Z421 1),(R u63 Z1568 63),Z2488,Z3860⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1829 98),(R Z2802 u120 120),(R Z3948 u14 14)⟩,⟨(R u82 Z998 82),(R u48 Z2020 48),Z3341,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1334 82),Z2247,Z3726⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2587 82) 98),(R Z3896 u14 14)⟩,⟨(R u48 Z796 48),Z1881,(R (R Z2938 u59 59) u61 61),(R (R Z3966 u79 79) u96 96)⟩,⟨Z1057,Z2080,Z3489,Z4044⟩⟩,⟨⟨⟨Z310,Z4148,Z310,Z310⟩,(R Z1391 u123 123),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3773⟩,⟨Z542,Z1752,(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z3085,Z3984⟩,⟨Z1141,Z2115,Z3543,Z4062⟩⟩,⟨⟨(R Z350 u79 79),(R u30 Z1452 30),(R u48 Z2384 48),Z3817⟩,⟨Z607,Z1790,(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R Z941 u20 20),(R Z1984 u55 55),Z3317,Z4007⟩,⟨Z1192,(R u98 Z2160 98),Z3616,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4107,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1273,(R u48 Z2228 48),Z3683⟩,⟨(R u65 Z434 65),(R u63 Z1573 63),Z2513,Z3864⟩,⟨(R u13 Z735 13),(R u98 Z1839 98),Z2878,(R Z3953 u14 14)⟩,⟨(R u82 Z1009 82),(R u48 Z2031 48),Z3390,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,Z1355,(R (R Z2272 u112 112) u124 124),Z3745⟩,⟨Z519,(R u34 Z1719 34),Z2604,Z3900⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1888,Z2958,(R Z3970 u79 79)⟩,⟨Z1064,Z2091,Z3496,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z320,(R Z4154 u120 120),Z320,Z320⟩,Z1400,Z2329,Z3787⟩,⟨Z554,Z1765,Z2655,(R Z3918 u14 14)⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R Z3988 u96 96)⟩,⟨(R Z1154 u55 55),(R u34 Z2122 34),Z3560,(R Z4067 u96 96)⟩⟩,⟨⟨Z387,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u63 (R u48 Z2392 48) 63),Z3829⟩,⟨Z615,Z1795,Z2736,Z3935⟩,⟨Z951,Z1997,Z3321,Z4011⟩,⟨Z1214,Z2185,Z3620,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4093,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2198,Z3641⟩,⟨(R Z403 u70 70),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 Z2402 63),Z3837⟩,⟨(R u13 Z634 13),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),(R Z3941 u14 14)⟩,⟨Z962,(R (R Z2010 u111 111) u119 119),Z3326,Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4112 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1285,(R u48 Z2235 48),Z3704⟩,⟨(R u65 Z452 65),Z1623,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z782,Z1854,Z2912,(R Z3958 u14 14)⟩,⟨Z1023,(R (R Z2063 u112 112) u120 120),Z3446,Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4141,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1369,(R u13 Z2283 13),Z3760⟩,⟨Z529,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨(R u18 (R u1 Z840 1) 18),Z1900,Z2965,(R Z3976 u79 79)⟩,⟨Z1074,Z2100,Z3521,Z4054⟩⟩,⟨⟨⟨Z332,(R Z4160 u124 124),Z332,Z332⟩,Z1423,Z2362,Z3801⟩,⟨Z565,Z1777,(R (R Z2694 u120 120) u124 124),Z3923⟩,⟨Z917,(R Z1955 u70 70),(R u128 (R u126 Z3214 126) 128),Z3995⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3577,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4097,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1260 u26 26),(R (R Z2217 u111 111) u123 123),Z3649⟩,⟨(R u13 (R u1 Z411 1) 13),(R u63 Z1562 63),(R (R u48 Z2458 48) u64 64),Z3849⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1826 98),(R (R Z2779 u22 22) u62 62),(R Z3945 u14 14)⟩,⟨Z967,(R u48 Z2016 48),Z3335,Z4022⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1323 82),(R u48 Z2241 48),Z3721⟩,⟨Z498,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨(R u48 Z786 48),(R Z1875 u5 5),(R (R Z2933 u59 59) u61 61),(R Z3963 u79 79)⟩,⟨Z1051,Z2070,Z3465,Z4040⟩⟩,⟨⟨⟨Z305,(R Z4145 u120 120),Z305,Z305⟩,(R Z1388 u95 95),Z2307,Z3764⟩,⟨Z533,(R u98 (R Z1745 u66 66) 98),(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u126 Z2997 126),Z3981⟩,⟨(R u82 Z1115 82),Z2109,Z3539,Z4059⟩⟩,⟨⟨Z345,(R (R Z1445 u96 96) u124 124),(R u126 Z2374 126),Z3809⟩,⟨Z593,Z1781,Z2706,Z3927⟩,⟨Z937,(R Z1979 u55 55),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4003⟩,⟨Z1182,(R u98 Z2152 98),Z3601,(R (R Z4077 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1267,(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨(R u13 (R u1 Z423 1) 13),(R u63 Z1569 63),Z2499,Z3861⟩,⟨(R u13 Z725 13),(R u98 Z1836 98),Z2871,(R Z3949 u14 14)⟩,⟨(R u82 Z999 82),Z2021,Z3384,Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4122 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,Z2253,Z3733⟩,⟨Z513,(R u98 (R u65 Z1692 65) 98),Z2594,(R Z3897 u79 79)⟩,⟨(R u48 Z797 48),Z1882,Z2946,(R Z3967 u79 79)⟩,⟨Z1058,Z2083,Z3491,Z4045⟩⟩,⟨⟨⟨Z317,(R Z4149 u124 124),Z317,Z317⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3774⟩,⟨Z546,Z1754,Z2647,(R Z3914 u120 120)⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3086,Z3985⟩,⟨Z1146,Z2116,Z3546,(R Z4063 u124 124)⟩⟩,⟨⟨(R Z351 u79 79),(R u30 (R u13 Z1453 13) 30),(R u63 (R u48 Z2385 48) 63),Z3823⟩,⟨Z612,Z1791,(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨Z948,Z1985,Z3318,Z4008⟩,⟨Z1202,Z2170,Z3617,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,(R u48 Z2229 48),Z3684⟩,⟨(R u65 Z440 65),Z1612,Z2525,Z3866⟩,⟨(R u13 Z736 13),(R u98 Z1840 98),(R (R Z2880 u55 55) u64 64),(R Z3954 u14 14)⟩,⟨(R u82 Z1010 82),Z2034,Z3424,Z4031⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,(R Z1363 u59 59),(R (R Z2274 u112 112) u124 124),Z3747⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),Z2610,Z3901⟩,⟨Z830,Z1892,(R (R Z2959 u123 123) u125 125),(R Z3971 u79 79)⟩,⟨Z1065,Z2093,Z3498,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4155,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1401,(R u48 Z2330 48),Z3789⟩,⟨Z558,Z1766,Z2664,(R Z3919 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z3990⟩,⟨(R Z1155 u55 55),(R u34 Z2125 34),Z3561,(R Z4068 u96 96)⟩⟩,⟨⟨Z399,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3830⟩,⟨Z616,Z1796,Z2745,(R Z3936 u120 120)⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),Z3322,Z4012⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2191 u59 59),Z3632,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2200,Z3642⟩,⟨Z404,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u48 Z2446 48),Z3842⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u34 Z1811 34),Z2753,(R Z3942 u14 14)⟩,⟨Z963,Z2011,Z3327,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1286,(R u48 Z2236 48),Z3706⟩,⟨(R Z455 u77 77),(R Z1631 u64 64),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z783,Z1860,Z2920,(R (R Z3959 u14 14) u124 124)⟩,⟨Z1038,Z2064,Z3460,Z4037⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1370,(R u13 Z2285 13),Z3761⟩,⟨Z530,(R u98 Z1737 98),Z2623,Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),Z1901,Z2968,(R (R Z3977 u79 79) u120 120)⟩,⟨Z1075,Z2102,Z3524,Z4055⟩⟩,⟨⟨⟨Z333,(R Z4162 u120 120),Z333,Z333⟩,Z1428,(R u126 Z2363 126),Z3803⟩,⟨Z571,Z1778,(R (R Z2695 u120 120) u124 124),Z3924⟩,⟨Z934,Z1958,(R u128 (R u126 Z3215 126) 128),Z3996⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3578,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1262,(R (R Z2219 u111 111) u123 123),Z3651⟩,⟨(R u13 (R u1 Z417 1) 13),(R u63 Z1563 63),(R (R u48 Z2459 48) u64 64),Z3854⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1827 98),(R u126 Z2787 126),(R (R Z3946 u14 14) u96 96)⟩,⟨Z969,Z2017,Z3337,Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),(R u48 Z2242 48),Z3722⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨(R u48 Z787 48),(R Z1877 u5 5),(R (R Z2934 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨Z1052,Z2076,Z3467,Z4042⟩⟩,⟨⟨⟨Z308,(R Z4146 u120 120),Z308,Z308⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z536,Z1746,(R Z2643 u119 119),Z3911⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z1910 34),(R u126 Z2998 126),Z3982⟩,⟨Z1129,Z2112,Z3540,Z4060⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1446 u96 96) u124 124),(R u126 Z2375 126),Z3810⟩,⟨Z595,Z1782,(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨(R Z938 u20 20),(R Z1982 u55 55),(R u63 Z3246 63),Z4005⟩,⟨Z1190,(R u98 Z2154 98),Z3613,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4104,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1268,Z2223,Z3680⟩,⟨(R u13 (R u1 Z424 1) 13),(R u63 Z1571 63),Z2511,Z3862⟩,⟨(R u13 Z726 13),(R u98 Z1837 98),Z2872,(R Z3950 u14 14)⟩,⟨(R u82 Z1000 82),(R u48 Z2025 48),Z3385,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1343,Z2258,Z3735⟩,⟨Z517,(R u98 (R u65 Z1694 65) 98),Z2597,Z3898⟩,⟨Z814,Z1886,Z2947,(R Z3968 u79 79)⟩,⟨Z1059,Z2086,Z3493,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z318,(R Z4150 u124 124),Z318,Z318⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2327 u77 77) u125 125),Z3784⟩,⟨Z547,Z1763,Z2652,Z3915⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3087,Z3986⟩,⟨(R Z1151 u55 55),Z2117,Z3553,(R Z4065 u96 96)⟩⟩,⟨⟨(R Z352 u79 79),(R u30 (R u13 Z1455 13) 30),(R u63 (R u48 Z2388 48) 63),Z3826⟩,⟨Z613,Z1792,Z2732,Z3933⟩,⟨Z949,Z1988,Z3319,(R Z4009 u120 120)⟩,⟨(R (R Z1205 u20 20) u22 22),Z2174,Z3618,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1277,(R u48 Z2230 48),Z3686⟩,⟨(R u65 Z441 65),(R u30 Z1617 30),Z2537,Z3868⟩,⟨(R u13 Z738 13),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),(R Z3955 u14 14)⟩,⟨(R u82 Z1011 82),Z2041,Z3427,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z184,(R Z4129 u120 120),Z184,Z184⟩,(R Z1364 u59 59),(R (R Z2275 u112 112) u124 124),Z3749⟩,⟨Z524,(R u98 Z1730 98),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,(R (R Z2960 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨Z1069,Z2094,Z3500,Z4051⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4156 u124 124),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1404,(R u48 Z2331 48),Z3792⟩,⟨(R Z559 u79 79),Z1768,(R Z2670 u20 20),Z3920⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z3991⟩,⟨Z1158,(R u34 Z2128 34),Z3572,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z400 u70 70),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3831⟩,⟨Z617,Z1799,(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨Z953,(R Z2006 u111 111),Z3323,(R Z4013 u124 124)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2193 u59 59),Z3633,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4095 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,Z2205,Z3644⟩,⟨(R Z405 u70 70),(R u63 Z1557 63),(R u48 Z2453 48),Z3847⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z1812 34),Z2756,(R Z3943 u14 14)⟩,⟨Z964,(R u48 Z2013 48),Z3328,Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1316 82),Z2239,Z3716⟩,⟨Z486,Z1659,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u48 Z784 48),Z1866,Z2921,(R Z3961 u79 79)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2065,Z3463,Z4038⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4143,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1375,(R u13 Z2294 13),Z3762⟩,⟨Z531,(R u98 Z1739 98),Z2636,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),Z1903,(R (R Z2990 u26 26) u62 62),(R Z3978 u79 79)⟩,⟨(R u82 Z1103 82),Z2103,Z3536,Z4057⟩⟩,⟨⟨⟨Z336,(R (R Z4163 u120 120) u124 124),Z336,Z336⟩,(R (R Z1442 u96 96) u124 124),Z2364,Z3806⟩,⟨Z588,Z1779,(R (R Z2699 u120 120) u124 124),(R Z3925 u96 96)⟩,⟨Z935,Z1965,(R u128 (R u126 Z3217 126) 128),Z3997⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3579,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4099 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1264,(R Z2220 u123 123),Z3661⟩,⟨(R u1 Z420 1),(R u63 Z1566 63),(R (R u48 Z2460 48) u64 64),Z3858⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1828 98),(R u126 Z2788 126),(R Z3947 u14 14)⟩,⟨(R u82 Z997 82),(R u48 Z2019 48),Z3339,Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4120 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),Z2243,Z3724⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R u48 Z795 48),Z1880,(R (R Z2935 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨Z1053,Z2077,Z3488,Z4043⟩⟩,⟨⟨⟨Z309,Z4147,Z309,Z309⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2324 u77 77) u111 111),Z3767⟩,⟨Z541,Z1751,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R Z3015 u124 124),Z3983⟩,⟨Z1135,Z2114,Z3542,(R Z4061 u120 120)⟩⟩,⟨⟨(R Z348 u79 79),Z1447,(R Z2377 u112 112),Z3813⟩,⟨Z604,Z1789,(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R Z940 u20 20),(R Z1983 u55 55),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4006⟩,⟨Z1191,(R u98 Z2157 98),Z3614,Z4080⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,Z1271,(R u48 Z2224 48),Z3682⟩,⟨(R u1 Z426 1),(R u63 Z1572 63),Z2512,Z3863⟩,⟨Z729,(R u98 Z1838 98),Z2875,(R Z3951 u14 14)⟩,⟨(R u82 Z1007 82),(R u48 Z2028 48),Z3388,Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,(R (R Z2270 u112 112) u124 124),Z3739⟩,⟨Z518,(R u98 (R u65 Z1695 65) 98),Z2598,Z3899⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1887,Z2948,(R Z3969 u79 79)⟩,⟨Z1063,Z2089,Z3495,Z4047⟩⟩,⟨⟨⟨Z319,Z4153,Z319,Z319⟩,Z1394,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3786⟩,⟨Z548,Z1764,Z2653,(R Z3916 u124 124)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3091,(R Z3987 u96 96)⟩,⟨(R Z1153 u55 55),(R u34 Z2119 34),Z3559,(R Z4066 u96 96)⟩⟩,⟨⟨Z353,(R u13 Z1464 13),(R u63 (R u48 Z2390 48) 63),Z3828⟩,⟨Z614,Z1794,Z2733,Z3934⟩,⟨Z950,Z1991,Z3320,(R Z4010 u120 120)⟩,⟨Z1211,Z2179,Z3619,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4110 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,Z2231,Z3688⟩,⟨(R u65 Z446 65),(R u30 Z1618 30),Z2538,Z3875⟩,⟨Z749,Z1850,(R (R Z2883 u55 55) u64 64),(R Z3956 u14 14)⟩,⟨(R u82 Z1012 82),Z2044,Z3437,Z4034⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,(R Z1366 u59 59),Z2276,Z3756⟩,⟨Z525,(R u98 Z1732 98),(R (R Z2616 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,(R (R Z2961 u123 123) u125 125),(R Z3974 u79 79)⟩,⟨Z1070,Z2096,Z3505,Z4052⟩⟩,⟨⟨⟨Z329,(R Z4158 u120 120),Z329,Z329⟩,Z1413,(R (R Z2354 u14 14) u62 62),Z3794⟩,⟨(R Z560 u79 79),Z1769,(R Z2671 u20 20),Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z3992⟩,⟨Z1161,(R u34 Z2131 34),Z3574,(R Z4071 u96 96)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u63 Z2399 63),Z3833⟩,⟨(R u13 Z630 13),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨Z960,(R (R Z2008 u111 111) u119 119),Z3324,(R Z4014 u124 124)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2195 u59 59),Z3635,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
